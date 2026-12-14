import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1

import Mathlib

-- Step Arxiv.2610.08796.exists_isPolyTime_bayesNash.R3.H3.R1.H2

-- Credit: @amtamasi

/-! Grouped market compiler for Shiva Kintali’s algorithm for Vincent Conitzer’s problem.
The grouped stability, quote intervals and fixed witness use Robert Thomas Collins’s Lean companion
at commit 37e6f2f922555172c46ea3e29426e9132cb45d35. Binary machine primitives and the registered
quota-market reduction are from paynebrowning (#35697 and #35280). Grouping, serialization,
and binary-machine refinement adapt the companion to the pinned board.
MIT License

Copyright (c) 2026 Robert Thomas Collins and contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

-- RecoverySubmission
section
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih
private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl
private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0
private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]
private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)
private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega
private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]
private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]
private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)
private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)
private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]
/-- Deterministic tape transfers often agree on control and registers by reduction.
Only the finitely many stack contents require inspection. -/
private theorem stackAgreement {K Λ σ : Type*} {Γ : K → Type*} {x y : TM2.Cfg Γ Λ σ}
    (hl : x.l = y.l) (hv : x.var = y.var) (hs : ∀ i, x.stk i = y.stk i) :
    some x = some y := by
  cases x
  cases y
  simp_all
  exact funext hs

/-- Lifting a successful single step suffices to lift any successful finite run. -/
private theorem simulateSteps {X Y : Type*} {src : X → Option X} {dst : Y → Option Y}
    (embed : X → Y) (one : ∀ x y, src x = some y → dst (embed x) = some (embed y))
    {n : ℕ} {x y : X} (run : (flip bind src)^[n] (some x) = some y) :
    (flip bind dst)^[n] (some (embed x)) = some (embed y) := by
  induction n generalizing x with
  | zero => cases run; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,flip_bind_some] at run ⊢
    cases h : src x with
    | none => rw [h,iterate_bind_none] at run; cases run
    | some z => rw [one x z h]; exact ih (h ▸ run)

section
variable {K K' L L' V V' : Type} {Γ : K' → Type}
variable (slot : K → K') (label : L → L') (get : V' → V) (put : V' → V → V')
  (finish : TM2.Stmt Γ L' V')

/-- Embed a machine instruction into the larger register and stack space. -/
private def liftInstruction :
    TM2.Stmt (fun k => Γ (slot k)) L V → TM2.Stmt Γ L' V'
  | .push k f s => .push (slot k) (fun v => f (get v)) (liftInstruction s)
  | .peek k f s => .peek (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .pop k f s => .pop (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .load f s => .load (fun v => put v (f (get v))) (liftInstruction s)
  | .branch p s t => .branch (fun v => p (get v)) (liftInstruction s) (liftInstruction t)
  | .goto f => .goto (fun v => label (f (get v)))
  | .halt => finish

private theorem liftInstruction_correct [DecidableEq K] [DecidableEq K']
    (pack : V → V') (target : Option L → Option L')
    (mem : (∀ k, List (Γ (slot k))) → ∀ i, List (Γ i))
    (readVar : ∀ v, get (pack v) = v) (writeVar : ∀ v w, put (pack v) w = pack w)
    (readMem : ∀ s k, mem s (slot k) = s k)
    (writeMem : ∀ s k w, Function.update (mem s) (slot k) w = mem (Function.update s k w))
    (jump : ∀ l, target (some l) = some (label l))
    (stop : ∀ v s, TM2.stepAux finish (pack v) (mem s) = ⟨target none,pack v,mem s⟩)
    (q : TM2.Stmt (fun k => Γ (slot k)) L V) (v : V) (s : ∀ k, List (Γ (slot k))) :
    TM2.stepAux (liftInstruction slot label get put finish q) (pack v) (mem s) =
      (fun c : TM2.Cfg (fun k => Γ (slot k)) L V => ⟨target c.l,pack c.var,mem c.stk⟩)
        (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem] using ih v (Function.update s k (f v :: s k))
  | peek k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeVar] using ih (f v (s k).head?) s
  | pop k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem,writeVar] using ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,writeVar] using ih (f v) s
  | branch p q t ih jt =>
    simp only [liftInstruction,TM2.stepAux,readVar]
    cases p v <;> first | exact jt v s | exact ih v s
  | goto f => simp only [liftInstruction,TM2.stepAux,readVar,jump]
  | halt => exact stop v s
end

private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)
private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩
/-- Read one symbol and push it to the accumulator on each transition. -/
private theorem reverseScan {X : Type} (step : X → Option X)
    (scan : List Bool → List Bool → X) (exit : List Bool → X)
    (empty : ∀ acc, step (scan [] acc) = some (exit acc))
    (next : ∀ b xs acc, step (scan (b::xs) acc) = some (scan xs (b::acc)))
    (xs acc : List Bool) :
    (flip bind step)^[xs.length+1] (some (scan xs acc)) = some (exit (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil,zero_add,Function.iterate_one,flip_bind_some]
    exact empty acc
  | cons b xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply,flip_bind_some,next,ih]
    simp [List.reverse_cons,List.append_assoc]
private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  apply reverseScan fstTM.step (fun xs acc => mkFstCfg (some 0) none (delimit xs ++ rest) acc) (fun acc => mkFstCfg (some 1) none rest acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  apply reverseScan fstTM.step (fun zs acc => mkFstCfg (some 2) none acc zs) (fun acc => mkFstCfg none none acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))
private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl
lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl
lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]
lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]
lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega
lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega
private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩
private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))
private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt
private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]
private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse
private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev singletonTM (tag : Bool) : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (if tag then .push 0 (fun _ => false) (.push 0 (fun _ => false) (.push 0 (fun _ => true) (.push 0 (fun _ => false) (.goto (fun _ => 1))))) else .push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)
private abbrev mkSingCfg (tag : Bool) (l : Option (Fin 2)) (s0 s1 : List Bool) : (singletonTM tag).Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma sing_p0 (tag : Bool) (xs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[xs.length + 1] (some (mkSingCfg tag (some 0) xs acc)) =
      some (mkSingCfg tag (some 1) (false :: (if tag then [true,false,false] else [])) (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (singletonTM tag).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    cases tag <;> simp only [Bool.false_eq_true, singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and] <;> funext i <;> fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 0) (b :: xs) acc) =
        some (mkSingCfg tag (some 0) xs (b :: acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sing_p1 (tag : Bool) (rs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[rs.length + 1] (some (mkSingCfg tag (some 1) acc rs)) =
      some (mkSingCfg tag none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 1) acc (b :: rs)) =
        some (mkSingCfg tag (some 1) (true :: b :: acc) rs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]
private theorem delimitedOutput {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (tag : Bool) (f : α → β) (h : ∀ x, bitEncode (f x) = delimit (bitEncode x) ++ (if tag then [true,false,false] else [])) :
    IsPolyTime f := by
  refine ⟨{
    tm := singletonTM tag
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime (singletonTM tag) (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (f x))))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [h x]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (singletonTM tag) X = mkSingCfg tag (some 0) X [] := rfl
  have hhalt : mkSingCfg tag none (delimit X ++ (if tag then [true,false,false] else [])) [] = haltList (singletonTM tag) (delimit X ++ (if tag then [true,false,false] else [])) := rfl
  have hp0 := sing_p0 tag X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 tag X.reverse (false :: (if tag then [true,false,false] else []))
  rw [delimitRevAux_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans (singletonTM tag).step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega
theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) :=
  delimitedOutput false _ (fun x => by simp [bitEncode_singleton])
private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool
private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ
private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks
private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)
private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt
private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩
private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)
@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other
private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)
private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmI.K) (L:=C.tmI.Λ) (L':=C.FΛ) (V:=C.tmI.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
    (fun v => (v1,v,v3)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inl i))) (C.mergeI baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | j | _) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vi Si
  refine run.trans ?_
  generalize TM2.stepAux q vi Si = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmI (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inl l)) = C.liftI (.inl 2) (C.tmI.m l)) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by

  refine simulateSteps (C.embedI (Sum.inl 2) v1 v3 baseStk) ?_ heval
  rintro ⟨_ | li,vi,Si⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other
private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)
private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmS.K) (L:=C.tmS.Λ) (L':=C.FΛ) (V:=C.tmS.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
    (fun v => (v1,v2,v)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inr i))) (C.mergeS baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | _ | j) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vs Ss
  refine run.trans ?_
  generalize TM2.stepAux q vs Ss = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmS (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inr l)) = C.liftS (.inl 9) (C.tmS.m l)) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by

  refine simulateSteps (C.embedS (Sum.inl 9) v1 v2 baseStk) ?_ heval
  rintro ⟨_ | ls,vs,Ss⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
private abbrev Word := List Bool
private inductive PortBlock where
  | idle
  | input (bits : Word)
  | output (bits : Word)

private def PortBlock.stacks (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool) :
    PortBlock → ∀ k, List (M.Γ k)
  | .idle => fun _ => []
  | .input w => (initList M (w.map input.invFun)).stk
  | .output w => (haltList M (w.map output.invFun)).stk

private def FoldData.frame (C : FoldData) (pc : Option C.FΛ) (a b c d e : Word)
    (i s : PortBlock := .idle) : C.fTM.Cfg :=
  C.mkCfg pc C.initVar fun
    | .inl j => match j with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
    | .inr (.inl k) => i.stacks C.tmI C.inI C.outI k
    | .inr (.inr k) => s.stacks C.tmS C.inS C.outS k

/-- The saved words describe the caller's stacks while a block is transferred. -/
private inductive BlockPhase where
  | saveContext (tail : Word)
  | loadInit (tail context : Word)
  | readInit (tail context : Word)
  | takeItem (tail context acc : Word)
  | loadItem (tail context acc : Word)
  | loadAcc (tail context args : Word)
  | loadContext (tail args : Word)
  | restoreContext (tail args : Word)
  | readStep (tail context : Word)
  | clearContext (acc : Word)
  | giveResult

private def FoldData.scanning (C : FoldData) (p : BlockPhase) (unread seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 0)) (delimit unread ++ t) seen [] [] seen
  | .loadInit t a => C.frame (some (.inl 1)) t a [] [] unread (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 2)) t a seen [] [] (.output unread) .idle
  | .takeItem t a b => C.frame (some (.inl 4)) (delimit unread ++ t) a b seen []
  | .loadItem t a b => C.frame (some (.inl 5)) t a b unread [] .idle (.input seen)
  | .loadAcc t a args => C.frame (some (.inl 6)) t a unread [] [] .idle
      (.input (seen.flatMap (fun b => [true,b]) ++ args))
  | .loadContext t args => C.frame (some (.inl 7)) t unread [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inl 8)) t seen [] [] unread .idle (.input args)
  | .readStep t a => C.frame (some (.inl 9)) t a seen [] [] .idle (.output unread)
  | .clearContext acc => C.frame (some (.inl 10)) [] unread acc [] []
  | .giveResult => C.frame (some (.inl 11)) seen [] unread [] []

private def FoldData.afterBlock (C : FoldData) (p : BlockPhase) (seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 1)) t seen [] [] seen
  | .loadInit t a => C.frame (some (.inr (.inl C.tmI.main))) t a [] [] [] (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 3)) t a seen [] []
  | .takeItem t a b => C.frame (some (.inl 5)) t a b seen []
  | .loadItem t a b => C.frame (some (.inl 6)) t a b [] [] .idle (.input (false::seen))
  | .loadAcc t a args => C.frame (some (.inl 7)) t a [] [] [] .idle
      (.input (true::false::(seen.flatMap (fun b => [true,b]) ++ args)))
  | .loadContext t args => C.frame (some (.inl 8)) t [] [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inr (.inr C.tmS.main))) t seen [] [] [] .idle (.input args)
  | .readStep t a => C.frame (some (.inl 3)) t a seen [] []
  | .clearContext acc => C.frame (some (.inl 11)) [] [] acc [] []
  | .giveResult => C.frame none seen [] [] [] []

private theorem FoldData.finishBlock (C : FoldData) (p : BlockPhase) (seen : Word) :
    C.fTM.step (C.scanning p [] seen) = some (C.afterBlock p seen) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moreBlock (C : FoldData) (p : BlockPhase) (b : Bool) (xs seen : Word) :
    C.fTM.step (C.scanning p (b::xs) seen) = some (C.scanning p xs (b::seen)) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moveBlock (C : FoldData) (p : BlockPhase) (xs : Word) :
    (flip bind C.fTM.step)^[xs.length+1] (some (C.scanning p xs [])) =
      some (C.afterBlock p xs.reverse) := by
  simpa only [List.append_nil] using reverseScan C.fTM.step (C.scanning p) (C.afterBlock p)
    (C.finishBlock p) (fun b ys acc => C.moreBlock p b ys acc) xs []
private theorem callBlock {M : FinTM2} {X : Type} {host : X → Option X}
    (embed : M.Cfg → X) (simulate : ∀ n a b,
      (flip bind M.step)^[n] (some a) = some b →
      (flip bind host)^[n] (some (embed a)) = some (embed b))
    {u v clock} (run : TM2OutputsInTime M u (some v) clock) {entry ret : X}
    (enter : entry = embed (initList M u)) (leave : embed (haltList M v) = ret) :
    (flip bind host)^[run.steps] (some entry) = some ret := by
  rw [enter,← leave]
  exact simulate _ _ _ run.evals_in_steps

private theorem joinBlock {X : Type} {f : X → Option X} {x y z : X} {n m : ℕ}
    (a : (flip bind f)^[n] (some x) = some y) (b : (flip bind f)^[m] (some y) = some z) :
    (flip bind f)^[m+n] (some x) = some z := by rw [Function.iterate_add_apply,a,b]

private theorem FoldData.callInit (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmI (u.map C.inI.invFun) (some (v.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.loadInit t a) u)) =
      some (C.scanning (.readInit t a) v []) := by
  let base := (C.afterBlock (.loadInit t a) u).stk
  refine callBlock (C.embedI (.inl 2) none C.tmS.initialState base)
    (fold_sim_tmI C C.fStmt (fun _ => rfl) none C.tmS.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private theorem FoldData.callStep (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmS (u.map C.inS.invFun) (some (v.map C.outS.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.restoreContext t u) a)) =
      some (C.scanning (.readStep t a) v []) := by
  let base := (C.afterBlock (.restoreContext t u) a).stk
  refine callBlock (C.embedS (.inl 9) none C.tmI.initialState base)
    (fold_sim_tmS C C.fStmt (fun _ => rfl) none C.tmI.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private def FoldData.loopCfg (C : FoldData) (a t b : Word) :=
  C.frame (some (.inl 3)) t a.reverse b.reverse [] []

private theorem FoldData.beginFold (C : FoldData) (a gs b : Word) {clock}
    (run : TM2OutputsInTime C.tmI (a.map C.inI.invFun) (some (b.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[b.length+1 + (run.steps + (a.reverse.length+1 + (a.length+1)))]
      (some (initList C.fTM (delimit a ++ gs))) = some (C.loopCfg a gs b) := by
  have h0 := C.moveBlock (.saveContext gs) a
  have h1 := C.moveBlock (.loadInit gs a.reverse) a.reverse
  have h2 := C.moveBlock (.readInit gs a.reverse) b
  have hi := C.callInit gs a.reverse a b run
  simp only [List.reverse_reverse] at h1
  have start : initList C.fTM (delimit a ++ gs) = C.scanning (.saveContext gs) a [] := by
    apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (i|i|i)
    · fin_cases i <;> rfl
    all_goals simp [initList,FoldData.fTM,FoldData.scanning,FoldData.frame,PortBlock.stacks]
  rw [start]
  apply joinBlock (b:=h2)
  apply joinBlock (b:=hi)
  apply joinBlock h0
  convert h1 using 3
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmI.k₀
  · subst j; simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.afterBlock,FoldData.scanning,FoldData.frame,
    PortBlock.stacks,initList,h]

private theorem word_delimit (s tail : Word) :
    s.flatMap (fun b => [true,b]) ++ false :: tail = delimit s ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]

private theorem word_pair_delimit (s acc tail : Word) :
    s.flatMap (fun b => [true,true,true,b]) ++ true::false::(delimit acc ++ tail) =
      delimit (delimit s ++ acc) ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]
private theorem FoldData.idleStep (C : FoldData) (l : Option C.FΛ) (a b c d e : Word) :
    C.frame l a b c d e .idle (.input []) = C.frame l a b c d e := by
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmS.k₀
  · subst j; simp [FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.frame,PortBlock.stacks,initList,h]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : Word)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (run : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B')) (4*N+2*M+8+ps.eval (5*N+2*M+3))) := by
  have openBlock : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.scanning (.takeItem rem A.reverse B.reverse) G []) := by
    rw [Function.iterate_one,flip_bind_some]
    cases G <;> rfl
  let inp := delimit (delimit A ++ B) ++ G
  have take := C.moveBlock (.takeItem rem A.reverse B.reverse) G
  have item := C.moveBlock (.loadItem rem A.reverse B.reverse) G.reverse
  have acc := C.moveBlock (.loadAcc rem A.reverse (false::G)) B.reverse
  have ctx := C.moveBlock (.loadContext rem (true::false::(delimit B ++ G))) A.reverse
  have restore := C.moveBlock (.restoreContext rem inp) A
  have call := C.callStep rem A.reverse inp B' run
  have read := C.moveBlock (.readStep rem A.reverse) B'
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse,List.flatMap_nil,
    List.nil_append,word_delimit,word_pair_delimit,FoldData.idleStep] at take item acc ctx restore call read
  have chain := joinBlock (joinBlock (joinBlock (joinBlock (joinBlock (joinBlock
    (joinBlock openBlock take) item) acc) ctx) restore) call) read
  refine ⟨⟨⟨_,chain⟩,?_⟩⟩
  have size : inp.length ≤ 5*N+2*M+3 := by simp only [inp,List.length_append,length_delimit]; omega
  have bound := run.steps_le_m.trans (poly_eval_mono ps size)
  simp only [List.length_reverse]; omega

private theorem FoldData.endFold (C : FoldData) (a b : Word) :
    (flip bind C.fTM.step)^[b.reverse.length+1 + (a.reverse.length+1+1)]
      (some (C.loopCfg a [] b)) = some (haltList C.fTM b) := by
  have firstStep : (flip bind C.fTM.step)^[1] (some (C.loopCfg a [] b)) =
      some (C.scanning (.clearContext b.reverse) a.reverse []) := by rfl
  have clear := C.moveBlock (.clearContext b.reverse) a.reverse
  have copyOut := C.moveBlock .giveResult b.reverse
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse] at clear copyOut
  have chain := joinBlock (joinBlock firstStep clear) copyOut
  refine chain.trans (congrArg some ?_)
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (i|i|i)
  · fin_cases i <;> rfl
  all_goals simp [FoldData.frame,PortBlock.stacks,haltList,FoldData.fTM]
theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi⟩
  rcases hstep with ⟨Ms⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let B₀ := bitEncode (init a)
      have runI : TM2OutputsInTime C.tmI (A.map C.inI.invFun) (some (B₀.map C.outI.invFun))
          (Mi.time.eval A.length) := Mi.outputsFun a
      have initCost := runI.steps_le_m.trans (poly_eval_mono Mi.time hA_le)
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      let eInit : EvalsToInTime C.fTM.step (initList C.fTM (delimit A ++ GS))
          (some (C.loopCfg A GS B₀)) (2*N+M+3+Mi.time.eval N) :=
        ⟨⟨_, C.beginFold A GS B₀ runI⟩, by simp only [List.length_reverse]; omega⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N+M+3) := ⟨⟨_,C.endFold A B_fin⟩, by simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }⟩
/-- Composition uses the fold controller's two component banks. After reading the
initializer's output it sends that word directly to the second component. -/
private def FoldData.pipeStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .inl 3 =>
    .pop (.inl 2) (fun v o => (o,v.2))
      (.branch (fun v => v.1.isSome)
        (.push (.inr (.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 3))))
        (.goto (fun _ => .inr (.inr C.tmS.main))))
  | .inl 9 => .halt
  | l => C.fStmt l

private abbrev FoldData.pipeTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := .inr (.inl C.tmI.k₀)
  k₁ := .inr (.inr C.tmS.k₁)
  Γ := C.fΓ
  Λ := C.FΛ
  main := .inr (.inl C.tmI.main)
  σ := C.Fσ
  initialState := C.initVar
  Γk₀Fin := C.tmI.Γk₀Fin
  m := C.pipeStmt

private def FoldData.loading (C : FoldData) (xs seen : Word) :=
  C.frame (some (.inl 3)) [] [] xs [] [] .idle (.input seen)

private theorem FoldData.pipeCopy (C : FoldData) (w : Word) :
    (flip bind C.pipeTM.step)^[w.reverse.length+1 + (w.length+1)]
      (some (C.scanning (.readInit [] []) w [])) = some (C.afterBlock (.restoreContext [] w) []) := by
  have read := reverseScan C.pipeTM.step (C.scanning (.readInit [] [])) (C.afterBlock (.readInit [] []))
    (C.finishBlock (.readInit [] [])) (C.moreBlock (.readInit [] [])) w []
  have send := reverseScan C.pipeTM.step C.loading (fun bits => C.afterBlock (.restoreContext [] bits) [])
    (by
      intro seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
        initList,FoldData.pipeStmt,TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j) <;> rfl)
    (by
      intro b xs seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.frame,PortBlock.stacks,initList,FoldData.pipeStmt,
        TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j)
      · fin_cases j <;> rfl
      · rfl
      · by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]))
    w.reverse []
  simp only [FoldData.afterBlock,FoldData.scanning,FoldData.loading,List.reverse_reverse,List.append_nil,
    FoldData.idleStep] at read send ⊢
  exact joinBlock read send

theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let C : FoldData := ⟨F.tm,G.tm,F.inputAlphabet,F.outputAlphabet,G.inputAlphabet,G.outputAlphabet⟩
  let P := Polynomial.X + F.time * Polynomial.C (maxPushes F.tm)
  refine ⟨{
    tm := C.pipeTM
    inputAlphabet := F.inputAlphabet
    outputAlphabet := G.outputAlphabet
    time := F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P
    outputsFun := fun x => ?_
  }⟩
  let u := bitEncode x
  let w := bitEncode (f x)
  let v := bitEncode (g (f x))
  let rf := F.outputsFun x
  let rg := G.outputsFun (f x)
  have outSize := evals_stk_length_le F.tm rf.steps _ _ rf.evals_in_steps F.tm.k₁
  rw [haltList_stk_k1,List.length_map] at outSize
  have inputSize := initList_stk_length_le F.tm (u.map F.inputAlphabet.invFun) F.tm.k₁
  rw [List.length_map] at inputSize
  have limF := rf.steps_le_m
  have size : w.length ≤ P.eval u.length := by
    have h := Nat.mul_le_mul_right (maxPushes F.tm) limF
    simp only [P,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    change w.length ≤ _ at outSize
    change rf.steps * maxPushes F.tm ≤ F.time.eval u.length * maxPushes F.tm at h
    exact outSize.trans (Nat.add_le_add inputSize h)
  have limG := rg.steps_le_m.trans (poly_eval_mono G.time size)
  let blank : ∀ k : C.FK, List (C.fΓ k) := fun _ => []
  have firstRun : (flip bind C.pipeTM.step)^[rf.steps] (some (initList C.pipeTM (u.map C.inI.invFun))) =
      some (C.scanning (.readInit [] []) w []) := by
    refine callBlock (C.embedI (.inl 2) none C.tmS.initialState blank)
      (fold_sim_tmI C C.pipeStmt (fun _ => rfl) none C.tmS.initialState blank) rf ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j)
    all_goals solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [FoldData.pipeTM,initList,FoldData.embedI,blank,C,u] | simp [FoldData.pipeTM,initList,FoldData.embedI,blank,h]))
      | (simp [FoldData.pipeTM,initList,FoldData.embedI,blank]; split <;> rfl)
  have secondRun :
      (flip bind C.pipeTM.step)^[rg.steps] (some (C.afterBlock (.restoreContext [] w) [])) =
        some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) := by
    refine callBlock (C.embedS (.inl 9) none C.tmI.initialState blank)
      (fold_sim_tmS C C.pipeStmt (fun _ => rfl) none C.tmI.initialState blank) rg ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j) <;> first | rfl | (fin_cases j <;> rfl)
  have halt : (flip bind C.pipeTM.step)^[1] (some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v))) =
      some (haltList C.pipeTM (v.map C.outS.invFun)) := by
    rw [Function.iterate_one]
    change TM2.step C.pipeStmt (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) = _
    change some (C.frame none [] [] [] [] [] .idle (.output v)) = _
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (j|j|j) <;> solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmS.k₁ <;> simp [FoldData.frame,FoldData.pipeTM,haltList,PortBlock.stacks,h])
  have total := joinBlock (joinBlock (joinBlock firstRun (C.pipeCopy w)) secondRun) halt
  refine ⟨⟨_,total⟩,?_⟩
  change rf.steps ≤ F.time.eval u.length at limF
  change rg.steps ≤ G.time.eval (P.eval u.length) at limG
  change _ ≤ (F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P).eval u.length
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,List.length_reverse]
  omega
end PolyTimeLib
namespace PolyTimeRatLib
open ComplexityTheory BitstringEncoding Turing Computability
theorem isPolyTime_of_bitEncode_eq_cod {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hg : IsPolyTime g)
    (h : ∀ a, bitEncode (f a) = bitEncode (g a)) : IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun a
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [h a]
  exact hout
end PolyTimeRatLib
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
/-- The raw accumulator of the one-element contextual fold has the identity encoding. -/
private structure RawWord where
  bits : List Bool

local instance : BitstringEncoding RawWord where
  encode := RawWord.bits
  decode := fun bs => some ⟨bs⟩
  decode_encode := fun _ => rfl

private lemma outputSize {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    ∃ P : Polynomial ℕ, ∀ x, (bitEncode (f x)).length ≤ P.eval (bitEncode x).length := by
  obtain ⟨M⟩ := hf
  refine ⟨Polynomial.X + M.time * Polynomial.C (maxPushes M.tm), fun x => ?_⟩
  let run := M.outputsFun x
  have h := evals_stk_length_le M.tm run.steps _ _ run.evals_in_steps M.tm.k₁
  rw [haltList_stk_k1, List.length_map] at h
  have h₀ := initList_stk_length_le M.tm ((bitEncode x).map M.inputAlphabet.invFun) M.tm.k₁
  rw [List.length_map] at h₀
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  exact h.trans (Nat.add_le_add h₀ (Nat.mul_le_mul_right _ run.steps_le_m))

/-- Use one iteration to concatenate the self-delimited context and the encoded result.
For arbitrary loop inputs each additional iteration prepends exactly one context block. -/
theorem isPolyTime_pairId {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) : IsPolyTime (fun x => (x, f x)) := by
  let init (x : α) : RawWord := ⟨bitEncode (f x)⟩
  let step (s : (α × RawWord) × Bool) : RawWord := ⟨bitEncode s.1⟩
  have hi : IsPolyTime init := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod hf (fun _ => rfl)
  have hs : IsPolyTime step := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod
    (isPolyTime_fst (α:=α × RawWord) (β:=Bool)) (fun _ => rfl)
  obtain ⟨P,hP⟩ := outputSize hf
  have cost := isPolyTime_foldlCtx hi hs (P + Polynomial.X * Polynomial.X) (by
    intro x done rem
    have size (xs : List Bool) (v : RawWord) :
        (xs.foldl (fun b g => step ((x,b),g)) v).bits.length =
          v.bits.length + xs.length * (delimit (bitEncode x)).length := by
      induction xs generalizing v with
      | nil => simp
      | cons a xs ih =>
        rw [List.foldl_cons, ih]
        simp only [step,bitEncode_pair,List.length_append,List.length_cons,Nat.succ_mul]
        change _ + v.bits.length + _ = _
        omega
    let N := (bitEncode (x,done ++ rem)).length
    have hd : (delimit (bitEncode x)).length ≤ N := by simp [N,bitEncode_pair]
    have hx : (bitEncode x).length ≤ N := by rw [length_delimit] at hd; omega
    have hn := list_length_le_bitEncode_length (done ++ rem)
    have hn' : done.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append] at *
      omega
    change (done.foldl _ (init x)).bits.length ≤ _
    rw [size,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]
    exact Nat.add_le_add ((hP x).trans (poly_eval_mono P hx)) (Nat.mul_le_mul hn' hd))
  have tagged : IsPolyTime (fun x : α => (x,[false])) :=
    delimitedOutput true (fun x => (x,[false])) (fun _ => rfl)
  exact PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod (isPolyTime_comp tagged cost) (fun _ => rfl)
theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst
/-- Apply a binary machine to two independently computed values. -/
theorem combineP {A B C D : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] [BitstringEncoding D] {f : A → B} {g : A → C} {op : B × C → D}
    (hf : IsPolyTime f) (hg : IsPolyTime g) (hop : IsPolyTime op) :
    IsPolyTime (fun a => op (f a,g a)) := isPolyTime_comp (isPolyTime_pair hf hg) hop

/-- A true input bit emits a one-element list. A false bit emits the empty list. -/
private abbrev flagTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ := .pop () (fun _ b => b.getD false) (.branch id
    (.load (fun _ => false) (.push () (fun _ => false) (.push () (fun _ => false)
      (.push () (fun _ => true) .halt)))) .halt)

private theorem flagP : IsPolyTime (fun b : Bool => if b then [false] else []) := by
  refine ⟨{ tm := flagTM, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
            time := 1, outputsFun := fun b => ⟨⟨1,?_⟩,by simp⟩ }⟩
  cases b <;> rfl

/-- With zero flags the accumulator is the second input. Every flag replaces it
with the first input. Thus one bounded contextual fold selects between them. -/
theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  let step (p : ((β × β) × β) × Bool) := p.1.1.1
  have hs : IsPolyTime step := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have fold := isPolyTime_foldlCtx (init:=@Prod.snd β β) isPolyTime_snd hs Polynomial.X (by
    intro x done rem
    obtain ⟨u,v⟩ := x
    have mem (xs : List Bool) (v : β) :
        xs.foldl (fun b g => step (((u,v),b),g)) v = v ∨
        xs.foldl (fun b g => step (((u,v),b),g)) v = u := by
      cases xs with
      | nil => exact Or.inl rfl
      | cons a t =>
        right
        change t.foldl (fun _ _ => u) u = u
        induction t with
        | nil => rfl
        | cons a t ih => exact ih
    rcases mem done v with h | h <;> rw [h] <;>
      simp only [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit] <;> omega)
  have run := combineP (isPolyTime_snd (α:=Bool) (β:=β × β))
    (isPolyTime_comp isPolyTime_fst flagP) fold
  convert run using 1
  funext ⟨b,u,v⟩
  cases b <;> rfl
theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  combineP hc (isPolyTime_pair ht he) isPolyTime_select
private theorem consP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) :=
  PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod isPolyTime_id (fun _ => rfl)

private theorem reverseOntoP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.2.reverse ++ p.1) := by
  let step (p : (List α × List α) × α) := p.2 :: p.1.2
  have hs : IsPolyTime step := combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) consP
  have act (xs acc : List α) : xs.foldl (fun v a => a :: v) acc = xs.reverse ++ acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons a l ih => simp [ih, List.append_assoc]
  have rev (xs : List α) : (bitEncode xs.reverse).length = (bitEncode xs).length := by
    induction xs with
    | nil => rfl
    | cons a l ih =>
      simp only [List.reverse_cons,bitEncode_append,bitEncode_cons,bitEncode_nil,List.length_nil,List.length_append,ih]
      omega
  have fold := isPolyTime_foldlCtx (init:=id (α:=List α)) isPolyTime_id hs Polynomial.X (by
    intro x done rem
    change (bitEncode (done.foldl (fun v a => a :: v) x)).length ≤ _
    rw [act]
    simp only [bitEncode_append,List.length_append,rev,Polynomial.eval_X,bitEncode_pair,length_delimit]
    omega)
  simpa only [step,act,id_eq] using fold

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  have rev := combineP (isPolyTime_const ([] : List α))
    (isPolyTime_fst (α:=List α) (β:=List α)) reverseOntoP
  simpa only [List.append_nil,List.reverse_reverse] using
    combineP isPolyTime_snd rev reverseOntoP
private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
/-- Concatenate a polynomial-size output for each item, retaining a shared context. -/
private theorem collectWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → List γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.flatMap (fun b => f (z.1,b))) := by
  obtain ⟨P,hP⟩ := outputSize hf
  have step : IsPolyTime (fun z : (α × List γ) × β => z.1.2 ++ f (z.1.1,z.2)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd hf) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const ([] : List γ)) step (Polynomial.X * P) (by
    intro a used rest
    change (bitEncode (used.foldl (fun acc b => acc ++ f (a,b)) [])).length ≤ _
    rw [foldl_append_flatMap (fun b => f (a,b)),List.nil_append]
    let N := (bitEncode (a,used++rest)).length
    have sub (b) (hb : b ∈ used) : (bitEncode (a,b)).length ≤ N := by
      have h := elem_bitEncode_le_list_bitEncode (List.mem_append_left rest hb)
      simp only [N,bitEncode_pair,List.length_append]
      omega
    have bound (xs : List β) (inside : ∀ b ∈ xs, b ∈ used) :
        (bitEncode (xs.flatMap (fun b => f (a,b)))).length ≤ xs.length * P.eval N := by
      induction xs with
      | nil => simp [bitEncode_nil]
      | cons b xs ih =>
        have one := (hP (a,b)).trans (poly_eval_mono P (sub b (inside b List.mem_cons_self)))
        have tail := ih (fun c hc => inside c (List.mem_cons_of_mem _ hc))
        simpa only [List.flatMap_cons,bitEncode_append,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add one tail
    have len := list_length_le_bitEncode_length (used++rest)
    have small : used.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append]
      rw [List.length_append] at len
      omega
    simpa only [Polynomial.eval_mul,Polynomial.eval_X] using
      (bound used (fun _ h => h)).trans (Nat.mul_le_mul_right _ small))
  change IsPolyTime (fun z : α × List β => z.2.foldl (fun acc b => acc ++ f (z.1,b)) []) at fold
  simpa only [foldl_append_flatMap,List.nil_append] using fold

private theorem mapWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.map (fun b => f (z.1,b))) := by
  have singleton (a : α) (l : List β) : l.flatMap (fun b => [f (a,b)]) = l.map (fun b => f (a,b)) := by
    induction l with
    | nil => rfl
    | cons b bs ih => simp [ih]
  simpa only [singleton] using collectWithContext (isPolyTime_comp hf isPolyTime_singleton)

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) : IsPolyTime (fun xs : List α => xs.map g) :=
  isPolyTime_comp (f:=fun xs : List α => (false,xs)) (g:=fun z : Bool × List α => z.2.map g)
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) (mapWithContext (isPolyTime_comp (isPolyTime_snd (α:=Bool)) hg))

def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs
private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl
lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h
lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl
private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega
lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm
private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)
private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega
private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h
private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]
private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])
lemma encodeNat_zero : encodeNat 0 = [] := rfl
private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm
lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega
lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega
lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega
private lemma ofBitsLE_replicate_false_append (k : ℕ) (bs : List Bool) :
    ofBitsLE (List.replicate k false ++ bs) = 2 ^ k * ofBitsLE bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBitsLE, Bool.toNat_false, zero_add, ih,
      Nat.pow_succ]
    ring
private lemma getLast?_append_of_ne_nil {α : Type*} (xs : List α) {ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, getLast?_cons_nonempty _ (List.append_ne_nil_of_right_ne_nil xs hys), ih]
private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys
private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)
private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)
private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  apply reverseScan addNatTM.step (fun xs acc => mkAddCfg (some 0) false (delimit xs ++ rest) acc []) (fun acc => mkAddCfg (some 1) false rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 1) false s0 zs acc) (fun acc => mkAddCfg (some 2) false s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]
private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 3) false acc zs []) (fun acc => mkAddCfg none false acc [] [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega
theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private abbrev bitsMSBTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)
private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl
private theorem readBitsP {α : Type} [BitstringEncoding α] : IsPolyTime (fun x : α => (bitEncode x).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }⟩
  let X := bitEncode n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := readBitsP
private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0
private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]
private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega
private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)
theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    combineP hAcc2 hAddA isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    isPolyTime_pair isPolyTime_fst hMSB2
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp
private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys
private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits,ofBitsLE]
    | cons y ys ih =>
      cases y <;> simp only [leBits,Bool.false_beq,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,ih.1,ih.2,ofBitsLE,Bool.toNat_false,Bool.toNat_true] <;>
        constructor <;> apply decide_eq_decide.mpr <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases x <;> simp [leBits, (ih []).1, (ih []).2, ofBitsLE]
    | cons y ys =>
      cases x <;> cases y <;> simp [leBits, (ih ys).1, (ih ys).2, ofBitsLE] <;> omega
private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))
private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  apply reverseScan leNatTM.step (fun xs acc => mkLeCfg (some 0) true (delimit xs ++ rest) acc []) (fun acc => mkLeCfg (some 1) true rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan leNatTM.step (fun zs acc => mkLeCfg (some 1) true s0 zs acc) (fun acc => mkLeCfg (some 2) true s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]
theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private lemma sumWordBound (xs : List ℕ) : xs.sum < 2^(bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    have digit := ofBitsLE_lt_two_pow (encodeNat a)
    rw [ofBitsLE_encodeNat] at digit
    let n := (bitEncode a).length
    let m := (bitEncode xs).length
    have hn : 2^n ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm : 2^m ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    change a < 2^n at digit
    change xs.sum < 2^m at ih
    rw [List.sum_cons,bitEncode_cons,List.length_append,length_delimit]
    change a + xs.sum < 2 ^ (2*n+1+m)
    rw [show 2*n+1+m = (2*n+m)+1 by omega, pow_succ]
    omega

theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  have step := combineP (isPolyTime_comp (isPolyTime_fst (α:=Bool × ℕ) (β:=ℕ)) isPolyTime_snd) isPolyTime_snd
    isPolyTime_addNat
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) (0:ℕ)) step Polynomial.X (by
    intro a used rest
    change (encodeNat (used.foldl (·+·) 0)).length ≤ _
    rw [← List.sum_eq_foldl]
    apply (encodeNat_length_le_of_lt_two_pow _ _ (sumWordBound used)).trans
    simp [bitEncode_pair,bitEncode_append]
    omega)
  simpa only [← List.sum_eq_foldl,id_eq] using
    combineP (isPolyTime_const false) (isPolyTime_id (α:=List ℕ)) fold
theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1
theorem isPolyTime_unaryBitLenSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) := by
  have bits := isPolyTime_comp (readBitsP (α:=α)) (isPolyTime_map (isPolyTime_const (α:=Bool) true))
  simpa only [List.map_const',List.length_reverse,List.replicate_succ] using
    combineP (isPolyTime_const true) bits consP
private lemma encodeNat_two_pow (m : ℕ) :
    encodeNat (2 ^ m) = List.replicate m false ++ [true] := by
  apply encodeNat_eq_of_ofBitsLE
  · right
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · rw [ofBitsLE_replicate_false_append, ofBitsLE, ofBitsLE, Bool.toNat_true, mul_zero, add_zero,
      mul_one]
theorem isPolyTime_pow2Len : IsPolyTime (fun us : List Bool => 2 ^ us.length) := by
  let upd (p : (Bool × ℕ) × Bool) := p.1.2 + p.1.2
  have acc := isPolyTime_comp (isPolyTime_fst (α:=Bool × ℕ) (β:=Bool)) isPolyTime_snd
  have hu : IsPolyTime upd := combineP acc acc isPolyTime_addNat
  have val (xs : List Bool) (n : ℕ) : xs.foldl (fun v _ => v+v) n = n * 2^xs.length := by
    induction xs generalizing n with
    | nil => simp
    | cons a t ih => simp [ih,pow_succ]; ring
  have fold := isPolyTime_foldlCtx (init:=fun _ : Bool => 1) (isPolyTime_const 1) hu
    (Polynomial.X + 1) (by
      intro x done rem
      change (bitEncode (done.foldl (fun v _ => v+v) 1)).length ≤ _
      rw [val,one_mul,bitEncode_nat_eq,encodeNat_two_pow]
      have h := list_length_le_bitEncode_length (done ++ rem)
      simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,bitEncode_pair] at *
      omega)
  simpa only [upd,val,one_mul,id_eq] using
    combineP (isPolyTime_const false) isPolyTime_id fold
def revPows : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: revPows k
private lemma foldl_build_revPows (bs : List Bool) :
    bs.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ)) =
      (2 ^ bs.length, revPows bs.length) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
      List.length_singleton, revPows, List.singleton_append, Nat.pow_succ]
    congr 1
    omega
private lemma bitEncode_revPows_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (revPows k)).length ≤ k * (2 * N + 3) := by
  induction k with
  | zero => simp [revPows, bitEncode_nil]
  | succ k ih =>
    rw [revPows, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton,
      Nat.succ_mul]
    have h1 := ih (by omega)
    nlinarith
theorem isPolyTime_powersDesc : IsPolyTime (fun n : ℕ => revPows (encodeNat n).length) := by
  let B : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  have hDouble : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => q.1.2.1 + q.1.2.1) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
      isPolyTime_addNat
  have hCons : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => [q.1.2.1] ++ q.1.2.2) :=
    combineP (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_singleton)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_append
  have hStep := isPolyTime_pair hDouble hCons
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((1 : ℕ), ([] : List ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    rw [foldl_build_revPows, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrev := bitEncode_revPows_len done.length N hdone_len
    have hmul : done.length * (2 * N + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun n : ℕ => (false, (encodeNat n).reverse)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_bitsMSB
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun n : ℕ =>
      (((encodeNat n).reverse).foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2))
        ((1 : ℕ), ([] : List ℕ))).2) =
      (fun n : ℕ => revPows (encodeNat n).length) := by
    funext n
    rw [foldl_build_revPows, List.length_reverse]
  exact heq ▸ hComp
end PolyTimeLib
namespace PolyTimeRatLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib
theorem isPolyTime_of_bitEncode_eq_dom {α δ β : Type}
    [BitstringEncoding α] [BitstringEncoding δ] [BitstringEncoding β]
    {f : α → β} {g : δ → β} {enc : α → δ} (hg : IsPolyTime g)
    (he : ∀ a, bitEncode (enc a) = bitEncode a) (hf : ∀ a, f a = g (enc a)) :
    IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun (enc a)
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [← he a, hf a]
  exact hout
theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.mapWithContext hg)

theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.collectWithContext hh)

theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  have h1 : IsPolyTime (fun b : Bool => if b then false else true) :=
    isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)
  have heq : (fun b : Bool => if b then false else true) = (fun b : Bool => !b) := by
    funext b; cases b <;> rfl
  exact heq ▸ h1
theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then true else p.2) :=
    isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd
  have heq : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p : Bool × Bool => p.1 || p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    combineP isPolyTime_leNat
        (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leNat)
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1
lemma encodeNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  rcases encodeNat_canonical m with hm0 | hmlast
  · rw [hm0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hmlast
    rw [ofBitsLE_encodeNat] at h1
    have h2 := ofBitsLE_lt_two_pow (encodeNat n)
    rw [ofBitsLE_encodeNat] at h2
    have hne : (encodeNat m).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_iff.mpr (getLast?_ne_nil hmlast))
    have hlt : (encodeNat m).length - 1 < (encodeNat n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (le_trans h1 h) h2)
    omega
/-- Read a bounded natural answer one binary digit at a time. Only queries at
positive candidates have to agree with the cutoff; this includes truncation at zero. -/
private theorem cutoffNatP (value : ℕ × ℕ → ℕ) (small : ∀ a, value a ≤ a.1)
    (test : (ℕ × ℕ) × ℕ → Bool) (ht : IsPolyTime test)
    (cut : ∀ a q, 0 < q → (test (a,q) = true ↔ q ≤ value a)) : IsPolyTime value := by
  let advance (a : ℕ × ℕ) (r p : ℕ) := if test (a,r+p) then r+p else r
  have bounded (a) (xs : List ℕ) (r) (hr : r ≤ value a) : xs.foldl (advance a) r ≤ value a := by
    induction xs generalizing r with
    | nil => exact hr
    | cons p xs ih =>
      apply ih
      dsimp only [advance]
      split
      · rename_i ok
        by_cases pos : 0 < r+p
        · exact (cut a _ pos).mp ok
        · omega
      · exact hr
  have digits (a) (k r) (lo : r ≤ value a) (hi : value a < r+2^k) :
      (revPows k).foldl (advance a) r = value a := by
    induction k generalizing r with
    | zero => simp only [pow_zero] at hi; change r = value a; omega
    | succ k ih =>
      rw [revPows,List.foldl_cons]
      have pos : 0 < r+2^k := by positivity
      have testEq := cut a _ pos
      rw [Nat.pow_succ] at hi
      dsimp only [advance]
      split
      · rename_i h
        have lower := testEq.mp h
        apply ih <;> omega
      · rename_i h
        have upper := mt testEq.mpr h
        apply ih <;> omega
  have cand : IsPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.2+z.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_addNat
  have step : IsPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => advance z.1.1 z.1.2 z.2) :=
    isPolyTime_ite (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) cand ht)
      cand (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have fold := isPolyTime_foldlCtx (init:=fun _ : ℕ × ℕ => 0) (isPolyTime_const 0) step Polynomial.X (by
    intro a used rest
    have bound := bounded a used 0 (Nat.zero_le _)
    have len := encodeNat_length_mono (bound.trans (small a))
    change (encodeNat (used.foldl (advance a) 0)).length ≤ _
    obtain ⟨x,y⟩ := a
    change _ ≤ (encodeNat x).length at len
    simp only [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit,bitEncode_nat_eq]
    omega)
  have pows := isPolyTime_comp (isPolyTime_fst (α:=ℕ) (β:=ℕ)) isPolyTime_powersDesc
  have computed := combineP isPolyTime_id pows fold
  convert computed using 1
  funext a
  have hi := ofBitsLE_lt_two_pow (encodeNat a.1)
  rw [ofBitsLE_encodeNat] at hi
  exact (digits a _ 0 (Nat.zero_le _) (by simpa using (small a).trans_lt hi)).symm

theorem isPolyTime_subNat : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  apply cutoffNatP _ (fun a => Nat.sub_le ..) (fun z => decide (z.1.2+z.2 ≤ z.1.1))
  · exact combineP (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_addNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_leNat
  · intro a q pos
    simp only [decide_eq_true_eq]
    omega

theorem isPolyTime_divNat : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) := by
  apply cutoffNatP _ (fun a => Nat.div_le_self ..)
    (fun z => decide (0 < z.1.2) && decide (z.2*z.1.2 ≤ z.1.1))
  · have divisor : IsPolyTime (fun z : (ℕ × ℕ) × ℕ => z.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have nonzero := combineP (isPolyTime_const 1) divisor isPolyTime_leNat
    exact combineP nonzero (combineP (combineP isPolyTime_snd divisor isPolyTime_mulNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_leNat) isPolyTime_and
  · intro a q pos
    by_cases h : 0 < a.2
    · simp [h,Nat.le_div_iff_mul_le h]
    · have hz : a.2 = 0 := by omega
      simp [hz,pos.ne']

theorem isPolyTime_modNat : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := by
  simpa only [Nat.mod_eq_sub_mul_div] using
    (combineP (isPolyTime_fst (α:=ℕ) (β:=ℕ))
      (combineP isPolyTime_snd isPolyTime_divNat isPolyTime_mulNat) isPolyTime_subNat)

private def euclidStep (xy : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  if decide (xy.2 = 0) then xy else (xy.2, xy.1 % xy.2)
private lemma euclidStep_zero (x : ℕ) (c : Bool) : euclidStep (x, 0) c = (x, 0) := rfl
private lemma euclidStep_pos {x y : ℕ} (hy : y ≠ 0) (c : Bool) :
    euclidStep (x, y) c = (y, x % y) := by
  simp [euclidStep, hy]
private lemma foldl_euclidStep_inv (a b : ℕ) (xs : List Bool) (x y : ℕ)
    (hgcd : Nat.gcd x y = Nat.gcd a b) (hmax : x ≤ max a b ∧ y ≤ max a b) :
    let res := xs.foldl euclidStep (x, y)
    Nat.gcd res.1 res.2 = Nat.gcd a b ∧ res.1 ≤ max a b ∧ res.2 ≤ max a b := by
  induction xs generalizing x y with
  | nil => exact ⟨hgcd, hmax⟩
  | cons c xs ih =>
    simp only [List.foldl_cons]
    by_cases hy : y = 0
    · subst hy
      rw [euclidStep_zero]
      exact ih x 0 hgcd hmax
    · rw [euclidStep_pos hy]
      apply ih
      · rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]
        exact hgcd
      · exact ⟨hmax.2, le_trans (Nat.mod_le x y) hmax.1⟩
/-- After two Euclidean steps, the second coordinate is at most half its previous value. -/
private lemma euclid_halves (x y : ℕ) (c d : Bool) :
    2 * (euclidStep (euclidStep (x,y) c) d).2 ≤ y := by
  rcases Nat.eq_zero_or_pos y with rfl | pos
  · simp only [euclidStep_zero, Nat.mul_zero, le_refl]
  rw [euclidStep_pos pos.ne']
  by_cases h : x % y = 0
  · simp [h,euclidStep_zero]
  rw [euclidStep_pos h]
  have rlt := Nat.mod_lt x pos
  have small := Nat.mod_lt y (Nat.pos_of_ne_zero h)
  have q := Nat.div_add_mod y (x%y)
  have one : 1 ≤ y / (x%y) := Nat.div_pos rlt.le (Nat.pos_of_ne_zero h)
  have room := Nat.mul_le_mul_left (x%y) one
  change 2 * (y % (x % y)) ≤ y
  omega

private lemma euclid_terminal (xs : List Bool) (x y k : ℕ) (val : y < 2^k)
    (fuel : 2*k ≤ xs.length) : (xs.foldl euclidStep (x,y)).2 = 0 := by
  induction k generalizing xs x y with
  | zero =>
    have : y = 0 := by simpa using val
    subst y
    induction xs with
    | nil => rfl
    | cons c l ih => simpa only [List.foldl_cons,euclidStep_zero] using ih (by omega)
  | succ k ih =>
    rcases xs with _ | ⟨c,_ | ⟨d,xs⟩⟩
    · simp at fuel
    · simp only [List.length_cons,List.length_nil] at fuel; omega
    have half := euclid_halves x y c d
    rw [Nat.pow_succ] at val
    rw [List.foldl_cons,List.foldl_cons]
    let z := euclidStep (euclidStep (x,y) c) d
    have shrunk : z.2 < 2^k := by change (euclidStep (euclidStep (x,y) c) d).2 < 2^k; omega
    exact ih xs z.1 z.2 shrunk (by simp only [List.length_cons] at fuel; omega)

theorem isPolyTime_gcdNat : IsPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := by
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => decide (q.1.2.2 = 0)) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const 0)
      isPolyTime_eqNat
  have hXY : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hNext : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool =>
      (q.1.2.2, q.1.2.1 % q.1.2.2)) :=
    isPolyTime_pair
      (isPolyTime_comp hXY isPolyTime_snd)
      (isPolyTime_comp hXY isPolyTime_modNat)
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => euclidStep q.1.2 q.2) :=
    isPolyTime_ite hCond hXY hNext
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2.foldl euclidStep p.1) := by
    refine isPolyTime_foldlCtx isPolyTime_id hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => euclidStep b g) (id ab) = done.foldl euclidStep ab := rfl
    rw [hfold_eq]
    have hinv := foldl_euclidStep_inv ab.1 ab.2 done ab.1 ab.2 rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hlen_max : (encodeNat (max ab.1 ab.2)).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, bitEncode_nat_eq, List.length_append, length_delimit]
      rcases max_choice ab.1 ab.2 with hmax | hmax <;> rw [hmax] <;> omega
    have hlen_ab : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have h1 : (encodeNat (done.foldl euclidStep ab).1).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.1) (le_trans hlen_max hlen_ab)
    have h2 : (encodeNat (done.foldl euclidStep ab).2).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.2) (le_trans hlen_max hlen_ab)
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  let uFn : (ℕ × ℕ) → List Bool := fun ab => List.replicate ((bitEncode ab).length + 1) true
  have huFn : IsPolyTime uFn := isPolyTime_unaryBitLenSucc
  have hLenList : IsPolyTime (fun ab : ℕ × ℕ => uFn ab ++ uFn ab) :=
    isPolyTime_comp (f := fun ab : ℕ × ℕ => (uFn ab, uFn ab)) (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair huFn huFn) isPolyTime_append
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, uFn ab ++ uFn ab)) :=
    isPolyTime_pair isPolyTime_id hLenList
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun ab : ℕ × ℕ => ((uFn ab ++ uFn ab).foldl euclidStep ab).1) =
      (fun ab : ℕ × ℕ => Nat.gcd ab.1 ab.2) := by
    funext ⟨a, b⟩
    set xs := uFn (a, b) ++ uFn (a, b)
    have hinv := foldl_euclidStep_inv a b xs a b rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hzero : (xs.foldl euclidStep (a, b)).2 = 0 := by
      apply euclid_terminal xs a b (encodeNat b).length
      · simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (encodeNat b)
      · simp only [xs,uFn,List.length_append,List.length_replicate,bitEncode_pair,
          length_delimit,bitEncode_nat_eq]
        omega
    rw [← hinv.1, hzero, Nat.gcd_zero_right]
  exact heq ▸ hComp
theorem isPolyTime_intToNat : IsPolyTime Int.toNat :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intNegToNat : IsPolyTime (fun z : ℤ => (-z).toNat) :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intFromPair : IsPolyTime (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => (p.1 - p.2, p.2 - p.1)) :=
    isPolyTime_pair isPolyTime_subNat
      (combineP isPolyTime_snd isPolyTime_fst isPolyTime_subNat)
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro ⟨a, b⟩
  change bitEncode ((((a : ℤ) - (b : ℤ)).toNat, (-((a : ℤ) - (b : ℤ))).toNat)) =
    bitEncode (a - b, b - a)
  congr 1; ext <;> dsimp only <;> omega
theorem isPolyTime_natToInt : IsPolyTime (fun n : ℕ => (n : ℤ)) := by
  have h1 : IsPolyTime (fun n : ℕ => (n, (0 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (0 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro n
  change bitEncode (((n : ℤ).toNat, (-(n : ℤ)).toNat)) = bitEncode (n, (0 : ℕ))
  congr 1; ext <;> dsimp only <;> omega
theorem isPolyTime_negInt : IsPolyTime (fun z : ℤ => -z) := by
  have h1 : IsPolyTime (fun z : ℤ => ((-z).toNat, z.toNat)) :=
    isPolyTime_pair isPolyTime_intNegToNat isPolyTime_intToNat
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((-z).toNat, (-(-z)).toNat)) = bitEncode ((-z).toNat, z.toNat)
  rw [neg_neg]
theorem isPolyTime_addInt : IsPolyTime (fun p : ℤ × ℤ => p.1 + p.2) := by
  have hPos : IsPolyTime (fun p : ℤ × ℤ => p.1.toNat + p.2.toNat) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat)
      isPolyTime_addNat
  have hNeg : IsPolyTime (fun p : ℤ × ℤ => (-p.1).toNat + (-p.2).toNat) :=
    combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat)
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) :=
    combineP hPos hNeg isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) =
      (fun p : ℤ × ℤ => p.1 + p.2) := by
    funext ⟨a, b⟩; omega
  exact heq ▸ h1
theorem isPolyTime_subInt : IsPolyTime (fun p : ℤ × ℤ => p.1 - p.2) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => p.1 + (-p.2)) :=
    combineP isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negInt)
      isPolyTime_addInt
  have heq : (fun p : ℤ × ℤ => p.1 + (-p.2)) = (fun p : ℤ × ℤ => p.1 - p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1
theorem isPolyTime_mulInt : IsPolyTime (fun p : ℤ × ℤ => p.1 * p.2) := by
  let aPos : ℤ × ℤ → ℕ := fun p => p.1.toNat
  let aNeg : ℤ × ℤ → ℕ := fun p => (-p.1).toNat
  let bPos : ℤ × ℤ → ℕ := fun p => p.2.toNat
  let bNeg : ℤ × ℤ → ℕ := fun p => (-p.2).toNat
  have haPos : IsPolyTime aPos := isPolyTime_comp isPolyTime_fst isPolyTime_intToNat
  have haNeg : IsPolyTime aNeg :=
    isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat
  have hbPos : IsPolyTime bPos := isPolyTime_comp isPolyTime_snd isPolyTime_intToNat
  have hbNeg : IsPolyTime bNeg :=
    isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat
  have hPP : IsPolyTime (fun p => aPos p * bPos p) := combineP haPos hbPos isPolyTime_mulNat
  have hNN : IsPolyTime (fun p => aNeg p * bNeg p) := combineP haNeg hbNeg isPolyTime_mulNat
  have hPN : IsPolyTime (fun p => aPos p * bNeg p) := combineP haPos hbNeg isPolyTime_mulNat
  have hNP : IsPolyTime (fun p => aNeg p * bPos p) := combineP haNeg hbPos isPolyTime_mulNat
  have hPos : IsPolyTime (fun p => aPos p * bPos p + aNeg p * bNeg p) :=
    combineP hPP hNN isPolyTime_addNat
  have hNeg : IsPolyTime (fun p => aPos p * bNeg p + aNeg p * bPos p) :=
    combineP hPN hNP isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) :=
    combineP hPos hNeg isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) =
      (fun p : ℤ × ℤ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.toNat : ℤ) - ((-a).toNat : ℤ) := by omega
    have hb : b = (b.toNat : ℤ) - ((-b).toNat : ℤ) := by omega
    conv_rhs => rw [ha, hb]
    push_cast [aPos, aNeg, bPos, bNeg]
    ring
  exact heq ▸ h1
theorem isPolyTime_intNatAbs : IsPolyTime Int.natAbs := by
  have h1 : IsPolyTime (fun z : ℤ => z.toNat + (-z).toNat) :=
    combineP isPolyTime_intToNat isPolyTime_intNegToNat isPolyTime_addNat
  have heq : (fun z : ℤ => z.toNat + (-z).toNat) = Int.natAbs := by
    funext z; omega
  exact heq ▸ h1
theorem isPolyTime_ratNum : IsPolyTime Rat.num :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_ratDen : IsPolyTime Rat.den :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intCastRat : IsPolyTime (fun z : ℤ => (z : ℚ)) := by
  have h1 : IsPolyTime (fun z : ℤ => (z, (1 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (1 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((z : ℚ).num, (z : ℚ).den)) = bitEncode (z, (1 : ℕ))
  simp
theorem isPolyTime_natToRat : IsPolyTime (fun n : ℕ => (n : ℚ)) :=
  isPolyTime_comp (f := fun n : ℕ => (n : ℤ)) (g := fun z : ℤ => (z : ℚ))
    isPolyTime_natToInt isPolyTime_intCastRat
theorem isPolyTime_negRat : IsPolyTime (fun q : ℚ => -q) := by
  have h1 : IsPolyTime (fun q : ℚ => (-q.num, q.den)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_ratNum isPolyTime_negInt) isPolyTime_ratDen
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro q
  change bitEncode (((-q).num, (-q).den)) = bitEncode (-q.num, q.den)
  simp
private lemma rat_div_nat_num_den (z : ℤ) (d : ℕ) (hd : d ≠ 0) :
    let g := Nat.gcd z.natAbs d
    let qNum : ℤ := if (-z).toNat = 0 then ((z.toNat / g : ℕ) : ℤ) else -(((-z).toNat / g : ℕ) : ℤ)
    let qDen : ℕ := d / g
    ((z : ℚ) / (d : ℚ)).num = qNum ∧ ((z : ℚ) / (d : ℚ)).den = qDen := by
  rw [← Rat.mkRat_eq_div, Rat.num_mkRat, Rat.den_mkRat, Nat.gcd_comm d, if_neg hd, if_neg hd]
  refine ⟨?_,rfl⟩
  by_cases h : 0 ≤ z
  · have hz : z = (z.toNat : ℤ) := by omega
    simp [show (-z).toNat = 0 by omega]
    conv_lhs => lhs; rw [hz]
    simp
  · have hz : z = -(((-z).toNat : ℕ) : ℤ) := by omega
    have abs : (-z).toNat = z.natAbs := by omega
    have dvd : ((z.natAbs.gcd d : ℕ) : ℤ) ∣ (((-z).toNat : ℕ) : ℤ) := by
      exact_mod_cast (abs ▸ Nat.gcd_dvd_left z.natAbs d : z.natAbs.gcd d ∣ (-z).toNat)
    simp [show (-z).toNat ≠ 0 by omega]
    conv_lhs => lhs; rw [hz]
    rw [Int.neg_ediv_of_dvd dvd]
    simp

theorem isPolyTime_divIntRat : IsPolyTime (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) := by
  let gFn : ℤ × ℕ → ℕ := fun p => Nat.gcd p.1.natAbs p.2
  have hgFn : IsPolyTime gFn :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intNatAbs) isPolyTime_snd
      isPolyTime_gcdNat
  have hCondD0 : IsPolyTime (fun p : ℤ × ℕ => decide (p.2 = 0)) :=
    combineP isPolyTime_snd (isPolyTime_const 0) isPolyTime_eqNat
  have hCondNeg : IsPolyTime (fun p : ℤ × ℕ => decide ((-p.1).toNat = 0)) :=
    combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_const 0)
      isPolyTime_eqNat
  have hPosNum : IsPolyTime (fun p : ℤ × ℕ => ((p.1.toNat / gFn p : ℕ) : ℤ)) :=
    isPolyTime_comp (f := fun p : ℤ × ℕ => p.1.toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat) hgFn
        isPolyTime_divNat)
      isPolyTime_natToInt
  have hNegNum : IsPolyTime (fun p : ℤ × ℕ => -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_comp
      (isPolyTime_comp (f := fun p : ℤ × ℕ => (-p.1).toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
        (combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
            hgFn
          isPolyTime_divNat)
        isPolyTime_natToInt)
      isPolyTime_negInt
  have hNum : IsPolyTime (fun p : ℤ × ℕ =>
      if decide (p.2 = 0) then (0 : ℤ)
      else if decide ((-p.1).toNat = 0) then ((p.1.toNat / gFn p : ℕ) : ℤ)
      else -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (0 : ℤ)) (isPolyTime_ite hCondNeg hPosNum hNegNum)
  have hDen : IsPolyTime (fun p : ℤ × ℕ => if decide (p.2 = 0) then (1 : ℕ) else p.2 / gFn p) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (1 : ℕ))
      (combineP isPolyTime_snd hgFn isPolyTime_divNat)
  refine isPolyTime_of_bitEncode_eq_cod (isPolyTime_pair hNum hDen) ?_
  intro ⟨z, d⟩
  change bitEncode (((z : ℚ) / (d : ℚ)).num, ((z : ℚ) / (d : ℚ)).den) = bitEncode _
  by_cases hd : d = 0
  · subst hd; simp
  · obtain ⟨hn, hd'⟩ := rat_div_nat_num_den z d hd
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, hn, hd', gFn, decide_eq_true_eq]
theorem isPolyTime_subRat : IsPolyTime (fun p : ℚ × ℚ => p.1 - p.2) := by
  have hAnum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have hBnum : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ)) :=
    combineP hAnum hBnum isPolyTime_subInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)
      isPolyTime_mulNat
  have h1 := combineP hNum hDen isPolyTime_divIntRat
  have heq : (fun p : ℚ × ℚ =>
      ((p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ) : ℤ) : ℚ) /
        ((p.1.den * p.2.den : ℕ) : ℚ)) =
      (fun p : ℚ × ℚ => p.1 - p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    conv_rhs => rw [ha, hb]
    push_cast
    field_simp
  exact heq ▸ h1
theorem isPolyTime_mulRat : IsPolyTime (fun p : ℚ × ℚ => p.1 * p.2) := by
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * p.2.num) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
      isPolyTime_mulInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)
      isPolyTime_mulNat
  have h1 := combineP hNum hDen isPolyTime_divIntRat
  have heq : (fun p : ℚ × ℚ =>
      ((p.1.num * p.2.num : ℤ) : ℚ) / ((p.1.den * p.2.den : ℕ) : ℚ)) =
      (fun p : ℚ × ℚ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    conv_rhs => rw [ha, hb]
    push_cast
    ring
  exact heq ▸ h1
private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith
theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  let addIndex (acc : List ℕ) (_ : α) := acc ++ [acc.length]
  have indices (xs : List α) (k : ℕ) :
      xs.foldl addIndex (List.range k) = List.range (k + xs.length) := by
    induction xs generalizing k with
    | nil => simp
    | cons a xs ih =>
      simp only [List.foldl_cons, addIndex, List.length_range, ← List.range_succ,
        ih, List.length_cons]
      congr 1
      omega
  have acc := isPolyTime_comp (isPolyTime_fst (α:=Bool × List ℕ) (β:=α)) isPolyTime_snd
  have step := combineP acc
    (isPolyTime_comp (isPolyTime_comp acc isPolyTime_listLength) isPolyTime_singleton) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) ([] : List ℕ)) step
    (Polynomial.X * (2 * Polynomial.X + 1)) (by
      intro a done rem
      change (bitEncode (done.foldl addIndex (List.range 0))).length ≤ _
      rw [indices,zero_add]
      let N := (bitEncode (a,done ++ rem)).length
      have len := list_length_le_bitEncode_length (done ++ rem)
      have bound : done.length ≤ N := by
        simp only [N,bitEncode_pair,List.length_append] at *
        omega
      exact (bitEncode_range_len _ _ bound).trans (by
        simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one] using Nat.mul_le_mul_right (2*N+1) bound))
  have run := combineP (isPolyTime_const false) (isPolyTime_id (α:=List α)) fold
  change IsPolyTime (fun xs : List α => xs.foldl addIndex (List.range 0)) at run
  simpa only [indices,zero_add] using run
private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']
private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)
theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    isPolyTime_comp
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := isPolyTime_pair hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp
end PolyTimeRatLib
namespace KintaliPolyExt
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib PolyTimeRatLib
theorem isPolyTime_addRat : IsPolyTime (fun p : ℚ × ℚ => p.1 + p.2) := by
  have h1 : IsPolyTime (fun p : ℚ × ℚ => p.1 - (-p.2)) :=
    combineP isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negRat)
      isPolyTime_subRat
  have heq : (fun p : ℚ × ℚ => p.1 - (-p.2)) = (fun p : ℚ × ℚ => p.1 + p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1
theorem isPolyTime_leInt : IsPolyTime (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) := by
  have hL : IsPolyTime (fun p : ℤ × ℤ => p.1.toNat + (-p.2).toNat) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat)
      isPolyTime_addNat
  have hR : IsPolyTime (fun p : ℤ × ℤ => p.2.toNat + (-p.1).toNat) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat)
        (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ => decide (p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat)) :=
    combineP hL hR isPolyTime_leNat
  have heq : (fun p : ℤ × ℤ => decide (p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat)) =
      (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · have h' : a.toNat + (-b).toNat ≤ b.toNat + (-a).toNat := by omega
      simp [h, h']
    · have h' : ¬ (a.toNat + (-b).toNat ≤ b.toNat + (-a).toNat) := by omega
      simp [h, h']
  exact heq ▸ h1
theorem isPolyTime_leRat : IsPolyTime (fun p : ℚ × ℚ => decide (p.1 ≤ p.2)) := by
  have hL : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have hR : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have h1 : IsPolyTime (fun p : ℚ × ℚ => decide (p.1.num * (p.2.den : ℤ) ≤ p.2.num * (p.1.den : ℤ))) :=
    combineP hL hR isPolyTime_leInt
  have heq : (fun p : ℚ × ℚ => decide (p.1.num * (p.2.den : ℤ) ≤ p.2.num * (p.1.den : ℤ))) =
      (fun p : ℚ × ℚ => decide (p.1 ≤ p.2)) := by
    funext ⟨a, b⟩
    have hiff : a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ) ↔ a ≤ b := by
      have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
      have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
      have hda : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr a.den_pos
      have hdb : (0 : ℚ) < (b.den : ℚ) := Nat.cast_pos.mpr b.den_pos
      conv_rhs => rw [ha, hb]
      rw [div_le_div_iff₀ hda hdb]
      exact_mod_cast Iff.rfl
    by_cases h : a ≤ b
    · simp [h, hiff.mpr h]
    · have h' : ¬ (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ)) := fun hc => h (hiff.mp hc)
      simp [h, h']
  exact heq ▸ h1
theorem isPolyTime_eqRat : IsPolyTime (fun p : ℚ × ℚ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℚ × ℚ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    combineP isPolyTime_leRat
        (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leRat)
      isPolyTime_and
  have heq : (fun p : ℚ × ℚ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℚ × ℚ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a = b
    · subst h; simp
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [le_of_lt hlt, not_le_of_gt hlt, h]
      · simp [le_of_lt hgt, not_le_of_gt hgt, h]
  exact heq ▸ h1
end KintaliPolyExt
namespace FixedCoverage
open Arxiv.«2610.08796» ComplexityTheory
def priorAt (g : GameInput) (i : ℕ) := (g.2.2[i]?.getD (0, [])).1
def delta (g : GameInput) (j : ℕ) :=
  let pair := g.2.1[j]?.getD (0, 0)
  pair.2 - pair.1
lemma prior_eq (g : GameInput) (i : Fin g.numTypes) : priorAt g i = g.prior i := by
  simp only [priorAt, GameInput.prior, List.getElem?_eq_getElem i.isLt, Option.getD_some]; rfl
lemma delta_eq (g : GameInput) (j : Fin g.numTargets) :
    delta g j = (g.defenderPayoff j).2 - (g.defenderPayoff j).1 := by
  simp only [delta, GameInput.defenderPayoff, List.getElem?_eq_getElem j.isLt, Option.getD_some]; rfl
end FixedCoverage
namespace CapacityCost
open BitstringEncoding PolyTimeLib PolyTimeRatLib ComplexityTheory Computability
open FixedCoverage
private theorem product_bound (xs : List ℕ) : xs.prod ≤ 2 ^ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x xs ih =>
    have hx := ofBitsLE_lt_two_pow (encodeNat x)
    rw [ofBitsLE_encodeNat] at hx
    have hmul := Nat.mul_le_mul hx.le ih
    rw [← Nat.pow_add] at hmul
    simp only [List.prod_cons, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq]
    exact hmul.trans (Nat.pow_le_pow_right (by decide) (by omega))
private theorem fold_prod (xs : List ℕ) (a : ℕ) : xs.foldl (· * ·) a = a * xs.prod := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_assoc]
theorem product_poly : IsPolyTime (fun xs : List ℕ => xs.prod) := by
  let step := fun p : (Bool × ℕ) × ℕ => p.1.2 * p.2
  have hs : IsPolyTime step := combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_mulNat
  have hfold : IsPolyTime (fun p : Bool × List ℕ => p.2.foldl (· * ·) 1) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 1) hs (Polynomial.X + 1) ?_
    intro a done rem
    simp only [step, fold_prod, one_mul, bitEncode_nat_eq, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X]
    apply encodeNat_length_le_of_lt_two_pow
    have hd := product_bound done
    have lt : (bitEncode done).length < (bitEncode (a,done++rem)).length + 1 := by
      simp only [bitEncode_pair, bitEncode_append, List.length_append]
      omega
    exact hd.trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt)
  have combined := isPolyTime_comp (isPolyTime_pair (α := List ℕ) (isPolyTime_const false)
    isPolyTime_id) hfold
  simpa only [fold_prod, one_mul, id_eq] using combined
def denList (xs : List ℚ) := (xs.map Rat.den).prod
theorem denList_poly : IsPolyTime denList := by
  refine isPolyTime_comp (f := fun xs : List ℚ => xs.map Rat.den) ?_ product_poly
  simpa only [id_eq] using isPolyTime_mapCtx (isPolyTime_id (α := List ℚ))
    (isPolyTime_comp (isPolyTime_snd (α := List ℚ) (β := ℚ)) isPolyTime_ratDen)
end CapacityCost
namespace BoundedMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
theorem fstP {f : A → B × C} (h : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp h isPolyTime_fst
theorem sndP {f : A → B × C} (h : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp h isPolyTime_snd
def get (d : B) (l : List B) (i : ℕ) := l[i]?.getD d
theorem getP (d : B) {f : A → List B} {g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => get d (f x) (g x)) :=
  combineP hf hg (isPolyTime_listGetD d)
theorem idsP {f : A → List B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.range (f x).length) := isPolyTime_comp (g := fun l : List B => List.range l.length) hf isPolyTime_listIndices
theorem lenP {f : A → List B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).length) := isPolyTime_comp hf isPolyTime_listLength
theorem eqP {f g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x = g x)) := combineP hf hg isPolyTime_eqNat
theorem andP {f g : A → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) := combineP hf hg isPolyTime_and
theorem notP {f : A → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !(f x)) := isPolyTime_comp hf isPolyTime_not
end BoundedMachine
namespace FlowMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
variable {A : Type} [BitstringEncoding A]
section Semantics
variable {n : ℕ}
lemma range_map {α : Type} (h : ℕ → α) :
    (List.range n).map h = List.ofFn (fun i : Fin n => h i.val) := by
  apply List.ext_getElem <;> simp
end Semantics
end FlowMachine
namespace FlowMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib BoundedMachine
variable {A : Type} [BitstringEncoding A]
section SearchClock
open Computability
variable {n : ℕ}
end SearchClock
end FlowMachine
namespace FlowMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib BoundedMachine
variable {A : Type} [BitstringEncoding A]
section Augmentation
variable {n : ℕ}
end Augmentation
end FlowMachine
namespace IntegerMachine
open FlowMachine BoundedMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib Computability
section Correctness
variable {n : ℕ}
end Correctness
end IntegerMachine
namespace RecoveryMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine FlowMachine IntegerMachine CapacityCost FixedCoverage
def posSum (xs : List ℤ) := (xs.map Int.toNat).sum
def negSum (xs : List ℤ) := (xs.map fun z => (-z).toNat).sum
lemma signed_sum (xs : List ℤ) : xs.sum = (posSum xs : ℤ) - (negSum xs : ℤ) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a + xs.sum = ((a.toNat + posSum xs : ℕ) : ℤ) - (((-a).toNat + negSum xs : ℕ) : ℤ)
    rw [ih]; omega
theorem intSum_poly : IsPolyTime (fun xs : List ℤ => xs.sum) := by
  have he : (fun xs : List ℤ => xs.sum) = fun xs => (posSum xs : ℤ) - (negSum xs : ℤ) := funext signed_sum
  rw [he]
  exact combineP (isPolyTime_comp (isPolyTime_map isPolyTime_intToNat) isPolyTime_listSum)
    (isPolyTime_comp (isPolyTime_map isPolyTime_intNegToNat) isPolyTime_listSum) isPolyTime_intFromPair
def scaled (d : ℕ) (q : ℚ) : ℤ := q.num * (d / q.den : ℕ)
lemma scaled_eq {d : ℕ} {q : ℚ} (h : q.den ∣ d) : (scaled d q : ℚ) = d * q := by
  have hd : ((d / q.den : ℕ) : ℚ) * q.den = d := by exact_mod_cast Nat.div_mul_cancel h
  have hn : (q.num : ℚ) = q * q.den := (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp (Rat.num_div_den q)
  simp only [scaled, Int.cast_mul, Int.cast_natCast]
  rw [hn,← hd]
  ring
theorem ratSum_poly : IsPolyTime (fun xs : List ℚ => xs.sum) := by
  have scale : IsPolyTime (fun p : List ℚ × ℚ => scaled (denList p.1) p.2) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
      (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst denList_poly)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_divNat) isPolyTime_natToInt) isPolyTime_mulInt
  have h := combineP (isPolyTime_comp (isPolyTime_mapCtx (isPolyTime_id (α := List ℚ)) scale) intSum_poly)
    denList_poly isPolyTime_divIntRat
  convert h using 1
  funext xs
  let d := denList xs
  have positive : 0 < d := by
    unfold d denList
    exact List.prod_pos (fun b hb => by obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb; exact q.den_pos)
  symm
  apply (div_eq_iff (by exact_mod_cast positive.ne' : (d : ℚ) ≠ 0)).mpr
  change (((xs.map (scaled d)).sum : ℤ) : ℚ) = xs.sum * d
  rw [Int.cast_list_sum, List.map_map]
  calc
    _ = (xs.map (fun q => (d:ℚ) * q)).sum := by
      congr 1
      apply List.map_congr_left
      intro q hq
      apply scaled_eq
      exact List.dvd_prod (List.mem_map_of_mem hq : q.den ∈ xs.map Rat.den)
    _ = _ := by
      have sumlaw (ds : ℚ) (l : List ℚ) : (l.map (fun q => ds*q)).sum = l.sum * ds := by
        induction l with
        | nil => simp
        | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
      exact sumlaw _ _
section Machines
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
end Machines
section Serialization
variable {n m : ℕ}
end Serialization
end RecoveryMachine
end

-- PinBits
section
namespace PinWalk
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
def bits {A : Type} [BitstringEncoding A] (a : A) := (bitEncode a).length
def Height (q : ℚ) (n : ℕ) := q.num.natAbs ≤ 2^n ∧ q.den ≤ 2^n
theorem pair_bits {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (a : A) (b : B) :
    bits (a,b) = 2*bits a+1+bits b := by simp [bits,bitEncode_pair,length_delimit]
theorem height_mono {q n m} (h : Height q n) (hn : n ≤ m) : Height q m :=
  let p := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  ⟨h.1.trans p,h.2.trans p⟩
private theorem nat_bound (n : ℕ) : n < 2^(bits n) := by
  simpa [bits,bitEncode_nat_eq,ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (encodeNat n)
theorem height_bits (q : ℚ) : Height q (bits q) := by
  have bq := pair_bits q.num q.den
  have bn := pair_bits q.num.toNat (-q.num).toNat
  change bits q=_ at bq
  change bits q.num=_ at bn
  have h (k : ℕ) (hk : bits k ≤ bits q) := (nat_bound k).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  refine ⟨?_,h _ (by omega)⟩
  rcases le_total 0 q.num with hp|hp
  · rw [show q.num.natAbs=q.num.toNat by omega]; apply h; omega
  · rw [show q.num.natAbs=(-q.num).toNat by omega]; apply h; omega
end PinWalk
end

-- PivotMachine
section
namespace PivotMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem eqN {f h : A → ℕ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x=h x)) := combineP hf hh isPolyTime_eqNat
private theorem leP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x≤h x)) := combineP hf hh isPolyTime_leRat
theorem ltP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x<h x)) := by
  convert isPolyTime_comp (leP hh hf) isPolyTime_not using 1
  funext x; by_cases ht : h x ≤ f x <;> simp [ht,lt_of_not_ge,not_lt_of_ge]
theorem filterCtx {f : A → List B} {p : A × B → Bool} (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => (f x).filter (fun r => p (x,r))) := by
  have h := isPolyTime_flatMapCtx hf (isPolyTime_ite hp (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
    (isPolyTime_const ([] : List B)))
  convert h using 1
  funext x
  generalize f x = rs
  induction rs with
  | nil => rfl
  | cons r rs ih => cases hh : p (x,r) <;> simp [hh,ih]
end PivotMachine
end

-- PinStepCost
section
namespace PinWalk
open BoundedMachine (fstP sndP)
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem allP {l : A → List B} {f : A × B → Bool} (hl : IsPolyTime l) (hf : IsPolyTime f) :
    IsPolyTime (fun x => (l x).all fun b => f (x,b)) := by
  have h := PivotMachine.filterCtx hl (isPolyTime_comp hf isPolyTime_not)
  have w := PivotMachine.eqN (isPolyTime_comp h isPolyTime_listLength) (isPolyTime_const 0)
  convert w using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [List.filter_eq_nil_iff]
theorem ratLeP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun a => decide (f a ≤ h a)) := combineP hf hh isPolyTime_leRat
theorem mulP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun a => f a * h a) := combineP hf hh isPolyTime_mulRat
end PinWalk
end

-- EncodedPadding
section
namespace BudgetPadding
open Arxiv.«2610.08796» BigOperators FixedCoverage
def payAt (g : GameInput) (i j : ℕ) :=
  (((g.2.2[i]?).getD (0,[])).2[j]?).getD (0,0)
theorem pay_eq (g : GameInput) (i : Fin g.numTypes) (j : Fin g.numTargets) :
    payAt g i j = g.attackerPayoff i j := by
  simp only [payAt,GameInput.attackerPayoff,GameInput.attackerPayoffs,
    List.getElem?_eq_getElem i.isLt,Option.getD_some]
  rfl
end BudgetPadding
end

-- ProfileCheck
section
namespace BudgetPadding
open Arxiv.«2610.08796» FixedCoverage
open ComplexityTheory PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP lenP andP eqP)
def each (n : ℕ) (f : ℕ → Bool) := (List.range n).all f
theorem each_iff (n : ℕ) (f : ℕ → Bool) : each n f=true ↔ ∀ j : Fin n, f j.val=true := by
  simp [each,List.all_eq_true,Fin.forall_iff]
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem left {f : A → B} (h : IsPolyTime f) {C : Type} [BitstringEncoding C] :
    IsPolyTime (fun x : A × C => f x.1) := isPolyTime_comp isPolyTime_fst h
theorem ratEqP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x=h x)) := combineP hf hh isPolyTime_eqRat
theorem eachP {n : A → ℕ} {f : A × ℕ → Bool} (hn : IsPolyTime (fun x => List.range (n x)))
    (hf : IsPolyTime f) : IsPolyTime (fun x => each (n x) fun i => f (x,i)) := PinWalk.allP hn hf
theorem targetIds {g : A → GameInput} (h : IsPolyTime g) :
    IsPolyTime (fun x => List.range (g x).numTargets) :=
  BoundedMachine.idsP (fstP (sndP h))
theorem typeIds {g : A → GameInput} (h : IsPolyTime g) :
    IsPolyTime (fun x => List.range (g x).numTypes) :=
  BoundedMachine.idsP (sndP (sndP h))
end BudgetPadding
end

-- Kintali.StableAllocation
section
open scoped BigOperators
namespace Kintali
/-- Ordinary records have two endpoints. Outside and vacancy records have one
endpoint and rank last there. Smaller ranks are preferred. -/
structure Market (Vertex Record : Type*) [DecidableEq Vertex] where
  ends : Record → Finset Vertex
  rank : Vertex → Record → ℕ
  degree : ∀ e, (ends e).card = 1 ∨ (ends e).card = 2
  rank_injective : ∀ v e f, v ∈ ends e → v ∈ ends f → rank v e = rank v f → e = f
  slack_last : ∀ e, (ends e).card = 1 → ∀ v ∈ ends e, ∀ f, v ∈ ends f →
    f ≠ e → rank v f < rank v e
namespace Market
variable {Vertex Record : Type*} [DecidableEq Vertex]
variable (M : Market Vertex Record)
/-- An incident endpoint accepts a bid when it holds some strictly worse record. -/
def Accepts (allocation : Record → ℚ) (v : Vertex) (e : Record) : Prop :=
  ∃ f, v ∈ M.ends f ∧ M.rank v e < M.rank v f ∧ 0 < allocation f
/-- Both endpoints of an ordinary record accept it. This also tests omitted bids. -/
def Blocks (allocation : Record → ℚ) (e : Record) : Prop :=
  (M.ends e).card = 2 ∧ ∀ v ∈ M.ends e, M.Accepts allocation v e
variable [Fintype Record]
/-- Stability on the retained ordinary bids. Slack records are always available. -/
structure StableOn (retained : Finset Record) (quota : Vertex → ℚ)
    (allocation : Record → ℚ) : Prop where
  nonneg : ∀ e, 0 ≤ allocation e
  balance : ∀ v, (∑ e, if v ∈ M.ends e then allocation e else 0) = quota v
  support : ∀ e, (M.ends e).card = 2 → 0 < allocation e → e ∈ retained
  stable : ∀ e ∈ retained, ¬M.Blocks allocation e
variable {M} {retained : Finset Record} {quota quotaX quotaY : Vertex → ℚ}
variable {x y : Record → ℚ}
omit [Fintype Record] in
private theorem rejects_slack (M : Market Vertex Record) {e : Record}
    (he : (M.ends e).card = 1) {v : Vertex} (hv : v ∈ M.ends e) :
    ¬M.Accepts x v e := by
  rintro ⟨f, hfv, hbetter, _⟩
  exact (not_lt_of_ge (M.slack_last e he v hv f hfv (by rintro rfl; exact lt_irrefl _ hbetter)).le)
    hbetter
private def Counted (M : Market Vertex Record) (x y : Record → ℚ) (v : Vertex)
    (e : Record) : Prop :=
  v ∈ M.ends e ∧
    ((y e < x e ∧ ¬M.Accepts y v e) ∨ (x e < y e ∧ ¬M.Accepts x v e))
private noncomputable def rejectionWeight (M : Market Vertex Record)
    (x y : Record → ℚ) (v : Vertex) (e : Record) : ℚ := by
  classical
  exact if M.Counted x y v e then |x e - y e| else 0
omit [Fintype Record] in
private theorem no_opposite_rejections (hx : ∀ e, 0 ≤ x e)
    (hy : ∀ e, 0 ≤ y e) {v : Vertex} {e f : Record}
    (he : v ∈ M.ends e) (hf : v ∈ M.ends f)
    (hxe : y e < x e) (hyf : x f < y f)
    (hre : ¬M.Accepts y v e) (hrf : ¬M.Accepts x v f) : False := by
  have hfe : M.rank v f ≤ M.rank v e :=
    le_of_not_gt (fun h => hre ⟨f, hf, h, (hx f).trans_lt hyf⟩)
  have hef : M.rank v e ≤ M.rank v f :=
    le_of_not_gt (fun h => hrf ⟨e, he, h, (hy e).trans_lt hxe⟩)
  have hef' := M.rank_injective v e f he hf (le_antisymm hef hfe)
  subst f
  exact lt_asymm hxe hyf
/-- Counted rejections have one sign. The imbalance between the two signs
is exactly the change in quota. -/
private theorem vertex_rejection_bound
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y) (v : Vertex) :
    2 * (∑ e, M.rejectionWeight x y v e) ≤
      (∑ e, if v ∈ M.ends e then |x e - y e| else 0) + |quotaX v - quotaY v| := by
  classical
  let pos (e : Record) := if v ∈ M.ends e then max (x e - y e) 0 else 0
  let neg (e : Record) := if v ∈ M.ends e then max (y e - x e) 0 else 0
  have hdiff (e : Record) : pos e - neg e =
      (if v ∈ M.ends e then x e else 0) - (if v ∈ M.ends e then y e else 0) := by
    by_cases hv : v ∈ M.ends e
    · by_cases h : y e ≤ x e
      · simp [pos, neg, hv, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      · have h' := le_of_not_ge h
        simp [pos, neg, hv, max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]
    · simp [pos, neg, hv]
  have habs (e : Record) :
      pos e + neg e = if v ∈ M.ends e then |x e - y e| else 0 := by
    by_cases hv : v ∈ M.ends e
    · by_cases h : y e ≤ x e
      · simp [pos, neg, hv, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
          abs_of_nonneg (sub_nonneg.mpr h)]
      · have h' := le_of_not_ge h
        simp [pos, neg, hv, max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h'),
          abs_of_nonpos (sub_nonpos.mpr h')]
    · simp [pos, neg, hv]
  have hbalance : (∑ e, pos e) - (∑ e, neg e) = quotaX v - quotaY v := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hdiff]
    rw [Finset.sum_sub_distrib, hx.balance, hy.balance]
  have habssum : (∑ e, if v ∈ M.ends e then |x e - y e| else 0) =
      (∑ e, pos e) + (∑ e, neg e) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [habs]
  by_cases hpositive : ∃ e, v ∈ M.ends e ∧ y e < x e ∧ ¬M.Accepts y v e
  · obtain ⟨f, hf, hxf, hrf⟩ := hpositive
    have hsum : (∑ e, M.rejectionWeight x y v e) ≤ ∑ e, pos e := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : M.Counted x y v e
      · rcases he.2 with ⟨h, _⟩ | ⟨h, hr⟩
        · simp [rejectionWeight, he, pos, he.1, abs_of_nonneg (sub_nonneg.mpr h.le),
            max_eq_left (sub_nonneg.mpr h.le)]
        · exact (no_opposite_rejections hx.nonneg hy.nonneg hf he.1 hxf h hrf hr).elim
      · simpa [rejectionWeight, he, pos] using
          (show 0 ≤ if v ∈ M.ends e then max (x e - y e) 0 else 0 from
            by split <;> simp)
    linarith [le_abs_self (quotaX v - quotaY v)]
  · have hsum : (∑ e, M.rejectionWeight x y v e) ≤ ∑ e, neg e := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : M.Counted x y v e
      · rcases he.2 with ⟨h, hr⟩ | ⟨h, _⟩
        · exact (hpositive ⟨e, he.1, h, hr⟩).elim
        · simp [rejectionWeight, he, neg, he.1, abs_of_nonpos (sub_nonpos.mpr h.le),
            max_eq_left (sub_nonneg.mpr h.le)]
      · simpa [rejectionWeight, he, neg] using
          (show 0 ≤ if v ∈ M.ends e then max (y e - x e) 0 else 0 from
            by split <;> simp)
    linarith [neg_le_abs (quotaX v - quotaY v)]
variable [Fintype Vertex]
private theorem record_rejection_bound
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y) (e : Record) :
    |x e - y e| ≤ ∑ v, M.rejectionWeight x y v e := by
  classical
  have hnonneg : ∀ v, 0 ≤ M.rejectionWeight x y v e := by
    intro v
    unfold rejectionWeight
    split <;> simp
  rcases lt_trichotomy (y e) (x e) with h | h | h
  · suffices hrej : ∃ v, v ∈ M.ends e ∧ ¬M.Accepts y v e by
      obtain ⟨v, hv, hr⟩ := hrej
      have hc : M.Counted x y v e := ⟨hv, Or.inl ⟨h, hr⟩⟩
      simpa [rejectionWeight, hc] using
        (Finset.single_le_sum (f := fun v => M.rejectionWeight x y v e)
          (fun v _ => hnonneg v) (Finset.mem_univ v))
    rcases M.degree e with hcard | hcard
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (M.ends e).card)
      exact ⟨v, hv, M.rejects_slack hcard hv⟩
    · by_contra hn
      push Not at hn
      exact hy.stable e (hx.support e hcard ((hy.nonneg e).trans_lt h)) ⟨hcard, hn⟩
  · simp [h, Finset.sum_nonneg (fun v _ => hnonneg v)]
  · suffices hrej : ∃ v, v ∈ M.ends e ∧ ¬M.Accepts x v e by
      obtain ⟨v, hv, hr⟩ := hrej
      have hc : M.Counted x y v e := ⟨hv, Or.inr ⟨h, hr⟩⟩
      simpa [rejectionWeight, hc] using
        (Finset.single_le_sum (f := fun v => M.rejectionWeight x y v e)
          (fun v _ => hnonneg v) (Finset.mem_univ v))
    rcases M.degree e with hcard | hcard
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (M.ends e).card)
      exact ⟨v, hv, M.rejects_slack hcard hv⟩
    · by_contra hn
      push Not at hn
      exact hx.stable e (hy.support e hcard ((hx.nonneg e).trans_lt h)) ⟨hcard, hn⟩
/-- The total variation in outside and vacancy records is bounded by the
total variation of the quotas, even when the quotas differ. -/
theorem slack_variation_le
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y) :
    (∑ e, if (M.ends e).card = 1 then |x e - y e| else 0) ≤
      ∑ v, |quotaX v - quotaY v| := by
  classical
  have hlower : (∑ f, |x f - y f|) ≤ ∑ f, ∑ v, M.rejectionWeight x y v f :=
    Finset.sum_le_sum (fun f _ => record_rejection_bound hx hy f)
  have hcount (f : Record) :
      (∑ v, if v ∈ M.ends f then |x f - y f| else 0) =
        ((M.ends f).card : ℚ) * |x f - y f| := by
    rw [← Finset.sum_filter]
    simp
  have hupper : 2 * (∑ f, ∑ v, M.rejectionWeight x y v f) ≤
      (∑ f, ((M.ends f).card : ℚ) * |x f - y f|) + ∑ v, |quotaX v - quotaY v| := by
    calc
      _ = 2 * (∑ v, ∑ f, M.rejectionWeight x y v f) := by rw [Finset.sum_comm]
      _ ≤ ∑ v, ((∑ f, if v ∈ M.ends f then |x f - y f| else 0) +
          |quotaX v - quotaY v|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun v _ => vertex_rejection_bound hx hy v)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        refine congrArg (· + _) ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun f _ => hcount f)
  have hsplit (f : Record) : (if (M.ends f).card = 1 then |x f - y f| else 0) =
      2 * |x f - y f| - ((M.ends f).card : ℚ) * |x f - y f| := by
    rcases M.degree f with h | h
    · simp [h]
      linarith
    · simp [h]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith
private theorem signed_balance (hx : M.StableOn retained quota x) (side : Vertex → ℚ) :
    (∑ v, side v * quota v) = ∑ e, (∑ v ∈ M.ends e, side v) * x e := by
  calc
    _ = ∑ v, ∑ e, if v ∈ M.ends e then side v * x e else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← hx.balance v, Finset.mul_sum]
      simp only [mul_ite, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_mul, ← Finset.sum_filter]
      simp
/-- Orient each ordinary bid between opposite signs. When quotas change
in the direction of the signs, every slack moves in its endpoint's direction.
The market application uses sign −1 for buyers and +1 for sites. -/
theorem signed_slack_change
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y)
    (side : Vertex → ℚ) (hside : ∀ v, side v = 1 ∨ side v = -1)
    (hcancel : ∀ f, (M.ends f).card = 2 → (∑ v ∈ M.ends f, side v) = 0)
    (hquota : ∀ v, |quotaX v - quotaY v| = side v * (quotaX v - quotaY v))
    {e : Record} {v : Vertex} (he : M.ends e = {v}) :
    |x e - y e| = side v * (x e - y e) := by
  classical
  let signed (f : Record) := (∑ u ∈ M.ends f, side u) * (x f - y f)
  let gap (f : Record) := (if (M.ends f).card = 1 then |x f - y f| else 0) - signed f
  have haccount : (∑ u, |quotaX u - quotaY u|) = ∑ f, signed f := by
    simp_rw [hquota, mul_sub]
    rw [Finset.sum_sub_distrib, signed_balance hx, signed_balance hy, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    exact (mul_sub _ _ _).symm
  have hnonneg (f : Record) : 0 ≤ gap f := by
    rcases M.degree f with h | h
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h
      rcases hside u with hs | hs
      · simpa [gap, signed, h, hu, hs, sub_nonneg] using le_abs_self (x f - y f)
      · simpa [gap, signed, h, hu, hs, sub_nonneg] using neg_le_abs (x f - y f)
    · simp [gap, signed, h, hcancel f h]
  have htotal : (∑ f, gap f) ≤ 0 := by
    dsimp only [gap]
    rw [Finset.sum_sub_distrib, ← haccount]
    exact sub_nonpos.mpr (slack_variation_le hx hy)
  have hgap : gap e = 0 := le_antisymm
    ((Finset.single_le_sum (fun f _ => hnonneg f) (Finset.mem_univ e)).trans htotal) (hnonneg e)
  apply sub_eq_zero.mp
  simpa [gap, signed, he] using hgap
end Market
end Kintali
end

-- Kintali.ContactComparison
section
open scoped BigOperators
namespace Kintali
namespace Market
variable {Vertex Record Site : Type*}
variable [DecidableEq Vertex] [Fintype Record] [Fintype Vertex]
variable {M : Market Vertex Record}
/-- At variable pressure, buyer masses stay fixed and site quotas increase
linearly with pressure. Kintali uses rate `1 / dⱼ` at site `j`. -/
def pressureQuota (isSite : Vertex → Bool) (rate mass : Vertex → ℚ)
    (pressure : ℚ) (v : Vertex) : ℚ :=
  if isSite v then rate v * pressure else mass v
/-- Each site's private buyers have combined mass σ. Coverage equals
the sum of their outside balances divided by σ. -/
def coverage (outside : Site → Finset Record) (σ : ℚ)
    (allocation : Record → ℚ) (j : Site) : ℚ :=
  (∑ e ∈ outside j, allocation e) / σ
/-- Give sites sign +1 and buyers sign −1. A zero sum on a two-ended
record says that it is an ordinary buyer–site bid. -/
def side (isSite : Vertex → Bool) (v : Vertex) : ℚ :=
  if isSite v then 1 else -1
/-- Increasing all site quotas can only decrease each buyer's outside
balance. Apply this to the private buyers to compare coverage. -/
theorem coverage_antitone
    {retained : Finset Record} {x y : Record → ℚ} {low high σ : ℚ}
    {isSite : Vertex → Bool} {rate mass : Vertex → ℚ}
    {outside : Site → Finset Record}
    (hBipartite : ∀ e, (M.ends e).card = 2 → (∑ v ∈ M.ends e, side isSite v) = 0)
    (hRate : ∀ v, 0 ≤ rate v) (hPressure : low ≤ high) (hσ : 0 < σ)
    (hOutside : ∀ j e, e ∈ outside j → ∃ v, isSite v = false ∧ M.ends e = {v})
    (hx : M.StableOn retained (pressureQuota isSite rate mass high) x)
    (hy : M.StableOn retained (pressureQuota isSite rate mass low) y) :
    coverage outside σ x ≤ coverage outside σ y := by
  have hSide (v : Vertex) : side isSite v = 1 ∨ side isSite v = -1 := by
    cases h : isSite v <;> simp [side, h]
  have hQuota (v : Vertex) :
      |pressureQuota isSite rate mass high v - pressureQuota isSite rate mass low v| =
        side isSite v * (pressureQuota isSite rate mass high v -
          pressureQuota isSite rate mass low v) := by
    cases h : isSite v
    · simp [pressureQuota, side, h]
    · have hm := mul_le_mul_of_nonneg_left hPressure (hRate v)
      simp [pressureQuota, side, h, abs_of_nonneg (sub_nonneg.mpr hm)]
  intro j
  apply div_le_div_of_nonneg_right _ hσ.le
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨v, hv, hvend⟩ := hOutside j e he
  have hSlack := signed_slack_change hx hy (side isSite) hSide hBipartite hQuota hvend
  simp [side, hv] at hSlack
  linarith [le_abs_self (x e - y e)]
/-- The equal-budget slice of a coordinatewise chain contains only
one coverage vector. -/
private theorem eq_of_le_of_sum_eq [Fintype Site] {x y : Site → ℚ}
    (hle : x ≤ y) (hsum : (∑ j, x j) = ∑ j, y j) : x = y := by
  funext j
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum j (Finset.mem_univ j)
variable [DecidableEq Record]
omit [DecidableEq Record] [Fintype Record] [Fintype Vertex] in
/-- Two positive holdings rejected by the same endpoint have the same worst rank. -/
private theorem rejected_positive_unique {x : Record → ℚ} {v : Vertex} {e f : Record}
    (he : v ∈ M.ends e) (hf : v ∈ M.ends f) (hxe : 0 < x e) (hxf : 0 < x f)
    (hre : ¬M.Accepts x v e) (hrf : ¬M.Accepts x v f) : e = f := by
  apply M.rank_injective v e f he hf
  exact le_antisymm (le_of_not_gt (fun h => hrf ⟨e, he, h, hxe⟩))
    (le_of_not_gt (fun h => hre ⟨f, hf, h, hxf⟩))
omit [DecidableEq Record] [Fintype Vertex] in
/-- Any collection of positive ordinary holdings in a stable allocation has
size at most its number of buyers plus sites. Charge a holding to the
buyer if the buyer refuses more, and to the site otherwise. Stability
ensures that the charged endpoint refuses more. -/
theorem positive_support_card_le
    {retained : Finset Record} {quota : Vertex → ℚ} {x : Record → ℚ}
    (hx : M.StableOn retained quota x) (holdings : Finset Record) (buyer site : Record → Vertex)
    (hPos : ∀ e ∈ holdings, 0 < x e)
    (hEnds : ∀ e ∈ holdings, M.ends e = {buyer e, site e})
    (hOrdinary : ∀ e ∈ holdings, (M.ends e).card = 2) :
    holdings.card ≤ (holdings.image buyer).card + (holdings.image site).card := by
  classical
  let buyerAccepts (e : Record) := M.Accepts x (buyer e) e
  let byBuyer := holdings.filter (fun e => ¬buyerAccepts e)
  let bySite := holdings.filter buyerAccepts
  have hBuyerInj : Set.InjOn buyer byBuyer := by
    intro e he f hf hSame
    obtain ⟨he', hre⟩ := Finset.mem_filter.mp he
    obtain ⟨hf', hrf⟩ := Finset.mem_filter.mp hf
    apply rejected_positive_unique (M := M) (v := buyer e) (x := x)
    · simp [hEnds e he']
    · simp [hSame, hEnds f hf']
    · exact hPos e he'
    · exact hPos f hf'
    · exact hre
    · simpa [buyerAccepts, hSame] using hrf
  have hSiteReject {e : Record} (he : e ∈ holdings) (hAccepts : buyerAccepts e) :
      ¬M.Accepts x (site e) e := by
    intro hSite
    apply hx.stable e (hx.support e (hOrdinary e he) (hPos e he))
    refine ⟨hOrdinary e he, ?_⟩
    intro v hv
    rw [hEnds e he, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hAccepts
    · exact hSite
  have hSiteInj : Set.InjOn site bySite := by
    intro e he f hf hSame
    obtain ⟨he', hae⟩ := Finset.mem_filter.mp he
    obtain ⟨hf', haf⟩ := Finset.mem_filter.mp hf
    apply rejected_positive_unique (M := M) (v := site e) (x := x)
    · simp [hEnds e he']
    · simp [hSame, hEnds f hf']
    · exact hPos e he'
    · exact hPos f hf'
    · exact hSiteReject he' hae
    · simpa [hSame] using hSiteReject hf' haf
  have hBuyerCount : byBuyer.card ≤ (holdings.image buyer).card := by
    rw [← Finset.card_image_of_injOn hBuyerInj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hSiteCount : bySite.card ≤ (holdings.image site).card := by
    rw [← Finset.card_image_of_injOn hSiteInj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  calc
    holdings.card = bySite.card + byBuyer.card :=
      (Finset.card_filter_add_card_filter_not buyerAccepts).symm
    _ ≤ _ := by omega
/-- Lemma 6. The union retains the full contact allocation's positive
ordinary holdings. If none of the new witness bids blocks, both
contact allocations are stable on the union at their respective pressures.
Comparison on that single market makes their equal-budget coverages
identical. A difference in coverage therefore identifies a witness bid
omitted by the trial and blocking its allocation. -/
theorem contact_eq_or_omitted_blocker [Fintype Site]
    {restricted full witness : Finset Record} {trial target : Record → ℚ}
    {tTrial tFull σ : ℚ} {isSite : Vertex → Bool} {rate mass : Vertex → ℚ}
    {outside : Site → Finset Record}
    (hBipartite : ∀ e, (M.ends e).card = 2 → (∑ v ∈ M.ends e, side isSite v) = 0)
    (hRate : ∀ v, 0 ≤ rate v) (hσ : 0 < σ)
    (hOutside : ∀ j e, e ∈ outside j → ∃ v, isSite v = false ∧ M.ends e = {v})
    (hTrial : M.StableOn restricted (pressureQuota isSite rate mass tTrial) trial)
    (hFull : M.StableOn full (pressureQuota isSite rate mass tFull) target)
    (hSubset : restricted ⊆ full) (hWitness : witness ⊆ full)
    (hSupport : ∀ e, (M.ends e).card = 2 → 0 < target e → e ∈ restricted ∪ witness)
    (hBudget : (∑ j, coverage outside σ trial j) = ∑ j, coverage outside σ target j) :
    coverage outside σ trial = coverage outside σ target ∨
      ∃ e ∈ witness, e ∉ restricted ∧ M.Blocks trial e := by
  classical
  by_cases hBlocker : ∃ e ∈ witness, e ∉ restricted ∧ M.Blocks trial e
  · exact Or.inr hBlocker
  apply Or.inl
  have hTrialUnion : M.StableOn (restricted ∪ witness)
      (pressureQuota isSite rate mass tTrial) trial := by
    refine ⟨hTrial.nonneg, hTrial.balance, ?_, ?_⟩
    · intro e he hp
      exact Finset.mem_union_left _ (hTrial.support e he hp)
    · intro e he
      by_cases hr : e ∈ restricted
      · exact hTrial.stable e hr
      · have hw := (Finset.mem_union.mp he).resolve_left hr
        exact fun hb => hBlocker ⟨e, hw, hr, hb⟩
  have hFullUnion : M.StableOn (restricted ∪ witness)
      (pressureQuota isSite rate mass tFull) target :=
    ⟨hFull.nonneg, hFull.balance, hSupport,
      fun e he => hFull.stable e
        ((Finset.mem_union.mp he).elim (fun hr => hSubset hr) (fun hw => hWitness hw))⟩
  rcases le_total tTrial tFull with h | h
  · exact (eq_of_le_of_sum_eq
      (coverage_antitone hBipartite hRate h hσ hOutside hFullUnion hTrialUnion) hBudget.symm).symm
  · exact eq_of_le_of_sum_eq
      (coverage_antitone hBipartite hRate h hσ hOutside hTrialUnion hFullUnion) hBudget
end Market
end Kintali
end

-- Kintali.QuotaSweep.Choices
section
open scoped BigOperators
namespace Kintali.QuotaSweep
abbrev Vertex (B S : Type*) := B ⊕ S
abbrev Record (B S E : Type*) := E ⊕ (B ⊕ S)
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
abbrev bid (e : E) : Record B S E := .inl e
abbrev outside (b : B) : Record B S E := .inr (.inl b)
abbrev vacancy (s : S) : Record B S E := .inr (.inr s)
/-- The ordinal market together with its buyer and site indices. Its record
list can contain precisely the grouped private bids retained in the book. -/
structure Book (B S E : Type*) [DecidableEq B] [DecidableEq S] [DecidableEq E] where
  market : Market (Vertex B S) (Record B S E)
  buyer : E → B
  site : E → S
  ends_bid : ∀ e, market.ends (bid e) = {.inl (buyer e), .inr (site e)}
  ends_outside : ∀ b, market.ends (outside b) = {.inl b}
  ends_vacancy : ∀ s, market.ends (vacancy s) = {.inr s}
  records : List (Record B S E)
  complete : ∀ e, e ∈ records
  retained : Finset E
namespace Book
variable (K : Book B S E)
/-- The ordinary bids admitted by this restriction. -/
def retainedRecords : Finset (Record B S E) :=
  K.retained.map ⟨bid, Sum.inl_injective⟩
@[simp] theorem mem_retainedRecords {e : E} :
    bid e ∈ K.retainedRecords ↔ e ∈ K.retained := by
  simp [retainedRecords]
@[simp] theorem buyer_mem_bid (b : B) (e : E) :
    Sum.inl b ∈ K.market.ends (bid e) ↔ b = K.buyer e := by simp [K.ends_bid]
@[simp] theorem site_mem_bid (s : S) (e : E) :
    Sum.inr s ∈ K.market.ends (bid e) ↔ s = K.site e := by simp [K.ends_bid]
@[simp] theorem bid_degree (e : E) : (K.market.ends (bid e)).card = 2 := by
  simp [K.ends_bid]
/-- Executable strict acceptance test, including an outside balance. -/
def accepts (x : Record B S E → ℚ) (v : Vertex B S) (e : Record B S E) : Bool :=
  K.records.any fun f => decide (v ∈ K.market.ends f ∧ K.market.rank v e < K.market.rank v f ∧
    0 < x f)
@[simp] theorem accepts_iff {x : Record B S E → ℚ} {v : Vertex B S} {e : Record B S E} :
    K.accepts x v e = true ↔ K.market.Accepts x v e := by
  simp [accepts, Market.Accepts, K.complete]
def holdings (x : Record B S E → ℚ) (b : B) : List (Record B S E) :=
  K.records.filter fun e => decide (.inl b ∈ K.market.ends e ∧ 0 < x e)
@[simp] theorem mem_holdings {x : Record B S E → ℚ} {b : B} {e : Record B S E} :
    e ∈ K.holdings x b ↔ Sum.inl b ∈ K.market.ends e ∧ 0 < x e := by
  simp [holdings, K.complete]
/-- A buyer releases its worst positive record. The fallback covers a buyer
of mass zero, which the short paper removes before running the sweep. -/
def worst (x : Record B S E → ℚ) (b : B) : Record B S E :=
  ((K.holdings x b).argmax (K.market.rank (.inl b))).getD (outside b)
def offers (x : Record B S E → ℚ) (s : S) : List (Record B S E) :=
  K.records.filter fun r => match r with
    | .inl e => decide (e ∈ K.retained ∧ K.site e = s) && K.accepts x (.inl (K.buyer e)) (bid e)
    | .inr _ => false
@[simp] theorem bid_mem_offers {x : Record B S E → ℚ} {s : S} {e : E} :
    bid e ∈ K.offers x s ↔ e ∈ K.retained ∧ K.site e = s ∧
      K.market.Accepts x (.inl (K.buyer e)) (bid e) := by
  simp [offers, K.complete, and_assoc]
@[simp] theorem slack_not_mem_offers (x : Record B S E → ℚ) (s : S) (v : Vertex B S) :
    Sum.inr v ∉ K.offers x s := by simp [offers]
/-- A site increases its best buyer-accepted ordinary bid, or its vacancy. -/
def proposal (x : Record B S E → ℚ) (s : S) : Record B S E :=
  ((K.offers x s).argmin (K.market.rank (.inr s))).getD (vacancy s)
theorem worst_mem {x : Record B S E → ℚ} {b : B} {e : Record B S E}
    (he : e ∈ K.holdings x b) : K.worst x b ∈ K.holdings x b := by
  unfold worst
  cases h : (K.holdings x b).argmax (K.market.rank (.inl b)) with
  | none => simp [List.argmax_eq_none.mp h] at he
  | some f => exact List.argmax_mem (m := f) (Option.mem_def.mpr h)
theorem worst_rank {x : Record B S E → ℚ} {b : B} {e : Record B S E}
    (he : e ∈ K.holdings x b) :
    K.market.rank (.inl b) e ≤ K.market.rank (.inl b) (K.worst x b) := by
  unfold worst
  cases h : (K.holdings x b).argmax (K.market.rank (.inl b)) with
  | none => simp [List.argmax_eq_none.mp h] at he
  | some f => exact List.le_of_mem_argmax he (Option.mem_def.mpr h)
theorem worst_incident (x : Record B S E → ℚ) (b : B) :
    Sum.inl b ∈ K.market.ends (K.worst x b) := by
  unfold worst
  cases h : (K.holdings x b).argmax (K.market.rank (.inl b)) with
  | none => simp [K.ends_outside]
  | some f => exact (K.mem_holdings.mp (List.argmax_mem (Option.mem_def.mpr h))).1
theorem rejects_worst (x : Record B S E → ℚ) (b : B) :
    ¬K.market.Accepts x (.inl b) (K.worst x b) := by
  rintro ⟨e, hinc, hlt, hpos⟩
  exact (K.worst_rank (K.mem_holdings.mpr ⟨hinc, hpos⟩)).not_gt hlt
theorem proposal_cases (x : Record B S E → ℚ) (s : S) :
    K.proposal x s ∈ K.offers x s ∨ K.proposal x s = vacancy s := by
  unfold proposal
  cases h : (K.offers x s).argmin (K.market.rank (.inr s)) with
  | none => exact Or.inr rfl
  | some f => exact Or.inl (List.argmin_mem (Option.mem_def.mpr h))
theorem proposal_rank {x : Record B S E → ℚ} {s : S} {e : Record B S E}
    (he : e ∈ K.offers x s) :
    K.market.rank (.inr s) (K.proposal x s) ≤ K.market.rank (.inr s) e := by
  unfold proposal
  cases h : (K.offers x s).argmin (K.market.rank (.inr s)) with
  | none => simp [List.argmin_eq_none.mp h] at he
  | some f => exact List.le_of_mem_argmin he (Option.mem_def.mpr h)
theorem proposal_bid {x : Record B S E → ℚ} {s : S} {e : E}
    (h : K.proposal x s = bid e) :
    e ∈ K.retained ∧ K.site e = s ∧ K.market.Accepts x (.inl (K.buyer e)) (bid e) := by
  rcases K.proposal_cases x s with hoff | hvac
  · apply K.bid_mem_offers.mp
    simpa [h] using hoff
  · simp [h] at hvac
theorem proposal_incident (x : Record B S E → ℚ) (s : S) :
    Sum.inr s ∈ K.market.ends (K.proposal x s) := by
  rcases K.proposal_cases x s with hoff | hvac
  · cases h : K.proposal x s with
    | inl e =>
      have he := K.proposal_bid h
      exact (K.site_mem_bid s e).mpr he.2.1.symm
    | inr v => exact False.elim (K.slack_not_mem_offers x s v (h ▸ hoff))
  · simp [hvac, K.ends_vacancy]
end Book
end Kintali.QuotaSweep
end

-- Kintali.QuotaSweep.Routing
section
open scoped BigOperators
open Function
namespace Kintali.QuotaSweep.Routing
variable {V : Type*} [DecidableEq V] [Fintype V]
/-- Extend the routing function by an absorbing terminal. -/
def advance (next : V → Option V) (u : Option V) : Option V := u.bind next
/-- A bounded decidable test for a positive return time. -/
def cyclic (next : V → Option V) (u : V) : Bool :=
  decide (∃ n : Fin (Fintype.card (Option V)),
    (advance next)^[n.val + 1] (some u) = some u)
theorem cyclic_iff {next : V → Option V} {u : V} :
    cyclic next u = true ↔ some u ∈ periodicPts (advance next) := by
  simp only [cyclic, decide_eq_true_eq]
  constructor
  · rintro ⟨n, h⟩
    exact mk_mem_periodicPts (Nat.succ_pos _) h
  · intro h
    let p := minimalPeriod (advance next) (some u)
    have hp : 0 < p := minimalPeriod_pos_of_mem_periodicPts h
    have hb : p ≤ Fintype.card (Option V) := minimalPeriod_le_card
    refine ⟨⟨p - 1, by omega⟩, ?_⟩
    change (advance next)^[p - 1 + 1] (some u) = some u
    rw [Nat.sub_add_cancel hp]
    exact isPeriodicPt_minimalPeriod _ _
/-- After at most the number of vertices, any orbit is periodic, including
an orbit absorbed at the terminal. -/
theorem periodic_after_card {W : Type*} [Fintype W] (f : W → W) (a : W) :
    f^[Fintype.card W] a ∈ periodicPts f := by
  let N := Fintype.card W
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N + 1) => f^[k.val] a) (by simp [N])
  have pair {i j : Fin (N + 1)} (hlt : i < j) (hij : f^[i.val] a = f^[j.val] a) :
      f^[N] a ∈ periodicPts f := by
    have hp : IsPeriodicPt f (j.val - i.val) (f^[i.val] a) := by
      change f^[j.val - i.val] (f^[i.val] a) = f^[i.val] a
      rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, ← hij]
    have hi : i.val ≤ N := by omega
    rw [← Nat.sub_add_cancel hi, iterate_add_apply]
    exact mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) (hp.apply_iterate _)
  rcases lt_or_gt_of_ne hne with h | h
  · exact pair h heq
  · exact pair h heq.symm
def incoming (next : V → Option V) (q : V → ℚ) (v : V) : ℚ :=
  ∑ u, if next u = some v then q u else 0
/-- The rate arriving after exactly `k` arcs. This formula visits each
initial vertex once for the requested destination. -/
def arrival (next : V → Option V) (inject : V → ℚ) (k : ℕ) (v : V) : ℚ :=
  ∑ u, if (advance next)^[k] (some u) = some v then inject u else 0
@[simp] theorem arrival_zero (next : V → Option V) (inject : V → ℚ) (v : V) :
    arrival next inject 0 v = inject v := by simp [arrival]
theorem incoming_arrival (next : V → Option V) (inject : V → ℚ) (k : ℕ) (v : V) :
    incoming next (arrival next inject k) v = arrival next inject (k + 1) v := by
  unfold incoming arrival
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [iterate_succ_apply']
  cases h : (advance next)^[k] (some a) with
  | none => simp [advance]
  | some b =>
    rw [Finset.sum_eq_single b]
    · by_cases hn : next b = some v <;> simp [advance, hn]
    · intro z _ hzb
      simp [Ne.symm hzb]
    · simp
/-- Total outgoing rates along the paths from each injection, evaluated
for at most the number of vertices including the terminal. -/
def pathRate (next : V → Option V) (inject : V → ℚ) (v : V) : ℚ :=
  ∑ k ∈ Finset.range (Fintype.card (Option V)), arrival next inject k v
theorem path_nonneg {next : V → Option V} {inject : V → ℚ} (h : ∀ u, 0 ≤ inject u) (v : V) :
    0 ≤ pathRate next inject v := by
  apply Finset.sum_nonneg
  intro k _
  exact Finset.sum_nonneg fun u _ => by split <;> simp_all
theorem path_conservation {next : V → Option V} (h : ∀ v, cyclic next v ≠ true)
    (inject : V → ℚ) (v : V) :
    pathRate next inject v = inject v + incoming next (pathRate next inject) v := by
  let N := Fintype.card (Option V)
  have hfinal (a : V) : (advance next)^[N] (some a) ≠ some v := by
    intro heq
    exact h v (cyclic_iff.mpr (heq ▸ periodic_after_card (advance next) (some a)))
  have hz : arrival next inject N v = 0 := by simp [arrival, hfinal]
  have hin : incoming next (pathRate next inject) v =
      ∑ k ∈ Finset.range N, arrival next inject (k + 1) v := by
    unfold incoming pathRate
    simp_rw [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => incoming_arrival next inject k v
  rw [hin, add_comm, ← arrival_zero next inject v]
  change (∑ k ∈ Finset.range N, arrival next inject k v) = _
  rw [← Finset.sum_range_succ' (fun k => arrival next inject k v), Finset.sum_range_succ, hz,
    add_zero]
end Kintali.QuotaSweep.Routing
end

-- Kintali.QuotaSweep.Cycle
section
open scoped BigOperators
open Function
namespace Kintali.QuotaSweep.Routing
variable {V : Type*} [DecidableEq V] [Fintype V]
/-- Bounded orbit membership. A periodic seed visits every member of its
cycle within the number of graph vertices, including the terminal. -/
def onCycle (next : V → Option V) (seed v : V) : Bool :=
  decide (∃ k : Fin (Fintype.card (Option V)), (advance next)^[k.val] (some seed) = some v)
theorem onCycle_iff {next : V → Option V} {seed v : V} (hs : cyclic next seed = true) :
    onCycle next seed v = true ↔ ∃ k : ℕ, (advance next)^[k] (some seed) = some v := by
  simp only [onCycle, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, hi⟩
  · rintro ⟨i, hi⟩
    let p := minimalPeriod (advance next) (some seed)
    have hp : 0 < p := minimalPeriod_pos_of_mem_periodicPts (cyclic_iff.mp hs)
    refine ⟨⟨i % p, (Nat.mod_lt _ hp).trans_le minimalPeriod_le_card⟩, ?_⟩
    exact iterate_mod_minimalPeriod_eq.trans hi
def around (next : V → Option V) (seed v : V) : ℚ := if onCycle next seed v then 1 else 0
theorem around_seed {next : V → Option V} {seed : V} (hs : cyclic next seed = true) :
    around next seed seed = 1 := by
  simp [around, (onCycle_iff hs).mpr ⟨0, rfl⟩]
theorem around_conservation {next : V → Option V} {seed : V} (hs : cyclic next seed = true)
    (v : V) : incoming next (around next seed) v = around next seed v := by
  let f := advance next
  obtain ⟨n, hn, hp⟩ := mem_periodicPts.mp (cyclic_iff.mp hs)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hperiod {u : V} (hu : onCycle next seed u = true) : some u ∈ periodicPts f := by
    obtain ⟨k, hk⟩ := (onCycle_iff hs).mp hu
    exact hk ▸ mk_mem_periodicPts hn (hp.apply_iterate k)
  by_cases hv : onCycle next seed v = true
  · obtain ⟨k, hk⟩ := (onCycle_iff hs).mp hv
    have hreach : f^[k+p+1] (some seed) = some v := by
      rw [Nat.add_assoc, iterate_add_apply, hp.eq]
      exact hk
    rw [iterate_succ_apply'] at hreach
    cases hu : f^[k+p] (some seed) with
    | none => rw [hu] at hreach; cases hreach
    | some u =>
      rw [hu] at hreach
      have hnext : next u = some v := hreach
      have hm := (onCycle_iff hs).mpr ⟨k+p, hu⟩
      unfold incoming
      rw [Finset.sum_eq_single u]
      · simp [hnext, around, hm, hv]
      · intro z _ hzu
        by_cases hz : onCycle next seed z = true
        · have hno : next z ≠ some v := fun he =>
            hzu (Option.some.inj ((bijOn_periodicPts f).injOn (hperiod hz) (hperiod hm)
              (he.trans hnext.symm)))
          simp [hno]
        · simp [around, hz]
      · simp
  · unfold incoming
    rw [Finset.sum_eq_zero]
    · simp [around, hv]
    · intro u _
      by_cases hu : onCycle next seed u = true
      · obtain ⟨k,hk⟩ := (onCycle_iff hs).mp hu
        have hno : next u ≠ some v := by
          intro he
          apply hv ((onCycle_iff hs).mpr ⟨k+1, ?_⟩)
          rw [iterate_succ_apply', hk]
          exact he
        simp [hno]
      · simp [around, hu]
end Kintali.QuotaSweep.Routing
end

-- Kintali.QuotaSweep.Preservation
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable (K : Book B S E)
theorem incident_buyers_eq {b c : B} {e : Record B S E}
    (hb : Sum.inl b ∈ K.market.ends e) (hc : Sum.inl c ∈ K.market.ends e) : b = c := by
  rcases e with e | b' | s
  · exact (K.buyer_mem_bid b e).mp hb |>.trans ((K.buyer_mem_bid c e).mp hc).symm
  · change Sum.inl b ∈ K.market.ends (outside b') at hb
    change Sum.inl c ∈ K.market.ends (outside b') at hc
    simp [K.ends_outside] at hb hc
    exact hb.trans hc.symm
  · change Sum.inl b ∈ K.market.ends (vacancy s) at hb
    simp [K.ends_vacancy] at hb
theorem incident_sites_eq {s t : S} {e : Record B S E}
    (hs : Sum.inr s ∈ K.market.ends e) (ht : Sum.inr t ∈ K.market.ends e) : s = t := by
  rcases e with e | b | s'
  · exact ((K.site_mem_bid s e).mp hs).trans ((K.site_mem_bid t e).mp ht).symm
  · change Sum.inr s ∈ K.market.ends (outside b) at hs
    simp [K.ends_outside] at hs
  · change Sum.inr s ∈ K.market.ends (vacancy s') at hs
    change Sum.inr t ∈ K.market.ends (vacancy s') at ht
    simp [K.ends_vacancy] at hs ht
    exact hs.trans ht.symm
theorem buyer_accepts_proposal {x : Record B S E → ℚ} {s : S} {b : B}
    (hb : Sum.inl b ∈ K.market.ends (K.proposal x s)) :
    K.market.Accepts x (.inl b) (K.proposal x s) := by
  rcases K.proposal_cases x s with hoff | hvac
  · cases h : K.proposal x s with
    | inl e =>
      have he := K.proposal_bid h
      rw [h] at hb
      rw [(K.buyer_mem_bid b e).mp hb]
      exact he.2.2
    | inr v => exact False.elim (K.slack_not_mem_offers x s v (h ▸ hoff))
  · simp [hvac, K.ends_vacancy] at hb
/-- A single update, including its endpoint, can create holdings only on
a proposal chosen at the start of the update. -/
def Purchases (x y : Record B S E → ℚ) : Prop :=
  ∀ e, 0 < y e → 0 < x e ∨ ∃ s, K.proposal x s = e
theorem buyer_support {x y : Record B S E → ℚ} (h : K.Purchases x y)
    {b : B} {e : Record B S E} (he : Sum.inl b ∈ K.market.ends e) (hp : 0 < y e) :
    0 < x e ∨ K.market.Accepts x (.inl b) e := by
  rcases h e hp with h | ⟨s, rfl⟩
  · exact Or.inl h
  · exact Or.inr (K.buyer_accepts_proposal he)
theorem buyer_accepts_antitone {x y : Record B S E → ℚ} (h : K.Purchases x y)
    {b : B} {e : Record B S E} (hy : K.market.Accepts y (.inl b) e) :
    K.market.Accepts x (.inl b) e := by
  obtain ⟨f, hf, hef, hyf⟩ := hy
  rcases K.buyer_support h hf hyf with hxf | ⟨g, hg, hfg, hxg⟩
  · exact ⟨f, hf, hef, hxf⟩
  · exact ⟨g, hg, hef.trans hfg, hxg⟩
variable [Fintype B] [Fintype S] [Fintype E]
/-- Both cycle and pressure updates preserve stability. Conservation of the
computed direction and the exhaustion test supply the first two side conditions. -/
theorem stable_of_purchases
    {x y : Record B S E → ℚ} {q q' : Vertex B S → ℚ}
    (hx : K.market.StableOn K.retainedRecords q x) (hy : ∀ e, 0 ≤ y e)
    (hbalance : ∀ v, (∑ e, if v ∈ K.market.ends e then y e else 0) = q' v)
    (h : K.Purchases x y) : K.market.StableOn K.retainedRecords q' y := by
  refine ⟨hy, hbalance, ?_, ?_⟩
  · intro r hr hp
    rcases h r hp with hpos | ⟨s, hprop⟩
    · exact hx.support r hr hpos
    · rcases r with e | b | s'
      · exact K.mem_retainedRecords.mpr (K.proposal_bid hprop).1
      · change (K.market.ends (outside b)).card = 2 at hr
        simp [K.ends_outside] at hr
      · change (K.market.ends (vacancy s')).card = 2 at hr
        simp [K.ends_vacancy] at hr
  · intro r hr hblock
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hr
    change K.market.Blocks y (bid e) at hblock
    have hbuy := K.buyer_accepts_antitone h (hblock.2 (.inl (K.buyer e)) (by simp))
    obtain ⟨f, hsite, hbetter, hyf⟩ :=
      hblock.2 (.inr (K.site e)) (by simp)
    rcases h f hyf with hxf | ⟨s, hprop⟩
    · apply hx.stable (bid e) (K.mem_retainedRecords.mpr he)
      refine ⟨K.bid_degree e, ?_⟩
      intro v hv
      simp only [K.ends_bid, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hbuy
      · exact ⟨f, hsite, hbetter, hxf⟩
    · have hss : s = K.site e := K.incident_sites_eq (hprop ▸ K.proposal_incident x s) hsite
      subst s
      have hp := K.proposal_rank (K.bid_mem_offers.mpr ⟨he, rfl, hbuy⟩)
      rw [hprop] at hp
      exact hp.not_gt hbetter
/-- Records that could still be exhausted. A positive buyer holding is
present; a currently absent ordinary bid can enter only if the buyer accepts it. -/
def remaining (x : Record B S E → ℚ) : Finset (Record B S E) :=
  Finset.univ.filter fun e => ∃ b : B, Sum.inl b ∈ K.market.ends e ∧
    (0 < x e ∨ K.accepts x (.inl b) e = true)
@[simp] theorem mem_remaining {x : Record B S E → ℚ} {r : Record B S E} :
    r ∈ K.remaining x ↔ ∃ b : B, Sum.inl b ∈ K.market.ends r ∧
      (0 < x r ∨ K.market.Accepts x (.inl b) r) := by simp [remaining]
theorem remaining_subset {x y : Record B S E → ℚ} (h : K.Purchases x y) :
    K.remaining y ⊆ K.remaining x := by
  intro e he
  obtain ⟨b, hb, hp | ha⟩ := K.mem_remaining.mp he
  · exact K.mem_remaining.mpr ⟨b, hb, K.buyer_support h hb hp⟩
  · exact K.mem_remaining.mpr ⟨b, hb, Or.inr (K.buyer_accepts_antitone h ha)⟩
/-- Exhausting one worst holding strictly decreases an integer bounded
by the number of market records, including at simultaneous exhaustions. -/
theorem remaining_card_lt {x y : Record B S E → ℚ} (h : K.Purchases x y) {b : B}
    (hp : 0 < x (K.worst x b)) (hzero : y (K.worst x b) = 0) :
    (K.remaining y).card < (K.remaining x).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (K.remaining_subset h) |>.mpr ?_
  refine ⟨K.worst x b, K.mem_remaining.mpr ⟨b, K.worst_incident x b, Or.inl hp⟩, ?_⟩
  intro he
  obtain ⟨c, hc, hc' | hc'⟩ := K.mem_remaining.mp he
  · simp [hzero] at hc'
  · have hcb := K.incident_buyers_eq hc (K.worst_incident x b)
    subst c
    exact K.rejects_worst x b (K.buyer_accepts_antitone h hc')
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.Rates
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable (K : Book B S E)
/-- The other endpoint of the record named by this vertex, with `none`
for an outside option or a vacancy. -/
def next (x : Record B S E → ℚ) : Vertex B S → Option (Vertex B S)
  | .inl b => match K.worst x b with
    | .inl e => some (.inr (K.site e))
    | .inr _ => none
  | .inr s => match K.proposal x s with
    | .inl e => some (.inl (K.buyer e))
    | .inr _ => none
theorem incoming_at_buyer (x : Record B S E → ℚ) (s : S) (b : B) :
    K.next x (.inr s) = some (.inl b) ↔ Sum.inl b ∈ K.market.ends (K.proposal x s) := by
  cases h : K.proposal x s with
  | inl e => simp [next, h, eq_comm]
  | inr v =>
    obtain hoff | hv := K.proposal_cases x s
    · exact False.elim (K.slack_not_mem_offers x s v (h ▸ hoff))
    · rw [hv] at h
      simp [next, hv, ← h, K.ends_vacancy]
theorem incoming_at_site (x : Record B S E → ℚ) (b : B) (s : S) :
    K.next x (.inl b) = some (.inr s) ↔ Sum.inr s ∈ K.market.ends (K.worst x b) := by
  cases h : K.worst x b with
  | inl e => simp [next, h, eq_comm]
  | inr v =>
    rcases v with c | t
    · simp [next, h, K.ends_outside]
    · have hi := K.worst_incident x b
      rw [h] at hi
      change Sum.inl b ∈ K.market.ends (vacancy t) at hi
      simp [K.ends_vacancy] at hi
@[simp] theorem no_buyer_to_buyer (x : Record B S E → ℚ) (b c : B) :
    K.next x (.inl b) ≠ some (.inl c) := by
  cases h : K.worst x b <;> simp [next, h]
@[simp] theorem no_site_to_site (x : Record B S E → ℚ) (s t : S) :
    K.next x (.inr s) ≠ some (.inr t) := by
  cases h : K.proposal x s <;> simp [next, h]
variable [Fintype B] [Fintype S] [Fintype E]
def received (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (e : Record B S E) : ℚ :=
  ∑ s : S, if K.proposal x s = e then q (.inr s) else 0
def released (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (e : Record B S E) : ℚ :=
  ∑ b : B, if K.worst x b = e then q (.inl b) else 0
def direction (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (e : Record B S E) : ℚ :=
  K.received x q e - K.released x q e
def move (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (δ : ℚ) (e : Record B S E) : ℚ :=
  x e + δ * K.direction x q e
omit [Fintype B] [Fintype E] in
theorem received_nonneg {x : Record B S E → ℚ} {q : Vertex B S → ℚ}
    (hq : ∀ v, 0 ≤ q v) (e : Record B S E) : 0 ≤ K.received x q e :=
  Finset.sum_nonneg fun _ _ => by split <;> simp_all
omit [Fintype S] [Fintype E] in
theorem released_nonneg {x : Record B S E → ℚ} {q : Vertex B S → ℚ}
    (hq : ∀ v, 0 ≤ q v) (e : Record B S E) : 0 ≤ K.released x q e :=
  Finset.sum_nonneg fun _ _ => by split <;> simp_all
omit [Fintype B] [Fintype E] in
theorem received_eq_zero_of_worst (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (b : B) :
    K.received x q (K.worst x b) = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  have hne : K.proposal x s ≠ K.worst x b := by
    intro heq
    have ha := K.buyer_accepts_proposal (heq.symm ▸ K.worst_incident x b)
    rw [heq] at ha
    exact K.rejects_worst x b ha
  simp [hne]
omit [Fintype S] [Fintype E] in
theorem released_worst (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (b : B) :
    K.released x q (K.worst x b) = q (.inl b) := by
  unfold released
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hne
    have hrec : K.worst x c ≠ K.worst x b := fun h =>
      hne (K.incident_buyers_eq (h ▸ K.worst_incident x c) (K.worst_incident x b))
    simp [hrec]
  · simp
omit [Fintype E] in
@[simp] theorem move_worst (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (δ : ℚ) (b : B) :
    K.move x q δ (K.worst x b) = x (K.worst x b) - δ * q (.inl b) := by
  simp [move, direction, K.received_eq_zero_of_worst, K.released_worst, sub_eq_add_neg]
omit [Fintype E] in
theorem move_nonneg {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {δ : ℚ}
    (hx : ∀ e, 0 ≤ x e) (hq : ∀ v, 0 ≤ q v) (hδ : 0 ≤ δ)
    (hmax : ∀ b, δ * q (.inl b) ≤ x (K.worst x b)) (e : Record B S E) :
    0 ≤ K.move x q δ e := by
  by_cases he : ∃ b, K.worst x b = e
  · obtain ⟨b, rfl⟩ := he
    rw [K.move_worst]
    exact sub_nonneg.mpr (hmax b)
  · have hz : K.released x q e = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      simp [show K.worst x b ≠ e from fun h => he ⟨b, h⟩]
    simp only [move, direction, hz, sub_zero]
    exact add_nonneg (hx e) (mul_nonneg hδ (K.received_nonneg hq e))
omit [Fintype E] in
theorem move_purchases {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {δ : ℚ}
    (hq : ∀ v, 0 ≤ q v) (hδ : 0 ≤ δ) : K.Purchases x (K.move x q δ) := by
  intro e hp
  by_cases he : ∃ s, K.proposal x s = e
  · exact Or.inr he
  · have hz : K.received x q e = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      simp [show K.proposal x s ≠ e from fun h => he ⟨s, h⟩]
    simp only [move, direction, hz, zero_sub, mul_neg, ← sub_eq_add_neg] at hp
    exact Or.inl (hp.trans_le (sub_le_self _ (mul_nonneg hδ (K.released_nonneg hq e))))
/-- Sum the quantities carried by a finite set of labelled arcs at an endpoint. -/
theorem sum_assign {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (label : A → R) (q : A → ℚ) (P : R → Prop) [DecidablePred P] :
    (∑ e : R, if P e then ∑ a : A, (if label a = e then q a else 0) else 0) =
    ∑ a : A, if P (label a) then q a else 0 := by
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (label a)]
  · simp
  · intro e _ hne
    simp [Ne.symm hne]
  · simp
def injection (rate : S → ℚ) : Vertex B S → ℚ := Sum.elim (fun _ => 0) rate
def quota (rate : S → ℚ) (mass : B → ℚ) (t : ℚ) : Vertex B S → ℚ :=
  Sum.elim mass (fun s => rate s * t)
omit [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S] in
theorem quota_eq_pressureQuota (rate : S → ℚ) (mass : B → ℚ) (t : ℚ) :
    quota rate mass t = Market.pressureQuota (Sum.elim (fun _ => false) (fun _ => true))
      (injection rate) (Sum.elim mass (fun _ => 0)) t := by
  funext v
  cases v <;> rfl
theorem sum_direction {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {rate : S → ℚ} {speed : ℚ}
    (hflow : ∀ v, q v = speed * injection rate v + Routing.incoming (K.next x) q v)
    (v : Vertex B S) :
    (∑ e, if v ∈ K.market.ends e then K.direction x q e else 0) = speed * injection rate v := by
  have splitSub (p : Prop) [Decidable p] (a b : ℚ) :
      (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) := by
    by_cases h : p <;> simp [h]
  simp only [direction, splitSub, Finset.sum_sub_distrib, received, released, sum_assign]
  rcases v with b | s
  · have hown (c : B) : Sum.inl b ∈ K.market.ends (K.worst x c) ↔ c = b :=
      ⟨fun h => K.incident_buyers_eq (K.worst_incident x c) h,
       by rintro rfl; exact K.worst_incident x c⟩
    simp_rw [← K.incoming_at_buyer, hown]
    have h := hflow (.inl b)
    simp [injection, Routing.incoming, Fintype.sum_sum_type] at h
    simp [injection, h]
  · have hown (t : S) : Sum.inr s ∈ K.market.ends (K.proposal x t) ↔ t = s :=
      ⟨fun h => K.incident_sites_eq (K.proposal_incident x t) h,
       by rintro rfl; exact K.proposal_incident x t⟩
    simp_rw [hown, ← K.incoming_at_site]
    have h := hflow (.inr s)
    simp [injection, Routing.incoming, Fintype.sum_sum_type] at h
    simp [injection, h]
/-- All balances, feasibility, support and stability hold at each point of
the affine step up to and including its first exhaustion. -/
theorem stable_move {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {rate : S → ℚ}
    {mass : B → ℚ} {t δ speed : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x)
    (hq : ∀ v, 0 ≤ q v) (hδ : 0 ≤ δ)
    (hmax : ∀ b, δ * q (.inl b) ≤ x (K.worst x b))
    (hflow : ∀ v, q v = speed * injection rate v + Routing.incoming (K.next x) q v) :
    K.market.StableOn K.retainedRecords (quota rate mass (t + δ * speed)) (K.move x q δ) := by
  apply K.stable_of_purchases hx (K.move_nonneg hx.nonneg hq hδ hmax) _ (K.move_purchases hq hδ)
  intro v
  have splitMove (e : Record B S E) : (if v ∈ K.market.ends e then K.move x q δ e else 0) =
      (if v ∈ K.market.ends e then x e else 0) + δ *
        (if v ∈ K.market.ends e then K.direction x q e else 0) := by
    by_cases h : v ∈ K.market.ends e <;> simp [h, move]
  simp only [splitMove, Finset.sum_add_distrib, ← Finset.mul_sum, hx.balance, K.sum_direction hflow]
  cases v <;> simp [injection, quota]
  ring
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.GraphCycle
section
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] (K : Book B S E)
/-- Each buyer is listed by the position of its outside record. -/
def buyerOrder : List B :=
  K.records.filterMap fun r => match r with
    | .inr (.inl b) => some b
    | _ => none
omit [Fintype B] [Fintype S] in
theorem mem_buyerOrder (b : B) : b ∈ K.buyerOrder := by
  exact List.mem_filterMap.mpr ⟨outside b, K.complete _, rfl⟩
def cycleBuyer (x : Record B S E → ℚ) : Option B :=
  K.buyerOrder.find? fun b => Routing.cyclic (K.next x) (.inl b)
def hasCycle (x : Record B S E → ℚ) : Bool := (K.cycleBuyer x).isSome
def aroundCycle (x : Record B S E → ℚ) (v : Vertex B S) : ℚ :=
  match K.cycleBuyer x with
  | some b => Routing.around (K.next x) (.inl b) v
  | none => 0
private theorem cyclic_buyer_of_vertex {x : Record B S E → ℚ} {v : Vertex B S}
    (hv : Routing.cyclic (K.next x) v = true) :
    ∃ b, Routing.cyclic (K.next x) (.inl b) = true := by
  rcases v with b | s
  · exact ⟨b, hv⟩
  · let f := Routing.advance (K.next x)
    have hb := Function.bijOn_periodicPts f
    have hp := Routing.cyclic_iff.mp hv
    have hnone : (none : Option (Vertex B S)) ∈ Function.periodicPts f :=
      Function.mk_mem_periodicPts (by decide : 0 < 1) (by rfl)
    cases hn : K.next x (.inr s) with
    | none =>
      have he : f (some (.inr s)) = f none := hn
      cases hb.injOn hp hnone he
    | some v =>
      rcases v with b | t
      · exact ⟨b, Routing.cyclic_iff.mpr (hn ▸ hb.mapsTo hp)⟩
      · exact False.elim (K.no_site_to_site x s t hn)
theorem no_cyclic_vertex {x : Record B S E → ℚ} (h : K.hasCycle x ≠ true)
    (v : Vertex B S) : Routing.cyclic (K.next x) v ≠ true := by
  intro hv
  obtain ⟨b, hb⟩ := K.cyclic_buyer_of_vertex hv
  cases hseed : K.cycleBuyer x with
  | none => exact (List.find?_eq_none.mp hseed b (K.mem_buyerOrder b)) hb
  | some c => simp [hasCycle, hseed] at h
theorem aroundCycle_conservation (x : Record B S E → ℚ) (v : Vertex B S) :
    Routing.incoming (K.next x) (K.aroundCycle x) v = K.aroundCycle x v := by
  cases hseed : K.cycleBuyer x with
  | none => simp [aroundCycle, Routing.incoming, hseed]
  | some b =>
    have hs : Routing.cyclic (K.next x) (.inl b) = true := List.find?_some (p := fun c => Routing.cyclic (K.next x) (.inl c)) hseed
    have he : K.aroundCycle x = Routing.around (K.next x) (.inl b) := by funext u; simp [aroundCycle, hseed]
    rw [he]
    exact Routing.around_conservation hs v
theorem aroundCycle_seed {x : Record B S E → ℚ} (hc : K.hasCycle x = true) :
    ∃ b, K.aroundCycle x (.inl b) = 1 := by
  cases hseed : K.cycleBuyer x with
  | none => simp [hasCycle, hseed] at hc
  | some b =>
    have hs : Routing.cyclic (K.next x) (.inl b) = true := List.find?_some (p := fun c => Routing.cyclic (K.next x) (.inl c)) hseed
    exact ⟨b, by simp [aroundCycle, hseed, Routing.around_seed hs]⟩
theorem aroundCycle_zero_or_one (x : Record B S E → ℚ) (v : Vertex B S) :
    K.aroundCycle x v = 0 ∨ K.aroundCycle x v = 1 := by
  cases h : K.cycleBuyer x with
  | none => simp [aroundCycle, h]
  | some b => by_cases hu : Routing.onCycle (K.next x) (.inl b) v <;> simp [aroundCycle, h, Routing.around, hu]
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.Events
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] (K : Book B S E)
def speed (x : Record B S E → ℚ) : ℚ := if K.hasCycle x then 0 else 1
def through (x : Record B S E → ℚ) (rate : S → ℚ) (v : Vertex B S) : ℚ :=
  if K.hasCycle x then K.aroundCycle x v
  else Routing.pathRate (K.next x) (injection rate) v
theorem through_nonneg {rate : S → ℚ} (hr : ∀ s, 0 ≤ rate s) (x : Record B S E → ℚ)
    (v : Vertex B S) : 0 ≤ K.through x rate v := by
  unfold through
  split
  · rcases K.aroundCycle_zero_or_one x v with h | h <;> simp [h]
  · exact Routing.path_nonneg (fun u => by cases u <;> simp [injection, hr]) v
theorem through_conservation (x : Record B S E → ℚ) (rate : S → ℚ) (v : Vertex B S) :
    K.through x rate v = K.speed x * injection rate v +
      Routing.incoming (K.next x) (K.through x rate) v := by
  by_cases h : K.hasCycle x = true
  · have he : K.through x rate = K.aroundCycle x := funext fun z => by simp [through, h]
    simpa [he, speed, h] using (K.aroundCycle_conservation x v).symm
  · have h' := K.no_cyclic_vertex h
    have he : K.through x rate = Routing.pathRate (K.next x) (injection rate) :=
      funext fun z => by simp [through, h]
    simpa [he, speed, h] using Routing.path_conservation h' (injection rate) v
theorem cycle_buyer {x : Record B S E → ℚ} (hc : K.hasCycle x = true) (rate : S → ℚ) :
    ∃ b, 0 < K.through x rate (.inl b) := by
  obtain ⟨b, hb⟩ := K.aroundCycle_seed hc
  exact ⟨b, by simp [through, hc, hb]⟩
/-- Even a book with zero-mass dummy buyers works. Positive release flow at
a buyer comes from an ordinary proposal that the buyer accepts. -/
theorem worst_positive_of_flow {x : Record B S E → ℚ} {rate : S → ℚ}
    (hr : ∀ s, 0 ≤ rate s) {b : B} (hb : 0 < K.through x rate (.inl b)) :
    0 < x (K.worst x b) := by
  have hflow := K.through_conservation x rate (.inl b)
  simp [injection, Routing.incoming, Fintype.sum_sum_type] at hflow
  rw [hflow] at hb
  obtain ⟨s, _, hs⟩ := (Finset.sum_pos_iff_of_nonneg (fun s _ => by
    split <;> simp [K.through_nonneg hr])).mp hb
  by_cases hn : K.next x (.inr s) = some (.inl b)
  · obtain ⟨e, he, _, hp⟩ := K.buyer_accepts_proposal ((K.incoming_at_buyer x s b).mp hn)
    exact (K.mem_holdings.mp (K.worst_mem (K.mem_holdings.mpr ⟨he, hp⟩))).2
  · simp [hn] at hs
def exhaustions (x : Record B S E → ℚ) (rate : S → ℚ) : Finset ℚ :=
  (Finset.univ.filter fun b => 0 < K.through x rate (.inl b)).image
    (fun b => x (K.worst x b) / K.through x rate (.inl b))
@[simp] theorem mem_exhaustions {x : Record B S E → ℚ} {rate : S → ℚ} {d : ℚ} :
    d ∈ K.exhaustions x rate ↔ ∃ b, 0 < K.through x rate (.inl b) ∧
      x (K.worst x b) / K.through x rate (.inl b) = d := by
  simp [exhaustions]
def times (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) : Finset ℚ :=
  if K.hasCycle x then K.exhaustions x rate else insert (upper - t) (K.exhaustions x rate)
theorem times_nonempty (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) :
    (K.times x rate t upper).Nonempty := by
  by_cases hc : K.hasCycle x = true
  · obtain ⟨b, hb⟩ := K.cycle_buyer hc rate
    refine ⟨x (K.worst x b) / K.through x rate (.inl b), ?_⟩
    simpa only [times, hc, ↓reduceIte, K.mem_exhaustions] using
      (show ∃ c, 0 < K.through x rate (.inl c) ∧
        x (K.worst x c) / K.through x rate (.inl c) =
          x (K.worst x b) / K.through x rate (.inl b) from ⟨b, hb, rfl⟩)
  · simp [times, hc]
/-- Exact end of the current graph stage, before applying a budget stop. -/
def duration (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) : ℚ :=
  (K.times x rate t upper).min' (K.times_nonempty x rate t upper)
theorem duration_mem (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) :
    K.duration x rate t upper ∈ K.times x rate t upper :=
  Finset.min'_mem _ _
theorem duration_pos {x : Record B S E → ℚ} {rate : S → ℚ} {t upper : ℚ}
    (hw : ∀ b, 0 < K.through x rate (.inl b) → 0 < x (K.worst x b)) (ht : t < upper) :
    0 < K.duration x rate t upper := by
  have hp {d : ℚ} (hd : d ∈ K.exhaustions x rate) : 0 < d := by
    obtain ⟨b, hb, rfl⟩ := K.mem_exhaustions.mp hd
    exact div_pos (hw b hb) hb
  have hd := K.duration_mem x rate t upper
  by_cases hc : K.hasCycle x = true
  · exact hp (by simpa [times, hc] using hd)
  · simp only [times, Bool.not_eq_true _ |>.mp hc, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert] at hd
    exact hd.elim (fun h => h ▸ sub_pos.mpr ht) hp
theorem no_overdraft {x : Record B S E → ℚ} {rate : S → ℚ} {t upper δ : ℚ}
    (hx : ∀ e, 0 ≤ x e) (hr : ∀ s, 0 ≤ rate s) (hδ : δ ≤ K.duration x rate t upper) (b : B) :
    δ * K.through x rate (.inl b) ≤ x (K.worst x b) := by
  by_cases hb : 0 < K.through x rate (.inl b)
  · apply (le_div_iff₀ hb).mp
    apply hδ.trans (Finset.min'_le _ _ ?_)
    have hm := K.mem_exhaustions.mpr (show ∃ c, 0 < K.through x rate (.inl c) ∧
      x (K.worst x c) / K.through x rate (.inl c) =
        x (K.worst x b) / K.through x rate (.inl b) from ⟨b, hb, rfl⟩)
    by_cases hc : K.hasCycle x = true <;> simp [times, hc, hm]
  · rw [le_antisymm (le_of_not_gt hb) (K.through_nonneg hr x (.inl b)), mul_zero]
    exact hx _
theorem pressure_le_upper {x : Record B S E → ℚ} {rate : S → ℚ} {t upper : ℚ}
    (ht : t ≤ upper) :
    t + K.duration x rate t upper * K.speed x ≤ upper := by
  by_cases hc : K.hasCycle x = true
  · simpa [speed, hc] using ht
  · have h : K.duration x rate t upper ≤ upper - t :=
      Finset.min'_le _ _ (by simp [times, hc])
    simpa [speed, hc] using (by linarith : t + K.duration x rate t upper ≤ upper)
theorem upper_or_exhaustion (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) :
    t + K.duration x rate t upper * K.speed x = upper ∨
    ∃ b, 0 < K.through x rate (.inl b) ∧
      K.move x (K.through x rate) (K.duration x rate t upper) (K.worst x b) = 0 := by
  let δ := K.duration x rate t upper
  have exhaustion (he : δ ∈ K.exhaustions x rate) :
      ∃ b, 0 < K.through x rate (.inl b) ∧ K.move x (K.through x rate) δ (K.worst x b) = 0 := by
    obtain ⟨b, hb, hδ⟩ := K.mem_exhaustions.mp he
    exact ⟨b, hb, by simp [← hδ, hb.ne']⟩
  have hd : δ ∈ K.times x rate t upper := K.duration_mem x rate t upper
  by_cases hc : K.hasCycle x = true
  · exact Or.inr (exhaustion (by simpa [times, hc] using hd))
  · simp only [times, Bool.not_eq_true _ |>.mp hc, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert] at hd
    rcases hd with h | he
    · exact Or.inl (by change t + δ * K.speed x = upper; simp [h, speed, hc])
    · exact Or.inr (exhaustion he)
theorem stable_segment [Fintype E] {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ}
    {t upper δ : ℚ} (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x)
    (hr : ∀ s, 0 ≤ rate s) (hδ : 0 ≤ δ) (hle : δ ≤ K.duration x rate t upper) :
    K.market.StableOn K.retainedRecords (quota rate mass (t + δ * K.speed x))
      (K.move x (K.through x rate) δ) :=
  K.stable_move hx (K.through_nonneg hr x) hδ (K.no_overdraft hx.nonneg hr hle)
    (K.through_conservation x rate)
end Kintali.QuotaSweep.Book
end

-- QuotaMarket
section
namespace QuotaMarket
open BigOperators ComplexityTheory BitstringEncoding PolyTimeLib
abbrev Bid := ℕ × ℕ × ℕ
abbrev Input := ℕ × List ℚ × List ℚ × List Bid × ℚ
def buys (z : Input) := z.2.1
def rates (z : Input) := z.2.2.1
def bids (z : Input) := z.2.2.2.1
def target (z : Input) := z.2.2.2.2
abbrev Edge (z : Input) := Fin (bids z).length
def buyer (z : Input) (e : Edge z) := ((bids z).get e).1
def site (z : Input) (e : Edge z) := ((bids z).get e).2.1
def rank (z : Input) (e : Edge z) := ((bids z).get e).2.2
structure Valid (z : Input) : Prop where
  buys_pos : ∀ a ∈ buys z, 0<a
  sites_pos : ∀ d ∈ rates z, 0<d
  indices : ∀ e : Edge z, buyer z e<(buys z).length ∧ site z e<(rates z).length
  prefs : ∀ i j : Edge z, i≠j → buyer z i=buyer z j → rank z i≠rank z j ∧ buyer z i<z.1
  pos : 0<target z
  high : target z < ∑ e : Edge z, if z.1≤buyer z e then (buys z)[buyer z e]?.getD 0 else 0
def edgeVal {z : Input} (a : List ℚ) (e : Edge z) := a[e.val]?.getD 0
end QuotaMarket
end

-- Kintali.QuotaSweep.Endpoints
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] [Fintype E] (K : Book B S E)
def initial (mass : B → ℚ) : Record B S E → ℚ
  | .inl _ => 0
  | .inr (.inl b) => mass b
  | .inr (.inr _) => 0
theorem initial_stable (rate : S → ℚ) {mass : B → ℚ} (hm : ∀ b, 0 ≤ mass b) :
    K.market.StableOn K.retainedRecords (quota rate mass 0) (initial mass) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (e | b | s) <;> simp [initial, hm]
  · rintro (b | s) <;>
      simp [Fintype.sum_sum_type, initial, K.ends_outside, quota]
  · rintro (e | b | s) he hpos
    · simp [initial] at hpos
    · change (K.market.ends (outside b)).card = 2 at he
      simp [K.ends_outside] at he
    · simp [initial] at hpos
  · intro r hr hb
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hr
    have hsite : Sum.inr (K.site e) ∈ K.market.ends (bid e) := by simp
    obtain ⟨f, hf, _, hp⟩ := hb.2 (.inr (K.site e)) hsite
    rcases f with f | b | s
    · simp [initial] at hp
    · change Sum.inr (K.site e) ∈ K.market.ends (outside b) at hf
      simp [K.ends_outside] at hf
    · simp [initial] at hp
/-- The budget variable is the sum of private outside balances. The paper's
target for it is `σ*r`, since total purchased private mass is `σ*(m₊-r)`. -/
def privateOutside (privateBuyers : Finset B) (x : Record B S E → ℚ) : ℚ :=
  ∑ b ∈ privateBuyers, x (outside b)
omit [Fintype E] in
theorem privateOutside_move (p : Finset B) (x : Record B S E → ℚ)
    (q : Vertex B S → ℚ) (δ : ℚ) :
    privateOutside p (K.move x q δ) = privateOutside p x +
      δ * privateOutside p (K.direction x q) := by
  simp [privateOutside, move, Finset.sum_add_distrib, Finset.mul_sum]
/-- Purchases of all ordinary bids at a site. -/
def sitePurchases (s : S) (x : Record B S E → ℚ) : ℚ :=
  ∑ e : E, if K.site e = s then x (bid e) else 0
theorem vacancy_balance {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ} {t : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x) (s : S) :
    K.sitePurchases s x + x (vacancy s) = rate s * t := by
  have h := hx.balance (.inr s)
  simpa [Fintype.sum_sum_type, sitePurchases, K.ends_bid, K.ends_outside, K.ends_vacancy,
    quota, eq_comm] using h
/-- Vacancy forces the outside balance of each buyer with a retained bid at
this site to vanish if that buyer would strictly prefer the bid to outside. -/
theorem private_filled_of_vacancy {x : Record B S E → ℚ} {q : Vertex B S → ℚ}
    (hx : K.market.StableOn K.retainedRecords q x) {e : E} (he : e ∈ K.retained)
    (hv : 0 < x (vacancy (K.site e))) : x (outside (K.buyer e)) = 0 := by
  apply le_antisymm _ (hx.nonneg _)
  by_contra! hp
  apply hx.stable (bid e) (K.mem_retainedRecords.mpr he)
  refine ⟨K.bid_degree e, ?_⟩
  intro v h
  simp only [K.ends_bid, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · refine ⟨outside (K.buyer e), by simp [K.ends_outside], ?_, hp⟩
    exact K.market.slack_last _ (by simp [K.ends_outside]) _ (by simp [K.ends_outside]) _
      (by simp) (by simp)
  · refine ⟨vacancy (K.site e), by simp [K.ends_vacancy], ?_, hv⟩
    exact K.market.slack_last _ (by simp [K.ends_vacancy]) _ (by simp [K.ends_vacancy]) _
      (by simp) (by simp)
theorem buyer_balance {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ} {t : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x) (b : B) :
    (∑ e : E, if K.buyer e = b then x (bid e) else 0) + x (outside b) = mass b := by
  have h := hx.balance (.inl b)
  simpa [Fintype.sum_sum_type, K.ends_bid, K.ends_outside, K.ends_vacancy, quota, eq_comm] using h
/-- Counting each bid in its buyer row bounds a site's purchases by the
combined masses of its incident buyers, including all private buyers there. -/
theorem sitePurchases_le_mass {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ} {t : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x) (s : S)
    (buyers : Finset B) (hin : ∀ e, K.site e = s → K.buyer e ∈ buyers) :
    K.sitePurchases s x ≤ ∑ b ∈ buyers, mass b := by
  have hsum : K.sitePurchases s x = ∑ b ∈ buyers, ∑ e : E,
      if K.buyer e = b then (if K.site e = s then x (bid e) else 0) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : K.site e = s
    · simp [he, hin e he]
    · simp [he]
  rw [hsum]
  apply Finset.sum_le_sum
  intro b _
  have hbound : (∑ e : E, if K.buyer e = b then
      (if K.site e = s then x (bid e) else 0) else 0) ≤
      ∑ e : E, if K.buyer e = b then x (bid e) else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases hb : K.buyer e = b <;> by_cases hs : K.site e = s <;> simp [hb, hs, hx.nonneg]
  exact hbound.trans ((le_add_of_nonneg_right (hx.nonneg (outside b))).trans_eq
    (K.buyer_balance hx b))
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.Run
section
open scoped BigOperators
namespace Kintali.QuotaSweep
structure State (B S E : Type*) where
  pressure : ℚ
  allocation : Record B S E → ℚ
structure Parameters (B S : Type*) where
  rate : S → ℚ
  mass : B → ℚ
  privateBuyers : Finset B
  upper : ℚ
  target : ℚ
namespace Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable (K : Book B S E)
variable [Fintype B] [Fintype S]
def segment (P : Parameters B S) (z : State B S E) (δ : ℚ) : State B S E :=
  ⟨z.pressure + δ * K.speed z.allocation, K.move z.allocation (K.through z.allocation P.rate) δ⟩
def budgetSlope (P : Parameters B S) (z : State B S E) : ℚ :=
  privateOutside P.privateBuyers (K.direction z.allocation (K.through z.allocation P.rate))
def budgetTime (P : Parameters B S) (z : State B S E) : ℚ :=
  (P.target - privateOutside P.privateBuyers z.allocation) / K.budgetSlope P z
theorem budget_affine (P : Parameters B S) (z : State B S E) (δ : ℚ) :
    privateOutside P.privateBuyers (K.segment P z δ).allocation =
      privateOutside P.privateBuyers z.allocation + δ * K.budgetSlope P z := by
  simp [segment, budgetSlope, K.privateOutside_move]
theorem crossing_time {P : Parameters B S} {z : State B S E} {δ : ℚ}
    (hδ : 0 < δ) (hstart : P.target < privateOutside P.privateBuyers z.allocation)
    (hend : privateOutside P.privateBuyers (K.segment P z δ).allocation ≤ P.target) :
    0 < K.budgetTime P z ∧ K.budgetTime P z ≤ δ ∧ K.budgetSlope P z < 0 ∧
      privateOutside P.privateBuyers (K.segment P z (K.budgetTime P z)).allocation = P.target := by
  rw [K.budget_affine] at hend ⊢
  have hs : K.budgetSlope P z < 0 := by
    by_contra! h
    linarith [mul_nonneg hδ.le h]
  refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr hstart) hs, (div_le_iff_of_neg hs).mpr ?_, hs, ?_⟩
  · linarith
  · rw [budgetTime, div_mul_cancel₀ _ hs.ne]
    ring
variable [Fintype E]
def Feasible (P : Parameters B S) (z : State B S E) : Prop :=
  K.market.StableOn K.retainedRecords (quota P.rate P.mass z.pressure) z.allocation
theorem feasible_segment {P : Parameters B S} {z : State B S E} (hz : K.Feasible P z)
    (hr : ∀ s, 0 ≤ P.rate s) {δ : ℚ} (hδ : 0 ≤ δ)
    (hle : δ ≤ K.duration z.allocation P.rate z.pressure P.upper) :
    K.Feasible P (K.segment P z δ) := by
  simpa [Feasible, segment] using K.stable_segment hz hr hδ hle
/-- Existence needs only one stable budget crossing. A non-crossing event
strictly reduces the number of remaining records. -/
theorem contact_exists (P : Parameters B S) (hr : ∀ s, 0 ≤ P.rate s)
    (hm : ∀ b, 0 ≤ P.mass b) (hu : 0 < P.upper)
    (hstart : P.target < ∑ b ∈ P.privateBuyers, P.mass b)
    (hupper : ∀ z, K.Feasible P z → z.pressure = P.upper →
      privateOutside P.privateBuyers z.allocation < P.target) :
    ∃ z, K.Feasible P z ∧ 0 ≤ z.pressure ∧ privateOutside P.privateBuyers z.allocation = P.target := by
  have advance (fuel : ℕ) (z : State B S E) (hz : K.Feasible P z)
      (hn : 0 ≤ z.pressure) (ht : z.pressure < P.upper)
      (hb : P.target < privateOutside P.privateBuyers z.allocation)
      (hc : (K.remaining z.allocation).card < fuel) :
      ∃ y, K.Feasible P y ∧ 0 ≤ y.pressure ∧ privateOutside P.privateBuyers y.allocation = P.target := by
    induction fuel generalizing z with
    | zero => omega
    | succ n ih =>
      let δ := K.duration z.allocation P.rate z.pressure P.upper
      let y := K.segment P z δ
      have hw := fun b => K.worst_positive_of_flow (x := z.allocation) hr (b := b)
      have hd : 0 < δ := K.duration_pos hw ht
      have hs : 0 ≤ K.speed z.allocation := by unfold speed; split <;> decide
      have hy := K.feasible_segment hz hr hd.le le_rfl
      by_cases cross : privateOutside P.privateBuyers y.allocation ≤ P.target
      · obtain ⟨hp,hle,_,eq⟩ := K.crossing_time hd hb cross
        exact ⟨_,K.feasible_segment hz hr hp.le hle,add_nonneg hn (mul_nonneg hp.le hs),eq⟩
      · have below := lt_of_not_ge cross
        have ne : y.pressure ≠ P.upper := fun eq => (hupper y hy eq).asymm below
        obtain ⟨b,hrate,hzero⟩ := (K.upper_or_exhaustion z.allocation P.rate z.pressure P.upper).resolve_left ne
        have purchases := K.move_purchases (x := z.allocation) (K.through_nonneg hr z.allocation) hd.le
        have drop : (K.remaining y.allocation).card < (K.remaining z.allocation).card :=
          K.remaining_card_lt purchases (hw b hrate) hzero
        exact ih y hy (add_nonneg hn (mul_nonneg hd.le hs))
          (lt_of_le_of_ne (K.pressure_le_upper ht.le) ne) below (by omega)
  exact advance _ ⟨0,initial P.mass⟩ (K.initial_stable P.rate hm) le_rfl hu hstart
    (Nat.lt_succ_of_le (Finset.card_le_univ _))

end Book
end Kintali.QuotaSweep
end

-- StaticClock
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book
open Computability BigOperators ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP lenP getP idsP)
variable {A X : Type} [BitstringEncoding A] [BitstringEncoding X]
theorem catP {f g : A → List X} (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun a => f a ++ g a) :=
  isPolyTime_comp (g:=fun p : List X × List X => p.1++p.2) (isPolyTime_pair hf hg) isPolyTime_append
end StaticBook
end

-- Kintali.QuoteSearch.PrefixSearch
section
namespace Kintali.QuoteSearch
/-- Bounded binary search on a closed interval of possible prefix lengths. -/
def locate (accepts : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo else
      let mid := lo + (hi - lo) / 2
      if accepts mid then locate accepts fuel (mid + 1) hi
      else locate accepts fuel lo mid
def prefixLength (accepts : ℕ → Bool) (quotes : ℕ) : ℕ :=
  locate accepts (quotes.log2 + 1) 0 quotes
private theorem locate_eq {accepts : ℕ → Bool} {n k lo hi fuel : ℕ}
    (hCut : ∀ i < n, accepts i = true ↔ i < k)
    (hlo : lo ≤ k) (hhi : k ≤ hi) (hn : hi ≤ n) (hWidth : hi - lo < 2 ^ fuel) :
    locate accepts fuel lo hi = k := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [locate]
    simp only [pow_zero] at hWidth
    omega
  | succ t ih =>
    by_cases hStop : hi ≤ lo
    · rw [locate, if_pos hStop]
      omega
    · let mid := lo + (hi - lo) / 2
      have hmn : mid < n := by dsimp [mid]; omega
      have hml : lo ≤ mid := by dsimp [mid]; omega
      have hmh : mid < hi := by dsimp [mid]; omega
      rw [pow_succ] at hWidth
      have hleft : mid - lo < 2 ^ t := by dsimp [mid]; omega
      have hright : hi - (mid + 1) < 2 ^ t := by dsimp [mid]; omega
      rw [locate, if_neg hStop]
      change (if accepts mid then locate accepts t (mid + 1) hi
        else locate accepts t lo mid) = k
      cases he : accepts mid
      · have hk : k ≤ mid := by
          by_contra! hlt
          have htrue := (hCut mid hmn).mpr hlt
          simp [he] at htrue
        simp only [Bool.false_eq_true, ite_false]
        exact ih hlo hk (hmh.le.trans hn) hleft
      · have hk : mid < k := (hCut mid hmn).mp he
        simp only [ite_true]
        exact ih hk hhi hn hright
theorem prefixLength_eq {accepts : ℕ → Bool} {quotes k : ℕ} (hk : k ≤ quotes)
    (hCut : ∀ i < quotes, accepts i = true ↔ i < k) :
    prefixLength accepts quotes = k :=
  locate_eq hCut (Nat.zero_le k) hk (Nat.le_refl _) Nat.lt_log2_self
/-- If acceptance is prefix-closed, the executable search yields its
entire prefix. The search performs at most `quotes.log2 + 1` oracle
comparisons. -/
theorem prefixLength_spec {accepts : ℕ → Bool} (quotes : ℕ)
    (hClosed : ∀ a b, a ≤ b → b < quotes → accepts b = true → accepts a = true) :
    prefixLength accepts quotes ≤ quotes ∧
      ∀ i < quotes, accepts i = true ↔ i < prefixLength accepts quotes := by
  let existsStop : ∃ i, quotes ≤ i ∨ accepts i = false := ⟨quotes, Or.inl (Nat.le_refl _)⟩
  let k := Nat.find existsStop
  have hk : k ≤ quotes := Nat.find_min' existsStop (Or.inl (Nat.le_refl _))
  have hCut (i : ℕ) (hi : i < quotes) : accepts i = true ↔ i < k := by
    constructor
    · intro ht
      by_contra! hki
      have hfalse : accepts k = false :=
        (Nat.find_spec existsStop).resolve_left (by omega)
      have htrue := hClosed k i hki hi ht
      simp [hfalse] at htrue
    · intro hlt
      have hno := Nat.find_min existsStop hlt
      cases he : accepts i
      · exact (hno (Or.inr he)).elim
      · rfl
  rw [prefixLength_eq hk hCut]
  exact ⟨hk, hCut⟩
end Kintali.QuoteSearch
end

-- QuoteInterval
section
namespace QuoteInterval
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP)
variable {A : Type} [BitstringEncoding A]
abbrev Bounds := ℕ × ℕ
def middle (s : Bounds) := s.1+(s.2-s.1)/2
def advance (accept : ℕ → Bool) (s : Bounds) : Bounds :=
  if s.1 < s.2 then
    if accept (middle s) then (middle s+1,s.2) else (s.1,middle s)
  else s
def search (accept : ℕ → Bool) (n : ℕ) :=
  ((List.replicate (PinWalk.bits n+1) true).foldl (fun s _ => advance accept s) (0,n)).1
private theorem horizon (n : ℕ) : n<2^(PinWalk.bits n+1) := by
  have h : n<2^(PinWalk.bits n) := by
    simpa [PinWalk.bits,bitEncode_nat_eq,ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (encodeNat n)
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
theorem search_spec (a : ℕ → Bool) (n : ℕ)
    (closed : ∀ i j, i ≤ j → j<n → a j=true → a i=true) :
    search a n ≤ n ∧ ∀ j<n, a j=true ↔ j<search a n := by
  obtain ⟨le,cut⟩ := Kintali.QuoteSearch.prefixLength_spec n closed
  let k := Kintali.QuoteSearch.prefixLength a n
  have run (ts : List Bool) (lo hi : ℕ) (l : lo ≤ k) (h : k ≤ hi) (b : hi ≤ n)
      (w : hi-lo < 2^ts.length) :
      (ts.foldl (fun s _ => advance a s) (lo,hi)).1 = k := by
    induction ts generalizing lo hi with
    | nil => simp only [List.foldl_nil,List.length_nil,pow_zero] at *; omega
    | cons t ts ih =>
      simp only [List.length_cons,pow_succ] at w
      rw [List.foldl_cons]
      by_cases diff : lo<hi
      · have jm : middle (lo,hi)<hi := by unfold middle; dsimp; omega
        have jl : lo ≤ middle (lo,hi) := Nat.le_add_right _ _
        have truth : a (middle (lo,hi))=true ↔ middle (lo,hi)<k := cut _ (jm.trans_le b)
        cases eqn : a (middle (lo,hi)) with
        | false =>
          have bound : k ≤ middle (lo,hi) := by by_contra! bad; simp [eqn] at truth; omega
          simp only [advance,diff,if_true,eqn,Bool.false_eq_true,if_false]
          exact ih _ _ l bound (jm.le.trans b) (by unfold middle; dsimp; omega)
        | true =>
          have bound := truth.mp eqn
          simp only [advance,diff,if_true,eqn]
          exact ih _ _ bound h b (by unfold middle; dsimp; omega)
      · simp only [advance,diff,if_false]
        exact ih _ _ l h b (by have pos : 0<2^ts.length := Nat.two_pow_pos _; omega)
  have eqn : search a n=k := by apply run _ _ _ (Nat.zero_le _) le le_rfl; simpa using horizon n
  rw [eqn]
  exact ⟨le,cut⟩
private theorem within (a : ℕ → Bool) (ts : List Bool) (n : ℕ) (s : Bounds) (h : s.1 ≤ s.2 ∧ s.2 ≤ n) :
    let v := ts.foldl (fun u _ => advance a u) s
    v.1 ≤ v.2 ∧ v.2 ≤ n := by
  induction ts generalizing s with
  | nil => exact h
  | cons t ts ih =>
    apply ih
    rcases s with ⟨l,r⟩
    by_cases hr : l < r
    · change (advance a (l,r)).1 ≤ (advance a (l,r)).2 ∧ (advance a (l,r)).2 ≤ n
      by_cases ht : a (l + (r-l)/2) = true
      · simpa only [advance,hr,if_true,ht, middle] using
          (show l+(r-l)/2+1 ≤ r ∧ r ≤ n by omega)
      · simpa only [advance,hr,if_true,ht,Bool.false_eq_true,if_false,middle] using
          (show l ≤ l+(r-l)/2 ∧ l+(r-l)/2 ≤ n by omega)
    · simpa only [advance,hr,if_false] using h
theorem searchP {a : A × ℕ → Bool} (ha : IsPolyTime a)
    {n : A → ℕ} (hn : IsPolyTime n) : IsPolyTime (fun x => search (fun i => a (x,i)) (n x)) := by
  let I : Type := A × ℕ
  let arg := isPolyTime_fst (α:=I × Bounds) (β:=Bool)
  have s := sndP arg
  have l := fstP s
  have u := sndP s
  have add {B : Type} [BitstringEncoding B] {f g : B → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun x => f x+g x) := combineP hf hg isPolyTime_addNat
  have mid := add l (combineP (combineP u l isPolyTime_subNat) (isPolyTime_const 2) isPolyTime_divNat)
  have test := combineP (fstP (fstP arg)) mid ha
  have alive := BoundedMachine.notP (combineP u l isPolyTime_leNat)
  let f (v : (I × Bounds) × Bool) := advance (fun i => a (v.1.1.1,i)) v.1.2
  have fc : IsPolyTime f := by
    convert isPolyTime_ite alive (isPolyTime_ite test (isPolyTime_pair (add mid (isPolyTime_const 1)) u) (isPolyTime_pair l mid)) s using 1
    funext v
    dsimp [f,advance,middle]
    by_cases h : v.1.2.1 < v.1.2.2 <;> (simp [h,not_le]; try rfl)
  have init := isPolyTime_pair (isPolyTime_const (α:=I) 0) isPolyTime_snd
  have fold := isPolyTime_foldlCtx init fc (Polynomial.C 4*Polynomial.X+1) (by
    intro v ts more
    let res := ts.foldl (fun s _ => advance (fun i => a (v.1,i)) s) (0,v.2)
    have bounds := within (fun i => a (v.1,i)) ts v.2 (0,v.2) ⟨Nat.zero_le _,le_rfl⟩
    have lsize : PinWalk.bits res.1 ≤ PinWalk.bits v.2 := encodeNat_length_mono (bounds.1.trans bounds.2)
    have usize : PinWalk.bits res.2 ≤ PinWalk.bits v.2 := encodeNat_length_mono bounds.2
    change PinWalk.bits (res.1,res.2)  ≤  _
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
    change PinWalk.bits (res.1,res.2) ≤ 4*PinWalk.bits ((v.1,v.2),ts++more)+1
    simp only [PinWalk.pair_bits]
    omega)
  have clock := isPolyTime_comp hn isPolyTime_unaryBitLenSucc
  exact fstP (combineP (isPolyTime_pair isPolyTime_id hn) clock fold)
def interval (buyer site : ℕ → Bool) (n : ℕ) : Bounds :=
  let high := search buyer n
  (min (search (fun z => !(site z)) n) high, high)
theorem interval_spec (buyer site : ℕ → Bool) (n : ℕ)
    (down : ∀ a b, a ≤ b → b<n → buyer b=true → buyer a=true)
    (suffix : ∀ a b, a ≤ b → b<n → site a=true → site b=true) :
    let w := interval buyer site n
    w.1 ≤ w.2 ∧ w.2 ≤ n ∧ ∀ z<n, (w.1 ≤ z ∧ z<w.2) ↔ buyer z=true ∧ site z=true := by
  have neg : ∀ a b, a ≤ b → b<n → (!(site b))=true → (!(site a))=true := by
    intro a b hab hb h
    cases e : site a with
    | false => rfl
    | true => simp [suffix a b hab hb e] at h
  obtain ⟨high,cut⟩ := search_spec buyer n down
  obtain ⟨_,low⟩ := search_spec (fun z => !(site z)) n neg
  refine ⟨Nat.min_le_right _ _,high,?_⟩
  intro z hz
  have s : site z=true ↔ search (fun z => !(site z)) n ≤ z := by
    have h := low z hz
    cases e : site z <;> simp [e] at h ⊢ <;> omega
  change (min _ _ ≤ z ∧ z < search buyer n) ↔ _
  rw [cut z hz,s]
  omega
theorem intervalP {buyer site : A × ℕ → Bool} {n : A → ℕ}
    (hb : IsPolyTime buyer) (hs : IsPolyTime site) (hn : IsPolyTime n) :
    IsPolyTime (fun x => interval (fun z => buyer (x,z)) (fun z => site (x,z)) (n x)) := by
  have hi := searchP hb hn
  have lo := searchP (BoundedMachine.notP hs) hn
  have cmp := combineP lo hi isPolyTime_leNat
  convert isPolyTime_pair (isPolyTime_ite cmp lo hi) hi using 1
  funext x
  simp [interval,Nat.min_def]
end QuoteInterval
end

-- Kintali.Equilibrium
section
open scoped BigOperators
namespace Kintali
/-- Attacker costs are negatives of the payoffs. Only the defender's
gain from covering an attacked target enters her best-response condition. -/
structure Game (AttackType Target : Type*) where
  resources : ℕ
  prior : AttackType → ℚ
  intercept : AttackType → Target → ℚ
  slope : AttackType → Target → ℚ
  gain : Target → ℚ
namespace Game
variable {AttackType Target : Type*} [Fintype AttackType] [Fintype Target]
variable (g : Game AttackType Target)
def cost (i : AttackType) (j : Target) (x : ℚ) : ℚ :=
  g.intercept i j + g.slope i j * x
def pressure (joint : AttackType → Target → ℚ) (j : Target) : ℚ :=
  (∑ i, joint i j) * g.gain j
/-- The compact equilibrium predicate. Shape and length are built into
the finite index types. -/
structure IsBayesNash (x : Target → ℚ) (q : AttackType → Target → ℚ) : Prop where
  coverage_sum : (∑ j, x j) = g.resources
  coverage_bounds : ∀ j, 0 ≤ x j ∧ x j ≤ 1
  distribution : ∀ i, (∑ j, q i j) = 1 ∧ ∀ j, 0 ≤ q i j
  attacker : ∀ i j s, 0 < q i j → g.cost i j (x j) ≤ g.cost i s (x s)
  defender : ∀ j s, 0 < x j → x s < 1 →
    g.pressure (fun i t => g.prior i * q i t) s ≤
      g.pressure (fun i t => g.prior i * q i t) j
variable [DecidableEq Target]
end Game
end Kintali
end

-- Kintali.ExactRecovery.Grid
section
open scoped BigOperators
namespace Kintali.ExactRecovery
abbrev Quote (G : ℕ) := Fin (G + 1)
def price {G : ℕ} (z : Quote G) : ℚ := (z.val : ℚ) / G
def cap (G : ℕ) : Quote G := Fin.last G
theorem cap_price {G : ℕ} (hG : 0 < G) : price (cap G) = 1 := by
  simpa [price, cap] using div_self (by exact_mod_cast hG.ne' : (G : ℚ) ≠ 0)
/-- The minimum with G makes the function total, including at x=1. -/
def nextQuote (G : ℕ) (x : ℚ) : Quote G :=
  ⟨min G (⌊(G : ℚ) * x⌋₊ + 1), by omega⟩
theorem nextQuote_bounds {G : ℕ} (hG : 0 < G) {x : ℚ} (hx : 0 ≤ x) (hlt : x < 1) :
    x < price (nextQuote G x) ∧ price (nextQuote G x) ≤ x + 1 / G := by
  have gp : (0 : ℚ) < G := by exact_mod_cast hG
  have nn := mul_nonneg gp.le hx
  have floorBound : ⌊(G : ℚ) * x⌋₊ < G := (Nat.floor_lt nn).mpr
    (by simpa using mul_lt_mul_of_pos_left hlt gp)
  change x < ((min G (⌊(G : ℚ) * x⌋₊ + 1) : ℕ) : ℚ) / G ∧
    ((min G (⌊(G : ℚ) * x⌋₊ + 1) : ℕ) : ℚ) / G ≤ x + 1 / G
  rw [min_eq_right (by omega), Nat.cast_add, Nat.cast_one, lt_div_iff₀ gp, div_le_iff₀ gp,
    add_mul, div_mul_cancel₀ _ gp.ne']
  constructor
  · simpa only [mul_comm] using Nat.lt_floor_add_one ((G : ℚ) * x)
  · linarith [Nat.floor_le nn, mul_comm (G : ℚ) x]
theorem gap_mass {G : ℕ} (hG : 0 < G) (σ : ℚ) : (∑ _ : Fin G, σ / G) = σ := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.ne_of_gt hG]
theorem mass_above_price {G : ℕ} (hG : 0 < G) (σ : ℚ) (z : Quote G) :
    (∑ k : Fin G, if z.val ≤ k.val then σ / G else 0) = σ * (1 - price z) := by
  classical
  have count : (Finset.univ.filter (fun k : Fin G => z.val ≤ k.val)).card = G - z.val := by
    by_cases hz : z.val < G
    · let a : Fin G := ⟨z.val,hz⟩
      have eq : Finset.univ.filter (fun k : Fin G => z.val ≤ k.val) = Finset.Ici a := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
        rfl
      rw [eq, Fin.card_Ici]
    · have high : ∀ k : Fin G, ¬z.val ≤ k.val := fun k h => hz (h.trans_lt k.isLt)
      simp [high, Nat.sub_eq_zero_of_le (by omega : G ≤ z.val)]
  rw [← Finset.sum_filter, Finset.sum_const, count, nsmul_eq_mul, Nat.cast_sub (by omega : z.val ≤ G)]
  unfold price
  field_simp [Nat.ne_of_gt hG]
variable {I J : Type*} [Fintype I] [Fintype J]
def maxGain (g : Game I J) : ℚ :=
  (insert 0 (Finset.univ.image g.gain)).max' (Finset.insert_nonempty ..)
end Kintali.ExactRecovery
end

-- Kintali.ExactRecovery.Holdings
section
open scoped BigOperators
namespace Kintali.ExactRecovery
structure Holdings (I J : Type*) (G : ℕ) where
  real : I → J → Quote G → ℚ
  outside : I → ℚ
  privateBuy : J → Fin G → ℚ
  vacancy : J → ℚ
namespace Holdings
variable {I J : Type*} {G : ℕ}
def privateTotal (a : Holdings I J G) (j : J) : ℚ := ∑ k, a.privateBuy j k
def physical (a : Holdings I J G) (g : Game I J) (σ : ℚ) (j : J) : ℚ :=
  if 0 < g.gain j then 1 - a.privateTotal j / σ else 0
/-- The site's strictly worse holdings for its private bid in gap k. -/
def privateBlock (a : Holdings I J G) (σ : ℚ) (j : J) (k : Fin G) : Prop :=
  a.privateBuy j k < σ / G ∧
    (0 < a.vacancy j ∨ (∃ i z, z.val ≤ k.val ∧ 0 < a.real i j z) ∨
      (∃ h, h.val < k.val ∧ 0 < a.privateBuy j h))
/-- A sufficient reason for a site to accept a real quote, independent of
buyer tie ranks at that quote. -/
def siteAccepts (a : Holdings I J G) (j : J) (z : Quote G) : Prop :=
  0 < a.vacancy j ∨ ∃ k, k.val < z.val ∧ 0 < a.privateBuy j k
def quoteCost (g : Game I J) (i : I) (j : J) (z : Quote G) : ℚ := g.cost i j (price z)
/-- The endpoint used to price the outside record. -/
def endpoint (g : Game I J) (j : J) : ℚ := if 0 < g.gain j then 1 else 0
def outsideCost (g : Game I J) (redirect : I → J) (i : I) : ℚ :=
  g.cost i (redirect i) (endpoint g (redirect i))
def Eligible (g : Game I J) (redirect : I → J) (i : I) (j : J) (z : Quote G) : Prop :=
  0 < g.gain j ∧ quoteCost g i j z ≤ outsideCost g redirect i
/-- Either the real buyer has outside balance, which ranks last even on a
cost tie, or the buyer holds a strictly dearer real quote. -/
def buyerAccepts (a : Holdings I J G) (g : Game I J) (i : I) (j : J) (z : Quote G) : Prop :=
  0 < a.outside i ∨ ∃ k w, 0 < a.real i k w ∧ quoteCost g i j z < quoteCost g i k w
/-- This blocking configuration suffices for the cost comparisons. Full
ordinal stability also excludes improvements relying on same-cost tie ranks. -/
def costBlock (a : Holdings I J G) (g : Game I J) (i : I) (j : J) (z : Quote G) : Prop :=
  a.buyerAccepts g i j z ∧ a.siteAccepts j z
variable [Fintype I] [Fintype J]
def realTotal (a : Holdings I J G) (j : J) : ℚ := ∑ i, ∑ z, a.real i j z
/-- Balances and retained private stability at contact. An expanded stable
allocation supplies these facts even when optional real bids were omitted. -/
structure Contact (a : Holdings I J G) (g : Game I J) (redirect : I → J) (σ t : ℚ) : Prop where
  grid_pos : 0 < G
  sigma_pos : 0 < σ
  pressure_nonneg : 0 ≤ t
  real_nonneg : ∀ i j z, 0 ≤ a.real i j z
  outside_nonneg : ∀ i, 0 ≤ a.outside i
  private_bounds : ∀ j k, 0 ≤ a.privateBuy j k ∧ a.privateBuy j k ≤ σ / G
  vacancy_nonneg : ∀ j, 0 ≤ a.vacancy j
  buyer_balance : ∀ i, (∑ j, ∑ z, a.real i j z) + a.outside i = g.prior i
  site_balance : ∀ j, 0 < g.gain j →
    a.realTotal j + a.privateTotal j + a.vacancy j = t / g.gain j
  eligible_purchase : ∀ i j z, 0 < a.real i j z → Eligible g redirect i j z
  outside_min : ∀ i j, outsideCost g redirect i ≤ g.cost i j (endpoint g j)
  private_stable : ∀ j, 0 < g.gain j → ∀ k, ¬a.privateBlock σ j k
  budget : (∑ j, a.physical g σ j) = g.resources
variable {a : Holdings I J G} {g : Game I J} {redirect : I → J} {σ t : ℚ}
variable (h : a.Contact g redirect σ t)
include h
theorem privateTotal_bounds (j : J) : 0 ≤ a.privateTotal j ∧ a.privateTotal j ≤ σ := by
  refine ⟨Finset.sum_nonneg (fun k _ => (h.private_bounds j k).1), ?_⟩
  exact (Finset.sum_le_sum (fun k _ => (h.private_bounds j k).2)).trans_eq
    (gap_mass h.grid_pos σ)
theorem physical_bounds (j : J) : 0 ≤ a.physical g σ j ∧ a.physical g σ j ≤ 1 := by
  by_cases site : 0 < g.gain j
  · obtain ⟨lo,hi⟩ := privateTotal_bounds h j
    have upper : a.privateTotal j / σ ≤ 1 := (div_le_one h.sigma_pos).mpr hi
    have lower := div_nonneg lo h.sigma_pos.le
    simp only [physical, if_pos site]
    constructor <;> linarith
  · simp [physical, site]
theorem physical_mul {j : J} (site : 0 < g.gain j) :
    a.physical g σ j * σ = σ - a.privateTotal j := by
  simp [physical, site, sub_mul, h.sigma_pos.ne']
theorem private_fill_of_worse {j : J} (site : 0 < g.gain j) (k : Fin G)
    (worse : 0 < a.vacancy j ∨ (∃ i z, z.val ≤ k.val ∧ 0 < a.real i j z) ∨
      (∃ u, u.val < k.val ∧ 0 < a.privateBuy j u)) : a.privateBuy j k = σ / G :=
  le_antisymm (h.private_bounds j k).2 (le_of_not_gt fun unfilled => h.private_stable j site k ⟨unfilled,worse⟩)
/-- The elementary private purchases fill from the top rank down. -/
theorem higher_gap_filled {j : J} (site : 0 < g.gain j) {k u : Fin G}
    (higher : u.val < k.val) (lowerPurchase : 0 < a.privateBuy j u) :
    a.privateBuy j k = σ / G :=
  private_fill_of_worse h site k (Or.inr (Or.inr ⟨u,higher,lowerPurchase⟩))
theorem purchased_quote_ge {i : I} {j : J} {z : Quote G} (purchase : 0 < a.real i j z) :
    a.physical g σ j ≤ price z := by
  have site := (h.eligible_purchase i j z purchase).1
  have mass : σ * (1 - price z) ≤ a.privateTotal j := by
    rw [← mass_above_price h.grid_pos]
    apply Finset.sum_le_sum
    intro k _
    split_ifs with above
    · exact (private_fill_of_worse h site k (Or.inr (Or.inl ⟨i,z,above,purchase⟩))).ge
    · exact (h.private_bounds j k).1
  apply (mul_le_mul_iff_left₀ h.sigma_pos).mp
  rw [physical_mul h site]
  linarith [mul_sub σ 1 (price z), mul_comm σ (price z)]
theorem siteAccepts_of_above {j : J} (site : 0 < g.gain j) {z : Quote G}
    (above : a.physical g σ j < price z) : a.siteAccepts j z := by
  apply Or.inr
  by_contra! none
  have mass : a.privateTotal j ≤ σ * (1 - price z) := by
    rw [← mass_above_price h.grid_pos]
    apply Finset.sum_le_sum
    intro k _
    split_ifs with le
    · exact (h.private_bounds j k).2
    · exact none k (lt_of_not_ge le)
  have ht := mul_lt_mul_of_pos_right above h.sigma_pos
  rw [physical_mul h site] at ht
  linarith [mul_sub σ 1 (price z), mul_comm σ (price z)]
theorem vacancy_implies_zero {j : J} (vac : 0 < a.vacancy j) : a.physical g σ j = 0 := by
  by_cases site : 0 < g.gain j
  · have fill (k : Fin G) := private_fill_of_worse h site k (Or.inl vac)
    have total : a.privateTotal j = σ := by simpa [privateTotal, fill] using gap_mass h.grid_pos σ
    simp [physical, site, total, h.sigma_pos.ne']
  · simp [physical, site]
end Holdings
end Kintali.ExactRecovery
end

-- Kintali.ExactRecovery.Contact
section
open scoped BigOperators
namespace Kintali.ExactRecovery.Holdings
variable {I J : Type*} {G : ℕ}
def NextClear (a : Holdings I J G) (g : Game I J) (redirect : I → J) (σ : ℚ) : Prop :=
  ∀ i j, a.physical g σ j < 1 →
    let z := nextQuote G (a.physical g σ j)
    Eligible g redirect i j z → ¬a.costBlock g i j z
def CapClear (a : Holdings I J G) (g : Game I J) (redirect : I → J) : Prop :=
  ∀ i j, Eligible g redirect i j (cap G) → ¬a.costBlock g i j (cap G)
def HeldCost (a : Holdings I J G) (g : Game I J) (redirect : I → J) (i : I) (c : ℚ) : Prop :=
  (0 < a.outside i ∧ c = outsideCost g redirect i) ∨
    ∃ j z, 0 < a.real i j z ∧ c = quoteCost g i j z
variable [Fintype I] [Fintype J] {a : Holdings I J G} {g : Game I J} {redirect : I → J}
variable {σ t η : ℚ} (h : a.Contact g redirect σ t)
include h in
theorem held_le_outside {i : I} {c : ℚ} (held : a.HeldCost g redirect i c) :
    c ≤ outsideCost g redirect i := by
  obtain ⟨_,rfl⟩ | ⟨j,z,hp,rfl⟩ := held
  · rfl
  · exact (h.eligible_purchase i j z hp).2
include h in
/-- A held record costs at most η more than the physical cost at *every*
target, whether the next quote is eligible, pruned, or unnecessary. -/
theorem held_le_target (clear : a.NextClear g redirect σ) (ηnonneg : 0 ≤ η)
    (slope : ∀ i j, 0 ≤ g.slope i j) (step : ∀ i j, 0 < g.gain j → g.slope i j / G ≤ η)
    {i : I} {c : ℚ} (held : a.HeldCost g redirect i c) (j : J) :
    c ≤ g.cost i j (a.physical g σ j) + η := by
  have outside := held_le_outside h held
  have minCost := h.outside_min i j
  by_cases site : 0 < g.gain j
  · by_cases below : a.physical g σ j < 1
    · let z := nextQuote G (a.physical g σ j)
      obtain ⟨higher, close⟩ := nextQuote_bounds h.grid_pos (physical_bounds h j).1 below
      have atQuote : c ≤ quoteCost g i j z := by
        by_cases eligible : Eligible g redirect i j z
        · by_contra! dearer
          apply clear i j below eligible
          refine ⟨?_, siteAccepts_of_above h site higher⟩
          obtain ⟨out,_⟩ | ⟨k,w,purchased,rfl⟩ := held
          · exact Or.inl out
          · exact Or.inr ⟨k,w,purchased,dearer⟩
        · have pruned : outsideCost g redirect i < quoteCost g i j z :=
            lt_of_not_ge (fun le => eligible ⟨site,le⟩)
          exact outside.trans pruned.le
      apply atQuote.trans
      have inc := mul_le_mul_of_nonneg_left close (slope i j)
      change g.intercept i j + g.slope i j * price z ≤
        g.intercept i j + g.slope i j * a.physical g σ j + η
      change g.slope i j * price z ≤ _ at inc
      rw [mul_add, mul_one_div] at inc
      linarith [step i j site]
    · have full := le_antisymm (physical_bounds h j).2 (le_of_not_gt below)
      rw [full]
      simp only [endpoint, if_pos site] at minCost
      linarith
  · simp only [physical, endpoint, if_neg site] at minCost ⊢
    linarith
include h in
/-- Outside mass redirected into a positive-gain site goes only to a fully
covered site. The buyer prefers the eligible cap even at equal cost. -/
theorem outside_endpoint (clear : a.CapClear g redirect) {i : I} (out : 0 < a.outside i) :
    a.physical g σ (redirect i) = endpoint g (redirect i) := by
  let j := redirect i
  by_cases site : 0 < g.gain j
  · have value : price (cap G) = 1 := cap_price h.grid_pos
    have eligible : Eligible g redirect i j (cap G) := by
      refine ⟨site,?_⟩
      simp [quoteCost, outsideCost, endpoint, j, site, value]
    have full : a.physical g σ j = 1 := by
      apply le_antisymm (physical_bounds h j).2
      by_contra! below
      exact clear i j eligible ⟨Or.inl out, siteAccepts_of_above h site (value ▸ below)⟩
    change a.physical g σ j = endpoint g j
    simpa [endpoint, site] using full
  · change a.physical g σ j = endpoint g j
    simp [physical, endpoint, site]
variable [DecidableEq J]
/-- Outside balance is assigned to its endpoint-cost minimizer. -/
def joint (a : Holdings I J G) (redirect : I → J) (i : I) (j : J) : ℚ :=
  (∑ z, a.real i j z) + if redirect i = j then a.outside i else 0
def redirected (a : Holdings I J G) (redirect : I → J) (j : J) : ℚ :=
  ∑ i, if redirect i = j then a.outside i else 0
include h in
theorem joint_nonneg (i : I) (j : J) : 0 ≤ a.joint redirect i j := by
  apply add_nonneg (Finset.sum_nonneg (fun z _ => h.real_nonneg i j z))
  split_ifs <;> first | exact h.outside_nonneg i | exact le_rfl
include h in
theorem joint_sum (i : I) : (∑ j, a.joint redirect i j) = g.prior i := by
  have single : (∑ j, if redirect i = j then a.outside i else 0) = a.outside i := by
    rw [Finset.sum_eq_single (redirect i)]
    · simp
    · intro j _ ne; simp [Ne.symm ne]
    · simp
  simpa only [joint, Finset.sum_add_distrib, single] using h.buyer_balance i
include h in
theorem positive_joint_marked (next : a.NextClear g redirect σ) (caps : a.CapClear g redirect)
    (ηnonneg : 0 ≤ η) (slope : ∀ i j, 0 ≤ g.slope i j)
    (step : ∀ i j, 0 < g.gain j → g.slope i j / G ≤ η) {i : I} {j : J}
    (flow : 0 < a.joint redirect i j) (k : J) :
    g.cost i j (a.physical g σ j) ≤ g.cost i k (a.physical g σ k) + η := by
  by_cases bought : ∃ z, 0 < a.real i j z
  · obtain ⟨z,hz⟩ := bought
    have held : a.HeldCost g redirect i (quoteCost g i j z) := Or.inr ⟨j,z,hz,rfl⟩
    apply le_trans _ (held_le_target h next ηnonneg slope step held k)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (purchased_quote_ge h hz) (slope i j)) _
  · have zero (z : Quote G) : a.real i j z = 0 :=
      le_antisymm (le_of_not_gt (fun pos => bought ⟨z,pos⟩)) (h.real_nonneg i j z)
    by_cases target : redirect i = j
    · subst j
      have out : 0 < a.outside i := by simpa [joint, zero] using flow
      have held : a.HeldCost g redirect i (outsideCost g redirect i) := Or.inl ⟨out,rfl⟩
      rw [outside_endpoint h caps out]
      exact held_le_target h next ηnonneg slope step held k
    · simp [joint, zero, target] at flow
omit [Fintype J] in
private theorem pressure_split (j : J) :
    g.pressure (a.joint redirect) j = (a.realTotal j + a.redirected redirect j) * g.gain j := by
  simp [Game.pressure, joint, realTotal, redirected, Finset.sum_add_distrib]
include h in
theorem pressure_at_most (caps : a.CapClear g redirect) (gain : ∀ j, 0 ≤ g.gain j)
    {j : J} (below : a.physical g σ j < 1) : g.pressure (a.joint redirect) j ≤ t := by
  by_cases site : 0 < g.gain j
  · have noRedirect : a.redirected redirect j = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with target
      · apply le_antisymm _ (h.outside_nonneg i)
        by_contra! out
        have full := outside_endpoint h caps out
        rw [target] at full
        simp [endpoint, site] at full
        exact below.ne full
      · rfl
    rw [pressure_split, noRedirect, add_zero]
    have balance := (eq_div_iff site.ne').mp (h.site_balance j site)
    have extra : 0 ≤ (a.privateTotal j + a.vacancy j) * g.gain j :=
      mul_nonneg (add_nonneg (privateTotal_bounds h j).1 (h.vacancy_nonneg j)) site.le
    linarith only [balance, extra]
  · have zero := le_antisymm (le_of_not_gt site) (gain j)
    simpa [Game.pressure, zero] using h.pressure_nonneg
include h in
theorem pressure_at_least (smallPrivate : ∀ j, g.gain j * σ ≤ η) {j : J}
    (positive : 0 < a.physical g σ j) : t ≤ g.pressure (a.joint redirect) j + η := by
  have site : 0 < g.gain j := by
    by_contra! nonpos
    simp [physical, not_lt.mpr nonpos] at positive
  have noVac : a.vacancy j = 0 := le_antisymm
    (le_of_not_gt (fun vac => positive.ne' (vacancy_implies_zero h vac))) (h.vacancy_nonneg j)
  have balance := (eq_div_iff site.ne').mp (h.site_balance j site)
  rw [noVac, add_zero, add_mul] at balance
  have redirectedNonneg : 0 ≤ a.redirected redirect j := Finset.sum_nonneg
    (fun i _ => by split_ifs <;> first | exact h.outside_nonneg i | exact le_rfl)
  have small := (mul_le_mul_of_nonneg_right (privateTotal_bounds h j).2 site.le).trans
    ((mul_comm σ (g.gain j)).le.trans (smallPrivate j))
  rw [pressure_split, add_mul]
  linarith [mul_nonneg redirectedNonneg site.le]
end Kintali.ExactRecovery.Holdings
end

-- Kintali.ExactRecovery.Book
section
open scoped BigOperators
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Expanded
abbrev Buyer (I J : Type*) (G : ℕ) := I ⊕ (J × Fin G)
abbrev Bid (I J : Type*) (G : ℕ) := (I × (J × Quote G)) ⊕ (J × Fin G)
abbrev V (I J : Type*) (G : ℕ) := Vertex (Buyer I J G) J
abbrev R (I J : Type*) (G : ℕ) := Record (Buyer I J G) J (Bid I J G)
variable {I J : Type*} {G : ℕ}
def buyer : Bid I J G → Buyer I J G
  | .inl (i,_) => .inl i
  | .inr jk => .inr jk
def site : Bid I J G → J
  | .inl (_,j,_) => j
  | .inr (j,_) => j
abbrev realBid (i : I) (j : J) (z : Quote G) : Bid I J G := .inl (i,j,z)
abbrev privateBid (j : J) (k : Fin G) : Bid I J G := .inr (j,k)
variable [DecidableEq I] [DecidableEq J]
def ends : R I J G → Finset (V I J G)
  | .inl e => {.inl (buyer e), .inr (site e)}
  | .inr v => {v}
/-- Smaller values are preferred. At the site a real quote z has level
−2z and private bid k has level −(2k+1); slack has primary key ⊤. -/
def primary (g : Game I J) (v : V I J G) : R I J G → WithTop ℚ
  | .inr _ => ⊤
  | .inl (.inl (i,j,z)) => match v with
    | .inl _ => ↑(Holdings.quoteCost g i j z)
    | .inr _ => ↑(-(2 * (z.val : ℚ)))
  | .inl (.inr (_,k)) => match v with
    | .inl _ => ↑(0 : ℚ)
    | .inr _ => ↑(-(2 * (k.val : ℚ) + 1))
/-- At equal real costs, buyers use site index and quote. At equal real
quotes sites use buyer index. The final record code only orders nonincident
records or resolves equal keys when arbitrary index maps are supplied. -/
def tie (indexI : I → ℕ) (indexJ : J → ℕ) (v : V I J G) : R I J G → ℕ × ℕ
  | .inl (.inl (i,j,z)) => match v with
    | .inl _ => (indexJ j, z.val)
    | .inr _ => (indexI i, 0)
  | _ => (0,0)
abbrev Key := WithTop ℚ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))
variable [Encodable I] [Encodable J]
def key (g : Game I J) (indexI : I → ℕ) (indexJ : J → ℕ) (v : V I J G) (e : R I J G) : Key :=
  toLex (primary g v e, toLex ((tie indexI indexJ v e).1,
    toLex ((tie indexI indexJ v e).2, Encodable.encode e)))
variable [Fintype I] [Fintype J]
/-- An ordinal realized by counting the records with smaller keys. -/
def ordinalRank {T K : Type*} [Fintype T] [LinearOrder K] (f : T → K) (e : T) : ℕ :=
  (Finset.univ.filter (fun a => f a < f e)).card
theorem ordinalRank_strict {T K : Type*} [Fintype T] [LinearOrder K] (f : T → K) {e b : T}
    (better : f e < f b) : ordinalRank f e < ordinalRank f b := by
  let cut (x : T) := Finset.univ.filter (fun y => f y < f x)
  apply Finset.card_lt_card (s := cut e) (t := cut b)
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hy).2).trans better⟩
  · intro equal
    have inside : e ∈ cut b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, better⟩
    rw [← equal] at inside
    exact (lt_irrefl _) (Finset.mem_filter.mp inside).2
theorem ordinalRank_lt_iff {T K : Type*} [Fintype T] [LinearOrder K] (f : T → K) (e b : T) :
    ordinalRank f e < ordinalRank f b ↔ f e < f b := by
  refine ⟨fun lt => ?_, ordinalRank_strict f⟩
  rcases lt_trichotomy (f e) (f b) with less | eq | greater
  · exact less
  · have same : ordinalRank f e = ordinalRank f b := by simp [ordinalRank, eq]
    exact (lt.ne same).elim
  · exact (lt_asymm lt (ordinalRank_strict f greater)).elim
def rank (g : Game I J) (indexI : I → ℕ) (indexJ : J → ℕ) (v : V I J G) (e : R I J G) : ℕ :=
  ordinalRank (key g indexI indexJ v) e
omit [DecidableEq I] [DecidableEq J] in
theorem rank_strict (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (v : V I J G)
    {e f : R I J G} (better : key g bi si v e < key g bi si v f) :
    rank g bi si v e < rank g bi si v f := ordinalRank_strict _ better
omit [DecidableEq I] [DecidableEq J] in
theorem rank_lt_of_primary (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (v : V I J G)
    {e f : R I J G} (better : primary g v e < primary g v f) :
    rank g bi si v e < rank g bi si v f :=
  rank_strict g bi si v (Prod.Lex.lt_iff.mpr (Or.inl better))
omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem key_injective (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (v : V I J G) :
    Function.Injective (key g bi si v) := by
  intro e f equal
  exact Encodable.encode_injective <| congrArg
    (fun k : Key => (ofLex (ofLex (ofLex k).2).2).2) equal
omit [DecidableEq I] [DecidableEq J] in
theorem ordinary_before_slack (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (v w : V I J G) (e : Bid I J G) : rank g bi si v (bid e) < rank g bi si v (.inr w) := by
  apply rank_lt_of_primary
  rcases e with ⟨i,j,z⟩ | ⟨j,k⟩ <;> cases v <;> exact WithTop.coe_lt_top _
def market (g : Game I J) (bi : I → ℕ) (si : J → ℕ) : Market (V I J G) (R I J G) where
  ends := ends
  rank := rank g bi si
  degree := by rintro (e | v) <;> simp [ends]
  rank_injective := by
    intro v e f _ _ equal
    apply key_injective g bi si v
    rcases lt_trichotomy (key g bi si v e) (key g bi si v f) with less | same | greater
    · exact ((rank_strict g bi si v less).ne equal).elim
    · exact same
    · exact ((rank_strict g bi si v greater).ne equal.symm).elim
  slack_last := by
    rintro (e | u) degree v inc f hf different
    · simp [ends] at degree
    · have vu : v = u := by simpa [ends] using inc
      subst v
      rcases f with f | w
      · exact ordinary_before_slack g bi si u u f
      · exact (different (congrArg Sum.inr (Finset.mem_singleton.mp hf).symm)).elim
def permitted (g : Game I J) (redirect : I → J) (optional : I → J → Quote G → Bool) :
    Bid I J G → Bool
  | .inl (i,j,z) => decide (0 < g.gain j ∧ Holdings.quoteCost g i j z ≤ Holdings.outsideCost g redirect i) &&
      (decide (z = cap G) || optional i j z)
  | .inr (j,_) => decide (0 < g.gain j)
def book (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) : Book (Buyer I J G) J (Bid I J G) := by
  letI : LinearOrder (R I J G) := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact
    { market := market g bi si
      buyer := buyer
      site := site
      ends_bid := fun _ => rfl
      ends_outside := fun _ => rfl
      ends_vacancy := fun _ => rfl
      records := Finset.univ.sort
      complete := fun e => by simp
      retained := Finset.univ.filter (fun e => permitted g redirect optional e) }
theorem retained_real (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) (i : I) (j : J) (z : Quote G) :
    realBid i j z ∈ (book g bi si redirect optional).retained ↔
      Holdings.Eligible g redirect i j z ∧ (z = cap G ∨ optional i j z = true) := by
  change realBid i j z ∈ Finset.univ.filter _ ↔ _
  simp [permitted, Holdings.Eligible, and_assoc]
theorem retained_private (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) (j : J) (k : Fin G) :
    privateBid j k ∈ (book g bi si redirect optional).retained ↔ 0 < g.gain j := by
  change privateBid j k ∈ Finset.univ.filter _ ↔ _
  simp [permitted]
end Kintali.ExactRecovery.Expanded
end

-- Kintali.ExactRecovery.BookContact
section
open scoped BigOperators
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Expanded
variable {I J : Type*} {G : ℕ}
def holdings (X : R I J G → ℚ) : Holdings I J G where
  real i j z := X (bid (realBid i j z))
  outside i := X (outside (.inl i))
  privateBuy j k := X (bid (privateBid j k))
  vacancy j := X (vacancy j)
def quota (g : Game I J) (σ t : ℚ) : V I J G → ℚ
  | .inl (.inl i) => g.prior i
  | .inl (.inr (j,_)) => if 0 < g.gain j then σ / G else 0
  | .inr j => if 0 < g.gain j then t / g.gain j else 0
variable [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Encodable I] [Encodable J]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {redirect : I → J}
variable {optional : I → J → Quote G → Bool} {X : R I J G → ℚ} {σ t : ℚ}
abbrev Stable (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) (σ t : ℚ) (X : R I J G → ℚ) : Prop :=
  let K := book g bi si redirect optional
  K.market.StableOn K.retainedRecords (quota g σ t) X
private theorem select_row {U W : Type*} [DecidableEq U] [Fintype U] [Fintype W]
    (u : U) (f : U → W → ℚ) :
    (∑ i, ∑ w, if u = i then f i w else 0) = ∑ w, f u w := by
  rw [Finset.sum_comm]
  simp
private theorem select_table {U V W : Type*} [DecidableEq U] [Fintype U] [Fintype V] [Fintype W]
    (u : U) (f : U → V → W → ℚ) :
    (∑ i, ∑ j, ∑ w, if u = i then f i j w else 0) = ∑ j, ∑ w, f u j w := by
  calc
    _ = ∑ i, if u = i then ∑ j, ∑ w, f i j w else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases eq : u = i <;> simp [eq]
    _ = _ := by simp
variable (stable : Stable g bi si redirect optional σ t X)
include stable in
theorem real_balance (i : I) :
    (∑ j, ∑ z, (holdings X).real i j z) + (holdings X).outside i = g.prior i := by
  have hb := stable.balance (.inl (.inl i))
  change (∑ r : R I J G, if Sum.inl (.inl i) ∈ ends r then X r else 0) = g.prior i at hb
  simp [ends, buyer, Fintype.sum_sum_type, Fintype.sum_prod_type] at hb
  exact (select_table i (fun i j z => X (bid (realBid i j z)))) ▸ hb
include stable in
theorem gap_balance (j : J) (k : Fin G) :
    (holdings X).privateBuy j k + X (outside (.inr (j,k))) = if 0 < g.gain j then σ / G else 0 := by
  have hb := stable.balance (.inl (.inr (j,k)))
  change (∑ r : R I J G, if Sum.inl (.inr (j,k)) ∈ ends r then X r else 0) = _ at hb
  simpa [ends, buyer, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_ite_irrel, holdings,
    quota, ite_and] using hb
include stable in
theorem site_balance (j : J) (active : 0 < g.gain j) :
    (holdings X).realTotal j + (holdings X).privateTotal j + (holdings X).vacancy j = t / g.gain j := by
  have hb := stable.balance (.inr j)
  change (∑ r : R I J G, if Sum.inr j ∈ ends r then X r else 0) = _ at hb
  simp [ends, site, Fintype.sum_sum_type, Fintype.sum_prod_type, quota, active] at hb
  have realRow (i : I) := select_row j (fun j z => X (bid (realBid i j z)))
  have privateRow := select_row j (fun j k => X (bid (privateBid j k)))
  simp only [bid, realBid, privateBid] at realRow privateRow
  simp only [realRow, privateRow] at hb
  exact hb
omit [DecidableEq I] [DecidableEq J] in
theorem real_before_lower_gap (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (i : I) (j : J)
    {z : Quote G} {k : Fin G} (lower : k.val < z.val) :
    rank g bi si (.inr j) (bid (realBid i j z)) < rank g bi si (.inr j) (bid (privateBid j k)) := by
  apply rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (z.val : ℚ)) < -(2 * (k.val : ℚ) + 1)
  have step : (k.val : ℚ) + 1 ≤ z.val := by exact_mod_cast lower
  linarith
omit [DecidableEq I] [DecidableEq J] in
theorem gap_before_lower_real (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (i : I) (j : J)
    {z : Quote G} {k : Fin G} (lower : z.val ≤ k.val) :
    rank g bi si (.inr j) (bid (privateBid j k)) < rank g bi si (.inr j) (bid (realBid i j z)) := by
  apply rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (k.val : ℚ) + 1) < -(2 * (z.val : ℚ))
  have step : (z.val : ℚ) ≤ k.val := by exact_mod_cast lower
  linarith
omit [DecidableEq I] [DecidableEq J] in
theorem gap_before_lower_gap (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (j : J)
    {k u : Fin G} (lower : u.val < k.val) :
    rank g bi si (.inr j) (bid (privateBid j k)) < rank g bi si (.inr j) (bid (privateBid j u)) := by
  apply rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (k.val : ℚ) + 1) < -(2 * (u.val : ℚ) + 1)
  have step : (u.val : ℚ) < k.val := by exact_mod_cast lower
  linarith
theorem costBlock_is_block (bi : I → ℕ) (si : J → ℕ) (i : I) (j : J) (z : Quote G)
    (block : (holdings X).costBlock g i j z) : (market g bi si).Blocks X (bid (realBid i j z)) := by
  refine ⟨by simp [market, ends], ?_⟩
  intro v incident
  change v ∈ ({.inl (.inl i), .inr j} : Finset (V I J G)) at incident
  rcases Finset.mem_insert.mp incident with rfl | atSite
  · rcases block.1 with out | ⟨k,w,purchased,dearer⟩
    · exact ⟨outside (.inl i), by simp [market, ends], ordinary_before_slack .., out⟩
    · refine ⟨bid (realBid i k w), by simp [market, ends, buyer], ?_, purchased⟩
      exact rank_lt_of_primary g bi si _ (WithTop.coe_lt_coe.mpr dearer)
  · obtain rfl := Finset.mem_singleton.mp atSite
    rcases block.2 with vac | ⟨k,lower,purchased⟩
    · exact ⟨vacancy j, by simp [market, ends], ordinary_before_slack .., vac⟩
    · exact ⟨bid (privateBid j k), by simp [market, ends, site],
        real_before_lower_gap g bi si i j lower, purchased⟩
include stable in
theorem no_private_block (j : J) (active : 0 < g.gain j) (k : Fin G) :
    ¬(holdings X).privateBlock σ j k := by
  rintro ⟨unfilled,worse⟩
  let K := book g bi si redirect optional
  have retained := (retained_private g bi si redirect optional j k).mpr active
  apply stable.stable _ (K.mem_retainedRecords.mpr retained)
  refine ⟨K.bid_degree _, ?_⟩
  intro v incident
  change v ∈ ({.inl (.inr (j,k)), .inr j} : Finset (V I J G)) at incident
  rcases Finset.mem_insert.mp incident with rfl | atSite
  · have mass := gap_balance stable j k
    rw [if_pos active] at mass
    refine ⟨outside (.inr (j,k)), by simp [book, market, ends], ordinary_before_slack .., ?_⟩
    linarith
  · obtain rfl := Finset.mem_singleton.mp atSite
    rcases worse with vac | ⟨i,z,lower,hp⟩ | ⟨u,lower,hp⟩
    · exact ⟨vacancy j, by simp [book, market, ends], ordinary_before_slack .., vac⟩
    · exact ⟨bid (realBid i j z), by simp [book, market, ends, site],
        gap_before_lower_real g bi si i j lower, hp⟩
    · exact ⟨bid (privateBid j u), by simp [book, market, ends, site],
        gap_before_lower_gap g bi si j lower, hp⟩
include stable in
/-- A stable expanded allocation at budget pressure provides every balance
and private-stability condition in the elementary contact model. -/
theorem stableContact (grid : 0 < G) (scale : 0 < σ) (pressure : 0 ≤ t)
    (outsideMin : ∀ i j, Holdings.outsideCost g redirect i ≤ g.cost i j (Holdings.endpoint g j))
    (budget : (∑ j, (holdings X).physical g σ j) = g.resources) :
    (holdings X).Contact g redirect σ t := by
  refine ⟨grid, scale, pressure, fun _ _ _ => stable.nonneg _, fun _ => stable.nonneg _,
    ?_, fun _ => stable.nonneg _, real_balance stable, site_balance stable, ?_, outsideMin,
    no_private_block stable, budget⟩
  · intro j k
    refine ⟨stable.nonneg _, ?_⟩
    have hb := gap_balance stable j k
    have hn := stable.nonneg (outside (.inr (j,k)))
    have bound : (if 0 < g.gain j then σ / G else 0) ≤ σ / G := by
      split_ifs <;> first | exact le_rfl | exact div_nonneg scale.le (Nat.cast_nonneg _)
    linarith
  · intro i j z hp
    let K := book g bi si redirect optional
    have hret := K.mem_retainedRecords.mp (stable.support _ (K.bid_degree (realBid i j z)) hp)
    exact ((retained_real g bi si redirect optional i j z).mp hret).1
include stable in
theorem caps_clear : (holdings X).CapClear g redirect := by
  intro i j eligible block
  let K := book g bi si redirect optional
  have retained := (retained_real g bi si redirect optional i j (cap G)).mpr ⟨eligible, Or.inl rfl⟩
  exact stable.stable _ (K.mem_retainedRecords.mpr retained) (costBlock_is_block bi si _ _ _ block)
theorem next_clear_of_not_blocks
    (noBlock : ∀ i j, (holdings X).physical g σ j < 1 →
      let z := nextQuote G ((holdings X).physical g σ j)
      Holdings.Eligible g redirect i j z → ¬(market g bi si).Blocks X (bid (realBid i j z))) :
    (holdings X).NextClear g redirect σ := by
  intro i j below
  dsimp only
  exact fun eligible block => noBlock i j below eligible (costBlock_is_block bi si i j _ block)
def privateOutsideSet (g : Game I J) (j : J) : Finset (R I J G) :=
  if 0 < g.gain j then Finset.univ.image (fun k : Fin G => outside (.inr (j,k))) else ∅
include stable in
theorem coverage_eq_physical (scale : 0 < σ) (grid : 0 < G) (j : J) :
    Market.coverage (privateOutsideSet g) σ X j = (holdings X).physical g σ j := by
  classical
  by_cases active : 0 < g.gain j
  · have inject : Function.Injective (fun k : Fin G => (outside (.inr (j,k)) : R I J G)) := by
      intro k u same
      simpa using same
    have balance := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => gap_balance stable j k)
    simp only [if_pos active, Finset.sum_add_distrib, gap_mass grid] at balance
    simp only [Market.coverage, privateOutsideSet, if_pos active, Finset.sum_image inject.injOn,
      Holdings.physical, Holdings.privateTotal]
    field_simp [scale.ne']
    linarith
  · simp [Market.coverage, privateOutsideSet, Holdings.physical, active]
end Kintali.ExactRecovery.Expanded
end

-- Kintali.ExactRecovery.Witness
section
open scoped BigOperators
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Expanded
variable {I J : Type*} {G : ℕ}
def siteRate (g : Game I J) (j : J) : ℚ := if 0 < g.gain j then 1 / g.gain j else 0
def buyerMass (g : Game I J) (σ : ℚ) : Buyer I J G → ℚ
  | .inl i => g.prior i
  | .inr (j,_) => if 0 < g.gain j then σ / G else 0
theorem quota_eq_sweep (g : Game I J) (σ t : ℚ) :
    quota g σ t = Book.quota (siteRate g) (buyerMass (G := G) g σ) t := by
  funext v
  rcases v with (i | ⟨j,k⟩) | j
  · rfl
  · rfl
  · by_cases active : 0 < g.gain j <;>
      simp [quota, Book.quota, siteRate, active, div_eq_mul_inv, mul_comm]
def activeSites [Fintype J] (g : Game I J) : Finset J := Finset.univ.filter fun j => 0 < g.gain j
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Encodable I] [Encodable J]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {redirect : I → J}
variable {optional : I → J → Quote G → Bool} {X Y : R I J G → ℚ} {σ t u η : ℚ}
/-- Positive nonpermanent ordinary real bids at the fixed full contact. -/
def supporting (Y : R I J G → ℚ) : Finset (R I J G) :=
  let keep : R I J G → Bool := fun r => match r with
    | .inl (.inl (_,_,z)) => decide (z ≠ cap G ∧ 0 < Y r)
    | _ => false
  Finset.univ.filter fun r => keep r = true
abbrev allQuotes : I → J → Quote G → Bool := fun _ _ _ => true
abbrev retained (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) : Finset (R I J G) :=
  (book g bi si redirect optional).retainedRecords
omit [DecidableEq I] [DecidableEq J] [Encodable I] [Encodable J] in
theorem mem_supporting {r : R I J G} : r ∈ supporting Y ↔
    ∃ i j z, r = bid (realBid i j z) ∧ z ≠ cap G ∧ 0 < Y r := by
  rcases r with (⟨i,j,z⟩ | ⟨j,k⟩) | v <;> simp [supporting, bid, realBid]
theorem retained_subset (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) :
    retained g bi si redirect optional ⊆ retained g bi si redirect allQuotes := by
  intro r member
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp member
  apply (book g bi si redirect allQuotes).mem_retainedRecords.mpr
  rcases b with ⟨i,j,z⟩ | ⟨j,k⟩
  · exact (retained_real ..).mpr ⟨((retained_real ..).mp hb).1, Or.inr rfl⟩
  · exact (retained_private ..).mpr ((retained_private ..).mp hb)
theorem supporting_subset (full : Stable g bi si redirect allQuotes σ u Y) :
    supporting Y ⊆ retained g bi si redirect allQuotes := by
  intro r member
  obtain ⟨i,j,z,rfl,_,pos⟩ := mem_supporting.mp member
  exact full.support _ (by simp [book, market, ends]) pos
theorem covers_full_purchases (full : Stable g bi si redirect allQuotes σ u Y)
    (optional : I → J → Quote G → Bool) (r : R I J G)
    (degree : ((market g bi si).ends r).card = 2) (pos : 0 < Y r) :
    r ∈ retained g bi si redirect optional ∪ supporting Y := by
  let K := book g bi si redirect optional
  let F := book g bi si redirect (allQuotes (G := G))
  have mem := full.support r degree pos
  rcases r with (⟨i,j,z⟩ | ⟨j,k⟩) | v
  · by_cases capBid : z = cap G
    · apply Finset.mem_union_left _ (K.mem_retainedRecords.mpr _)
      exact (retained_real ..).mpr ⟨((retained_real ..).mp (F.mem_retainedRecords.mp mem)).1, Or.inl capBid⟩
    · exact Finset.mem_union_right _ (mem_supporting.mpr ⟨i,j,z,rfl,capBid,pos⟩)
  · apply Finset.mem_union_left _ (K.mem_retainedRecords.mpr _)
    exact (retained_private ..).mpr ((retained_private ..).mp (F.mem_retainedRecords.mp mem))
  · simp [market, ends] at degree
theorem supporting_card (full : Stable g bi si redirect allQuotes σ u Y) :
    (supporting Y).card ≤ Fintype.card I + (activeSites g).card := by
  let left : R I J G → V I J G := Sum.elim (fun e => .inl (buyer e)) id
  let right : R I J G → V I J G := Sum.elim (fun e => .inr (site e)) id
  have counted := Market.positive_support_card_le full (supporting Y) left right
    (by intro r hr; obtain ⟨_,_,_,_,_,pos⟩ := mem_supporting.mp hr; exact pos)
    (by intro r hr; obtain ⟨_,_,_,rfl,_,_⟩ := mem_supporting.mp hr; rfl)
    (by intro r hr; obtain ⟨_,_,_,rfl,_,_⟩ := mem_supporting.mp hr; simp [book, market, ends])
  have buyers : (supporting Y).image left ⊆ Finset.univ.image (fun i : I => Sum.inl (.inl i)) := by
    rintro v hv
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,j,z,rfl,_,_⟩ := mem_supporting.mp hr
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have sites : (supporting Y).image right ⊆ (activeSites g).image Sum.inr := by
    rintro v hv
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,j,z,rfl,_,_⟩ := mem_supporting.mp hr
    have hret := (book g bi si redirect allQuotes).mem_retainedRecords.mp (supporting_subset full hr)
    have active := ((retained_real ..).mp hret).1.1
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩,rfl⟩
  apply counted.trans (Nat.add_le_add _ _)
  · exact ((Finset.card_le_card buyers).trans Finset.card_image_le).trans_eq Finset.card_univ
  · exact (Finset.card_le_card sites).trans Finset.card_image_le
end Kintali.ExactRecovery.Expanded
end

-- SupportTransfer
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Kintali.QuotaSweep BigOperators
open Arxiv.«2610.08796»
def model (g : GameInput) : Game (Fin g.numTypes) (Fin g.numTargets) :=
  ⟨g.1, g.prior, fun i j => -(g.attackerPayoff i j).1,
    fun i j => (g.attackerPayoff i j).1-(g.attackerPayoff i j).2,
    fun j => (g.defenderPayoff j).2-(g.defenderPayoff j).1⟩
def Success (g : GameInput) (η : ℚ) (x : List ℚ) : Prop :=
  ∃ (q : Fin g.numTypes → Fin g.numTargets → ℚ) (lam : ℚ),
    let c (j : Fin g.numTargets) := x[j.val]?.getD 0
    let u i j := (1-c j)*(g.attackerPayoff i j).1 + c j*(g.attackerPayoff i j).2
    let p j := (∑ i, q i j)*((g.defenderPayoff j).2-(g.defenderPayoff j).1)
    x.length=g.numTargets ∧ (∑ j, c j)=g.1 ∧ (∀ j, 0≤c j ∧ c j≤1) ∧ 0≤lam ∧
    (∀ i, (∑ j, q i j)=g.prior i ∧ ∀ j, 0≤q i j) ∧
    (∀ i j l, 0<q i j → u i l≤u i j+η) ∧
    ∀ j, (0<c j → lam≤p j+η) ∧ (c j<1 → p j≤lam+η)
theorem cost_payoff (g : GameInput) (i : Fin g.numTypes) (j : Fin g.numTargets) (c : ℚ) :
    (model g).cost i j c = -((1-c)*(g.attackerPayoff i j).1+c*(g.attackerPayoff i j).2) := by
  unfold Game.cost model
  dsimp
  ring
section Compare
variable {I J : Type*} {G : ℕ} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Encodable I] [Encodable J] {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {redirect : I → J}
  {optional : I → J → Quote G → Bool} {X Y : R I J G → ℚ} {σ t u : ℚ}
theorem equal_or_support_block (trial : Stable g bi si redirect optional σ t X)
    (full : Stable g bi si redirect allQuotes σ u Y) (grid : 0<G) (scale : 0<σ)
    (equalBudget : (∑ j, (holdings X).physical g σ j) = ∑ j, (holdings Y).physical g σ j) :
    (holdings X).physical g σ = (holdings Y).physical g σ ∨
    ∃ r ∈ supporting Y, r ∉ retained g bi si redirect optional ∧ (market g bi si).Blocks X r := by
  let M := market (G := G) g bi si
  let isSite : V I J G → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let rate : V I J G → ℚ := Book.injection (siteRate g)
  let mass : V I J G → ℚ := Sum.elim (buyerMass g σ) (fun _ => 0)
  have qeq (s : ℚ) : quota (G := G) g σ s = Market.pressureQuota isSite rate mass s :=
    (quota_eq_sweep ..).trans (Book.quota_eq_pressureQuota ..)
  have sameModel (a : R I J G → ℚ) (s : ℚ) (sel : I → J → Quote G → Bool)
      (st : Stable g bi si redirect sel σ s a) :
      M.StableOn (retained g bi si redirect sel) (Market.pressureQuota isSite rate mass s) a := by
    rw [← qeq]
    exact st
  have bipartite (r : R I J G) (degree : (M.ends r).card = 2) :
      ∑ v ∈ M.ends r, Market.side isSite v = 0 := by
    rcases r with r | v
    · simp [M, market, ends, Market.side, isSite]
    · simp [M, market, ends] at degree
  have nonnegative (v : V I J G) : 0 ≤ rate v := by
    cases v with
    | inl => exact le_rfl
    | inr j =>
      unfold rate Book.injection siteRate
      simp only [Sum.elim_inr]
      split_ifs with active
      · exact one_div_nonneg.mpr active.le
      · rfl
  have outer (j : J) (r : R I J G) (hr : r ∈ privateOutsideSet g j) :
      ∃ v, isSite v = false ∧ M.ends r = {v} := by
    by_cases site : 0 < g.gain j
    · simp only [privateOutsideSet, if_pos site, Finset.mem_image, Finset.mem_univ, true_and] at hr
      obtain ⟨k,rfl⟩ := hr
      exact ⟨_,rfl,rfl⟩
    · simp [privateOutsideSet, site] at hr
  have cx : Market.coverage (privateOutsideSet g) σ X = (holdings X).physical g σ :=
    funext (coverage_eq_physical trial scale grid)
  have cy : Market.coverage (privateOutsideSet g) σ Y = (holdings Y).physical g σ :=
    funext (coverage_eq_physical full scale grid)
  have hb : (∑ j, Market.coverage (privateOutsideSet g) σ X j) =
      ∑ j, Market.coverage (privateOutsideSet g) σ Y j := by rwa [cx, cy]
  rcases Market.contact_eq_or_omitted_blocker bipartite nonnegative scale outer
      (sameModel _ _ _ trial) (sameModel _ _ _ full) (retained_subset ..)
      (supporting_subset full) (covers_full_purchases full optional) hb with eqn|blocker
  · exact Or.inl (cx.symm.trans (eqn.trans cy))
  · exact Or.inr blocker
end Compare
section Board
variable {g : GameInput} {G : ℕ} {redirect : Fin g.numTypes → Fin g.numTargets}
  {optional : Fin g.numTypes → Fin g.numTargets → Quote G → Bool}
  {X Y : R (Fin g.numTypes) (Fin g.numTargets) G → ℚ} {σ t u η : ℚ}
theorem full_success (full : Stable (model g) Fin.val Fin.val redirect allQuotes σ u Y)
    (grid : 0<G) (scale : 0<σ) (press : 0≤u) (tol : 0≤η) (valid : g.Valid)
    (outsideMin : ∀ i j, Holdings.outsideCost (model g) redirect i ≤ (model g).cost i j (Holdings.endpoint (model g) j))
    (budget : (∑ j, (holdings Y).physical (model g) σ j)=g.1)
    (step : ∀ i j, 0 < (model g).gain j → (model g).slope i j / G ≤ η)
    (small : ∀ j, (model g).gain j * σ ≤ η) :
    Success g η (List.ofFn ((holdings Y).physical (model g) σ)) := by
  have contact := stableContact full grid scale press outsideMin budget
  have next : (holdings Y).NextClear (model g) redirect σ := by
    apply next_clear_of_not_blocks (bi:=Fin.val) (si:=Fin.val)
    intro i j _ z eligible
    apply full.stable
    apply (book (model g) Fin.val Fin.val redirect allQuotes).mem_retainedRecords.mpr
    exact (retained_real ..).mpr ⟨eligible,Or.inr rfl⟩
  have caps := caps_clear full
  have slope (i : Fin g.numTypes) (j : Fin g.numTargets) : 0≤(model g).slope i j :=
    sub_nonneg.mpr ((valid.2.2.2.2 i).2.2 j)
  have gain (j : Fin g.numTargets) : 0≤(model g).gain j := sub_nonneg.mpr (valid.2.2.2.1 j)
  refine ⟨(holdings Y).joint redirect,u,?_⟩
  simp only [List.length_ofFn,List.getElem?_ofFn,Fin.is_lt,dif_pos,Option.getD_some]
  refine ⟨True.intro,budget,Holdings.physical_bounds contact,press,fun i =>
    ⟨Holdings.joint_sum contact i,Holdings.joint_nonneg contact i⟩,?_,?_⟩
  · intro i j l pos
    have le := Holdings.positive_joint_marked contact next caps tol slope step pos l
    rw [cost_payoff,cost_payoff] at le
    linarith only [le]
  · intro j
    exact ⟨Holdings.pressure_at_least contact small,
      fun later => (Holdings.pressure_at_most contact caps gain later).trans (le_add_of_nonneg_right tol)⟩
end Board
end Extraction
end

-- FixedWitness
section
namespace Extraction
open Kintali.QuotaSweep Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Arxiv.«2610.08796» BigOperators
def coordinates {k m G : ℕ} : R (Fin k) (Fin m) G → ℕ × ℕ × ℕ
  | .inl (.inl (i,j,z)) => (i.val,j.val,z.val)
  | _ => (0,0,0)
variable {g : GameInput} {G : ℕ} {redirect : Fin g.numTypes → Fin g.numTargets}
  {Y : R (Fin g.numTypes) (Fin g.numTargets) G → ℚ} {σ u η : ℚ}
theorem fixed_sparse_witness (full : Stable (model g) Fin.val Fin.val redirect allQuotes σ u Y)
    (grid : 0<G) (scale : 0<σ) (press : 0≤u) (tol : 0≤η) (valid : g.Valid)
    (outsideMin : ∀ i j, Holdings.outsideCost (model g) redirect i ≤ (model g).cost i j (Holdings.endpoint (model g) j))
    (budget : (∑ j, (holdings Y).physical (model g) σ j)=g.1)
    (step : ∀ i j, 0 < (model g).gain j → (model g).slope i j / G ≤ η)
    (small : ∀ j, (model g).gain j * σ ≤ η) :
    ∃ W : List (ℕ × ℕ × ℕ), W.length ≤ g.numTypes + g.numTargets ∧
      (∀ w ∈ W, w.1 < g.numTypes ∧ w.2.1 < g.numTargets ∧ w.2.2 < G) ∧
      ∀ optional t X, Stable (model g) Fin.val Fin.val redirect optional σ t X →
        (∑ j, (holdings X).physical (model g) σ j)=g.1 →
        Success g η (List.ofFn ((holdings X).physical (model g) σ)) ∨
        ∃ (i : Fin g.numTypes) (j : Fin g.numTargets) (z : Quote G), (i.val,j.val,z.val) ∈ W ∧ Holdings.Eligible (model g) redirect i j z ∧
          bid (realBid i j z) ∉ retained (model g) Fin.val Fin.val redirect optional ∧
          (market (model g) Fin.val Fin.val).Blocks X (bid (realBid i j z)) := by
  classical
  refine ⟨(supporting Y).toList.map coordinates, ?_, ?_, ?_⟩
  · simp only [List.length_map,Finset.length_toList]
    have bound := supporting_card full
    have sites := Finset.card_le_univ (activeSites (model g))
    simp only [Fintype.card_fin] at bound sites
    omega
  · intro w mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,j,z,rfl,ncap,_⟩ := mem_supporting.mp (Finset.mem_toList.mp hr)
    refine ⟨i.isLt,j.isLt,?_⟩
    change z.val < G
    by_contra! bad
    apply ncap
    apply Fin.ext
    change z.val = G
    have := z.isLt
    omega
  · intro opt t X trial contact
    rcases equal_or_support_block trial full grid scale (contact.trans budget.symm) with same|om
    · rw [same]
      exact Or.inl (full_success full grid scale press tol valid outsideMin budget step small)
    · obtain ⟨r,member,missing,blocker⟩ := om
      obtain ⟨i,j,z,rfl,_,_⟩ := mem_supporting.mp member
      have ret := (book (model g) Fin.val Fin.val redirect allQuotes).mem_retainedRecords.mp (supporting_subset full member)
      have eligible := ((retained_real ..).mp ret).1
      exact Or.inr ⟨i,j,z,List.mem_map.mpr ⟨_,Finset.mem_toList.mpr member,rfl⟩,eligible,missing,blocker⟩
end Extraction
end

-- Kintali.Preprocessing
section
open scoped BigOperators
namespace Kintali
structure Strategy (k m : ℕ) where
  coverage : Fin m → ℚ
  attacks : Fin k → Fin m → ℚ
namespace Game
variable {k m : ℕ} (g : Game (Fin k) (Fin m))
def positiveTargets : List (Fin m) :=
  (List.finRange m).filter (fun j => decide (0 < g.gain j))
def defenseOrder : List (Fin m) :=
  g.positiveTargets ++ (List.finRange m).filter (fun j => !(decide (0 < g.gain j)))
private theorem defenseOrder_perm : g.defenseOrder.Perm (List.finRange m) := by
  exact List.filter_append_perm (fun j => decide (0 < g.gain j)) (List.finRange m)
def earlyDefense : Finset (Fin m) :=
  (g.defenseOrder.take g.resources).toFinset
theorem earlyDefense_card (hBudget : g.resources ≤ m) :
    g.earlyDefense.card = g.resources := by
  have hn : g.defenseOrder.Nodup := g.defenseOrder_perm.nodup_iff.mpr (List.nodup_finRange m)
  have hOrder : g.defenseOrder.length = m := by simpa using g.defenseOrder_perm.length_eq
  rw [earlyDefense, List.toFinset_card_of_nodup (hn.sublist (List.take_sublist _ _)),
    List.length_take, hOrder, Nat.min_eq_left hBudget]
theorem positive_mem_earlyDefense (hEnough : g.positiveTargets.length ≤ g.resources)
    {j : Fin m} (hGain : 0 < g.gain j) : j ∈ g.earlyDefense := by
  rw [earlyDefense, List.mem_toFinset, defenseOrder, List.take_append, List.take_of_length_le hEnough]
  exact List.mem_append_left _ (by simp [positiveTargets, hGain])
/-- The least-index minimizing target. `List.minOn` retains the first
minimizer in the supplied target order. -/
def bestTarget (hm : 0 < m) (x : Fin m → ℚ) (i : Fin k) : Fin m :=
  (List.finRange m).minOn (fun j => g.cost i j (x j))
    (List.ne_nil_of_mem (List.mem_finRange ⟨0, hm⟩))
theorem bestTarget_spec (hm : 0 < m) (x : Fin m → ℚ) (i : Fin k) (j : Fin m) :
    g.cost i (g.bestTarget hm x i) (x (g.bestTarget hm x i)) ≤ g.cost i j (x j) :=
  List.apply_minOn_le_of_mem (f := fun a => g.cost i a (x a)) (List.mem_finRange j)
def earlyStrategy (hm : 0 < m) : Strategy k m :=
  let x : Fin m → ℚ := fun j => if j ∈ g.earlyDefense then 1 else 0
  ⟨x, fun i j => if j = g.bestTarget hm x i then 1 else 0⟩
/-- The zero budget, full budget, and enough-to-cover-positive-gains
cases of the main algorithm. -/
theorem earlyStrategy_correct (hm : 0 < m) (hBudget : g.resources ≤ m)
    (hPrior : ∀ i, 0 ≤ g.prior i) (hGain : ∀ j, 0 ≤ g.gain j)
    (hEarly : g.resources = 0 ∨ g.resources = m ∨ g.positiveTargets.length ≤ g.resources) :
    g.IsBayesNash (g.earlyStrategy hm).coverage (g.earlyStrategy hm).attacks := by
  let x := (g.earlyStrategy hm).coverage
  let q := (g.earlyStrategy hm).attacks
  change g.IsBayesNash x q
  have hx (j : Fin m) : x j = if j ∈ g.earlyDefense then 1 else 0 := rfl
  have hq (i : Fin k) (j : Fin m) : q i j = if j = g.bestTarget hm x i then 1 else 0 := rfl
  have hqNonneg (i : Fin k) (j : Fin m) : 0 ≤ q i j := by
    rw [hq]
    split <;> simp
  constructor
  · simp only [hx, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
    simp [earlyDefense_card g hBudget]
  · intro j
    rw [hx]
    split <;> simp
  · intro i
    refine ⟨?_, hqNonneg i⟩
    simp only [hq, ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun j => j = g.bestTarget hm x i) =
      {g.bestTarget hm x i} from by ext j; simp, Finset.sum_singleton]
  · intro i j s hp
    have hj : j = g.bestTarget hm x i := by
      by_contra! hne
      simp [hq, hne] at hp
    exact hj.symm ▸ g.bestTarget_spec hm x i s
  · intro j s hj hs
    have hjIn : j ∈ g.earlyDefense := by
      by_contra h
      simp [hx, h] at hj
    have hsOut : s ∉ g.earlyDefense := by
      intro h
      simp [hx, h] at hs
    have hZero : g.gain s = 0 := by
      rcases hEarly with h0 | hFull | hEnough
      · simp [earlyDefense, h0] at hjIn
      · have hmOrder : g.defenseOrder.length ≤ g.resources := by
          rw [g.defenseOrder_perm.length_eq, List.length_finRange, hFull]
        have hsIn : s ∈ g.earlyDefense := by
          rw [earlyDefense, List.mem_toFinset, List.take_of_length_le hmOrder,
            g.defenseOrder_perm.mem_iff]
          exact List.mem_finRange _
        exact (hsOut hsIn).elim
      · exact le_antisymm (le_of_not_gt (fun hp => hsOut (g.positive_mem_earlyDefense hEnough hp)))
          (hGain s)
    rw [pressure, hZero, mul_zero]
    exact mul_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hPrior i) (hqNonneg i j))) (hGain j)
end Game
end Kintali
end

-- Kintali.Theorem1
section
open scoped BigOperators
namespace Kintali
namespace Game
variable {k m : ℕ} (g : Game (Fin k) (Fin m))
structure Valid : Prop where
  targets : 0 < m
  budget : g.resources ≤ m
  prior_nonneg : ∀ i, 0 ≤ g.prior i
  prior_sum : (∑ i, g.prior i) = 1
  gain_nonneg : ∀ j, 0 ≤ g.gain j
  slope_nonneg : ∀ i j, 0 ≤ g.slope i j
def DirectCase : Prop :=
  g.resources = 0 ∨ g.resources = m ∨ g.positiveTargets.length ≤ g.resources
end Game
end Kintali
end

-- Kintali.BudgetContact
section
open scoped BigOperators
namespace Kintali.BudgetContact
open QuotaSweep ExactRecovery
variable {k m : ℕ}
def activeSites (g : Game (Fin k) (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun j => 0 < g.gain j
theorem activeSites_card (g : Game (Fin k) (Fin m)) :
    (activeSites g).card = g.positiveTargets.length := by
  have hf : g.positiveTargets.toFinset = activeSites g := by
    ext j
    simp [activeSites, Game.positiveTargets]
  rw [← hf]
  exact List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)
theorem interior_budget (g : Game (Fin k) (Fin m)) (normal : ¬g.DirectCase) :
    0 < g.resources ∧ g.resources < (activeSites g).card := by
  rw [activeSites_card]
  unfold Game.DirectCase at normal
  omega
def rate (g : Game (Fin k) (Fin m)) (j : Fin m) : ℚ :=
  if 0 < g.gain j then (g.gain j)⁻¹ else 0
theorem rate_nonneg (g : Game (Fin k) (Fin m)) (j : Fin m) :
    0 ≤ rate g j := by
  unfold rate
  split
  · positivity
  · exact le_rfl
variable {H : Type*} [Fintype H] [DecidableEq H]
def privateSet (g : Game (Fin k) (Fin m)) (siteOf : H → Fin m) : Finset (Fin k ⊕ H) :=
  Finset.univ.filter fun b => (match b with
    | .inl _ => false
    | .inr h => decide (0 < g.gain (siteOf h))) = true
def mass (g : Game (Fin k) (Fin m)) (privateMass : H → ℚ) : Fin k ⊕ H → ℚ :=
  Sum.elim g.prior privateMass
def sitePool (siteOf : H → Fin m) (j : Fin m) : Finset (Fin k ⊕ H) :=
  Finset.univ.filter fun b => (match b with
    | .inl _ => true
    | .inr h => decide (siteOf h = j)) = true
def target (g : Game (Fin k) (Fin m)) (σ : ℚ) : ℚ :=
  σ * (g.resources : ℚ)
def parameters (g : Game (Fin k) (Fin m)) (σ : ℚ) (siteOf : H → Fin m) (privateMass : H → ℚ) :
    Parameters (Fin k ⊕ H) (Fin m) :=
  ⟨rate g, mass g privateMass, privateSet g siteOf, 1 + maxGain g, target g σ⟩
omit [DecidableEq H] in
private theorem pool_mass (g : Game (Fin k) (Fin m)) (σ : ℚ) (siteOf : H → Fin m)
    (privateMass : H → ℚ) (hPrior : (∑ i, g.prior i) = 1)
    (hPrivate : ∀ j, (∑ h, if siteOf h = j then privateMass h else 0) =
      if 0 < g.gain j then σ else 0)
    (j : Fin m) (hj : 0 < g.gain j) :
    (∑ b ∈ sitePool siteOf j, mass g privateMass b) = 1 + σ := by
  rw [sitePool, Finset.sum_filter, Fintype.sum_sum_type]
  simp [mass, hPrior, hPrivate j, hj]
omit [DecidableEq H] in
theorem privateSum_bySite (g : Game (Fin k) (Fin m)) (siteOf : H → Fin m)
    (values : Fin k ⊕ H → ℚ) :
    (∑ b ∈ privateSet g siteOf, values b) =
      ∑ j ∈ activeSites g, ∑ h, if siteOf h = j then values (.inr h) else 0 := by
  rw [privateSet, Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add, decide_eq_true_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_ite_eq]
  simp [activeSites]
def coverage (g : Game (Fin k) (Fin m)) (σ : ℚ) (siteOf : H → Fin m)
    (values : Fin k ⊕ H → ℚ) (j : Fin m) : ℚ :=
  if 0 < g.gain j then (∑ h, if siteOf h = j then values (.inr h) else 0) / σ else 0
omit [DecidableEq H] in
theorem coverage_sum (g : Game (Fin k) (Fin m)) (σ : ℚ) (siteOf : H → Fin m)
    (values : Fin k ⊕ H → ℚ) :
    (∑ j, coverage g σ siteOf values j) = (∑ b ∈ privateSet g siteOf, values b) / σ := by
  rw [privateSum_bySite, div_eq_mul_inv, Finset.sum_mul, activeSites, Finset.sum_filter]
  simp only [coverage, div_eq_mul_inv]
omit [DecidableEq H] in
private theorem private_mass (g : Game (Fin k) (Fin m)) (σ : ℚ) (siteOf : H → Fin m)
    (privateMass : H → ℚ)
    (hPrivate : ∀ j, (∑ h, if siteOf h = j then privateMass h else 0) =
      if 0 < g.gain j then σ else 0) :
    (∑ b ∈ privateSet g siteOf, mass g privateMass b) = σ * (activeSites g).card := by
  rw [privateSum_bySite]
  simp only [mass, Sum.elim_inr, hPrivate]
  rw [show (∑ j ∈ activeSites g, if 0 < g.gain j then σ else 0) =
    ∑ _j ∈ activeSites g, σ from Finset.sum_congr rfl (fun j hj => by
      simp [(Finset.mem_filter.mp hj).2])]
  simp [mul_comm]
theorem upper_quota (g : Game (Fin k) (Fin m)) (σ : ℚ) (j : Fin m)
    (hj : 0 < g.gain j) (hPrivate : g.gain j * σ < 1) :
    1 + σ < rate g j * (1 + maxGain g) := by
  have hg : g.gain j ≤ maxGain g :=
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  rw [rate, if_pos hj, ← div_eq_inv_mul]
  apply (lt_div_iff₀ hj).mpr
  linarith [mul_comm σ (g.gain j)]
variable {E : Type*} [DecidableEq E] [Fintype E]
/-- Reach exactly the private outside total that corresponds to the
given coverage budget. The assumptions apply to either private
representation. -/
theorem at_budget (g : Game (Fin k) (Fin m)) (valid : g.Valid) (normal : ¬g.DirectCase)
    (σ : ℚ) (hσ : 0 < σ) (small : ∀ j, g.gain j * σ < 1)
    (K : Book (Fin k ⊕ H) (Fin m) E) (siteOf : H → Fin m) (privateMass : H → ℚ)
    (hMass : ∀ h, 0 ≤ privateMass h)
    (hPrivate : ∀ j, (∑ h, if siteOf h = j then privateMass h else 0) =
      if 0 < g.gain j then σ else 0)
    (hSite : ∀ e h, K.buyer e = .inr h → K.site e = siteOf h)
    (hRetained : ∀ h, 0 < g.gain (siteOf h) → ∃ e ∈ K.retained, K.buyer e = .inr h) :
    let P := parameters g σ siteOf privateMass
    ∃ z, K.Feasible P z ∧ 0 ≤ z.pressure ∧
      Book.privateOutside P.privateBuyers z.allocation = P.target := by
  let P := parameters g σ siteOf privateMass
  obtain ⟨hPositive, hInterior⟩ := interior_budget g normal
  have hPositive' : (0 : ℚ) < g.resources := by exact_mod_cast hPositive
  have hInterior' : (g.resources : ℚ) < (activeSites g).card := by exact_mod_cast hInterior
  have hu : 0 < P.upper := by
    have hMax : 0 ≤ maxGain g := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
    dsimp [P, parameters]
    linarith
  have htarget : 0 < P.target := mul_pos hσ hPositive'
  have hstart : P.target < ∑ b ∈ P.privateBuyers, P.mass b := by
    change target g σ < ∑ b ∈ privateSet g siteOf, mass g privateMass b
    rw [private_mass g σ siteOf privateMass hPrivate, target]
    exact mul_lt_mul_of_pos_left hInterior' hσ
  have hm : ∀ b, 0 ≤ P.mass b := by
    rintro (i | h)
    · exact valid.prior_nonneg i
    · exact hMass h
  apply K.contact_exists P (rate_nonneg g) hm hu hstart
  intro z hz eq
  have stable : K.market.StableOn K.retainedRecords (Book.quota P.rate P.mass P.upper) z.allocation :=
    eq ▸ hz
  have zero : Book.privateOutside P.privateBuyers z.allocation = 0 := by
    apply Finset.sum_eq_zero
    rintro (i | h) hb
    · simp [P, parameters, privateSet] at hb
    · have active : 0 < g.gain (siteOf h) := by simpa [P, parameters, privateSet] using hb
      obtain ⟨e, he, buyer⟩ := hRetained h active
      have inc (f : E) : K.buyer f ∈ sitePool siteOf (K.site f) := by
        cases b : K.buyer f with
        | inl i => simp [sitePool]
        | inr h => simp [sitePool, hSite f h b]
      have bound := K.sitePurchases_le_mass stable (K.site e) (sitePool siteOf (K.site e))
        (fun f hf => hf ▸ inc f)
      have high : (∑ c ∈ sitePool siteOf (K.site e), mass g privateMass c) <
          rate g (K.site e) * (1 + maxGain g) := by
        rw [hSite e h buyer, pool_mass g σ siteOf privateMass valid.prior_sum hPrivate _ active]
        exact upper_quota g σ (siteOf h) active (small _)
      have balance := K.vacancy_balance stable (K.site e)
      have exceeds : K.sitePurchases (K.site e) z.allocation < P.rate (K.site e) * P.upper :=
        bound.trans_lt high
      rw [← buyer]
      exact K.private_filled_of_vacancy stable he (by linarith)
  rwa [zero]
end Kintali.BudgetContact
end

-- Kintali.ExactRecovery.Pruning
section
open scoped BigOperators
namespace Kintali.ExactRecovery
variable {I J : Type*}
def minimizers [Fintype J] (f : J → ℚ) : Finset J :=
  Finset.univ.filter fun j => ∀ k, f j ≤ f k
theorem minimizers_nonempty [Fintype J] [Nonempty J] (f : J → ℚ) :
    (minimizers f).Nonempty := by
  obtain ⟨j,_,least⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => least k (Finset.mem_univ _)⟩⟩
def leastMinimum [Fintype J] [Nonempty J] [LinearOrder J] (f : J → ℚ) : J :=
  (minimizers f).min' (minimizers_nonempty f)
theorem leastMinimum_spec [Fintype J] [Nonempty J] [LinearOrder J] (f : J → ℚ) (j : J) :
    f (leastMinimum f) ≤ f j :=
  (Finset.mem_filter.mp ((minimizers f).min'_mem (minimizers_nonempty f))).2 j
def outsideTarget [Fintype J] [Nonempty J] [LinearOrder J] (g : Game I J) (i : I) : J :=
  leastMinimum fun j => g.cost i j (Holdings.endpoint g j)
theorem outsideTarget_min [Fintype J] [Nonempty J] [LinearOrder J] (g : Game I J) (i : I) (j : J) :
    Holdings.outsideCost g (outsideTarget g) i ≤ g.cost i j (Holdings.endpoint g j) :=
  leastMinimum_spec (fun k => g.cost i k (Holdings.endpoint g k)) j
/-- Number of eligible optional quotes, excluding the permanent cap G.
For positive slope, solve the affine cost inequality and take a floor. -/
def eligibleCount (g : Game I J) (redirect : I → J) (G : ℕ) (i : I) (j : J) : ℕ :=
  if 0 < g.gain j ∧ g.intercept i j ≤ Holdings.outsideCost g redirect i then
    if g.slope i j = 0 then G else
      min G (⌊((Holdings.outsideCost g redirect i - g.intercept i j) * G) / g.slope i j⌋₊ + 1)
  else 0
theorem eligibleCount_le (g : Game I J) (redirect : I → J) (G : ℕ) (i : I) (j : J) :
    eligibleCount g redirect G i j ≤ G := by
  unfold eligibleCount
  split_ifs <;> first | exact le_rfl | exact min_le_left .. | exact Nat.zero_le _
theorem eligible_iff_lt_count (g : Game I J) (redirect : I → J) {G : ℕ} (grid : 0 < G)
    (i : I) (j : J) (nonneg : 0 ≤ g.slope i j) (z : Fin G) :
    Holdings.Eligible g redirect i j z.castSucc ↔ z.val < eligibleCount g redirect G i j := by
  let w := Holdings.outsideCost g redirect i
  let a := g.intercept i j
  let b := g.slope i j
  have gp : (0 : ℚ) < G := by exact_mod_cast grid
  change (0 < g.gain j ∧ a + b * ((z.val : ℚ) / G) ≤ w) ↔ _
  unfold eligibleCount
  by_cases admissible : 0 < g.gain j ∧ a ≤ w
  · rw [if_pos admissible]
    by_cases flat : b = 0
    · simp only [show g.slope i j = 0 from flat, ↓reduceIte, flat, zero_mul, add_zero,
        admissible.1, true_and]
      exact iff_of_true admissible.2 z.isLt
    · rw [if_neg (show g.slope i j ≠ 0 from flat)]
      have bp : 0 < b := lt_of_le_of_ne nonneg (Ne.symm flat)
      have nn := div_nonneg (mul_nonneg (sub_nonneg.mpr admissible.2) gp.le) bp.le
      change (0 < g.gain j ∧ a + b * ((z.val : ℚ) / G) ≤ w) ↔
        z.val < min G (⌊(w-a) * G / b⌋₊ + 1)
      rw [lt_min_iff, and_iff_right z.isLt, Nat.lt_succ_iff, Nat.le_floor_iff nn, le_div_iff₀ bp,
        and_iff_right admissible.1]
      have identity : (a + b * ((z.val : ℚ) / G)) * G = a * G + b * z.val := by
        field_simp [gp.ne']
      constructor
      · intro cost
        have hm := mul_le_mul_of_nonneg_right cost gp.le
        linarith
      · intro bound
        apply (mul_le_mul_iff_left₀ gp).mp
        linarith
  · rw [if_neg admissible]
    have extra := mul_nonneg nonneg (div_nonneg (Nat.cast_nonneg z.val) gp.le)
    exact iff_of_false (fun ⟨site,hc⟩ => admissible ⟨site, by dsimp [b] at hc; linarith⟩)
      (Nat.not_lt_zero _)
end Kintali.ExactRecovery
end

-- FullReference
section
namespace Extraction
open Kintali Kintali.QuotaSweep Kintali.ExactRecovery Kintali.ExactRecovery.Expanded BigOperators
open Arxiv.«2610.08796»
section
variable {k m : ℕ} (g : Game (Fin k) (Fin m))
private theorem mass_at_sites {G : ℕ} (hG : 0<G) (σ : ℚ) (j : Fin m) :
    (∑ h : Fin m × Fin G, if h.1 = j then
      (if 0 < g.gain h.1 then σ / G else 0) else 0) =
      if 0 < g.gain j then σ else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : 0 < g.gain j
  · simpa only [if_pos h] using
      (gap_mass (G := G) hG σ)
  · simp [h]
theorem reference_exists {G : ℕ} (hG : 0<G) (σ : ℚ) (hσ : 0<σ)
    (hSmall : ∀ j, g.gain j * σ < 1) (redir : Fin k → Fin m)
    (valid : g.Valid) (normal : ¬g.DirectCase) :
    ∃ (p : ℚ) (Y : R (Fin k) (Fin m) G → ℚ), 0≤p ∧
    Stable g Fin.val Fin.val redir allQuotes σ p Y ∧ (∑ j, (holdings Y).physical g σ j) = g.resources := by
  let H := Fin m × Fin G
  let privateMass (h : H) := if 0 < g.gain h.1 then σ / G else 0
  let P := BudgetContact.parameters g σ (Prod.fst : H → Fin m) privateMass
  let K := book g Fin.val Fin.val redir (allQuotes (G := G))
  have hSite (e : Bid (Fin k) (Fin m) G) (h : H)
      (he : K.buyer e = .inr h) : K.site e = h.1 := by
    rcases e with real | gap
    · cases he
    · have hs : gap = h := Sum.inr.inj he
      exact congrArg Prod.fst hs
  have hRetained (h : H) (active : 0 < g.gain h.1) : ∃ e ∈ K.retained, K.buyer e = .inr h :=
    ⟨privateBid h.1 h.2, (retained_private _ _ _ _ _ _ _).mpr active, rfl⟩
  have hNonneg (h : H) : 0 ≤ privateMass h := by
    dsimp [privateMass]
    split <;> positivity
  obtain ⟨z,hStable,hPos,hBudget⟩ :=
    BudgetContact.at_budget g valid normal σ hσ hSmall K Prod.fst privateMass
      hNonneg (mass_at_sites g hG σ) hSite hRetained
  have hQuota : quota g σ z.pressure = Book.quota P.rate P.mass z.pressure := by
    rw [quota_eq_sweep]
    congr 1
    · funext j
      simp [P, BudgetContact.parameters, BudgetContact.rate, siteRate, one_div]
    · funext a
      cases a <;> rfl
  have hExpanded : Stable g Fin.val Fin.val redir allQuotes
      σ z.pressure z.allocation := by
    change K.market.StableOn K.retainedRecords (quota g σ z.pressure) z.allocation
    rwa [hQuota]
  have hCover (j : Fin m) :
      (holdings z.allocation).physical g σ j =
        BudgetContact.coverage g σ (Prod.fst : H → Fin m)
          (fun h => z.allocation (outside h)) j := by
    rw [← coverage_eq_physical hExpanded hσ hG]
    by_cases h : 0 < g.gain j
    · have hInj : Function.Injective (fun a : Fin G =>
          (outside (.inr (j, a)) : R (Fin k) (Fin m) G)) := by
        intro a b hab
        simpa using hab
      simp only [Market.coverage, privateOutsideSet, if_pos h, Finset.sum_image hInj.injOn,
        BudgetContact.coverage]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp
      · intro a _ hne
        simp [hne]
      · intro hne
        exact (hne (Finset.mem_univ _)).elim
    · simp [Market.coverage, privateOutsideSet, BudgetContact.coverage, h]
  refine ⟨z.pressure, z.allocation, hPos, hExpanded, ?_⟩
  simp_rw [hCover]
  rw [BudgetContact.coverage_sum]
  change Book.privateOutside P.privateBuyers z.allocation / σ = g.resources
  rw [hBudget]
  change (σ * (g.resources : ℚ)) / σ = g.resources
  exact mul_div_cancel_left₀ _ hσ.ne'
end
theorem model_valid {g : GameInput} (h : g.Valid) : (model g).Valid :=
  ⟨h.1,h.2.1,fun i => (h.2.2.2.2 i).1,h.2.2.1,fun j => sub_nonneg.mpr (h.2.2.2.1 j),
    fun i j => sub_nonneg.mpr ((h.2.2.2.2 i).2.2 j)⟩
end Extraction
end

-- Kintali.ExactRecovery.QuoteOrder
section
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Expanded
variable {I J : Type*} {G : ℕ} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
theorem rank_lt_iff_key (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (v : V I J G) (e f : R I J G) :
    rank g bi si v e < rank g bi si v f ↔ key g bi si v e < key g bi si v f :=
  ordinalRank_lt_iff _ _ _
theorem buyer_rank_quote (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (i : I) (j : J)
    (slope : 0 ≤ g.slope i j) {z w : Quote G} (less : z < w) :
    rank g bi si (.inl (.inl i)) (bid (realBid i j z)) <
      rank g bi si (.inl (.inl i)) (bid (realBid i j w)) := by
  have step : price z ≤ price w :=
    div_le_div_of_nonneg_right (by exact_mod_cast less.le : (z.val : ℚ) ≤ w.val) (Nat.cast_nonneg _)
  have cost : Holdings.quoteCost g i j z ≤ Holdings.quoteCost g i j w :=
    add_le_add_right (mul_le_mul_of_nonneg_left step slope) _
  rcases cost.lt_or_eq with strict | equal
  · apply rank_lt_of_primary
    exact WithTop.coe_lt_coe.mpr strict
  · apply rank_strict
    apply Prod.Lex.lt_iff.mpr
    refine Or.inr ⟨congrArg (fun v : ℚ => (v : WithTop ℚ)) equal, ?_⟩
    apply Prod.Lex.lt_iff.mpr
    exact Or.inr ⟨rfl, Prod.Lex.lt_iff.mpr (Or.inl less)⟩
theorem site_rank_quote (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (i : I) (j : J)
    {z w : Quote G} (less : z < w) :
    rank g bi si (.inr j) (bid (realBid i j w)) < rank g bi si (.inr j) (bid (realBid i j z)) := by
  apply rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (w.val : ℚ)) < -(2 * (z.val : ℚ))
  have h : (z.val : ℚ) < w.val := by exact_mod_cast less
  linarith
variable [DecidableEq I] [DecidableEq J]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {X : R I J G → ℚ} {i : I} {j : J}
theorem buyer_accepts_lower (slope : 0 ≤ g.slope i j) {z w : Quote G} (le : z ≤ w)
    (accept : (market g bi si).Accepts X (.inl (.inl i)) (bid (realBid i j w))) :
    (market g bi si).Accepts X (.inl (.inl i)) (bid (realBid i j z)) := by
  rcases lt_or_eq_of_le le with less | rfl
  · obtain ⟨f,inc,better,pos⟩ := accept
    exact ⟨f,inc,(buyer_rank_quote g bi si i j slope less).trans better,pos⟩
  · exact accept
theorem site_accepts_higher {z w : Quote G} (le : z ≤ w)
    (accept : (market g bi si).Accepts X (.inr j) (bid (realBid i j z))) :
    (market g bi si).Accepts X (.inr j) (bid (realBid i j w)) := by
  rcases lt_or_eq_of_le le with less | rfl
  · obtain ⟨f,inc,better,pos⟩ := accept
    exact ⟨f,inc,(site_rank_quote g bi si i j less).trans better,pos⟩
  · exact accept
theorem blocks_iff_accepts (z : Quote G) :
    (market g bi si).Blocks X (bid (realBid i j z)) ↔
      (market g bi si).Accepts X (.inl (.inl i)) (bid (realBid i j z)) ∧
      (market g bi si).Accepts X (.inr j) (bid (realBid i j z)) := by
  change ((_ : Finset (V I J G)).card = 2 ∧
    (∀ v ∈ ({.inl (.inl i), .inr j} : Finset (V I J G)), _)) ↔ _
  simp [market, ends, buyer, site]
end Kintali.ExactRecovery.Expanded
end

-- MarketIntervals
section
namespace Extraction
open Kintali Kintali.QuotaSweep Kintali.ExactRecovery Kintali.ExactRecovery.Expanded
open Arxiv.«2610.08796» BigOperators
abbrev Selection := List (List (List ℕ))
def row (Q : Selection) (i j : ℕ) : List ℕ := (Q[i]?.getD [])[j]?.getD []
def selected {k m G : ℕ} (Q : Selection) (i : Fin k) (j : Fin m) (z : Quote G) :=
  decide (z.val ∈ row Q i.val j.val)
variable {k m G : ℕ} {g : Game (Fin k) (Fin m)} {red : Fin k → Fin m}
  {X : R (Fin k) (Fin m) G → ℚ}
structure View (g : Game (Fin k) (Fin m)) (red : Fin k → Fin m)
    (X : R (Fin k) (Fin m) G → ℚ) where
  buyer : Fin k → Fin m → ℕ → Bool
  site : Fin k → Fin m → ℕ → Bool
  buyer_ok : ∀ i j (z : Fin G), Holdings.Eligible g red i j z.castSucc →
    (buyer i j z.val=true ↔ (market g Fin.val Fin.val).Accepts X (.inl (.inl i)) (bid (realBid i j z.castSucc)))
  site_ok : ∀ i j (z : Fin G), Holdings.Eligible g red i j z.castSucc →
    (site i j z.val=true ↔ (market g Fin.val Fin.val).Accepts X (.inr j) (bid (realBid i j z.castSucc)))
def bounds (v : View g red X) (i : Fin k) (j : Fin m) :=
  QuoteInterval.interval (v.buyer i j) (v.site i j) (eligibleCount g red G i j)
theorem bounds_spec (v : View g red X) (grid : 0<G) (slope : ∀ i j, 0≤g.slope i j)
    (i : Fin k) (j : Fin m) :
    let b := bounds v i j
    b.1 ≤ b.2 ∧ b.2 ≤ G ∧ ∀ (z : Fin G), (b.1 ≤ z.val ∧ z.val < b.2) ↔
      Holdings.Eligible g red i j z.castSucc ∧ (market g Fin.val Fin.val).Blocks X (bid (realBid i j z.castSucc)) := by
  let n := eligibleCount g red G i j
  have le : n ≤ G := eligibleCount_le .. 
  have elig (z : Fin G) : Holdings.Eligible g red i j z.castSucc ↔ z.val < n :=
    eligible_iff_lt_count _ _ grid _ _ (slope i j) z
  obtain ⟨ordered,high,exactTest⟩ := QuoteInterval.interval_spec (v.buyer i j) (v.site i j) n (by
    intro a b ab hb h
    let i₁ : Fin G := ⟨a, (ab.trans_lt hb).trans_le le⟩
    let i₂ : Fin G := ⟨b,hb.trans_le le⟩
    exact (v.buyer_ok i j i₁ ((elig i₁).mpr (ab.trans_lt hb))).mpr (buyer_accepts_lower (slope i j)
      (show i₁.castSucc ≤ i₂.castSucc from ab) ((v.buyer_ok i j i₂ ((elig i₂).mpr hb)).mp h))) (by
    intro a b ab hb h
    let i₁ : Fin G := ⟨a, (ab.trans_lt hb).trans_le le⟩
    let i₂ : Fin G := ⟨b,hb.trans_le le⟩
    exact (v.site_ok i j i₂ ((elig i₂).mpr hb)).mpr (site_accepts_higher
      (show i₁.castSucc ≤ i₂.castSucc from ab) ((v.site_ok i j i₁ ((elig i₁).mpr (ab.trans_lt hb))).mp h)))
  refine ⟨ordered,high.trans le,?_⟩
  intro z
  by_cases hz : z.val < n
  · have e := (elig z).mpr hz
    exact (exactTest z.val hz).trans (by rw [v.buyer_ok _ _ _ e,v.site_ok _ _ _ e,← blocks_iff_accepts, and_iff_right e])
  · constructor
    · intro h
      exact (hz (h.2.trans_le high)).elim
    · intro h
      exact (hz ((elig z).mp h.1)).elim
def table (v : View g red X) := List.ofFn fun i => List.ofFn fun j => bounds v i j
def cell (B : List (List (ℕ × ℕ))) (i j : ℕ) := (B[i]?.getD [])[j]?.getD (0,0)
theorem cell_table (v : View g red X) (i : Fin k) (j : Fin m) :
    cell (table v) i.val j.val = bounds v i j := by
  simp [cell,table]
theorem avoids_selection (v : View g red X) (grid : 0<G) (slope : ∀ i j, 0≤g.slope i j)
    {Q : Selection} {σ t : ℚ} (stable : Stable g Fin.val Fin.val red (selected Q) σ t X)
    (i : Fin k) (j : Fin m) :
    let b := bounds v i j
    b.1 ≤ b.2 ∧ b.2 ≤ G ∧ ∀ z ∈ row Q i.val j.val, ¬(b.1 ≤ z ∧ z < b.2) := by
  obtain ⟨ord,hi,exactQuote⟩ := bounds_spec v grid slope i j
  refine ⟨ord,hi,?_⟩
  intro z mem inRange
  let idx : Fin G := ⟨z,inRange.2.trans_le hi⟩
  obtain ⟨e,blocker⟩ := (exactQuote idx).mp inRange
  apply stable.stable _ _ blocker
  apply (book g Fin.val Fin.val red (selected Q)).mem_retainedRecords.mpr
  exact (retained_real ..).mpr ⟨e,Or.inr (decide_eq_true mem)⟩
end Extraction
end

-- GridMachine
section
namespace Extraction
open Arxiv.«2610.08796»
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP)
def magnitude (g : GameInput) : ℕ := 2^(PinWalk.bits g+1)
def width (g : GameInput) (η : ℚ) : ℕ := (2*magnitude g+1)*η.den
def scale (g : GameInput) (η : ℚ) : ℚ := 1 / (width g η : ℚ)
theorem widthP : IsPolyTime (fun u : GameInput × ℚ => width u.1 u.2) := by
  have m : IsPolyTime magnitude := by
    change IsPolyTime (fun p : GameInput => 2^((bitEncode p).length+1))
    simpa only [List.length_replicate] using
      isPolyTime_comp (isPolyTime_unaryBitLenSucc (α:=GameInput)) isPolyTime_pow2Len
  have twice : IsPolyTime (fun u : GameInput × ℚ => 2*magnitude u.1) := isPolyTime_comp (g:=fun p : ℕ × ℕ => p.1*p.2) (isPolyTime_pair (isPolyTime_const 2) (isPolyTime_comp isPolyTime_fst m)) isPolyTime_mulNat
  have top := combineP twice (isPolyTime_const 1) isPolyTime_addNat
  exact combineP top (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_mulNat
theorem scaleP : IsPolyTime (fun u : GameInput × ℚ => scale u.1 u.2) :=
  by
  simpa [scale] using combineP (isPolyTime_const (1:ℤ)) widthP isPolyTime_divIntRat
private theorem memberSize {T : Type} [BitstringEncoding T] {a : T} {xs : List T} (h : a ∈ xs) :
    PinWalk.bits a ≤ PinWalk.bits xs := elem_bitEncode_le_list_bitEncode h
private theorem abs_bound {a : ℚ} {M : ℕ} (h : a.num.natAbs ≤ M) : |a| ≤ (M:ℚ) := by
  have eqn := Rat.mul_den_eq_num a
  have prod : |a| * (a.den:ℚ) ≤ M := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) a.den),← abs_mul,eqn,← Int.cast_abs]
    have ineq := Int.ofNat_le.mpr h
    rw [Int.natCast_natAbs] at ineq
    exact_mod_cast ineq
  have den : (1:ℚ) ≤ a.den := by exact_mod_cast a.den_pos
  nlinarith [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr den)]
private theorem diffBound (g : GameInput) (p : ℚ×ℚ) (h : PinWalk.bits p ≤ PinWalk.bits g) :
    p.1-p.2 ≤ 2*(magnitude g:ℚ) ∧ p.2-p.1 ≤ 2*(magnitude g:ℚ) := by
  have pair := PinWalk.pair_bits p.1 p.2
  change PinWalk.bits p = _ at pair
  have bounded (a : ℚ) (le : PinWalk.bits a ≤ PinWalk.bits g+1) : |a| ≤ (magnitude g:ℚ) :=
    abs_bound (PinWalk.height_mono (PinWalk.height_bits a) le).1
  have a := abs_le.mp (bounded p.1 (by omega))
  have b := abs_le.mp (bounded p.2 (by omega))
  constructor <;> linarith
theorem grid_parameters (g : GameInput) (valid : g.Valid) {η : ℚ} (pos : 0<η) :
    0<width g η ∧ 0<scale g η ∧ (∀ j, (model g).gain j * scale g η < 1) ∧
    (∀ i j, (model g).slope i j / width g η ≤ η) ∧ (∀ j, (model g).gain j * scale g η ≤ η) := by
  have core := PinWalk.pair_bits g.1 g.2
  have halves := PinWalk.pair_bits g.2.1 g.2.2
  change PinWalk.bits g = _ at core
  change PinWalk.bits g.2 = _ at halves
  have gain (j : Fin g.numTargets) : (model g).gain j ≤ 2*(magnitude g:ℚ) := by
    apply (diffBound g (g.defenderPayoff j) _).2
    have mem := memberSize (List.get_mem g.2.1 j)
    change PinWalk.bits (g.defenderPayoff j) ≤ PinWalk.bits g.2.1 at mem
    omega
  have slope (i : Fin g.numTypes) (j : Fin g.numTargets) : (model g).slope i j ≤ 2*(magnitude g:ℚ) := by
    apply (diffBound g (g.attackerPayoff i j) _).1
    have h := memberSize (List.get_mem g.2.2 i)
    have hp := PinWalk.pair_bits (g.prior i) (g.attackerPayoffs i)
    change PinWalk.bits (g.2.2.get i) = _ at hp
    have hj : j.val < (g.attackerPayoffs i).length := (valid.2.2.2.2 i).2.1.symm ▸ j.isLt
    have mem : g.attackerPayoff i j ∈ g.attackerPayoffs i := by
      simp only [GameInput.attackerPayoff,List.getElem?_eq_getElem hj,Option.getD_some,List.getElem_mem]
    have sz := memberSize mem
    omega
  have dpos : 0 < width g η := Nat.mul_pos (Nat.succ_pos _) η.den_pos
  have dq : (0:ℚ)< width g η := by exact_mod_cast dpos
  have ge : (1:ℚ) ≤ η.den := by exact_mod_cast η.den_pos
  have one : (1:ℚ) ≤ η*η.den := by
    rw [Rat.mul_den_eq_num]
    exact_mod_cast (show (1:ℤ) ≤ η.num from (Rat.num_pos.mpr pos))
  have top : (0:ℚ) ≤ 2*magnitude g+1 := by positivity
  have ht : 2*(magnitude g:ℚ)+1 ≤ η*(width g η:ℚ) := by
    have ineq := mul_le_mul_of_nonneg_right one top
    push_cast [width]
    linarith only [ineq,show η*(2*(magnitude g:ℚ)+1)*η.den=(η*η.den)*(2*magnitude g+1) by ring,
      show η*((2*(magnitude g:ℚ)+1)*η.den)=(η*η.den)*(2*magnitude g+1) by ring]
  have ht' : 2*(magnitude g:ℚ)+1 ≤ (width g η:ℚ) := by
    simpa [width] using mul_le_mul_of_nonneg_left ge top
  refine ⟨dpos,one_div_pos.mpr dq,?_,?_,?_⟩
  · intro j
    rw [scale,mul_one_div,div_lt_iff₀ dq,one_mul]
    linarith [gain j]
  · intro i j
    exact (div_le_iff₀ dq).mpr (by linarith [slope i j])
  · intro j
    rw [scale,mul_one_div,div_le_iff₀ dq]
    linarith [gain j]
end Extraction
end

-- TrialAlternative
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Kintali.QuotaSweep BigOperators
open Arxiv.«2610.08796»
def fallback (g : GameInput) (hm : 0<g.numTargets) : Fin g.numTypes → Fin g.numTargets :=
  letI : Nonempty (Fin g.numTargets) := ⟨⟨0,hm⟩⟩
  outsideTarget (model g)
def Alternative (g : GameInput) (η : ℚ) (G : ℕ) (W : List (ℕ × ℕ × ℕ)) (Q : Selection)
    (x : List ℚ) (B : List (List (ℕ × ℕ))) :=
  Success g η x ∨
  ((∀ i < g.numTypes, ∀ j < g.numTargets, let v := cell B i j
      v.1 ≤ v.2 ∧ v.2 ≤ G ∧ ∀ z ∈ row Q i j, ¬(v.1 ≤ z ∧ z < v.2)) ∧
   ∃ w ∈ W, let v := cell B w.1 w.2.1
            v.1 ≤ w.2.2 ∧ w.2.2 < v.2)
theorem interior_trial (g : GameInput) (η : ℚ) (valid : g.Valid) (tol : 0<η)
    (interior : ¬(model g).DirectCase) :
    let G := width g η
    let σ := scale g η
    let red := fallback g valid.1
    1 ≤ G ∧ ∃ W : List (ℕ × ℕ × ℕ), W.length ≤ g.numTypes + g.numTargets ∧
      (∀ w ∈ W, w.1 < g.numTypes ∧ w.2.1 < g.numTargets ∧ w.2.2 < G) ∧
      ∀ Q t X, Stable (G:=G) (model g) Fin.val Fin.val red (selected Q) σ t X →
        (∑ j, (holdings X).physical (model g) σ j)=g.1 →
        ∀ v : View (model g) red X, Alternative g η G W Q
          (List.ofFn ((holdings X).physical (model g) σ)) (table v) := by
  let G := width g η
  let σ := scale g η
  let red := fallback g valid.1
  obtain ⟨grid,hs,hSmall,hSlope,hGain⟩ := grid_parameters g valid tol
  have hValid := model_valid valid
  obtain ⟨p,Y,pos,full,budget⟩ := reference_exists (model g) grid σ hs hSmall red hValid interior
  have outsideMin (i : Fin g.numTypes) (j : Fin g.numTargets) :
      Holdings.outsideCost (model g) red i ≤ (model g).cost i j (Holdings.endpoint (model g) j) := by
    let _ : Nonempty (Fin g.numTargets) := ⟨⟨0,valid.1⟩⟩
    exact outsideTarget_min _ _ _
  obtain ⟨W,size,ranges,trial⟩ := fixed_sparse_witness full grid hs pos tol.le valid outsideMin budget
    (fun i j _ => hSlope i j) hGain
  refine ⟨grid, W,size,ranges,?_⟩
  intro Q t X stable contact v
  rcases trial (selected Q) t X stable contact with success|omitted
  · exact Or.inl success
  · right
    constructor
    · intro i hi j hj
      have eqn := cell_table v (⟨i,hi⟩ : Fin g.numTypes) (⟨j,hj⟩ : Fin g.numTargets)
      change cell (table v) i j = _ at eqn
      dsimp only
      rw [eqn]
      exact avoids_selection v grid hValid.slope_nonneg stable _ _
    · obtain ⟨i,j,z,mem,eligible,_,blocker⟩ := omitted
      have below := (ranges _ mem).2.2
      let idx : Fin G := ⟨z.val,below⟩
      have same : idx.castSucc = z := Fin.ext rfl
      have inside := ((bounds_spec v grid hValid.slope_nonneg i j).2.2 idx).mpr (by rwa [same, and_iff_right eligible])
      exact ⟨(i.val,j.val,z.val),mem,by simpa only [cell_table] using inside⟩
end Extraction
end

-- DirectTrial
section
namespace Extraction
open Kintali Arxiv.«2610.08796» BigOperators
theorem success_of_equilibrium {g : GameInput} (valid : g.Valid) {η : ℚ} (tol : 0≤η)
    {x : Fin g.numTargets → ℚ} {a : Fin g.numTypes → Fin g.numTargets → ℚ}
    (eqm : (model g).IsBayesNash x a) : Success g η (List.ofFn x) := by
  let joint i j := (model g).prior i * a i j
  let p := (model g).pressure joint
  let openPress := insert 0 ((Finset.univ.filter (fun j => x j < 1)).image p)
  let lam := openPress.max' (Finset.insert_nonempty ..)
  have h := model_valid valid
  have nn (i j) : 0≤joint i j := mul_nonneg (h.prior_nonneg i) ((eqm.distribution i).2 j)
  have pn (j) : 0≤p j := mul_nonneg (Finset.sum_nonneg (fun i _ => nn i j)) (h.gain_nonneg j)
  have lp (j) (hx : 0<x j) : lam ≤ p j := by
    apply Finset.max'_le
    intro v mem
    rcases Finset.mem_insert.mp mem with rfl|mem
    · exact pn j
    · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp mem
      exact eqm.defender j l hx (Finset.mem_filter.mp hl).2
  refine ⟨joint,lam,?_⟩
  simp only [List.length_ofFn,List.getElem?_ofFn,Fin.is_lt,dif_pos,Option.getD_some]
  refine ⟨True.intro,eqm.coverage_sum,eqm.coverage_bounds,Finset.le_max' _ _ (Finset.mem_insert_self ..),
    fun i => ⟨?_,nn i⟩,?_,?_⟩
  · change (∑ j, (model g).prior i * a i j) = g.prior i
    rw [← Finset.mul_sum,(eqm.distribution i).1,mul_one]
    rfl
  · intro i j l positive
    have ha : 0<a i j := pos_of_mul_pos_right positive (h.prior_nonneg i)
    have best := eqm.attacker i j l ha
    rw [cost_payoff,cost_payoff] at best
    linarith only [best,tol]
  · intro j
    change (0<x j → lam ≤ p j + η) ∧ (x j<1 → p j ≤ lam+η)
    refine ⟨fun hx => (lp j hx).trans (le_add_of_nonneg_right tol),?_⟩
    intro hx
    have mem : p j ∈ openPress := Finset.mem_insert_of_mem (Finset.mem_image_of_mem p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))
    exact (Finset.le_max' _ _ mem).trans (le_add_of_nonneg_right tol)
theorem direct_trial {g : GameInput} (valid : g.Valid) {η : ℚ} (tol : 0≤η)
    (direct : (model g).DirectCase) :
    Success g η (List.ofFn ((model g).earlyStrategy valid.1).coverage) :=
  success_of_equilibrium valid tol ((model g).earlyStrategy_correct _ valid.2.1
    (model_valid valid).prior_nonneg (model_valid valid).gain_nonneg direct)
end Extraction
end

-- DirectMachine
section
namespace Extraction
open Arxiv.«2610.08796» Kintali
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP idsP getP lenP eqP notP andP)
open BudgetPadding (left)
def active (g : GameInput) (j : ℕ) :=
  let u := g.2.1[j]?.getD (0,0)
  decide (u.1<u.2)
def sites (g : GameInput) := (List.range g.numTargets).filter (active g)
def order (g : GameInput) := sites g ++ (List.range g.numTargets).filter (fun j => !(active g j))
def isDirect (g : GameInput) := decide (g.1=0 ∨ g.1=g.numTargets ∨ (sites g).length ≤ g.1)
def early (g : GameInput) :=
  let ord := order g
  (List.range g.numTargets).map fun j =>
    if (List.range ord.length).any (fun i => decide (i < g.1) && decide (ord[i]?.getD 0 = j)) then (1:ℚ) else 0
theorem active_fin (g : GameInput) (j : Fin g.numTargets) :
    active g j.val = decide (0<(model g).gain j) := by
  simp only [active,List.getElem?_eq_getElem j.isLt,Option.getD_some,model,GameInput.defenderPayoff,sub_pos]
  rfl
private theorem ids_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp
theorem sites_eq (g : GameInput) : sites g = (model g).positiveTargets.map Fin.val := by
  simp only [sites,Game.positiveTargets,ids_eq,List.filter_map]
  congr 2
  funext j
  exact active_fin g j
private theorem order_eq (g : GameInput) : order g = (model g).defenseOrder.map Fin.val := by
  simp only [order,Game.defenseOrder,sites_eq,List.map_append,ids_eq,List.filter_map]
  congr 3
  funext j
  exact congrArg Bool.not (active_fin g j)
theorem isDirect_spec (g : GameInput) : isDirect g=true ↔ (model g).DirectCase := by
  simp only [isDirect,decide_eq_true_eq,sites_eq,List.length_map,Game.DirectCase,model]
theorem early_eq (g : GameInput) (hm : 0<g.numTargets) :
    early g = List.ofFn ((model g).earlyStrategy hm).coverage := by
  apply List.ext_getElem
  · simp [early]
  · intro j hj₁ hj₂
    have hj : j<g.numTargets := by simpa using hj₂
    let site : Fin g.numTargets := ⟨j,hj⟩
    have test : (List.range (order g).length).any (fun i => decide (i < g.1) && decide ((order g)[i]?.getD 0 = j)) = true ↔
        site ∈ (model g).earlyDefense := by
      rw [List.any_eq_true,Game.earlyDefense,List.mem_toFinset,List.mem_take_iff_getElem]
      simp only [List.mem_range,Bool.and_eq_true,decide_eq_true_eq,order_eq,List.length_map]
      constructor
      · rintro ⟨a,ha,hr,hj'⟩
        refine ⟨a,lt_min hr ha,Fin.ext ?_⟩
        simpa [List.getElem?_eq_getElem (l:=((model g).defenseOrder.map Fin.val)) (by simpa using ha)] using hj'
      · rintro ⟨a,ha,he⟩
        have hl := (lt_min_iff.mp ha).2
        refine ⟨a,hl,(lt_min_iff.mp ha).1,?_⟩
        simpa [List.getElem?_eq_getElem (l:=((model g).defenseOrder.map Fin.val)) (by simpa using hl)] using congrArg Fin.val he
    simp only [early,List.getElem_map,List.getElem_range,List.getElem_ofFn,Game.earlyStrategy]
    change (if _ then (1:ℚ) else 0) = (if site ∈ _ then 1 else 0)
    simp only [test]
theorem activeP : IsPolyTime (fun u : GameInput × ℕ => active u.1 u.2) := by
  have q := getP ((0,0):PayoffPair) (fstP (sndP (isPolyTime_fst (α:=GameInput) (β:=ℕ)))) isPolyTime_snd
  exact PivotMachine.ltP (fstP q) (sndP q)
theorem sitesP : IsPolyTime sites :=
  PivotMachine.filterCtx (BudgetPadding.targetIds isPolyTime_id) activeP
theorem orderP : IsPolyTime order :=
  StaticBook.catP sitesP (PivotMachine.filterCtx (BudgetPadding.targetIds isPolyTime_id) (notP activeP))
theorem isDirectP : IsPolyTime isDirect := by
  have r := isPolyTime_fst (α:=ℕ) (β:=List PayoffPair × List (ℚ × List PayoffPair))
  have n := lenP (fstP (isPolyTime_snd (α:=ℕ) (β:=List PayoffPair × List (ℚ × List PayoffPair))))
  have le := combineP (lenP sitesP) r isPolyTime_leNat
  have tests := isPolyTime_ite (eqP r (isPolyTime_const 0)) (isPolyTime_const true)
    (isPolyTime_ite (eqP r n) (isPolyTime_const true) le)
  convert tests using 1
  funext g
  by_cases a : g.1=0 <;> by_cases b : g.1=g.numTargets <;> simp [isDirect,a,b,GameInput.numTargets] at *
theorem earlyP : IsPolyTime early := by
  have o : IsPolyTime (fun p : GameInput × ℕ => order p.1) := left orderP
  have r := BudgetPadding.left (C:=ℕ) (BudgetPadding.left (C:=ℕ) (isPolyTime_fst (α:=ℕ) (β:=List PayoffPair × List (ℚ × List PayoffPair))))
  have lt : IsPolyTime (fun u : (GameInput × ℕ) × ℕ => decide (u.2<u.1.1.1)) := by
    convert notP (combineP r isPolyTime_snd isPolyTime_leNat) using 1
    funext u
    by_cases lt : u.2<u.1.1.1 <;> simp [lt,Nat.not_le_of_lt, Nat.le_of_not_gt] at *
  have matchP := andP lt (eqP (getP 0 (left o) isPolyTime_snd) (sndP isPolyTime_fst))
  have anyP := notP (PinWalk.allP (idsP o) (notP matchP))
  have hit := isPolyTime_ite anyP (isPolyTime_const (1:ℚ)) (isPolyTime_const 0)
  convert isPolyTime_mapCtx (BudgetPadding.targetIds isPolyTime_id) hit using 1
  funext g
  simp only [early,List.any_eq_not_all_not,id_eq,BoundedMachine.get]
  rfl
end Extraction
end

-- ExtractionBridge
section
namespace Extraction
open Arxiv.«2610.08796» Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded
open ComplexityTheory PolyTimeLib BigOperators
open BoundedMachine (fstP sndP)
abbrev In := (GameInput × ℚ) × Selection
abbrev Out := List ℚ × List (List (ℕ × ℕ))
abbrev ExIn := In × (ℚ × List ℚ)
def FlatContact (z : QuotaMarket.Input) (t : ℚ) (a : List ℚ) :=
  let E := QuotaMarket.Edge z
  let b := QuotaMarket.buyer z
  let s := QuotaMarket.site z
  let r := QuotaMarket.rank z
  let f (i : E) := a[i.val]?.getD 0
  let bs u := ∑ i, if b i = u then f i else 0
  let ss v := ∑ i, if s i = v then f i else 0
  0 ≤ t ∧ (∀ i, 0 ≤ f i) ∧ (∀ u, bs u ≤ (QuotaMarket.buys z)[u]?.getD 0) ∧
  (∀ v, ss v ≤ t * (QuotaMarket.rates z)[v]?.getD 0) ∧
  (∑ i, if z.1 ≤ b i then f i else 0) = QuotaMarket.target z ∧
  ∀ i, (bs (b i) = (QuotaMarket.buys z)[b i]?.getD 0 ∧ ∀ j, b j = b i → r i < r j → f j = 0) ∨
       (ss (s i) = t * (QuotaMarket.rates z)[s i]?.getD 0 ∧ ∀ j, s j = s i → i < j → f j = 0)
structure InteriorCompiler (build : In → QuotaMarket.Input) (extract : ExIn → Out) : Prop where
  buildP : IsPolyTime build
  extractP : IsPolyTime extract
  valid : ∀ g η, g.Valid → 0<η → ¬(model g).DirectCase → ∀ Q, QuotaMarket.Valid (build ((g,η),Q))
  decode : ∀ g η (hg : g.Valid), 0<η → ¬(model g).DirectCase → ∀ Q t a,
    FlatContact (build ((g,η),Q)) t a →
    let G := width g η
    let red := fallback g hg.1
    let σ := scale g η
    ∃ (u : ℚ) (X : R (Fin g.numTypes) (Fin g.numTargets) G → ℚ) (v : View (model g) red X),
      Stable (model g) Fin.val Fin.val red (selected Q) σ u X ∧
      (∑ j, (holdings X).physical (model g) σ j)=g.1 ∧
      extract (((g,η),Q),t,a) = (List.ofFn ((holdings X).physical (model g) σ), table v)
def dummy : QuotaMarket.Input := (0,[2],[1],[(0,0,0)],1)
private theorem dummy_valid : QuotaMarket.Valid dummy := by
  refine ⟨?_,?_,?_,?_,by decide,?_⟩
  · simp [dummy,QuotaMarket.buys]
  · simp [dummy,QuotaMarket.rates]
  · intro e; fin_cases e; decide
  · intro i j ne; exact (ne (Subsingleton.elim (α:=Fin 1) i j)).elim
  · change (1:ℚ)< ∑ i : Fin 1, _
    rw [Fin.sum_univ_one]
    decide
def buildBranch (bd : In → QuotaMarket.Input) (s : In) := if isDirect s.1.1 then dummy else bd s
def extractBranch (ex : ExIn → Out) (s : ExIn) := if isDirect s.1.1.1 then (early s.1.1.1,[]) else ex s
theorem board_of_interior_compiler {bd ex} (h : InteriorCompiler bd ex) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H2 := by
  have gP := fstP (isPolyTime_fst (α:=GameInput × ℚ) (β:=Selection))
  have d := isPolyTime_comp gP isDirectP
  refine ⟨fun u => width u.1 u.2,buildBranch bd,extractBranch ex,widthP,
    isPolyTime_ite d (isPolyTime_const dummy) h.buildP,
    isPolyTime_ite (BudgetPadding.left d) (isPolyTime_pair (BudgetPadding.left (isPolyTime_comp gP earlyP)) (isPolyTime_const [])) h.extractP,?_⟩
  intro g η hg hη
  have go (W : List (ℕ × ℕ × ℕ)) (Q : Selection) (hv : QuotaMarket.Valid (buildBranch bd ((g,η),Q)))
      (decode : ∀ t a, FlatContact (buildBranch bd ((g,η),Q)) t a →
        let out := extractBranch ex (((g,η),Q),t,a)
        Alternative g η (width g η) W Q out.1 out.2) :
      let (nR, bu, si, es, T) := buildBranch bd ((g, η), Q)
      let b (i : Fin es.length) := (es.get i).1; let s i := (es.get i).2.1; let r i := (es.get i).2.2
      let bv u := bu[u]?.getD 0; let sv v := si[v]?.getD 0
      (∀ v ∈ bu, 0 < v) ∧ (∀ v ∈ si, 0 < v) ∧ (∀ i, b i < bu.length ∧ s i < si.length) ∧
      (∀ i j, i ≠ j → b i = b j → r i ≠ r j ∧ b i < nR) ∧
      0 < T ∧ T < (∑ i, if nR ≤ b i then bv (b i) else 0) ∧
      ∀ t a, let f (i : Fin es.length) := a[i.val]?.getD 0
      let bs u := ∑ i, if b i = u then f i else 0; let ss v := ∑ i, if s i = v then f i else 0
      0 ≤ t → (∀ i, 0 ≤ f i) → (∀ u, bs u ≤ bv u) → (∀ v, ss v ≤ t * sv v) →
      (∑ i, if nR ≤ b i then f i else 0) = T →
      (∀ i, (bs (b i) = bv (b i) ∧ ∀ j, b j = b i → r i < r j → f j = 0) ∨
        (ss (s i) = t * sv (s i) ∧ ∀ j, s j = s i → i < j → f j = 0)) →
      let (x, B) := extractBranch ex (((g, η), Q), t, a)
      Alternative g η (width g η) W Q x B := by
    exact ⟨hv.buys_pos,hv.sites_pos,hv.indices,hv.prefs,hv.pos,hv.high,
      fun t a ht hn hb hs hm hr => decode t a ⟨ht,hn,hb,hs,hm,hr⟩⟩
  by_cases hd : (model g).DirectCase
  · have yes := (isDirect_spec g).mpr hd
    refine ⟨(grid_parameters g hg hη).1,[],by simp,by simp,?_⟩
    intro Q
    apply go [] Q (by simpa only [buildBranch,yes,if_true] using dummy_valid)
    intro t a _
    left
    simpa only [extractBranch,yes,if_true,early_eq g hg.1] using direct_trial hg hη.le hd
  · have no : isDirect g = false := Bool.eq_false_iff.mpr (fun x => hd ((isDirect_spec g).mp x))
    obtain ⟨grid,W,size,ranges,trial⟩ := interior_trial g η hg hη hd
    refine ⟨grid,W,size,ranges,?_⟩
    intro Q
    apply go W Q (by simpa only [buildBranch,no,Bool.false_eq_true,if_false] using h.valid g η hg hη hd Q)
    intro t a hit
    have ok : FlatContact (bd ((g,η),Q)) t a := by simpa only [buildBranch,no,Bool.false_eq_true,if_false] using hit
    obtain ⟨u,X,v,st,bu,matchOut⟩ := h.decode g η hg hη hd Q t a ok
    simp only [extractBranch,no,Bool.false_eq_true,if_false,matchOut]
    exact trial Q u X st bu v
end Extraction
end

-- EligibleMachine
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Arxiv.«2610.08796»
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP andP)
open BudgetPadding (left)
abbrev PairQuery := (GameInput × ℚ) × (ℕ × ℕ)
def costAt (g : GameInput) (i j : ℕ) (c : ℚ) :=
  let p := BudgetPadding.payAt g i j
  (-p.1) + (p.1 - p.2) * c
def eligibleTest (q : PairQuery) (z : ℕ) :=
  let (g,η) := q.1
  let (i,j) := q.2
  let b := costAt g i j ((z:ℚ) * scale g η)
  active g j && BudgetPadding.each g.numTargets (fun l =>
    decide (b ≤ costAt g i l (if active g l then 1 else 0)))
def eligibleLength (q : PairQuery) := QuoteInterval.search (eligibleTest q) (width q.1.1 q.1.2)
variable {A : Type} [BitstringEncoding A]
private theorem costP {g : A → GameInput} {i j : A → ℕ} {c : A → ℚ}
    (hg : IsPolyTime g) (hi : IsPolyTime i) (hj : IsPolyTime j) (hc : IsPolyTime c) :
    IsPolyTime (fun x => costAt (g x) (i x) (j x) (c x)) := by
  have p := getP ((0,0):PayoffPair) (sndP (getP ((0,[]):ℚ × List PayoffPair) (sndP (sndP hg)) hi)) hj
  have neg := isPolyTime_comp (fstP p) isPolyTime_negRat
  have diff := combineP (fstP p) (sndP p) isPolyTime_subRat
  exact combineP neg (PinWalk.mulP diff hc) isPolyTime_addRat
theorem eligibleTestP : IsPolyTime (fun u : PairQuery × ℕ => eligibleTest u.1 u.2) := by
  have q := isPolyTime_fst (α:=PairQuery) (β:=ℕ)
  have g := fstP (fstP q)
  have i := fstP (sndP q)
  have j := sndP (sndP q)
  have quote := PinWalk.mulP (isPolyTime_comp isPolyTime_snd isPolyTime_natToRat) (isPolyTime_comp (fstP q) scaleP)
  have test {D : Type} [BitstringEncoding D] {g : D → GameInput} {j : D → ℕ}
      (a : IsPolyTime g) (b : IsPolyTime j) := combineP a b activeP
  have c := costP g i j quote
  have e := isPolyTime_ite (test (left g) isPolyTime_snd) (isPolyTime_const (1:ℚ)) (isPolyTime_const 0)
  exact andP (test g j) (BudgetPadding.eachP (BudgetPadding.targetIds g)
    (PinWalk.ratLeP (left c) (costP (left g) (left i) isPolyTime_snd e)))
theorem eligibleLengthP : IsPolyTime eligibleLength :=
  QuoteInterval.searchP eligibleTestP (isPolyTime_comp isPolyTime_fst widthP)
private theorem cost_spec (g : GameInput) (i : Fin g.numTypes) (j : Fin g.numTargets) (c : ℚ) :
    costAt g i.val j.val c = (model g).cost i j c := by
  simp only [costAt,BudgetPadding.pay_eq]
  rfl
theorem eligible_quote_spec (g : GameInput) (η : ℚ) (hg : g.Valid) (i : Fin g.numTypes) (j : Fin g.numTargets)
    (z : Quote (width g η)) :
    eligibleTest ((g,η),i.val,j.val) z.val=true ↔
      Holdings.Eligible (model g) (fallback g hg.1) i j z := by
  let red := fallback g hg.1
  have best (l : Fin g.numTargets) :
      Holdings.outsideCost (model g) red i ≤ (model g).cost i l (Holdings.endpoint (model g) l) := by
    let _ : Nonempty (Fin g.numTargets) := ⟨⟨0,hg.1⟩⟩
    exact outsideTarget_min _ _ _
  simp only [eligibleTest,Bool.and_eq_true,active_fin,decide_eq_true_eq,BudgetPadding.each_iff,cost_spec]
  have price_eq : (z.val:ℚ)*scale g η = price z := by simp [scale,price,div_eq_mul_inv]
  rw [price_eq]
  refine and_congr_right fun _ => ⟨fun all => ?_,fun h l => ?_⟩
  · simpa only [active_fin,decide_eq_true_eq,Holdings.endpoint,Holdings.outsideCost,Holdings.quoteCost] using all (fallback g hg.1 i)
  · exact h.trans (best l)
theorem eligible_spec (g : GameInput) (η : ℚ) (hg : g.Valid) (i : Fin g.numTypes) (j : Fin g.numTargets)
    (z : Fin (width g η)) :
    eligibleTest ((g,η),i.val,j.val) z.val=true ↔
      Holdings.Eligible (model g) (fallback g hg.1) i j z.castSucc := eligible_quote_spec g η hg i j z.castSucc
theorem eligibleLength_eq (g : GameInput) (η : ℚ) (hg : g.Valid) (pos : 0<η)
    (i : Fin g.numTypes) (j : Fin g.numTargets) :
    eligibleLength ((g,η),i.val,j.val) = eligibleCount (model g) (fallback g hg.1) (width g η) i j := by
  let G := width g η
  let q : PairQuery := ((g,η),i.val,j.val)
  let n := eligibleCount (model g) (fallback g hg.1) G i j
  have le : n ≤ G := eligibleCount_le ..
  have test (z) (hz : z < G) : eligibleTest q z=true ↔ z<n :=
    (eligible_spec g η hg i j ⟨z,hz⟩).trans (eligible_iff_lt_count _ _ (grid_parameters g hg pos).1 _ _ ((model_valid hg).slope_nonneg i j) ⟨z,hz⟩)
  obtain ⟨ub,cut⟩ := QuoteInterval.search_spec (eligibleTest q) G (by
    intro a b ab hb hit
    exact (test a (ab.trans_lt hb)).mpr (ab.trans_lt ((test b hb).mp hit)))
  change QuoteInterval.search (eligibleTest q) G = n
  apply le_antisymm
  · by_contra! h
    have hn := (test n (h.trans_le ub)).mp ((cut n (h.trans_le ub)).mpr h)
    omega
  · by_contra! h
    have hs := (cut _ (h.trans_le le)).mp ((test _ (h.trans_le le)).mpr h)
    omega
end Extraction
end

-- RetainedQuotes
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Arxiv.«2610.08796»
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP getP idsP eqP notP)
open BudgetPadding (left)
def insertNew (xs : List ℕ) (z : ℕ) := if xs.any (fun w => decide (w=z)) then xs else z::xs
def unique (xs : List ℕ) := xs.foldl insertNew []
private theorem unique_aux (xs acc : List ℕ) (ok : acc.Nodup) :
    (xs.foldl insertNew acc).Nodup ∧ ∀ z, z ∈ xs.foldl insertNew acc ↔ z ∈ acc ∨ z ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [ok]
  | cons a xs ih =>
    rw [List.foldl_cons]
    by_cases mem : a ∈ acc
    · simp [insertNew,List.any_eq_true,mem]
      obtain ⟨n,iff⟩ := ih acc ok
      exact ⟨n,fun z => by rw [iff]; by_cases same : z=a <;> simp_all⟩
    · simp [insertNew,List.any_eq_true,mem]
      obtain ⟨n,iff⟩ := ih (a::acc) (List.nodup_cons.mpr ⟨mem,ok⟩)
      exact ⟨n,fun z => by simp only [iff,List.mem_cons]; tauto⟩
private theorem unique_bits (xs acc : List ℕ) :
    PinWalk.bits (xs.foldl insertNew acc) ≤ PinWalk.bits xs+PinWalk.bits acc := by
  induction xs generalizing acc with
  | nil => simp [PinWalk.bits,bitEncode_nil]
  | cons a xs ih =>
    have h := ih (insertNew acc a)
    rw [List.foldl_cons]
    apply h.trans
    unfold insertNew PinWalk.bits
    split <;> simp only [bitEncode_cons,List.length_append,length_delimit] <;> omega
theorem uniqueP : IsPolyTime unique := by
  let step (u : (Bool × List ℕ) × ℕ) := insertNew u.1.2 u.2
  have xs := sndP (isPolyTime_fst (α:=Bool × List ℕ) (β:=ℕ))
  have z := isPolyTime_snd (α:=Bool × List ℕ) (β:=ℕ)
  have anyP := notP (PinWalk.allP xs (notP (eqP isPolyTime_snd (left z))))
  have prepend := StaticBook.catP (isPolyTime_comp z isPolyTime_singleton) xs
  have sc : IsPolyTime step := by
    convert isPolyTime_ite anyP xs prepend using 1
    funext u
    simp only [step,insertNew,List.any_eq_not_all_not,List.singleton_append]
  have fold := isPolyTime_foldlCtx (isPolyTime_const ([] : List ℕ)) sc Polynomial.X (by
    intro _ done rem
    have h := unique_bits done []
    change PinWalk.bits (done.foldl insertNew []) ≤ _
    simp only [Polynomial.eval_X]
    change _ ≤ PinWalk.bits (_,done++rem)
    simp only [PinWalk.pair_bits]
    simp only [PinWalk.bits,bitEncode_nil,List.length_nil,Nat.add_zero] at h
    unfold PinWalk.bits
    rw [bitEncode_append,List.length_append]
    omega)
  exact isPolyTime_comp (g:=fun p : Bool × List ℕ => p.2.foldl insertNew []) (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) fold
abbrev RealInput := PairQuery × Selection
def pairQuotes (u : RealInput) :=
  let q := u.1
  let G := width q.1.1 q.1.2
  let zs := unique ((row u.2 q.2.1 q.2.2).filter fun z => decide (z < eligibleLength q))
  if eligibleTest q G then G::zs else zs
theorem pairQuotesP : IsPolyTime pairQuotes := by
  have q := isPolyTime_fst (α:=PairQuery) (β:=Selection)
  have G := isPolyTime_comp (fstP q) widthP
  have sel := getP ([]:List ℕ) (getP ([]:List (List ℕ)) isPolyTime_snd (fstP (sndP q))) (sndP (sndP q))
  have lt := notP (combineP (left (isPolyTime_comp q eligibleLengthP)) isPolyTime_snd isPolyTime_leNat)
  have kept := isPolyTime_comp (PivotMachine.filterCtx sel lt) uniqueP
  have capTest := combineP q G eligibleTestP
  convert isPolyTime_ite capTest (StaticBook.catP (isPolyTime_comp G isPolyTime_singleton) kept) kept using 1
  funext u
  simp [pairQuotes,row,BoundedMachine.get,← decide_not,not_le]
theorem pairQuotes_spec (g : GameInput) (η : ℚ) (hg : g.Valid) (pos : 0<η) (Q : Selection)
    (i : Fin g.numTypes) (j : Fin g.numTargets) :
    let G := width g η
    let qs := pairQuotes (((g,η),i.val,j.val),Q)
    qs.Nodup ∧ (∀ n ∈ qs, n ≤ G) ∧ ∀ z : Quote G, z.val ∈ qs ↔
      realBid i j z ∈ (book (model g) Fin.val Fin.val (fallback g hg.1) (selected Q)).retained := by
  let G := width g η
  let q : PairQuery := ((g,η),i.val,j.val)
  let zs := unique ((row Q i.val j.val).filter fun z => decide (z < eligibleLength q))
  have hz := unique_aux ((row Q i.val j.val).filter fun z => decide (z < eligibleLength q)) [] (by simp)
  have mem (x : ℕ) : x ∈ zs ↔ x ∈ row Q i.val j.val ∧ x < eligibleLength q := by
    simpa [zs,unique] using hz.2 x
  have nle : eligibleLength q ≤ G := (eligibleLength_eq g η hg pos i j).trans_le (eligibleCount_le ..)
  have absent : G ∉ zs := fun hm => (not_lt_of_ge nle) ((mem G).mp hm).2
  have capEq := eligible_quote_spec g η hg i j (cap G)
  change eligibleTest q G=true ↔ _ at capEq
  have contains (x : ℕ) : x ∈ pairQuotes (q,Q) ↔ (x=G ∧ eligibleTest q G=true) ∨ x∈zs := by
    cases eqn : eligibleTest q G <;> simp [pairQuotes,zs,q,G] at eqn ⊢ <;> simp [eqn]
  have nodup : (pairQuotes (q,Q)).Nodup := by
    change (if eligibleTest q G then G::zs else zs).Nodup
    split
    · exact List.nodup_cons.mpr ⟨absent,hz.1⟩
    · exact hz.1
  refine ⟨nodup,?_,?_⟩
  · intro x hx
    rcases (contains x).mp hx with ⟨rfl,_⟩|hm
    · rfl
    · exact ((mem x).mp hm).2.le.trans nle
  · intro z
    rw [contains,retained_real]
    by_cases eqn : z = cap G
    · subst z
      change (G=G ∧ eligibleTest q G=true ∨ G∈zs) ↔ _ ∧ (cap G=cap G ∨ _)
      simpa only [absent,or_false,true_and,eq_self,true_or,and_true] using capEq
    · have diff : z.val ≠ G := fun e => eqn (Fin.ext e)
      have lt : z.val < G := by have := z.isLt; omega
      let z' : Fin G := ⟨z.val,lt⟩
      have eq : z'.castSucc=z := Fin.ext rfl
      have hit := eligible_iff_lt_count (model g) (fallback g hg.1) (grid_parameters g hg pos).1 i j ((model_valid hg).slope_nonneg i j) z'
      rw [eq,← eligibleLength_eq g η hg pos i j] at hit
      change (_ ∧ _ ∨ _) ↔ _ ∧ (z=cap G ∨ _)
      simp only [diff,false_and,false_or,eqn,selected,decide_eq_true_eq,mem]
      exact and_comm.trans (and_congr_left fun _ => hit.symm)
end Extraction
end

-- RealBook
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Arxiv.«2610.08796»
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP)
open BudgetPadding (left)
def tagged {T : Type} (n : ℕ) (f : ℕ → List T) : List (ℕ×T) :=
  (List.range n).flatMap fun i => (f i).map fun a => (i,a)
private theorem mem_tagged {T : Type} {n : ℕ} {f : ℕ → List T} {i : ℕ} {a : T} :
    (i,a) ∈ tagged n f ↔ i<n ∧ a∈f i := by simp [tagged]
private theorem tagged_nodup {T : Type} {n : ℕ} {f : ℕ → List T}
    (h : ∀ i<n, (f i).Nodup) : (tagged n f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a mem => (h a (List.mem_range.mp mem)).map (fun _ _ eq => congrArg Prod.snd eq),?_⟩
  apply (List.nodup_range (n:=n)).imp
  intro i j ne w hi hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,_,eq⟩ := List.mem_map.mp hj
  exact ne (congrArg Prod.fst eq).symm
private theorem taggedP {A T : Type} [BitstringEncoding A] [BitstringEncoding T] {n : A → ℕ}
    {f : A × ℕ → List T} (hn : IsPolyTime (fun x => List.range (n x))) (hf : IsPolyTime f) :
    IsPolyTime (fun x => tagged (n x) (fun i => f (x,i))) :=
  isPolyTime_flatMapCtx hn (isPolyTime_mapCtx hf (isPolyTime_pair (sndP isPolyTime_fst) isPolyTime_snd))
def realBook (s : In) := tagged s.1.1.numTypes (fun i => tagged s.1.1.numTargets
  (fun j => pairQuotes ((s.1,i,j),s.2)))
theorem realBookP : IsPolyTime realBook := by
  have sg := isPolyTime_fst (α:=GameInput × ℚ) (β:=Selection)
  have loc := isPolyTime_fst (α:=In × ℕ) (β:=ℕ)
  have arg := isPolyTime_pair (isPolyTime_pair (fstP (fstP loc)) (isPolyTime_pair (sndP loc) isPolyTime_snd)) (sndP (fstP loc))
  exact taggedP (BudgetPadding.typeIds (fstP sg))
    (taggedP (BudgetPadding.targetIds (left (fstP sg))) (isPolyTime_comp arg pairQuotesP))
theorem realBook_spec (g : GameInput) (η : ℚ) (valid : g.Valid) (pos : 0<η) (Q : Selection) :
    let edges := realBook ((g,η),Q)
    let G := width g η
    edges.Nodup ∧ (∀ w ∈ edges, w.1<g.numTypes ∧ w.2.1<g.numTargets ∧ w.2.2 ≤ G) ∧
      ∀ (i : Fin g.numTypes) (j : Fin g.numTargets) (z : Quote G),
        (i.val,j.val,z.val) ∈ edges ↔ realBid i j z ∈ (book (model g) Fin.val Fin.val (fallback g valid.1) (selected Q)).retained := by
  have spec := pairQuotes_spec g η valid pos Q
  refine ⟨tagged_nodup (fun i hi => tagged_nodup (fun j hj => (spec ⟨i,hi⟩ ⟨j,hj⟩).1)),?_,?_⟩
  · rintro ⟨i,j,z⟩ mem
    obtain ⟨hi,mem⟩ := mem_tagged.mp mem
    obtain ⟨hj,mem⟩ := mem_tagged.mp mem
    exact ⟨hi,hj,(spec ⟨i,hi⟩ ⟨j,hj⟩).2.1 z mem⟩
  · intro i j z
    simp only [realBook,mem_tagged,Fin.is_lt,true_and]
    exact (spec i j).2.2 z
end Extraction
end

-- Kintali.ExactRecovery.Sparse
section
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Sparse
structure Layout (I J : Type*) (G : ℕ) (A H : Type*) where
  real : A ↪ (I × (J × Quote G))
  representative : H ↪ (J × Fin G)
  size : H → ℕ
variable {I J A H : Type*} {G : ℕ}
abbrev B (I H : Type*) := I ⊕ H
abbrev E (A H : Type*) := A ⊕ H
abbrev V (I J H : Type*) := Vertex (B I H) J
abbrev R (I J A H : Type*) := Record (B I H) J (E A H)
namespace Layout
variable (L : Layout I J G A H)
def embedBuyer : B I H ↪ Expanded.Buyer I J G := (Function.Embedding.refl I).sumMap L.representative
def embedBid : E A H ↪ Expanded.Bid I J G := L.real.sumMap L.representative
def embedVertex : V I J H ↪ Expanded.V I J G :=
  L.embedBuyer.sumMap (Function.Embedding.refl J)
def embedRecord : R I J A H ↪ Expanded.R I J G := L.embedBid.sumMap L.embedVertex
def buyer : E A H → B I H
  | .inl a => .inl (L.real a).1
  | .inr h => .inr h
def site : E A H → J
  | .inl a => (L.real a).2.1
  | .inr h => (L.representative h).1
variable [DecidableEq I] [DecidableEq J] [DecidableEq H]
def ends : R I J A H → Finset (V I J H)
  | .inl e => {.inl (L.buyer e), .inr (L.site e)}
  | .inr v => {v}
theorem ends_embed (r : R I J A H) :
    Expanded.ends (L.embedRecord r) = (L.ends r).map L.embedVertex := by
  rcases r with (a | h) | v
  · change {Sum.inl (Expanded.buyer (.inl (L.real a))), Sum.inr (Expanded.site (.inl (L.real a)))} =
      ({.inl (.inl (L.real a).1), .inr (L.real a).2.1} : Finset (V I J H)).map L.embedVertex
    simp [Expanded.buyer, Expanded.site, embedVertex, embedBuyer]
  · change {Sum.inl (Expanded.buyer (.inr (L.representative h))), Sum.inr (Expanded.site (.inr (L.representative h)))} =
      ({.inl (.inr h), .inr (L.representative h).1} : Finset (V I J H)).map L.embedVertex
    simp [Expanded.buyer, Expanded.site, embedVertex, embedBuyer]
  · change {L.embedVertex v} = ({v} : Finset _).map L.embedVertex
    simp
end Layout
variable [Fintype I] [Fintype J] [Fintype A] [Fintype H]
variable [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq H]
variable [Encodable I] [Encodable J]
def rank (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H) (v : V I J H)
    (r : R I J A H) : ℕ :=
  Expanded.ordinalRank (fun f => Expanded.key g bi si (L.embedVertex v) (L.embedRecord f)) r
omit [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq H] in
theorem rank_lt_iff (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H)
    (v : V I J H) (r s : R I J A H) :
    rank g bi si L v r < rank g bi si L v s ↔
      Expanded.rank g bi si (L.embedVertex v) (L.embedRecord r) <
        Expanded.rank g bi si (L.embedVertex v) (L.embedRecord s) := by
  rw [rank, rank, Expanded.ordinalRank_lt_iff, Expanded.rank_lt_iff_key]
def market (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H) :
    Market (V I J H) (R I J A H) where
  ends := L.ends
  rank := rank g bi si L
  degree := by rintro (e | v) <;> simp [Layout.ends]
  rank_injective := by
    intro v e f _ _ equal
    apply L.embedRecord.injective
    apply Expanded.key_injective g bi si (L.embedVertex v)
    apply le_antisymm <;> apply le_of_not_gt <;> intro wrong
    · exact equal.not_gt (Expanded.ordinalRank_strict
        (fun r => Expanded.key g bi si (L.embedVertex v) (L.embedRecord r)) wrong)
    · exact equal.symm.not_gt (Expanded.ordinalRank_strict
        (fun r => Expanded.key g bi si (L.embedVertex v) (L.embedRecord r)) wrong)
  slack_last := by
    rintro (e | w) he v hv f hf hne
    · simp [Layout.ends] at he
    · have same : v = w := Finset.mem_singleton.mp hv
      subst v
      rcases f with e | u
      · exact (rank_lt_iff g bi si L w (.inl e) (.inr w)).mpr (Expanded.ordinary_before_slack ..)
      · exact (hne (congrArg Sum.inr (Finset.mem_singleton.mp hf).symm)).elim
variable [Encodable A] [Encodable H]
/-- All listed real bids are retained. A private group is retained precisely
at an active site. The layout's real embedding is supplied by the selected
eligible quotes and caps. -/
def book (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H) :
    Book (B I H) J (E A H) := by
  letI : LinearOrder (R I J A H) := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact
    { market := market g bi si L
      buyer := L.buyer
      site := L.site
      ends_bid := fun _ => rfl
      ends_outside := fun _ => rfl
      ends_vacancy := fun _ => rfl
      records := Finset.univ.sort
      complete := fun _ => by simp
      retained := Finset.univ.filter fun e => Sum.elim (fun _ => true)
        (fun h => decide (0 < g.gain (L.representative h).1)) e = true }
theorem real_retained (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H)
    (a : A) : Sum.inl a ∈ (book g bi si L).retained := by simp [book]
theorem group_retained (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H)
    (h : H) : Sum.inr h ∈ (book g bi si L).retained ↔ 0 < g.gain (L.representative h).1 := by
  simp [book]
def mass (g : Game I J) (σ : ℚ) (L : Layout I J G A H) : B I H → ℚ
  | .inl i => g.prior i
  | .inr h => if 0 < g.gain (L.representative h).1 then (L.size h : ℚ) * (σ / G) else 0
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.Restriction
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Restriction
variable {V A R : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq R] [Fintype A]
def extend (i : A ↪ R) (x : A → ℚ) (r : R) : ℚ :=
  ∑ a, if i a = r then x a else 0
@[simp] theorem extend_image (i : A ↪ R) (x : A → ℚ) (a : A) :
    extend i x (i a) = x a := by
  simp [extend, i.injective.eq_iff]
omit [DecidableEq A] in
theorem extend_zero {i : A ↪ R} (x : A → ℚ) {r : R} (h : ∀ a, i a ≠ r) :
    extend i x r = 0 := by simp [extend, h]
theorem positive_image {i : A ↪ R} {x : A → ℚ} {r : R} (h : 0 < extend i x r) :
    ∃ a, i a = r ∧ 0 < x a := by
  by_cases hm : ∃ a, i a = r
  · obtain ⟨a, rfl⟩ := hm
    exact ⟨a, rfl, by simpa using h⟩
  · have hz := extend_zero x (fun a ha => hm ⟨a, ha⟩)
    simp [hz] at h
/-- Lift a stable restricted allocation into the same restriction expressed
inside the larger grid. This conclusion concerns the retained image bids. -/
theorem stable_extend [Fintype R] {small : Market V A} {big : Market V R}
    (i : A ↪ R) (ends : ∀ a, big.ends (i a) = small.ends a)
    (rank : ∀ v a b, v ∈ small.ends a → v ∈ small.ends b →
      big.rank v (i a) < big.rank v (i b) → small.rank v a < small.rank v b)
    {retained : Finset A} {q : V → ℚ} {x : A → ℚ} (hx : small.StableOn retained q x) :
    big.StableOn (retained.map i) q (extend i x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    exact Finset.sum_nonneg fun _ _ => by split; exact hx.nonneg _; exact le_rfl
  · intro v
    unfold extend
    rw [Book.sum_assign]
    simpa only [ends] using hx.balance v
  · intro r hcard hpos
    obtain ⟨a, rfl, ha⟩ := positive_image hpos
    exact Finset.mem_map.mpr ⟨a, hx.support a (by simpa only [ends] using hcard) ha, rfl⟩
  · intro r hr hblock
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hr
    apply hx.stable a ha
    refine ⟨by simpa only [ends] using hblock.1, ?_⟩
    intro v hv
    obtain ⟨s, hs, hlt, hp⟩ := hblock.2 v (by simpa only [ends] using hv)
    obtain ⟨b, rfl, hb⟩ := positive_image hp
    rw [ends] at hs
    exact ⟨b, hs, rank v a b hv hs hlt, hb⟩
end Kintali.QuotaSweep.Restriction
end

-- Kintali.ExactRecovery.SparseExtension
section
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Sparse
variable {I J A H : Type*} {G : ℕ}
def Layout.elementary (L : Layout I J G A H) : Layout I J G A (J × Fin G) where
  real := L.real
  representative := Function.Embedding.refl _
  size := fun _ => 1
@[simp] theorem Layout.elementary_vertex (L : Layout I J G A H) (v : Expanded.V I J G) :
    L.elementary.embedVertex v = v := by
  rcases v with (i | f) | j <;> rfl
variable [Fintype I] [Fintype J] [Fintype A] [DecidableEq I] [DecidableEq J] [DecidableEq A]
variable [Encodable I] [Encodable J] [Encodable A]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {redirect : I → J}
variable {optional : I → J → Quote G → Bool} {L : Layout I J G A H}
/-- The sparse real index contains exactly the retained grid quotes. -/
def ListsReal (L : Layout I J G A H) (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (redirect : I → J) (optional : I → J → Quote G → Bool) : Prop :=
  ∀ d : I × (J × Quote G), (∃ a, L.real a = d) ↔
    Sum.inl d ∈ (Expanded.book g bi si redirect optional).retained
theorem elementary_retained_image (listed : ListsReal L g bi si redirect optional) :
    ((book g bi si L.elementary).retainedRecords.map L.elementary.embedRecord) =
      Expanded.retained g bi si redirect optional := by
  let S := book g bi si L.elementary
  let K := Expanded.book g bi si redirect optional
  ext r
  constructor
  · rintro member
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hs
    apply K.mem_retainedRecords.mpr
    rcases b with a | ⟨j,k⟩
    · exact (listed (L.real a)).mp ⟨a,rfl⟩
    · exact (Expanded.retained_private ..).mpr ((group_retained ..).mp hb)
  · rintro member
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp member
    rcases b with d | ⟨j,k⟩
    · obtain ⟨a,rfl⟩ := (listed d).mpr hb
      exact Finset.mem_map.mpr ⟨bid (.inl a), S.mem_retainedRecords.mpr (real_retained ..), rfl⟩
    · exact Finset.mem_map.mpr ⟨bid (.inr (j,k)), S.mem_retainedRecords.mpr
        ((group_retained ..).mpr ((Expanded.retained_private ..).mp hb)), rfl⟩
theorem elementary_stable_extend (listed : ListsReal L g bi si redirect optional)
    {q : Expanded.V I J G → ℚ} {x : R I J A (J × Fin G) → ℚ}
    (stable : (book g bi si L.elementary).market.StableOn (book g bi si L.elementary).retainedRecords q x) :
    (Expanded.market g bi si).StableOn (Expanded.retained g bi si redirect optional) q
      (Restriction.extend L.elementary.embedRecord x) := by
  rw [← elementary_retained_image listed]
  apply Restriction.stable_extend L.elementary.embedRecord _ _ stable
  · intro a
    rw [show (Expanded.market g bi si).ends (L.elementary.embedRecord a) =
      (L.elementary.ends a).map L.elementary.embedVertex from L.elementary.ends_embed a]
    ext v
    simp [Layout.elementary_vertex]
    rfl
  · intro v a b _ _ better
    apply (rank_lt_iff g bi si L.elementary v a b).mpr
    rw [Layout.elementary_vertex]
    exact better
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.GroupFill
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Grouping
def fill (w p : ℚ) (k : ℕ) : ℚ := min ((k+1 : ℕ)*w) p - min ((k : ℚ)*w) p
theorem fill_nonneg {w : ℚ} (hw : 0 ≤ w) (p : ℚ) (k : ℕ) : 0 ≤ fill w p k := by
  apply sub_nonneg.mpr (min_le_min_right _ ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hw
theorem fill_le {w : ℚ} (hw : 0 ≤ w) (p : ℚ) (k : ℕ) : fill w p k ≤ w := by
  simp only [fill, Nat.cast_add, Nat.cast_one, add_mul, one_mul, min_def]
  split_ifs <;> linarith
theorem prior_full {w p : ℚ} {i j : ℕ} (hw : 0 ≤ w) (hij : i < j)
    (hpos : 0 < fill w p j) : fill w p i = w := by
  have hlow : (j : ℚ)*w < p := by
    by_contra! hn
    rw [fill, min_eq_right hn] at hpos
    exact (not_lt_of_ge (min_le_right _ _)) (sub_pos.mp hpos)
  have hnext : ((i+1 : ℕ) : ℚ)*w ≤ (j : ℚ)*w :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hw
  have hprev : (i : ℚ)*w ≤ ((i+1 : ℕ) : ℚ)*w :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hw
  rw [fill, min_eq_left (hnext.trans hlow.le), min_eq_left (hprev.trans (hnext.trans hlow.le))]
  push_cast
  ring
theorem prefix_sum {w p : ℚ} (hp : 0 ≤ p) (n : ℕ) :
    (∑ k ∈ Finset.range n, fill w p k) = min ((n : ℚ)*w) p := by
  induction n with
  | zero => simp [min_eq_left hp]
  | succ n ih => rw [Finset.sum_range_succ, ih, fill]; abel
theorem group_sum {w p : ℚ} {n : ℕ} (hp : 0 ≤ p) (hn : p ≤ (n : ℚ)*w) :
    (∑ k : Fin n, fill w p k.val) = p := by
  rw [Fin.sum_univ_eq_sum_range (fun k => fill w p k), prefix_sum hp, min_eq_right hn]
theorem outside_sum {w p : ℚ} {n : ℕ} (hp : 0 ≤ p) (hn : p ≤ (n : ℚ)*w) :
    (∑ k : Fin n, (w - fill w p k.val)) = (n : ℚ)*w - p := by
  simp [Finset.sum_sub_distrib, group_sum hp hn]
/-- A finite partition with members numbered from highest to lowest
site priority. Empty groups are permitted. -/
structure Partition (F H : Type*) where
  size : H → ℕ
  enumerate : F ≃ (h : H) × Fin (size h)
namespace Partition
variable {F H : Type*} (P : Partition F H)
def group (f : F) : H := (P.enumerate f).1
def index (f : F) : ℕ := (P.enumerate f).2.val
/-- Sum any function on the fine records by grouped buyer and rank. -/
theorem sum_fibers {A : Type*} [AddCommMonoid A] [Fintype F] [Fintype H] (f : F → A) :
    (∑ u, f u) = ∑ h : H, ∑ k : Fin (P.size h), f (P.enumerate.symm ⟨h,k⟩) := by
  calc
    _ = ∑ a : (h : H) × Fin (P.size h), f (P.enumerate.symm a) := (P.enumerate.symm.sum_comp f).symm
    _ = _ := Fintype.sum_sigma _
@[simp] theorem group_symm (h : H) (k : Fin (P.size h)) :
    P.group (P.enumerate.symm ⟨h,k⟩) = h := by simp [group]
@[simp] theorem index_symm (h : H) (k : Fin (P.size h)) :
    P.index (P.enumerate.symm ⟨h,k⟩) = k.val := by unfold index; rw [P.enumerate.apply_symm_apply]
end Partition
end Kintali.QuotaSweep.Grouping
end

-- Kintali.QuotaSweep.GroupLayout
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Grouping
abbrev PrivateBook (I S R F : Type*) [DecidableEq I] [DecidableEq S] [DecidableEq R]
    [DecidableEq F] := Book (I ⊕ F) S (R ⊕ F)
abbrev PrivateRecord (I S R F : Type*) := Record (I ⊕ F) S (R ⊕ F)
namespace Partition
variable {I S R F H : Type*} (P : Partition F H)
def buyer : I ⊕ F → I ⊕ H := Sum.map id P.group
def edge : R ⊕ F → R ⊕ H := Sum.map id P.group
def record : PrivateRecord I S R F → PrivateRecord I S R H :=
  Sum.map P.edge (Sum.map P.buyer id)
def coarseMass (realMass : I → ℚ) (unit : H → ℚ) : I ⊕ H → ℚ :=
  Sum.elim realMass (fun h => (P.size h : ℚ) * unit h)
def fineMass (realMass : I → ℚ) (unit : H → ℚ) : I ⊕ F → ℚ :=
  Sum.elim realMass (fun f => unit (P.group f))
/-- Keep real records and vacancies fixed and fill each private group from
highest rank down; assign each fine buyer the remaining outside balance. -/
def expand (unit : H → ℚ) (x : PrivateRecord I S R H → ℚ) : PrivateRecord I S R F → ℚ
  | .inl (.inl e) => x (bid (.inl e))
  | .inl (.inr f) => fill (unit (P.group f)) (x (bid (.inr (P.group f)))) (P.index f)
  | .inr (.inl (.inl i)) => x (outside (.inl i))
  | .inr (.inl (.inr f)) => unit (P.group f) -
      fill (unit (P.group f)) (x (bid (.inr (P.group f)))) (P.index f)
  | .inr (.inr s) => x (vacancy s)
end Partition
variable {I S R F H : Type*} [DecidableEq I] [DecidableEq S] [DecidableEq R]
variable [DecidableEq F] [DecidableEq H]
variable {P : Partition F H} {C : PrivateBook I S R H} {L : PrivateBook I S R F}
/-- Structural data for splitting private groups while preserving the retained
real bids and every strict comparison between distinct coarse records. -/
structure Refinement (P : Partition F H) (C : PrivateBook I S R H) (L : PrivateBook I S R F) where
  realOwner : R → I
  coarse_real : ∀ e, C.buyer (.inl e) = .inl (realOwner e)
  fine_real : ∀ e, L.buyer (.inl e) = .inl (realOwner e)
  coarse_private : ∀ h, C.buyer (.inr h) = .inr h
  fine_private : ∀ f, L.buyer (.inr f) = .inr f
  sites : ∀ e, L.site e = C.site (P.edge e)
  retained : ∀ e, e ∈ L.retained ↔ P.edge e ∈ C.retained
  buyer_rank : ∀ b e f, Sum.inl b ∈ L.market.ends e → Sum.inl b ∈ L.market.ends f →
    L.market.rank (.inl b) e < L.market.rank (.inl b) f →
    C.market.rank (.inl (P.buyer b)) (P.record e) < C.market.rank (.inl (P.buyer b)) (P.record f)
  site_rank : ∀ s e f, Sum.inr s ∈ L.market.ends e → Sum.inr s ∈ L.market.ends f →
    P.record e ≠ P.record f → L.market.rank (.inr s) e < L.market.rank (.inr s) f →
    C.market.rank (.inr s) (P.record e) < C.market.rank (.inr s) (P.record f)
  internal_rank : ∀ f g, P.group f = P.group g →
    L.market.rank (.inr (L.site (.inr f))) (bid (.inr f)) <
      L.market.rank (.inr (L.site (.inr f))) (bid (.inr g)) → P.index f < P.index g
namespace Refinement
variable (A : Refinement P C L)
include A
theorem owners (e : R ⊕ F) : P.buyer (L.buyer e) = C.buyer (P.edge e) := by
  cases e <;> simp [Partition.buyer, Partition.edge, A.coarse_real, A.fine_real,
    A.coarse_private, A.fine_private]
theorem maps_buyer {b : I ⊕ F} {e : PrivateRecord I S R F} (h : Sum.inl b ∈ L.market.ends e) :
    Sum.inl (P.buyer b) ∈ C.market.ends (P.record e) := by
  rcases e with e | b' | s
  · change Sum.inl (P.buyer b) ∈ C.market.ends (bid (P.edge e))
    exact (C.buyer_mem_bid _ _).mpr
      ((congrArg P.buyer ((L.buyer_mem_bid _ _).mp h)).trans (A.owners e))
  · change Sum.inl b ∈ L.market.ends (outside b') at h
    change Sum.inl (P.buyer b) ∈ C.market.ends (outside (P.buyer b'))
    simp [L.ends_outside] at h
    simp [h, C.ends_outside]
  · change Sum.inl b ∈ L.market.ends (vacancy s) at h
    simp [L.ends_vacancy] at h
theorem maps_site {s : S} {e : PrivateRecord I S R F} (h : Sum.inr s ∈ L.market.ends e) :
    Sum.inr s ∈ C.market.ends (P.record e) := by
  rcases e with e | b | t
  · change Sum.inr s ∈ C.market.ends (bid (P.edge e))
    exact (C.site_mem_bid _ _).mpr (((L.site_mem_bid _ _).mp h).trans (A.sites e))
  · change Sum.inr s ∈ L.market.ends (outside b) at h
    simp [L.ends_outside] at h
  · change Sum.inr s ∈ L.market.ends (vacancy t) at h
    change Sum.inr s ∈ C.market.ends (vacancy t)
    simpa [L.ends_vacancy, C.ends_vacancy] using h
/-- A fine private buyer can accept its unique ordinary bid only by
surrendering positive outside mass. -/
theorem private_accepts {y : PrivateRecord I S R F → ℚ} {f : F}
    (ha : L.market.Accepts y (.inl (.inr f)) (bid (.inr f))) :
    0 < y (outside (.inr f)) := by
  obtain ⟨r, hi, hr, hp⟩ := ha
  rcases r with (e | g) | b | s
  · have h := (L.buyer_mem_bid _ _).mp hi
    simp [A.fine_real] at h
  · have h := (L.buyer_mem_bid _ _).mp hi
    simp [A.fine_private] at h
    subst g
    exact False.elim ((lt_irrefl _) hr)
  · change Sum.inl (Sum.inr f) ∈ L.market.ends (outside b) at hi
    simp [L.ends_outside] at hi
    exact hi.symm ▸ hp
  · change Sum.inl (Sum.inr f) ∈ L.market.ends (vacancy s) at hi
    simp [L.ends_vacancy] at hi
variable [Fintype I] [Fintype S] [Fintype R] [Fintype H]
theorem private_row {x : PrivateRecord I S R H → ℚ} {rate : S → ℚ} {mass : I → ℚ}
    {unit : H → ℚ} {t : ℚ}
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    (h : H) :
    x (bid (.inr h)) + x (outside (.inr h)) = (P.size h : ℚ)*unit h := by
  simpa [Fintype.sum_sum_type, A.coarse_real, A.coarse_private, Partition.coarseMass] using
    C.buyer_balance hx (.inr h)
theorem outside_fiber {x : PrivateRecord I S R H → ℚ} {rate : S → ℚ} {mass : I → ℚ}
    {unit : H → ℚ} {t : ℚ}
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    (h : H) :
    (∑ k : Fin (P.size h), P.expand unit x
      (outside (.inr (P.enumerate.symm ⟨h, k⟩)))) = x (outside (.inr h)) := by
  have hrow := A.private_row hx h
  have hcap : x (bid (.inr h)) ≤ (P.size h : ℚ)*unit h := by linarith [hx.nonneg (outside (.inr h))]
  simp only [Partition.expand, Partition.group_symm, Partition.index_symm]
  rw [outside_sum (hx.nonneg _) hcap]
  linarith
theorem positive_coarse {x : PrivateRecord I S R H → ℚ} {rate : S → ℚ} {mass : I → ℚ}
    {unit : H → ℚ} {t : ℚ} (hw : ∀ h, 0 ≤ unit h)
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    {e : PrivateRecord I S R F} (hp : 0 < P.expand unit x e) : 0 < x (P.record e) := by
  rcases e with (e | f) | (i | f) | s
  · exact hp
  · change 0 < x (bid (.inr (P.group f)))
    by_contra! hz
    have he := le_antisymm hz (hx.nonneg _)
    change 0 < fill _ _ _ at hp
    simp [fill, he, min_eq_right (mul_nonneg (Nat.cast_nonneg _) (hw _))] at hp
  · exact hp
  · let h := P.group f
    change 0 < x (outside (.inr h))
    have hrow := A.private_row hx h
    by_contra! hz
    have hzero := le_antisymm hz (hx.nonneg _)
    have hcap : x (bid (.inr h)) = (P.size h : ℚ)*unit h := by linarith
    have hk : P.index f + 1 ≤ P.size h := (P.enumerate f).2.isLt
    have h₁ := mul_le_mul_of_nonneg_right (show ((P.index f+1 : ℕ) : ℚ) ≤ (P.size h : ℚ)
      by exact_mod_cast hk) (hw h)
    have h₂ := mul_le_mul_of_nonneg_right (show (P.index f : ℚ) ≤ (P.size h : ℚ)
      by exact_mod_cast (Nat.le_of_succ_le hk)) (hw h)
    change 0 < unit h - fill (unit h) (x (bid (.inr h))) (P.index f) at hp
    rw [fill, hcap, min_eq_left h₁, min_eq_left h₂] at hp
    push_cast at hp
    linarith
  · exact hp
end Refinement
end Kintali.QuotaSweep.Grouping
end

-- Kintali.ExactRecovery.Geometry
section
namespace Kintali.ExactRecovery.Sparse
variable {I J A H : Type*} {G : ℕ}
structure Geometry (L : Layout I J G A H) (P : QuotaSweep.Grouping.Partition (J × Fin G) H) : Prop where
  size_eq : ∀ h, P.size h = L.size h
  same_site : ∀ f, (L.representative (P.group f)).1 = f.1
  quote_side : ∀ (a : A) (f : J × Fin G), (L.real a).2.1 = f.1 →
    ((L.real a).2.2.val ≤ f.2.val ↔ (L.real a).2.2.val ≤ (L.representative (P.group f)).2.val)
  group_order : ∀ (f u : J × Fin G), f.1 = u.1 → P.group f ≠ P.group u → f.2.val < u.2.val →
    (L.representative (P.group f)).2.val < (L.representative (P.group u)).2.val
  internal_order : ∀ (f u : J × Fin G), P.group f = P.group u → u.2.val < f.2.val →
    P.index f < P.index u
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.Grouping
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Grouping.Refinement
variable {I S R F H : Type*} [DecidableEq I] [DecidableEq S] [DecidableEq R]
variable [DecidableEq F] [DecidableEq H]
variable {P : Partition F H} {C : PrivateBook I S R H} {L : PrivateBook I S R F}
variable (A : Refinement P C L)
include A
private theorem same_group_impossible {unit : H → ℚ} (hw : ∀ h, 0 ≤ unit h)
    {x : PrivateRecord I S R H → ℚ} {e : R ⊕ F} {r : PrivateRecord I S R F}
    (heq : P.record (bid e) = P.record r)
    (ha : L.market.Accepts (P.expand unit x) (.inl (L.buyer e)) (bid e))
    (hlt : L.market.rank (.inr (L.site e)) (bid e) < L.market.rank (.inr (L.site e)) r)
    (hp : 0 < P.expand unit x r) : False := by
  rcases e with a | f <;> rcases r with (b | g) | v <;>
    simp only [Partition.record, Partition.edge, Sum.map_inl, Sum.map_inr, id_eq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at heq
  · subst b
    exact (lt_irrefl _) hlt
  · have horder := A.internal_rank f g heq hlt
    have hpa := A.private_accepts (by simpa [A.fine_private] using ha)
    change 0 < fill (unit (P.group g)) (x (bid (.inr (P.group g)))) (P.index g) at hp
    change 0 < unit (P.group f) -
      fill (unit (P.group f)) (x (bid (.inr (P.group f)))) (P.index f) at hpa
    rw [heq, prior_full (hw _) horder hp, sub_self] at hpa
    exact (lt_irrefl _) hpa
variable [Fintype I] [Fintype S] [Fintype R] [Fintype H]
variable {rate : S → ℚ} {mass : I → ℚ} {unit : H → ℚ} {t : ℚ}
variable {x : PrivateRecord I S R H → ℚ}
theorem block_projects (hw : ∀ h, 0 ≤ unit h)
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    {e : R ⊕ F} (hb : L.market.Blocks (P.expand unit x) (bid e)) :
    C.market.Blocks x (bid (P.edge e)) := by
  have hbi : Sum.inl (L.buyer e) ∈ L.market.ends (bid e) := by simp
  have hsi : Sum.inr (L.site e) ∈ L.market.ends (bid e) := by simp
  have ha := hb.2 (.inl (L.buyer e)) hbi
  obtain ⟨rb, hincb, hltb, hpb⟩ := ha
  obtain ⟨rs, hincs, hlts, hps⟩ := hb.2 (.inr (L.site e)) hsi
  have hne : P.record (bid e) ≠ P.record rs :=
    fun h => A.same_group_impossible hw h (hb.2 _ hbi) hlts hps
  refine ⟨C.bid_degree _, ?_⟩
  intro v hv
  simp only [C.ends_bid, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · rw [← A.owners]
    exact ⟨P.record rb, A.maps_buyer hincb, A.buyer_rank _ _ _ hbi hincb hltb,
      A.positive_coarse hw hx hpb⟩
  · rw [← A.sites]
    exact ⟨P.record rs, A.maps_site hincs, A.site_rank _ _ _ hsi hincs hne hlts,
      A.positive_coarse hw hx hps⟩
variable [Fintype F]
private theorem fine_buyer_balance
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    (b : I ⊕ F) :
    (∑ r, if Sum.inl b ∈ L.market.ends r then P.expand unit x r else 0) =
      (P.fineMass mass unit) b := by
  cases b with
  | inl i =>
    have h := C.buyer_balance hx (.inl i)
    simpa [Fintype.sum_sum_type, L.ends_bid, L.ends_outside, L.ends_vacancy,
      A.coarse_real, A.coarse_private, A.fine_real, A.fine_private,
      Partition.expand, Partition.coarseMass, Partition.fineMass, eq_comm] using h
  | inr f =>
    simp [Fintype.sum_sum_type, L.ends_bid, L.ends_outside, L.ends_vacancy, A.fine_real,
      A.fine_private, Partition.expand, Partition.fineMass]
private theorem fine_site_balance
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    (s : S) :
    (∑ r, if Sum.inr s ∈ L.market.ends r then P.expand unit x r else 0) = rate s*t := by
  have hg (h : H) : (∑ k : Fin (P.size h), fill (unit h) (x (bid (.inr h))) k.val) =
      x (bid (.inr h)) := by
    apply group_sum (hx.nonneg _)
    have hr := A.private_row hx h
    linarith [hx.nonneg (outside (.inr h))]
  have hpriv : (∑ f : F, if s = C.site (.inr (P.group f)) then
      fill (unit (P.group f)) (x (bid (.inr (P.group f)))) (P.index f) else 0) =
      ∑ h : H, if s = C.site (.inr h) then x (bid (.inr h)) else 0 := by
    rw [P.sum_fibers]
    simp [hg]
  have hcoarse := C.vacancy_balance hx s
  simp [Fintype.sum_sum_type, L.ends_bid, L.ends_outside, L.ends_vacancy, Book.sitePurchases,
    A.sites, Partition.edge, Partition.expand, eq_comm] at hcoarse ⊢
  erw [hpriv]
  exact hcoarse
/-- The expansion conserves individual buyer balances and site quotas, uses
only retained ordinary bids and is stable in the full elementary private
book. Real purchases and vacant masses are definitionally the original ones. -/
theorem stable_expand (hw : ∀ h, 0 ≤ unit h)
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x) :
    L.market.StableOn L.retainedRecords (Book.quota rate (P.fineMass mass unit) t)
      (P.expand unit x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ((r | f) | (i | g) | s)
    · exact hx.nonneg _
    · exact fill_nonneg (hw _) _ _
    · exact hx.nonneg _
    · exact sub_nonneg.mpr (fill_le (hw _) _ _)
    · exact hx.nonneg _
  · rintro (b | s)
    · exact A.fine_buyer_balance hx b
    · exact A.fine_site_balance hx s
  · rintro (e | b | s) hc hp
    · apply L.mem_retainedRecords.mpr ((A.retained e).mpr ?_)
      exact C.mem_retainedRecords.mp
        (hx.support (bid (P.edge e)) (C.bid_degree _) (A.positive_coarse hw hx hp))
    · change (L.market.ends (outside b)).card = 2 at hc
      simp [L.ends_outside] at hc
    · change (L.market.ends (vacancy s)).card = 2 at hc
      simp [L.ends_vacancy] at hc
  · intro r hr hb
    obtain ⟨e, hm, rfl⟩ := Finset.mem_map.mp hr
    exact hx.stable (bid (P.edge e)) (C.mem_retainedRecords.mpr ((A.retained e).mp hm))
      (A.block_projects hw hx hb)
end Kintali.QuotaSweep.Grouping.Refinement
end

-- Kintali.QuotaSweep.Expansion
section
open scoped BigOperators
namespace Kintali.ExactRecovery.Sparse
open Kintali.QuotaSweep
variable {I J A H : Type*} {G : ℕ}
def groupUnit (g : Game I J) (σ : ℚ) (L : Layout I J G A H) (h : H) : ℚ :=
  if 0 < g.gain (L.representative h).1 then σ / G else 0
def siteOutside [Fintype H] [DecidableEq J] (L : Layout I J G A H) (x : R I J A H → ℚ)
    (j : J) : ℚ :=
  ∑ h, if (L.representative h).1 = j then x (outside (.inr h)) else 0
def siteCoverage [Fintype H] [DecidableEq J] (g : Game I J) (σ : ℚ) (L : Layout I J G A H)
    (x : R I J A H → ℚ) (j : J) : ℚ :=
  if 0 < g.gain j then siteOutside L x j / σ else 0
variable {L : Layout I J G A H} {P : Grouping.Partition (J × Fin G) H}
theorem coarseMass_eq (g : Game I J) (σ : ℚ) (geo : Geometry L P) :
    P.coarseMass g.prior (groupUnit g σ L) = mass g σ L := by
  funext b
  rcases b with i | h
  · rfl
  · by_cases ha : 0 < g.gain (L.representative h).1 <;>
      simp [Grouping.Partition.coarseMass, groupUnit, mass, ha, geo.size_eq]
theorem fineMass_eq (g : Game I J) (σ : ℚ) (geo : Geometry L P) :
    P.fineMass g.prior (groupUnit g σ L) = Expanded.buyerMass (G := G) g σ := by
  funext b
  rcases b with i | ⟨j,k⟩
  · rfl
  · simp [Grouping.Partition.fineMass, groupUnit, geo.same_site, Expanded.buyerMass]
variable [Fintype I] [Fintype J] [Fintype A]
variable [DecidableEq I] [DecidableEq J] [DecidableEq A]
/-- Expand the grouped private buyers and extend unlisted real records by zero. -/
def expandedAllocation (g : Game I J) (σ : ℚ) (L : Layout I J G A H)
    (P : Grouping.Partition (J × Fin G) H) (x : R I J A H → ℚ) : Expanded.R I J G → ℚ :=
  Restriction.extend L.elementary.embedRecord (P.expand (groupUnit g σ L) x)
@[simp] theorem expanded_outside (g : Game I J) (σ : ℚ) (L : Layout I J G A H)
    (P : Grouping.Partition (J × Fin G) H) (x : R I J A H → ℚ) (f : J × Fin G) :
    expandedAllocation g σ L P x (outside (.inr f)) =
      P.expand (groupUnit g σ L) x (outside (.inr f)) :=
  Restriction.extend_image L.elementary.embedRecord _ (outside (.inr f))
variable [Fintype H] [DecidableEq H] [Encodable I] [Encodable J] [Encodable A] [Encodable H]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {σ t : ℚ} {x : R I J A H → ℚ}
theorem siteOutside_eq (geo : Geometry L P)
    (refines : Grouping.Refinement P (book g bi si L) (book g bi si L.elementary))
    (hs : (book g bi si L).market.StableOn (book g bi si L).retainedRecords
      (Book.quota (Expanded.siteRate g) (mass g σ L) t) x) (j : J) :
    (∑ k : Fin G, expandedAllocation g σ L P x (outside (.inr (j,k)))) = siteOutside L x j := by
  rw [← coarseMass_eq g σ geo] at hs
  let y := P.expand (groupUnit g σ L) x
  have rows (h : H) := refines.outside_fiber hs h
  have hsite (h : H) (k : Fin (P.size h)) :
      (P.enumerate.symm ⟨h,k⟩).1 = (L.representative h).1 := by
    simpa only [P.group_symm] using (geo.same_site (P.enumerate.symm ⟨h,k⟩)).symm
  calc
    _ = ∑ f : J × Fin G, if f.1 = j then y (outside (.inr f)) else 0 := by
      rw [Fintype.sum_prod_type]
      simp [y]
    _ = _ := by
      rw [P.sum_fibers]
      simp only [hsite, Finset.sum_ite_irrel, Finset.sum_const_zero]
      exact Finset.sum_congr rfl fun h _ => by by_cases e : (L.representative h).1 = j <;> simp [e, y, rows]
end Kintali.ExactRecovery.Sparse
end

-- Kintali.ExactRecovery.SparseGrouping
section
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Sparse
variable {I J A H : Type*} {G : ℕ} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
private theorem low_gap (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (s : J)
    (d : I × (J × Quote G)) (f : J × Fin G) (lower : f.2.val < d.2.2.val) :
    Expanded.rank g bi si (.inr s) (bid (.inl d)) < Expanded.rank g bi si (.inr s) (bid (.inr f)) := by
  apply Expanded.rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (d.2.2.val : ℚ)) < -(2 * (f.2.val : ℚ) + 1)
  have step : (f.2.val : ℚ) + 1 ≤ d.2.2.val := by exact_mod_cast lower
  linarith
private theorem high_gap (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (s : J)
    (d : I × (J × Quote G)) (f : J × Fin G) (higher : d.2.2.val ≤ f.2.val) :
    Expanded.rank g bi si (.inr s) (bid (.inr f)) < Expanded.rank g bi si (.inr s) (bid (.inl d)) := by
  apply Expanded.rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (f.2.val : ℚ) + 1) < -(2 * (d.2.2.val : ℚ))
  have step : (d.2.2.val : ℚ) ≤ f.2.val := by exact_mod_cast higher
  linarith
private theorem gap_order (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (s : J)
    (f u : J × Fin G) (order : u.2.val < f.2.val) :
    Expanded.rank g bi si (.inr s) (bid (.inr f)) < Expanded.rank g bi si (.inr s) (bid (.inr u)) := by
  apply Expanded.rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (f.2.val : ℚ) + 1) < -(2 * (u.2.val : ℚ) + 1)
  have step : (u.2.val : ℚ) < f.2.val := by exact_mod_cast order
  linarith
private theorem gap_index_of_better (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (s : J)
    (f u : J × Fin G) (sameSite : f.1 = u.1)
    (better : Expanded.rank g bi si (.inr s) (bid (.inr f)) <
      Expanded.rank g bi si (.inr s) (bid (.inr u))) : u.2.val < f.2.val := by
  rcases lt_trichotomy u.2.val f.2.val with lt | eq | gt
  · exact lt
  · have eqF : f = u := Prod.ext sameSite (Fin.ext eq.symm)
    subst u
    exact (lt_irrefl _ better).elim
  · exact (lt_asymm better (gap_order g bi si s u f gt)).elim
variable [DecidableEq I] [DecidableEq J]
variable {P : Grouping.Partition (J × Fin G) H} {L : Layout I J G A H}
section
omit [Fintype I] [Fintype J] [Encodable I] [Encodable J] in
private theorem record_at_real_buyer {i : I} {e : R I J A (J × Fin G)}
    (inc : Sum.inl (.inl i) ∈ L.elementary.ends e) :
    L.embedRecord (P.record e) = L.elementary.embedRecord e := by
  rcases e with (a | f) | ((b | u) | s)
  · rfl
  · simp [Layout.ends, Layout.buyer] at inc
  · rfl
  · simp [Layout.ends] at inc
  · rfl
omit [Fintype I] [Fintype J] [Encodable I] [Encodable J] in
private theorem record_at_private_buyer {f : J × Fin G} {e : R I J A (J × Fin G)}
    (inc : Sum.inl (.inr f) ∈ L.elementary.ends e) :
    e = bid (.inr f) ∨ e = outside (.inr f) := by
  rcases e with (a | u) | ((b | u) | s) <;>
    simp [Layout.ends, Layout.buyer, eq_comm] at inc <;> simp [inc]
omit [Fintype I] [Fintype J] [Encodable I] [Encodable J] in
private theorem records_at_site (s : J) {e : R I J A (J × Fin G)}
    (inc : Sum.inr s ∈ L.elementary.ends e) :
    (∃ a, e = bid (.inl a) ∧ s = (L.real a).2.1) ∨
    (∃ f : J × Fin G, e = bid (.inr f) ∧ s = f.1) ∨ e = vacancy s := by
  rcases e with (a | f) | (b | j)
  · exact Or.inl ⟨a,rfl,by simpa [Layout.ends, Layout.site, Layout.elementary] using inc⟩
  · exact Or.inr (Or.inl ⟨f,rfl,by simpa [Layout.ends, Layout.site, Layout.elementary] using inc⟩)
  · simp [Layout.ends] at inc
  · have eq : s = j := by simpa [Layout.ends] using inc
    exact Or.inr (Or.inr (congrArg vacancy eq.symm))
end
variable [Fintype A] [Fintype H]
theorem buyer_rank_reflect (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (b : I ⊕ (J × Fin G)) (e f : R I J A (J × Fin G))
    (he : Sum.inl b ∈ L.elementary.ends e) (hf : Sum.inl b ∈ L.elementary.ends f)
    (better : rank g bi si L.elementary (.inl b) e < rank g bi si L.elementary (.inl b) f) :
    rank g bi si L (.inl (P.buyer b)) (P.record e) < rank g bi si L (.inl (P.buyer b)) (P.record f) := by
  have expBetter := (rank_lt_iff g bi si L.elementary (.inl b) e f).mp better
  apply (rank_lt_iff ..).mpr
  rcases b with i | gap
  · rw [record_at_real_buyer he, record_at_real_buyer hf]
    exact expBetter
  · rcases record_at_private_buyer he with rfl | rfl <;>
      rcases record_at_private_buyer hf with rfl | rfl
    · exact (lt_irrefl _ better).elim
    · exact Expanded.ordinary_before_slack ..
    · exact (lt_asymm expBetter (Expanded.ordinary_before_slack ..)).elim
    · exact (lt_irrefl _ better).elim
theorem site_rank_reflect (geo : Geometry L P) (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (s : J) (e f : R I J A (J × Fin G))
    (he : Sum.inr s ∈ L.elementary.ends e) (hf : Sum.inr s ∈ L.elementary.ends f)
    (distinct : P.record e ≠ P.record f)
    (better : rank g bi si L.elementary (.inr s) e < rank g bi si L.elementary (.inr s) f) :
    rank g bi si L (.inr s) (P.record e) < rank g bi si L (.inr s) (P.record f) := by
  have expBetter := (rank_lt_iff g bi si L.elementary (.inr s) e f).mp better
  apply (rank_lt_iff ..).mpr
  rcases records_at_site s he with ⟨a,rfl,sa⟩ | ⟨v,rfl,sv⟩ | rfl
  · rcases records_at_site s hf with ⟨c,rfl,_⟩ | ⟨w,rfl,sw⟩ | rfl
    · exact expBetter
    · apply low_gap
      apply lt_of_not_ge
      intro no
      have wrong := (geo.quote_side a w (sa.symm.trans sw)).mpr no
      exact lt_asymm expBetter (high_gap g bi si s (L.real a) w wrong)
    · exact Expanded.ordinary_before_slack ..
  · rcases records_at_site s hf with ⟨c,rfl,sc⟩ | ⟨w,rfl,sw⟩ | rfl
    · apply high_gap
      apply (geo.quote_side c v (sc.symm.trans sv)).mp
      exact le_of_not_gt (fun wrong => lt_asymm expBetter (low_gap g bi si s (L.real c) v wrong))
    · apply gap_order
      have groups : P.group w ≠ P.group v := by
        intro eq
        apply distinct
        change (bid (.inr (P.group v)) : R I J A H) = bid (.inr (P.group w))
        rw [eq]
      exact geo.group_order w v (sw.symm.trans sv) groups
        (gap_index_of_better g bi si s v w (sv.symm.trans sw) expBetter)
    · exact Expanded.ordinary_before_slack ..
  · rcases records_at_site s hf with ⟨c,rfl,_⟩ | ⟨w,rfl,_⟩ | rfl
    · exact (lt_asymm expBetter (Expanded.ordinary_before_slack ..)).elim
    · exact (lt_asymm expBetter (Expanded.ordinary_before_slack ..)).elim
    · exact (lt_irrefl _ better).elim
variable [DecidableEq A] [DecidableEq H] [Encodable A] [Encodable H]
/-- The arithmetic cut positions imply every abstract comparison required by
the stable expansion of consecutive private groups. -/
def refinement (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (geo : Geometry L P) :
    Grouping.Refinement P (book g bi si L) (book g bi si L.elementary) where
  realOwner a := (L.real a).1
  coarse_real _ := rfl
  fine_real _ := rfl
  coarse_private _ := rfl
  fine_private _ := rfl
  sites e := by
    rcases e with a | f
    · rfl
    · exact (geo.same_site f).symm
  retained e := by
    rcases e with a | f
    · exact iff_of_true (real_retained ..) (real_retained ..)
    · change Sum.inr f ∈ (book g bi si L.elementary).retained ↔ Sum.inr (P.group f) ∈ (book g bi si L).retained
      rw [group_retained, group_retained, geo.same_site]
      rfl
  buyer_rank := buyer_rank_reflect g bi si
  site_rank := site_rank_reflect geo g bi si
  internal_rank f u group better := by
    have same := (geo.same_site f).symm.trans ((congrArg (fun h => (L.representative h).1) group).trans
      (geo.same_site u))
    apply geo.internal_order f u group
    apply gap_index_of_better g bi si f.1 f u same
    exact (rank_lt_iff g bi si L.elementary (.inr f.1) (bid (.inr f)) (bid (.inr u))).mp better
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.SparseContact
section
open scoped BigOperators
namespace Kintali.ExactRecovery.Sparse
open Kintali.QuotaSweep
section General
variable {I J A H : Type*} {G : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype H]
variable [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq H]
variable [Encodable I] [Encodable J] [Encodable A] [Encodable H]
variable {g : Game I J} {L : Layout I J G A H} {P : Grouping.Partition (J × Fin G) H}
variable {bi : I → ℕ} {si : J → ℕ} {σ t : ℚ} {x : R I J A H → ℚ}
variable {redirect : I → J} {optional : I → J → Quote G → Bool}
theorem expanded_stable (geo : Geometry L P) (listed : ListsReal L g bi si redirect optional)
    (hσ : 0 ≤ σ) (hs : (book g bi si L).market.StableOn (book g bi si L).retainedRecords
      (Book.quota (Expanded.siteRate g) (mass g σ L) t) x) :
    Expanded.Stable g bi si redirect optional σ t (expandedAllocation g σ L P x) := by
  rw [← coarseMass_eq g σ geo] at hs
  have hw (h : H) : 0 ≤ groupUnit g σ L h := by
    unfold groupUnit
    split
    · exact div_nonneg hσ (Nat.cast_nonneg _)
    · exact le_rfl
  have h := (refinement g bi si geo).stable_expand hw hs
  rw [fineMass_eq g σ geo, ← Expanded.quota_eq_sweep] at h
  exact elementary_stable_extend listed h
theorem siteCoverage_eq_physical (geo : Geometry L P) (listed : ListsReal L g bi si redirect optional)
    (hG : 0 < G) (hσ : 0 < σ)
    (hs : (book g bi si L).market.StableOn (book g bi si L).retainedRecords
      (Book.quota (Expanded.siteRate g) (mass g σ L) t) x) (j : J) :
    siteCoverage g σ L x j = (Expanded.holdings (expandedAllocation g σ L P x)).physical g σ j := by
  rw [← Expanded.coverage_eq_physical (expanded_stable geo listed hσ.le hs) hσ hG j]
  by_cases ha : 0 < g.gain j
  · have hi : Function.Injective (fun k : Fin G => (outside (.inr (j,k)) : Expanded.R I J G)) := by
      intro k l h
      simpa using h
    simp only [siteCoverage, ha, ↓reduceIte, Market.coverage, Expanded.privateOutsideSet,
      Finset.sum_image hi.injOn]
    rw [siteOutside_eq geo (refinement g bi si geo) hs]
  · simp [siteCoverage, ha, Market.coverage, Expanded.privateOutsideSet]
end General
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.QuotePartitions
section
namespace Kintali.QuotaSweep
structure QuotePartition (G : ℕ) where
  groups : ℕ
  cut : Fin (groups + 1) → ℕ
  increasing : StrictMono cut
  first : cut 0 = 0
  last : cut (Fin.last groups) = G
namespace QuotePartition
variable {G : ℕ} (D : QuotePartition G)
def lo (h : Fin D.groups) : ℕ := D.cut h.castSucc
def hi (h : Fin D.groups) : ℕ := D.cut h.succ
def size (h : Fin D.groups) : ℕ := D.hi h - D.lo h
theorem lo_lt_hi (h : Fin D.groups) : D.lo h < D.hi h :=
  D.increasing (show h.val < h.val + 1 from Nat.lt_succ_self _)
theorem hi_le_end (h : Fin D.groups) : D.hi h ≤ G := by
  exact (D.increasing.monotone
    (show h.succ ≤ Fin.last D.groups from h.isLt)).trans_eq D.last
theorem separated {i j : Fin D.groups} (h : i < j) : D.hi i ≤ D.lo j :=
  D.increasing.monotone (show i.val + 1 ≤ j.val from h)
/-- List the elementary gaps in one group from highest quote to lowest. -/
def gapAt (p : Σ h : Fin D.groups, Fin (D.size h)) : Fin G :=
  ⟨D.hi p.1 - 1 - p.2.val, by
    have hPos := D.lo_lt_hi p.1
    have hEnd := D.hi_le_end p.1
    omega⟩
theorem gapAt_bounds (p : Σ h : Fin D.groups, Fin (D.size h)) :
    D.lo p.1 ≤ (D.gapAt p).val ∧ (D.gapAt p).val < D.hi p.1 := by
  have h := p.2.isLt
  dsimp only [size] at h
  change D.lo p.1 ≤ D.hi p.1 - 1 - p.2.val ∧ _
  constructor <;> first | omega | (change D.hi p.1 - 1 - p.2.val < _; omega)
theorem gapAt_injective : Function.Injective D.gapAt := by
  rintro ⟨i, a⟩ ⟨j, b⟩ eq
  have ha := D.gapAt_bounds ⟨i, a⟩
  have hb := D.gapAt_bounds ⟨j, b⟩
  change D.lo i ≤ (D.gapAt ⟨i, a⟩).val ∧ (D.gapAt ⟨i, a⟩).val < D.hi i at ha
  change D.lo j ≤ (D.gapAt ⟨j, b⟩).val ∧ (D.gapAt ⟨j, b⟩).val < D.hi j at hb
  rcases lt_trichotomy i j with h | rfl | h
  · have hs := D.separated h
    rw [eq] at ha
    omega
  · congr 1
    apply Fin.ext
    have haa := a.isLt
    have hbb := b.isLt
    dsimp only [size] at haa hbb
    have he := congrArg Fin.val eq
    change D.hi i - 1 - a.val = D.hi i - 1 - b.val at he
    omega
  · have hs := D.separated h
    rw [eq] at ha
    omega
theorem gapAt_surjective : Function.Surjective D.gapAt := by
  intro a
  let above := Finset.univ.filter fun i : Fin (D.groups + 1) => a.val < D.cut i
  have hLast : Fin.last D.groups ∈ above := by simp [above, D.last, a.isLt]
  let upper := above.min' ⟨_, hLast⟩
  have hUpper : a.val < D.cut upper := (Finset.mem_filter.mp (above.min'_mem _)).2
  have hNZ : 0 < upper.val := by
    by_contra! h
    have hZero : upper = 0 := Fin.ext (by simpa using h)
    simp [hZero, D.first] at hUpper
  let seg : Fin D.groups := ⟨upper.val - 1, by have hu := upper.isLt; omega⟩
  have hNext : seg.succ = upper := Fin.ext (by dsimp [seg]; omega)
  have hh : a.val < D.hi seg := by simpa [hi, hNext] using hUpper
  have hl : D.lo seg ≤ a.val := by
    by_contra! less
    have hm : seg.castSucc ∈ above := by simp [above, lo] at less ⊢; exact less
    have hmin := Finset.min'_le above seg.castSucc hm
    change upper.val ≤ seg.val at hmin
    dsimp [seg] at hmin
    omega
  refine ⟨⟨seg, ⟨D.hi seg - 1 - a.val, by unfold size; omega⟩⟩, Fin.ext ?_⟩
  change D.hi seg - 1 - (D.hi seg - 1 - a.val) = _
  omega
noncomputable def equivalence : (Σ h : Fin D.groups, Fin (D.size h)) ≃ Fin G :=
  Equiv.ofBijective D.gapAt ⟨D.gapAt_injective, D.gapAt_surjective⟩
def representative (h : Fin D.groups) : Fin G :=
  D.gapAt ⟨h, ⟨0, Nat.sub_pos_of_lt (D.lo_lt_hi h)⟩⟩
theorem representative_injective : Function.Injective D.representative := by
  intro i j h
  exact congrArg Sigma.fst (D.gapAt_injective h)
theorem cut_outside_open (h : Fin D.groups) (j : Fin (D.groups + 1)) :
    D.cut j ≤ D.lo h ∨ D.hi h ≤ D.cut j := by
  by_cases hc : j.val ≤ h.val
  · exact Or.inl (D.increasing.monotone (show j ≤ h.castSucc from hc))
  · exact Or.inr (D.increasing.monotone (show h.succ ≤ j from Nat.lt_of_not_ge hc))
theorem size_sum : (∑ h : Fin D.groups, D.size h) = G := by
  let c (i : Fin (D.groups + 1)) : ℤ := D.cut i
  have hs := Fin.sum_univ_succ c
  have ht := Fin.sum_univ_castSucc c
  have h := show (∑ i : Fin D.groups, ((D.size i : ℕ) : ℤ)) = (G : ℤ) by
    have hdiff (i : Fin D.groups) : (D.size i : ℤ) = c i.succ - c i.castSucc := by
      exact Int.ofNat_sub (D.lo_lt_hi i).le
    simp_rw [hdiff]
    rw [Finset.sum_sub_distrib]
    have hfirst : c 0 = 0 := by simp [c, D.first]
    have hlast : c (Fin.last D.groups) = G := by simp [c, D.last]
    linarith
  exact_mod_cast h
/-- Construct interval endpoints from an explicit set of retained
quotes containing the boundary levels. -/
def ofCuts (cuts : Finset ℕ) (hz : 0 ∈ cuts) (hg : G ∈ cuts) (hb : ∀ j ∈ cuts, j ≤ G) :
    QuotePartition G := by
  let levels := cuts.sort
  have hpos : 0 < levels.length := by
    have h : 0 ∈ levels := by simpa [levels] using hz
    exact List.length_pos_of_mem h
  let n := levels.length - 1
  have hlen : n + 1 = levels.length := by dsimp [n]; omega
  let index := finCongr hlen
  have hsort : levels.SortedLT := cuts.sortedLT_sort
  let atLevel := fun i => levels.get (index i)
  have hMono : StrictMono atLevel := fun _ _ h => hsort.strictMono_get h
  have hFirst : atLevel 0 = 0 := by
    obtain ⟨j, hj, hv⟩ := List.getElem_of_mem (show 0 ∈ levels by simpa [levels] using hz)
    let v : Fin (n + 1) := index.symm ⟨j, hj⟩
    have hValue : atLevel v = 0 := by simpa [atLevel, v] using hv
    exact Nat.le_zero.mp ((hMono.monotone (Fin.zero_le v)).trans_eq hValue)
  have hLast : atLevel (Fin.last n) = G := by
    obtain ⟨j, hj, hv⟩ := List.getElem_of_mem (show G ∈ levels by simpa [levels] using hg)
    let v : Fin (n + 1) := index.symm ⟨j, hj⟩
    have hValue : atLevel v = G := by simpa [atLevel, v] using hv
    have hlower : G ≤ atLevel (Fin.last n) := hValue ▸ hMono.monotone (Fin.le_last v)
    have hm : atLevel (Fin.last n) ∈ levels := List.get_mem ..
    exact le_antisymm (hb _ (by simpa [levels] using hm)) hlower
  exact ⟨n, atLevel, hMono, hFirst, hLast⟩
theorem exists_cut_of_mem (cuts : Finset ℕ) (hz : 0 ∈ cuts) (hg : G ∈ cuts)
    (hb : ∀ j ∈ cuts, j ≤ G) {j : ℕ} (hj : j ∈ cuts) :
    ∃ i, (ofCuts cuts hz hg hb).cut i = j := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (show j ∈ cuts.sort by simpa using hj)
  refine ⟨⟨i, by change i < (cuts.sort.length - 1) + 1; omega⟩, ?_⟩
  exact he
end QuotePartition
end Kintali.QuotaSweep
end

-- Kintali.QuotaSweep.IntervalGroups
section
namespace Kintali.ExactRecovery.Sparse
open Kintali.QuotaSweep
variable {I J A : Type*} {G : ℕ}
abbrev IntervalGroup (D : J → QuotePartition G) := (j : J) × Fin (D j).groups
def intervalLayout (real : A ↪ (I × J × Quote G)) (D : J → QuotePartition G) :
    Layout I J G A (IntervalGroup D) where
  real := real
  representative := ⟨fun h => (h.1, (D h.1).representative h.2), by
    rintro ⟨j,h⟩ ⟨l,k⟩ he
    obtain e : j = l := congrArg Prod.fst he
    subst l
    exact congrArg (Sigma.mk j) ((D j).representative_injective (congrArg Prod.snd he))⟩
  size h := (D h.1).size h.2
/-- The analytic regrouping enumerates elementary gaps in descending rank
inside each of the consecutive intervals. The executable layout stores
only `representative` and `size`. -/
noncomputable def intervalGroups (D : J → QuotePartition G) :
    Grouping.Partition (J × Fin G) (IntervalGroup D) where
  size h := (D h.1).size h.2
  enumerate :=
    { toFun := fun jk =>
        let t := (D jk.1).equivalence.symm jk.2
        ⟨⟨jk.1,t.1⟩,t.2⟩
      invFun := fun p => (p.1.1, (D p.1.1).gapAt ⟨p.1.2, p.2⟩)
      left_inv := by
        rintro ⟨j,k⟩
        exact congrArg (Prod.mk j) ((D j).equivalence.apply_symm_apply k)
      right_inv := by
        rintro ⟨⟨j,h⟩,k⟩
        have he := (D j).equivalence.symm_apply_apply ⟨h,k⟩
        exact congrArg (fun a : (h : Fin (D j).groups) × Fin ((D j).size h) =>
          (⟨⟨j,a.1⟩,a.2⟩ : (u : IntervalGroup D) × Fin ((D u.1).size u.2))) he }
noncomputable def groupIndex (D : QuotePartition G) (k : Fin G) : Fin D.groups :=
  (D.equivalence.symm k).1
noncomputable def position (D : QuotePartition G) (k : Fin G) : ℕ :=
  (D.equivalence.symm k).2.val
theorem gap_in_group (D : QuotePartition G) (k : Fin G) :
    D.lo (groupIndex D k) ≤ k.val ∧ k.val < D.hi (groupIndex D k) := by
  have hb := D.gapAt_bounds (D.equivalence.symm k)
  have he : D.gapAt (D.equivalence.symm k) = k := D.equivalence.apply_symm_apply k
  rw [he] at hb
  exact hb
theorem representative_in_group (D : QuotePartition G) (h : Fin D.groups) :
    D.lo h ≤ (D.representative h).val ∧ (D.representative h).val < D.hi h :=
  D.gapAt_bounds ⟨h, ⟨0, Nat.sub_pos_of_lt (D.lo_lt_hi h)⟩⟩
theorem representative_lt_cut_iff (D : QuotePartition G) (k : Fin G)
    (q : Fin (D.groups+1)) :
    (D.representative (groupIndex D k)).val < D.cut q ↔ k.val < D.cut q := by
  have hk := gap_in_group D k
  have hr := representative_in_group D (groupIndex D k)
  rcases D.cut_outside_open (groupIndex D k) q with h | h <;> omega
theorem representative_strict (D : QuotePartition G) {k l : Fin G}
    (hne : groupIndex D k ≠ groupIndex D l) (h : k < l) :
    D.representative (groupIndex D k) < D.representative (groupIndex D l) := by
  have hk := gap_in_group D k
  have hl := gap_in_group D l
  have hrk := representative_in_group D (groupIndex D k)
  have hrl := representative_in_group D (groupIndex D l)
  rcases lt_or_gt_of_ne hne with horder | horder
  · exact hrk.2.trans_le ((D.separated horder).trans hrl.1)
  · have sep := D.separated horder
    exact False.elim (not_lt_of_ge (hk.1.trans' (sep.trans' hl.2.le)) h)
theorem position_strict (D : QuotePartition G) {k l : Fin G}
    (he : groupIndex D k = groupIndex D l) (h : k < l) : position D l < position D k := by
  have hk := congrArg Fin.val (D.equivalence.apply_symm_apply k)
  have hl := congrArg Fin.val (D.equivalence.apply_symm_apply l)
  change D.hi (groupIndex D k) - 1 - position D k = k.val at hk
  change D.hi (groupIndex D l) - 1 - position D l = l.val at hl
  rw [he] at hk
  change k.val < l.val at h
  omega
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.SparseRefinement
section
open scoped BigOperators
namespace Kintali.ExactRecovery.Sparse
open Kintali.QuotaSweep
variable {I J A : Type*} {G : ℕ}
/-- A retained real quote is a boundary of its own site's partition.
This guarantees comparison with every individual gap gives the same
answer as comparison with that group's representative. -/
theorem interval_geometry (real : A ↪ (I × J × Quote G)) (D : J → QuotePartition G)
    (boundaries : ∀ a, ∃ i, (D (real a).2.1).cut i = (real a).2.2.val) :
    Geometry (intervalLayout real D) (intervalGroups D) where
  size_eq _ := rfl
  same_site _ := rfl
  quote_side := by
    rintro a ⟨j,k⟩ hs
    change (real a).2.1 = j at hs
    subst j
    obtain ⟨i,hi⟩ := boundaries a
    have he := representative_lt_cut_iff (D (real a).2.1) k i
    change (real a).2.2.val ≤ k.val ↔
      (real a).2.2.val ≤ ((D (real a).2.1).representative (groupIndex (D (real a).2.1) k)).val
    omega
  group_order := by
    rintro ⟨j,k⟩ ⟨j',l⟩ hs hn hl
    change j = j' at hs
    subst j'
    have hdiff : groupIndex (D j) k ≠ groupIndex (D j) l :=
      fun he => hn (congrArg (Sigma.mk j) he)
    exact representative_strict (D j) hdiff hl
  internal_order := by
    rintro ⟨j,k⟩ ⟨j',l⟩ he hl
    have hs : j = j' := congrArg Sigma.fst he
    subst j'
    have eq : groupIndex (D j) k = groupIndex (D j) l := by
      change Sigma.mk (β:=fun b => Fin (D b).groups) j (groupIndex (D j) k) = Sigma.mk j (groupIndex (D j) l) at he
      simpa using he
    exact position_strict (D j) eq.symm hl
end Kintali.ExactRecovery.Sparse
end

-- IntervalTable
section
namespace Extraction
open Arxiv.«2610.08796» Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP)
open BudgetPadding (left)
abbrev CellQuery := (ExIn × ℕ) × ℕ
def pairOf (v : CellQuery) : PairQuery := (v.1.1.1.1,v.1.2,v.2)
def matrix (buy sell : CellQuery × ℕ → Bool) (s : ExIn) : List (List (ℕ × ℕ)) :=
  let g := s.1.1.1
  (List.range g.numTypes).map fun i => (List.range g.numTargets).map fun j =>
    let cell := ((s,i),j)
    QuoteInterval.interval (fun z => buy (cell,z)) (fun z => sell (cell,z)) (eligibleLength (pairOf cell))
theorem matrixP {buy sell : CellQuery × ℕ → Bool} (hb : IsPolyTime buy) (hs : IsPolyTime sell) :
    IsPolyTime (matrix buy sell) := by
  have loc := isPolyTime_fst (α:=ExIn × ℕ) (β:=ℕ)
  have pairP : IsPolyTime pairOf := isPolyTime_pair (fstP (fstP (fstP loc))) (isPolyTime_pair (sndP loc) isPolyTime_snd)
  have boundsP := QuoteInterval.intervalP hb hs (isPolyTime_comp pairP eligibleLengthP)
  have gg := fstP (fstP (isPolyTime_fst (α:=In) (β:=ℚ × List ℚ)))
  exact isPolyTime_mapCtx (BudgetPadding.typeIds gg) (isPolyTime_mapCtx (BudgetPadding.targetIds (left gg)) boundsP)
theorem matrix_eq {buy sell : CellQuery × ℕ → Bool} (g : GameInput) (η : ℚ) (Q : Selection)
    (t : ℚ) (a : List ℚ) (valid : g.Valid) (tol : 0<η)
    {X : R (Fin g.numTypes) (Fin g.numTargets) (width g η) → ℚ}
    (v : View (model g) (fallback g valid.1) X)
    (hb : ∀ (i : Fin g.numTypes) (j : Fin g.numTargets) z,
      buy ((((((g,η),Q),t,a),i.val),j.val),z)=v.buyer i j z)
    (hs : ∀ (i : Fin g.numTypes) (j : Fin g.numTargets) z,
      sell ((((((g,η),Q),t,a),i.val),j.val),z)=v.site i j z) :
    matrix buy sell (((g,η),Q),t,a) = table v := by
  simp only [matrix,FlowMachine.range_map,table,bounds,pairOf,eligibleLength_eq g η valid tol,hb,hs]
end Extraction
end

-- ContactRecords
section
namespace Extraction
open QuotaMarket Kintali Kintali.QuotaSweep BigOperators
variable {z : Input} (h : Valid z) (t : ℚ) (a : List ℚ)
def spent (u : ℕ) := ∑ i : Edge z, if buyer z i=u then edgeVal a i else 0
def sold (v : ℕ) := ∑ i : Edge z, if site z i=v then edgeVal a i else 0
end Extraction
end

-- GroupedFields
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Arxiv.«2610.08796» BigOperators
open ComplexityTheory PolyTimeLib
structure GroupedFields (bd : In → QuotaMarket.Input) (cov : ExIn → List ℚ)
    (buy sell : CellQuery × ℕ → Bool) : Prop where
  buildP : IsPolyTime bd
  coverageP : IsPolyTime cov
  buyerP : IsPolyTime buy
  siteP : IsPolyTime sell
  valid : ∀ g η, g.Valid → 0<η → ¬(model g).DirectCase → ∀ Q, QuotaMarket.Valid (bd ((g,η),Q))
  expand : ∀ g η (hg : g.Valid), 0<η → ¬(model g).DirectCase → ∀ Q t a,
    FlatContact (bd ((g,η),Q)) t a →
    let G := width g η
    let red := fallback g hg.1
    let σ := scale g η
    let arg : ExIn := (((g,η),Q),t,a)
    ∃ (u : ℚ) (X : R (Fin g.numTypes) (Fin g.numTargets) G → ℚ),
      Stable (model g) Fin.val Fin.val red (selected Q) σ u X ∧
      (∑ j, (holdings X).physical (model g) σ j)=g.1 ∧
      cov arg = List.ofFn ((holdings X).physical (model g) σ) ∧
      ∀ i j (z : Fin G), Holdings.Eligible (model g) red i j z.castSucc →
        let bidRecord := QuotaSweep.bid (realBid i j z.castSucc)
        (buy (((arg,i.val),j.val),z.val)=true ↔ (market (model g) Fin.val Fin.val).Accepts X (.inl (.inl i)) bidRecord) ∧
        (sell (((arg,i.val),j.val),z.val)=true ↔ (market (model g) Fin.val Fin.val).Accepts X (.inr j) bidRecord)
theorem compiler_of_fields {bd cov buy sell} (f : GroupedFields bd cov buy sell) :
    InteriorCompiler bd (fun s => (cov s,matrix buy sell s)) := by
  refine ⟨f.buildP,isPolyTime_pair f.coverageP (matrixP f.buyerP f.siteP),f.valid,?_⟩
  intro g η hg pos nd Q t a ok
  let arg : ExIn := (((g,η),Q),t,a)
  obtain ⟨u,X,st,budget,covered,acc⟩ := f.expand g η hg pos nd Q t a ok
  let v : View (model g) (fallback g hg.1) X :=
    ⟨fun i j z => buy (((arg,i.val),j.val),z),fun i j z => sell (((arg,i.val),j.val),z),
      fun i j z e => (acc i j z e).1,fun i j z e => (acc i j z e).2⟩
  exact ⟨u,X,v,st,budget,Prod.ext covered (matrix_eq g η Q t a hg pos v (fun _ _ _ => rfl) (fun _ _ _ => rfl))⟩
theorem board_of_fields {bd cov buy sell} (f : GroupedFields bd cov buy sell) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H2 :=
  board_of_interior_compiler (compiler_of_fields f)
end Extraction
end

-- Kintali.ExactRecovery.Cutoff
section
open scoped BigOperators
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery
namespace Holdings
variable {I J : Type*} [Fintype I] [Fintype J] {G : ℕ} {a : Holdings I J G}
variable {g : Game I J} {redirect : I → J} {σ t : ℚ}
/-- A positive private holding *strictly* below p puts physical coverage
strictly below p: all G−z gaps above p are already full. -/
theorem above_physical_of_private_below (h : a.Contact g redirect σ t) {j : J}
    (site : 0 < g.gain j) {z : Quote G} {k : Fin G} (low : k.val < z.val)
    (positive : 0 < a.privateBuy j k) : a.physical g σ j < price z := by
  have mass : σ * (1 - price z) < a.privateTotal j := by
    rw [← mass_above_price h.grid_pos]
    apply Finset.sum_lt_sum
    · intro u _
      split_ifs with higher
      · exact (higher_gap_filled h site (low.trans_le higher) positive).ge
      · exact (h.private_bounds j u).1
    · exact ⟨k,Finset.mem_univ _,by simpa [low.not_ge] using positive⟩
  apply (mul_lt_mul_iff_left₀ h.sigma_pos).mp
  rw [physical_mul h site]
  linarith [mul_sub σ 1 (price z), mul_comm σ (price z)]
end Holdings
namespace Expanded
variable {I J : Type*} {G : ℕ} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
private theorem site_same_quote_better (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    {i b : I} (j : J) (z : Quote G) (lowerIndex : bi i < bi b) :
    rank g bi si (.inr j) (bid (realBid i j z)) < rank g bi si (.inr j) (bid (realBid b j z)) := by
  apply rank_strict
  exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,Prod.Lex.lt_iff.mpr (Or.inl lowerIndex)⟩)
theorem site_real_better_iff (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (unique : Function.Injective bi) (i b : I) (j : J) (z w : Quote G) :
    rank g bi si (.inr j) (bid (realBid i j z)) < rank g bi si (.inr j) (bid (realBid b j w)) ↔
      w < z ∨ w = z ∧ bi i < bi b := by
  have byQuote (a c : I) {p q : Quote G} (lt : p < q) :
      rank g bi si (.inr j) (bid (realBid a j q)) < rank g bi si (.inr j) (bid (realBid c j p)) := by
    apply rank_lt_of_primary
    apply WithTop.coe_lt_coe.mpr
    change -(2 * (q.val : ℚ)) < -(2 * (p.val : ℚ))
    have h : (p.val : ℚ) < q.val := by exact_mod_cast lt
    linarith
  constructor
  · intro better
    rcases lt_trichotomy w z with lower | eq | higher
    · exact Or.inl lower
    · subst w
      refine Or.inr ⟨rfl,?_⟩
      rcases lt_trichotomy (bi i) (bi b) with yes | same | no
      · exact yes
      · obtain rfl := unique same
        exact (lt_irrefl _ better).elim
      · exact (lt_asymm better (site_same_quote_better g bi si j z no)).elim
    · exact (lt_asymm better (byQuote b i higher)).elim
  · rintro (lower | ⟨rfl,lowerIndex⟩)
    · exact byQuote i b lower
    · exact site_same_quote_better g bi si j w lowerIndex
variable [DecidableEq I] [DecidableEq J]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {X : R I J G → ℚ}
variable {redirect : I → J} {σ t : ℚ}
theorem site_accepts_iff_records (unique : Function.Injective bi) (i : I) (j : J) (z : Quote G) :
    (market g bi si).Accepts X (.inr j) (bid (realBid i j z)) ↔
    0 < (holdings X).vacancy j ∨
      (∃ k : Fin G, k.val < z.val ∧ 0 < (holdings X).privateBuy j k) ∨
      ∃ b w, (w < z ∨ w = z ∧ bi i < bi b) ∧ 0 < (holdings X).real b j w := by
  constructor
  · rintro ⟨r,inc,better,pos⟩
    rcases r with (⟨b,k,w⟩ | ⟨k,u⟩) | (v | k)
    · have eq : j = k := by simpa [market, ends, site] using inc
      subst k
      exact Or.inr (Or.inr ⟨b,w,(site_real_better_iff g bi si unique i b j z w).mp better,pos⟩)
    · have eq : j = k := by simpa [market, ends, site] using inc
      subst k
      have lower : u.val < z.val := lt_of_not_ge (fun le =>
        lt_asymm better (gap_before_lower_real g bi si i j le))
      exact Or.inr (Or.inl ⟨u,lower,pos⟩)
    · simp [market, ends] at inc
    · have eq : j = k := by simpa [market, ends] using inc
      subst k
      exact Or.inl pos
  · rintro (vac | ⟨k,lower,pos⟩ | ⟨b,w,order,pos⟩)
    · exact ⟨vacancy j, by simp [market, ends], ordinary_before_slack .., vac⟩
    · exact ⟨bid (privateBid j k), by simp [market, ends, site], real_before_lower_gap g bi si i j lower,pos⟩
    · exact ⟨bid (realBid b j w), by simp [market, ends, site],
        (site_real_better_iff g bi si unique i b j z w).mpr order,pos⟩
/-- Section 2's exact cutoff, including omitted real bids: above coverage
the site always accepts, below it always refuses, and at equality only a
vacancy or a lower-priority real holding suffices. -/
theorem site_accepts_iff_cutoff (h : (holdings X).Contact g redirect σ t) (unique : Function.Injective bi)
    (i : I) (j : J) (site : 0 < g.gain j) (z : Quote G) :
    (market g bi si).Accepts X (.inr j) (bid (realBid i j z)) ↔
      (holdings X).physical g σ j < price z ∨
        (holdings X).physical g σ j = price z ∧
        (0 < (holdings X).vacancy j ∨ ∃ b, bi i < bi b ∧ 0 < (holdings X).real b j z) := by
  rw [site_accepts_iff_records unique]
  constructor
  · rintro (vac | ⟨k,lower,pos⟩ | ⟨b,w,order,pos⟩)
    · have zero := Holdings.vacancy_implies_zero h vac
      have le : (holdings X).physical g σ j ≤ price z := by
        rw [zero]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact le.lt_or_eq.imp_right (fun eq => ⟨eq,Or.inl vac⟩)
    · exact Or.inl (Holdings.above_physical_of_private_below h site lower pos)
    · have le := Holdings.purchased_quote_ge h pos
      rcases order with low | ⟨rfl,index⟩
      · exact Or.inl (le.trans_lt (div_lt_div_of_pos_right
          (by exact_mod_cast low : (w.val : ℚ) < z.val)
          (by exact_mod_cast h.grid_pos : (0 : ℚ) < G)))
      · exact le.lt_or_eq.imp_right (fun eq => ⟨eq,Or.inr ⟨b,index,pos⟩⟩)
  · rintro (above | ⟨_,vac | ⟨b,index,pos⟩⟩)
    · exact (Holdings.siteAccepts_of_above h site above).imp_right Or.inl
    · exact Or.inl vac
    · exact Or.inr (Or.inr ⟨b,z,Or.inr ⟨rfl,index⟩,pos⟩)
end Expanded
end Kintali.ExactRecovery
end

-- Kintali.ExactRecovery.SparseView
section
open scoped BigOperators
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Sparse
variable {I J A H : Type*} {G : ℕ}
/-- The real and slack records needed to evaluate the trial. -/
structure RepresentsReal (L : Layout I J G A H) (x : R I J A H → ℚ) (Y : Expanded.R I J G → ℚ) : Prop where
  listed : ∀ a, Y (bid (.inl (L.real a))) = x (bid (.inl a))
  omitted : ∀ d, (∀ a, L.real a ≠ d) → Y (bid (.inl d)) = 0
  outside : ∀ i, Y (QuotaSweep.outside (.inl i)) = x (QuotaSweep.outside (.inl i))
  vacancy : ∀ j, Y (QuotaSweep.vacancy j) = x (QuotaSweep.vacancy j)
variable [DecidableEq I] [DecidableEq J] [DecidableEq A] [Fintype I] [Fintype J] [Fintype A]
theorem represents_expansion (L : Layout I J G A H) (P : Grouping.Partition (J × Fin G) H)
    (unit : H → ℚ) (x : R I J A H → ℚ) :
    RepresentsReal L x (Restriction.extend L.elementary.embedRecord (P.expand unit x)) := by
  let E := L.elementary.embedRecord
  constructor
  · intro a
    exact Restriction.extend_image E (P.expand unit x) (bid (.inl a))
  · intro d absent
    apply Restriction.extend_zero
    rintro ((a | f) | v) eq
    · exact absent a (Sum.inl.inj (Sum.inl.inj eq))
    · exact Sum.inr_ne_inl (show (Sum.inr f : Expanded.Bid I J G) = Sum.inl d from Sum.inl.inj eq)
    · exact Sum.inr_ne_inl eq
  · intro i
    exact Restriction.extend_image E (P.expand unit x) (outside (.inl i))
  · intro j
    exact Restriction.extend_image E (P.expand unit x) (vacancy j)
theorem represents_expandedAllocation (g : Game I J) (σ : ℚ) (L : Layout I J G A H)
    (P : Grouping.Partition (J × Fin G) H) (x : R I J A H → ℚ) :
    RepresentsReal L x (expandedAllocation g σ L P x) :=
  represents_expansion L P (groupUnit g σ L) x
variable {L : Layout I J G A H} {x : R I J A H → ℚ} {Y : Expanded.R I J G → ℚ}
omit [DecidableEq I] [DecidableEq J] [DecidableEq A] [Fintype I] [Fintype J] [Fintype A] in
theorem positive_real_image (rep : RepresentsReal L x Y) {d : I × (J × Quote G)}
    (pos : 0 < Y (bid (.inl d))) : ∃ a, L.real a = d ∧ 0 < x (bid (.inl a)) := by
  by_cases yes : ∃ a, L.real a = d
  · obtain ⟨a,rfl⟩ := yes
    exact ⟨a,rfl,(rep.listed a) ▸ pos⟩
  · exact (pos.ne' (rep.omitted d (fun a eq => yes ⟨a,eq⟩))).elim
variable [Encodable I] [Encodable J]
/-- A real buyer checks outside and its positive real purchases; private
groups and other buyers' records never enter the comparison. -/
def buyerAcceptsQuote (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H)
    (x : R I J A H → ℚ) (i : I) (j : J) (z : Quote G) : Bool :=
  decide (0 < x (outside (.inl i)) ∨ ∃ a : A, (L.real a).1 = i ∧ 0 < x (bid (.inl a)) ∧
    Expanded.key g bi si (.inl (.inl i)) (bid (Expanded.realBid i j z)) <
      Expanded.key g bi si (.inl (.inl i)) (bid (.inl (L.real a))))
omit [DecidableEq A] in
theorem buyerAcceptsQuote_iff (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (rep : RepresentsReal L x Y) (i : I) (j : J) (z : Quote G) :
    buyerAcceptsQuote g bi si L x i j z = true ↔
      (Expanded.market g bi si).Accepts Y (.inl (.inl i)) (bid (Expanded.realBid i j z)) := by
  simp only [buyerAcceptsQuote, decide_eq_true_eq]
  constructor
  · rintro (out | ⟨a,owner,pos,preference⟩)
    · exact ⟨outside (.inl i), by simp [Expanded.market, Expanded.ends],
        Expanded.ordinary_before_slack ..,(rep.outside i).symm ▸ out⟩
    · refine ⟨bid (.inl (L.real a)), ?_, Expanded.rank_strict g bi si _ preference, (rep.listed a).symm ▸ pos⟩
      simp [Expanded.market, Expanded.ends, Expanded.buyer, owner]
  · rintro ⟨r,inc,better,pos⟩
    rcases r with (d | f) | ((b | f) | k)
    · obtain ⟨a,rfl,purchased⟩ := positive_real_image rep pos
      refine Or.inr ⟨a,?_,purchased,(Expanded.rank_lt_iff_key ..).mp better⟩
      simpa [Expanded.market, Expanded.ends, Expanded.buyer, eq_comm] using inc
    · simp [Expanded.market, Expanded.ends, Expanded.buyer] at inc
    · have eq : i = b := by simpa [Expanded.market, Expanded.ends] using inc
      subst b
      exact Or.inl ((rep.outside i) ▸ pos)
    · simp [Expanded.market, Expanded.ends] at inc
    · simp [Expanded.market, Expanded.ends] at inc
/-- The site checks its coverage cutoff and, only at equality, vacancy or
a same-quote positive real purchase with lower buyer priority. -/
def siteAcceptsQuote (coverage : J → ℚ) (bi : I → ℕ) (L : Layout I J G A H)
    (x : R I J A H → ℚ) (i : I) (j : J) (z : Quote G) : Bool :=
  decide (coverage j < price z ∨ coverage j = price z ∧
    (0 < x (vacancy j) ∨ ∃ a : A, (L.real a).2 = (j,z) ∧ bi i < bi (L.real a).1 ∧ 0 < x (bid (.inl a))))
omit [DecidableEq A] in
theorem siteAcceptsQuote_iff {g : Game I J} {redirect : I → J} {σ t : ℚ}
    (bi : I → ℕ) (si : J → ℕ) (unique : Function.Injective bi) (rep : RepresentsReal L x Y)
    (contact : (Expanded.holdings Y).Contact g redirect σ t) (coverage : J → ℚ)
    (correct : coverage = (Expanded.holdings Y).physical g σ) (i : I) (j : J)
    (site : 0 < g.gain j) (z : Quote G) :
    siteAcceptsQuote coverage bi L x i j z = true ↔
      (Expanded.market g bi si).Accepts Y (.inr j) (bid (Expanded.realBid i j z)) := by
  rw [Expanded.site_accepts_iff_cutoff contact unique i j site z]
  simp only [siteAcceptsQuote, decide_eq_true_eq, correct, Expanded.holdings, rep.vacancy]
  refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl ?_))
  constructor
  · rintro ⟨a,equal,index,pos⟩
    refine ⟨(L.real a).1,index,?_⟩
    have d : L.real a = ((L.real a).1,j,z) := Prod.ext rfl equal
    have purchase := (rep.listed a).symm ▸ pos
    rwa [d] at purchase
  · rintro ⟨b,index,pos⟩
    obtain ⟨a,ha,hp⟩ := positive_real_image rep pos
    exact ⟨a,congrArg Prod.snd ha,by simpa only [ha] using index,hp⟩
end Kintali.ExactRecovery.Sparse
end

-- ListRanking

section


/- Binary finite-machine sorting with an input-dependent comparison.
The prefix storage bound is the exact bit length of the original entries. -/
namespace GroupMarket
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP notP)
open BudgetPadding (left)
variable {A T : Type} 

def put (pre : T → T → Bool) (xs : List T) (a : T) :=
  (xs.filter fun b => pre b a) ++ a :: (xs.filter fun b => !(pre b a))
def arrange (pre : T → T → Bool) (xs : List T) := xs.foldl (put pre) []

theorem put_perm (p : T → T → Bool) (xs : List T) (a : T) :
    (put p xs a).Perm (a::xs) := by
  exact (List.perm_middle ..).trans ((List.filter_append_perm (p · a) xs).cons a)

private theorem fold_perm (p : T → T → Bool) (xs acc : List T) :
    (xs.foldl (put p) acc).Perm (acc++xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    simpa only [List.foldl_cons] using (ih (put p acc a)).trans
      (((put_perm p acc a).append_right xs).trans (List.perm_middle ..).symm)

theorem arrange_perm (p : T → T → Bool) (xs : List T) : (arrange p xs).Perm xs :=
  (fold_perm p xs []).trans (by simp)

private theorem perm_bits [BitstringEncoding T] {xs ys : List T} (perm : xs.Perm ys) : PinWalk.bits xs = PinWalk.bits ys := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simpa [PinWalk.bits,bitEncode_cons] using ih
  | swap a b xs => simp [PinWalk.bits,bitEncode_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem arrangeP [BitstringEncoding A] [BitstringEncoding T] {xs : A → List T} {p : (A × T) × T → Bool} (hx : IsPolyTime xs) (hp : IsPolyTime p) :
    IsPolyTime fun a => arrange (fun b c => p ((a,b),c)) (xs a) := by
  let f (u : (A × List T) × T) := put (fun b c => p ((u.1.1,b),c)) u.1.2 u.2
  have arg := isPolyTime_fst (α:=(A × List T) × T) (β:=T)
  have pred := combineP (isPolyTime_pair (fstP (fstP arg)) isPolyTime_snd) (sndP arg) hp
  have data := sndP (isPolyTime_fst (α:=A × List T) (β:=T))
  have sc : IsPolyTime f := StaticBook.catP (PivotMachine.filterCtx data pred) (StaticBook.catP
    (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) (PivotMachine.filterCtx data (notP pred)))
  have fold := isPolyTime_foldlCtx (isPolyTime_const ([] : List T)) sc Polynomial.X (by
    intro a done rem
    change PinWalk.bits (arrange (fun b c => p ((a,b),c)) done) ≤ _
    rw [perm_bits (arrange_perm ..),Polynomial.eval_X]
    change _ ≤ PinWalk.bits (a,done++rem)
    rw [PinWalk.pair_bits]
    simp only [PinWalk.bits,bitEncode_append,List.length_append]
    omega)
  exact combineP isPolyTime_id hx fold

theorem arrange_order {S : Type*} [LinearOrder S] (key : T → S) (xs : List T) :
    (arrange (fun a b => decide (key a < key b)) xs).Pairwise (fun a b => key a ≤ key b) := by
  let p := fun a b => decide (key a < key b)
  have step (ys : List T) (v : T) (h : ys.Pairwise fun a b => key a ≤ key b) :
      (put p ys v).Pairwise fun a b => key a ≤ key b := by
    rw [put,List.pairwise_append,List.pairwise_cons]
    refine ⟨h.filter _,⟨?_,h.filter _⟩,?_⟩
    · intro b hb
      simpa [p] using (List.mem_filter.mp hb).2
    · intro a ha b hb
      have lt : key a < key v := by simpa [p] using (List.mem_filter.mp ha).2
      rcases List.mem_cons.mp hb with rfl|h₂
      · exact lt.le
      · exact lt.le.trans (by simpa [p] using (List.mem_filter.mp h₂).2)
  have run (ys acc : List T) (h : acc.Pairwise fun a b => key a ≤ key b) :
      (ys.foldl (put p) acc).Pairwise fun a b => key a ≤ key b := by
    induction ys generalizing acc with
    | nil => exact h
    | cons v ys ih => exact ih _ (step _ v h)
  exact run xs [] .nil
end GroupMarket

end

-- GroupCuts

section


/- Sorted distinct cut levels on the board's serialized selections. Their
consecutive intervals instantiate the companion's private-group geometry. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.QuotaSweep Kintali.ExactRecovery
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP eqP)
open BudgetPadding (left)
abbrev Triple := ℕ × ℕ × ℕ

def levels (s : In) (j : ℕ) : List ℕ :=
  0 :: width s.1.1 s.1.2 :: (((realBook s).filter (fun e => decide (e.2.1=j))).map fun e => e.2.2)
def cuts (s : In) (j : ℕ) :=
  arrange (fun a b : ℕ => decide (a<b)) (unique (levels s j))

private theorem unique_aux (xs acc : List ℕ) (ok : acc.Nodup) :
    (xs.foldl insertNew acc).Nodup ∧ ∀ z, z ∈ xs.foldl insertNew acc ↔ z ∈ acc ∨ z ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [ok]
  | cons a xs ih =>
    rw [List.foldl_cons]
    by_cases mem : a ∈ acc
    · simp [insertNew,List.any_eq_true,mem]
      obtain ⟨n,iff⟩ := ih acc ok
      exact ⟨n,fun z => by rw [iff]; by_cases same : z=a <;> simp_all⟩
    · simp [insertNew,List.any_eq_true,mem]
      obtain ⟨n,iff⟩ := ih (a::acc) (List.nodup_cons.mpr ⟨mem,ok⟩)
      exact ⟨n,fun z => by simp only [iff,List.mem_cons]; tauto⟩

private theorem unique_eq (xs : List ℕ) : (unique xs).Nodup ∧ ∀ v, v ∈ unique xs ↔ v ∈ xs := by
  simpa [unique] using unique_aux xs [] .nil

theorem mem_cuts (s : In) (j x : ℕ) : x ∈ cuts s j ↔ x ∈ levels s j :=
  (arrange_perm ..).mem_iff.trans ((unique_eq _).2 x)
theorem cuts_strict (s : In) (j : ℕ) : (cuts s j).SortedLT := by
  have nd := (arrange_perm (fun a b : ℕ => decide (a<b)) (unique (levels s j))).nodup_iff.mpr (unique_eq _).1
  have ord := arrange_order (fun x : ℕ => x) (unique (levels s j))
  apply List.Pairwise.sortedLT
  exact (ord.and nd).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem cutsP : IsPolyTime (fun x : In × ℕ => cuts x.1 x.2) := by
  have s := isPolyTime_fst (α:=In) (β:=ℕ)
  have rows := isPolyTime_comp s realBookP
  have hs := PivotMachine.filterCtx rows (eqP (fstP (sndP isPolyTime_snd)) (sndP isPolyTime_fst))
  have zs := isPolyTime_comp hs (isPolyTime_map (sndP (isPolyTime_snd (α:=ℕ) (β:=ℕ × ℕ))))
  have w := isPolyTime_comp (fstP s) widthP
  have prefixP := StaticBook.catP (isPolyTime_comp w isPolyTime_singleton) zs
  have data := isPolyTime_comp (StaticBook.catP (isPolyTime_const [0]) prefixP) uniqueP
  apply arrangeP (p := fun y : ((In × ℕ) × ℕ) × ℕ => decide (y.1.2 < y.2)) data
  simpa only [← decide_not,not_le] using BoundedMachine.notP (combineP (isPolyTime_snd (α:=(In × ℕ) × ℕ) (β:=ℕ)) (sndP isPolyTime_fst) isPolyTime_leNat)

abbrev Query (g : GameInput) (η : ℚ) (Q : Selection) : In := ((g,η),Q)
section Valid
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)

include hg pos in
theorem end_bounds (j : ℕ) : 0 ∈ cuts (Query g η Q) j ∧ (width g η) ∈ cuts (Query g η Q) j ∧ ∀ x ∈ cuts (Query g η Q) j, x ≤ (width g η) := by
  simp only [mem_cuts,levels,List.mem_cons,List.mem_map,List.mem_filter,decide_eq_true_eq]
  refine ⟨Or.inl trivial,Or.inr (Or.inl trivial),?_⟩
  rintro x (rfl|rfl|⟨w,⟨hw,_⟩,rfl⟩)
  · exact Nat.zero_le _
  · rfl
  · exact ((realBook_spec g η hg pos Q).2.1 _ hw).2.2

def partition (j : Fin g.numTargets) : QuotePartition (width g η) :=
  let ls := cuts (Query g η Q) j.val
  let ends := end_bounds hg pos Q j.val
  let cs := ls.toFinset
  QuotePartition.ofCuts cs (by simpa [cs,ls] using ends.1) (by simpa [cs,ls] using ends.2.1)
    (by simpa [cs,ls] using ends.2.2)

theorem sorted_levels (j : ℕ) : (cuts (Query g η Q) j).toFinset.sort = cuts (Query g η Q) j := by
  apply List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _) (cuts_strict ..)
  simp

theorem groups_eq (j : Fin g.numTargets) :
    (partition hg pos Q j).groups = (cuts (Query g η Q) j.val).length-1 := by
  change (cuts (Query g η Q) j.val).toFinset.sort.length-1=_
  rw [sorted_levels]

theorem cut_get (j : Fin g.numTargets) (i : Fin ((partition hg pos Q j).groups+1)) :
    (partition hg pos Q j).cut i = (cuts (Query g η Q) j.val)[i.val]?.getD 0 := by
  change (cuts (Query g η Q) j.val).toFinset.sort.get _ = _
  have e : (cuts (Query g η Q) j.val).toFinset.sort = cuts (Query g η Q) j.val := sorted_levels Q j.val
  have ii : i.val < (cuts (Query g η Q) j.val).toFinset.sort.length := by
    have h := i.isLt
    change i.val < (cuts (Query g η Q) j.val).toFinset.sort.length-1+1 at h
    have nn := List.length_pos_of_mem (end_bounds hg pos Q j.val).1
    rw [e] at h ⊢
    omega
  calc
    _ = (cuts (Query g η Q) j.val).toFinset.sort[i.val]?.getD 0 := by rw [List.getElem?_eq_getElem ii]; rfl
    _ = _ := by rw [e]

abbrev RealIndex := Fin (realBook (Query g η Q)).length
def encodeReal : RealIndex (g:=g) (η:=η) (Q:=Q) ↪ (Fin g.numTypes × Fin g.numTargets × Quote (width g η)) where
  toFun a :=
    let x := (realBook (Query g η Q)).get a
    let h := (realBook_spec g η hg pos Q).2.1 _ (List.get_mem _ a)
    (⟨x.1,h.1⟩,⟨x.2.1,h.2.1⟩,⟨x.2.2,Nat.lt_succ_of_le h.2.2⟩)
  inj' := by
    intro a b he
    apply (List.nodup_iff_injective_get.mp (realBook_spec g η hg pos Q).1)
    exact congrArg (fun v : Fin g.numTypes × Fin g.numTargets × Quote (width g η) => (v.1.val,v.2.1.val,v.2.2.val)) he

def layout := Sparse.intervalLayout (encodeReal hg pos Q) (partition hg pos Q)
theorem geometry : Sparse.Geometry (layout hg pos Q) (Sparse.intervalGroups (partition hg pos Q)) := by
  apply Sparse.interval_geometry
  intro a
  let j := ((encodeReal hg pos Q) a).2.1
  have ends := end_bounds hg pos Q j.val
  apply QuotePartition.exists_cut_of_mem (cuts (Query g η Q) j.val).toFinset (List.mem_toFinset.mpr ends.1)
    (List.mem_toFinset.mpr ends.2.1) (fun v h => ends.2.2 v (List.mem_toFinset.mp h))
  apply List.mem_toFinset.mpr
  apply (mem_cuts ..).mpr
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.get_mem _ a,by exact decide_eq_true rfl⟩,rfl⟩

theorem lists_real : Sparse.ListsReal (layout hg pos Q) (model g) Fin.val Fin.val
    (fallback g hg.1) (selected Q) := by
  rintro ⟨i,j,z⟩
  rw [← (realBook_spec g η hg pos Q).2.2 i j z]
  constructor
  · rintro ⟨a,eq⟩
    exact (congrArg (fun v : Fin g.numTypes × Fin g.numTargets × Quote (width g η) => (v.1.val,v.2.1.val,v.2.2.val)) eq) ▸ List.get_mem _ a
  · intro mem
    obtain ⟨a,eq⟩ := List.mem_iff_get.mp mem
    refine ⟨a,?_⟩
    exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Prod.ext (Fin.ext (congrArg (fun e : Triple => e.2.1) eq))
      (Fin.ext (congrArg (fun e : Triple => e.2.2) eq)))
end Valid
end GroupMarket

end

-- PrivateRows

section


/- The board machine lists one private record (site, lower cut, upper cut)
per interval. The number of iterations depends on the cut list, even when
the binary grid width is exponentially larger. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.QuotaSweep Kintali.ExactRecovery
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP getP idsP lenP)
private theorem natLtP {A : Type} [BitstringEncoding A] {f g : A → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x < g x)) := by
  simpa only [← decide_not,not_le] using BoundedMachine.notP (combineP b a isPolyTime_leNat)

def positions (xs : List ℕ) := (List.range xs.length).filter fun i => decide (i+1 < xs.length)
theorem positions_eq (xs : List ℕ) : positions xs = List.range (xs.length-1) := by
  unfold positions
  cases h : xs.length with
  | zero => rfl
  | succ n =>
    rw [List.range_succ, List.filter_append]
    have all : (List.range n).filter (fun i => decide (i+1<n+1)) = List.range n := by
      apply List.filter_eq_self.mpr
      intro i h
      simpa using List.mem_range.mp h
    simp

theorem positionsP : IsPolyTime positions :=
  PivotMachine.filterCtx (idsP isPolyTime_id) (natLtP
    (combineP isPolyTime_snd (isPolyTime_const 1) isPolyTime_addNat)
    (lenP isPolyTime_fst))

def privateAt (s : In) (j : ℕ) : List Triple :=
  let xs := cuts s j
  (positions xs).map fun i => (j,xs[i]?.getD 0,xs[i+1]?.getD 0)
def privateRows (s : In) : List Triple := (List.range s.1.1.numTargets).flatMap (privateAt s)

theorem privateAtP : IsPolyTime (fun y : In × ℕ => privateAt y.1 y.2) := by
  have src := isPolyTime_comp (isPolyTime_fst (α:=In × ℕ) (β:=ℕ)) cutsP
  have i := isPolyTime_snd (α:=In × ℕ) (β:=ℕ)
  have hi := combineP i (isPolyTime_const 1) isPolyTime_addNat
  exact isPolyTime_mapCtx (isPolyTime_comp cutsP positionsP)
    (isPolyTime_pair (sndP isPolyTime_fst) (isPolyTime_pair (getP 0 src i) (getP 0 src hi)))

theorem privateRowsP : IsPolyTime privateRows :=
  isPolyTime_flatMapCtx (BudgetPadding.targetIds (fstP (isPolyTime_fst (α:=GameInput × ℚ) (β:=Selection)))) privateAtP

section
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)
def privateCode (h : (Sparse.IntervalGroup (partition hg pos Q))) : Triple := (h.1.val,((partition hg pos Q) h.1).lo h.2,((partition hg pos Q) h.1).hi h.2)

theorem rows_at (j : Fin g.numTargets) : privateAt (Query g η Q) j.val =
    List.ofFn (fun k : Fin ((partition hg pos Q) j).groups => privateCode hg pos Q ⟨j,k⟩) := by
  dsimp only [privateAt]
  rw [positions_eq,← groups_eq hg pos Q j, FlowMachine.range_map]
  congr 1
  funext k
  exact Prod.ext rfl (Prod.ext (cut_get hg pos Q j k.castSucc).symm (cut_get hg pos Q j k.succ).symm)

theorem privateCode_inj : Function.Injective (privateCode hg pos Q) := by
  rintro ⟨j,k⟩ ⟨l,u⟩ eq
  obtain rfl : j=l := Fin.ext (congrArg Prod.fst eq)
  have same := ((partition hg pos Q) j).increasing.injective (show ((partition hg pos Q) j).cut k.castSucc = ((partition hg pos Q) j).cut u.castSucc from congrArg (fun a : Triple => a.2.1) eq)
  exact congrArg (Sigma.mk j) (Fin.castSucc_injective _ same)

theorem mem_privateRows (r : Triple) : r ∈ privateRows (Query g η Q) ↔ ∃ h : (Sparse.IntervalGroup (partition hg pos Q)), privateCode hg pos Q h = r := by
  simp only [privateRows,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨j,hj,mem⟩
    rw [rows_at hg pos Q (⟨j,hj⟩ : Fin g.numTargets),List.mem_ofFn] at mem
    obtain ⟨k,eq⟩ := mem
    exact ⟨⟨⟨j,hj⟩,k⟩,eq⟩
  · rintro ⟨⟨j,k⟩,rfl⟩
    exact ⟨j.val,j.isLt,by rw [rows_at hg pos Q j]; exact List.mem_ofFn.mpr ⟨k,rfl⟩⟩

include hg pos in
theorem privateRows_nodup : (privateRows (Query g η Q)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro j hj
    rw [rows_at hg pos Q (⟨j,List.mem_range.mp hj⟩ : Fin g.numTargets)]
    apply List.nodup_ofFn.mpr
    intro k u eq
    exact Sigma.mk.inj_iff.mp (privateCode_inj hg pos Q eq) |>.2 |>.eq
  · apply List.nodup_range.imp
    intro j l ne r hr hs
    have owner (j) (h : r ∈ privateAt (Query g η Q) j) : r.1 = j := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rfl
    exact ne ((owner j hr).symm.trans (owner l hs))
end
end GroupMarket

end

-- OfferRanks

section


/- Complete binary comparison keys for ordinary real and grouped private bids.
The last component reproduces the companion's encodable-record tie break.
This permits global sorting even for nonincident bids. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.QuotaSweep Kintali.ExactRecovery
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP andP eqP notP)
abbrev Offer := Bool × Triple
abbrev Fields := ℚ × ℕ × ℕ × ℕ
def orderKey (f : Fields) : ℚ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)) := toLex (f.1,toLex (f.2.1,toLex f.2.2))
def fullKey (f : Fields) : Expanded.Key := toLex (↑f.1,toLex (f.2.1,toLex f.2.2))
def repr (r : Triple) := r.2.2-1
def realCost (u : GameInput × ℚ) (r : Triple) := costAt u.1 r.1 r.2.1 ((r.2.2:ℚ)*scale u.1 u.2)
def fields (site : Bool) (u : GameInput × ℚ) (e : Offer) : Fields :=
  let r := e.2
  if e.1 then
    (if site then -(2*(repr r : ℚ)+1) else 0,0,0,2*(2*Nat.pair r.1 (repr r)+1))
  else
    (if site then -(2*(r.2.2:ℚ)) else realCost u r,
      if site then r.1 else r.2.1, if site then 0 else r.2.2,2*(2*Nat.pair r.1 (Nat.pair r.2.1 r.2.2)))

variable {A : Type} [BitstringEncoding A]
private theorem nlt {f g : A → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x<g x)) := by
  simpa only [← decide_not,not_le] using notP (combineP b a isPolyTime_leNat)
private theorem plus {f g : A → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) :
    IsPolyTime (fun x => f x+g x) := combineP a b isPolyTime_addNat
private theorem times {f g : A → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) :
    IsPolyTime (fun x => f x*g x) := combineP a b isPolyTime_mulNat
private theorem pairP {f g : A → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) :
    IsPolyTime (fun x => Nat.pair (f x) (g x)) := by
  simpa only [Nat.pair, decide_eq_true_eq] using isPolyTime_ite (nlt a b)
    (plus (times b b) a) (plus (plus (times a a) a) b)
private theorem costMachine {u : A → GameInput × ℚ} {r : A → Triple} (a : IsPolyTime u) (b : IsPolyTime r) :
    IsPolyTime (fun x => realCost (u x) (r x)) := by
  have g := fstP a
  have pay := getP ((0,0):PayoffPair) (sndP (getP ((0,[]):ℚ × List PayoffPair) (sndP (sndP g)) (fstP b))) (fstP (sndP b))
  have c := PinWalk.mulP (isPolyTime_comp (sndP (sndP b)) isPolyTime_natToRat) (isPolyTime_comp a scaleP)
  exact combineP (isPolyTime_comp (fstP pay) isPolyTime_negRat)
    (PinWalk.mulP (combineP (fstP pay) (sndP pay) isPolyTime_subRat) c) isPolyTime_addRat

theorem fieldsP (site : Bool) {u : A → GameInput × ℚ} {e : A → Offer} (a : IsPolyTime u) (b : IsPolyTime e) :
    IsPolyTime (fun x => fields site (u x) (e x)) := by
  have r := sndP b
  have i := fstP r
  have j := fstP (sndP r)
  have z := sndP (sndP r)
  have k := combineP z (isPolyTime_const 1) isPolyTime_subNat
  have twoN : IsPolyTime (fun _ : A => (2:ℕ)) := isPolyTime_const _
  have twoQ : IsPolyTime (fun _ : A => (2:ℚ)) := isPolyTime_const _
  have pcode := times twoN (plus (times twoN (pairP i k)) (isPolyTime_const 1))
  have rcode := times twoN (times twoN (pairP i (pairP j z)))
  have pk := isPolyTime_comp (combineP (PinWalk.mulP twoQ (isPolyTime_comp k isPolyTime_natToRat)) (isPolyTime_const (1:ℚ)) isPolyTime_addRat) isPolyTime_negRat
  have rk := isPolyTime_comp (PinWalk.mulP twoQ (isPolyTime_comp z isPolyTime_natToRat)) isPolyTime_negRat
  cases site
  · exact isPolyTime_ite (fstP b) (isPolyTime_pair (isPolyTime_const (0:ℚ)) (isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair (isPolyTime_const 0) pcode)))
      (isPolyTime_pair (costMachine a r) (isPolyTime_pair j (isPolyTime_pair z rcode)))
  · exact isPolyTime_ite (fstP b) (isPolyTime_pair pk (isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair (isPolyTime_const 0) pcode)))
      (isPolyTime_pair rk (isPolyTime_pair i (isPolyTime_pair (isPolyTime_const 0) rcode)))

def less (a b : Fields) := decide (orderKey a < orderKey b)
theorem lessP {a b : A → Fields} (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => less (a x) (b x)) := by
  have lt := notP (PinWalk.ratLeP (fstP hb) (fstP ha))
  have eq := combineP (fstP ha) (fstP hb) isPolyTime_eqRat
  let join {a b : A → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) := combineP ha hb isPolyTime_or
  have a := sndP ha
  have b := sndP hb
  have u := sndP a
  have v := sndP b
  have p := join lt (andP eq (join (nlt (fstP a) (fstP b)) (andP (eqP (fstP a) (fstP b))
    (join (nlt (fstP u) (fstP v)) (andP (eqP (fstP u) (fstP v)) (nlt (sndP u) (sndP v)))))))
  convert p using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [less,orderKey,Prod.Lex.lt_iff]

theorem less_iff (a b : Fields) : less a b=true ↔ fullKey a < fullKey b := by
  simp [less,orderKey,fullKey,Prod.Lex.lt_iff]

section
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)
abbrev OfferIndex := Sparse.E (RealIndex (g:=g) (η:=η) Q) (Sparse.IntervalGroup (partition hg pos Q))
def offerCode : OfferIndex hg pos Q → Offer
  | .inl a => (false,(realBook (Query g η Q)).get a)
  | .inr h => (true,privateCode hg pos Q h)
def atSite {B S : Type} : B ⊕ S → Bool | .inl _ => false | .inr _ => true

theorem key_spec (v : Sparse.V (Fin g.numTypes) (Fin g.numTargets) (Sparse.IntervalGroup (partition hg pos Q)))
    (e : OfferIndex hg pos Q) :
    fullKey (fields (atSite v) (g,η) (offerCode hg pos Q e)) =
    Expanded.key (model g) Fin.val Fin.val (((layout hg pos Q)).embedVertex v) (((layout hg pos Q)).embedRecord (bid e)) := by
  have cost (a : RealIndex (g:=g) (η:=η) Q) : realCost (g,η) ((realBook (Query g η Q)).get a) =
      Holdings.quoteCost (model g) (((layout hg pos Q)).real a).1 (((layout hg pos Q)).real a).2.1 (((layout hg pos Q)).real a).2.2 := by
    change costAt g (((layout hg pos Q)).real a).1.val (((layout hg pos Q)).real a).2.1.val (((((layout hg pos Q)).real a).2.2.val : ℚ)*scale g η) = (model g).cost _ _ _
    simp only [costAt,BudgetPadding.pay_eq,scale,price,div_eq_mul_inv,one_mul]
    rfl
  rcases e with a|h
  · cases v <;> simp only [offerCode,fields,atSite,Bool.false_eq_true,↓reduceIte,cost] <;> rfl
  · cases v <;> rfl

theorem less_rank (v : Sparse.V (Fin g.numTypes) (Fin g.numTargets) (Sparse.IntervalGroup (partition hg pos Q)))
    (a b : OfferIndex hg pos Q) :
    less (fields (atSite v) (g,η) (offerCode hg pos Q a)) (fields (atSite v) (g,η) (offerCode hg pos Q b)) = true ↔
      Sparse.rank (model g) Fin.val Fin.val (layout hg pos Q) v (bid a) < Sparse.rank (model g) Fin.val Fin.val (layout hg pos Q) v (bid b) := by
  rw [less_iff,key_spec,key_spec,Sparse.rank_lt_iff,Expanded.rank_lt_iff_key]
end
end GroupMarket

end

-- MarketLists

section


/- A candidate compiler into the exact registered list interface. Rank at a
buyer is the occurrence in the buyer sort. Rank at a site is the occurrence
in the final site sort. Positive dummy slots have no incident bids. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.ExactRecovery
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP idsP lenP getP)
open FixedCoverage (priorAt delta)
abbrev Named := ℕ × Offer
abbrev Ranked := ℕ × Named
def addr {A : Type} (d : A) (xs : List A) := (List.range xs.length).map fun i => (i,xs[i]?.getD d)
theorem addrP {A T : Type} [BitstringEncoding A] [BitstringEncoding T] (d : T) {f : A → List T} (hf : IsPolyTime f) :
    IsPolyTime (fun x => addr d (f x)) :=
  isPolyTime_mapCtx (idsP hf) (isPolyTime_pair isPolyTime_snd (getP d (isPolyTime_comp isPolyTime_fst hf) isPolyTime_snd))
def privateEntries (s : In) : List Named :=
  (addr (0,0,0) (privateRows s)).map fun p => (s.1.1.numTypes+p.1,true,p.2)
def entries (s : In) : List Named :=
  ((realBook s).map fun r => (r.1,false,r)) ++ privateEntries s
def live (s : In) (n : Named) := if n.2.1 then active s.1.1 n.2.2.1 else decide (0 < priorAt s.1.1 n.1)
def siteOf (e : Offer) := if e.1 then e.2.1 else e.2.2.1
def buyerOrder (s : In) := arrange (fun a b : Named => less (fields false s.1 a.2) (fields false s.1 b.2))
  ((entries s).filter (live s))
def orders (s : In) := arrange (fun a b : Ranked => less (fields true s.1 a.2.2) (fields true s.1 b.2.2))
  (addr (0,false,0,0,0) (buyerOrder s))
def privateSupply (s : In) (r : Triple) : ℚ := ((r.2.2-r.2.1 : ℕ) : ℚ) * (scale s.1.1 s.1.2 * scale s.1.1 s.1.2)
def posSlot (a : ℚ) := if decide (0<a) then a else 1
def positiveInverse (q : ℚ) := ((q.den : ℤ) : ℚ) / (q.num.toNat : ℚ)
def rate (g : GameInput) (j : ℕ) := if active g j then positiveInverse (delta g j) else 1
def compile (s : In) : QuotaMarket.Input :=
  let g := s.1.1
  (g.numTypes, (g.2.2.map fun p => posSlot p.1) ++ (privateRows s).map (privateSupply s),
   (List.range g.numTargets).map (rate g), (orders s).map (fun p => (p.2.1,siteOf p.2.2,p.1)),
   scale g s.1.2 * (((sites g).length:ℚ) - (g.1:ℚ)))

variable {A : Type} [BitstringEncoding A]
theorem priorP {g : A → GameInput} {i : A → ℕ} (hg : IsPolyTime g) (hi : IsPolyTime i) :
    IsPolyTime (fun x => priorAt (g x) (i x)) :=
  fstP (getP ((0:ℚ),([]:List PayoffPair)) (sndP (sndP hg)) hi)
theorem siteOfP : IsPolyTime siteOf :=
  isPolyTime_ite isPolyTime_fst (fstP isPolyTime_snd) (fstP (sndP isPolyTime_snd))
theorem entriesP : IsPolyTime entries := by
  have u := isPolyTime_fst (α:=In) (β:=ℕ × Triple)
  have k := lenP (sndP (sndP (fstP (fstP u))))
  have owner := combineP k (fstP isPolyTime_snd) isPolyTime_addNat
  have priv := isPolyTime_mapCtx (addrP (0,0,0) privateRowsP)
    (isPolyTime_pair owner (isPolyTime_pair (isPolyTime_const true) (sndP isPolyTime_snd)))
  exact StaticBook.catP (isPolyTime_comp realBookP (isPolyTime_map (isPolyTime_pair isPolyTime_fst
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id)))) priv

theorem buyerOrderP : IsPolyTime buyerOrder := by
  have s := isPolyTime_fst (α:=In) (β:=Named)
  have n := isPolyTime_snd (α:=In) (β:=Named)
  have g := fstP (fstP s)
  have alive := isPolyTime_ite (fstP (sndP n)) (combineP g (fstP (sndP (sndP n))) activeP)
    (PivotMachine.ltP (isPolyTime_const (0:ℚ)) (priorP g (fstP n)))
  have u := fstP (fstP (isPolyTime_fst (α:=In × Named) (β:=Named)))
  exact arrangeP (PivotMachine.filterCtx entriesP alive)
    (lessP (fieldsP false u (sndP (sndP isPolyTime_fst))) (fieldsP false u (sndP isPolyTime_snd)))

theorem ordersP : IsPolyTime orders := by
  have u := fstP (fstP (isPolyTime_fst (α:=In × Ranked) (β:=Ranked)))
  exact arrangeP (addrP (0,false,0,0,0) buyerOrderP)
    (lessP (fieldsP true u (sndP (sndP (sndP isPolyTime_fst)))) (fieldsP true u (sndP (sndP isPolyTime_snd))))

theorem privateSupplyP : IsPolyTime (fun p : In × Triple => privateSupply p.1 p.2) := by
  have r := isPolyTime_snd (α:=In) (β:=Triple)
  have sz := combineP (sndP (sndP r)) (fstP (sndP r)) isPolyTime_subNat
  have sc := isPolyTime_comp (fstP (isPolyTime_fst (α:=In) (β:=Triple))) scaleP
  exact PinWalk.mulP (isPolyTime_comp sz isPolyTime_natToRat) (PinWalk.mulP sc sc)

theorem compileP : IsPolyTime compile := by
  have g := fstP (isPolyTime_fst (α:=GameInput × ℚ) (β:=Selection))
  have gg := isPolyTime_comp (isPolyTime_fst (α:=In) (β:=ℕ)) g
  have p := getP ((0,0):PayoffPair) (fstP (sndP gg)) isPolyTime_snd
  have gain := combineP (sndP p) (fstP p) isPolyTime_subRat
  have inv : IsPolyTime positiveInverse := isPolyTime_comp (g := fun x : ℤ × ℕ => (x.1:ℚ)/(x.2:ℚ))
    (isPolyTime_pair (isPolyTime_comp isPolyTime_ratDen isPolyTime_natToInt)
      (isPolyTime_comp isPolyTime_ratNum isPolyTime_intToNat)) isPolyTime_divIntRat
  have rates := isPolyTime_mapCtx (BudgetPadding.targetIds g) (isPolyTime_ite
    (combineP gg isPolyTime_snd activeP) (isPolyTime_comp gain inv) (isPolyTime_const (1:ℚ)))
  have buys := sndP (sndP g)
  have q := isPolyTime_fst (α:=ℚ) (β:=List PayoffPair)
  have slot := isPolyTime_ite (PivotMachine.ltP (isPolyTime_const (0:ℚ)) q) q (isPolyTime_const (1:ℚ))
  have bs := StaticBook.catP (isPolyTime_comp buys (isPolyTime_map slot)) (isPolyTime_mapCtx privateRowsP privateSupplyP)
  have row := isPolyTime_id (α:=Ranked)
  have es := isPolyTime_comp ordersP (isPolyTime_map (isPolyTime_pair (fstP (sndP row))
    (isPolyTime_pair (isPolyTime_comp (sndP (sndP row)) siteOfP) (fstP row))))
  have count := isPolyTime_comp (lenP (isPolyTime_comp g sitesP)) isPolyTime_natToRat
  have tar := PinWalk.mulP (isPolyTime_comp isPolyTime_fst scaleP) (combineP count (isPolyTime_comp (fstP g) isPolyTime_natToRat) isPolyTime_subRat)
  exact isPolyTime_pair (lenP buys) (isPolyTime_pair bs (isPolyTime_pair rates (isPolyTime_pair es tar)))
end GroupMarket

end

-- MarketIndices

section


/- Correspondence between actual bid occurrences in the two serialized orders
and the positive-mass, retained ordinary edges in the companion market. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.QuotaSweep Kintali.ExactRecovery
variable {T : Type}

theorem addr_mem (d : T) (xs : List T) (r : ℕ × T) : r ∈ addr d xs ↔
    ∃ i : Fin xs.length, (i.val,xs.get i)=r := by
  rw [addr,FlowMachine.range_map,List.mem_ofFn]
  simp

theorem addr_values (d : T) (xs : List T) : (addr d xs).map Prod.snd = xs := by
  apply List.ext_getElem
  · simp [addr]
  · intro i _ h
    simp [addr,h]

variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)
def slot : Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q)) → ℕ
  | .inl i => i.val
  | .inr h => g.numTypes + (privateRows (Query g η Q)).idxOf (privateCode hg pos Q h)
def named (e : (OfferIndex hg pos Q)) : Named := (slot hg pos Q (((layout hg pos Q)).buyer e),offerCode hg pos Q e)

private theorem rows_mem (h : (Sparse.IntervalGroup (partition hg pos Q))) : privateCode hg pos Q h ∈ privateRows (Query g η Q) :=
  (mem_privateRows hg pos Q _).mpr ⟨h,rfl⟩
theorem slot_inj : Function.Injective (slot hg pos Q) := by
  rintro (i|h) (j|k) eq
  · exact congrArg Sum.inl (Fin.ext eq)
  · change i.val = g.numTypes + _ at eq
    have := i.isLt
    omega
  · change g.numTypes + _ = j.val at eq
    have := j.isLt
    omega
  · change g.numTypes + _ = g.numTypes + _ at eq
    have same := Nat.add_left_cancel eq
    have val (h : (Sparse.IntervalGroup (partition hg pos Q))) : (privateRows (Query g η Q))[(privateRows (Query g η Q)).idxOf (privateCode hg pos Q h)]?.getD (0,0,0)
        = privateCode hg pos Q h := by simp [List.getElem?_idxOf,rows_mem hg pos Q h]
    exact congrArg Sum.inr (privateCode_inj hg pos Q ((val h).symm.trans ((congrArg (fun i : ℕ => (privateRows (Query g η Q))[i]?.getD (0,0,0)) same).trans (val k))))

theorem code_inj : Function.Injective (offerCode hg pos Q) := by
  rintro (a|h) (b|k) eq
  · apply congrArg Sum.inl
    exact List.nodup_iff_injective_get.mp (realBook_spec g η hg pos Q).1 (congrArg Prod.snd eq)
  · cases eq
  · cases eq
  · exact congrArg Sum.inr (privateCode_inj hg pos Q (congrArg Prod.snd eq))
theorem named_inj : Function.Injective (named hg pos Q) :=
  fun _ _ eq => code_inj hg pos Q (congrArg Prod.snd eq)

theorem entries_spec (n : Named) : n ∈ entries (Query g η Q) ↔ ∃ e : (OfferIndex hg pos Q), named hg pos Q e=n := by
  simp only [entries,List.mem_append,List.mem_map,privateEntries]
  constructor
  · rintro (⟨r,mem,rfl⟩ | ⟨p,mem,rfl⟩)
    · obtain ⟨a,rfl⟩ := List.mem_iff_get.mp mem
      exact ⟨.inl a,rfl⟩
    · obtain ⟨i,rfl⟩ := (addr_mem ..).mp mem
      obtain ⟨h,he⟩ := (mem_privateRows hg pos Q _).mp (List.get_mem _ i)
      refine ⟨.inr h,?_⟩
      change (g.numTypes + (privateRows (Query g η Q)).idxOf (privateCode hg pos Q h),true,privateCode hg pos Q h) = _
      rw [he]
      simp only [List.get_eq_getElem, (privateRows_nodup hg pos Q).idxOf_getElem]
  · rintro ⟨a,rfl⟩
    cases a with
    | inl a => exact Or.inl ⟨_,List.get_mem _ a,rfl⟩
    | inr h =>
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (rows_mem hg pos Q h)
      refine Or.inr ⟨_,(addr_mem ..).mpr ⟨i,rfl⟩,?_⟩
      change (g.numTypes + i.val,true,(privateRows (Query g η Q)).get i) = (g.numTypes + (privateRows (Query g η Q)).idxOf _,true,_)
      rw [←hi]
      simp [(privateRows_nodup hg pos Q).idxOf_getElem]

include hg pos in
theorem entries_unique : (entries (Query g η Q)).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨(realBook_spec g η hg pos Q).1.map (fun _ _ h => congrArg (fun n : Named => n.2.2) h),?_,?_⟩
  · unfold privateEntries
    apply List.Nodup.map
    · intro a b eq
      exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst eq)) (congrArg (fun n : Named => n.2.2) eq)
    · unfold addr
      apply List.Nodup.map _ List.nodup_range
      exact fun _ _ h => congrArg Prod.fst h
  · intro a ha b hb eq
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
    exact Bool.false_ne_true (congrArg (fun n : Named => n.2.1) eq)

def issued (e : (OfferIndex hg pos Q)) : Prop := live (Query g η Q) (named hg pos Q e) = true
theorem buyerOrder_spec (n : Named) :
    n ∈ buyerOrder (Query g η Q) ↔ ∃ e : (OfferIndex hg pos Q), issued hg pos Q e ∧ named hg pos Q e=n := by
  rw [buyerOrder,(arrange_perm ..).mem_iff,List.mem_filter,entries_spec hg pos Q]
  constructor
  · rintro ⟨⟨e,rfl⟩,ok⟩; exact ⟨e,ok,rfl⟩
  · rintro ⟨e,ok,rfl⟩; exact ⟨⟨e,rfl⟩,ok⟩

theorem orders_values : ((orders (Query g η Q)).map Prod.snd).Perm (buyerOrder (Query g η Q)) :=
  ((arrange_perm ..).map Prod.snd).trans (addr_values _ _ ▸ List.Perm.refl _)

abbrev Signed := {e : (OfferIndex hg pos Q) // issued hg pos Q e}
def namedAt (i : QuotaMarket.Edge (compile (Query g η Q))) := (orders (Query g η Q)).get ⟨i.val,by simpa [compile,QuotaMarket.bids] using i.isLt⟩

theorem namedAt_spec (i : QuotaMarket.Edge (compile (Query g η Q))) : ∃ e : Signed hg pos Q, named hg pos Q e.val = (namedAt Q i).2 := by
  have mem := List.mem_map_of_mem (f:=Prod.snd) (List.get_mem (orders (Query g η Q)) (⟨i.val,by simpa [compile,QuotaMarket.bids] using i.isLt⟩ : Fin _))
  obtain ⟨e,ok,eq⟩ := (buyerOrder_spec hg pos Q _).mp ((orders_values Q).mem_iff.mp mem)
  exact ⟨⟨e,ok⟩,eq⟩

noncomputable def readEdge (i : QuotaMarket.Edge (compile (Query g η Q))) := (namedAt_spec hg pos Q i).choose
theorem read_spec (i : QuotaMarket.Edge (compile (Query g η Q))) : named hg pos Q (readEdge hg pos Q i).val = (namedAt Q i).2 :=
  (namedAt_spec hg pos Q i).choose_spec

theorem read_bijective : Function.Bijective (readEdge hg pos Q) := by
  have nod : (buyerOrder (Query g η Q)).Nodup := (arrange_perm ..).nodup_iff.mpr ((entries_unique hg pos Q).filter _)
  have no := (orders_values Q).nodup_iff.mpr nod
  constructor
  · intro i j e
    have h := (read_spec hg pos Q i).symm.trans ((congrArg (fun k : Signed hg pos Q => named hg pos Q k.val) e).trans (read_spec hg pos Q j))
    let ij (i : QuotaMarket.Edge (compile (Query g η Q))) : Fin ((orders (Query g η Q)).map Prod.snd).length :=
      ⟨i.val,by simpa [QuotaMarket.bids,compile] using i.isLt⟩
    have v (i : QuotaMarket.Edge (compile (Query g η Q))) : ((orders (Query g η Q)).map Prod.snd).get (ij i) = (namedAt Q i).2 := by simp [ij,namedAt]
    have h' := congrArg Fin.val (List.nodup_iff_injective_get.mp no ((v i).trans (h.trans (v j).symm)))
    exact Fin.ext h'
  · rintro ⟨e,ok⟩
    have m := (orders_values Q).mem_iff.mpr ((buyerOrder_spec hg pos Q _).mpr ⟨e,ok,rfl⟩)
    obtain ⟨a,mem,h⟩ := List.mem_map.mp m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    let j : QuotaMarket.Edge (compile (Query g η Q)) := ⟨i.val,by simp [QuotaMarket.bids,compile]⟩
    exact ⟨j,Subtype.ext (named_inj hg pos Q ((read_spec hg pos Q j).trans h))⟩
end GroupMarket

end

-- SerializedRanks

section


/- Both board preference coordinates agree with the grouped market's rank on
the ordinary bids which occur in the emitted list. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.QuotaSweep Kintali.ExactRecovery
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)

theorem bid_fields (i : QuotaMarket.Edge (compile (Query g η Q))) :
    QuotaMarket.buyer (compile (Query g η Q)) i = slot hg pos Q (((layout hg pos Q)).buyer ((readEdge hg pos Q) i).val) ∧
    QuotaMarket.site (compile (Query g η Q)) i = (((layout hg pos Q)).site ((readEdge hg pos Q) i).val).val ∧ QuotaMarket.rank (compile (Query g η Q)) i = (namedAt Q i).1 := by
  have eq := read_spec hg pos Q i
  have site (a : OfferIndex hg pos Q) : siteOf (offerCode hg pos Q a) = (((layout hg pos Q)).site a).val := by cases a <;> rfl
  have hi : ((QuotaMarket.bids (compile (Query g η Q))).get i) = ((namedAt Q i).2.1,siteOf (namedAt Q i).2.2,(namedAt Q i).1) := by
    change ((orders (Query g η Q)).map _)[i.val] = _
    rw [List.getElem_map]
    rfl
  simp only [QuotaMarket.buyer,QuotaMarket.site,QuotaMarket.rank,hi,←eq]
  exact ⟨rfl,site _,trivial⟩

include hg pos in
private theorem buyer_at (i : QuotaMarket.Edge (compile (Query g η Q))) :
    ∃ k : Fin (buyerOrder (Query g η Q)).length, k.val=QuotaMarket.rank (compile (Query g η Q)) i ∧ (buyerOrder (Query g η Q)).get k = (namedAt Q i).2 := by
  let ii : Fin (orders (Query g η Q)).length := ⟨i.val,by simpa [compile,QuotaMarket.bids] using i.isLt⟩
  have m : (namedAt Q i) ∈ addr (0,false,0,0,0) (buyerOrder (Query g η Q)) := (arrange_perm ..).mem_iff.mp (List.get_mem _ ii)
  obtain ⟨k,eq⟩ := (addr_mem ..).mp m
  exact ⟨k,(congrArg Prod.fst eq).trans (bid_fields hg pos Q i).2.2.symm,congrArg Prod.snd eq⟩

include hg pos in
theorem board_rank_inj : Function.Injective (QuotaMarket.rank (compile (Query g η Q))) := by
  intro i j eq
  obtain ⟨a,ha,va⟩ := buyer_at hg pos Q i
  obtain ⟨b,hb,vb⟩ := buyer_at hg pos Q j
  obtain rfl : a=b := Fin.ext (ha.trans (eq.trans hb.symm))
  apply (read_bijective hg pos Q).injective
  exact Subtype.ext (named_inj hg pos Q ((read_spec hg pos Q i).trans (va.symm.trans (vb.trans (read_spec hg pos Q j).symm))))

private theorem pos_of_lt {T S : Type} [LinearOrder S] (f : T → S) {xs : List T}
    (ord : xs.Pairwise fun a b => f a ≤ f b) {i j : Fin xs.length} (h : f (xs.get i) < f (xs.get j)) : i.val<j.val := by
  rcases lt_trichotomy i j with yes | rfl | no
  · exact yes
  · exact (lt_irrefl _ h).elim
  · exact (not_lt_of_ge (ord.rel_get_of_lt no) h).elim

theorem board_preference (i j : QuotaMarket.Edge (compile (Query g η Q))) (v : (Sparse.V (Fin g.numTypes) (Fin g.numTargets) (Sparse.IntervalGroup (partition hg pos Q)))) :
    Sparse.rank (model g) Fin.val Fin.val (layout hg pos Q) v (bid ((readEdge hg pos Q) i).val) <
        Sparse.rank (model g) Fin.val Fin.val (layout hg pos Q) v (bid ((readEdge hg pos Q) j).val) →
    if atSite v then i.val<j.val else QuotaMarket.rank (compile (Query g η Q)) i < QuotaMarket.rank (compile (Query g η Q)) j := by
  intro before
  have cmp := (less_rank hg pos Q v _ _).mpr before
  have proj (i : QuotaMarket.Edge (compile (Query g η Q))) : offerCode hg pos Q ((readEdge hg pos Q) i).val = (namedAt Q i).2.2 := congrArg Prod.snd (read_spec hg pos Q i)
  rw [proj,proj] at cmp
  rcases v with b|j'
  · obtain ⟨m,hm,vm⟩ := buyer_at hg pos Q i
    obtain ⟨n,hn,vn⟩ := buyer_at hg pos Q j
    change QuotaMarket.rank (compile (Query g η Q)) i < QuotaMarket.rank (compile (Query g η Q)) j
    rw [←hm,←hn]
    let f (p : Named) := orderKey (fields false (Query g η Q).1 p.2)
    apply pos_of_lt f (arrange_order f _) (i:=m) (j:=n)
    change orderKey (fields false _ ((buyerOrder (Query g η Q)).get m).2) < orderKey (fields false _ ((buyerOrder (Query g η Q)).get n).2)
    rw [vm,vn]
    exact of_decide_eq_true cmp
  · let ix (i : QuotaMarket.Edge (compile (Query g η Q))) : Fin (orders (Query g η Q)).length := ⟨i.val,by simpa [compile,QuotaMarket.bids] using i.isLt⟩
    let f (p : Ranked) := orderKey (fields true (Query g η Q).1 p.2.2)
    apply pos_of_lt f (arrange_order f _) (i:=ix i) (j:=ix j)
    exact of_decide_eq_true cmp
end GroupMarket

end

-- ContactExpansion

section


/- Apply Kintali's grouped-contact expansion to the partitions computed from
the board input. The budget equality here is the purchased-private-mass
condition of the list interface, transported to the indexed coarse bids. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.ExactRecovery Kintali.QuotaSweep BigOperators
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0 < η) (Q : Selection)
abbrev Coarse := Sparse.R (Fin g.numTypes) (Fin g.numTargets) (RealIndex (g:=g) (η:=η) Q) (Sparse.IntervalGroup (partition hg pos Q))
abbrev CoarseStable (t : ℚ) (x : Coarse hg pos Q → ℚ) :=
  ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).market.StableOn ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).retainedRecords (Book.quota (Expanded.siteRate (model g)) (Sparse.mass (model g) (scale g η) (layout hg pos Q)) t) x
def capacityCount (g : GameInput) : ℚ :=
  ∑ j : Fin g.numTargets, if 0 < (model g).gain j then (1:ℚ) else 0

theorem site_balance {t : ℚ} {x : Coarse hg pos Q → ℚ} (st : CoarseStable hg pos Q t x) (j : Fin g.numTargets) :
    (scale g η) * Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) x j + (∑ k : Fin ((partition hg pos Q) j).groups, x (bid (.inr ⟨j,k⟩))) =
      (scale g η) * (if 0 < ((model g)).gain j then (1:ℚ) else 0) := by
  obtain ⟨grid,hs,-⟩ := grid_parameters g hg pos
  have hb (h : (Sparse.IntervalGroup (partition hg pos Q))) : x (bid (.inr h)) + x (outside (.inr h)) = Sparse.mass (model g) (scale g η) (layout hg pos Q) (.inr h) := by
    have eq := ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).buyer_balance st (.inr h)
    change (∑ e : Sparse.E _ _, if ((layout hg pos Q)).buyer e = Sum.inr h then x (bid e) else 0) + _ = _ at eq
    simpa [Fintype.sum_sum_type,Sparse.Layout.buyer] using eq
  have bal := Finset.sum_congr (s₁:=Finset.univ) rfl (fun k _ => hb ⟨j,k⟩)
  rw [Finset.sum_add_distrib] at bal
  have out : Sparse.siteOutside (layout hg pos Q) x j = ∑ k : Fin ((partition hg pos Q) j).groups, x (outside (.inr ⟨j,k⟩)) := by
    change (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), if h.1=j then x (outside (.inr h)) else 0) = _
    rw [Fintype.sum_sigma,Finset.sum_eq_single j]
    · simp
    · intro a _ ne; simp [ne]
    · simp
  by_cases act : 0 < ((model g)).gain j
  · have mass : (∑ k : Fin ((partition hg pos Q) j).groups, Sparse.mass (model g) (scale g η) (layout hg pos Q) (.inr ⟨j,k⟩)) = (scale g η) := by
      change (∑ k, if 0 < ((model g)).gain j then (((partition hg pos Q) j).size k : ℚ) * ((scale g η)/(width g η)) else 0) = (scale g η)
      have sizes : (∑ k, (((partition hg pos Q) j).size k : ℚ)) = ((width g η) : ℚ) := by exact_mod_cast ((partition hg pos Q) j).size_sum
      simp only [act,↓reduceIte,← Finset.sum_mul,sizes]
      field_simp [show ((width g η) : ℚ) ≠ 0 by exact_mod_cast grid.ne']
    rw [mass] at bal
    simp only [Sparse.siteCoverage,act,↓reduceIte,mul_one,out]
    field_simp [hs.ne']
    linarith
  · have zero (k : Fin ((partition hg pos Q) j).groups) : x (bid (.inr ⟨j,k⟩)) = 0 := by
      have e := hb ⟨j,k⟩
      change _ + _ = (if 0 < ((model g)).gain j then _ else 0) at e
      rw [if_neg act] at e
      linarith [st.nonneg (bid (.inr ⟨j,k⟩)), st.nonneg (outside (.inr ⟨j,k⟩))]
    simp [Sparse.siteCoverage,act,zero]

theorem budget_of_purchases {t : ℚ} {x : Coarse hg pos Q → ℚ} (st : CoarseStable hg pos Q t x)
    (purchases : (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), x (bid (.inr h))) = (scale g η) * (capacityCount g - g.1)) :
    (∑ j, Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) x j) = g.1 := by
  have hs := (grid_parameters g hg pos).2.1
  have hj := site_balance hg pos Q st
  have all := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => hj j)
  rw [Fintype.sum_sigma] at purchases
  rw [Finset.sum_add_distrib,← Finset.mul_sum, purchases,← Finset.mul_sum] at all
  change _ = (scale g η) * capacityCount g at all
  apply (mul_left_cancel₀ hs.ne' : ∀ {a b : ℚ}, (scale g η)*a = (scale g η)*b → a=b)
  linear_combination all

theorem expand_contact {t : ℚ} {x : Coarse hg pos Q → ℚ} (press : 0 ≤ t) (st : CoarseStable hg pos Q t x)
    (purchases : (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), x (bid (.inr h))) = (scale g η) * (capacityCount g - g.1)) :
    let X := Sparse.expandedAllocation (model g) (scale g η) (layout hg pos Q) (Sparse.intervalGroups (partition hg pos Q)) x
    let C := Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) x
    Expanded.Stable (model g) Fin.val Fin.val (fallback g hg.1) (selected Q) (scale g η) t X ∧
    (∑ j, (Expanded.holdings X).physical (model g) (scale g η) j) = g.1 ∧
    C = (Expanded.holdings X).physical (model g) (scale g η) ∧
    ∀ i j (z : Quote (width g η)), 0 < ((model g)).gain j →
      (Sparse.buyerAcceptsQuote (model g) Fin.val Fin.val (layout hg pos Q) x i j z = true ↔
        (Expanded.market (model g) Fin.val Fin.val).Accepts X (.inl (.inl i)) (bid (Expanded.realBid i j z))) ∧
      (Sparse.siteAcceptsQuote C Fin.val (layout hg pos Q) x i j z = true ↔
        (Expanded.market (model g) Fin.val Fin.val).Accepts X (.inr j) (bid (Expanded.realBid i j z))) := by
  dsimp only
  obtain ⟨grid,hs,-⟩ := grid_parameters g hg pos
  have geo := geometry hg pos Q
  have listed := lists_real hg pos Q
  have stable := Sparse.expanded_stable geo listed hs.le st
  have cov := funext (Sparse.siteCoverage_eq_physical geo listed grid hs st)
  have budget := budget_of_purchases hg pos Q st purchases
  rw [cov] at budget
  have outsideMin (i : Fin g.numTypes) (j : Fin g.numTargets) :
      Holdings.outsideCost (model g) (fallback g hg.1) i ≤ ((model g)).cost i j (Holdings.endpoint (model g) j) := by
    let _ : Nonempty (Fin g.numTargets) := ⟨⟨0,hg.1⟩⟩
    exact outsideTarget_min _ _ _
  have contact := Expanded.stableContact stable grid hs press outsideMin budget
  have rep := Sparse.represents_expandedAllocation (model g) (scale g η) (layout hg pos Q) (Sparse.intervalGroups (partition hg pos Q)) x
  exact ⟨stable,budget,cov,fun i j z act => ⟨Sparse.buyerAcceptsQuote_iff (model g) Fin.val Fin.val rep i j z,
    Sparse.siteAcceptsQuote_iff Fin.val Fin.val Fin.val_injective rep contact _ cov i j act z⟩⟩
end GroupMarket

end

-- MarketCapacity

section


/- Shared finite-index transport and quota identities for the emitted lists. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.QuotaSweep Kintali.ExactRecovery BigOperators
open QuotaMarket (buys rates buyer)
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)

noncomputable def matching : QuotaMarket.Edge (compile (Query g η Q)) ≃ Signed hg pos Q := Equiv.ofBijective _ (read_bijective hg pos Q)

theorem sum_issued (f : (OfferIndex hg pos Q) → ℚ) (zero : ∀ e, ¬issued hg pos Q e → f e=0) :
    (∑ i : QuotaMarket.Edge (compile (Query g η Q)), f ((readEdge hg pos Q) i).val) = ∑ e, f e := by
  classical
  have iso := (matching hg pos Q).sum_comp (fun y => f y.val)
  have split := Fintype.sum_subtype_add_sum_subtype (issued hg pos Q) f
  have nils : (∑ y : {e : (OfferIndex hg pos Q) // ¬issued hg pos Q e}, f y.val) = 0 := Finset.sum_eq_zero fun y _ => zero y.val y.property
  rw [nils,add_zero] at split
  exact iso.trans split

theorem private_get (h : (Sparse.IntervalGroup (partition hg pos Q))) : (buys (compile (Query g η Q)))[slot hg pos Q (.inr h)]?.getD 0 =
    privateSupply (Query g η Q) (privateCode hg pos Q h) := by
  let r := privateCode hg pos Q h
  have mem : r ∈ privateRows (Query g η Q) := (mem_privateRows hg pos Q r).mpr ⟨h,rfl⟩
  change (_ ++ (privateRows (Query g η Q)).map (privateSupply (Query g η Q)))[g.numTypes+(privateRows (Query g η Q)).idxOf r]?.getD 0 = _
  rw [List.getElem?_append_right (by simp [GameInput.numTypes])]
  simp [GameInput.numTypes,List.getElem?_idxOf mem,r]

theorem real_get (i : Fin g.numTypes) : (buys (compile (Query g η Q)))[slot hg pos Q (.inl i)]?.getD 0 = posSlot (g.prior i) := by
  change (_ ++ (privateRows (Query g η Q)).map _)[i.val]?.getD 0 = _
  rw [List.getElem?_append_left (by rw [List.length_map]; exact i.isLt)]
  change ((g.2.2.map (fun p => posSlot p.1))[i.val]?).getD 0 = _
  simp [GameInput.prior,List.getElem?_eq_getElem i.isLt]
  rfl

theorem private_value (h : (Sparse.IntervalGroup (partition hg pos Q))) : privateSupply (Query g η Q) (privateCode hg pos Q h) =
    ((((partition hg pos Q) h.1).size h.2 : ℕ) : ℚ) * ((scale g η) / (width g η)) := by
  simp only [privateSupply,privateCode,QuotePartition.size,scale,div_eq_mul_inv,one_mul]

theorem issued_real (a : RealIndex (g:=g) (η:=η) Q) : issued hg pos Q (.inl a) ↔ 0 < ((model g)).prior (((layout hg pos Q)).real a).1 := by
  change decide (0 < FixedCoverage.priorAt g (((layout hg pos Q)).real a).1.val) = true ↔ _
  rw [FixedCoverage.prior_eq,decide_eq_true_eq]
  rfl
theorem issued_private (h : (Sparse.IntervalGroup (partition hg pos Q))) : issued hg pos Q (.inr h) ↔ 0 < ((model g)).gain h.1 := by
  change active g h.1.val=true ↔ _
  rw [active_fin,decide_eq_true_eq]

theorem target_count (g : GameInput) : ((sites g).length : ℚ) = capacityCount g := by
  let f := fun j : Fin g.numTargets => 0 < (model g).gain j
  have nd : ((model g).positiveTargets).Nodup := (List.nodup_finRange _).filter _
  have eq : (model g).positiveTargets.toFinset = Finset.univ.filter f := by ext i; simp [Game.positiveTargets,f]
  rw [sites_eq,List.length_map,← List.toFinset_card_of_nodup nd,eq]
  simp [capacityCount,f]

theorem private_total : (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), (Sparse.mass (model g) (scale g η) (layout hg pos Q)) (.inr h)) = (scale g η) * capacityCount g := by
  obtain ⟨grid,hs,-⟩ := grid_parameters g hg pos
  rw [Fintype.sum_sigma,capacityCount,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ k : Fin ((partition hg pos Q) j).groups, if 0 < ((model g)).gain j then (((partition hg pos Q) j).size k : ℚ)*((scale g η)/(width g η)) else 0) = _
  by_cases act : 0 < ((model g)).gain j
  · have sizes : (∑ k, (((partition hg pos Q) j).size k : ℚ)) = ((width g η) : ℚ) := by exact_mod_cast ((partition hg pos Q) j).size_sum
    simp only [act,↓reduceIte,mul_one,← Finset.sum_mul,sizes]
    field_simp [show ((width g η) : ℚ) ≠ 0 by exact_mod_cast grid.ne']
  · simp [act]

theorem flag (e : (OfferIndex hg pos Q)) : (g.numTypes ≤ slot hg pos Q (((layout hg pos Q)).buyer e)) ↔ e.isRight := by
  cases e with
  | inl a => exact iff_of_false (Nat.not_le.mpr (((layout hg pos Q)).real a).1.isLt) Bool.false_ne_true
  | inr h => exact iff_of_true (Nat.le_add_right ..) rfl

theorem mass_list (e : (OfferIndex hg pos Q)) (ok : issued hg pos Q e) :
    (buys (compile (Query g η Q)))[slot hg pos Q (((layout hg pos Q)).buyer e)]?.getD 0 = (Sparse.mass (model g) (scale g η) (layout hg pos Q)) (((layout hg pos Q)).buyer e) := by
  cases e with
  | inl a =>
    rw [show ((layout hg pos Q)).buyer (.inl a)=Sum.inl (((layout hg pos Q)).real a).1 from rfl,real_get]
    have yes := (issued_real hg pos Q a).mp ok
    exact if_pos (decide_eq_true yes)
  | inr h =>
    rw [show ((layout hg pos Q)).buyer (.inr h)=Sum.inr h from rfl,private_get,private_value]
    exact (if_pos ((issued_private hg pos Q h).mp ok)).symm

include hg pos in
theorem private_sum_list : (∑ i : QuotaMarket.Edge (compile (Query g η Q)), if (compile (Query g η Q)).1 ≤ buyer (compile (Query g η Q)) i then (buys (compile (Query g η Q)))[buyer (compile (Query g η Q)) i]?.getD 0 else 0) = (scale g η) * capacityCount g := by
  let f (e : (OfferIndex hg pos Q)) : ℚ := if e.isRight then (Sparse.mass (model g) (scale g η) (layout hg pos Q)) (((layout hg pos Q)).buyer e) else 0
  calc
    _ = ∑ i : QuotaMarket.Edge (compile (Query g η Q)), f ((readEdge hg pos Q) i).val := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(bid_fields hg pos Q i).1,mass_list hg pos Q _ ((readEdge hg pos Q) i).property]
      change (if g.numTypes ≤ _ then _ else 0) = _
      simp only [f,flag hg pos Q]
    _ = ∑ e, f e := sum_issued hg pos Q f (by
      rintro (a|h) no
      · rfl
      · have dead := fun yes => no ((issued_private hg pos Q h).mpr yes)
        exact if_neg dead)
    _ = _ := by simp [f,Fintype.sum_sum_type,Sparse.Layout.buyer,private_total hg pos Q]
end GroupMarket

end

-- ValidCompiler

section


/- Strictly positive list slots, distinct ordinary ranks and the interior private budget. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.QuotaSweep Kintali.ExactRecovery BigOperators
open QuotaMarket (buys rates buyer)
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)

theorem inv_correct {q : ℚ} (h : 0 ≤ q) : positiveInverse q = q⁻¹ := by
  have hn := Rat.num_nonneg.mpr h
  have hn' : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
  calc
    _ = (q.den : ℚ)/(q.num:ℚ) := by simp [positiveInverse,hn']
    _ = ((q.num : ℚ)/q.den)⁻¹ := (inv_div ..).symm
    _ = _ := by rw [Rat.num_div_den]

theorem rate_get (j : Fin g.numTargets) : (rates (compile (Query g η Q)))[j.val]?.getD 0 =
    if 0 < ((model g)).gain j then (((model g)).gain j)⁻¹ else 1 := by
  change (((List.range g.numTargets).map (rate g))[j.val]?).getD 0 = _
  simp only [FlowMachine.range_map,List.getElem?_ofFn,j.isLt,↓reduceDIte,Option.getD_some]
  simp only [rate,active_fin,decide_eq_true_eq]
  have d : FixedCoverage.delta g j = ((model g)).gain j := FixedCoverage.delta_eq g j
  rw [d]
  split
  · exact inv_correct (le_of_lt ‹_›)
  · rfl

theorem slot_lt (b : Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q))) : slot hg pos Q b < (buys (compile (Query g η Q))).length := by
  have len : (buys (compile (Query g η Q))).length=g.numTypes+(privateRows (Query g η Q)).length := by simp [buys,compile,GameInput.numTypes]
  rw [len]
  cases b with
  | inl i => exact lt_of_lt_of_le i.isLt (Nat.le_add_right ..)
  | inr h =>
    apply Nat.add_lt_add_left
    exact List.idxOf_lt_length_of_mem ((mem_privateRows hg pos Q _).mpr ⟨h,rfl⟩)

include hg pos in
theorem valid_compiler (nd : ¬((model g)).DirectCase) : QuotaMarket.Valid (compile (Query g η Q)) := by
  obtain ⟨grid,hs,-⟩ := grid_parameters g hg pos
  have bounds : 0 < g.1 ∧ g.1 < (sites g).length := by
    rw [sites_eq,List.length_map]
    change ¬(g.1=0 ∨ g.1=g.numTargets ∨ ((model g)).positiveTargets.length ≤ g.1) at nd
    omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a m
    change a ∈ List.map _ _ ++ List.map _ _ at m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
      by_cases yes : 0<p.1 <;> simp [posSlot,yes]
    · obtain ⟨r,inside,rfl⟩ := List.mem_map.mp m
      obtain ⟨h,rfl⟩ := (mem_privateRows hg pos Q r).mp inside
      rw [private_value hg pos Q]
      apply mul_pos _ (div_pos hs (by exact_mod_cast grid))
      exact_mod_cast Nat.sub_pos_of_lt (((partition hg pos Q) h.1).lo_lt_hi h.2)
  · intro a mem
    change a ∈ (List.range g.numTargets).map _ at mem
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp mem
    let k : Fin g.numTargets := ⟨j,List.mem_range.mp m⟩
    change 0 < rate g k.val
    simp only [rate,active_fin,decide_eq_true_eq,show FixedCoverage.delta g k=((model g)).gain k from FixedCoverage.delta_eq g k]
    split
    · exact (inv_correct (le_of_lt ‹_›)).symm ▸ inv_pos.mpr ‹_›
    · exact zero_lt_one
  · intro i
    have eq := bid_fields hg pos Q i
    rw [eq.1,eq.2.1]
    exact ⟨slot_lt hg pos Q _,by simp [rates,compile]⟩
  · intro i j diff owner
    refine ⟨fun eq => diff (board_rank_inj hg pos Q eq),?_⟩
    rw [(bid_fields hg pos Q i).1,(bid_fields hg pos Q j).1] at owner
    have same := slot_inj hg pos Q owner
    rw [(bid_fields hg pos Q i).1]
    cases ei : ((readEdge hg pos Q) i).val with
    | inl a => exact (((layout hg pos Q)).real a).1.isLt
    | inr h =>
      exfalso
      cases ej : ((readEdge hg pos Q) j).val with
      | inl a => rw [ei,ej] at same; contradiction
      | inr k =>
        have eq : h=k := Sum.inr.inj (by simpa only [ei,ej,Sparse.Layout.buyer] using same : (Sum.inr h : Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q)))=.inr k)
        exact diff ((read_bijective hg pos Q).injective (Subtype.ext (ei.trans ((congrArg Sum.inr eq).trans ej.symm))))
  · exact mul_pos hs (sub_pos.mpr (by exact_mod_cast bounds.2))
  · rw [private_sum_list hg pos Q,← target_count]
    change (scale g η)*(_-_) < (scale g η)*_
    exact mul_lt_mul_of_pos_left (sub_lt_self _ (by exact_mod_cast bounds.1)) hs
end GroupMarket

end

-- FlatLift

section


/- Pull back every flat stable contact, extending discarded zero-mass bids
by zero and reconstructing the true outside and vacancy holdings. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.QuotaSweep Kintali.ExactRecovery BigOperators
open QuotaMarket (buys rates buyer site edgeVal)
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)

section
open Classical in
noncomputable def pulled (a : List ℚ) (e : (OfferIndex hg pos Q)) : ℚ :=
  if h : issued hg pos Q e then edgeVal a ((matching hg pos Q).symm ⟨e,h⟩) else 0
theorem pulled_read (a : List ℚ) (i : QuotaMarket.Edge (compile (Query g η Q))) : pulled hg pos Q a ((readEdge hg pos Q) i).val = edgeVal a i := by
  simp only [pulled,dif_pos ((readEdge hg pos Q) i).property]
  exact congrArg (edgeVal a) ((matching hg pos Q).symm_apply_apply i)
theorem pulled_dead (a : List ℚ) (e : (OfferIndex hg pos Q)) (no : ¬issued hg pos Q e) : pulled hg pos Q a e=0 := dif_neg no
noncomputable def allocation (t : ℚ) (a : List ℚ) : Coarse hg pos Q → ℚ
  | .inl e => pulled hg pos Q a e
  | .inr (.inl b) => (Sparse.mass (model g) (scale g η) (layout hg pos Q)) b - spent (z:=(compile (Query g η Q))) a (slot hg pos Q b)
  | .inr (.inr j) => t*Expanded.siteRate (model g) j - sold (z:=(compile (Query g η Q))) a j.val

theorem site_active (e : (OfferIndex hg pos Q)) (ok : issued hg pos Q e) : 0 < ((model g)).gain (((layout hg pos Q)).site e) := by
  cases e with
  | inr h => exact (issued_private hg pos Q h).mp ok
  | inl a =>
    have h := (lists_real hg pos Q (((layout hg pos Q)).real a)).mp ⟨a,rfl⟩
    exact ((Expanded.retained_real ..).mp h).1.1

theorem grouped_spent (a : List ℚ) (b : (Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q)))) :
    (∑ e : (OfferIndex hg pos Q), if ((layout hg pos Q)).buyer e=b then pulled hg pos Q a e else 0) = spent (z:=(compile (Query g η Q))) a (slot hg pos Q b) := by
  rw [← sum_issued hg pos Q _ (fun e no => by simp [pulled_dead hg pos Q a e no])]
  apply Finset.sum_congr rfl
  intro i _
  rw [pulled_read,(bid_fields hg pos Q i).1]
  simp only [(slot_inj hg pos Q).eq_iff]

theorem grouped_sold (a : List ℚ) (j : Fin g.numTargets) :
    (∑ e : (OfferIndex hg pos Q), if ((layout hg pos Q)).site e=j then pulled hg pos Q a e else 0) = sold (z:=(compile (Query g η Q))) a j.val := by
  rw [← sum_issued hg pos Q _ (fun e no => by simp [pulled_dead hg pos Q a e no])]
  apply Finset.sum_congr rfl
  intro i _
  rw [pulled_read,(bid_fields hg pos Q i).2.1]
  simp only [Fin.val_inj]

theorem grouped_purchases {t : ℚ} {a : List ℚ} (c : FlatContact (compile (Query g η Q)) t a) :
    (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), allocation hg pos Q t a (bid (.inr h))) = (scale g η)*(capacityCount g - g.1) := by
  let f (e : (OfferIndex hg pos Q)) := if e.isRight then pulled hg pos Q a e else 0
  have paid : (∑ e, f e) = ∑ i : QuotaMarket.Edge (compile (Query g η Q)), if (compile (Query g η Q)).1 ≤ buyer (compile (Query g η Q)) i then edgeVal a i else 0 := by
    rw [← sum_issued hg pos Q _ (fun e no => by simp [f,pulled_dead hg pos Q a e no])]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,pulled_read,(bid_fields hg pos Q i).1]
    change (if _ then _ else _) = if g.numTypes ≤ _ then _ else _
    simp only [flag hg pos Q]
  have budget := paid.trans c.2.2.2.2.1
  change (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), pulled hg pos Q a (.inr h)) = _
  simpa [f,Fintype.sum_sum_type,QuotaMarket.target,compile,target_count] using budget

private theorem mass_nonneg (b : (Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q)))) : 0 ≤ (Sparse.mass (model g) (scale g η) (layout hg pos Q)) b := by
  cases b with
  | inl i => exact (model_valid hg).prior_nonneg i
  | inr h =>
    change 0 ≤ if 0 < ((model g)).gain h.1 then (((partition hg pos Q) h.1).size h.2:ℚ)*((scale g η) / width g η) else 0
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (grid_parameters g hg pos).2.1.le (Nat.cast_nonneg _))
    · rfl

private theorem bought_nonneg {t a} (c : FlatContact (compile (Query g η Q)) t a) (e : (OfferIndex hg pos Q)) : 0 ≤ pulled hg pos Q a e := by
  unfold pulled
  split
  · exact c.2.1 _
  · rfl

private theorem spend_bound {t a} (c : FlatContact (compile (Query g η Q)) t a) (b : (Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q)))) :
    spent (z:=(compile (Query g η Q))) a (slot hg pos Q b) ≤ (Sparse.mass (model g) (scale g η) (layout hg pos Q)) b := by
  by_cases used : ∃ i : QuotaMarket.Edge (compile (Query g η Q)), ((layout hg pos Q)).buyer ((readEdge hg pos Q) i).val=b
  · obtain ⟨i,rfl⟩ := used
    exact (c.2.2.1 _).trans_eq (mass_list hg pos Q _ ((readEdge hg pos Q) i).property)
  · have zero : spent (z:=(compile (Query g η Q))) a (slot hg pos Q b)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [(bid_fields hg pos Q i).1,if_neg (fun eq => used ⟨i,slot_inj hg pos Q eq⟩)]
    rw [zero]
    exact mass_nonneg hg pos Q b

include hg pos in
private theorem sale_bound {t a} (c : FlatContact (compile (Query g η Q)) t a) (j : Fin g.numTargets) :
    sold (z:=(compile (Query g η Q))) a j.val ≤ t*Expanded.siteRate (model g) j := by
  by_cases act : 0 < ((model g)).gain j
  · have h := c.2.2.2.1 j.val
    change sold (z:=(compile (Query g η Q))) a j.val ≤ t*(rates (compile (Query g η Q)))[j.val]?.getD 0 at h
    simpa only [rate_get Q j,act,↓reduceIte,Expanded.siteRate,one_div] using h
  · have zero : sold (z:=(compile (Query g η Q))) a j.val=0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply if_neg
      intro eq
      rw [(bid_fields hg pos Q i).2.1] at eq
      exact act ((Fin.ext eq : ((layout hg pos Q)).site ((readEdge hg pos Q) i).val=j) ▸ site_active hg pos Q _ ((readEdge hg pos Q) i).property)
    simp [zero,Expanded.siteRate,act]

theorem lifted_stable {t a} (c : FlatContact (compile (Query g η Q)) t a) : CoarseStable hg pos Q t (allocation hg pos Q t a) := by
  let x := allocation hg pos Q t a
  have nonneg : ∀ r, 0 ≤ x r := by
    rintro (e|b|j)
    · exact bought_nonneg hg pos Q c e
    · exact sub_nonneg.mpr (spend_bound hg pos Q c b)
    · exact sub_nonneg.mpr (sale_bound hg pos Q c j)
  refine ⟨nonneg,?_,?_,?_⟩
  · rintro (b|j)
    · change (∑ r : Coarse hg pos Q, if Sum.inl b ∈ ((layout hg pos Q)).ends r then x r else 0) = (Sparse.mass (model g) (scale g η) (layout hg pos Q)) b
      have eq := grouped_spent hg pos Q a b
      simp only [Fintype.sum_sum_type] at eq
      simp [Fintype.sum_sum_type,Sparse.Layout.ends,x,allocation,eq_comm (a:=b)]
      linarith
    · change (∑ r : Coarse hg pos Q, if Sum.inr j ∈ ((layout hg pos Q)).ends r then x r else 0) = Expanded.siteRate (model g) j*t
      have eq := grouped_sold hg pos Q a j
      simp only [Fintype.sum_sum_type] at eq
      simp [Fintype.sum_sum_type,Sparse.Layout.ends,x,allocation,eq_comm (a:=j)]
      linarith
  · rintro ((a'|h)|v) deg positive
    · exact ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).mem_retainedRecords.mpr (Sparse.real_retained ..)
    · apply ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).mem_retainedRecords.mpr
      apply (Sparse.group_retained ..).mpr
      by_contra dead
      exact positive.ne' (pulled_dead hg pos Q a _ (fun ok => dead ((issued_private hg pos Q h).mp ok)))
    · change (((layout hg pos Q)).ends (.inr v)).card=2 at deg
      simp [Sparse.Layout.ends] at deg
  · intro r ret block
    obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp ret
    have leftEnd := block.2 (.inl (((layout hg pos Q)).buyer e)) (by simp [Sparse.book,Sparse.market,Sparse.Layout.ends])
    have rightEnd := block.2 (.inr (((layout hg pos Q)).site e)) (by simp [Sparse.book,Sparse.market,Sparse.Layout.ends])
    have buyerReject (i : QuotaMarket.Edge (compile (Query g η Q))) (ei : ((readEdge hg pos Q) i).val=e)
        (full : spent (z:=(compile (Query g η Q))) a (buyer (compile (Query g η Q)) i) = (buys (compile (Query g η Q)))[buyer (compile (Query g η Q)) i]?.getD 0)
        (worse : ∀ j : QuotaMarket.Edge (compile (Query g η Q)), buyer (compile (Query g η Q)) j=buyer (compile (Query g η Q)) i → QuotaMarket.rank (compile (Query g η Q)) i<QuotaMarket.rank (compile (Query g η Q)) j → edgeVal a j=0) : False := by
      obtain ⟨r,inc,prio,hp⟩ := leftEnd
      rcases r with f|v
      · change (Sum.inl (((layout hg pos Q)).buyer e)) ∈ ((layout hg pos Q)).ends (.inl f) at inc
        have same : ((layout hg pos Q)).buyer e=((layout hg pos Q)).buyer f := by simpa [Sparse.Layout.ends] using inc
        by_cases ok : issued hg pos Q f
        · obtain ⟨j,hj⟩ := (read_bijective hg pos Q).surjective ⟨f,ok⟩
          have ej : ((readEdge hg pos Q) j).val=f := congrArg Subtype.val hj
          have pref := board_preference hg pos Q i j (.inl (((layout hg pos Q)).buyer e)) (by rw [ei,ej]; exact prio)
          have val := worse j (by rw [(bid_fields hg pos Q j).1,(bid_fields hg pos Q i).1,ei,ej,same]) pref
          exact hp.ne' (show pulled hg pos Q a f=0 by rw [←ej,pulled_read]; exact val)
        · exact hp.ne' (pulled_dead hg pos Q a f ok)
      · have same : Sum.inl (((layout hg pos Q)).buyer e)=v := by simpa [Sparse.Layout.ends] using (show _ ∈ ((layout hg pos Q)).ends (.inr v) from inc)
        subst v
        rw [(bid_fields hg pos Q i).1,mass_list hg pos Q _ ((readEdge hg pos Q) i).property,ei] at full
        exact hp.ne' (sub_eq_zero.mpr full.symm)
    by_cases ok : issued hg pos Q e
    · obtain ⟨i,hi⟩ := (read_bijective hg pos Q).surjective ⟨e,ok⟩
      have ei := congrArg Subtype.val hi
      rcases c.2.2.2.2.2 i with ⟨full,worse⟩|⟨full,worse⟩
      · exact buyerReject i ei full worse
      · obtain ⟨r,inc,prio,hp⟩ := rightEnd
        rcases r with f|v
        · have same : ((layout hg pos Q)).site e=((layout hg pos Q)).site f := by simpa [Sparse.Layout.ends] using (show _ ∈ ((layout hg pos Q)).ends (.inl f) from inc)
          by_cases yes : issued hg pos Q f
          · obtain ⟨j,hj⟩ := (read_bijective hg pos Q).surjective ⟨f,yes⟩
            have ej : ((readEdge hg pos Q) j).val=f := congrArg Subtype.val hj
            have pref := board_preference hg pos Q i j (.inr (((layout hg pos Q)).site e)) (by rw [ei,ej]; exact prio)
            have val := worse j (by rw [(bid_fields hg pos Q j).2.1,(bid_fields hg pos Q i).2.1,ei,ej,same]) pref
            exact hp.ne' (show pulled hg pos Q a f=0 by rw [←ej,pulled_read]; exact val)
          · exact hp.ne' (pulled_dead hg pos Q a f yes)
        · have same : Sum.inr (((layout hg pos Q)).site e)=v := by simpa [Sparse.Layout.ends] using (show _ ∈ ((layout hg pos Q)).ends (.inr v) from inc)
          subst v
          have act := site_active hg pos Q e ok
          change sold (z:=(compile (Query g η Q))) a (site (compile (Query g η Q)) i) = t*(rates (compile (Query g η Q)))[site (compile (Query g η Q)) i]?.getD 0 at full
          rw [(bid_fields hg pos Q i).2.1,ei,rate_get Q,if_pos act] at full
          change 0 < t*Expanded.siteRate (model g) (((layout hg pos Q)).site e) - _ at hp
          simp [Expanded.siteRate,act,one_div,full] at hp
    · cases e with
      | inr h =>
        exact ok ((issued_private hg pos Q h).mpr ((Sparse.group_retained ..).mp ‹_ ∈ ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).retained›))
      | inl a' =>
        let b := (((layout hg pos Q)).real a').1
        have zero : ((model g)).prior b=0 := le_antisymm (le_of_not_gt (fun yes => ok ((issued_real hg pos Q a').mpr yes))) ((model_valid hg).prior_nonneg _)
        obtain ⟨r,inc,_,hp⟩ := leftEnd
        rcases r with f|v
        · have own : ((layout hg pos Q)).buyer f = Sum.inl b := by exact Eq.symm (((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).buyer_mem_bid _ _ |>.mp inc)
          cases f with
          | inl k =>
            have same : (((layout hg pos Q)).real k).1=b := Sum.inl.inj own
            exact hp.ne' (pulled_dead hg pos Q a _ (fun yes => by have t' := (issued_real hg pos Q k).mp yes; rw [same,zero] at t'; exact lt_irrefl _ t'))
          | inr h => contradiction
        · have same : Sum.inl (Sum.inl b)=v := by exact Finset.mem_singleton.mp inc
          subst v
          change 0 < ((model g)).prior b - spent (z:=(compile (Query g η Q))) a _ at hp
          rw [zero] at hp
          have nn : 0 ≤ spent (z:=(compile (Query g η Q))) a (slot hg pos Q (.inl b)) := Finset.sum_nonneg (fun i _ => by split <;> first | exact c.2.1 _ | rfl)
          linarith
end
end GroupMarket

end

-- DecodeValues

section


/- Board-list coverage and acceptance decoders. They scan only emitted bids;
the queried real quote can be absent from the selection. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP andP eqP notP)
abbrev Observation := Named × ℚ
def observations (u : ExIn) : List Observation :=
  (addr (0,0,false,0,0,0) (orders u.1)).map fun p => (p.2.2,u.2.2[p.1]?.getD 0)
def amounts (u : ExIn) (p : Named → Bool) := ((observations u).map (fun w => if p w.1 then w.2 else 0)).sum
def positiveReal (u : ExIn) (p : Triple → Bool) := (observations u).any fun w =>
  !(w.1.2.1) && decide (0<w.2) && p w.1.2.2
def privateBought (u : ExIn) (j : ℕ) := amounts u fun n => n.2.1 && decide (siteOf n.2=j)
def coverage (u : ExIn) (j : ℕ) := if active u.1.1.1 j then 1 - (width u.1.1.1 u.1.1.2 : ℚ)*privateBought u j else 0
def decoded (u : ExIn) := (List.range u.1.1.1.numTargets).map (coverage u)
def freeBuyer (u : ExIn) (i : ℕ) := FixedCoverage.priorAt u.1.1.1 i - amounts u (fun n => decide (n.1=i))
def freeSite (u : ExIn) (j : ℕ) := u.2.1 * ((QuotaMarket.rates (compile u.1))[j]?.getD 0) - amounts u (fun n => decide (siteOf n.2=j))
def worseReal (u : ExIn) (r a : Triple) := decide (a.1=r.1) &&
  less (fields false u.1.1 (false,r)) (fields false u.1.1 (false,a))
def lowerTie (r a : Triple) := decide (a.2.1=r.2.1) && decide (a.2.2=r.2.2) && decide (r.1<a.1)
def buyTest (u : ExIn) (r : Triple) := decide (0<freeBuyer u r.1) || positiveReal u (worseReal u r)
def sellTest (u : ExIn) (r : Triple) :=
  let c := coverage u r.2.1
  let p := (r.2.2:ℚ)*scale u.1.1.1 u.1.1.2
  decide (c<p) || (decide (c=p) && (decide (0<freeSite u r.2.1) || positiveReal u (lowerTie r)))
def queryArg (q : CellQuery × ℕ) : ExIn × Triple := (q.1.1.1,q.1.1.2,q.1.2,q.2)
def buyQuery (q : CellQuery × ℕ) := buyTest (queryArg q).1 (queryArg q).2
def sellQuery (q : CellQuery × ℕ) := sellTest (queryArg q).1 (queryArg q).2

end GroupMarket

end

-- DecodeContact

section


/- Exact values read by the list decoder at an arbitrary flat contact. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.QuotaSweep Kintali.ExactRecovery BigOperators
open QuotaMarket (buyer site edgeVal)
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)
variable (t : ℚ) (a : List ℚ)

theorem observations_eq : observations ((((Query g η Q),t,a) : ExIn)) = List.ofFn (fun i : QuotaMarket.Edge (compile (Query g η Q)) => ((namedAt Q i).2,edgeVal a i)) := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
    simp [observations,addr,compile,QuotaMarket.bids]
  · intro i hi _
    have hi' : i < (orders (Query g η Q)).length := by simpa [observations,addr] using hi
    simp [observations,addr,namedAt,edgeVal,hi']

theorem amounts_eq (p : Named → Bool) : amounts ((((Query g η Q),t,a) : ExIn)) p =
    ∑ i : QuotaMarket.Edge (compile (Query g η Q)), if p (named hg pos Q ((readEdge hg pos Q) i).val) then edgeVal a i else 0 := by
  rw [amounts,observations_eq]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,read_spec]

theorem paid_private (j : Fin g.numTargets) : privateBought ((((Query g η Q),t,a) : ExIn)) j.val =
    ∑ k : Fin ((partition hg pos Q) j).groups, (allocation hg pos Q t a) (bid (.inr ⟨j,k⟩)) := by
  let f (e : (OfferIndex hg pos Q)) := if e.isRight && decide (((layout hg pos Q)).site e=j) then pulled hg pos Q a e else 0
  have coded (e : (OfferIndex hg pos Q)) : (offerCode hg pos Q e).1=e.isRight ∧ siteOf (offerCode hg pos Q e)=(((layout hg pos Q)).site e).val := by cases e <;> exact ⟨rfl,rfl⟩
  calc
    _ = ∑ i : QuotaMarket.Edge (compile (Query g η Q)), f ((readEdge hg pos Q) i).val := by
      rw [privateBought,amounts_eq hg pos Q]
      apply Finset.sum_congr rfl
      intro i _
      simp only [named,coded,f,pulled_read,Fin.val_inj]
    _ = ∑ e, f e := sum_issued hg pos Q f (fun e no => by simp [f,pulled_dead hg pos Q a e no])
    _ = _ := by
      simp only [Fintype.sum_sum_type,f,Sum.isRight_inl,Sum.isRight_inr,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,Finset.sum_const_zero,zero_add,decide_eq_true_eq,Fintype.sum_sigma]
      change (∑ j' : Fin g.numTargets, ∑ k : Fin ((partition hg pos Q) j').groups, if j'=j then pulled hg pos Q a (.inr ⟨j',k⟩) else 0) = _
      rw [Finset.sum_eq_single j]
      · simp [allocation]
      · intro j' _ ne; simp [ne]
      · simp

theorem coverage_eq (c : FlatContact (compile (Query g η Q)) t a) (j : Fin g.numTargets) :
    coverage ((((Query g η Q),t,a) : ExIn)) j.val = Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) (allocation hg pos Q t a) j := by
  have st := lifted_stable hg pos Q c
  have eq := site_balance hg pos Q st j
  have sz := (grid_parameters g hg pos).1
  have sc : ((width g η):ℚ)*(scale g η)=1 := by
    change ((width g η):ℚ)*(1/((width g η):ℚ))=1
    field_simp [show ((width g η):ℚ) ≠ 0 by exact_mod_cast sz.ne']
  by_cases act : 0 < ((model g)).gain j
  · simp only [coverage,active_fin,act,decide_true,↓reduceIte,paid_private hg pos Q]
    simp only [act,↓reduceIte,mul_one] at eq
    linear_combination -((width g η):ℚ)*eq + (1-Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) (allocation hg pos Q t a) j)*(- (sc))
  · simp [coverage,active_fin,act,Sparse.siteCoverage]

theorem positive_iff (p : Triple → Bool) : positiveReal ((((Query g η Q),t,a) : ExIn)) p=true ↔
    ∃ b : (RealIndex (g:=g) (η:=η) Q), 0 < (allocation hg pos Q t a) (bid (.inl b)) ∧ p ((realBook (Query g η Q)).get b)=true := by
  simp only [positiveReal,observations_eq Q t a,List.any_eq_true,List.mem_ofFn]
  constructor
  · rintro ⟨w,⟨i,rfl⟩,ok⟩
    rw [← read_spec hg pos Q i] at ok
    generalize eq : ((readEdge hg pos Q) i).val=e at ok
    cases e with
    | inl b =>
      have raw : 0<edgeVal a i ∧ p ((realBook (Query g η Q)).get b)=true := by
        simpa [named,offerCode] using ok
      refine ⟨b,?_,raw.2⟩
      change 0 < pulled hg pos Q a (.inl b)
      rw [←eq,pulled_read]
      exact raw.1
    | inr h => simp [named,offerCode] at ok
  · rintro ⟨b,positive,test⟩
    have yes : issued hg pos Q (.inl b) := by
      by_contra no
      exact positive.ne' (pulled_dead hg pos Q a _ no)
    obtain ⟨i,hi⟩ := (read_bijective hg pos Q).surjective ⟨.inl b,yes⟩
    have eq : ((readEdge hg pos Q) i).val = .inl b := congrArg Subtype.val hi
    have hp : 0 < edgeVal a i := by rw [←pulled_read hg pos Q a i,eq]; exact positive
    exact ⟨_,⟨i,rfl⟩,by simp [← read_spec hg pos Q i,eq,named,offerCode,hp]; exact test⟩

set_option maxHeartbeats 1000000 in
theorem free_buyer_eq (i : Fin g.numTypes) : freeBuyer ((((Query g η Q),t,a) : ExIn)) i.val = (allocation hg pos Q t a) (outside (.inl i)) := by
  unfold freeBuyer
  rw [FixedCoverage.prior_eq,amounts_eq hg pos Q]
  change _ - _ = _ - spent (z:=(compile (Query g η Q))) a i.val
  apply congrArg (fun v : ℚ => g.prior i-v)
  apply Finset.sum_congr rfl
  intro k _
  simp only [(bid_fields hg pos Q k).1,named]
  by_cases same : slot hg pos Q (((layout hg pos Q)).buyer ((readEdge hg pos Q) k).val)=i.val <;> simp [same]

set_option maxHeartbeats 1000000 in
theorem free_site_eq (j : Fin g.numTargets) (act : 0 < ((model g)).gain j) :
    freeSite ((((Query g η Q),t,a) : ExIn)) j.val = (allocation hg pos Q t a) (vacancy j) := by
  unfold freeSite
  rw [rate_get Q j,if_pos act,amounts_eq hg pos Q]
  change t * _ - _ = t * Expanded.siteRate (model g) j - sold (z:=(compile (Query g η Q))) a j.val
  simp only [Expanded.siteRate,act,↓reduceIte,one_div]
  apply congrArg (fun v : ℚ => t*(((model g)).gain j)⁻¹-v)
  apply Finset.sum_congr rfl
  intro k _
  have e := bid_fields hg pos Q k
  have code (e : (OfferIndex hg pos Q)) : siteOf (offerCode hg pos Q e)=(((layout hg pos Q)).site e).val := by cases e <;> rfl
  simp only [named,code,e.2.1,decide_eq_true_eq]
end GroupMarket

end

-- DecodeMachine

section


/- Board-list coverage and acceptance decoders. They scan only emitted bids;
the queried real quote can be absent from the selection. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP andP eqP notP)
variable {A : Type} [BitstringEncoding A]
theorem observationsP : IsPolyTime observations := by
  have s := isPolyTime_fst (α:=In) (β:=ℚ × List ℚ)
  have loc := isPolyTime_fst (α:=ExIn) (β:=ℕ × Ranked)
  have mk := isPolyTime_mapCtx (addrP (0,0,false,0,0,0) (isPolyTime_comp s ordersP)) (isPolyTime_pair
    (sndP (sndP isPolyTime_snd)) (getP 0 (sndP (sndP loc)) (fstP isPolyTime_snd)))
  exact mk
theorem amountsP {u : A → ExIn} {p : A × Named → Bool} (hu : IsPolyTime u) (hp : IsPolyTime p) :
    IsPolyTime (fun x => amounts (u x) (fun n => p (x,n))) := by
  have test := combineP isPolyTime_fst (fstP (isPolyTime_snd (α:=A) (β:=Observation))) hp
  have mapped := isPolyTime_mapCtx (isPolyTime_comp hu observationsP)
    (isPolyTime_ite test (sndP isPolyTime_snd) (isPolyTime_const (0:ℚ)))
  exact isPolyTime_comp (g:=List.sum) mapped RecoveryMachine.ratSum_poly
theorem positiveRealP {u : A → ExIn} {p : A × Triple → Bool} (hu : IsPolyTime u) (hp : IsPolyTime p) :
    IsPolyTime (fun x => positiveReal (u x) (fun r => p (x,r))) := by
  have w := isPolyTime_snd (α:=A) (β:=Observation)
  have e := sndP (fstP w)
  have hit := andP (andP (notP (fstP e)) (PivotMachine.ltP (isPolyTime_const (0:ℚ)) (sndP w)))
    (combineP isPolyTime_fst (sndP e) hp)
  simpa only [positiveReal,List.any_eq_not_all_not] using notP (PinWalk.allP (isPolyTime_comp hu observationsP) (notP hit))

theorem coverageP {u : A → ExIn} {j : A → ℕ} (hu : IsPolyTime u) (hj : IsPolyTime j) :
    IsPolyTime (fun x => coverage (u x) (j x)) := by
  have g := fstP (fstP (fstP hu))
  have n := isPolyTime_snd (α:=A) (β:=Named)
  have b := amountsP hu (andP (fstP (sndP n)) (eqP (isPolyTime_comp (sndP n) siteOfP) (BudgetPadding.left hj)))
  have sz := isPolyTime_comp (isPolyTime_comp (fstP (fstP hu)) widthP) isPolyTime_natToRat
  exact isPolyTime_ite (combineP g hj activeP)
    (isPolyTime_comp (g:=fun v : ℚ × ℚ => v.1-v.2) (isPolyTime_pair (isPolyTime_const (1:ℚ)) (PinWalk.mulP sz b)) isPolyTime_subRat) (isPolyTime_const (0:ℚ))
theorem decodedP : IsPolyTime decoded := isPolyTime_mapCtx
  (BudgetPadding.targetIds (fstP (fstP (isPolyTime_fst (α:=In) (β:=ℚ × List ℚ))))) (coverageP isPolyTime_fst isPolyTime_snd)

private theorem anyOr {f h : A → Bool} (a : IsPolyTime f) (b : IsPolyTime h) :
    IsPolyTime (fun x => f x || h x) := combineP a b isPolyTime_or
private theorem queryP : IsPolyTime queryArg := by
  have c := isPolyTime_fst (α:=CellQuery) (β:=ℕ)
  exact isPolyTime_pair (fstP (fstP c)) (isPolyTime_pair (sndP (fstP c)) (isPolyTime_pair (sndP c) isPolyTime_snd))
set_option maxHeartbeats 2000000 in
theorem buyQueryP : IsPolyTime buyQuery := by
  have u := isPolyTime_fst (α:=ExIn) (β:=Triple)
  have r := isPolyTime_snd (α:=ExIn) (β:=Triple)
  have n := isPolyTime_snd (α:=ExIn × Triple) (β:=Named)
  have used := amountsP u (eqP (fstP n) (BudgetPadding.left (fstP r)))
  have free := combineP (priorP (fstP (fstP (fstP u))) (fstP r)) used isPolyTime_subRat
  have a := isPolyTime_snd (α:=ExIn × Triple) (β:=Triple)
  have v := BudgetPadding.left (C:=Triple) (fstP (fstP u))
  have pair := BudgetPadding.left (C:=Triple) r
  have hit := andP (eqP (fstP a) (fstP pair)) (lessP
    (fieldsP false v (isPolyTime_pair (isPolyTime_const false) pair))
    (fieldsP false v (isPolyTime_pair (isPolyTime_const false) a)))
  have anyHit := positiveRealP (p:=fun x : (ExIn × Triple) × Triple => worseReal x.1.1 x.1.2 x.2) u hit
  have machine := anyOr (PivotMachine.ltP (isPolyTime_const (0:ℚ)) free) anyHit
  exact isPolyTime_comp (g:=fun x : ExIn × Triple => buyTest x.1 x.2) queryP machine
set_option maxHeartbeats 2000000 in
theorem sellQueryP : IsPolyTime sellQuery := by
  have u := isPolyTime_fst (α:=ExIn) (β:=Triple)
  have r := isPolyTime_snd (α:=ExIn) (β:=Triple)
  have j := fstP (sndP r)
  have z := sndP (sndP r)
  have c := coverageP u j
  have p := PinWalk.mulP (isPolyTime_comp z isPolyTime_natToRat) (isPolyTime_comp (fstP (fstP u)) scaleP)
  have n := isPolyTime_snd (α:=ExIn × Triple) (β:=Named)
  have used := amountsP u (eqP (isPolyTime_comp (sndP n) siteOfP) (BudgetPadding.left j))
  have bd := isPolyTime_comp (fstP u) compileP
  have cap := PinWalk.mulP (fstP (sndP u)) (getP 0 (fstP (sndP (sndP bd))) j)
  have free := combineP cap used isPolyTime_subRat
  have a := isPolyTime_snd (α:=ExIn × Triple) (β:=Triple)
  have ii := BudgetPadding.left (C:=Triple) (fstP r)
  have ord := notP (combineP (fstP a) ii isPolyTime_leNat)
  have test : IsPolyTime (fun x : (ExIn × Triple) × Triple => lowerTie x.1.2 x.2) := by
    simpa only [lowerTie,←decide_not,not_le] using andP
      (andP (eqP (fstP (sndP a)) (BudgetPadding.left j)) (eqP (sndP (sndP a)) (BudgetPadding.left z))) ord
  have anyHit := positiveRealP (p:=fun x : (ExIn × Triple) × Triple => lowerTie x.1.2 x.2) u test
  have machine := anyOr (PivotMachine.ltP c p) (andP (BudgetPadding.ratEqP c p)
    (anyOr (PivotMachine.ltP (isPolyTime_const (0:ℚ)) free) anyHit))
  exact isPolyTime_comp (g:=fun x : ExIn × Triple => sellTest x.1 x.2) queryP machine
end GroupMarket

end

-- ExactTrial

section


/- Local composition for the two exact registered quota-market targets.
The game-theoretic construction is Kintali's; the grouped expansion and sparse
acceptance criteria use the Collins companion. -/
namespace GroupMarket
open Extraction Arxiv.«2610.08796» Kintali Kintali.QuotaSweep Kintali.ExactRecovery BigOperators
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)
variable (t : ℚ) (a : List ℚ)

private theorem quote_price (z : Quote (width g η)) : (z.val:ℚ)*(scale g η) = price z := by simp [scale,price,div_eq_mul_inv]
private theorem real_key (i : Fin g.numTypes) (j : Fin g.numTargets) (z : Quote (width g η)) (b : Fin g.numTypes) :
    fullKey (fields false (g,η) (false,i.val,j.val,z.val)) =
      Expanded.key (model g) Fin.val Fin.val (.inl (.inl b)) (bid (Expanded.realBid i j z)) := by
  have eq : realCost (g,η) (i.val,j.val,z.val) = Holdings.quoteCost (model g) i j z := by
    change costAt g i.val j.val _ = ((model g)).cost i j _
    rw [quote_price z]
    simp only [costAt,BudgetPadding.pay_eq]
    rfl
  simp only [fields,Bool.false_eq_true,↓reduceIte,eq]
  rfl

theorem buy_spec (i : Fin g.numTypes) (j : Fin g.numTargets) (z : Quote (width g η)) :
    buyTest ((((Query g η Q),t,a) : ExIn)) (i.val,j.val,z.val) = Sparse.buyerAcceptsQuote (model g) Fin.val Fin.val (layout hg pos Q) (allocation hg pos Q t a) i j z := by
  apply Bool.eq_iff_iff.mpr
  simp only [buyTest,Bool.or_eq_true,decide_eq_true_eq,free_buyer_eq hg pos Q t a i,
    positive_iff hg pos Q t a,Sparse.buyerAcceptsQuote]
  apply or_congr Iff.rfl
  apply exists_congr
  intro b
  have fields_eq : (realBook (Query g η Q)).get b = ((((layout hg pos Q)).real b).1.val,(((layout hg pos Q)).real b).2.1.val,(((layout hg pos Q)).real b).2.2.val) := rfl
  simp only [fields_eq,worseReal,Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,less_iff,real_key (b:=i)]
  tauto

theorem sell_spec (c : FlatContact (compile (Query g η Q)) t a) (i : Fin g.numTypes) (j : Fin g.numTargets) (z : Quote (width g η)) (act : 0 < ((model g)).gain j) :
    sellTest ((((Query g η Q),t,a) : ExIn)) (i.val,j.val,z.val) = Sparse.siteAcceptsQuote (Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) (allocation hg pos Q t a)) Fin.val (layout hg pos Q) (allocation hg pos Q t a) i j z := by
  apply Bool.eq_iff_iff.mpr
  simp only [sellTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,coverage_eq hg pos Q t a c j,
    positive_iff hg pos Q t a,free_site_eq hg pos Q t a j act,quote_price,Sparse.siteAcceptsQuote]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply exists_congr
  intro b
  have fields_eq : (realBook (Query g η Q)).get b = ((((layout hg pos Q)).real b).1.val,(((layout hg pos Q)).real b).2.1.val,(((layout hg pos Q)).real b).2.2.val) := rfl
  simp only [fields_eq,lowerTie,Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,Prod.ext_iff]
  tauto

theorem verified_fields : GroupedFields compile decoded buyQuery sellQuery := by
  refine ⟨compileP,decodedP,buyQueryP,sellQueryP,fun g η h p n q => valid_compiler h p q n,?_⟩
  intro g η hg pos _ Q t a c
  have st := lifted_stable hg pos Q c
  obtain ⟨expanded,budget,physical,tests⟩ := expand_contact hg pos Q c.1 st (grouped_purchases hg pos Q c)
  refine ⟨t,_,expanded,budget,?_,?_⟩
  · unfold decoded
    rw [FlowMachine.range_map]
    apply congrArg List.ofFn
    funext j
    exact (coverage_eq hg pos Q t a c j).trans (congrFun physical j)
  · intro i j z eligible
    change (buyTest (((g,η),Q),t,a) (i.val,j.val,z.castSucc.val) = true ↔ _) ∧
      (sellTest (((g,η),Q),t,a) (i.val,j.val,z.castSucc.val) = true ↔ _)
    rw [buy_spec hg pos Q t a i j z.castSucc,sell_spec hg pos Q t a c i j z.castSucc eligible.1]
    exact tests i j z.castSucc eligible.1

theorem game_to_market : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H2 :=
  board_of_fields verified_fields

end GroupMarket

end



theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H2 := GroupMarket.game_to_market
