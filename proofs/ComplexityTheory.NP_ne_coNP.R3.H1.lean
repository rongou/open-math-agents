import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R3
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

-- Step ComplexityTheory.NP_ne_coNP.R3.H1: hypothesis H1 of reduction ComplexityTheory.NP_ne_coNP.R3
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is by @Zauberio)
-- H1 has the same text as hypothesis H1 of reduction ComplexityTheory.P_ne_NP.R1.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R1.H2.R2.H1.lean (author @Zauberio)

/-!
# Linear-time `FinTM2` verifier for explicit signed-unary 3-SAT

Proves `OMA.R_ComplexityTheory_NP_ne_coNP_R3.H1` by constructing a 5-stack `FinTM2`
deciding the explicit signed-unary 3-SAT relation `R` in at most `N + 14` steps where
`N = (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1`.
-/

-- Step ComplexityTheory.P_ne_NP.R1.H2.R2.H1: hypothesis H1 of reduction ComplexityTheory.P_ne_NP.R1.H2.R2
-- Credit: @Zauberio

namespace SatVerifierTM2

open ComplexityTheory Turing StateTransition BitstringEncoding
open Turing.TM2.Stmt

private abbrev Lit := Bool × ℕ
private abbrev Clause := Lit × Lit × Lit

private def satUnary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b rest more =>
    bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))

private def satLit : List Bool → Option (Lit × List Bool)
  | [] => none
  | p :: rest => (satUnary rest).map (fun a => ((p, a.1), a.2))

private def satClause : List Bool → Option (Clause × List Bool) := fun bits => do
  let (a, rest) ← satLit bits
  let (b, rest) ← satLit rest
  let (c, rest) ← satLit rest
  some ((a, b, c), rest)

private def satFormula : ℕ → List Bool → Option (List Clause) :=
  Nat.rec (fun bits => if bits.isEmpty then some [] else none)
    (fun _ previous bits => if bits.isEmpty then some [] else do
      let (c, rest) ← satClause bits
      let cs ← previous rest
      some (c :: cs))

private def satValue (w : List Bool) (l : Lit) : Bool :=
  w[l.2]?.getD false == l.1

private def clauseOk (w : List Bool) (n : ℕ) (c : Clause) : Bool :=
  decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n) &&
    (satValue w c.1 || satValue w c.2.1 || satValue w c.2.2)

private def satR (p : List Bool × List Bool) : Bool :=
  decide (p.2.length = p.1.length + 1) &&
    match satFormula p.1.length p.1 with
    | none => false
    | some cs =>
      cs.all (fun c => decide (c.1.2 < p.1.length + 1) &&
        decide (c.2.1.2 < p.1.length + 1) && decide (c.2.2.2 < p.1.length + 1)) &&
        cs.all (fun c => satValue p.2 c.1 || satValue p.2 c.2.1 || satValue p.2 c.2.2)

private def evalFormula (w : List Bool) (fuel : ℕ) (bits : List Bool) : Bool :=
  match satFormula fuel bits with
  | none => false
  | some cs => cs.all (clauseOk w w.length)

/- ## Pure properties of the parser and evaluator -/

private lemma satUnary_length_lt {bits rest : List Bool} {v : ℕ}
    (h : satUnary bits = some (v, rest)) : rest.length + v + 1 = bits.length := by
  induction bits generalizing v rest with
  | nil => simp [satUnary] at h
  | cons b t ih =>
    cases b with
    | false =>
      simp [satUnary] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    | true =>
      simp only [satUnary, cond_true, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨v', rest'⟩, h', hpair⟩
      injection hpair with hv hr
      subst hv hr
      have := ih h'
      simp
      omega

private lemma satLit_length_lt {bits rest : List Bool} {l : Lit}
    (h : satLit bits = some (l, rest)) : rest.length + l.2 + 2 = bits.length := by
  cases bits with
  | nil => simp [satLit] at h
  | cons p t =>
    simp only [satLit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨v, rest'⟩, hv, hpair⟩
    injection hpair with hl hr
    subst hl hr
    have := satUnary_length_lt hv
    simp
    omega

private lemma satUnary_true (t : List Bool) :
    satUnary (true :: t) = (satUnary t).map (fun p => (p.1 + 1, p.2)) := rfl

private lemma satClause_length_lt {bits rest : List Bool} {c : Clause}
    (h : satClause bits = some (c, rest)) : rest.length + 6 ≤ bits.length := by
  simp only [satClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  rcases h with ⟨⟨a, r1⟩, ha, ⟨b, r2⟩, hb, ⟨d, r3⟩, hd, hpair⟩
  dsimp only at hb hd hpair
  injection hpair with hc hr
  subst hc hr
  have h1 := satLit_length_lt ha
  have h2 := satLit_length_lt hb
  have h3 := satLit_length_lt hd
  omega

private lemma satFormula_succ_cons (k : ℕ) (b : Bool) (t : List Bool) :
    satFormula (k + 1) (b :: t) =
      (satClause (b :: t)).bind (fun cr => (satFormula k cr.2).map (cr.1 :: ·)) := by
  change (if (b :: t).isEmpty then some [] else
    (satClause (b :: t)).bind fun cr => (satFormula k cr.2).bind fun cs => some (cr.1 :: cs)) = _
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  cases satClause (b :: t) with
  | none => rfl
  | some cr =>
    simp only [Option.bind_some]
    cases satFormula k cr.2 <;> rfl

private lemma satFormula_fuel_eq {f1 f2 : ℕ} {bits : List Bool}
    (hf1 : bits.length ≤ f1) (hf2 : bits.length ≤ f2) :
    satFormula f1 bits = satFormula f2 bits := by
  induction f1 generalizing f2 bits with
  | zero =>
    have hnil : bits = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf1)
    subst hnil
    cases f2 <;> rfl
  | succ f1 ih =>
    cases bits with
    | nil =>
      cases f2 <;> rfl
    | cons b t =>
      cases f2 with
      | zero => simp at hf2
      | succ f2 =>
        rw [satFormula_succ_cons, satFormula_succ_cons]
        cases hc : satClause (b :: t) with
        | none => rfl
        | some cr =>
          rcases cr with ⟨c, rest⟩
          have hlen := satClause_length_lt hc
          have h1 : rest.length ≤ f1 := by simp only [List.length_cons] at hf1 hlen; omega
          have h2 : rest.length ≤ f2 := by simp only [List.length_cons] at hf2 hlen; omega
          simp only [Option.bind_some, ih h1 h2]

private lemma list_all_and {α : Type} (l : List α) (p q : α → Bool) :
    (l.all p && l.all q) = l.all (fun a => p a && q a) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, ← ih]
    cases p a <;> cases q a <;> cases t.all p <;> cases t.all q <;> rfl

private lemma satR_eq_evalFormula (x w : List Bool) (hw : w.length = x.length + 1) :
    satR (x, w) = evalFormula w x.length x := by
  simp only [satR, evalFormula, hw, decide_true, Bool.true_and]
  cases satFormula x.length x with
  | none => rfl
  | some cs =>
    dsimp only
    rw [list_all_and]
    rfl

/- ## Bitstring encoding lemmas -/

private lemma bitEncode_list_nil :
    BitstringEncoding.bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    BitstringEncoding.bitEncode (b :: l) = true :: b :: false :: BitstringEncoding.bitEncode l := rfl

private lemma delimit_bitEncode_nil :
    delimit (BitstringEncoding.bitEncode ([] : List Bool)) = [false] := rfl

private lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (BitstringEncoding.bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (BitstringEncoding.bitEncode l) := rfl

private lemma bitEncode_list_length (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_list_cons]
    simp [ih]
    omega

private lemma bitEncode_pair_length (p : List Bool × List Bool) :
    (BitstringEncoding.bitEncode p).length = 6 * p.1.length + 3 * p.2.length + 1 := by
  change (delimit (BitstringEncoding.bitEncode p.1) ++ BitstringEncoding.bitEncode p.2).length = _
  rw [List.length_append, length_delimit, bitEncode_list_length, bitEncode_list_length]
  omega

/- ## The 5-stack linear-time FinTM2 -/

private inductive Label where
  | decodeX
  | decodeW
  | checkLenInit
  | checkLenLoop
  | clauseStart
  | litStart
  | readUnary
  | rewindW
  | clearIO
  | clearXRev
  | clearX
  | clearWRev
  | clearW
  | finish
deriving DecidableEq

private def labelToFin : Label → Fin 14
  | .decodeX => 0
  | .decodeW => 1
  | .checkLenInit => 2
  | .checkLenLoop => 3
  | .clauseStart => 4
  | .litStart => 5
  | .readUnary => 6
  | .rewindW => 7
  | .clearIO => 8
  | .clearXRev => 9
  | .clearX => 10
  | .clearWRev => 11
  | .clearW => 12
  | .finish => 13

private def finToLabel : Fin 14 → Label
  | ⟨0, _⟩ => .decodeX
  | ⟨1, _⟩ => .decodeW
  | ⟨2, _⟩ => .checkLenInit
  | ⟨3, _⟩ => .checkLenLoop
  | ⟨4, _⟩ => .clauseStart
  | ⟨5, _⟩ => .litStart
  | ⟨6, _⟩ => .readUnary
  | ⟨7, _⟩ => .rewindW
  | ⟨8, _⟩ => .clearIO
  | ⟨9, _⟩ => .clearXRev
  | ⟨10, _⟩ => .clearX
  | ⟨11, _⟩ => .clearWRev
  | ⟨12, _⟩ => .clearW
  | ⟨13, _⟩ => .finish

private def labelEquiv : Label ≃ Fin 14 where
  toFun := labelToFin
  invFun := finToLabel
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private instance : Fintype Label :=
  Fintype.ofEquiv (Fin 14) labelEquiv.symm

private structure State where
  res : Bool
  clauseSat : Bool
  litIdx : Fin 3
  pol : Bool
  b1 : Option Bool
  b2 : Option Bool
deriving DecidableEq

private def stateEquiv :
    State ≃ Bool × Bool × Fin 3 × Bool × Option Bool × Option Bool where
  toFun s := (s.res, s.clauseSat, s.litIdx, s.pol, s.b1, s.b2)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _⟩; rfl

private instance : Fintype State :=
  Fintype.ofEquiv _ stateEquiv.symm

private def initState : State :=
  ⟨false, false, 0, false, none, none⟩

private abbrev SatStmt := TM2.Stmt (fun _ : Fin 5 => Bool) Label State

private def rejectStmt : SatStmt :=
  load (fun s => { s with res := false }) <| goto (fun _ => .clearIO)

private def clearStmt (k : Fin 5) (cur nxt : Label) : SatStmt :=
  pop k (fun s o => { s with b1 := o }) <|
    branch (fun s => s.b1.isSome)
      (goto (fun _ => cur))
      (goto (fun _ => nxt))

private def satProg : Label → SatStmt
  | .decodeX =>
    pop 0 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1 == some true)
        (pop 0 (fun s _ => s) <|
         pop 0 (fun s _ => s) <|
         pop 0 (fun s o => { s with b1 := o }) <|
         pop 0 (fun s _ => s) <|
         pop 0 (fun s _ => s) <|
         push 1 (fun s => s.b1.getD false) <|
         goto (fun _ => .decodeX))
        (goto (fun _ => .decodeW))
  | .decodeW =>
    pop 0 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (pop 0 (fun s o => { s with b1 := o }) <|
         pop 0 (fun s _ => s) <|
         push 3 (fun s => s.b1.getD false) <|
         goto (fun _ => .decodeW))
        (goto (fun _ => .checkLenInit))
  | .checkLenInit =>
    pop 3 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (push 4 (fun s => s.b1.getD false) <| goto (fun _ => .checkLenLoop))
        rejectStmt
  | .checkLenLoop =>
    pop 1 (fun s o => { s with b1 := o }) <|
      pop 3 (fun s o => { s with b2 := o }) <|
        branch (fun s => s.b1.isSome)
          (branch (fun s => s.b2.isSome)
            (push 2 (fun s => s.b1.getD false) <|
             push 4 (fun s => s.b2.getD false) <|
             goto (fun _ => .checkLenLoop))
            rejectStmt)
          (branch (fun s => s.b2.isSome)
            rejectStmt
            (goto (fun _ => .clauseStart)))
  | .clauseStart =>
    pop 2 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (load (fun s => { s with pol := s.b1.getD false, litIdx := 0, clauseSat := false }) <|
         goto (fun _ => .readUnary))
        (load (fun s => { s with res := true }) <| goto (fun _ => .clearIO))
  | .litStart =>
    pop 2 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (load (fun s => { s with pol := s.b1.getD false }) <|
         goto (fun _ => .readUnary))
        rejectStmt
  | .readUnary =>
    pop 2 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (branch (fun s => s.b1.getD false)
          (pop 4 (fun s o => { s with b2 := o }) <|
           branch (fun s => s.b2.isSome)
             (push 3 (fun s => s.b2.getD false) <| goto (fun _ => .readUnary))
             rejectStmt)
          (peek 4 (fun s o => { s with b2 := o }) <|
           branch (fun s => s.b2.isSome)
             (load (fun s => { s with clauseSat := s.clauseSat || (s.b2.getD false == s.pol) }) <|
              goto (fun _ => .rewindW))
             rejectStmt))
        rejectStmt
  | .rewindW =>
    pop 3 (fun s o => { s with b1 := o }) <|
      branch (fun s => s.b1.isSome)
        (push 4 (fun s => s.b1.getD false) <| goto (fun _ => .rewindW))
        (branch (fun s => s.litIdx == 0)
          (load (fun s => { s with litIdx := 1 }) <| goto (fun _ => .litStart))
          (branch (fun s => s.litIdx == 1)
            (load (fun s => { s with litIdx := 2 }) <| goto (fun _ => .litStart))
            (branch (fun s => s.clauseSat)
              (goto (fun _ => .clauseStart))
              rejectStmt)))
  | .clearIO => clearStmt 0 .clearIO .clearXRev
  | .clearXRev => clearStmt 1 .clearXRev .clearX
  | .clearX => clearStmt 2 .clearX .clearWRev
  | .clearWRev => clearStmt 3 .clearWRev .clearW
  | .clearW => clearStmt 4 .clearW .finish
  | .finish =>
    push 0 (fun s => s.res) <|
      load (fun _ => initState) <|
        halt

private def satTM : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Label
  main := .decodeX
  σ := State
  initialState := initState
  m := satProg

/- ## Stack helper, configuration helper, and EvalsToInTime combinators -/

private def mkStk (io xrev x wrev w : List Bool) : Fin 5 → List Bool
  | ⟨0, _⟩ => io
  | ⟨1, _⟩ => xrev
  | ⟨2, _⟩ => x
  | ⟨3, _⟩ => wrev
  | ⟨4, _⟩ => w

@[local simp] private lemma mkStk_0 (io xrev x wrev w : List Bool) :
    mkStk io xrev x wrev w 0 = io := rfl
@[local simp] private lemma mkStk_1 (io xrev x wrev w : List Bool) :
    mkStk io xrev x wrev w 1 = xrev := rfl
@[local simp] private lemma mkStk_2 (io xrev x wrev w : List Bool) :
    mkStk io xrev x wrev w 2 = x := rfl
@[local simp] private lemma mkStk_3 (io xrev x wrev w : List Bool) :
    mkStk io xrev x wrev w 3 = wrev := rfl
@[local simp] private lemma mkStk_4 (io xrev x wrev w : List Bool) :
    mkStk io xrev x wrev w 4 = w := rfl

@[local simp] private lemma update_mkStk_0 (io io' xrev x wrev w : List Bool) :
    Function.update (mkStk io xrev x wrev w) 0 io' = mkStk io' xrev x wrev w := by
  funext k; fin_cases k <;> rfl

@[local simp] private lemma update_mkStk_1 (io xrev xrev' x wrev w : List Bool) :
    Function.update (mkStk io xrev x wrev w) 1 xrev' = mkStk io xrev' x wrev w := by
  funext k; fin_cases k <;> rfl

@[local simp] private lemma update_mkStk_2 (io xrev x x' wrev w : List Bool) :
    Function.update (mkStk io xrev x wrev w) 2 x' = mkStk io xrev x' wrev w := by
  funext k; fin_cases k <;> rfl

@[local simp] private lemma update_mkStk_3 (io xrev x wrev wrev' w : List Bool) :
    Function.update (mkStk io xrev x wrev w) 3 wrev' = mkStk io xrev x wrev' w := by
  funext k; fin_cases k <;> rfl

@[local simp] private lemma update_mkStk_4 (io xrev x wrev w w' : List Bool) :
    Function.update (mkStk io xrev x wrev w) 4 w' = mkStk io xrev x wrev w' := by
  funext k; fin_cases k <;> rfl

private abbrev SatCfg := TM2.Cfg (fun _ : Fin 5 => Bool) Label State

private def satStep : SatCfg → Option SatCfg :=
  TM2.step satProg

private lemma satTM_step_eq : satTM.step = satStep := rfl

private lemma initList_satTM (l : List Bool) :
    (initList satTM l : SatCfg) = ⟨some .decodeX, initState, mkStk l [] [] [] []⟩ := by
  unfold initList satTM
  congr 1
  funext k; fin_cases k <;> rfl

private lemma haltList_satTM (l : List Bool) :
    (haltList satTM l : SatCfg) = ⟨none, initState, mkStk l [] [] [] []⟩ := by
  unfold haltList satTM
  congr 1
  funext k; fin_cases k <;> rfl

private lemma satStep_eq (l : Label) (s : State) (io xrev x wrev w : List Bool) :
    satStep ⟨some l, s, mkStk io xrev x wrev w⟩ =
      some (TM2.stepAux (satProg l) s (mkStk io xrev x wrev w)) := rfl

private def evalsMono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hle : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def evalsStep {α : Type*} {f : α → Option α} {a b : α}
    (h : f a = some b) : EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩

private def evalsStepTrans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) := by
  refine ⟨⟨hrest.steps + 1, ?_⟩, Nat.add_le_add_right hrest.steps_le_m 1⟩
  rw [Function.iterate_succ_apply, show flip bind f (some a) = some b from hstep]
  exact hrest.evals_in_steps

private def evalsAppend {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
    {m₁ m₂ : ℕ} (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evalsMono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

private def evalsChain {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
    {m₁ m₂ m : ℕ} (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂)
    (hle : m₁ + m₂ ≤ m) : EvalsToInTime f a c m :=
  evalsMono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

/- ## Phase 5: Cleanup and halt -/

private def evals_finish (s : State) :
    EvalsToInTime satStep ⟨some .finish, s, mkStk [] [] [] [] []⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩) 1 :=
  evalsStep (by simp [satStep_eq, satProg])

private def evals_clearW (s : State) (w : List Bool) :
    EvalsToInTime satStep ⟨some .clearW, s, mkStk [] [] [] [] w⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩) (w.length + 2) := by
  induction w generalizing s with
  | nil =>
    exact evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
      (evals_finish { s with b1 := none })
  | cons b t ih =>
    exact evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
      (ih { s with b1 := some b })

private def evals_clearWRev (s : State) (wrev w : List Bool) :
    EvalsToInTime satStep ⟨some .clearWRev, s, mkStk [] [] [] wrev w⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩) (wrev.length + w.length + 3) := by
  induction wrev generalizing s with
  | nil =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (evals_clearW { s with b1 := none } w))
      (by simp)
  | cons b t ih =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (ih { s with b1 := some b }))
      (by simp; try omega)

private def evals_clearX (s : State) (x wrev w : List Bool) :
    EvalsToInTime satStep ⟨some .clearX, s, mkStk [] [] x wrev w⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩)
      (x.length + wrev.length + w.length + 4) := by
  induction x generalizing s with
  | nil =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (evals_clearWRev { s with b1 := none } wrev w))
      (by simp)
  | cons b t ih =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (ih { s with b1 := some b }))
      (by simp; try omega)

private def evals_clearXRev (s : State) (xrev x wrev w : List Bool) :
    EvalsToInTime satStep ⟨some .clearXRev, s, mkStk [] xrev x wrev w⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩)
      (xrev.length + x.length + wrev.length + w.length + 5) := by
  induction xrev generalizing s with
  | nil =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (evals_clearX { s with b1 := none } x wrev w))
      (by simp)
  | cons b t ih =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (ih { s with b1 := some b }))
      (by simp; try omega)

private def evals_cleanup (s : State) (io xrev x wrev w : List Bool) :
    EvalsToInTime satStep ⟨some .clearIO, s, mkStk io xrev x wrev w⟩
      (some ⟨none, initState, mkStk [s.res] [] [] [] []⟩)
      (io.length + xrev.length + x.length + wrev.length + w.length + 6) := by
  induction io generalizing s with
  | nil =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (evals_clearXRev { s with b1 := none } xrev x wrev w))
      (by simp)
  | cons b t ih =>
    exact evalsMono
      (evalsStepTrans (by simp [satStep_eq, satProg, clearStmt])
        (ih { s with b1 := some b }))
      (by simp; try omega)

/- ## Phases 1, 2, 3: Decoding and length check -/

private lemma exists_evals_decodeX (xs tail acc : List Bool) (s : State) :
    ∃ s' : State,
      Nonempty (EvalsToInTime satStep
        ⟨some .decodeX, s, mkStk (delimit (BitstringEncoding.bitEncode xs) ++ tail) acc [] [] []⟩
        (some ⟨some .decodeW, s', mkStk tail (xs.reverse ++ acc) [] [] []⟩)
        (xs.length + 1)) := by
  induction xs generalizing acc s with
  | nil =>
    refine ⟨{ s with b1 := some false }, ⟨?_⟩⟩
    exact evalsStep (by simp [delimit_bitEncode_nil, satStep_eq, satProg])
  | cons b t ih =>
    rcases ih (b :: acc) { s with b1 := some b } with ⟨s', ⟨hrest⟩⟩
    refine ⟨s', ⟨?_⟩⟩
    have hstep :
        satStep
          ⟨some .decodeX, s,
            mkStk (delimit (BitstringEncoding.bitEncode (b :: t)) ++ tail) acc [] [] []⟩ =
        some ⟨some .decodeX, { s with b1 := some b },
          mkStk (delimit (BitstringEncoding.bitEncode t) ++ tail) (b :: acc) [] [] []⟩ := by
      simp [delimit_bitEncode_cons, satStep_eq, satProg]
    have hrev : (b :: t).reverse ++ acc = t.reverse ++ (b :: acc) := by simp
    rw [hrev]
    exact evalsMono (evalsStepTrans hstep hrest) (by simp; try omega)

private lemma exists_evals_decodeW (ws xrev acc : List Bool) (s : State) :
    ∃ s' : State,
      Nonempty (EvalsToInTime satStep
        ⟨some .decodeW, s, mkStk (BitstringEncoding.bitEncode ws) xrev [] acc []⟩
        (some ⟨some .checkLenInit, s', mkStk [] xrev [] (ws.reverse ++ acc) []⟩)
        (ws.length + 1)) := by
  induction ws generalizing acc s with
  | nil =>
    refine ⟨{ s with b1 := none }, ⟨?_⟩⟩
    exact evalsStep (by simp [bitEncode_list_nil, satStep_eq, satProg])
  | cons b t ih =>
    rcases ih (b :: acc) { s with b1 := some b } with ⟨s', ⟨hrest⟩⟩
    refine ⟨s', ⟨?_⟩⟩
    have hstep :
        satStep ⟨some .decodeW, s, mkStk (BitstringEncoding.bitEncode (b :: t)) xrev [] acc []⟩ =
        some ⟨some .decodeW, { s with b1 := some b },
          mkStk (BitstringEncoding.bitEncode t) xrev [] (b :: acc) []⟩ := by
      simp [bitEncode_list_cons, satStep_eq, satProg]
    have hrev : (b :: t).reverse ++ acc = t.reverse ++ (b :: acc) := by simp
    rw [hrev]
    exact evalsMono (evalsStepTrans hstep hrest) (by simp; try omega)

private lemma exists_evals_checkLenLoop_eq (xr xacc wr wacc : List Bool) (s : State)
    (hlen : xr.length = wr.length) :
    ∃ s' : State,
      Nonempty (EvalsToInTime satStep
        ⟨some .checkLenLoop, s, mkStk [] xr xacc wr wacc⟩
        (some ⟨some .clauseStart, s', mkStk [] [] (xr.reverse ++ xacc) [] (wr.reverse ++ wacc)⟩)
        (xr.length + 1)) := by
  induction xr generalizing xacc wr wacc s with
  | nil =>
    cases wr with
    | nil =>
      refine ⟨{ s with b1 := none, b2 := none }, ⟨?_⟩⟩
      exact evalsStep (by simp [satStep_eq, satProg])
    | cons _ _ => simp at hlen
  | cons a xt ih =>
    cases wr with
    | nil => simp at hlen
    | cons b wt =>
      have hlen' : xt.length = wt.length := by simpa using hlen
      rcases ih (a :: xacc) wt (b :: wacc) { s with b1 := some a, b2 := some b } hlen' with
        ⟨s', ⟨hrest⟩⟩
      refine ⟨s', ⟨?_⟩⟩
      have hstep :
          satStep ⟨some .checkLenLoop, s, mkStk [] (a :: xt) xacc (b :: wt) wacc⟩ =
          some ⟨some .checkLenLoop, { s with b1 := some a, b2 := some b },
            mkStk [] xt (a :: xacc) wt (b :: wacc)⟩ := by
        simp [satStep_eq, satProg]
      have hx : (a :: xt).reverse ++ xacc = xt.reverse ++ (a :: xacc) := by simp
      have hw : (b :: wt).reverse ++ wacc = wt.reverse ++ (b :: wacc) := by simp
      rw [hx, hw]
      exact evalsMono (evalsStepTrans hstep hrest) (by simp; try omega)

private def evals_checkLenLoop_ne (xr xacc wr wacc : List Bool) (s : State)
    (hlen : xr.length ≠ wr.length) :
    EvalsToInTime satStep
      ⟨some .checkLenLoop, s, mkStk [] xr xacc wr wacc⟩
      (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
      (2 * xr.length + xacc.length + wr.length + wacc.length + 7) := by
  induction xr generalizing xacc wr wacc s with
  | nil =>
    cases wr with
    | nil => exact absurd rfl hlen
    | cons b wt =>
      have hstep :
          satStep ⟨some .checkLenLoop, s, mkStk [] [] xacc (b :: wt) wacc⟩ =
          some ⟨some .clearIO, { s with b1 := none, b2 := some b, res := false },
            mkStk [] [] xacc wt wacc⟩ := by
        simp [satStep_eq, satProg, rejectStmt]
      exact evalsMono
        (evalsStepTrans hstep
          (evals_cleanup { s with b1 := none, b2 := some b, res := false } [] [] xacc wt wacc))
        (by simp; try omega)
  | cons a xt ih =>
    cases wr with
    | nil =>
      have hstep :
          satStep ⟨some .checkLenLoop, s, mkStk [] (a :: xt) xacc [] wacc⟩ =
          some ⟨some .clearIO, { s with b1 := some a, b2 := none, res := false },
            mkStk [] xt xacc [] wacc⟩ := by
        simp [satStep_eq, satProg, rejectStmt]
      exact evalsMono
        (evalsStepTrans hstep
          (evals_cleanup { s with b1 := some a, b2 := none, res := false } [] xt xacc [] wacc))
        (by simp; omega)
    | cons b wt =>
      have hlen' : xt.length ≠ wt.length := by intro h; exact hlen (by simp [h])
      have hstep :
          satStep ⟨some .checkLenLoop, s, mkStk [] (a :: xt) xacc (b :: wt) wacc⟩ =
          some ⟨some .checkLenLoop, { s with b1 := some a, b2 := some b },
            mkStk [] xt (a :: xacc) wt (b :: wacc)⟩ := by
        simp [satStep_eq, satProg]
      exact evalsMono
        (evalsStepTrans hstep (ih (a :: xacc) wt (b :: wacc) { s with b1 := some a, b2 := some b } hlen'))
        (by simp; omega)

/- ## Phase 4: Rewind, unary literal evaluation, and clause loop -/

private lemma exists_evals_rewindW (xs wrev ws : List Bool) (s : State) :
    ∃ s' : State,
      s'.litIdx = s.litIdx ∧ s'.clauseSat = s.clauseSat ∧
      Nonempty (EvalsToInTime satStep
        ⟨some .rewindW, s, mkStk [] [] xs wrev ws⟩
        (some ⟨some .rewindW, s', mkStk [] [] xs [] (wrev.reverse ++ ws)⟩)
        wrev.length) := by
  induction wrev generalizing ws s with
  | nil =>
    exact ⟨s, rfl, rfl, ⟨EvalsToInTime.refl _ _⟩⟩
  | cons wb wt ih =>
    rcases ih (wb :: ws) { s with b1 := some wb } with ⟨s', hli, hcs, ⟨hrest⟩⟩
    refine ⟨s', hli, hcs, ⟨?_⟩⟩
    have hstep :
        satStep ⟨some .rewindW, s, mkStk [] [] xs (wb :: wt) ws⟩ =
        some ⟨some .rewindW, { s with b1 := some wb }, mkStk [] [] xs wt (wb :: ws)⟩ := by
      simp [satStep_eq, satProg]
    have hrev : (wb :: wt).reverse ++ ws = wt.reverse ++ (wb :: ws) := by simp
    rw [hrev]
    exact evalsMono (evalsStepTrans hstep hrest) (by simp; try omega)

private lemma list_getElem?_append_eq {α : Type} (l₁ : List α) (a : α) (l₂ : List α) :
    (l₁ ++ a :: l₂)[l₁.length]? = some a := by
  rw [List.getElem?_append_right (le_refl _)]
  simp

private lemma evals_readUnary_spec (bits wrev ws w : List Bool) (s : State)
    (hw : wrev.reverse ++ ws = w) :
    match satUnary bits with
    | some (v, rem) =>
      if wrev.length + v < w.length then
        ∃ s' : State,
          s'.litIdx = s.litIdx ∧
          s'.clauseSat = (s.clauseSat || (satValue w (s.pol, wrev.length + v))) ∧
          Nonempty (EvalsToInTime satStep
            ⟨some .readUnary, s, mkStk [] [] bits wrev ws⟩
            (some ⟨some .rewindW, s', mkStk [] [] rem [] w⟩)
            (wrev.length + 2 * v + 1))
      else
        Nonempty (EvalsToInTime satStep
          ⟨some .readUnary, s, mkStk [] [] bits wrev ws⟩
          (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
          (2 * bits.length + w.length + 7))
    | none =>
      Nonempty (EvalsToInTime satStep
        ⟨some .readUnary, s, mkStk [] [] bits wrev ws⟩
        (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
        (2 * bits.length + w.length + 7)) := by
  have hwlen : wrev.length + ws.length = w.length := by
    rw [← hw, List.length_append, List.length_reverse]
  induction bits generalizing wrev ws s with
  | nil =>
    simp only [satUnary]
    have hstep :
        satStep ⟨some .readUnary, s, mkStk [] [] [] wrev ws⟩ =
        some ⟨some .clearIO, { s with b1 := none, res := false }, mkStk [] [] [] wrev ws⟩ := by
      simp [satStep_eq, satProg, rejectStmt]
    exact ⟨evalsMono
      (evalsStepTrans hstep
        (evals_cleanup { s with b1 := none, res := false } [] [] [] wrev ws))
      (by simp; omega)⟩
  | cons b t ih =>
    cases b with
    | false =>
      simp only [satUnary, cond_false, Nat.add_zero]
      cases ws with
      | nil =>
        have hnotlt : ¬ wrev.length < w.length := by simp at hwlen; omega
        rw [if_neg hnotlt]
        have hstep :
            satStep ⟨some .readUnary, s, mkStk [] [] (false :: t) wrev []⟩ =
            some ⟨some .clearIO, { s with b1 := some false, b2 := none, res := false },
              mkStk [] [] t wrev []⟩ := by
          simp [satStep_eq, satProg, rejectStmt]
        exact ⟨evalsMono
          (evalsStepTrans hstep
            (evals_cleanup { s with b1 := some false, b2 := none, res := false } [] [] t wrev []))
          (by simp; omega)⟩
      | cons wb wt =>
        have hlt : wrev.length < w.length := by simp at hwlen; omega
        rw [if_pos hlt]
        have hget : w[wrev.length]? = some wb := by
          rw [← hw, ← List.length_reverse (as := wrev)]
          exact list_getElem?_append_eq wrev.reverse wb wt
        let s1 : State :=
          { s with b1 := some false, b2 := some wb, clauseSat := s.clauseSat || (wb == s.pol) }
        have hstep :
            satStep ⟨some .readUnary, s, mkStk [] [] (false :: t) wrev (wb :: wt)⟩ =
            some ⟨some .rewindW, s1, mkStk [] [] t wrev (wb :: wt)⟩ := by
          simp [satStep_eq, satProg, s1]
        rcases exists_evals_rewindW t wrev (wb :: wt) s1 with ⟨s', hli, hcs, ⟨hrew⟩⟩
        rw [hw] at hrew
        refine ⟨s', hli, ?_, ⟨evalsMono (evalsStepTrans hstep hrew) (by omega)⟩⟩
        rw [hcs]
        simp [s1, satValue, hget]
    | true =>
      cases ws with
      | nil =>
        have hstep :
            satStep ⟨some .readUnary, s, mkStk [] [] (true :: t) wrev []⟩ =
            some ⟨some .clearIO, { s with b1 := some true, b2 := none, res := false },
              mkStk [] [] t wrev []⟩ := by
          simp [satStep_eq, satProg, rejectStmt]
        have hrej :
            EvalsToInTime satStep ⟨some .readUnary, s, mkStk [] [] (true :: t) wrev []⟩
              (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
              (2 * (true :: t).length + w.length + 7) :=
          evalsMono
            (evalsStepTrans hstep
              (evals_cleanup { s with b1 := some true, b2 := none, res := false } [] [] t wrev []))
            (by simp; omega)
        rw [satUnary_true]
        cases hrest : satUnary t with
        | none => exact ⟨hrej⟩
        | some vr =>
          rcases vr with ⟨v, rem⟩
          have hnotlt : ¬ wrev.length + (v + 1) < w.length := by simp at hwlen; omega
          simp only [Option.map_some, if_neg hnotlt]
          exact ⟨hrej⟩
      | cons wb wt =>
        have hw' : (wb :: wrev).reverse ++ wt = w := by simpa using hw
        have hwlen' : (wb :: wrev).length + wt.length = w.length := by simp at hwlen ⊢; omega
        let s1 : State := { s with b1 := some true, b2 := some wb }
        have hstep :
            satStep ⟨some .readUnary, s, mkStk [] [] (true :: t) wrev (wb :: wt)⟩ =
            some ⟨some .readUnary, s1, mkStk [] [] t (wb :: wrev) wt⟩ := by
          simp [satStep_eq, satProg, s1]
        have hih := ih (wb :: wrev) wt s1 hw' hwlen'
        rw [satUnary_true]
        cases hrest : satUnary t with
        | none =>
          rw [hrest] at hih; dsimp only at hih
          rcases hih with ⟨he⟩
          exact ⟨evalsMono (evalsStepTrans hstep he) (by simp)⟩
        | some vr =>
          rcases vr with ⟨v, rem⟩
          rw [hrest] at hih; dsimp only at hih
          simp only [Option.map_some]
          have hidx : (wb :: wrev).length + v = wrev.length + (v + 1) := by simp; omega
          rw [hidx] at hih
          by_cases hlt : wrev.length + (v + 1) < w.length
          · rw [if_pos hlt] at hih ⊢
            rcases hih with ⟨s', hli, hcs, ⟨he⟩⟩
            refine ⟨s', hli, hcs, ⟨evalsMono (evalsStepTrans hstep he) (by simp; omega)⟩⟩
          · rw [if_neg hlt] at hih ⊢
            rcases hih with ⟨he⟩
            exact ⟨evalsMono (evalsStepTrans hstep he) (by simp)⟩

private lemma evals_oneLit_spec (isFirst : Bool) (bits w : List Bool) (s : State)
    (hnonempty : isFirst = true → bits ≠ []) :
    match satLit bits with
    | some (l, rem) =>
      if l.2 < w.length then
        ∃ s' : State,
          s'.litIdx = (if isFirst then 0 else s.litIdx) ∧
          s'.clauseSat = ((if isFirst then false else s.clauseSat) || satValue w l) ∧
          Nonempty (EvalsToInTime satStep
            ⟨some (if isFirst then .clauseStart else .litStart), s, mkStk [] [] bits [] w⟩
            (some ⟨some .rewindW, s', mkStk [] [] rem [] w⟩)
            (2 * l.2 + 2))
      else
        Nonempty (EvalsToInTime satStep
          ⟨some (if isFirst then .clauseStart else .litStart), s, mkStk [] [] bits [] w⟩
          (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
          (2 * bits.length + w.length + 7))
    | none =>
      Nonempty (EvalsToInTime satStep
        ⟨some (if isFirst then .clauseStart else .litStart), s, mkStk [] [] bits [] w⟩
        (some ⟨none, initState, mkStk [false] [] [] [] []⟩)
        (2 * bits.length + w.length + 7)) := by
  cases bits with
  | nil =>
    cases isFirst with
    | true => exact absurd rfl (hnonempty rfl)
    | false =>
      simp only [satLit, Bool.false_eq_true, ↓reduceIte]
      have hstep :
          satStep ⟨some .litStart, s, mkStk [] [] [] [] w⟩ =
          some ⟨some .clearIO, { s with b1 := none, res := false }, mkStk [] [] [] [] w⟩ := by
        simp [satStep_eq, satProg, rejectStmt]
      exact ⟨evalsMono
        (evalsStepTrans hstep
          (evals_cleanup { s with b1 := none, res := false } [] [] [] [] w))
        (by simp; try omega)⟩
  | cons p t =>
    let s1 : State :=
      if isFirst then { s with b1 := some p, pol := p, litIdx := 0, clauseSat := false }
      else { s with b1 := some p, pol := p }
    have hstep :
        satStep ⟨some (if isFirst then .clauseStart else .litStart), s,
          mkStk [] [] (p :: t) [] w⟩ =
        some ⟨some .readUnary, s1, mkStk [] [] t [] w⟩ := by
      cases isFirst <;> simp [satStep_eq, satProg, s1]
    have hu := evals_readUnary_spec t [] w w s1 (by simp)
    simp only [List.length_nil, Nat.zero_add] at hu
    simp only [satLit]
    cases hrest : satUnary t with
    | none =>
      rw [hrest] at hu; dsimp only at hu
      rcases hu with ⟨he⟩
      exact ⟨evalsMono (evalsStepTrans hstep he) (by simp; try omega)⟩
    | some vr =>
      rcases vr with ⟨v, rem⟩
      rw [hrest] at hu; dsimp only at hu
      simp only [Option.map_some]
      by_cases hlt : v < w.length
      · rw [if_pos hlt] at hu ⊢
        rcases hu with ⟨s', hli, hcs, ⟨he⟩⟩
        refine ⟨s', ?_, ?_, ⟨evalsMono (evalsStepTrans hstep he) (by omega)⟩⟩
        · rw [hli]; cases isFirst <;> simp [s1]
        · rw [hcs]; cases isFirst <;> simp [s1]
      · rw [if_neg hlt] at hu ⊢
        rcases hu with ⟨he⟩
        exact ⟨evalsMono (evalsStepTrans hstep he) (by simp; try omega)⟩

private lemma evals_formula_aux (n : ℕ) :
    ∀ (bits w : List Bool) (s : State),
      bits.length ≤ n →
      Nonempty (EvalsToInTime satStep
        ⟨some .clauseStart, s, mkStk [] [] bits [] w⟩
        (some ⟨none, initState, mkStk [evalFormula w bits.length bits] [] [] [] []⟩)
        (2 * bits.length + w.length + 10)) := by
  induction n with
  | zero =>
    intro bits w s hle
    have hnil : bits = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
    subst hnil
    have hstep :
        satStep ⟨some .clauseStart, s, mkStk [] [] [] [] w⟩ =
        some ⟨some .clearIO, { s with b1 := none, res := true }, mkStk [] [] [] [] w⟩ := by
      simp [satStep_eq, satProg]
    have hev : evalFormula w ([] : List Bool).length [] = true := rfl
    rw [hev]
    exact ⟨evalsMono
      (evalsStepTrans hstep
        (evals_cleanup { s with b1 := none, res := true } [] [] [] [] w))
      (by simp)⟩
  | succ n ih =>
    intro bits w s hle
    cases bits with
    | nil =>
      have hstep :
          satStep ⟨some .clauseStart, s, mkStk [] [] [] [] w⟩ =
          some ⟨some .clearIO, { s with b1 := none, res := true }, mkStk [] [] [] [] w⟩ := by
        simp [satStep_eq, satProg]
      have hev : evalFormula w ([] : List Bool).length [] = true := rfl
      rw [hev]
      exact ⟨evalsMono
        (evalsStepTrans hstep
          (evals_cleanup { s with b1 := none, res := true } [] [] [] [] w))
        (by simp)⟩
    | cons b0 rest0 =>
      set bits := b0 :: rest0
      have hne : bits ≠ [] := List.cons_ne_nil _ _
      -- Literal 0
      have hlit0 := evals_oneLit_spec true bits w s (fun _ => hne)
      simp only [↓reduceIte, Bool.false_or] at hlit0
      cases hl0 : satLit bits with
      | none =>
        rw [hl0] at hlit0; dsimp only at hlit0
        have hev : evalFormula w bits.length bits = false := by
          simp [evalFormula, bits, satFormula, satClause, hl0]
        rw [hev]
        rcases hlit0 with ⟨he⟩
        exact ⟨evalsMono he (by omega)⟩
      | some ar1 =>
        rcases ar1 with ⟨l0, r1⟩
        rw [hl0] at hlit0; dsimp only at hlit0
        have hlen0 := satLit_length_lt hl0
        by_cases hlt0 : l0.2 < w.length
        · rw [if_pos hlt0] at hlit0
          rcases hlit0 with ⟨s1, hli1, hcs1, ⟨he0⟩⟩
          -- Dispatch rewindW (litIdx = 0) -> litStart (litIdx = 1)
          have hdisp0 :
              satStep ⟨some .rewindW, s1, mkStk [] [] r1 [] w⟩ =
              some ⟨some .litStart, { s1 with b1 := none, litIdx := 1 }, mkStk [] [] r1 [] w⟩ := by
            simp [satStep_eq, satProg, hli1]
          let s1' : State := { s1 with b1 := none, litIdx := 1 }
          have he0' : EvalsToInTime satStep
              ⟨some .clauseStart, s, mkStk [] [] bits [] w⟩
              (some ⟨some .litStart, s1', mkStk [] [] r1 [] w⟩)
              (2 * l0.2 + 3) :=
            evalsChain he0 (evalsStep hdisp0) (by omega)
          -- Literal 1
          have hlit1 := evals_oneLit_spec false r1 w s1' (by simp)
          simp only [Bool.false_eq_true, ↓reduceIte] at hlit1
          cases hl1 : satLit r1 with
          | none =>
            rw [hl1] at hlit1; dsimp only at hlit1
            have hev : evalFormula w bits.length bits = false := by
              simp [evalFormula, bits, satFormula, satClause, hl0, hl1]
            rw [hev]
            rcases hlit1 with ⟨he1⟩
            exact ⟨evalsChain he0' he1 (by omega)⟩
          | some br2 =>
            rcases br2 with ⟨l1, r2⟩
            rw [hl1] at hlit1; dsimp only at hlit1
            have hlen1 := satLit_length_lt hl1
            by_cases hlt1 : l1.2 < w.length
            · rw [if_pos hlt1] at hlit1
              rcases hlit1 with ⟨s2, hli2, hcs2, ⟨he1⟩⟩
              have hli2' : s2.litIdx = 1 := by simpa [s1'] using hli2
              have hdisp1 :
                  satStep ⟨some .rewindW, s2, mkStk [] [] r2 [] w⟩ =
                  some ⟨some .litStart, { s2 with b1 := none, litIdx := 2 },
                    mkStk [] [] r2 [] w⟩ := by
                simp [satStep_eq, satProg, hli2']
              let s2' : State := { s2 with b1 := none, litIdx := 2 }
              have he1' : EvalsToInTime satStep
                  ⟨some .clauseStart, s, mkStk [] [] bits [] w⟩
                  (some ⟨some .litStart, s2', mkStk [] [] r2 [] w⟩)
                  (2 * l0.2 + 2 * l1.2 + 6) :=
                evalsChain he0' (evalsAppend he1 (evalsStep hdisp1)) (by omega)
              -- Literal 2
              have hlit2 := evals_oneLit_spec false r2 w s2' (by simp)
              simp only [Bool.false_eq_true, ↓reduceIte] at hlit2
              cases hl2 : satLit r2 with
              | none =>
                rw [hl2] at hlit2; dsimp only at hlit2
                have hev : evalFormula w bits.length bits = false := by
                  simp [evalFormula, bits, satFormula, satClause, hl0, hl1, hl2]
                rw [hev]
                rcases hlit2 with ⟨he2⟩
                exact ⟨evalsChain he1' he2 (by omega)⟩
              | some cr3 =>
                rcases cr3 with ⟨l2, r3⟩
                rw [hl2] at hlit2; dsimp only at hlit2
                have hlen2 := satLit_length_lt hl2
                by_cases hlt2 : l2.2 < w.length
                · rw [if_pos hlt2] at hlit2
                  rcases hlit2 with ⟨s3, hli3, hcs3, ⟨he2⟩⟩
                  have hli3' : s3.litIdx = 2 := by simpa [s2'] using hli3
                  have hcs3' :
                      s3.clauseSat = (satValue w l0 || satValue w l1 || satValue w l2) := by
                    rw [hcs3]; simp only [s2', hcs2, s1', hcs1]
                  have hclause : satClause bits = some ((l0, l1, l2), r3) := by
                    simp [satClause, hl0, hl1, hl2]
                  have hform :
                      satFormula bits.length bits =
                        (satFormula r3.length r3).map (fun cs => (l0, l1, l2) :: cs) := by
                    have hlen_bits : bits.length = rest0.length + 1 := rfl
                    rw [hlen_bits, satFormula_succ_cons,
                      show satClause (b0 :: rest0) = some ((l0, l1, l2), r3) from hclause]
                    simp only [Option.bind_some]
                    have hr3le : r3.length ≤ rest0.length := by
                      have : r3.length + 6 ≤ bits.length := satClause_length_lt hclause
                      simp [bits] at this
                      omega
                    rw [satFormula_fuel_eq hr3le (le_refl _)]
                  by_cases hsat : s3.clauseSat = true
                  · -- Clause satisfied: jump to clauseStart on r3 and apply IH
                    have hdisp2 :
                        satStep ⟨some .rewindW, s3, mkStk [] [] r3 [] w⟩ =
                        some ⟨some .clauseStart, { s3 with b1 := none }, mkStk [] [] r3 [] w⟩ := by
                      simp [satStep_eq, satProg, hli3', hsat]
                    have hok : clauseOk w w.length (l0, l1, l2) = true := by
                      simp [clauseOk, hlt0, hlt1, hlt2, ← hcs3', hsat]
                    have hev : evalFormula w bits.length bits = evalFormula w r3.length r3 := by
                      simp only [evalFormula, hform]
                      cases satFormula r3.length r3 with
                      | none => rfl
                      | some cs => simp [hok]
                    rw [hev]
                    have hr3n : r3.length ≤ n := by omega
                    rcases ih r3 w { s3 with b1 := none } hr3n with ⟨herest⟩
                    have hpre := evalsAppend he1' (evalsAppend he2 (evalsStep hdisp2))
                    exact ⟨evalsChain hpre herest (by omega)⟩
                  · -- Clause unsatisfied: reject
                    have hsatf : s3.clauseSat = false := Bool.eq_false_iff.mpr hsat
                    have hdisp2 :
                        satStep ⟨some .rewindW, s3, mkStk [] [] r3 [] w⟩ =
                        some ⟨some .clearIO, { s3 with b1 := none, res := false },
                          mkStk [] [] r3 [] w⟩ := by
                      simp [satStep_eq, satProg, hli3', hsatf, rejectStmt]
                    have hok : clauseOk w w.length (l0, l1, l2) = false := by
                      simp [clauseOk, ← hcs3', hsatf]
                    have hev : evalFormula w bits.length bits = false := by
                      simp only [evalFormula, hform]
                      cases satFormula r3.length r3 with
                      | none => rfl
                      | some cs => simp [hok]
                    rw [hev]
                    have hpre := evalsAppend he1' (evalsAppend he2 (evalsStep hdisp2))
                    exact ⟨evalsChain hpre
                      (evals_cleanup { s3 with b1 := none, res := false } [] [] r3 [] w)
                      (by simp; omega)⟩
                · -- l2 out of bounds
                  rw [if_neg hlt2] at hlit2
                  have hclause : satClause bits = some ((l0, l1, l2), r3) := by
                    simp [satClause, hl0, hl1, hl2]
                  have hev : evalFormula w bits.length bits = false := by
                    have hlen_bits : bits.length = rest0.length + 1 := rfl
                    rw [evalFormula, hlen_bits, satFormula_succ_cons,
                      show satClause (b0 :: rest0) = some ((l0, l1, l2), r3) from hclause]
                    simp only [Option.bind_some]
                    cases satFormula rest0.length r3 with
                    | none => rfl
                    | some cs => simp [clauseOk, hlt2]
                  rw [hev]
                  rcases hlit2 with ⟨he2⟩
                  exact ⟨evalsChain he1' he2 (by omega)⟩
            · -- l1 out of bounds
              rw [if_neg hlt1] at hlit1
              have hev : evalFormula w bits.length bits = false := by
                have hlen_bits : bits.length = rest0.length + 1 := rfl
                rw [evalFormula, hlen_bits, satFormula_succ_cons]
                cases hc : satClause (b0 :: rest0) with
                | none => rfl
                | some cr =>
                  rcases cr with ⟨c, rest⟩
                  have hc' : satLit r2 = some (c.2.2, rest) ∧ c.1 = l0 ∧ c.2.1 = l1 := by
                    simp only [satClause, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.some.injEq] at hc
                    rcases hc with ⟨⟨a, r1'⟩, ha, ⟨b, r2'⟩, hb, ⟨d, r3'⟩, hd, hpair⟩
                    rw [show satLit (b0 :: rest0) = some (l0, r1) from hl0] at ha
                    injection ha with ha'
                    injection ha' with ha1 ha2
                    subst ha1 ha2
                    rw [hl1] at hb
                    injection hb with hb'
                    injection hb' with hb1 hb2
                    subst hb1 hb2
                    injection hpair with hcp hrp
                    subst hcp hrp
                    exact ⟨hd, rfl, rfl⟩
                  simp only [Option.bind_some]
                  cases satFormula rest0.length rest with
                  | none => rfl
                  | some cs => simp [clauseOk, hc'.2.2, hlt1]
              rw [hev]
              rcases hlit1 with ⟨he1⟩
              exact ⟨evalsChain he0' he1 (by omega)⟩
        · -- l0 out of bounds
          rw [if_neg hlt0] at hlit0
          have hev : evalFormula w bits.length bits = false := by
            have hlen_bits : bits.length = rest0.length + 1 := rfl
            rw [evalFormula, hlen_bits, satFormula_succ_cons]
            cases hc : satClause (b0 :: rest0) with
            | none => rfl
            | some cr =>
              rcases cr with ⟨c, rest⟩
              have hc1 : c.1 = l0 := by
                simp only [satClause, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.some.injEq] at hc
                rcases hc with ⟨⟨a, r1'⟩, ha, ⟨b, r2'⟩, hb, ⟨d, r3'⟩, hd, hpair⟩
                rw [show satLit (b0 :: rest0) = some (l0, r1) from hl0] at ha
                injection ha with ha'
                injection ha' with ha1 ha2
                subst ha1 ha2
                injection hpair with hcp hrp
                subst hcp hrp
                rfl
              simp only [Option.bind_some]
              cases satFormula rest0.length rest with
              | none => rfl
              | some cs => simp [clauseOk, hc1, hlt0]
          rw [hev]
          rcases hlit0 with ⟨he0⟩
          exact ⟨evalsMono he0 (by omega)⟩

/- ## Full end-to-end execution bound -/

private lemma satTM_outputs (p : List Bool × List Bool) :
    Nonempty (EvalsToInTime satStep
      ⟨some .decodeX, initState, mkStk (BitstringEncoding.bitEncode p) [] [] [] []⟩
      (some ⟨none, initState, mkStk [satR p] [] [] [] []⟩)
      (6 * p.1.length + 3 * p.2.length + 15)) := by
  rcases p with ⟨x, w⟩
  dsimp only
  have henc : BitstringEncoding.bitEncode (x, w) =
      delimit (BitstringEncoding.bitEncode x) ++ BitstringEncoding.bitEncode w := rfl
  rw [henc]
  rcases exists_evals_decodeX x (BitstringEncoding.bitEncode w) [] initState with ⟨s1, ⟨hdX⟩⟩
  simp only [List.append_nil] at hdX
  rcases exists_evals_decodeW w x.reverse [] s1 with ⟨s2, ⟨hdW⟩⟩
  simp only [List.append_nil] at hdW
  have hdec : EvalsToInTime satStep
      ⟨some .decodeX, initState,
        mkStk (delimit (BitstringEncoding.bitEncode x) ++ BitstringEncoding.bitEncode w) [] [] [] []⟩
      (some ⟨some .checkLenInit, s2, mkStk [] x.reverse [] w.reverse []⟩)
      (x.length + w.length + 2) :=
    evalsChain hdX hdW (by omega)
  cases hwr : w.reverse with
  | nil =>
    have hw0 : w = [] := by
      have : w.reverse.reverse = [].reverse := congrArg List.reverse hwr
      simpa using this
    subst hw0
    have hRf : satR (x, []) = false := by simp [satR]
    rw [hRf]
    have hstep :
        satStep ⟨some .checkLenInit, s2, mkStk [] x.reverse [] [] []⟩ =
        some ⟨some .clearIO, { s2 with b1 := none, res := false }, mkStk [] x.reverse [] [] []⟩ := by
      simp [satStep_eq, satProg, rejectStmt]
    have hcl := evalsStepTrans hstep
      (evals_cleanup { s2 with b1 := none, res := false } [] x.reverse [] [] [])
    exact ⟨evalsChain hdec hcl (by simp; omega)⟩
  | cons b0 wr =>
    rw [hwr] at hdec
    have hw_eq : wr.reverse ++ [b0] = w := by
      have h1 : (b0 :: wr).reverse = w := by rw [← hwr, List.reverse_reverse]
      simpa using h1
    have hwlen : w.length = wr.length + 1 := by
      have := congrArg List.length hwr
      simp at this
      omega
    have hstep :
        satStep ⟨some .checkLenInit, s2, mkStk [] x.reverse [] (b0 :: wr) []⟩ =
        some ⟨some .checkLenLoop, { s2 with b1 := some b0 }, mkStk [] x.reverse [] wr [b0]⟩ := by
      simp [satStep_eq, satProg]
    let s3 : State := { s2 with b1 := some b0 }
    by_cases hlen_eq : x.reverse.length = wr.length
    · have hw_match : w.length = x.length + 1 := by simp at hlen_eq; omega
      rw [satR_eq_evalFormula x w hw_match]
      rcases exists_evals_checkLenLoop_eq x.reverse [] wr [b0] s3 hlen_eq with ⟨s4, ⟨hloop⟩⟩
      simp only [List.reverse_reverse, List.append_nil, hw_eq] at hloop
      rcases evals_formula_aux x.length x w s4 (le_refl _) with ⟨hform⟩
      have hrest : EvalsToInTime satStep
          ⟨some .checkLenInit, s2, mkStk [] x.reverse [] (b0 :: wr) []⟩
          (some ⟨none, initState, mkStk [evalFormula w x.length x] [] [] [] []⟩)
          (3 * x.length + w.length + 12) :=
        evalsChain (evalsStepTrans hstep hloop) hform (by simp; omega)
      exact ⟨evalsChain hdec hrest (by omega)⟩
    · have hw_ne : w.length ≠ x.length + 1 := by simp at hlen_eq; omega
      have hRf : satR (x, w) = false := by simp [satR, hw_ne]
      rw [hRf]
      have hloop := evals_checkLenLoop_ne x.reverse [] wr [b0] s3 hlen_eq
      exact ⟨evalsChain hdec (evalsStepTrans hstep hloop) (by simp; omega)⟩

private theorem isPolyTime_satR : IsPolyTime satR := by
  refine ⟨{
    tm := satTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 14 + Polynomial.X
    outputsFun := fun p => by
      have h := Classical.choice (satTM_outputs p)
      have hpoly :
          (Polynomial.C 14 + Polynomial.X).eval (BitstringEncoding.bitEncode p).length =
            6 * p.1.length + 3 * p.2.length + 15 := by
        simp [bitEncode_pair_length]
        omega
      refine ⟨⟨h.steps, ?_⟩, h.steps_le_m.trans (le_of_eq hpoly.symm)⟩
      have hEq :
          (flip bind satStep)^[h.steps]
            (some (⟨some .decodeX, initState,
              mkStk (BitstringEncoding.bitEncode p) [] [] [] []⟩ : SatCfg)) =
            some (⟨none, initState, mkStk [satR p] [] [] [] []⟩ : SatCfg) :=
        h.evals_in_steps
      refine Eq.trans ?_ (Eq.trans hEq ?_)
      · congr 2
        unfold initList satTM
        congr 1
        funext k; fin_cases k <;> simp [BitstringEncoding.bitEncode, BitstringEncoding.toEncoding]
      · symm
        change (some (haltList satTM [satR p]) : Option SatCfg) = _
        congr 1
        unfold haltList satTM
        congr 1
        funext k; fin_cases k <;> simp
  }⟩

private lemma bool_eq_of_iff {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem solution : OMA.R_ComplexityTheory_NP_ne_coNP_R3.H1 := by
  unfold OMA.R_ComplexityTheory_NP_ne_coNP_R3.H1
  extract_lets Lit' Clause' unary' lit' clause' formula' R'
  have hl : ∀ bits, lit' bits = satLit bits := fun bits => by
    cases bits <;> rfl
  have hc : ∀ bits, clause' bits = satClause bits := fun bits => by
    simp only [clause', satClause, Option.bind_eq_bind]
    rw [hl bits]
    cases satLit bits with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      rw [hl a.2]
      cases satLit a.2 with
      | none => rfl
      | some b =>
        simp only [Option.bind_some, hl b.2]
        cases satLit b.2 <;> rfl
  have hf : ∀ k bits, formula' k bits = satFormula k bits := fun k => by
    induction k with
    | zero => intro bits; rfl
    | succ k ih =>
      intro bits
      change (if bits.isEmpty then some [] else
          (clause' bits).bind fun cr => (formula' k cr.2).bind fun cs => some (cr.1 :: cs)) =
        (if bits.isEmpty then some [] else
          (satClause bits).bind fun cr => (satFormula k cr.2).bind fun cs => some (cr.1 :: cs))
      split
      · rfl
      · rw [hc bits]
        cases satClause bits with
        | none => rfl
        | some cr =>
          simp only [Option.bind_some, ih]
          cases satFormula k cr.2 <;> rfl
  have hR : R' = satR := by
    funext ⟨x, w⟩
    simp only [R', satR, satValue, hf]
    cases satFormula x.length x with
    | none => simp only [Bool.and_false]
    | some cs =>
      apply bool_eq_of_iff
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      exact Iff.rfl
  rw [hR]
  exact isPolyTime_satR

end SatVerifierTM2

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R3.H1 :=
  SatVerifierTM2.solution
