import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1_H1_R1.H1 states the same proposition as OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H1_R1.H1,
-- solved in proofs/Arxiv.2610.08796.exists_isPolyTime_bayesNash.R3.H1.R1.H1.lean (LTS 4f38022). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/proofs/Arxiv.2610.08796.exists_isPolyTime_bayesNash.R3.H1.R1.H1.lean (via LTS Wiki)

-- Step Arxiv.2610.08796.exists_isPolyTime_bayesNash.R3.H1.R1.H1
-- Credit: @amtamasi

/-!
Exact rational LP perturbation and rounding for the Khachiyan reduction in
Shiva Kintali's algorithm for Vincent Conitzer's Bayesian simple security games.
Finite-machine arithmetic and encoding combinators are from @paynebrowning's
merged OMA proof #35697. The bounded folds and serialized list helpers are
adapted from @amtamasi's fixed-coverage recovery and subsequent local work.
The degeneracy analysis, tight-row and bordered-minor repair, Bird recurrence,
and margin theorem follow Robert Thomas Collins's Lean companion at commit
37e6f2f922555172c46ea3e29426e9132cb45d35. We adapt the companion to the
pinned library, homogenize to obtain a bounded witness, and prove an exact
finite-machine refinement on the board's binary lists. Bird's determinant
identity and its formal verification are supplied by Mathlib.
https://github.com/robbiemu/bayesian-simple-security-games
https://shivakintali.github.io/papers/SecurityGames-short.pdf

Companion software notice:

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

/- ### 1. Composition `x ↦ g (f x)` -/

private structure CompData where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Bool
  inG : tmG.Γ tmG.k₀ ≃ Bool

private abbrev CompData.CK (C : CompData) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompData.CΛ (C : CompData) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompData.Cσ (C : CompData) : Type := Option Bool × C.tmF.σ × C.tmG.σ

private abbrev CompData.cΓ (C : CompData) : C.CK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg

private def CompData.liftF (C : CompData) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def CompData.liftG (C : CompData) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt

private def CompData.cStmt (C : CompData) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)

private abbrev CompData.cTM (C : CompData) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt

private abbrev CompData.mkCfg (C : CompData) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩

private abbrev CompData.initVar (C : CompData) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)

@[simp]
private def CompData.mergeF (C : CompData)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []

private def CompData.embedF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)

private lemma comp_stepAux_liftF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [CompData.liftF, TM2.stepAux, CompData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmF (C : CompData) (v1 : Option Bool) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (comp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

@[simp]
private def CompData.mergeG (C : CompData)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []

private def CompData.embedG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)

private lemma comp_stepAux_liftG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [CompData.liftG, TM2.stepAux, CompData.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (comp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval

private lemma comp_phase0 (C : CompData) (ws : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompData.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [CompData.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]

private lemma comp_phase1 (C : CompData) (zs : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompData.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [CompData.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]

theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map Mg.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := γ)).encode (g (f x)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    let Z : List Bool := bitEncode (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

/- ### 2. Pairing with identity `x ↦ (x, f x)` -/

private structure PairIdData where
  tmF : FinTM2
  inF : tmF.Γ tmF.k₀ ≃ Bool
  outF : tmF.Γ tmF.k₁ ≃ Bool

private abbrev PairIdData.PK (D : PairIdData) : Type := Fin 4 ⊕ D.tmF.K
private abbrev PairIdData.PΛ (D : PairIdData) : Type := Fin 5 ⊕ D.tmF.Λ
private abbrev PairIdData.Pσ (D : PairIdData) : Type := Option Bool × D.tmF.σ

private abbrev PairIdData.pΓ (D : PairIdData) : D.PK → Type
  | Sum.inl _ => Bool
  | Sum.inr kf => D.tmF.Γ kf

private def PairIdData.liftF (D : PairIdData) (next : D.PΛ) :
    TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (D.liftF next q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2)) (D.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (D.liftF next q₁) (D.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (l v.2))
  | .halt => .goto (fun _ => next)

private def PairIdData.pStmt (D : PairIdData) : D.PΛ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.push (Sum.inl 2) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 0)))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr D.tmF.k₀) (fun v => D.inF.invFun (v.1.getD false))
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr D.tmF.main)))
  | Sum.inl 2 =>
    .pop (Sum.inr D.tmF.k₁) (fun v o => (o.map D.outF.toFun, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 3))))
        (.push (Sum.inl 3) (fun _ => false)
          (.goto (fun _ => Sum.inl 4))))
  | Sum.inl 4 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.push (Sum.inl 3) (fun _ => true)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 4)))))
        .halt)
  | Sum.inr lf => D.liftF (Sum.inl 2) (D.tmF.m lf)

private abbrev PairIdData.pTM (D : PairIdData) : FinTM2 where
  K := D.PK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 3
  Γ := D.pΓ
  Λ := D.PΛ
  main := Sum.inl 0
  σ := D.Pσ
  initialState := (none, D.tmF.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := D.pStmt

private abbrev PairIdData.mkCfg (D : PairIdData) (l : Option D.PΛ) (v : D.Pσ)
    (S : ∀ k : D.PK, List (D.pΓ k)) : D.pTM.Cfg :=
  ⟨l, v, S⟩

private abbrev PairIdData.initVar (D : PairIdData) : D.Pσ :=
  (none, D.tmF.initialState)

@[simp]
private def PairIdData.mergeF (D : PairIdData)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (Sf : ∀ kf, List (D.tmF.Γ kf)) : ∀ k : D.PK, List (D.pΓ k)
  | Sum.inr kf => Sf kf
  | other => baseStk other

private def PairIdData.embedF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k)) (c : D.tmF.Cfg) : D.pTM.Cfg :=
  D.mkCfg
    (match c.l with
      | some lf => some (Sum.inr lf)
      | none => some next)
    (v1, c.var)
    (D.mergeF baseStk c.stk)

private lemma pairId_stepAux_liftF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (q : TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ) (vf : D.tmF.σ) (Sf : ∀ kf, List (D.tmF.Γ kf)) :
    TM2.stepAux (D.liftF next q) (v1, vf) (D.mergeF baseStk Sf) =
      D.embedF next v1 baseStk (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (f vf :: D.mergeF baseStk Sf (Sum.inr kf)) =
        D.mergeF baseStk (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [PairIdData.liftF, TM2.stepAux, PairIdData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (D.mergeF baseStk Sf (Sum.inr kf)).tail =
        D.mergeF baseStk (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [PairIdData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [PairIdData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma pairId_sim_tmF (D : PairIdData) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (s : ℕ) (c c' : D.tmF.Cfg)
    (heval : (flip bind D.tmF.step)^[s] (some c) = some c') :
    (flip bind D.pTM.step)^[s] (some (D.embedF (Sum.inl 2) v1 baseStk c)) =
      some (D.embedF (Sum.inl 2) v1 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind D.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind D.tmF.step)^[s] (some (TM2.stepAux (D.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : D.pTM.step (D.embedF (Sum.inl 2) v1 baseStk ⟨some lf, vf, Sf⟩) =
          some (D.embedF (Sum.inl 2) v1 baseStk (TM2.stepAux (D.tmF.m lf) vf Sf)) :=
        congrArg some (pairId_stepAux_liftF D (Sum.inl 2) v1 baseStk (D.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

private lemma pairId_p0 (D : PairIdData) (xs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h0 : S (Sum.inl 0) = xs) :
    ∃ S₁ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[xs.length + 1] (some (D.mkCfg (some (Sum.inl 0)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) ∧
      S₁ (Sum.inl 0) = [] ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 2) = xs.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) [], ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, Function.update S (Sum.inl 0) []⟩
      simp [PairIdData.pStmt, h0]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) :=
      Function.update
        (Function.update (Function.update S (Sum.inl 0) xs) (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 0)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 0)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 0), D.initVar, S'⟩
      simp [PairIdData.pStmt, h0, S']
    have hS'0 : S' (Sum.inl 0) = xs := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    have hS'2 : S' (Sum.inl 2) = b :: S (Sum.inl 2) := by simp [S']
    obtain ⟨S₁, heval, h10, h11, h12, h1other⟩ := ih S' hS'0
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [h12, hS'2, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk2
      rw [h1other k hk0 hk1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma pairId_p1 (D : PairIdData) (ys : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₂ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ys.length + 1] (some (D.mkCfg (some (Sum.inl 1)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂) ∧
      S₂ (Sum.inl 1) = [] ∧
      S₂ (Sum.inr D.tmF.k₀) = ys.reverse.map D.inF.invFun ++ S (Sum.inr D.tmF.k₀) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inr D.tmF.k₀ → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inr D.tmF.main), D.initVar, Function.update S (Sum.inl 1) []⟩
      simp [PairIdData.pStmt, h1]
    · intro k hk1 _
      exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) ys)
      (Sum.inr D.tmF.k₀) (D.inF.invFun b :: S (Sum.inr D.tmF.k₀))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, S'⟩
      simp [PairIdData.pStmt, h1, S']
    have hS'1 : S' (Sum.inl 1) = ys := by simp [S']
    have hS'kf : S' (Sum.inr D.tmF.k₀) = D.inF.invFun b :: S (Sum.inr D.tmF.k₀) := by simp [S']
    obtain ⟨S₂, heval, h21, h2kf, h2other⟩ := ih S' hS'1
    refine ⟨S₂, ?_, h21, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kf, hS'kf, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk1 hkf
      rw [h2other k hk1 hkf]
      simp [S', Function.update_of_ne hkf, Function.update_of_ne hk1]

private lemma pairId_p2 (D : PairIdData) (ws : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hw : S (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun) :
    ∃ S₄ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ws.length + 1] (some (D.mkCfg (some (Sum.inl 2)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S₄) ∧
      S₄ (Sum.inr D.tmF.k₁) = [] ∧
      S₄ (Sum.inl 1) = ws.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inr D.tmF.k₁ → k ≠ Sum.inl 1 → S₄ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr D.tmF.k₁) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, Function.update S (Sum.inr D.tmF.k₁) []⟩
      simp [PairIdData.pStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inr D.tmF.k₁) (ws.map D.outF.invFun))
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 2)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 2)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 2), D.initVar, S'⟩
      simp [PairIdData.pStmt, hw, S']
    have hS'kf1 : S' (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    obtain ⟨S₄, heval, h4kf1, h41, h4other⟩ := ih S' hS'kf1
    refine ⟨S₄, ?_, h4kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h41, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk1
      rw [h4other k hkf1 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hkf1]

private lemma pairId_p3 (D : PairIdData) (zs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hz : S (Sum.inl 1) = zs) :
    ∃ S₅ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[zs.length + 1] (some (D.mkCfg (some (Sum.inl 3)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅) ∧
      S₅ (Sum.inl 1) = [] ∧
      S₅ (Sum.inl 3) = false :: (zs.reverse ++ S (Sum.inl 3)) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 3 → S₅ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₅ : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) [])
      (Sum.inl 3) (false :: S (Sum.inl 3))
    refine ⟨S₅, ?_, by simp [S₅], by simp [S₅], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S₅⟩
      simp [PairIdData.pStmt, hz, S₅]
    · intro k hk1 hk3
      simp [S₅, Function.update_of_ne hk3, Function.update_of_ne hk1]
  | cons b zs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) zs)
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 3)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, S'⟩
      simp [PairIdData.pStmt, hz, S']
    have hS'1 : S' (Sum.inl 1) = zs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = b :: S (Sum.inl 3) := by simp [S']
    obtain ⟨S₅, heval, h51, h53, h5other⟩ := ih S' hS'1
    refine ⟨S₅, ?_, h51, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h53, hS'3, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk1 hk3
      rw [h5other k hk1 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk1]

private lemma pairId_p4 (D : PairIdData) (rs acc : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k))
    (hr : S (Sum.inl 2) = rs) (hacc : S (Sum.inl 3) = acc) :
    ∃ S₆ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[rs.length + 1] (some (D.mkCfg (some (Sum.inl 4)) D.initVar S)) =
        some (D.mkCfg none D.initVar S₆) ∧
      S₆ (Sum.inl 2) = [] ∧
      S₆ (Sum.inl 3) = delimitRevAux rs acc ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 3 → S₆ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp [delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨none, D.initVar, Function.update S (Sum.inl 2) []⟩
      simp [PairIdData.pStmt, hr]
    · intro k hk2 _
      exact Function.update_of_ne hk2 _ _
  | cons b rs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inl 3) (true :: b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S'⟩
      simp [PairIdData.pStmt, hr, S']
    have hS'2 : S' (Sum.inl 2) = rs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = true :: b :: acc := by simp [S', hacc]
    obtain ⟨S₆, heval, h62, h63, h6other⟩ := ih (true :: b :: acc) S' hS'2 hS'3
    refine ⟨S₆, ?_, h62, h63, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hk3
      rw [h6other k hk2 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk2]

theorem isPolyTime_pairId {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (x, f x)) := by
  rcases hf with ⟨Mf⟩
  let D : PairIdData := {
    tmF := Mf.tm
    inF := Mf.inputAlphabet
    outF := Mf.outputAlphabet
  }
  let Bf : ℕ := maxPushes D.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + Mf.time + Polynomial.C 2 * polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime D.pTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := α × β)).encode (x, f x))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    change Nonempty (TM2OutputsInTime D.pTM (List.map (Equiv.refl Bool).invFun L)
      (some (List.map (Equiv.refl Bool).invFun (delimit L ++ Y))) (totalTime.eval L.length))
    have hmapL : List.map (Equiv.refl Bool).invFun L = L := by simp [Equiv.refl]
    have hmapP : List.map (Equiv.refl Bool).invFun (delimit L ++ Y) = delimit L ++ Y := by
      simp [Equiv.refl]
    rw [hmapL, hmapP]
    have hMf_out : TM2OutputsInTime D.tmF (L.map D.inF.invFun)
        (some (Y.map D.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le D.tmF hMf_out.steps _ _ hMf_out.evals_in_steps D.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le D.tmF (L.map D.inF.invFun) D.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    let c0 := initList D.pTM L
    have hc0_eq : c0 = D.mkCfg (some (Sum.inl 0)) D.initVar c0.stk := rfl
    have hc0_in : c0.stk (Sum.inl 0) = L := by simp [c0, PairIdData.pTM, initList]
    have hc0_other : ∀ k : D.PK, k ≠ Sum.inl 0 → c0.stk k = [] := by
      intro k hk; simp [c0, PairIdData.pTM, initList, hk]
    obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_2, hS1_other⟩ := pairId_p0 D L c0.stk hc0_in
    rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
    rw [hc0_other (Sum.inl 2) (by simp), List.append_nil] at hS1_2
    obtain ⟨S₂, hp1, hS2_1, hS2_kf0, hS2_other⟩ := pairId_p1 D L.reverse S₁ hS1_1
    have hS1_kf0 : S₁ (Sum.inr D.tmF.k₀) = [] := by
      rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
    rw [List.reverse_reverse, hS1_kf0, List.append_nil] at hS2_kf0
    have hcfg2_eq : D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂ =
        D.embedF (Sum.inl 2) none S₂ (initList D.tmF (L.map D.inF.invFun)) := by
      dsimp [PairIdData.embedF, PairIdData.mkCfg, PairIdData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf)
      · rfl
      · by_cases hkf : kf = D.tmF.k₀
        · subst hkf; simp [hS2_kf0]
        · simp only [PairIdData.mergeF, hkf, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkf]),
            hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
    have hp2 := pairId_sim_tmF D none S₂ hMf_out.steps _ _ hMf_out.evals_in_steps
    let c3 := D.embedF (Sum.inl 2) none S₂ (haltList D.tmF (Y.map D.outF.invFun))
    have hc3_eq : c3 = D.mkCfg (some (Sum.inl 2)) D.initVar c3.stk := rfl
    have hc3_kf1 : c3.stk (Sum.inr D.tmF.k₁) = Y.map D.outF.invFun := by
      dsimp [c3, PairIdData.embedF]; simp [haltList]
    obtain ⟨S₄, hp3, hS4_kf1, hS4_1, hS4_other⟩ := pairId_p2 D Y c3.stk hc3_kf1
    have hc3_1 : c3.stk (Sum.inl 1) = [] := by
      dsimp [c3, PairIdData.embedF]; exact hS2_1
    rw [hc3_1, List.append_nil] at hS4_1
    obtain ⟨S₅, hp4, hS5_1, hS5_3, hS5_other⟩ := pairId_p3 D Y.reverse S₄ hS4_1
    have hS4_3 : S₄ (Sum.inl 3) = [] := by
      rw [hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
        hc0_other _ (by simp)]
    rw [List.reverse_reverse, hS4_3, List.append_nil] at hS5_3
    have hS5_2 : S₅ (Sum.inl 2) = L.reverse := by
      rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp)]; exact hS1_2
    obtain ⟨S₆, hp5, hS6_2, hS6_3, hS6_other⟩ :=
      pairId_p4 D L.reverse (false :: Y) S₅ hS5_2 hS5_3
    rw [delimitRevAux_reverse] at hS6_3
    have hhalt_eq : D.mkCfg none D.initVar S₆ = haltList D.pTM (delimit L ++ Y) := by
      dsimp [PairIdData.mkCfg, PairIdData.initVar, haltList, PairIdData.pTM]
      congr 1; funext k; rcases k with (i | kf)
      · fin_cases i
        · rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
            hS4_other _ (by simp) (by simp)]
          dsimp [c3, PairIdData.embedF]
          rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
        · rw [hS6_other _ (by simp) (by simp)]; exact hS5_1
        · exact hS6_2
        · simp [hS6_3]
      · simp only [show (Sum.inr kf : D.PK) ≠ Sum.inl 3 by simp, ↓reduceDIte]
        rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = D.tmF.k₁
        · subst hkf1; exact hS4_kf1
        · rw [hS4_other _ (by simp [hkf1]) (by simp)]
          dsimp [c3, PairIdData.embedF, haltList]; simp [hkf1]
    let e0 : EvalsTo D.pTM.step c0 (some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁)) :=
      ⟨L.length + 1, by rw [hc0_eq]; exact hp0⟩
    let e1 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) (some c3) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨L.reverse.length + 1, hp1⟩
        ⟨hMf_out.steps, by rw [hcfg2_eq]; exact hp2⟩
    let e2 : EvalsTo D.pTM.step c3 (some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨Y.length + 1, by rw [hc3_eq]; exact hp3⟩
        ⟨Y.reverse.length + 1, hp4⟩
    let e3 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)
        (some (haltList D.pTM (delimit L ++ Y))) :=
      ⟨L.reverse.length + 1, by rw [← hhalt_eq]; exact hp5⟩
    let eAll := EvalsTo.trans D.pTM.step _ _ _ e0
      (EvalsTo.trans D.pTM.step _ _ _ e1 (EvalsTo.trans D.pTM.step _ _ _ e2 e3))
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, e3, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ⟨{
    tm := D.pTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

/- ### 3. `Prod.fst` and `dropFirst : ((x, u), v) ↦ (u, v)` -/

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

private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [fstTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : fstTM.step (mkFstCfg (some 0) none (delimit (b :: xs) ++ rest) acc) =
        some (mkFstCfg (some 0) none (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [fstTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨none, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : fstTM.step (mkFstCfg (some 2) none acc (b :: zs)) =
        some (mkFstCfg (some 2) none (b :: acc) zs) := by
      change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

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
    change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [dropFirstTM, delimit, List.cons_append, TM2.step,
      TM2.stepAux, Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some,
      Bool.cond_false, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [dropFirstTM, delimit, List.cons_append, TM2.step, TM2.stepAux,
        Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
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

/- ### 4. Basic encoding lemmas, `snd`, `const`, `ite`, `singleton`, `append` -/

private def delimit2RevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimit2RevAux rest (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_append (xs ys acc : List Bool) :
    delimit2RevAux (xs ++ ys) acc = delimit2RevAux ys (delimit2RevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_reverse (A B G : List Bool) :
    delimit2RevAux A.reverse (true :: false :: (delimit B ++ G)) =
      delimit (delimit A ++ B) ++ G := by
  induction A with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimit2RevAux_append, ih, delimit2RevAux, delimit,
      List.cons_append]

lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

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
    change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [sndTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, Function.update_self,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [sndTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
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
    change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [constTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [constTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u; cases u; rfl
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

private abbrev selectTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ _ => none)
        (.pop 0 (fun _ o => o)
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))
              (.load (fun _ => none) (.goto (fun _ => 4))))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.goto (fun _ => 3)))
    | 3 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          .halt)
    | 4 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none) (.goto (fun _ => 4)))
          (.load (fun _ => none) .halt))

private abbrev mkSelCfg (l : Option (Fin 5)) (s0 s1 : List Bool) : selectTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sel_p1 (xs rest acc : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1]
      (some (mkSelCfg (some 1) (delimit xs ++ rest) acc)) =
      some (mkSelCfg (some 2) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 1) (delimit (b :: xs) ++ rest) acc) =
        some (mkSelCfg (some 1) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p2 (rest s1 : List Bool) :
    (flip bind selectTM.step)^[rest.length + 1] (some (mkSelCfg (some 2) rest s1)) =
      some (mkSelCfg (some 3) [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : selectTM.step (mkSelCfg (some 2) (b :: rest) s1) =
        some (mkSelCfg (some 2) rest s1) := by
      change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma sel_p3 (zs acc : List Bool) :
    (flip bind selectTM.step)^[zs.length + 1] (some (mkSelCfg (some 3) acc zs)) =
      some (mkSelCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : selectTM.step (mkSelCfg (some 3) acc (b :: zs)) =
        some (mkSelCfg (some 3) (b :: acc) zs) := by
      change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p4 (xs u : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1] (some (mkSelCfg (some 4) (delimit xs ++ u) [])) =
      some (mkSelCfg none u []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 4) (delimit (b :: xs) ++ u) []) =
        some (mkSelCfg (some 4) (delimit xs ++ u) []) := by
      change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  refine ⟨{
    tm := selectTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => ?_
  }⟩
  rcases p with ⟨b, u, v⟩
  let U : List Bool := bitEncode u
  let V : List Bool := bitEncode v
  let inp : List Bool := true :: b :: false :: (delimit U ++ V)
  change TM2OutputsInTime selectTM (List.map (Equiv.refl Bool).invFun inp)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (if b then u else v))))
    ((Polynomial.X + Polynomial.C 4).eval inp.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList selectTM inp = mkSelCfg (some 0) inp [] := rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhalt : mkSelCfg none V [] = haltList selectTM V := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 4) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp4 := sel_p4 U V
    rw [hhalt] at hp4
    let eAll := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp4⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, EvalsTo.trans]
    simp only [inp, List.length_cons, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  · simp only [↓reduceIte]
    have hhalt : mkSelCfg none U [] = haltList selectTM U := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 1) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp1 := sel_p1 U V []
    rw [List.append_nil] at hp1
    have hp2 := sel_p2 V U.reverse
    have hp3 := sel_p3 U.reverse []
    rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
    let e01 := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp1⟩
    let e23 := EvalsTo.trans selectTM.step _ _ _ ⟨V.length + 1, hp2⟩ ⟨U.reverse.length + 1, hp3⟩
    let eAll := EvalsTo.trans selectTM.step _ _ _ e01 e23
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, e01, e23, EvalsTo.trans]
    simp only [inp, List.length_reverse, List.length_cons, List.length_append, length_delimit,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair ht he)) isPolyTime_select

private abbrev singletonTM : FinTM2 where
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
          (.push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)

private abbrev mkSingCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : singletonTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sing_p0 (xs acc : List Bool) :
    (flip bind singletonTM.step)^[xs.length + 1] (some (mkSingCfg (some 0) xs acc)) =
      some (mkSingCfg (some 1) [false] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 0) (b :: xs) acc) =
        some (mkSingCfg (some 0) xs (b :: acc)) := by
      change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sing_p1 (rs acc : List Bool) :
    (flip bind singletonTM.step)^[rs.length + 1] (some (mkSingCfg (some 1) acc rs)) =
      some (mkSingCfg none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, delimitRevAux,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 1) acc (b :: rs)) =
        some (mkSingCfg (some 1) (true :: b :: acc) rs) := by
      change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]

theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) := by
  refine ⟨{
    tm := singletonTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime singletonTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode [x])))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [bitEncode_singleton]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList singletonTM X = mkSingCfg (some 0) X [] := rfl
  have hhalt : mkSingCfg none (delimit X) [] = haltList singletonTM (delimit X) := rfl
  have hp0 := sing_p0 X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 X.reverse [false]
  rw [delimitRevAux_reverse, List.append_nil, hhalt] at hp1
  let eAll := EvalsTo.trans singletonTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

private abbrev appendTM : FinTM2 where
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
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          .halt)

private abbrev mkAppCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : appendTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma app_p0 (xs rest acc : List Bool) :
    (flip bind appendTM.step)^[xs.length + 1]
      (some (mkAppCfg (some 0) (delimit xs ++ rest) acc)) =
      some (mkAppCfg (some 1) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [appendTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : appendTM.step (mkAppCfg (some 0) (delimit (b :: xs) ++ rest) acc) =
        some (mkAppCfg (some 0) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [appendTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma app_p1 (zs acc : List Bool) :
    (flip bind appendTM.step)^[zs.length + 1] (some (mkAppCfg (some 1) acc zs)) =
      some (mkAppCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : appendTM.step (mkAppCfg (some 1) acc (b :: zs)) =
        some (mkAppCfg (some 1) (b :: acc) zs) := by
      change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  refine ⟨{
    tm := appendTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let Y : List Bool := bitEncode p.2
  change TM2OutputsInTime appendTM (List.map (Equiv.refl Bool).invFun (delimit X ++ Y))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (p.1 ++ p.2))))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ Y).length)
  rw [bitEncode_append]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList appendTM (delimit X ++ Y) = mkAppCfg (some 0) (delimit X ++ Y) [] := rfl
  have hhalt : mkAppCfg none (X ++ Y) [] = haltList appendTM (X ++ Y) := rfl
  have hp0 := app_p0 X Y []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := app_p1 X.reverse Y
  rw [List.reverse_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans appendTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

/- ### 5. Bounded contextual list fold `isPolyTime_foldlCtx` and list combinators -/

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
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftI next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftI next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftI next q₁) (C.liftI next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftS next q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftS next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftS next q₁) (C.liftS next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .goto (fun _ => next)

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
  induction q generalizing vi Si with
  | push ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (f vi :: C.mergeI baseStk Si (Sum.inr (Sum.inl ki))) =
        C.mergeI baseStk (Function.update Si ki (f vi :: Si ki)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vi _
  | peek _ _ _ ih => simp only [FoldData.liftI, TM2.stepAux, FoldData.mergeI]; exact ih _ Si
  | pop ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (C.mergeI baseStk Si (Sum.inr (Sum.inl ki))).tail =
        C.mergeI baseStk (Function.update Si ki (Si ki).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftI, TM2.stepAux]; exact ih _ Si
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftI, TM2.stepAux]
    cases p vi
    · simp only [Bool.cond_false]; exact ih₂ vi Si
    · simp only [Bool.cond_true]; exact ih₁ vi Si
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmI (C : FoldData) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | li, vi, Si⟩
    · change (flip bind C.tmI.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmI.step)^[s] (some (TM2.stepAux (C.tmI.m li) vi Si)) = some c' at heval
      have hstep : C.fTM.step (C.embedI (Sum.inl 2) v1 v3 baseStk ⟨some li, vi, Si⟩) =
          some (C.embedI (Sum.inl 2) v1 v3 baseStk (TM2.stepAux (C.tmI.m li) vi Si)) :=
        congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
      rw [hstep]; exact ih _ heval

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
  induction q generalizing vs Ss with
  | push ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (f vs :: C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))) =
        C.mergeS baseStk (Function.update Ss ks (f vs :: Ss ks)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vs _
  | peek _ _ _ ih => simp only [FoldData.liftS, TM2.stepAux, FoldData.mergeS]; exact ih _ Ss
  | pop ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))).tail =
        C.mergeS baseStk (Function.update Ss ks (Ss ks).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftS, TM2.stepAux]; exact ih _ Ss
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftS, TM2.stepAux]
    cases p vs
    · simp only [Bool.cond_false]; exact ih₂ vs Ss
    · simp only [Bool.cond_true]; exact ih₁ vs Ss
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmS (C : FoldData) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | ls, vs, Ss⟩
    · change (flip bind C.tmS.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmS.step)^[s] (some (TM2.stepAux (C.tmS.m ls) vs Ss)) = some c' at heval
      have hstep : C.fTM.step (C.embedS (Sum.inl 9) v1 v2 baseStk ⟨some ls, vs, Ss⟩) =
          some (C.embedS (Sum.inl 9) v1 v2 baseStk (TM2.stepAux (C.tmS.m ls) vs Ss)) :=
        congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
      rw [hstep]; exact ih _ heval

@[simp]
private def FoldData.loopStk (C : FoldData) (A rem B : List Bool) :
    ∀ k : C.FK, List (C.fΓ k)
  | Sum.inl 0 => rem
  | Sum.inl 1 => A.reverse
  | Sum.inl 2 => B.reverse
  | _ => []

private abbrev FoldData.loopCfg (C : FoldData) (A rem B : List Bool) : C.fTM.Cfg :=
  C.mkCfg (some (Sum.inl 3)) C.initVar (C.loopStk A rem B)

private lemma fold_p0 (C : FoldData) (xs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit xs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[xs.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 4) = xs.reverse ++ S (Sum.inl 4) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 0) (delimit xs ++ rest))
          (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 4) (b :: S (Sum.inl 4))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h11, h14, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk4
      rw [h1other k hk0 hk1 hk4]
      simp [S', Function.update_of_ne hk4, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma fold_p1 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₂ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂) ∧
      S₂ (Sum.inl 4) = [] ∧
      S₂ (Sum.inr (Sum.inl C.tmI.k₀)) =
        ys.reverse.map C.inI.invFun ++ S (Sum.inr (Sum.inl C.tmI.k₀)) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inl C.tmI.k₀) → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inl C.tmI.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inr (Sum.inl C.tmI.k₀))
      (C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₂, heval, h24, h2ki, h2other⟩ := ih S' (by simp [S'])
    have hS'ki : S' (Sum.inr (Sum.inl C.tmI.k₀)) =
        C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)) := by simp [S']
    refine ⟨S₂, ?_, h24, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2ki, hS'ki, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk4 hki
      rw [h2other k hk4 hki]
      simp [S', Function.update_of_ne hki, Function.update_of_ne hk4]

private lemma fold_p2 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmI.k₁)) = ws.map C.outI.invFun) :
    ∃ S₃ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 2)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₃) ∧
      S₃ (Sum.inr (Sum.inl C.tmI.k₁)) = [] ∧
      S₃ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmI.k₁) → k ≠ Sum.inl 2 → S₃ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hki1 _; exact Function.update_of_ne hki1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) (ws.map C.outI.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 2)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 2)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 2), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₃, heval, h3ki1, h32, h3other⟩ := ih S' (by simp [S'])
    refine ⟨S₃, ?_, h3ki1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h32, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hki1 hk2
      rw [h3other k hki1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hki1]

private lemma fold_p4 (C : FoldData) (gs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit gs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[gs.length + 1] (some (C.mkCfg (some (Sum.inl 4)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 3) = gs.reverse ++ S (Sum.inl 3) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 3 → S₁ k = S k := by
  induction gs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _; exact Function.update_of_ne hk0 _ _
  | cons b gs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 0) (delimit gs ++ rest))
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 4)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 4)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 4), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h13, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h13, show S' (Sum.inl 3) = b :: S (Sum.inl 3) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk3
      rw [h1other k hk0 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk0]

private lemma fold_p5 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (hz : S (Sum.inl 3) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 5)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S₁) ∧
      S₁ (Sum.inl 3) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun false :: (zs.reverse.map C.inS.invFun ++ S (Sum.inr (Sum.inr C.tmS.k₀))) ∧
      ∀ k, k ≠ Sum.inl 3 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S₁⟩
      simp [FoldData.fStmt, hz, S₁]
    · intro k hk3 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk3]
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) zs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 5)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, S'⟩
      simp [FoldData.fStmt, hz, S']
    obtain ⟨S₁, heval, h13, h1ks0, h1other⟩ := ih S' (by simp [S'])
    have hS'ks : S' (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)) := by simp [S']
    refine ⟨S₁, ?_, h13, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h1ks0, hS'ks, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk3 hks0
      rw [h1other k hk3 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk3]

private lemma fold_p6 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 2) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 6)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        (true :: false :: delimitRevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁, delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S₁⟩
      simp [FoldData.fStmt, hr, S₁]
    · intro k hk2 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk2]
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 6)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h12, h1ks0, h1other⟩ :=
      ih (true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h12, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hks0
      rw [h1other k hk2 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk2]

private lemma fold_p7 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 1) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 7)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      S₁ (Sum.inl 4) = rs.reverse ++ S (Sum.inl 4) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) = (delimit2RevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp,
      by simp [delimit2RevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, hr]
    · intro k hk1 _ _; exact Function.update_of_ne hk1 _ _
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 1) rs)
          (Sum.inl 4) (b :: S (Sum.inl 4)))
        (Sum.inr (Sum.inr C.tmS.k₀))
        (C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun b ::
          S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 7)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h11, h14, h1ks0, h1other⟩ :=
      ih (true :: true :: true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h11, ?_, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk1 hk4 hks0
      rw [h1other k hk1 hk4 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk4, Function.update_of_ne hk1]

private lemma fold_p8 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 8)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₁) ∧
      S₁ (Sum.inl 4) = [] ∧
      S₁ (Sum.inl 1) = ys.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmS.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 8)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₁, heval, h14, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h14, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk4 hk1
      rw [h1other k hk4 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hk4]

private lemma fold_p9 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inr C.tmS.k₁)) = ws.map C.outS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 9)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₁)) = [] ∧
      S₁ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inr C.tmS.k₁) → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hks1 _; exact Function.update_of_ne hks1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) (ws.map C.outS.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 9)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 9)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 9), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₁, heval, h1ks1, h12, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h1ks1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h12, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hks1 hk2
      rw [h1other k hks1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hks1]

private lemma fold_p10 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 10)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      ∀ k, k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, h1]
    · intro k hk1; exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update S (Sum.inl 1) ys
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 10)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 10)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 10), C.initVar, S'⟩
      simp [FoldData.fStmt, h1, S']
    obtain ⟨S₁, heval, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h11, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk1
      rw [h1other k hk1]
      exact Function.update_of_ne hk1 _ _

private lemma fold_p11 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h2 : S (Sum.inl 2) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 11)) C.initVar S)) =
        some (C.mkCfg none C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inl 0) = zs.reverse ++ S (Sum.inl 0) ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 0 → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨none, C.initVar, Function.update S (Sum.inl 2) []⟩
      simp [FoldData.fStmt, h2]
    · intro k hk2 _; exact Function.update_of_ne hk2 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) zs)
      (Sum.inl 0) (b :: S (Sum.inl 0))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 11)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, S'⟩
      simp [FoldData.fStmt, h2, S']
    obtain ⟨S₁, heval, h12, h10, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h12, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, show S' (Sum.inl 0) = b :: S (Sum.inl 0) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk2 hk0
      rw [h1other k hk2 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hk2]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : List Bool)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (hMs : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step
      (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B'))
      (4 * N + 2 * M + 8 + ps.eval (5 * N + 2 * M + 3))) := by
  have hp3 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.mkCfg (some (Sum.inl 4)) C.initVar (C.loopStk A (delimit G ++ rem) B)) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
    cases G <;> (simp [FoldData.fStmt, delimit, FoldData.loopStk]; rfl)
  obtain ⟨S₄, hp4, hS4_0, hS4_3, hS4_other⟩ :=
    fold_p4 C G rem (C.loopStk A (delimit G ++ rem) B) rfl
  simp only [FoldData.loopStk, List.append_nil] at hS4_3
  obtain ⟨S₅, hp5, hS5_3, hS5_ks0, hS5_other⟩ := fold_p5 C G.reverse S₄ hS4_3
  have hS4_ks0 : S₄ (Sum.inr (Sum.inr C.tmS.k₀)) = [] := by
    rw [hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS4_ks0, List.append_nil] at hS5_ks0
  have hS5_ks0' : S₅ (Sum.inr (Sum.inr C.tmS.k₀)) = (false :: G).map C.inS.invFun := by
    simpa only [List.map_cons] using hS5_ks0
  have hS5_2 : S₅ (Sum.inl 2) = B.reverse := by
    rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₆, hp6, hS6_2, hS6_ks0, hS6_other⟩ := fold_p6 C B.reverse (false :: G) S₅ hS5_2 hS5_ks0'
  rw [delimitRevAux_reverse] at hS6_ks0
  have hS6_1 : S₆ (Sum.inl 1) = A.reverse := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₇, hp7, hS7_1, hS7_4, hS7_ks0, hS7_other⟩ :=
    fold_p7 C A.reverse (true :: false :: (delimit B ++ G)) S₆ hS6_1 hS6_ks0
  rw [delimit2RevAux_reverse] at hS7_ks0
  have hS6_4 : S₆ (Sum.inl 4) = [] := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS6_4, List.append_nil] at hS7_4
  obtain ⟨S₈, hp8, hS8_4, hS8_1, hS8_other⟩ := fold_p8 C A S₇ hS7_4
  rw [hS7_1, List.append_nil] at hS8_1
  let inpS := delimit (delimit A ++ B) ++ G
  have hcfg8 : C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₈ =
      C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (initList C.tmS (inpS.map C.inS.invFun)) := by
    dsimp [FoldData.embedS, FoldData.mkCfg, FoldData.initVar, initList]
    congr 1; funext k; rcases k with (_ | _ | ks)
    · rfl
    · rfl
    · by_cases hks0 : ks = C.tmS.k₀
      · subst hks0
        dsimp [FoldData.mergeS]
        rw [hS8_other _ (by simp) (by simp), hS7_ks0]
        simp [inpS]
      · simp only [FoldData.mergeS, hks0, ↓reduceDIte]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp [hks0]),
          hS6_other _ (by simp) (by simp [hks0]), hS5_other _ (by simp) (by simp [hks0]),
          hS4_other _ (by simp) (by simp)]
        rfl
  have hpS := fold_sim_tmS C none C.tmI.initialState S₈ hMs.steps _ _ hMs.evals_in_steps
  let c9 := C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (haltList C.tmS (B'.map C.outS.invFun))
  have hc9_eq : c9 = C.mkCfg (some (Sum.inl 9)) C.initVar c9.stk := rfl
  have hc9_ks1 : c9.stk (Sum.inr (Sum.inr C.tmS.k₁)) = B'.map C.outS.invFun := by
    dsimp [c9, FoldData.embedS]; simp [haltList]
  obtain ⟨S₉, hp9, hS9_ks1, hS9_2, hS9_other⟩ := fold_p9 C B' c9.stk hc9_ks1
  have hc9_2 : c9.stk (Sum.inl 2) = [] := by
    dsimp [c9, FoldData.embedS]
    rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp)]
    exact hS6_2
  rw [hc9_2, List.append_nil] at hS9_2
  have hcfg9 : C.mkCfg (some (Sum.inl 3)) C.initVar S₉ = C.loopCfg A rem B' := by
    dsimp [FoldData.loopCfg, FoldData.mkCfg]
    congr 1; funext k; rcases k with (i | ki | ks)
    · fin_cases i
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        exact hS4_0
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_1
      · exact hS9_2
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp)]
        exact hS5_3
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_4
    · simp only [FoldData.loopStk]
      rw [hS9_other _ (by simp) (by simp)]
      dsimp [c9, FoldData.embedS]
      rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
        hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
        hS4_other _ (by simp) (by simp)]
      rfl
    · simp only [FoldData.loopStk]
      by_cases hks1 : ks = C.tmS.k₁
      · subst hks1; exact hS9_ks1
      · rw [hS9_other _ (by simp [hks1]) (by simp)]
        dsimp [c9, FoldData.embedS, haltList]
        simp [hks1]
  have hinpS_len : inpS.length ≤ 5 * N + 2 * M + 3 := by
    simp only [inpS, List.length_append, length_delimit]
    omega
  have hMs_le : hMs.steps ≤ ps.eval (5 * N + 2 * M + 3) :=
    le_trans hMs.steps_le_m (poly_eval_mono ps hinpS_len)
  let e34 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hp3⟩ ⟨G.length + 1, hp4⟩
  let e56 := EvalsTo.trans C.fTM.step _ _ _ ⟨G.reverse.length + 1, hp5⟩ ⟨B.reverse.length + 1, hp6⟩
  let e78 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.reverse.length + 1, hp7⟩ ⟨A.length + 1, hp8⟩
  rw [← hcfg8] at hpS
  rw [← hc9_eq, hcfg9] at hp9
  let eS9 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMs.steps, hpS⟩ ⟨B'.length + 1, hp9⟩
  let eAll := EvalsTo.trans C.fTM.step _ _ _
    (EvalsTo.trans C.fTM.step _ _ _ e34 e56)
    (EvalsTo.trans C.fTM.step _ _ _ e78 eS9)
  refine ⟨⟨eAll, ?_⟩⟩
  dsimp only [eAll, e34, e56, e78, eS9, EvalsTo.trans]
  simp only [List.length_reverse]
  omega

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
      let c0 := initList C.fTM (delimit A ++ GS)
      have hc0_eq : c0 = C.mkCfg (some (Sum.inl 0)) C.initVar c0.stk := rfl
      have hc0_in : c0.stk (Sum.inl 0) = delimit A ++ GS := by simp [c0, FoldData.fTM, initList]
      have hc0_other : ∀ k : C.FK, k ≠ Sum.inl 0 → c0.stk k = [] := by
        intro k hk; simp [c0, FoldData.fTM, initList, hk]
      obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_4, hS1_other⟩ := fold_p0 C A GS c0.stk hc0_in
      rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
      rw [hc0_other (Sum.inl 4) (by simp), List.append_nil] at hS1_4
      obtain ⟨S₂, hp1, hS2_4, hS2_ki0, hS2_other⟩ := fold_p1 C A.reverse S₁ hS1_4
      have hS1_ki0 : S₁ (Sum.inr (Sum.inl C.tmI.k₀)) = [] := by
        rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
      rw [List.reverse_reverse, hS1_ki0, List.append_nil] at hS2_ki0
      have hMi_out : TM2OutputsInTime C.tmI (A.map C.inI.invFun)
          (some ((bitEncode (init a)).map C.outI.invFun)) (Mi.time.eval A.length) :=
        Mi.outputsFun a
      have hMi_le : hMi_out.steps ≤ Mi.time.eval N :=
        le_trans hMi_out.steps_le_m (poly_eval_mono Mi.time hA_le)
      have hcfg2 : C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂ =
          C.embedI (Sum.inl 2) none C.tmS.initialState S₂ (initList C.tmI (A.map C.inI.invFun)) := by
        dsimp [FoldData.embedI, FoldData.mkCfg, FoldData.initVar, initList]
        congr 1; funext k; rcases k with (_ | ki | _)
        · rfl
        · by_cases hki0 : ki = C.tmI.k₀
          · subst hki0; simp [hS2_ki0]
          · simp only [FoldData.mergeI, hki0, ↓reduceDIte]
            rw [hS2_other _ (by simp) (by simp [hki0]),
              hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
        · rfl
      have hpI := fold_sim_tmI C none C.tmS.initialState S₂ hMi_out.steps _ _ hMi_out.evals_in_steps
      let B₀ := bitEncode (init a)
      let c2 := C.embedI (Sum.inl 2) none C.tmS.initialState S₂
        (haltList C.tmI (B₀.map C.outI.invFun))
      have hc2_eq : c2 = C.mkCfg (some (Sum.inl 2)) C.initVar c2.stk := rfl
      have hc2_ki1 : c2.stk (Sum.inr (Sum.inl C.tmI.k₁)) = B₀.map C.outI.invFun := by
        dsimp [c2, FoldData.embedI]; simp [haltList]
      obtain ⟨S₃, hp2, hS3_ki1, hS3_2, hS3_other⟩ := fold_p2 C B₀ c2.stk hc2_ki1
      have hc2_2 : c2.stk (Sum.inl 2) = [] := by
        dsimp [c2, FoldData.embedI]
        rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
          hc0_other _ (by simp)]
      rw [hc2_2, List.append_nil] at hS3_2
      have hcfg3 : C.mkCfg (some (Sum.inl 3)) C.initVar S₃ = C.loopCfg A GS B₀ := by
        dsimp [FoldData.loopCfg, FoldData.mkCfg]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_1
          · exact hS3_2
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
              hc0_other _ (by simp)]
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]; exact hS2_4
        · simp only [FoldData.loopStk]
          by_cases hki1 : ki = C.tmI.k₁
          · subst hki1; exact hS3_ki1
          · rw [hS3_other _ (by simp [hki1]) (by simp)]
            dsimp [c2, FoldData.embedI, haltList]; simp [hki1]
        · simp only [FoldData.loopStk]
          rw [hS3_other _ (by simp) (by simp)]
          dsimp [c2, FoldData.embedI]
          rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
            hc0_other _ (by simp)]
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
      have hpEnd0 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A [] B_fin)) =
          some (C.mkCfg (some (Sum.inl 10)) C.initVar (C.loopStk A [] B_fin)) := by
        rw [Function.iterate_one, flip_bind_some]
        change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
        simp [FoldData.fStmt, FoldData.loopStk]; rfl
      obtain ⟨S₁₀, hp10, hS10_1, hS10_other⟩ := fold_p10 C A.reverse (C.loopStk A [] B_fin) rfl
      have hS10_2 : S₁₀ (Sum.inl 2) = B_fin.reverse := by
        rw [hS10_other _ (by simp)]; rfl
      obtain ⟨S₁₁, hp11, hS11_2, hS11_0, hS11_other⟩ := fold_p11 C B_fin.reverse S₁₀ hS10_2
      have hS10_0 : S₁₀ (Sum.inl 0) = [] := by
        rw [hS10_other _ (by simp)]; rfl
      rw [List.reverse_reverse, hS10_0, List.append_nil] at hS11_0
      have hhalt : C.mkCfg none C.initVar S₁₁ = haltList C.fTM B_fin := by
        dsimp [FoldData.mkCfg, FoldData.initVar, haltList, FoldData.fTM]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i <;> dsimp only
          · simp [hS11_0]
          · rw [hS11_other _ (by simp) (by simp)]; exact hS10_1
          · exact hS11_2
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
      rw [← hc0_eq] at hp0
      rw [← hcfg2] at hpI
      rw [← hc2_eq, hcfg3] at hp2
      rw [hhalt] at hp11
      let eInit0 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
      let eInit1 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMi_out.steps, hpI⟩ ⟨B₀.length + 1, hp2⟩
      let eInit : EvalsToInTime C.fTM.step c0 (some (C.loopCfg A GS B₀))
          (2 * N + M + 3 + Mi.time.eval N) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eInit0 eInit1, by
          dsimp only [eInit0, eInit1, EvalsTo.trans]
          simp only [List.length_reverse]; omega⟩
      let eEnd0 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hpEnd0⟩ ⟨A.reverse.length + 1, hp10⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N + M + 3) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eEnd0 ⟨B_fin.reverse.length + 1, hp11⟩,
          by dsimp only [eEnd0, EvalsTo.trans]; simp only [List.length_reverse]; omega⟩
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

private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]

theorem isPolyTime_flatMap {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ]
    {h : γ → List δ} (hh : IsPolyTime h) :
    IsPolyTime (fun xs : List γ => xs.flatMap h) := by
  rcases hh with ⟨Mh⟩
  have hh' : IsPolyTime h := ⟨Mh⟩
  let Bh : ℕ := maxPushes Mh.tm
  let polyH : Polynomial ℕ := Polynomial.X + Mh.time * Polynomial.C Bh
  let B : Polynomial ℕ := Polynomial.X * polyH
  have hStep : IsPolyTime (fun p : (Bool × List δ) × γ => p.1.2 ++ h p.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd hh'))
      isPolyTime_append
  have hFold : IsPolyTime
      (fun p : Bool × List γ => p.2.foldl (fun b g => b ++ h g) ([] : List δ)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const []) hStep B ?_
    intro a done rem
    rw [foldl_append_flatMap, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have helem : ∀ g ∈ done, (bitEncode (h g)).length ≤ polyH.eval N := by
      intro g hg
      have hg_mem : g ∈ done ++ rem := List.mem_append_left _ hg
      have hg_len : (bitEncode g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode hg_mem) hrem_le
      have hout := Mh.outputsFun g
      have h1 := evals_stk_length_le Mh.tm hout.steps _ _ hout.evals_in_steps Mh.tm.k₁
      rw [haltList_stk_k1, List.length_map] at h1
      have h0 := initList_stk_length_le Mh.tm
        ((bitEncode g).map Mh.inputAlphabet.invFun) Mh.tm.k₁
      rw [List.length_map] at h0
      have h2 : (bitEncode (h g)).length ≤ (bitEncode g).length + hout.steps * Bh :=
        le_trans h1 (Nat.add_le_add_right h0 _)
      have h3 : hout.steps ≤ Mh.time.eval N :=
        le_trans hout.steps_le_m (poly_eval_mono Mh.time hg_len)
      have h4 : hout.steps * Bh ≤ Mh.time.eval N * Bh := Nat.mul_le_mul_right Bh h3
      simp only [polyH, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hsum : ∀ sub : List γ, (∀ g ∈ sub, (bitEncode (h g)).length ≤ polyH.eval N) →
        (bitEncode (sub.flatMap h)).length ≤ sub.length * polyH.eval N := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.flatMap_cons, bitEncode_append, List.length_append, List.length_cons,
          Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done helem
    have hmul : done.length * polyH.eval N ≤ N * polyH.eval N :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_X]
    exact le_trans hbound hmul
  have hPair : IsPolyTime (fun xs : List γ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List γ => xs.foldl (fun b g => b ++ h g) []) = (fun xs => xs.flatMap h) := by
    funext xs; rw [foldl_append_flatMap, List.nil_append]
  exact heq ▸ hComp

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) :
    IsPolyTime (fun xs : List α => xs.map g) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => [g a])) :=
    isPolyTime_flatMap (isPolyTime_comp hg isPolyTime_singleton)
  have heq : (fun xs : List α => xs.flatMap (fun a => [g a])) = List.map g := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  exact heq ▸ h1

theorem isPolyTime_filter {α : Type} [BitstringEncoding α]
    {p : α → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun xs : List α => xs.filter p) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => if p a then [a] else [])) :=
    isPolyTime_flatMap (isPolyTime_ite hp isPolyTime_singleton (isPolyTime_const []))
  have heq : (fun xs : List α => xs.flatMap (fun a => if p a then [a] else [])) = List.filter p := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons, List.filter_cons, ih]
      cases p a <;> simp
  exact heq ▸ h1

private lemma foldl_append_mapPair {α β : Type} (a : α) (xs : List β) (acc : List (α × β)) :
    xs.foldl (fun b g => b ++ [(a, g)]) acc = acc ++ xs.map (fun g => (a, g)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih => simp only [List.foldl_cons, List.map_cons, ih, List.append_assoc,
      List.singleton_append]

theorem isPolyTime_distribRight {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
  let B : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)
  have hStep : IsPolyTime (fun q : (α × List (α × β)) × β => q.1.2 ++ [(q.1.1, q.2)]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ([] : List (α × β))) hStep B ?_
  · have heq : (fun p : α × List β => p.2.foldl (fun b g => b ++ [(p.1, g)]) []) =
        (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
      funext ⟨a, xs⟩; rw [foldl_append_mapPair, List.nil_append]
    exact heq ▸ hFold
  · intro a done rem
    rw [foldl_append_mapPair, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hA_le : (bitEncode a).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum : ∀ sub : List β, (∀ g ∈ sub, (bitEncode g).length ≤ N) →
        (bitEncode (sub.map (fun g => (a, g)))).length ≤ sub.length * (6 * N + 3) := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.map_cons, bitEncode_cons, List.length_append, length_delimit, bitEncode_pair,
          List.length_append, length_delimit]
        have hmul : (g :: sub).length * (6 * N + 3) = sub.length * (6 * N + 3) + (6 * N + 3) := by
          rw [List.length_cons]; ring
        rw [hmul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done (fun g hg =>
      le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le)
    have hmul : done.length * (6 * N + 3) ≤ N * (6 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact le_trans hbound hmul

/- ### 6. Canonical little-endian binary encoding of `ℕ` and arithmetic combinators -/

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

private lemma encodeNat_pos_decomp {n : ℕ} (hn : n ≠ 0) :
    encodeNat n = List.replicate (padicValNat 2 n) false ++ encodeNat (n.divMaxPow 2) ∧
      ∃ tail, encodeNat (n.divMaxPow 2) = true :: tail := by
  let v := padicValNat 2 n
  let u := n.divMaxPow 2
  have hfac : 2 ^ v * u = n := Nat.pow_padicValNat_mul_divMaxPow 2 n
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfac; exact hn hfac.symm
  have hodd : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hn
  have hne : encodeNat u ≠ [] := encodeNat_ne_nil_of_pos hu0
  cases hEu : encodeNat u with
  | nil => exact absurd hEu hne
  | cons b tail =>
    have hb_val : b.toNat + 2 * ofBitsLE tail = u := by
      rw [← ofBitsLE, ← hEu, ofBitsLE_encodeNat]
    have hb_true : b = true := by
      cases b
      · exfalso; apply hodd; refine ⟨ofBitsLE tail, ?_⟩; simp at hb_val; omega
      · rfl
    subst hb_true
    have hulast : (true :: tail).getLast? = some true := by
      have h1 := (encodeNat_canonical u).resolve_left hne
      rwa [hEu] at h1
    refine ⟨?_, tail, rfl⟩
    apply encodeNat_eq_of_ofBitsLE
    · right
      rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hulast
    · rw [ofBitsLE_replicate_false_append, ofBitsLE, hb_val]
      exact hfac

private lemma encodeNat_divMaxPow2 (n : ℕ) :
    encodeNat (n.divMaxPow 2) = (encodeNat n).dropWhile (!·) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [encodeNat_zero]
  · obtain ⟨hdec, tail, htail⟩ := encodeNat_pos_decomp hn
    rw [hdec, htail]
    induction (padicValNat 2 n) with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      dsimp only [List.dropWhile]
      exact ih

private lemma encodeNat_ones (m : ℕ) : encodeNat (2 ^ m - 1) = List.replicate m true := by
  apply encodeNat_eq_of_ofBitsLE
  · cases m with
    | zero => exact Or.inl rfl
    | succ k =>
      right
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, getLast?_cons_nonempty _ (by simp)]
        exact ih
  · induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, ofBitsLE, Bool.toNat_true, ih, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega

/- #### 6a. `isPolyTime_addNat` -/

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
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [addNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 0) false (delimit (b :: xs) ++ rest) acc []) =
        some (mkAddCfg (some 0) false (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [addNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 1) false s0 (b :: zs) acc) =
        some (mkAddCfg (some 1) false s0 zs (b :: acc)) := by
      change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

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
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨none, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 3) false acc (b :: zs) []) =
        some (mkAddCfg (some 3) false (b :: acc) zs []) := by
      change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨some 3, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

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

/- #### 6b. `bitsMSB` and `isPolyTime_mulNat` -/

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
    change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, bitEncode_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, List.cons_append, List.nil_append,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl

theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }⟩
  let X := encodeNat n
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
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    isPolyTime_comp (isPolyTime_pair hAcc2 hAddA) isPolyTime_addNat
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

/- #### 6c. `isPolyTime_leNat`, `divMaxPow2`, `padicValNat 2`, and `modOneNat` -/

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
    | nil => simp [leBits, ofBitsLE]
    | cons y ys ihy =>
      obtain ⟨ht, hf⟩ := ihy
      cases y
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits false [] ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits true [] ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
  | cons x xs ihx =>
    cases ys with
    | nil =>
      obtain ⟨ht, hf⟩ := ihx []
      cases x
      · rw [leBits, leBits]; change leBits true xs [] = _ ∧ leBits false xs [] = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs [] = _ ∧ leBits false xs [] = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
    | cons y ys =>
      obtain ⟨ht, hf⟩ := ihx ys
      cases x <;> cases y
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits true xs ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs ys = _ ∧ leBits false xs ys = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩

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
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [leNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 0) true (delimit (b :: xs) ++ rest) acc []) =
        some (mkLeCfg (some 0) true (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [leNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 1) true s0 (b :: zs) acc) =
        some (mkLeCfg (some 1) true s0 zs (b :: acc)) := by
      change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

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

/- #### 6d. `listSum`, `listLength`, unary `pow2`, and binary-search `Nat.sqrt` -/

private lemma foldl_add_eq_sum (xs : List ℕ) (acc : ℕ) :
    xs.foldl (· + ·) acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  let B : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × ℕ => q.1.2 + q.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hFold : IsPolyTime (fun p : Bool × List ℕ => p.2.foldl (· + ·) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep B ?_
    intro a done rem
    rw [foldl_add_eq_sum, zero_add, bitEncode_nat_eq]
    let N := (bitEncode (a, done ++ rem)).length
    apply encodeNat_length_le_of_lt_two_pow
    simp only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum_le : ∀ sub : List ℕ, (∀ g ∈ sub, g < 2 ^ N) → sub.sum ≤ sub.length * 2 ^ N := by
      intro sub hsub
      induction sub with
      | nil => simp
      | cons g sub ih =>
        rw [List.sum_cons, List.length_cons, Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have helem : ∀ g ∈ done, g < 2 ^ N := by
      intro g hg
      have hg_len : (encodeNat g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le
      have hg_lt := ofBitsLE_lt_two_pow (encodeNat g)
      rw [ofBitsLE_encodeNat] at hg_lt
      exact lt_of_lt_of_le hg_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hg_len)
    have h1 : done.sum ≤ done.length * 2 ^ N := hsum_le done helem
    have h2 : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
    have h3 : done.length * 2 ^ N < 2 ^ N * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide : 0 < 2))
    rw [show 2 * N = N + N by omega, Nat.pow_add]
    exact lt_of_le_of_lt h1 h3
  have hPair : IsPolyTime (fun xs : List ℕ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List ℕ => xs.foldl (· + ·) 0) = List.sum := by
    funext xs; rw [foldl_add_eq_sum, zero_add]
  exact heq ▸ hComp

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

private def unaryBlocks : ℕ → List Bool
  | 0 => []
  | m + 1 => true :: true :: false :: unaryBlocks m

private lemma bitEncode_replicate_true (m : ℕ) :
    bitEncode (List.replicate m true) = unaryBlocks m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, bitEncode_cons, ih]
    rfl

private abbrev unarySuccTM : FinTM2 where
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
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) .halt)))))

private abbrev mkUSCfg (l : Option Unit) (s0 s1 : List Bool) : unarySuccTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma unarySucc_eval (xs : List Bool) (k : ℕ) :
    (flip bind unarySuccTM.step)^[xs.length + 1] (some (mkUSCfg (some ()) xs (unaryBlocks k))) =
      some (mkUSCfg none [] (unaryBlocks (xs.length + 1 + k))) := by
  induction xs generalizing k with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step unarySuccTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [unarySuccTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Nat.add_comm 1 k, unaryBlocks, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : unarySuccTM.step (mkUSCfg (some ()) (b :: xs) (unaryBlocks k)) =
        some (mkUSCfg (some ()) xs (unaryBlocks (k + 1))) := by
      change TM2.step unarySuccTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [unarySuccTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, unaryBlocks, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih (k + 1)]
    have heq : xs.length + 1 + (k + 1) = xs.length + 1 + 1 + k := by omega
    rw [heq]

theorem isPolyTime_unaryBitLenSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) := by
  refine ⟨{
    tm := unarySuccTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun x => ?_
  }⟩
  let L := bitEncode x
  change TM2OutputsInTime unarySuccTM (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (List.replicate (L.length + 1) true))))
    ((Polynomial.X + Polynomial.C 1).eval L.length)
  rw [bitEncode_replicate_true]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList unarySuccTM L = mkUSCfg (some ()) L (unaryBlocks 0) := rfl
  have hhalt : mkUSCfg none [] (unaryBlocks (L.length + 1)) =
      haltList unarySuccTM (unaryBlocks (L.length + 1)) := by
    dsimp [haltList, mkUSCfg, unarySuccTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := unarySucc_eval L 0
  rw [Nat.add_zero, ← hinit, hhalt] at hp
  refine ⟨⟨L.length + 1, hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma encodeNat_two_pow (m : ℕ) :
    encodeNat (2 ^ m) = List.replicate m false ++ [true] := by
  apply encodeNat_eq_of_ofBitsLE
  · right
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · rw [ofBitsLE_replicate_false_append, ofBitsLE, ofBitsLE, Bool.toNat_true, mul_zero, add_zero,
      mul_one]

private abbrev pow2LenTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 => .push 1 (fun _ => true) (.goto (fun _ => 1))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none)
            (.pop 0 (fun _ _ => none)
              (.push 1 (fun _ => false) (.goto (fun _ => 1)))))
          .halt)

private abbrev mkPow2Cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : pow2LenTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma pow2Len_p1 (us : List Bool) (k : ℕ) :
    (flip bind pow2LenTM.step)^[us.length + 1]
      (some (mkPow2Cfg (some 1) (bitEncode us) (List.replicate k false ++ [true]))) =
      some (mkPow2Cfg none [] (List.replicate (us.length + k) false ++ [true])) := by
  induction us generalizing k with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step pow2LenTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [pow2LenTM, bitEncode_nil, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq,
      true_and]
    funext i; fin_cases i <;> simp
  | cons b us ih =>
    have hstep : pow2LenTM.step
        (mkPow2Cfg (some 1) (bitEncode (b :: us)) (List.replicate k false ++ [true])) =
        some (mkPow2Cfg (some 1) (bitEncode us) (List.replicate (k + 1) false ++ [true])) := by
      change TM2.step pow2LenTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      have hcons : bitEncode (b :: us) = true :: b :: false :: bitEncode us := rfl
      rw [hcons]
      simp only [pow2LenTM, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, List.replicate_succ,
        List.cons_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih (k + 1)]
    have heq : us.length + (k + 1) = us.length + 1 + k := by omega
    rw [heq]

theorem isPolyTime_pow2Len : IsPolyTime (fun us : List Bool => 2 ^ us.length) := by
  refine ⟨{
    tm := pow2LenTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun us => ?_
  }⟩
  let U := bitEncode us
  change TM2OutputsInTime pow2LenTM (List.map (Equiv.refl Bool).invFun U)
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (2 ^ us.length))))
    ((Polynomial.X + Polynomial.C 2).eval U.length)
  rw [encodeNat_two_pow]
  simp only [Equiv.refl, List.map_id]
  have hp0 : (flip bind pow2LenTM.step)^[1] (some (initList pow2LenTM U)) =
      some (mkPow2Cfg (some 1) U (List.replicate 0 false ++ [true])) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step pow2LenTM.m (initList pow2LenTM U) = _
    simp [pow2LenTM, initList, TM2.step, TM2.stepAux]
    dsimp [mkPow2Cfg]; congr 1; congr 1; funext i; fin_cases i <;> simp
  have hp1 := pow2Len_p1 us 0
  have hhalt : mkPow2Cfg none [] (List.replicate us.length false ++ [true]) =
      haltList pow2LenTM (List.replicate us.length false ++ [true]) := by
    dsimp [haltList, mkPow2Cfg, pow2LenTM]; congr 1; funext i; fin_cases i <;> rfl
  simp only [add_zero] at hp1
  rw [hhalt] at hp1
  let eAll := EvalsTo.trans pow2LenTM.step _ _ _ ⟨1, hp0⟩ ⟨us.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  have hlen : us.length ≤ U.length := list_length_le_bitEncode_length us
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma replicate_flatMap_replicate (a b : ℕ) :
    (List.replicate a true).flatMap (fun _ => List.replicate b true) =
      List.replicate (a * b) true := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, ← List.replicate_add, Nat.succ_mul,
      Nat.add_comm]

theorem isPolyTime_unaryPowSucc {α : Type} [BitstringEncoding α] (d : ℕ) :
    IsPolyTime (fun x : α => List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true) := by
  induction d with
  | zero =>
    simpa only [zero_add, pow_one] using (isPolyTime_unaryBitLenSucc (α := α))
  | succ d ih =>
    have hBase : IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) :=
      isPolyTime_unaryBitLenSucc
    have hMul := isPolyTime_comp
      (isPolyTime_comp (isPolyTime_pair ih hBase) isPolyTime_distribRight)
      (isPolyTime_flatMap isPolyTime_fst)
    have heq : (fun x : α =>
        ((List.replicate ((bitEncode x).length + 1) true).map (fun b =>
          (List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true, b))).flatMap Prod.fst) =
        (fun x : α => List.replicate (((bitEncode x).length + 1) ^ (d + 2)) true) := by
      funext x
      rw [List.flatMap_map, replicate_flatMap_replicate]
      congr 1; ring
    exact heq ▸ hMul

theorem isPolyTime_pow2BitLenPow {α : Type} [BitstringEncoding α] (d : ℕ) :
    IsPolyTime (fun x : α => 2 ^ (((bitEncode x).length + 1) ^ (d + 1))) := by
  have h1 := isPolyTime_comp (isPolyTime_unaryPowSucc (α := α) d) isPolyTime_pow2Len
  have heq : (fun x : α =>
      2 ^ (List.replicate (((bitEncode x).length + 1) ^ (d + 1)) true).length) =
      (fun x : α => 2 ^ (((bitEncode x).length + 1) ^ (d + 1))) := by
    funext x; rw [List.length_replicate]
  exact heq ▸ h1

/- #### 6e. Binary-search `isPolyTime_sqrtNat` -/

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
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst))
      isPolyTime_addNat
  have hCons : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => [q.1.2.1] ++ q.1.2.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_singleton)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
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

/- ### 1. Transport and context combinators -/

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
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := isPolyTime_pair isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).map g) :=
    isPolyTime_comp h2 (isPolyTime_map hg)
  have heq : (fun x => ((f x).map fun b => (x, b)).map g) =
      (fun x => (f x).map fun b => g (x, b)) := by
    funext x; simp
  exact heq ▸ h3

theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := isPolyTime_pair isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).flatMap h) :=
    isPolyTime_comp h2 (isPolyTime_flatMap hh)
  have heq : (fun x => ((f x).map fun b => (x, b)).flatMap h) =
      (fun x => (f x).flatMap fun b => h (x, b)) := by
    funext x; simp [List.flatMap_map]
  exact heq ▸ h3

/- ### 2. Boolean and equality combinators -/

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
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_leNat
        (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_leNat))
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

/- ### 3. `ℕ` subtraction, division, modulo, and GCD -/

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

private def subStep (ab : ℕ × ℕ) (r p : ℕ) : ℕ :=
  if decide (ab.2 + (r + p) ≤ ab.1) then r + p else r

private lemma foldl_subStep_le (ab : ℕ × ℕ) (xs : List ℕ) (r : ℕ) (hr : r ≤ ab.1) :
    xs.foldl (subStep ab) r ≤ ab.1 := by
  induction xs generalizing r with
  | nil => exact hr
  | cons p xs ih =>
    simp only [List.foldl_cons]
    apply ih
    dsimp only [subStep]
    by_cases h : ab.2 + (r + p) ≤ ab.1 <;> simp [h, hr]; omega

private lemma foldl_subStep_gt (ab : ℕ × ℕ) (xs : List ℕ) (hgt : ab.1 < ab.2) :
    xs.foldl (subStep ab) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons, subStep]
    have hnot : ¬ (ab.2 + (0 + p) ≤ ab.1) := by omega
    simp only [Nat.zero_add]
    have hnot' : ¬ (ab.2 + p ≤ ab.1) := by omega
    simp [hnot', ih]

private lemma foldl_subStep_le_spec (ab : ℕ × ℕ) (hle : ab.2 ≤ ab.1) (k r : ℕ)
    (hlo : r ≤ ab.1 - ab.2) (hhi : ab.1 - ab.2 < r + 2 ^ k) :
    (revPows k).foldl (subStep ab) r = ab.1 - ab.2 := by
  induction k generalizing r with
  | zero =>
    simp only [revPows, List.foldl_nil]
    omega
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    dsimp only [subStep]
    by_cases h : ab.2 + (r + 2 ^ k) ≤ ab.1
    · simp only [h, decide_true, ↓reduceIte]
      apply ih (r + 2 ^ k) (by omega)
      rw [Nat.pow_succ] at hhi
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih r hlo (by omega)

theorem isPolyTime_subNat : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  have hCand : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 + q.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => decide (q.1.1.2 + (q.1.2 + q.2) ≤ q.1.1.1)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) hCand)
          isPolyTime_addNat)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst))
      isPolyTime_leNat
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => subStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite hCond hCand (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (subStep p.1) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => subStep ab b g) 0 = done.foldl (subStep ab) 0 := rfl
    rw [hfold_eq]
    have hle : done.foldl (subStep ab) 0 ≤ ab.1 := foldl_subStep_le ab done 0 (Nat.zero_le _)
    have hlen1 : (bitEncode (done.foldl (subStep ab) 0)).length ≤ (encodeNat ab.1).length := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_mono hle
    have hlen2 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
    have hlen3 : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    simp only [Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    isPolyTime_comp (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    isPolyTime_pair isPolyTime_id hPows
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (subStep ab) 0) =
      (fun ab : ℕ × ℕ => ab.1 - ab.2) := by
    funext ⟨a, b⟩
    by_cases h : b ≤ a
    · apply foldl_subStep_le_spec (a, b) h _ 0 (Nat.zero_le _)
      rw [zero_add]
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_le_of_lt (Nat.sub_le a b) hlt
    · have hgt : a < b := Nat.lt_of_not_ge h
      rw [foldl_subStep_gt (a, b) _ hgt, Nat.sub_eq_zero_of_le (le_of_lt hgt)]
  exact heq ▸ hComp

private def divModStep (b : ℕ) (qr : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  if decide (b = 0) then qr else
    if decide (p * b ≤ qr.2) then (qr.1 + p, qr.2 - p * b) else qr

private lemma divModStep_zero (qr : ℕ × ℕ) (p : ℕ) : divModStep 0 qr p = qr := rfl

private lemma divModStep_pos {b : ℕ} (hb : b ≠ 0) (qr : ℕ × ℕ) (p : ℕ) :
    divModStep b qr p = if p * b ≤ qr.2 then (qr.1 + p, qr.2 - p * b) else qr := by
  simp [divModStep, hb]

private lemma foldl_divModStep_inv (a b : ℕ) (xs : List ℕ) (q r : ℕ)
    (hinv : b = 0 ∧ q = 0 ∧ r = a ∨ 0 < b ∧ q * b + r = a) :
    let res := xs.foldl (divModStep b) (q, r)
    b = 0 ∧ res.1 = 0 ∧ res.2 = a ∨ 0 < b ∧ res.1 * b + res.2 = a := by
  induction xs generalizing q r with
  | nil => exact hinv
  | cons p xs ih =>
    simp only [List.foldl_cons]
    rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hb, heq⟩
    · rw [divModStep_zero]
      exact ih 0 r (Or.inl ⟨rfl, rfl, rfl⟩)
    · have hbnz : b ≠ 0 := Nat.ne_of_gt hb
      rw [divModStep_pos hbnz]
      by_cases hle : p * b ≤ r
      · rw [if_pos hle]
        exact ih (q + p) (r - p * b) (Or.inr ⟨hb, by rw [Nat.add_mul]; omega⟩)
      · rw [if_neg hle]
        exact ih q r (Or.inr ⟨hb, heq⟩)

private lemma foldl_divModStep_spec (a b : ℕ) (hb : 0 < b) (k q r : ℕ)
    (heq : q * b + r = a) (hrem : r < 2 ^ k * b) :
    (revPows k).foldl (divModStep b) (q, r) = (a / b, a % b) := by
  induction k generalizing q r with
  | zero =>
    simp only [revPows, List.foldl_nil, Nat.pow_zero, one_mul] at hrem ⊢
    have hdiv : q = a / b ∧ r = a % b := by
      have h1 : a / b = q := by
        rw [← heq, mul_comm q b, Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero]
      have h2 : a % b = r := by
        rw [← heq, mul_comm q b, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      exact ⟨h1.symm, h2.symm⟩
    exact Prod.ext hdiv.1 hdiv.2
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    have hbnz : b ≠ 0 := Nat.ne_of_gt hb
    by_cases hle : 2 ^ k * b ≤ r
    · have hstep : divModStep b (q, r) (2 ^ k) = (q + 2 ^ k, r - 2 ^ k * b) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      apply ih (q + 2 ^ k) (r - 2 ^ k * b)
      · rw [Nat.add_mul]; omega
      · have h2 : 2 ^ (k + 1) * b = 2 ^ k * b + 2 ^ k * b := by rw [Nat.pow_succ]; ring
        rw [h2] at hrem
        omega
    · have hstep : divModStep b (q, r) (2 ^ k) = (q, r) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      exact ih q r heq (Nat.lt_of_not_ge hle)

theorem isPolyTime_divModNat : IsPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2)) := by
  have hPb : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.2 * q.1.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_snd
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd))
      isPolyTime_mulNat
  have hNewQ : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1 + q.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        isPolyTime_snd)
      isPolyTime_addNat
  have hNewR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2 - q.2 * q.1.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        hPb)
      isPolyTime_subNat
  have hCondLe : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.2 * q.1.1.2 ≤ q.1.2.2)) :=
    isPolyTime_comp
      (isPolyTime_pair hPb
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_leNat
  have hCondB0 : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.1.1.2 = 0)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        (isPolyTime_const 0))
      isPolyTime_eqNat
  have hQR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hInner : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      if decide (q.2 * q.1.1.2 ≤ q.1.2.2) then (q.1.2.1 + q.2, q.1.2.2 - q.2 * q.1.1.2) else q.1.2) :=
    isPolyTime_ite hCondLe (isPolyTime_pair hNewQ hNewR) hQR
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => divModStep q.1.1.2 q.1.2 q.2) :=
    isPolyTime_ite hCondB0 hQR hInner
  have hInit : IsPolyTime (fun ab : ℕ × ℕ => (0, ab.1)) :=
    isPolyTime_pair (isPolyTime_const 0) isPolyTime_fst
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (divModStep p.1.2) (0, p.1.1)) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => divModStep ab.2 b g) (0, ab.1) =
        done.foldl (divModStep ab.2) (0, ab.1) := rfl
    rw [hfold_eq]
    have hinit_inv : ab.2 = 0 ∧ 0 = 0 ∧ ab.1 = ab.1 ∨ 0 < ab.2 ∧ 0 * ab.2 + ab.1 = ab.1 := by
      rcases Nat.eq_zero_or_pos ab.2 with h0 | hb
      · exact Or.inl ⟨h0, rfl, rfl⟩
      · exact Or.inr ⟨hb, by ring⟩
    have hinv := foldl_divModStep_inv ab.1 ab.2 done 0 ab.1 hinit_inv
    have hq_le : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤ ab.1 := by
      rcases hinv with ⟨_, hq, _⟩ | ⟨hb, heq⟩
      · omega
      · have h1 : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤
            (done.foldl (divModStep ab.2) (0, ab.1)).1 * ab.2 := Nat.le_mul_of_pos_right _ hb
        omega
    have hr_le : (done.foldl (divModStep ab.2) (0, ab.1)).2 ≤ ab.1 := by
      rcases hinv with ⟨_, _, hr⟩ | ⟨_, heq⟩ <;> omega
    have hlen_a : (encodeNat ab.1).length ≤ N := by
      have h1 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
        rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
      have h2 : (bitEncode ab).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
      omega
    have hq_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).1).length ≤ N :=
      le_trans (encodeNat_length_mono hq_le) hlen_a
    have hr_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).2).length ≤ N :=
      le_trans (encodeNat_length_mono hr_le) hlen_a
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    isPolyTime_comp (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    isPolyTime_pair isPolyTime_id hPows
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (divModStep ab.2) (0, ab.1)) =
      (fun ab : ℕ × ℕ => (ab.1 / ab.2, ab.1 % ab.2)) := by
    funext ⟨a, b⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have hinv := foldl_divModStep_inv a 0 (revPows (encodeNat a).length) 0 a (Or.inl ⟨rfl, rfl, rfl⟩)
      rcases hinv with ⟨_, h1, h2⟩ | ⟨hc, _⟩
      · simp [Prod.ext_iff, h1, h2]
      · omega
    · apply foldl_divModStep_spec a b hb _ 0 a (by ring)
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ hb)
  exact heq ▸ hComp

theorem isPolyTime_divNat : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) :=
  isPolyTime_comp isPolyTime_divModNat isPolyTime_fst

theorem isPolyTime_modNat : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) :=
  isPolyTime_comp isPolyTime_divModNat isPolyTime_snd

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

private lemma euclidStep_two_steps_mod {x y : ℕ} (_hx : 0 < x) (hy : 0 < y) (hle : y ≤ x) :
    2 * (y * (x % y)) < x * y := by
  have h1 : x = y * (x / y) + x % y := (Nat.div_add_mod x y).symm
  have hdiv : 1 ≤ x / y := Nat.div_pos hle hy
  have h2 : y + x % y ≤ x := by
    calc y + x % y = y * 1 + x % y := by ring
      _ ≤ y * (x / y) + x % y := Nat.add_le_add_right (Nat.mul_le_mul_left y hdiv) _
      _ = x := h1.symm
  have hmod : x % y < y := Nat.mod_lt x hy
  have hlt : 2 * (x % y) < x := by omega
  calc 2 * (y * (x % y)) = (2 * (x % y)) * y := by ring
    _ < x * y := Nat.mul_lt_mul_of_pos_right hlt hy

private lemma foldl_euclidStep_zero_of_pos (t : ℕ) (xs : List Bool) (x y : ℕ)
    (_hx : 0 < x) (hlt : 2 * x * y < 2 ^ t) (hlen : 2 * t ≤ xs.length) :
    (xs.foldl euclidStep (x, y)).2 = 0 := by
  induction t generalizing xs x y with
  | zero =>
    simp only [Nat.pow_zero] at hlt
    have hy0 : y = 0 := by nlinarith
    subst hy0
    clear hlt hlen _hx
    induction xs with
    | nil => rfl
    | cons c xs ih =>
      simp only [List.foldl_cons, euclidStep_zero]
      exact ih
  | succ t ih =>
    rcases eq_or_ne y 0 with rfl | hy0
    · clear hlt hlen _hx
      induction xs with
      | nil => rfl
      | cons c xs ih =>
        simp only [List.foldl_cons, euclidStep_zero]
        exact ih
    · have hy : 0 < y := Nat.pos_of_ne_zero hy0
      have hx : 0 < x := _hx
      rcases xs with _ | ⟨c1, _ | ⟨c2, xs⟩⟩
      · simp at hlen
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      simp only [List.foldl_cons]
      have hlen' : 2 * t ≤ xs.length := by simp only [List.length_cons] at hlen; omega
      by_cases hle : y ≤ x
      · have hmod := euclidStep_two_steps_mod hx hy hle
        rw [euclidStep_pos hy0 c1]
        by_cases hm0 : x % y = 0
        · rw [hm0, euclidStep_zero]
          clear ih hlt hlen hlen' hmod
          induction xs with
          | nil => rfl
          | cons c xs ihs => simp only [List.foldl_cons, euclidStep_zero]; exact ihs
        · have hmpos : 0 < x % y := Nat.pos_of_ne_zero hm0
          rw [euclidStep_pos hm0 c2]
          have hlt2 : 2 * (x % y) * (y % (x % y)) < 2 ^ t := by
            have h1 : y % (x % y) < y := lt_trans (Nat.mod_lt y hmpos) (Nat.mod_lt x hy)
            have h2 : (x % y) * (y % (x % y)) < (x % y) * y :=
              Nat.mul_lt_mul_of_pos_left h1 hmpos
            have h3 : 2 * ((x % y) * (y % (x % y))) < x * y := by
              calc 2 * ((x % y) * (y % (x % y))) < 2 * ((x % y) * y) := by omega
                _ = 2 * (y * (x % y)) := by ring
                _ < x * y := hmod
            have h4 : 2 * (x * y) < 2 * 2 ^ t := by
              calc 2 * (x * y) = 2 * x * y := by ring
                _ < 2 ^ (t + 1) := hlt
                _ = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
            calc 2 * (x % y) * (y % (x % y)) = 2 * ((x % y) * (y % (x % y))) := by ring
              _ < 2 ^ t := by omega
          exact ih xs (x % y) (y % (x % y)) hmpos hlt2 hlen'
      · have hxy : x < y := Nat.lt_of_not_ge hle
        have hx0 : x ≠ 0 := Nat.ne_of_gt hx
        rw [euclidStep_pos hy0 c1, Nat.mod_eq_of_lt hxy, euclidStep_pos hx0 c2]
        have hmod := euclidStep_two_steps_mod hy hx (le_of_lt hxy)
        have hlt2 : 2 * x * (y % x) < 2 ^ t := by
          have h3 : 2 * (x * (y % x)) < x * y := by
            calc 2 * (x * (y % x)) < y * x := hmod
              _ = x * y := by ring
          have h4 : 2 * (x * y) < 2 * 2 ^ t := by
            calc 2 * (x * y) = 2 * x * y := by ring
              _ < 2 ^ (t + 1) := hlt
              _ = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
          calc 2 * x * (y % x) = 2 * (x * (y % x)) := by ring
            _ < 2 ^ t := by omega
        exact ih xs x (y % x) hx hlt2 hlen'

theorem isPolyTime_gcdNat : IsPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := by
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => decide (q.1.2.2 = 0)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const 0))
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
      rcases eq_or_ne b 0 with rfl | hb0
      · clear hinv
        induction xs with
        | nil => rfl
        | cons _ xs ih => simp only [List.foldl_cons, euclidStep, decide_true, ↓reduceIte]; exact ih
      · rcases eq_or_ne a 0 with rfl | ha0
        · have hne : xs ≠ [] := by simp [xs, uFn]
          rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hxs⟩
          rw [hxs, List.foldl_cons]
          have hstep : euclidStep (0, b) hd = (b, 0) := by simp [euclidStep, hb0]
          rw [hstep]
          clear hinv hxs hne hstep
          induction tl with
          | nil => rfl
          | cons _ tl ih => simp only [List.foldl_cons, euclidStep_zero]; exact ih
        · have ha : 0 < a := Nat.pos_of_ne_zero ha0
          have ha_lt := ofBitsLE_lt_two_pow (encodeNat a)
          have hb_lt := ofBitsLE_lt_two_pow (encodeNat b)
          rw [ofBitsLE_encodeNat] at ha_lt hb_lt
          have hmul : 2 * a * b < 2 ^ ((encodeNat a).length + (encodeNat b).length + 1) := by
            calc 2 * a * b = 2 * (a * b) := by ring
              _ < 2 * (2 ^ (encodeNat a).length * 2 ^ (encodeNat b).length) := by
                  have hprod := Nat.mul_lt_mul'' ha_lt hb_lt; omega
              _ = 2 ^ ((encodeNat a).length + (encodeNat b).length + 1) := by
                  rw [Nat.pow_add, Nat.pow_succ]; ring
          have hlen : 2 * ((encodeNat a).length + (encodeNat b).length + 1) ≤ xs.length := by
            simp only [xs, uFn, List.length_append, List.length_replicate, bitEncode_pair,
              length_delimit, bitEncode_nat_eq]
            omega
          exact foldl_euclidStep_zero_of_pos ((encodeNat a).length + (encodeNat b).length + 1)
            xs a b ha hmul hlen
    rw [← hinv.1, hzero, Nat.gcd_zero_right]
  exact heq ▸ hComp

/- ### 4. `ℤ` arithmetic combinators -/

theorem isPolyTime_intToNat : IsPolyTime Int.toNat :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)

theorem isPolyTime_intNegToNat : IsPolyTime (fun z : ℤ => (-z).toNat) :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)

theorem isPolyTime_intFromPair : IsPolyTime (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => (p.1 - p.2, p.2 - p.1)) :=
    isPolyTime_pair isPolyTime_subNat
      (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_subNat)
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
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat))
      isPolyTime_addNat
  have hNeg : IsPolyTime (fun p : ℤ × ℤ => (-p.1).toNat + (-p.2).toNat) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat))
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) :=
    isPolyTime_comp (isPolyTime_pair hPos hNeg) isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) =
      (fun p : ℤ × ℤ => p.1 + p.2) := by
    funext ⟨a, b⟩; omega
  exact heq ▸ h1

theorem isPolyTime_subInt : IsPolyTime (fun p : ℤ × ℤ => p.1 - p.2) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => p.1 + (-p.2)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negInt))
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
  have hPP : IsPolyTime (fun p => aPos p * bPos p) := isPolyTime_comp (isPolyTime_pair haPos hbPos) isPolyTime_mulNat
  have hNN : IsPolyTime (fun p => aNeg p * bNeg p) := isPolyTime_comp (isPolyTime_pair haNeg hbNeg) isPolyTime_mulNat
  have hPN : IsPolyTime (fun p => aPos p * bNeg p) := isPolyTime_comp (isPolyTime_pair haPos hbNeg) isPolyTime_mulNat
  have hNP : IsPolyTime (fun p => aNeg p * bPos p) := isPolyTime_comp (isPolyTime_pair haNeg hbPos) isPolyTime_mulNat
  have hPos : IsPolyTime (fun p => aPos p * bPos p + aNeg p * bNeg p) :=
    isPolyTime_comp (isPolyTime_pair hPP hNN) isPolyTime_addNat
  have hNeg : IsPolyTime (fun p => aPos p * bNeg p + aNeg p * bPos p) :=
    isPolyTime_comp (isPolyTime_pair hPN hNP) isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) :=
    isPolyTime_comp (isPolyTime_pair hPos hNeg) isPolyTime_intFromPair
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
    isPolyTime_comp (isPolyTime_pair isPolyTime_intToNat isPolyTime_intNegToNat) isPolyTime_addNat
  have heq : (fun z : ℤ => z.toNat + (-z).toNat) = Int.natAbs := by
    funext z; omega
  exact heq ▸ h1

/- ### 5. `ℚ` arithmetic combinators -/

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
  intro g qNum qDen
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right z.natAbs hd_pos
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right z.natAbs d
  have hg_dvd_z : g ∣ z.natAbs := Nat.gcd_dvd_left z.natAbs d
  have hqDen_nz : qDen ≠ 0 := by
    have hle : g ≤ d := Nat.le_of_dvd hd_pos hg_dvd_d
    exact Nat.ne_of_gt (Nat.div_pos hle hg_pos)
  have hqNum_abs : qNum.natAbs = z.natAbs / g := by
    dsimp only [qNum]
    split_ifs with h0
    · rw [Int.natAbs_natCast]
      congr 1; omega
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
      congr 1; omega
  have hcop : qNum.natAbs.Coprime qDen := by
    rw [hqNum_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  let q : ℚ := ⟨qNum, qDen, hqDen_nz, hcop⟩
  have hcross : qNum * (d : ℤ) = z * (qDen : ℤ) := by
    have h1 : (qDen : ℤ) * (g : ℤ) = (d : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hg_dvd_d
    have h2 : qNum * (g : ℤ) = z := by
      dsimp only [qNum]
      split_ifs with h0
      · have hzdvd : g ∣ z.toNat := by
          have : z.natAbs = z.toNat := by omega
          rwa [← this]
        have hmul : (z.toNat / g : ℕ) * g = z.toNat := Nat.div_mul_cancel hzdvd
        have hmulz : ((z.toNat / g : ℕ) : ℤ) * (g : ℤ) = (z.toNat : ℤ) := by exact_mod_cast hmul
        omega
      · have hzdvd : g ∣ (-z).toNat := by
          have : z.natAbs = (-z).toNat := by omega
          rwa [← this]
        have hmul : ((-z).toNat / g : ℕ) * g = (-z).toNat := Nat.div_mul_cancel hzdvd
        have hmulz : (((-z).toNat / g : ℕ) : ℤ) * (g : ℤ) = ((-z).toNat : ℤ) := by exact_mod_cast hmul
        calc -((((-z).toNat / g : ℕ) : ℤ)) * (g : ℤ) = -(((((-z).toNat / g : ℕ) : ℤ)) * (g : ℤ)) := by ring
          _ = -((-z).toNat : ℤ) := by rw [hmulz]
          _ = z := by omega
    have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    apply mul_right_cancel₀ hg_ne
    calc qNum * (d : ℤ) * (g : ℤ) = (qNum * (g : ℤ)) * (d : ℤ) := by ring
      _ = z * ((qDen : ℤ) * (g : ℤ)) := by rw [h2, h1]
      _ = z * (qDen : ℤ) * (g : ℤ) := by ring
  have hq_eq : (z : ℚ) / (d : ℚ) = q := by
    have hqd_eq : (q : ℚ) = (qNum : ℚ) / (qDen : ℚ) := (Rat.num_div_den q).symm
    rw [hqd_eq]
    have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hqDen_q : (qDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqDen_nz
    rw [div_eq_div_iff hd_q hqDen_q]
    have hcross_q : (z : ℚ) * (qDen : ℚ) = (qNum : ℚ) * (d : ℚ) := by
      exact_mod_cast hcross.symm
    exact hcross_q
  rw [hq_eq]
  exact ⟨rfl, rfl⟩

theorem isPolyTime_divIntRat : IsPolyTime (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) := by
  let gFn : ℤ × ℕ → ℕ := fun p => Nat.gcd p.1.natAbs p.2
  have hgFn : IsPolyTime gFn :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_intNatAbs) isPolyTime_snd)
      isPolyTime_gcdNat
  have hCondD0 : IsPolyTime (fun p : ℤ × ℕ => decide (p.2 = 0)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_snd (isPolyTime_const 0)) isPolyTime_eqNat
  have hCondNeg : IsPolyTime (fun p : ℤ × ℕ => decide ((-p.1).toNat = 0)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_const 0))
      isPolyTime_eqNat
  have hPosNum : IsPolyTime (fun p : ℤ × ℕ => ((p.1.toNat / gFn p : ℕ) : ℤ)) :=
    isPolyTime_comp (f := fun p : ℤ × ℕ => p.1.toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
      (isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat) hgFn)
        isPolyTime_divNat)
      isPolyTime_natToInt
  have hNegNum : IsPolyTime (fun p : ℤ × ℕ => -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_comp
      (isPolyTime_comp (f := fun p : ℤ × ℕ => (-p.1).toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
        (isPolyTime_comp
          (isPolyTime_pair
            (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
            hgFn)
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
      (isPolyTime_comp (isPolyTime_pair isPolyTime_snd hgFn) isPolyTime_divNat)
  refine isPolyTime_of_bitEncode_eq_cod (isPolyTime_pair hNum hDen) ?_
  intro ⟨z, d⟩
  change bitEncode (((z : ℚ) / (d : ℚ)).num, ((z : ℚ) / (d : ℚ)).den) = bitEncode _
  by_cases hd : d = 0
  · subst hd; simp
  · obtain ⟨hn, hd'⟩ := rat_div_nat_num_den z d hd
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, hn, hd', gFn, decide_eq_true_eq]

theorem isPolyTime_subRat : IsPolyTime (fun p : ℚ × ℚ => p.1 - p.2) := by
  have hAnum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have hBnum : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ)) :=
    isPolyTime_comp (isPolyTime_pair hAnum hBnum) isPolyTime_subInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen))
      isPolyTime_mulNat
  have h1 := isPolyTime_comp (isPolyTime_pair hNum hDen) isPolyTime_divIntRat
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
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum))
      isPolyTime_mulInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen))
      isPolyTime_mulNat
  have h1 := isPolyTime_comp (isPolyTime_pair hNum hDen) isPolyTime_divIntRat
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

/- ### 6. List indexing and range combinators -/

private lemma foldl_indices_spec {α : Type*} (xs : List α) (k : ℕ) (acc : List ℕ) :
    xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (acc, k) =
      (acc ++ (List.range xs.length).map (k + ·), k + xs.length) := by
  induction xs generalizing k acc with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.foldl_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.append_assoc, List.singleton_append, Function.comp_def, Nat.add_zero]
    refine Prod.ext ?_ (by omega)
    have hmap : List.map (fun x => k + 1 + x) (List.range xs.length) =
        List.map ((fun x => k + x) ∘ Nat.succ) (List.range xs.length) :=
      List.map_congr_left fun i _ => by simp [Nat.add_assoc, Nat.add_comm 1 i]
    rw [hmap]
    rfl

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
  have hAcc : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.1 ++ [q.1.2.2]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hK : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.2 + 1) :=
    isPolyTime_comp
      (f := fun q : (Bool × (List ℕ × ℕ)) × α => (q.1.2.2, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hStep := isPolyTime_pair hAcc hK
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (([] : List ℕ), (0 : ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hfold_eq : done.foldl (fun b _ => (b.1 ++ [b.2], b.2 + 1)) (([] : List ℕ), (0 : ℕ)) =
        done.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ)) := rfl
    rw [hfold_eq, foldl_indices_spec, List.nil_append, zero_add]
    have heq_map : (List.range done.length).map (0 + ·) = List.range done.length := by
      simp
    rw [heq_map]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrange := bitEncode_range_len done.length N hdone_len
    have hlen_k : (encodeNat done.length).length ≤ N := by
      have hlt : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
      exact encodeNat_length_le_of_lt_two_pow done.length N hlt
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq]
    have hmul : done.length * (2 * N + 1) ≤ N * (2 * N + 1) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun xs : List α => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1))
        (([] : List ℕ), (0 : ℕ))).1) =
      (fun xs : List α => List.range xs.length) := by
    funext xs; rw [foldl_indices_spec]; simp
  exact heq ▸ hComp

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
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst))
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
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negRat))
      isPolyTime_subRat
  have heq : (fun p : ℚ × ℚ => p.1 - (-p.2)) = (fun p : ℚ × ℚ => p.1 + p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1

theorem isPolyTime_leInt : IsPolyTime (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) := by
  have hL : IsPolyTime (fun p : ℤ × ℤ => p.1.toNat + (-p.2).toNat) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat))
      isPolyTime_addNat
  have hR : IsPolyTime (fun p : ℤ × ℤ => p.2.toNat + (-p.1).toNat) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat)
        (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat))
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ => decide (p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat)) :=
    isPolyTime_comp (isPolyTime_pair hL hR) isPolyTime_leNat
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
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have hR : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have h1 : IsPolyTime (fun p : ℚ × ℚ => decide (p.1.num * (p.2.den : ℤ) ≤ p.2.num * (p.1.den : ℤ))) :=
    isPolyTime_comp (isPolyTime_pair hL hR) isPolyTime_leInt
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
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_leRat
        (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_leRat))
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

namespace CapacityCost
open BitstringEncoding PolyTimeLib PolyTimeRatLib ComplexityTheory Computability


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
  have hs : IsPolyTime step := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_mulNat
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

/- A finite-machine iteration combinator with an encoded workspace budget. -/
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
  isPolyTime_comp (isPolyTime_pair hf hg) (isPolyTime_listGetD d)
theorem idsP {f : A → List B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.range (f x).length) := isPolyTime_comp (g := fun l : List B => List.range l.length) hf isPolyTime_listIndices
theorem lenP {f : A → List B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).length) := isPolyTime_comp hf isPolyTime_listLength
theorem eqP {f g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x = g x)) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_eqNat
theorem andP {f g : A → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_and
theorem notP {f : A → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !(f x)) := isPolyTime_comp hf isPolyTime_not
theorem ltP {f g : A → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x < g x)) := by
  simpa only [← decide_not, not_le] using notP (isPolyTime_comp (isPolyTime_pair hg hf) isPolyTime_leInt)
theorem addP {f g : A → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x + g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_addInt
theorem subP {f g : A → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x - g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_subInt
theorem ifP {f : A → Bool} {g h : A → B} (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime (fun x => if f x then g x else h x) := isPolyTime_ite hf hg hh
theorem singletonP {f : A → B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => [f x]) := isPolyTime_comp hf isPolyTime_singleton

-- Successor of the actual canonical bit length, including all delimiters.
def size1 (x : A) := (bitEncode x).length + 1
theorem sizeP : IsPolyTime (size1 (A := A)) := by
  unfold size1
  simpa only [List.length_replicate] using lenP (isPolyTime_unaryBitLenSucc (α := A))

-- A fixed input may carry any budget object. Measuring that object's encoding
-- prevents an exponentially large binary integer from authorizing excessive space.
def clip (budget : A) (fallback : B) (v : B) :=
  if size1 v ≤ size1 budget then v else fallback

theorem clipP : IsPolyTime (fun p : (A × B) × B => clip p.1.1 p.1.2 p.2) := by
  have test := isPolyTime_comp (isPolyTime_pair
    (isPolyTime_comp (isPolyTime_snd (α := A × B) (β := B)) sizeP)
    (isPolyTime_comp (fstP (isPolyTime_fst (α := A × B) (β := B))) sizeP)) isPolyTime_leNat
  simpa only [clip, decide_eq_true_eq] using isPolyTime_ite test isPolyTime_snd (sndP isPolyTime_fst)

def boundedFold (init : A → B) (step : (A × B) × C → B) (budget : A → List Bool)
    (a : A) (ticks : List C) :=
  ticks.foldl (fun b t => clip (budget a) (init a) (step ((a,b),t))) (init a)

theorem boundedFold_poly {init : A → B} {step : (A × B) × C → B} {budget : A → List Bool}
    (hi : IsPolyTime init) (hs : IsPolyTime step) (hp : IsPolyTime budget) :
    IsPolyTime (fun p : A × List C => boundedFold init step budget p.1 p.2) := by
  let packed := fun a => ((a, init a), budget a)
  let upd := fun p : ((((A × B) × List Bool) × B) × C) =>
    clip p.1.1.2 p.1.1.1.2 (step ((p.1.1.1.1,p.1.2),p.2))
  have hctx : IsPolyTime packed := isPolyTime_pair (isPolyTime_pair isPolyTime_id hi) hp
  have hv : IsPolyTime (fun p : ((((A × B) × List Bool) × B) × C) => p.1.1) := fstP isPolyTime_fst
  have hu : IsPolyTime upd := isPolyTime_comp (isPolyTime_pair
    (isPolyTime_pair (sndP hv) (sndP (fstP hv)))
    (isPolyTime_comp (isPolyTime_pair (isPolyTime_pair (fstP (fstP hv)) (sndP isPolyTime_fst))
      isPolyTime_snd) hs)) clipP
  have hfold := isPolyTime_foldlCtx (sndP (isPolyTime_fst (α := A × B) (β := List Bool)))
    hu Polynomial.X (by
      intro p done rem
      let bound := max (bitEncode p.1.2).length (bitEncode p.2).length
      have h : (bitEncode (done.foldl (fun b t => upd ((p,b),t)) p.1.2)).length ≤ bound := by
        induction done using List.reverseRecOn with
        | nil => exact le_max_left _ _
        | append_singleton l t ih =>
          rw [List.foldl_append]
          let v := step ((p.1.1,l.foldl (fun b t => upd ((p,b),t)) p.1.2),t)
          change (bitEncode (clip p.2 p.1.2 v)).length ≤ bound
          by_cases hv : size1 v ≤ size1 p.2
          · rw [clip, if_pos hv]
            exact (Nat.le_of_succ_le_succ hv).trans (le_max_right _ _)
          · rw [clip, if_neg hv]
            exact le_max_left _ _
      apply h.trans
      rcases p with ⟨⟨a,b⟩,pad⟩
      simp only [Polynomial.eval_X, bound, bitEncode_pair, List.length_append, length_delimit]
      omega)
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hctx) isPolyTime_snd) hfold

omit [BitstringEncoding A] [BitstringEncoding C] in
theorem boundedFold_eq {init : A → B} {step : (A × B) × C → B} {budget : A → List Bool}
    (a : A) (ticks : List C) (safe : ∀ pre tail t, ticks = pre ++ t :: tail →
      size1 (step ((a,pre.foldl (fun b t => step ((a,b),t)) (init a)),t)) ≤ size1 (budget a)) :
    boundedFold init step budget a ticks = ticks.foldl (fun b t => step ((a,b),t)) (init a) := by
  induction ticks using List.reverseRecOn with
  | nil => rfl
  | append_singleton l t ih =>
    simp only [boundedFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change clip _ _ (step ((a,boundedFold init step budget a l),t)) = _
    rw [ih (fun pre tail x he => safe pre (tail ++ [t]) x (by simp [he, List.append_assoc]))]
    exact if_pos (safe l [] t rfl)


end BoundedMachine

namespace ScalingFlow
abbrev V (n : ℕ) := Fin n
abbrev MatrixI (n : ℕ) := V n → V n → ℤ
end ScalingFlow

namespace FlowMachine
open ComplexityTheory BitstringEncoding PolyTimeLib Computability BoundedMachine ScalingFlow
variable {n : ℕ}
abbrev Grid := List (List ℤ)
def cell (a : Grid) (i j : ℕ) := BoundedMachine.get 0 (BoundedMachine.get [] a i) j
def grid (f : MatrixI n) : Grid := List.ofFn fun i => List.ofFn (f i)
@[simp] lemma grid_cell (f : MatrixI n) (i j : Fin n) : cell (grid f) i j = f i j := by
  simp [grid,cell,BoundedMachine.get]
lemma range_map {α : Type} (h : ℕ → α) :
    (List.range n).map h = List.ofFn (fun i : Fin n => h i.val) := by
  apply List.ext_getElem <;> simp
lemma list_bits {α : Type} [BitstringEncoding α] (xs : List α) (k : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ k) :
    (bitEncode xs).length ≤ xs.length * (2*k+1) := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [bitEncode_cons,List.length_append,length_delimit,List.length_cons]
    rw [Nat.succ_mul xs.length (2*k+1)]
    omega

lemma ofFn_bits {α : Type} [BitstringEncoding α] (f : Fin n → α) (k : ℕ)
    (h : ∀ i, (bitEncode (f i)).length ≤ k) :
    (bitEncode (List.ofFn f)).length ≤ n * (2*k+1) := by
  have b := list_bits (List.ofFn f) k (by simpa using h)
  simpa using b

lemma int_bits (v : ℤ) : (bitEncode v).length =
    2 * (encodeNat v.toNat).length + 1 + (encodeNat (-v).toNat).length := by
  change (bitEncode (v.toNat,(-v).toNat)).length = _
  simp [bitEncode_pair,length_delimit,bitEncode_nat_eq]
end FlowMachine

namespace RecoveryMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine FlowMachine CapacityCost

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
  exact isPolyTime_comp (isPolyTime_pair
    (isPolyTime_comp (isPolyTime_map isPolyTime_intToNat) isPolyTime_listSum)
    (isPolyTime_comp (isPolyTime_map isPolyTime_intNegToNat) isPolyTime_listSum)) isPolyTime_intFromPair

def scaled (d : ℕ) (q : ℚ) : ℤ := q.num * (d / q.den : ℕ)
lemma scaled_eq {d : ℕ} {q : ℚ} (h : q.den ∣ d) : (scaled d q : ℚ) = d * q := by
  have hd : ((d / q.den : ℕ) : ℚ) * q.den = d := by exact_mod_cast Nat.div_mul_cancel h
  have hn : (q.num : ℚ) = q * q.den := (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp (Rat.num_div_den q)
  simp only [scaled, Int.cast_mul, Int.cast_natCast]
  rw [hn,← hd]
  ring

theorem ratSum_poly : IsPolyTime (fun xs : List ℚ => xs.sum) := by
  have scale : IsPolyTime (fun p : List ℚ × ℚ => scaled (denList p.1) p.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst denList_poly)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)) isPolyTime_divNat) isPolyTime_natToInt)) isPolyTime_mulInt
  have h := isPolyTime_comp (isPolyTime_pair
    (isPolyTime_comp (isPolyTime_mapCtx (isPolyTime_id (α := List ℚ)) scale) intSum_poly)
    denList_poly) isPolyTime_divIntRat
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
end RecoveryMachine

namespace PivotMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem eqN {f h : A → ℕ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x=h x)) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_eqNat
theorem isZ {f : A → ℚ} (hf : IsPolyTime f) : IsPolyTime (fun x => decide (f x=0)) :=
  isPolyTime_comp (isPolyTime_pair hf (isPolyTime_const (0:ℚ))) isPolyTime_eqRat
private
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
    IsPolyTime (fun a => decide (f a ≤ h a)) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_leRat
end PinWalk

namespace BudgetPadding
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
def total (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
theorem total_eq (n : ℕ) (f : ℕ → ℚ) : total n f=∑ j : Fin n, f j.val := by
  rw [total,FlowMachine.range_map,List.sum_ofFn]
theorem left {f : A → B} (h : IsPolyTime f) {C : Type} [BitstringEncoding C] :
    IsPolyTime (fun x : A × C => f x.1) := isPolyTime_comp isPolyTime_fst h
theorem sumP {n : A → ℕ} {f : A × ℕ → ℚ} (hn : IsPolyTime (fun x => List.range (n x)))
    (hf : IsPolyTime f) : IsPolyTime (fun x => total (n x) fun i => f (x,i)) :=
  isPolyTime_comp (isPolyTime_mapCtx hn hf) RecoveryMachine.ratSum_poly
end BudgetPadding

/-
The following array-to-matrix lemmas are from Mathlib, with the namespace changed.
Copyright (c) 2026 Paul Cadman. All rights reserved.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

namespace LPBird
open BirdDet

open Function
variable {R : Type*} [CommRing R] {m n : ℕ}

/-- `sumFrom n lo f` is the sum of `f` over the half-open interval `[lo, n)`. -/
theorem sumFrom_eq_sum_Ico {lo : ℕ} (f : ℕ → R) :
    BirdDet.sumFrom n lo f = ∑ k ∈ Finset.Ico lo n, f k := by
  induction lo using BirdDet.sumFrom_induct n with
  | step lo hlo ih => rw [sumFrom_step n lo f hlo, ih, ← Finset.sum_eq_sum_Ico_succ_bot hlo f]
  | stop lo hlo => rw [sumFrom_stop n lo f hlo, Finset.Ico_eq_empty hlo, Finset.sum_empty]

theorem sumFrom_fin_tail (i : Fin n) (f : ℕ → R) :
    BirdDet.sumFrom n (i.val + 1) f = ∑ k ∈ Finset.Ioi i, f k.val := calc
  _ = ∑ k ∈ Finset.Ico (i.val + 1) n, f k := by rw [sumFrom_eq_sum_Ico]
  _ = ∑ k ∈ (Finset.range n).filter (i.val < ·), f k := by congr; ext; aesop
  _ = ∑ k ∈ Finset.range n, if i.val < k then f k else 0 := by rw [Finset.sum_filter]
  _ = ∑ k : Fin n, if i.val < k.val then f k.val else 0 := by rw [← Fin.sum_univ_eq_sum_range]
  _ = ∑ k ∈ Finset.Ioi i, f k.val := by simp [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

/-- The scalar recurrence initialized by array lookup agrees pointwise
  with the matrix recurrence. -/
theorem iterate_stepEntry_get_eq_spec (A : Array R) (hA : A.size = n * n) (t : ℕ) (i j : Fin n) :
    ((stepEntry n A)^[t] (BirdDet.get n A)) i.val j.val =
      (Spec.stepEntry (.ofArray A hA))^[t] (.ofArray A hA) i j := by
  rw [Matrix.ofArray_eq_of_getD]
  induction t generalizing i j with
  | zero => simp [get_eq]
  | succ t ih =>
    simp_rw [iterate_succ_apply', stepEntry_eq, Spec.stepEntry_eq, sumFrom_fin_tail, ih,
      Matrix.of_apply, get_eq]

/-- The flat-array algorithm `BirdDet.birdDet` computes the same determinant as
  `BirdDet.Spec.birdDet`. -/
theorem birdDet_eq_birdDetSpec (A : Array R) (hA : A.size = n * n) :
    birdDet n A = Spec.birdDet (.ofArray A hA) := by
  cases n with
  | zero => rw [birdDet_zero, Spec.birdDetSpec_zero]
  | succ k => simp [birdDet_succ, Spec.birdDetSpec_succ, ← iterate_stepEntry_get_eq_spec A hA k]
theorem det_eq_spec (M : Matrix (Fin n) (Fin n) R) : M.det = BirdDet.Spec.birdDet M := by
  let a := Array.ofFn (fun k : Fin (n*n) => M k.divNat k.modNat)
  have ha : a.size=n*n := Array.size_ofFn
  have hm : Matrix.ofArray a ha=M := Matrix.ofArray_ofFn M
  simpa only [hm] using (BirdDet.det_eq_birdDet a ha).trans (birdDet_eq_birdDetSpec a ha)
end LPBird


-- StochasticGames.BoundedLinearProgram
/- ## A tight point in a bounded linear system

Among feasible points no worse than a supplied point, choose one with as many
tight rows as possible. Any nonzero direction annihilated by those rows can
be signed to keep the objective from increasing. Move along it until another
row becomes tight, contradicting the choice of point.
-/


namespace StochasticGames
namespace BoundedLinearProgram

variable {κ ι K : Type*} [Fintype κ] [Fintype ι]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Feasible (A : Matrix κ ι K) (b : κ → K) (x : ι → K) : Prop :=
  ∀ i, A.mulVec x i ≤ b i

def tightRows (A : Matrix κ ι K) (b : κ → K) (x : ι → K) : Finset κ :=
  Finset.univ.filter (fun i => A.mulVec x i = b i)

def Bounded (A : Matrix κ ι K) (b : κ → K) : Prop :=
  ∃ B : K, ∀ x, Feasible A b x → ∀ j, |x j| ≤ B

omit [IsStrictOrderedRing K] in
@[simp] theorem mem_tightRows (A : Matrix κ ι K) (b : κ → K) (x : ι → K) (i : κ) :
    i ∈ tightRows A b x ↔ A.mulVec x i = b i := by
  simp [tightRows]

omit [Fintype κ] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem row_along (A : Matrix κ ι K) (x d : ι → K) (t : K) (i : κ) :
    A.mulVec (x + t • d) i = A.mulVec x i + t * A.mulVec d i := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rfl

private theorem exists_positive_row (A : Matrix κ ι K) (b : κ → K)
    (bounded : Bounded A b) {x d : ι → K} (feasible : Feasible A b x) (nonzero : d ≠ 0) :
    ∃ i, 0 < A.mulVec d i := by
  by_contra! noPositive
  obtain ⟨B, bound⟩ := bounded
  have existsCoordinate : ∃ j, d j ≠ 0 := by
    by_contra! allZero
    apply nonzero
    funext j
    exact allZero j
  obtain ⟨j, directionNonzero⟩ := existsCoordinate
  have directionPos : 0 < |d j| := abs_pos.mpr directionNonzero
  have Bnonneg := (abs_nonneg (x j)).trans (bound x feasible j)
  let t := (2 * B + 1) / |d j|
  have tPos : 0 < t := by
    dsimp [t]
    apply div_pos _ directionPos
    linarith
  have feasibleRay : Feasible A b (x + t • d) := by
    intro i
    rw [row_along]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos tPos.le
      (noPositive i))).trans (feasible i)
  have movement : |(x + t • d) j - x j| = 2 * B + 1 := by
    change |x j + t * d j - x j| = _
    rw [show x j + t * d j - x j = t * d j by ring, abs_mul, abs_of_pos tPos]
    exact div_mul_cancel₀ _ directionPos.ne'
  have limited := abs_sub_le ((x + t • d) j) 0 (x j)
  simp only [sub_zero, zero_sub, abs_neg] at limited
  rw [movement] at limited
  linarith [bound (x + t • d) feasibleRay j, bound x feasible j]

private theorem step_to_new_row (A : Matrix κ ι K) (b : κ → K)
    (bounded : Bounded A b) {x d : ι → K} (feasible : Feasible A b x) (nonzero : d ≠ 0)
    (vanishing : ∀ i ∈ tightRows A b x, A.mulVec d i = 0) :
    ∃ t : K, 0 < t ∧ Feasible A b (x + t • d) ∧
      tightRows A b x ⊂ tightRows A b (x + t • d) := by
  classical
  let rising := Finset.univ.filter (fun i => 0 < A.mulVec d i)
  let time := fun i => (b i - A.mulVec x i) / A.mulVec d i
  have rising_nonempty : rising.Nonempty := by
    obtain ⟨i, pos⟩ := exists_positive_row A b bounded feasible nonzero
    exact ⟨i, by simp [rising, pos]⟩
  obtain ⟨j, jMem, earliest⟩ := rising.exists_min_image time rising_nonempty
  have slope : 0 < A.mulVec d j := by simpa [rising] using jMem
  have notTight : j ∉ tightRows A b x := by
    intro already
    exact slope.ne' (vanishing j already)
  have strictSlack : A.mulVec x j < b j :=
    lt_of_le_of_ne (feasible j) (by simpa using notTight)
  have positiveTime : 0 < time j := div_pos (sub_pos.mpr strictSlack) slope
  refine ⟨time j, positiveTime, ?_, ?_⟩
  · intro i
    rw [row_along]
    by_cases rises : 0 < A.mulVec d i
    · have ile := earliest i (by simp [rising, rises])
      have timeLe : time j * A.mulVec d i ≤ b i - A.mulVec x i :=
        (le_div_iff₀ rises).1 ile
      linarith
    · linarith [feasible i, mul_nonpos_of_nonneg_of_nonpos positiveTime.le
        (le_of_not_gt rises)]
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro i active
      rw [mem_tightRows] at active ⊢
      rw [row_along, vanishing i (by simpa using active), mul_zero, add_zero, active]
    · intro equal
      apply notTight
      rw [equal, mem_tightRows, row_along]
      dsimp [time]
      rw [div_mul_cancel₀ _ slope.ne']
      ring

/-- There is a feasible point, with no larger objective, whose tight rows
annihilate only the zero direction. -/
theorem exists_tight_point (A : Matrix κ ι K) (b : κ → K)
    (bounded : Bounded A b) (objective : (ι → K) →ₗ[K] K) {x : ι → K}
    (feasible : Feasible A b x) :
    ∃ y, Feasible A b y ∧ objective y ≤ objective x ∧
      ∀ d : ι → K, (∀ i ∈ tightRows A b y, A.mulVec d i = 0) → d = 0 := by
  classical
  let attainable :=
    (Finset.range (Fintype.card κ + 1)).filter fun k =>
      ∃ y, Feasible A b y ∧ objective y ≤ objective x ∧ (tightRows A b y).card = k
  have mem_attainable {y : ι → K} (ok : Feasible A b y)
      (cost : objective y ≤ objective x) : (tightRows A b y).card ∈ attainable := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)),
      y, ok, cost, rfl⟩
  have attainable_nonempty : attainable.Nonempty :=
    ⟨_, mem_attainable feasible le_rfl⟩
  obtain ⟨y, opt, cost, cardinality⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem attainable attainable_nonempty)).2
  refine ⟨y, opt, cost, ?_⟩
  have impossibleDirection (d : ι → K) (vanishing : ∀ i ∈ tightRows A b y, A.mulVec d i = 0)
      (nonzero : d ≠ 0) (slopeNonpos : objective d ≤ 0) : False := by
    obtain ⟨t, positive, next, enlarged⟩ :=
      step_to_new_row A b bounded opt nonzero vanishing
    have newCost : objective (y + t • d) ≤ objective x := by
      rw [map_add, map_smul, smul_eq_mul]
      linarith [mul_nonpos_of_nonneg_of_nonpos positive.le slopeNonpos]
    have atMost := Finset.le_max' _ _ (mem_attainable next newCost)
    rw [← cardinality] at atMost
    exact (not_lt_of_ge atMost) (Finset.card_lt_card enlarged)
  intro d vanishing
  by_contra nonzero
  by_cases nonpos : objective d ≤ 0
  · exact impossibleDirection d vanishing nonzero nonpos
  · apply impossibleDirection (-d)
    · intro i active
      rw [Matrix.mulVec_neg, Pi.neg_apply, vanishing i active, neg_zero]
    · exact neg_ne_zero.mpr nonzero
    · rw [map_neg]
      exact neg_nonpos.mpr (le_of_not_ge nonpos)

end BoundedLinearProgram
end StochasticGames

-- StochasticGames.DeterminantGap
/- ## Separation from zero at a rational basis

Clearing the right-hand side by a common denominator makes a Cramer
numerator integral. This gives a uniform positive gap for a coordinate
of any nonsingular tight basis.
-/


namespace StochasticGames
namespace DeterminantGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section CramerRule

variable {R : Type*} [CommRing R]

private theorem cramer_mulVec (A : Matrix ι ι R) (x : ι → R) :
    A.cramer (A.mulVec x) = A.det • x := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem cast_cramer (A : Matrix ι ι ℤ) (b : ι → ℤ) (i : ι) :
    (A.cramer b i : R) =
      ((Int.castRingHom R).mapMatrix A).cramer (fun j => (b j : R)) i := by
  simp only [Matrix.cramer_apply]
  change Int.castRingHom R (A.updateCol i b).det = _
  rw [(Int.castRingHom R).map_det]
  congr 1
  exact Matrix.map_updateCol (Int.castRingHom R)

/-- A cleared integer right-hand side makes the scaled coordinate integral. -/
theorem cramer_scaled_coordinate (A : Matrix ι ι ℤ) (b : ι → ℤ) (D : R)
    (x : ι → R)
    (tight : ((Int.castRingHom R).mapMatrix A).mulVec (fun i => D * x i) =
      (fun i => (b i : R))) (i : ι) :
    (A.det : R) * (D * x i) = (A.cramer b i : R) := by
  have identity := cramer_mulVec ((Int.castRingHom R).mapMatrix A) (fun j => D * x j)
  rw [tight] at identity
  have coordinate := congrFun identity i
  rw [← cast_cramer A b i] at coordinate
  change (A.cramer b i : R) =
    ((Int.castRingHom R).mapMatrix A).det * (D * x i) at coordinate
  rw [← (Int.castRingHom R).map_det] at coordinate
  exact coordinate.symm

end CramerRule

/-- Any positive coordinate is at least the reciprocal of the determinant bound
times the common denominator. -/
theorem positive_coordinate_gap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) (D B : K)
    (x : ι → K)
    (tight : ((Int.castRingHom K).mapMatrix A).mulVec (fun i => D * x i) =
      (fun i => (b i : K)))
    (detNonzero : A.det ≠ 0) (Dpos : 0 < D) (Bpos : 0 < B)
    (detBound : |(A.det : K)| ≤ B) (i : ι) (xpos : 0 < x i) :
    1 / (D * B) ≤ x i := by
  have determinantNonzero : (A.det : K) ≠ 0 := Int.cast_ne_zero.mpr detNonzero
  have identity := cramer_scaled_coordinate A b D x tight i
  have numeratorNonzero : A.cramer b i ≠ 0 := by
    intro zeroNumerator
    rw [zeroNumerator, Int.cast_zero, mul_eq_zero] at identity
    exact identity.elim determinantNonzero (mul_ne_zero Dpos.ne' xpos.ne')
  have numeratorAbs : 1 ≤ |(A.cramer b i : K)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs numeratorNonzero
  have absIdentity := congrArg (fun q : K => |q|) identity
  rw [abs_mul, abs_mul, abs_of_pos Dpos, abs_of_pos xpos] at absIdentity
  apply (div_le_iff₀ (mul_pos Dpos Bpos)).2
  calc
    1 ≤ |(A.det : K)| * (D * x i) := absIdentity.symm ▸ numeratorAbs
    _ ≤ B * (D * x i) := mul_le_mul_of_nonneg_right detBound (mul_nonneg Dpos.le xpos.le)
    _ = x i * (D * B) := by ring

theorem det_abs_le_of_entries (A : Matrix ι ι ℤ) (h : ℤ)
    (entries : ∀ i j, |A i j| ≤ h) :
    |A.det| ≤ ((Fintype.card ι).factorial : ℤ) * h ^ Fintype.card ι := by
  simpa [nsmul_eq_mul] using
    (Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := h) entries)

end DeterminantGap
end StochasticGames

-- StochasticGames.TightRows
/- # Selecting a nonsingular system of active rows -/


namespace StochasticGames.TightRows

variable {K k n : Type*} [Field K] [Fintype n]

private theorem finrank_row_span [Fintype k] (M : Matrix k n K)
    (hinj : Function.Injective M.mulVecLin) :
    Module.finrank K (Submodule.span K (Set.range M.row)) = Fintype.card n := by
  rw [← M.rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_eq_card_basis (Pi.basisFun K n)]

private theorem exists_nonsingular_row_selection [Fintype k] [DecidableEq n] (M : Matrix k n K)
    (hinj : Function.Injective M.mulVecLin) :
    ∃ g : n → k, (M.submatrix g id).det ≠ 0 := by
  classical
  obtain ⟨f, hf, _, hli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.row)
  let e := Fintype.equivFinOfCardEq (finrank_row_span M hinj).symm
  choose g hg using fun i : n => hf (e i)
  refine ⟨g, Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_row ?_)⟩
  have hrows : (M.submatrix g id).row = f ∘ e := by
    funext i
    exact hg i
  rw [hrows]
  exact hli.comp e e.injective

/-- If the active rows have trivial common kernel, some square selection of active rows
has nonzero determinant. The ambient collection of rows may be infinite. -/
theorem exists_active_nonsingular_submatrix [DecidableEq n] (A : Matrix k n K) (S : Finset k)
    (h : ∀ d : n → K, (∀ i ∈ S, A.mulVec d i = 0) → d = 0) :
    ∃ g : n → k, (∀ i, g i ∈ S) ∧ (A.submatrix g id).det ≠ 0 := by
  classical
  let M : Matrix S n K := A.submatrix Subtype.val id
  have hinj : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    apply h d
    intro i hi
    exact congrFun hd ⟨i, hi⟩
  obtain ⟨g, hg⟩ := exists_nonsingular_row_selection M hinj
  exact ⟨fun i => (g i).val, fun i => (g i).property, hg⟩

end StochasticGames.TightRows

-- StochasticGames.LinearFeasibilityGap
/- ## Bounded linear programs have a rational coordinate gap

Find a point with spanning tight rows, use those rows as a basis, and apply
the determinant gap. Minimizing the slack tests exact feasibility. Maximizing
a common margin performs the same step for a system with strict rows.
-/


namespace StochasticGames
namespace LinearFeasibilityGap

open BoundedLinearProgram

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

def rationalMatrix (A : Matrix κ ι ℤ) : Matrix κ ι ℚ :=
  A.map (fun value => (value : ℚ))

def rationalRhs (b : κ → ℤ) (D : ℚ) : κ → ℚ :=
  fun i => (b i : ℚ) / D

def determinantBound (ι : Type*) [Fintype ι] (h : ℤ) : ℚ :=
  ((Fintype.card ι).factorial : ℚ) * (h : ℚ) ^ Fintype.card ι

omit [DecidableEq ι] in
theorem determinantBound_pos {h : ℤ} (hpos : 0 < h) :
    0 < determinantBound ι h := by
  have factorialPos : (0 : ℚ) < (Fintype.card ι).factorial := by
    exact_mod_cast Nat.factorial_pos (Fintype.card ι)
  have boundPos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hpos
  exact mul_pos factorialPos (pow_pos boundPos _)

/-- Any common upper bound for the determinants of square row selections
gives a common lower bound for the positive coordinates of a tight point. -/
theorem exists_point_with_gap_of_det_bound (A : Matrix κ ι ℤ) (b : κ → ℤ) (D B : ℚ)
    (Dpos : 0 < D) (Bpos : 0 < B)
    (bound : ∀ rows : ι → κ, |((A.submatrix rows id).det : ℚ)| ≤ B)
    (bounded : Bounded (rationalMatrix A) (rationalRhs b D))
    (objective : (ι → ℚ) →ₗ[ℚ] ℚ) {x : ι → ℚ}
    (feasible : Feasible (rationalMatrix A) (rationalRhs b D) x) :
    ∃ y, Feasible (rationalMatrix A) (rationalRhs b D) y ∧ objective y ≤ objective x ∧
      ∀ i, 0 < y i → 1 / (D * B) ≤ y i := by
  obtain ⟨y, feasibleY, objectiveLe, kernelZero⟩ :=
    exists_tight_point _ _ bounded objective feasible
  obtain ⟨rows, active, detNonzero⟩ :=
    TightRows.exists_active_nonsingular_submatrix _ _ kernelZero
  let M := A.submatrix rows id
  have detM : M.det ≠ 0 := by
    intro zero
    apply detNonzero
    change ((Int.castRingHom ℚ).mapMatrix M).det = 0
    rw [← (Int.castRingHom ℚ).map_det, zero, map_zero]
  have tight : ((Int.castRingHom ℚ).mapMatrix M).mulVec (fun j => D * y j) =
      (fun i => (b (rows i) : ℚ)) := by
    funext i
    change (rationalMatrix A).mulVec (D • y) (rows i) = _
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      (mem_tightRows _ _ _ _).1 (active i)]
    exact mul_div_cancel₀ _ Dpos.ne'
  exact ⟨y, feasibleY, objectiveLe, fun i => DeterminantGap.positive_coordinate_gap
    M _ D B y tight detM Dpos Bpos (bound rows) i⟩

/-- A bounded feasible system admits a point no worse for the given objective
whose positive coordinates satisfy the same determinant bound. -/
theorem exists_point_with_gap (A : Matrix κ ι ℤ) (b : κ → ℤ) (D : ℚ) (h : ℤ)
    (Dpos : 0 < D) (hpos : 0 < h) (entryBound : ∀ i j, |A i j| ≤ h)
    (bounded : Bounded (rationalMatrix A) (rationalRhs b D))
    (objective : (ι → ℚ) →ₗ[ℚ] ℚ) {x : ι → ℚ}
    (feasible : Feasible (rationalMatrix A) (rationalRhs b D) x) :
    ∃ y, Feasible (rationalMatrix A) (rationalRhs b D) y ∧ objective y ≤ objective x ∧
      ∀ i, 0 < y i → 1 / (D * determinantBound ι h) ≤ y i := by
  apply exists_point_with_gap_of_det_bound A b D _ Dpos (determinantBound_pos hpos) _
    bounded objective feasible
  intro rows
  have bound := DeterminantGap.det_abs_le_of_entries (A.submatrix rows id) h
    (fun i j => entryBound (rows i) j)
  unfold determinantBound
  exact_mod_cast bound

/-- A feasible slack strictly smaller than the uniform gap can be replaced by
an exact zero slack. -/
theorem exists_zero_slack (A : Matrix κ ι ℤ) (b : κ → ℤ) (D : ℚ) (h : ℤ)
    (Dpos : 0 < D) (hpos : 0 < h) (entryBound : ∀ i j, |A i j| ≤ h)
    (bounded : Bounded (rationalMatrix A) (rationalRhs b D))
    (slack : ι) (nonnegative :
      ∀ y, Feasible (rationalMatrix A) (rationalRhs b D) y → 0 ≤ y slack)
    {x : ι → ℚ} (feasible : Feasible (rationalMatrix A) (rationalRhs b D) x)
    (small : x slack < 1 / (D * determinantBound ι h)) :
    ∃ y, Feasible (rationalMatrix A) (rationalRhs b D) y ∧ y slack = 0 := by
  obtain ⟨y, feasibleY, smaller, gap⟩ :=
    exists_point_with_gap A b D h Dpos hpos entryBound bounded (LinearMap.proj slack) feasible
  refine ⟨y, feasibleY, le_antisymm ?_ (nonnegative y feasibleY)⟩
  by_contra! positive
  exact (not_lt_of_ge (gap slack positive)) (lt_of_le_of_lt smaller small)

/-- Any strictly positive feasible margin can be replaced by one at least the
uniform gap, while satisfying the same weak rows. -/
theorem exists_uniform_margin (A : Matrix κ ι ℤ) (b : κ → ℤ) (D : ℚ) (h : ℤ)
    (Dpos : 0 < D) (hpos : 0 < h) (entryBound : ∀ i j, |A i j| ≤ h)
    (bounded : Bounded (rationalMatrix A) (rationalRhs b D))
    (margin : ι) {x : ι → ℚ} (feasible : Feasible (rationalMatrix A) (rationalRhs b D) x)
    (positive : 0 < x margin) :
    ∃ y, Feasible (rationalMatrix A) (rationalRhs b D) y ∧
      1 / (D * determinantBound ι h) ≤ y margin := by
  obtain ⟨y, feasibleY, greater, gap⟩ :=
    exists_point_with_gap A b D h Dpos hpos entryBound bounded (-LinearMap.proj margin) feasible
  have vectorLe : x margin ≤ y margin := neg_le_neg_iff.mp greater
  exact ⟨y, feasibleY, gap margin (positive.trans_le vectorLe)⟩

end LinearFeasibilityGap
end StochasticGames

-- StochasticGames.BinarySize
/- Elementary binary length bounds for arithmetic and indexing. -/


namespace StochasticGames.BinarySize

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact (Nat.mul_le_mul_right b (Nat.lt_size_self a).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self b) (by positivity))

theorem size_succ_le (a : ℕ) : (a + 1).size ≤ a.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have below := Nat.lt_size_self a
  omega

theorem size_le_self (a : ℕ) : a.size ≤ a :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem size_mul_pow_two_le (d k : ℕ) : (d * 2 ^ k).size ≤ d.size + k := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self d) (by positivity)

theorem size_mul_pow_three_le (d k : ℕ) : (d * 3 ^ k).size ≤ d.size + 2 * k := by
  have bound : 3 ^ k ≤ 2 ^ (2 * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _
  exact (Nat.size_le_size (Nat.mul_le_mul_left d bound)).trans (size_mul_pow_two_le d _)

end StochasticGames.BinarySize

-- Kintali.LinearProgramming.System
/-
# Integer rows for exact rational feasibility

Multiply each rational inequality by the product of the positive denominators
in that row, including its right-hand side.  Feasibility is unchanged, and the
binary length of each resulting entry is bounded by the length of its own row.
-/


namespace Kintali.LinearProgramming

open scoped BigOperators

structure System (Row Var : Type*) where
  coeff : Matrix Row Var ℤ
  rhs : Row → ℤ

variable {Row Var : Type*} [Fintype Var]

namespace System

def matrix (P : System Row Var) : Matrix Row Var ℚ :=
  P.coeff.map (fun a => (a : ℚ))

def Feasible (P : System Row Var) (x : Var → ℚ) : Prop :=
  ∀ i, P.matrix.mulVec x i ≤ (P.rhs i : ℚ)

def Bounded (P : System Row Var) : Prop :=
  ∃ B : ℚ, ∀ x, P.Feasible x → ∀ j, |x j| ≤ B

instance [Fintype Row] (P : System Row Var) (x : Var → ℚ) : Decidable (P.Feasible x) :=
  inferInstanceAs (Decidable (∀ i, P.matrix.mulVec x i ≤ (P.rhs i : ℚ)))

/-- One common positive multiplier per row. -/
def rowScale (a : Var → ℚ) (b : ℚ) : ℕ :=
  b.den * ∏ j, (a j).den

theorem rowScale_pos (a : Var → ℚ) (b : ℚ) : 0 < rowScale a b :=
  Nat.mul_pos b.den_pos (Finset.prod_pos (fun j _ => (a j).den_pos))

/-- Integer encoding of a rational coefficient whose denominator divides `D`. -/
def scaleEntry (D : ℕ) (q : ℚ) : ℤ :=
  q.num * (D / q.den : ℕ)

theorem scaleEntry_cast {D : ℕ} (q : ℚ) (divides : q.den ∣ D) :
    ((scaleEntry D q : ℤ) : ℚ) = (D : ℚ) * q := by
  have multiple : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel divides
  have num : (q.num : ℚ) = q * (q.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den
  calc
    _ = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) := by rw [scaleEntry, Int.cast_mul, Int.cast_natCast]
    _ = ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) * q := by rw [num]; ring
    _ = _ := congrArg (· * q) multiple

def ofRational (A : Matrix Row Var ℚ) (b : Row → ℚ) : System Row Var where
  coeff i j := scaleEntry (rowScale (A i) (b i)) (A i j)
  rhs i := scaleEntry (rowScale (A i) (b i)) (b i)

theorem ofRational_coeff (A : Matrix Row Var ℚ) (b : Row → ℚ) (i : Row) (j : Var) :
    (((ofRational A b).coeff i j : ℤ) : ℚ) = (rowScale (A i) (b i) : ℚ) * A i j := by
  apply scaleEntry_cast
  exact (Finset.dvd_prod_of_mem (fun k => (A i k).den) (Finset.mem_univ j)).trans
    (dvd_mul_left _ _)

theorem ofRational_rhs (A : Matrix Row Var ℚ) (b : Row → ℚ) (i : Row) :
    (((ofRational A b).rhs i : ℤ) : ℚ) = (rowScale (A i) (b i) : ℚ) * b i := by
  apply scaleEntry_cast
  exact dvd_mul_right _ _

theorem ofRational_mulVec (A : Matrix Row Var ℚ) (b : Row → ℚ) (x : Var → ℚ) (i : Row) :
    (ofRational A b).matrix.mulVec x i = (rowScale (A i) (b i) : ℚ) * A.mulVec x i := by
  change (∑ j, (((ofRational A b).coeff i j : ℤ) : ℚ) * x j) = _
  simp_rw [ofRational_coeff, mul_assoc]
  exact (Finset.mul_sum ..).symm

theorem feasible_ofRational_iff (A : Matrix Row Var ℚ) (b : Row → ℚ) (x : Var → ℚ) :
    (ofRational A b).Feasible x ↔ StochasticGames.BoundedLinearProgram.Feasible A b x := by
  unfold Feasible StochasticGames.BoundedLinearProgram.Feasible
  apply forall_congr'
  intro i
  have pos : (0 : ℚ) < rowScale (A i) (b i) := by exact_mod_cast rowScale_pos (A i) (b i)
  rw [ofRational_mulVec, ofRational_rhs, mul_le_mul_iff_right₀ pos]

omit [Fintype Var] in
theorem prod_size_le (s : Finset Var) (a : Var → ℕ) :
    (∏ j ∈ s, a j).size ≤ 1 + ∑ j ∈ s, (a j).size := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := StochasticGames.BinarySize.size_mul_le (a j) (∏ k ∈ s, a k)
    omega

theorem rowScale_size (a : Var → ℚ) (b : ℚ) :
    (rowScale a b).size ≤ 1 + b.den.size + ∑ j, (a j).den.size := by
  have h := StochasticGames.BinarySize.size_mul_le b.den (∏ j, (a j).den)
  have k := prod_size_le Finset.univ (fun j => (a j).den)
  unfold rowScale
  omega

theorem scaleEntry_size (D : ℕ) (q : ℚ) :
    (scaleEntry D q).natAbs.size ≤ q.num.natAbs.size + D.size := by
  unfold scaleEntry
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (StochasticGames.BinarySize.size_mul_le _ _).trans
    (Nat.add_le_add_left (Nat.size_le_size (Nat.div_le_self D q.den)) _)

end System

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.Bird
/-
# Integer determinant with stored intermediate matrices

Richard Bird's division-free recurrence, as verified in Mathlib, is evaluated
one table at a time. Each lookup in a stage reads a previously materialized
integer. The stage bound also bounds the intermediate partial sums in its two
dot products.
-/


namespace Kintali.LinearProgramming

open scoped BigOperators

namespace Bird

abbrev Table (n : ℕ) := Vector (Vector ℤ n) n

def tabulate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Table n :=
  Vector.ofFn fun i => Vector.ofFn (A i)

def entries {n : ℕ} (T : Table n) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun i j => T[i.val][j.val]

@[simp] theorem entries_tabulate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    entries (tabulate A) = A := by
  ext i j
  simp [entries, tabulate]

def stages {n : ℕ} (A : Table n) : ℕ → Table n
  | 0 => A
  | t + 1 =>
    let F := stages A t
    tabulate (BirdDet.Spec.stepEntry (entries A) (entries F))

theorem stages_spec {n : ℕ} (A : Table n) (t : ℕ) :
    entries (stages A t) = (BirdDet.Spec.stepEntry (entries A))^[t] (entries A) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [stages, entries_tabulate, ih, Function.iterate_succ_apply']

theorem sum_bound {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℤ) {H : ℤ} (hn : 0 ≤ H)
    (bound : ∀ i, |f i| ≤ H) : |∑ i ∈ s, f i| ≤ (n : ℤ) * H := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, H := Finset.sum_le_sum fun i _ => bound i
    _ = (s.card : ℤ) * H := by simp
    _ ≤ _ := by
      have count : s.card ≤ n := by simpa using Finset.card_le_univ s
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) hn

theorem step_bound {n h b : ℕ} (A F : Matrix (Fin n) (Fin n) ℤ)
    (input : ∀ i j, |A i j| ≤ (h : ℤ)) (prior : ∀ i j, |F i j| ≤ (b : ℤ)) (i j : Fin n) :
    |BirdDet.Spec.stepEntry A F i j| ≤ ((2 * n * h * b : ℕ) : ℤ) := by
  rw [BirdDet.Spec.stepEntry_eq, Matrix.of_apply]
  have diagonal := sum_bound (Finset.Ioi i) _ (by positivity) (fun k => prior k k)
  have term (k : Fin n) : |F i k * A k j| ≤ (b : ℤ) * h := by
    rw [abs_mul]
    exact mul_le_mul (prior i k) (input k j) (abs_nonneg _) (by positivity)
  have row := sum_bound (Finset.Ioi i) _ (by positivity) term
  calc
    _ ≤ |(-∑ k ∈ Finset.Ioi i, F k k) * A i j| +
      |∑ k ∈ Finset.Ioi i, F i k * A k j| := abs_add_le ..
    _ ≤ ((n : ℤ) * b) * h + n * ((b : ℤ) * h) := by
      rw [abs_mul, abs_neg]
      exact add_le_add (mul_le_mul diagonal (input i j) (abs_nonneg _) (by positivity)) row
    _ = _ := by push_cast; ring

theorem stages_bound {n h : ℕ} (A : Table n) (input : ∀ i j, |entries A i j| ≤ (h : ℤ))
    (t : ℕ) (i j : Fin n) :
    |entries (stages A t) i j| ≤ (((2 * n * h) ^ t * h : ℕ) : ℤ) := by
  induction t generalizing i j with
  | zero => simpa [stages] using input i j
  | succ t ih =>
    rw [stages, entries_tabulate]
    apply (step_bound _ _ input ih i j).trans
    apply le_of_eq
    push_cast
    rw [pow_succ]
    ring

end Bird

/-- Integer determinant computed from stored Bird tables. -/
def determinant : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | t + 1, A => (-1 : ℤ) ^ t * Bird.entries (Bird.stages (Bird.tabulate A) t) 0 0

@[simp] theorem determinant_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    determinant A = A.det := by
  rw [LPBird.det_eq_spec]
  cases n with
  | zero => simp [determinant]
  | succ t =>
    rw [determinant, Bird.stages_spec, Bird.entries_tabulate, BirdDet.Spec.birdDetSpec_succ]

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.BasisSearch
/-
# Exact solution by basis enumeration

A bounded nonempty system has a point determined by independent tight rows.
The executable solver visits all row selections and tests each nonsingular
Cramer solution. The list has `m ^ n` entries for `m` rows and `n` unknowns.
This is a total exact reference implementation for the LP call in §3 of
Kintali's paper. Polynomial-time decision requires another algorithm.
-/


namespace Kintali.LinearProgramming

open scoped BigOperators
open StochasticGames

def rowSelections (m : ℕ) : (n : ℕ) → List (Fin n → Fin m)
  | 0 => [fun i => i.elim0]
  | n + 1 => (List.finRange m).flatMap fun i =>
    (rowSelections m n).map (Fin.cons i)

theorem mem_rowSelections {m n : ℕ} (rows : Fin n → Fin m) : rows ∈ rowSelections m n := by
  induction n with
  | zero =>
    rw [rowSelections, List.mem_singleton]
    funext i
    exact i.elim0
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨rows 0, List.mem_finRange _, List.mem_map.mpr ⟨Fin.tail rows, ih _, ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem length_rowSelections (m n : ℕ) : (rowSelections m n).length = m ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [rowSelections, List.length_flatMap, ih, pow_succ, Nat.mul_comm]

namespace System

variable {m n : ℕ} (P : System (Fin m) (Fin n))

def basisMatrix (rows : Fin n → Fin m) : Matrix (Fin n) (Fin n) ℤ :=
  P.coeff.submatrix rows id

def basisPoint (rows : Fin n → Fin m) (den : ℤ) : Fin n → ℚ :=
  fun j => Rat.divInt (determinant ((P.basisMatrix rows).updateCol j (P.rhs ∘ rows))) den

def checkedBasis (rows : Fin n → Fin m) : Option (Fin n → ℚ) :=
  let den := determinant (P.basisMatrix rows)
  if den = 0 then none else
    let x := P.basisPoint rows den
    if P.Feasible x then some x else none

/-- Enumerate the row selections until one supplies a feasible point. -/
def solve : Option (Fin n → ℚ) :=
  (rowSelections m n).findSome? P.checkedBasis

theorem checkedBasis_spec {rows : Fin n → Fin m} {x : Fin n → ℚ}
    (hit : P.checkedBasis rows = some x) :
    determinant (P.basisMatrix rows) ≠ 0 ∧ P.Feasible x ∧
      x = P.basisPoint rows (determinant (P.basisMatrix rows)) := by
  unfold checkedBasis at hit
  dsimp only at hit
  split at hit
  · contradiction
  · rename_i den
    split at hit
    · rename_i feasible
      cases hit
      exact ⟨den, feasible, rfl⟩
    · contradiction

theorem solve_sound {x : Fin n → ℚ} (hit : P.solve = some x) : P.Feasible x := by
  obtain ⟨rows, _, h⟩ := List.exists_of_findSome?_eq_some hit
  exact (P.checkedBasis_spec h).2.1

private theorem exists_checkedBasis (bounded : P.Bounded) {x : Fin n → ℚ}
    (feasible : P.Feasible x) : ∃ rows y, P.checkedBasis rows = some y := by
  obtain ⟨y, hy, _, kernel⟩ := BoundedLinearProgram.exists_tight_point
    P.matrix (fun i => (P.rhs i : ℚ)) bounded 0 feasible
  obtain ⟨rows, active, regular⟩ := TightRows.exists_active_nonsingular_submatrix _ _ kernel
  let M := P.basisMatrix rows
  let b := P.rhs ∘ rows
  have den : M.det ≠ 0 := by
    intro zero
    apply regular
    change ((Int.castRingHom ℚ).mapMatrix M).det = 0
    rw [← (Int.castRingHom ℚ).map_det, zero, map_zero]
  have tight : ((Int.castRingHom ℚ).mapMatrix M).mulVec (fun j => (1 : ℚ) * y j) =
      (fun i => (b i : ℚ)) := by
    simp only [one_mul]
    funext i
    exact (BoundedLinearProgram.mem_tightRows _ _ _ _).mp (active i)
  have point : P.basisPoint rows (determinant M) = y := by
    funext j
    have idn := DeterminantGap.cramer_scaled_coordinate M b (1 : ℚ) y tight j
    simp only [one_mul] at idn
    change Rat.divInt (determinant (M.updateCol j b)) (determinant M) = _
    rw [determinant_eq, determinant_eq, Rat.divInt_eq_div, div_eq_iff (Int.cast_ne_zero.mpr den)]
    rw [mul_comm, idn, Matrix.cramer_apply]
  refine ⟨rows, y, ?_⟩
  change (if determinant M = 0 then none else
    if P.Feasible (P.basisPoint rows (determinant M)) then some _ else none) = some y
  have feasibleY : P.Feasible y := hy
  rw [if_neg (by simpa using den), point, if_pos feasibleY]

/-- On bounded systems the negative answer certifies infeasibility. -/
theorem solve_eq_none_iff (bounded : P.Bounded) : P.solve = none ↔ ¬ ∃ x, P.Feasible x := by
  constructor
  · intro miss feasible
    obtain ⟨x, hx⟩ := feasible
    obtain ⟨rows, y, hit⟩ := P.exists_checkedBasis bounded hx
    have failure := List.findSome?_eq_none_iff.mp miss rows (mem_rowSelections _)
    rw [hit] at failure
    contradiction
  · intro empty
    cases h : P.solve with
    | none => rfl
    | some x => exact (empty ⟨x, P.solve_sound h⟩).elim

theorem solve_isSome_iff (bounded : P.Bounded) : P.solve.isSome ↔ ∃ x, P.Feasible x := by
  rw [Option.isSome_iff_ne_none, ne_eq, P.solve_eq_none_iff bounded]
  exact Classical.not_not

end System

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.Bounds
/-
# Binary length of a feasible basis solution

Both determinants in a Cramer coordinate have magnitude at most `n! * h^n`
when the integer coefficients and right-hand sides have magnitude at most `h`.
Reduction to lowest terms preserves the bounds.
-/


namespace Kintali.LinearProgramming

open StochasticGames

def minorBound (n h : ℕ) : ℕ := n.factorial * h ^ n

theorem minorBound_pos {h : ℕ} (n : ℕ) (positive : 0 < h) : 0 < minorBound n h :=
  Nat.mul_pos n.factorial_pos (Nat.pow_pos positive)

theorem power_size_le (a n : ℕ) : (a ^ n).size ≤ 1 + n * a.size := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    have h := BinarySize.size_mul_le (a ^ n) a
    omega

theorem minorBound_size (n h : ℕ) :
    (minorBound n h).size ≤ 1 + n * (n.size + h.size) := by
  have bound : minorBound n h ≤ (n * h) ^ n := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ n.factorial_le_pow
  exact ((Nat.size_le_size bound).trans (power_size_le _ _)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left n (BinarySize.size_mul_le n h)) _)

theorem determinant_natAbs_le {n h : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (entries : ∀ i j, |M i j| ≤ (h : ℤ)) : (determinant M).natAbs ≤ minorBound n h := by
  have bound := DeterminantGap.det_abs_le_of_entries M (h : ℤ) entries
  rw [determinant_eq]
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  simpa [minorBound] using bound

theorem divInt_parts_le (p d : ℤ) (hd : d ≠ 0) :
    (Rat.divInt p d).num.natAbs ≤ p.natAbs ∧ (Rat.divInt p d).den ≤ d.natAbs := by
  let q := Rat.divInt p d
  obtain ⟨c, hc, hd'⟩ := Rat.num_den_mk (q := q) hd rfl
  have hc0 : c ≠ 0 := by
    intro zero
    exact hd (by simpa [zero] using hd')
  have pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
  have num := congrArg Int.natAbs hc
  have den := congrArg Int.natAbs hd'
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at num den
  change q.num.natAbs ≤ _ ∧ q.den ≤ _
  exact ⟨num ▸ Nat.le_mul_of_pos_left _ pos, den ▸ Nat.le_mul_of_pos_left _ pos⟩

namespace System

variable {m n : ℕ} (P : System (Fin m) (Fin n))

/-- A bound on the signed magnitude of every stored integer. -/
def HeightAtMost (h : ℕ) : Prop :=
  (∀ i j, |P.coeff i j| ≤ (h : ℤ)) ∧ (∀ i, |P.rhs i| ≤ (h : ℤ))

theorem solve_coordinate_size {x : Fin n → ℚ} {h : ℕ}
    (hit : P.solve = some x) (height : P.HeightAtMost h) (j : Fin n) :
    (x j).num.natAbs.size ≤ 1 + n * (n.size + h.size) ∧
    (x j).den.size ≤ 1 + n * (n.size + h.size) := by
  obtain ⟨rows, _, accepted⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨nonzero, _, rfl⟩ := P.checkedBasis_spec accepted
  let M := P.basisMatrix rows
  let num := determinant (M.updateCol j (P.rhs ∘ rows))
  let den := determinant M
  have denBound : den.natAbs ≤ minorBound n h :=
    determinant_natAbs_le M (fun i k => height.1 (rows i) k)
  have numBound : num.natAbs ≤ minorBound n h := by
    apply determinant_natAbs_le
    intro i k
    rw [Matrix.updateCol_apply]
    split
    · exact height.2 (rows i)
    · exact height.1 (rows i) k
  have bounds := divInt_parts_le num den nonzero
  exact ⟨(Nat.size_le_size (bounds.1.trans numBound)).trans (minorBound_size ..),
    (Nat.size_le_size (bounds.2.trans denBound)).trans (minorBound_size ..)⟩

end System

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.Rounding
/-
# Recovering exact feasibility from a supplied approximate point

A pivot selects some nearly tight equations. Its integer matrix lifts their
slacks to a correction of the variables, with one integer denominator.
For a represented row, the residual after that correction times the pivot
denominator is an integer. The gap bound forces that integer to vanish.
Rows separated from zero stay feasible under the same correction.
-/


namespace Kintali.LinearProgramming

open scoped BigOperators

variable {m n k : ℕ}

namespace System

def slack (P : System (Fin m) (Fin n)) (x : Fin n → ℚ) (i : Fin m) : ℚ :=
  (P.rhs i : ℚ) - P.matrix.mulVec x i

theorem feasible_iff_slack (P : System (Fin m) (Fin n)) (x : Fin n → ℚ) :
    P.Feasible x ↔ ∀ i, 0 ≤ P.slack x i := by
  simp [Feasible, slack]

end System

/-- For a square minor this is the adjugate inserted at the pivot columns.
The rank-zero pivot uses the empty matrix and denominator one. -/
structure Pivot (m n k : ℕ) where
  rows : Fin k → Fin m
  lift : Matrix (Fin n) (Fin k) ℤ
  den : ℤ

namespace Pivot

variable (q : Pivot m n k) (P : System (Fin m) (Fin n))

def weights : Matrix (Fin m) (Fin k) ℤ := P.coeff * q.lift

def Represents (i : Fin m) : Prop :=
  ∀ j, q.den * P.coeff i j = (q.weights P * P.coeff.submatrix q.rows id) i j

def repair (x : Fin n → ℚ) : Fin n → ℚ :=
  x + (q.den : ℚ)⁻¹ •
    ((q.lift.map (Int.castRingHom ℚ)).mulVec (fun t => P.slack x (q.rows t)))

private theorem movement (x : Fin n → ℚ) (i : Fin m) :
    P.slack x i - P.slack (q.repair P x) i =
    ((q.weights P).map (Int.castRingHom ℚ)).mulVec (fun t => P.slack x (q.rows t)) i /
      (q.den : ℚ) := by
  rw [System.slack, System.slack, repair, Matrix.mulVec_add, Pi.add_apply,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
  change _ = ((P.coeff * q.lift).map (Int.castRingHom ℚ)).mulVec _ i / _
  rw [Matrix.map_mul]
  rw [show P.matrix = P.coeff.map (Int.castRingHom ℚ) from rfl]
  ring

private theorem weighted_row_value {i : Fin m} (represented : q.Represents P i) (x : Fin n → ℚ) :
    (q.den : ℚ) * P.matrix.mulVec x i =
      ((q.weights P).map (Int.castRingHom ℚ)).mulVec
        (fun t => P.matrix.mulVec x (q.rows t)) i := by
  let C := (q.weights P).map (Int.castRingHom ℚ)
  let T := (P.coeff.submatrix q.rows id).map (Int.castRingHom ℚ)
  have rows : (q.den : ℚ) • P.matrix i = (C * T) i := by
    funext j
    change (Int.castRingHom ℚ) q.den * (Int.castRingHom ℚ) (P.coeff i j) =
      ((q.weights P).map (Int.castRingHom ℚ) *
        (P.coeff.submatrix q.rows id).map (Int.castRingHom ℚ)) i j
    rw [← map_mul, ← RingHom.map_matrix_mul]
    exact congrArg _ (represented j)
  calc
    _ = ((q.den : ℚ) • P.matrix i) ⬝ᵥ x := (smul_dotProduct ..).symm
    _ = (C * T).mulVec x i := congrArg (· ⬝ᵥ x) rows
    _ = _ := congrFun (Matrix.mulVec_mulVec x C T).symm i

/-- The variables outside the pivot can have arbitrary rational denominators.
For a represented row they cancel from the residual. -/
theorem integral_residual {i : Fin m} (represented : q.Represents P i) (nonzero : q.den ≠ 0)
    (x : Fin n → ℚ) :
    ∃ z : ℤ, (q.den : ℚ) * P.slack (q.repair P x) i = (z : ℚ) := by
  let C := (q.weights P).map (Int.castRingHom ℚ)
  let b := P.rhs ∘ q.rows
  let u := fun t => P.matrix.mulVec x (q.rows t)
  have den : (q.den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr nonzero
  have changeRow := (eq_div_iff den).mp (q.movement P x i)
  have residuals : (fun t => P.slack x (q.rows t)) = (fun t => (b t : ℚ)) - u := rfl
  rw [residuals, Matrix.mulVec_sub, Pi.sub_apply] at changeRow
  have rowValue := q.weighted_row_value P represented x
  refine ⟨q.den * P.rhs i - (q.weights P).mulVec b i, ?_⟩
  have intValue := (Int.castRingHom ℚ).map_mulVec (q.weights P) b i
  rw [Int.cast_sub, Int.cast_mul]
  change (((q.weights P).mulVec b i : ℤ) : ℚ) = C.mulVec (fun t => (b t : ℚ)) i at intValue
  rw [intValue]
  unfold System.slack at changeRow ⊢
  dsimp only [u, b, Function.comp_apply] at changeRow
  change _ = (q.den : ℚ) * (P.rhs i : ℚ) - C.mulVec (fun t => (P.rhs (q.rows t) : ℚ)) i
  change (q.den : ℚ) * _ = C.mulVec _ i at rowValue
  change (_ - _) * _ = C.mulVec _ i - C.mulVec _ i at changeRow
  linarith only [changeRow, rowValue]

private theorem abs_dot_le {s : ℕ} (a v : Fin s → ℚ) {H E : ℚ} (hn : 0 ≤ H)
    (ha : ∀ j, |a j| ≤ H) (hv : ∀ j, |v j| ≤ E) :
    |a ⬝ᵥ v| ≤ (s : ℚ) * H * E := by
  calc
    _ ≤ ∑ j, |a j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin s, H * E := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (ha j) (hv j) (abs_nonneg _) hn
    _ = _ := by simp [mul_assoc]

theorem movement_bound (x : Fin n → ℚ) (i : Fin m) {h g : ℕ} {a : ℚ}
    (nonzero : q.den ≠ 0) (coeff : ∀ r j, |P.coeff r j| ≤ (h : ℤ))
    (liftBound : ∀ j t, |q.lift j t| ≤ (g : ℤ)) (near : ∀ t, |P.slack x (q.rows t)| ≤ a) :
    |P.slack x i - P.slack (q.repair P x) i| ≤ ((k * n * h * g : ℕ) : ℚ) * a := by
  let C := (q.weights P).map (Int.castRingHom ℚ)
  have weight (t : Fin k) : |C i t| ≤ (n : ℚ) * h * g := by
    change |(P.coeff * q.lift).map (Int.castRingHom ℚ) i t| ≤ _
    rw [Matrix.map_mul]
    exact abs_dot_le _ _ (by positivity)
      (fun j => by change |((P.coeff i j : ℤ) : ℚ)| ≤ _; exact_mod_cast coeff i j)
      (fun j => by change |((q.lift j t : ℤ) : ℚ)| ≤ _; exact_mod_cast liftBound j t)
  have total := abs_dot_le (C i) _ (by positivity) weight near
  have one : (1 : ℚ) ≤ |(q.den : ℚ)| := by exact_mod_cast Int.one_le_abs nonzero
  rw [q.movement, abs_div]
  refine (div_le_self (abs_nonneg _) one).trans ?_
  change |C i ⬝ᵥ (fun j => P.slack x (q.rows j))| ≤ ((k * n * h * g : ℕ) : ℚ) * a
  push_cast
  simpa only [mul_assoc] using total

/-- At the chosen slack gap, the projected point satisfies every inequality. -/
theorem repair_feasible (x : Fin n → ℚ) {h g : ℕ} {a : ℚ}
    (nonzero : q.den ≠ 0) (coeff : ∀ r j, |P.coeff r j| ≤ (h : ℤ))
    (liftBound : ∀ j t, |q.lift j t| ≤ (g : ℤ)) (denBound : |q.den| ≤ (g : ℤ))
    (near : ∀ t, |P.slack x (q.rows t)| ≤ a)
    (cover : ∀ i, |P.slack x i| ≤ a → q.Represents P i)
    (separated : ∀ i, |P.slack x i| ≤ a ∨ ((k * n * h * g : ℕ) : ℚ) * a ≤ P.slack x i)
    (tiny : (g : ℚ) * (a + ((k * n * h * g : ℕ) : ℚ) * a) < 1) :
    P.Feasible (q.repair P x) := by
  rw [System.feasible_iff_slack]
  intro i
  let s := P.slack x i
  let t := P.slack (q.repair P x) i
  let L : ℚ := (k * n * h * g : ℕ)
  have changeRow : |s - t| ≤ L * a := q.movement_bound P x i nonzero coeff liftBound near
  rcases separated i with close | far
  · obtain ⟨z, hz⟩ := q.integral_residual P (cover i close) nonzero x
    have ht : |t| ≤ a + L * a := by
      have triangle := abs_add_le s (t - s)
      rw [show s + (t - s) = t by ring, abs_sub_comm t s] at triangle
      exact triangle.trans (add_le_add close changeRow)
    have hd : |(q.den : ℚ)| ≤ (g : ℚ) := by exact_mod_cast denBound
    have hzlt : |(z : ℚ)| < 1 := by
      rw [← hz, abs_mul]
      exact (mul_le_mul hd ht (abs_nonneg _) (by positivity)).trans_lt tiny
    have z0 : z = 0 := by
      by_contra nz
      have ge : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs nz
      linarith
    rw [z0, Int.cast_zero] at hz
    exact le_of_eq ((mul_eq_zero.mp hz).resolve_left (Int.cast_ne_zero.mpr nonzero)).symm
  · exact sub_nonpos.mp (by linarith only [le_abs_self (s - t), changeRow, far] : 0 - t ≤ 0)

end Pivot

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.SlackWindow
/- # Selecting an empty interval among the row slacks

There are `m+1` disjoint intervals and `m` rows. The selection scans their
endpoints and handles ties using an open lower and a closed upper endpoint.
The inverse starting precision has polynomial binary length.
-/


namespace Kintali.LinearProgramming

namespace SlackWindow

variable {m n k h : ℕ}

def lower (e K : ℚ) (l : ℕ) : ℚ := e * K ^ l

def Empty (s : Fin m → ℚ) (e K : ℚ) (l : Fin (m + 1)) : Prop :=
  ∀ i, ¬(lower e K l < s i ∧ s i ≤ lower e K (l + 1))

instance (s : Fin m → ℚ) (e K : ℚ) (l : Fin (m + 1)) : Decidable (Empty s e K l) :=
  inferInstanceAs (Decidable (∀ i, ¬(lower e K l < s i ∧ s i ≤ lower e K (l + 1))))

theorem exists_empty (s : Fin m → ℚ) {e K : ℚ} (epos : 0 ≤ e) (Klarge : 1 ≤ K) :
    ∃ l, Empty s e K l := by
  classical
  by_contra! busy
  have occupied (l : Fin (m + 1)) : ∃ i, lower e K l < s i ∧ s i ≤ lower e K (l + 1) := by
    by_contra none
    exact busy l (fun i pair => none ⟨i, pair⟩)
  choose i hi using occupied
  have ordered {a b : Fin (m + 1)} (ab : a < b) : i a ≠ i b := by
    intro eq
    have mono : lower e K (a + 1) ≤ lower e K b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Klarge (show a.val + 1 ≤ b.val from ab)) epos
    have left := (hi b).1
    rw [← eq] at left
    exact (not_lt_of_ge ((hi a).2.trans mono)) left
  have inj : Function.Injective i := by
    intro a b eq
    rcases lt_trichotomy a b with h | h | h
    · exact (ordered h eq).elim
    · exact h
    · exact (ordered h eq.symm).elim
  have more := Fintype.card_le_of_injective i inj
  simp at more

def select (s : Fin m → ℚ) (e K : ℚ) : Fin (m + 1) :=
  ((List.finRange (m + 1)).find? fun l => decide (Empty s e K l)).getD 0

theorem select_empty (s : Fin m → ℚ) {e K : ℚ} (epos : 0 ≤ e) (Klarge : 1 ≤ K) :
    Empty s e K (select s e K) := by
  obtain ⟨l, hl⟩ := exists_empty s epos Klarge
  unfold select
  cases opt : (List.finRange (m + 1)).find? (fun l => decide (Empty s e K l)) with
  | none =>
    have hn := List.find?_eq_none.mp opt l (List.mem_finRange _)
    simp [hl] at hn
  | some w =>
    have good : decide (Empty s e K w) = true := List.find?_some (p := fun l => decide (Empty s e K l)) opt
    exact of_decide_eq_true good

/-- A uniform cofactor bound, valid for all pivot sizes up to `n`. -/
def height (n h : ℕ) : ℕ := minorBound (n + 1) h

def amplification (n h : ℕ) : ℕ := n * n * h * height n h

def radix (n h : ℕ) : ℕ := amplification n h + 2

def divisor (m n h : ℕ) : ℕ := height n h * radix n h ^ (m + 1)

def precision (m n h : ℕ) : ℚ := 1 / (divisor m n h : ℚ)

theorem divisor_pos (m n : ℕ) {h : ℕ} (positive : 0 < h) : 0 < divisor m n h :=
  Nat.mul_pos (minorBound_pos _ positive) (Nat.pow_pos (by simp [radix]))

theorem precision_pos (m n : ℕ) {h : ℕ} (positive : 0 < h) : 0 < precision m n h := by
  exact one_div_pos.mpr (by exact_mod_cast divisor_pos m n positive)

theorem separated (s : Fin m → ℚ) {e K : ℚ} (epos : 0 ≤ e) (Klarge : 1 ≤ K)
    (near : ∀ i, -e ≤ s i) (l : Fin (m + 1)) (empty : Empty s e K l) (i : Fin m) :
    |s i| ≤ lower e K l ∨ K * lower e K l < s i := by
  have grow : e ≤ lower e K l := by
    simpa [lower] using mul_le_mul_of_nonneg_left (one_le_pow₀ Klarge (n := (l : ℕ))) epos
  by_cases small : s i ≤ lower e K l
  · exact Or.inl (abs_le.mpr ⟨(neg_le_neg grow).trans (near i), small⟩)
  · right
    have out : lower e K (l + 1) < s i := lt_of_not_ge (fun le => empty i ⟨lt_of_not_ge small, le⟩)
    simpa [lower, pow_succ, mul_assoc, mul_left_comm, mul_comm] using out

theorem tiny (m n : ℕ) {h : ℕ} (positive : 0 < h) (l : Fin (m + 1)) :
    (height n h : ℚ) *
      (lower (precision m n h) (radix n h) l +
        (amplification n h : ℚ) * lower (precision m n h) (radix n h) l) < 1 := by
  let H : ℚ := height n h
  let K : ℚ := radix n h
  let e := precision m n h
  have Hp : 0 < H := by
    change (0 : ℚ) < (minorBound (n + 1) h : ℚ)
    exact_mod_cast minorBound_pos (n + 1) positive
  have Klarge : 1 ≤ K := by
    change (1 : ℚ) ≤ ((amplification n h + 2 : ℕ) : ℚ)
    exact_mod_cast (show 1 ≤ amplification n h + 2 by omega)
  have Kp : 0 < K := by linarith
  have ep : 0 < e := precision_pos m n positive
  have gap : 1 + (amplification n h : ℚ) < K := by dsimp [K, radix]; push_cast; linarith
  have geometric : (K ^ (l : ℕ)) ≤ K ^ m := pow_le_pow_right₀ Klarge (by omega)
  have last : H * K * (e * K ^ m) = 1 := by
    dsimp [e, precision, divisor, H, K]
    push_cast
    rw [pow_succ]
    field_simp [ne_of_gt (show (0 : ℚ) < height n h from Hp),
      ne_of_gt (show (0 : ℚ) < radix n h from Kp)]
  change H * (e * K ^ (l : ℕ) + (amplification n h : ℚ) * (e * K ^ (l : ℕ))) < 1
  calc
    _ = H * (1 + (amplification n h : ℚ)) * (e * K ^ (l : ℕ)) := by ring
    _ < H * K * (e * K ^ (l : ℕ)) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left gap Hp) (mul_pos ep (pow_pos Kp _))
    _ ≤ H * K * (e * K ^ m) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left geometric ep.le) (mul_nonneg Hp.le Kp.le)
    _ = 1 := last

theorem divisor_size (m n h : ℕ) :
    (divisor m n h).size ≤ (height n h).size + (1 + (m + 1) * (radix n h).size) :=
  (StochasticGames.BinarySize.size_mul_le _ _).trans
    (Nat.add_le_add_left (power_size_le _ _) _)

end SlackWindow

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.BorderMinor
/- # Bordered minors and pivot selection

Extending a nonsingular pivot with one more row and one more column tests the
corresponding residual coefficient. A Cramer identity computes the bordered
determinant, including when the starting minor has dimension zero.
-/


namespace Kintali.LinearProgramming

open scoped BigOperators

namespace Border

variable {k : ℕ}

def matrix (w : ℤ) (v u : Fin k → ℤ) (M : Matrix (Fin k) (Fin k) ℤ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  .of (Fin.cons (Fin.cons w v) (fun i => Fin.cons (u i) (M i)))

private theorem updateCol_mulVec (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (z : Fin (k + 1) → ℤ) :
    (B.updateCol 0 (B.mulVec z)).det = B.det * z 0 := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

private theorem single_column (w : ℤ) (v u : Fin k → ℤ) (M : Matrix (Fin k) (Fin k) ℤ)
    (r : ℤ) :
    ((matrix w v u M).updateCol 0 (Fin.cons r 0)).det = r * M.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [matrix, Matrix.submatrix]
  exact Or.inl rfl

/-- The Schur complement numerator of the integer pivot. -/
theorem det_matrix (w : ℤ) (v u : Fin k → ℤ) (M : Matrix (Fin k) (Fin k) ℤ)
    (nonzero : M.det ≠ 0) :
    (matrix w v u M).det = w * M.det - v ⬝ᵥ (M.adjugate.mulVec u) := by
  let B := matrix w v u M
  let z : Fin (k + 1) → ℤ := Fin.cons M.det (-(M.adjugate.mulVec u))
  let r := w * M.det - v ⬝ᵥ (M.adjugate.mulVec u)
  have image : B.mulVec z = Fin.cons r 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (∑ l, (Fin.cons w v : Fin (k + 1) → ℤ) l * z l) = r
      rw [Fin.sum_univ_succ]
      simp [z, r, dotProduct, sub_eq_add_neg]
    · have annihilate (j : Fin k) : M.mulVec (M.adjugate.mulVec u) j = M.det * u j := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl
      change (∑ l, (Fin.cons (u j) (M j) : Fin (k + 1) → ℤ) l * z l) = 0
      rw [Fin.sum_univ_succ]
      simp only [z, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      change u j * M.det + -M.mulVec (M.adjugate.mulVec u) j = _
      rw [annihilate, mul_comm]
      ring
  have identity := updateCol_mulVec B z
  rw [image, single_column] at identity
  exact mul_right_cancel₀ nonzero identity.symm

end Border

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.PivotSelection
/-
# Constructing a pivot by single-row, single-column extensions

Start with the empty nonsingular minor. Test each selected row together with
each column for a nonsingular border. Every successful extension increases
the rank. At termination the bordered determinant identity shows that all
selected rows are represented by the lifted adjugate.
-/


namespace Kintali.LinearProgramming

open scoped BigOperators

variable {m n : ℕ}

structure Minor (m n : ℕ) where
  rank : ℕ
  rows : Fin rank → Fin m
  cols : Fin rank → Fin n

namespace Minor

def empty (m n : ℕ) : Minor m n := ⟨0, Fin.elim0, Fin.elim0⟩

def matrix (s : Minor m n) (P : System (Fin m) (Fin n)) :
    Matrix (Fin s.rank) (Fin s.rank) ℤ := P.coeff.submatrix s.rows s.cols

def extend (s : Minor m n) (i : Fin m) (j : Fin n) : Minor m n :=
  ⟨s.rank + 1, Fin.cons i s.rows, Fin.cons j s.cols⟩

theorem rank_le (s : Minor m n) (P : System (Fin m) (Fin n)) (reg : (s.matrix P).det ≠ 0) :
    s.rank ≤ n := by
  have inject : Function.Injective s.cols := by
    intro a b eq
    by_contra ne
    exact reg (Matrix.det_zero_of_column_eq ne (fun t => congrArg (P.coeff (s.rows t)) eq))
  simpa using Fintype.card_le_of_injective s.cols inject

def pairs (m n : ℕ) : List (Fin m × Fin n) := (List.finRange m).product (List.finRange n)

theorem pair_mem (p : Fin m × Fin n) : p ∈ pairs m n := by
  obtain ⟨i,j⟩ := p
  simp [pairs]

theorem pairs_length (m n : ℕ) : (pairs m n).length = m * n :=
  (List.length_product (List.finRange m) (List.finRange n)).trans (by simp)

def next? (s : Minor m n) (P : System (Fin m) (Fin n)) (active : Fin m → Bool) :
    Option (Fin m × Fin n) :=
  (pairs m n).find? fun p =>
    active p.1 && decide (determinant ((s.extend p.1 p.2).matrix P) ≠ 0)

theorem next_spec {s : Minor m n} {P : System (Fin m) (Fin n)} {active : Fin m → Bool}
    {p : Fin m × Fin n} (found : s.next? P active = some p) :
    active p.1 = true ∧ ((s.extend p.1 p.2).matrix P).det ≠ 0 := by
  have check := List.find?_some (p := fun t : Fin m × Fin n =>
    active t.1 && decide (determinant ((s.extend t.1 t.2).matrix P) ≠ 0)) found
  simpa using check

def Maximal (s : Minor m n) (P : System (Fin m) (Fin n)) (active : Fin m → Bool) : Prop :=
  ∀ i, active i = true → ∀ j, ((s.extend i j).matrix P).det = 0

theorem no_next {s : Minor m n} {P : System (Fin m) (Fin n)} {active : Fin m → Bool}
    (noneLeft : s.next? P active = none) : s.Maximal P active := by
  intro i inSet j
  have rejected := List.find?_eq_none.mp noneLeft (i,j) (pair_mem _)
  simpa [inSet] using rejected

def grow (P : System (Fin m) (Fin n)) (active : Fin m → Bool) :
    ℕ → Minor m n → Minor m n
  | 0, s => s
  | t + 1, s => match s.next? P active with
    | none => s
    | some (i,j) => grow P active t (s.extend i j)

private theorem grow_spec (P : System (Fin m) (Fin n)) (active : Fin m → Bool)
    (fuel : ℕ) (s : Minor m n) (regular : (s.matrix P).det ≠ 0)
    (selected : ∀ t, active (s.rows t) = true) (enough : n ≤ s.rank + fuel) :
    let r := grow P active fuel s
    (r.matrix P).det ≠ 0 ∧ (∀ t, active (r.rows t) = true) ∧ r.Maximal P active := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨regular, selected, fun i _ j => ?_⟩
    by_contra nz
    have count := (s.extend i j).rank_le P nz
    change s.rank + 1 ≤ n at count
    omega
  | succ t ih =>
    rw [grow]
    cases found : s.next? P active with
    | none => exact ⟨regular, selected, no_next found⟩
    | some p =>
      obtain ⟨i,j⟩ := p
      obtain ⟨on, nz⟩ := next_spec found
      exact ih _ nz (fun k => Fin.cases on (fun l => selected l) k)
        (show n ≤ s.rank + 1 + t by omega)

def choose (P : System (Fin m) (Fin n)) (active : Fin m → Bool) : Minor m n :=
  grow P active n (empty m n)

theorem choose_spec (P : System (Fin m) (Fin n)) (active : Fin m → Bool) :
    let s := choose P active
    (s.matrix P).det ≠ 0 ∧ (∀ t, active (s.rows t) = true) ∧ s.Maximal P active :=
  grow_spec P active n _ (by simp [empty, matrix]) (fun t => t.elim0) (by simp [empty])

def selector (s : Minor m n) : Matrix (Fin n) (Fin s.rank) ℤ :=
  .of fun j t => if s.cols t = j then 1 else 0

theorem mul_selector (s : Minor m n) (P : System (Fin m) (Fin n)) :
    P.coeff * s.selector = P.coeff.submatrix id s.cols := by
  ext i t
  simp [Matrix.mul_apply, selector, mul_ite]

def adjugate {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  .of fun i j => determinant (M.updateRow j (Pi.single i 1))

@[simp] theorem adjugate_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : adjugate M = M.adjugate := by
  ext i j
  simp [adjugate, Matrix.adjugate_apply]

def pivot (s : Minor m n) (P : System (Fin m) (Fin n)) : Pivot m n s.rank where
  rows := s.rows
  lift := s.selector * adjugate (s.matrix P)
  den := determinant (s.matrix P)

theorem represented (s : Minor m n) (P : System (Fin m) (Fin n)) (active : Fin m → Bool)
    (regular : (s.matrix P).det ≠ 0) (terminal : s.Maximal P active) {i : Fin m}
    (inSet : active i = true) : (s.pivot P).Represents P i := by
  intro j
  let M := s.matrix P
  let v := fun t => P.coeff i (s.cols t)
  let u := fun t => P.coeff (s.rows t) j
  have block : (s.extend i j).matrix P = Border.matrix (P.coeff i j) v u M := by
    ext a b
    exact Fin.cases (Fin.cases rfl (fun _ => rfl) b)
      (fun _ => Fin.cases rfl (fun _ => rfl) b) a
  have identity : P.coeff i j * M.det - v ⬝ᵥ M.adjugate.mulVec u = 0 :=
    (Border.det_matrix (P.coeff i j) v u M regular).symm.trans
      ((congrArg Matrix.det block).symm.trans (terminal i inSet j))
  have weights : (s.pivot P).weights P = P.coeff.submatrix id s.cols * M.adjugate := by
    change P.coeff * (s.selector * adjugate M) = _
    rw [← Matrix.mul_assoc, s.mul_selector P, adjugate_eq]
  rw [weights, Matrix.mul_assoc]
  change determinant M * P.coeff i j =
    v ⬝ᵥ (fun t => (M.adjugate * P.coeff.submatrix s.rows id) t j)
  change determinant M * P.coeff i j = v ⬝ᵥ (M.adjugate.mulVec u)
  rw [determinant_eq, mul_comm]
  exact sub_eq_zero.mp identity

private theorem minorBound_le {a b h : ℕ} (le : a ≤ b) (hp : 0 < h) :
    minorBound a h ≤ minorBound b h :=
  Nat.mul_le_mul (Nat.factorial_le le) (Nat.pow_le_pow_right hp le)

theorem pivot_bounds (s : Minor m n) (P : System (Fin m) (Fin n)) {h : ℕ} (hp : 0 < h)
    (coeff : ∀ i j, |P.coeff i j| ≤ (h : ℤ)) (regular : (s.matrix P).det ≠ 0) :
    |(s.pivot P).den| ≤ (SlackWindow.height n h : ℤ) ∧
    ∀ j t, |(s.pivot P).lift j t| ≤ (SlackWindow.height n h : ℤ) := by
  let M := s.matrix P
  let d := s.rank
  have dn : d ≤ n := s.rank_le P regular
  have dh := minorBound_le (Nat.le_succ_of_le dn) hp
  have B (N : Matrix (Fin d) (Fin d) ℤ) (entries : ∀ i j, |N i j| ≤ (h : ℤ)) :
      |determinant N| ≤ (minorBound d h : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast determinant_natAbs_le _ entries
  refine ⟨(B M (fun i j => coeff _ _)).trans (by exact_mod_cast dh), ?_⟩
  have one : (1 : ℤ) ≤ h := by exact_mod_cast hp
  have adj (t l : Fin d) : |adjugate M t l| ≤ (minorBound d h : ℤ) := by
    apply B
    intro i j
    by_cases il : l = i
    · subst i
      by_cases tj : t = j <;> simp [Matrix.updateRow_apply, tj, one]
    · simpa [M, matrix, Matrix.updateRow_apply, il, Ne.symm il] using coeff (s.rows i) (s.cols j)
  intro j t
  have big : d * minorBound d h ≤ SlackWindow.height n h := by
    calc
      _ ≤ (n + 1) * minorBound n h :=
        Nat.mul_le_mul (Nat.le_succ_of_le dn) (minorBound_le dn hp)
      _ ≤ (n + 1) * minorBound n h * h := Nat.le_mul_of_pos_right _ hp
      _ = _ := by simp [SlackWindow.height, minorBound, Nat.factorial_succ, pow_succ, Nat.mul_assoc]
  change |∑ l, s.selector j l * adjugate M l t| ≤ _
  calc
    _ ≤ ∑ l, |s.selector j l * adjugate M l t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, (minorBound d h : ℤ) := Finset.sum_le_sum fun l _ => by
      by_cases hit : s.cols l = j
      · simpa [selector, hit] using adj l t
      · simp [selector, hit]
    _ = ((d * minorBound d h : ℕ) : ℤ) := by simp
    _ ≤ _ := by exact_mod_cast big

end Minor

end Kintali.LinearProgramming

-- Kintali.LinearProgramming.Recovery
/-
# Exact recovery of a supplied near-feasible point

`System.recover_feasible` is the external theorem. Its hypotheses are an
integer coefficient bound and an explicit residual bound at the supplied
rational point. The procedure searches slack intervals and bordered
minors, with no call to an LP solver.
-/


namespace Kintali.LinearProgramming.System

open SlackWindow

variable {m n : ℕ} (P : System (Fin m) (Fin n))

def cutoff (h : ℕ) (x : Fin n → ℚ) : ℚ :=
  let e := precision m n h
  let K : ℚ := radix n h
  lower e K (select (P.slack x) e K)

def nearlyTight (h : ℕ) (x : Fin n → ℚ) (i : Fin m) : Bool :=
  decide (|P.slack x i| ≤ P.cutoff h x)

def recover (h : ℕ) (x : Fin n → ℚ) : Fin n → ℚ :=
  ((Minor.choose P (P.nearlyTight h x)).pivot P).repair P x

theorem recover_feasible (h : ℕ) (x : Fin n → ℚ) (positive : 0 < h)
    (coeff : ∀ i j, |P.coeff i j| ≤ (h : ℤ))
    (approximate : ∀ i, -(precision m n h) ≤ P.slack x i) :
    P.Feasible (P.recover h x) := by
  let e := precision m n h
  let K : ℚ := radix n h
  let l := select (P.slack x) e K
  let a := lower e K l
  let g := height n h
  let s := Minor.choose P (P.nearlyTight h x)
  have ep : 0 < e := precision_pos m n positive
  have Kbig : 1 ≤ K := by
    change (1 : ℚ) ≤ ((amplification n h + 2 : ℕ) : ℚ)
    exact_mod_cast (show 1 ≤ amplification n h + 2 by omega)
  have an : 0 ≤ a := mul_nonneg ep.le (pow_nonneg (by linarith : 0 ≤ K) _)
  obtain ⟨reg, active, terminal⟩ := Minor.choose_spec P (P.nearlyTight h x)
  have regS : (s.matrix P).det ≠ 0 := reg
  obtain ⟨dBound, liftBound⟩ := s.pivot_bounds P positive coeff regS
  have count := s.rank_le P regS
  have le : s.rank * n * h * g ≤ amplification n h :=
    Nat.mul_le_mul_right g (Nat.mul_le_mul_right h (Nat.mul_le_mul_right n count))
  have ratio : ((s.rank * n * h * g : ℕ) : ℚ) ≤ (amplification n h : ℚ) := by exact_mod_cast le
  have enlarged : ((s.rank * n * h * g : ℕ) : ℚ) * a ≤ (amplification n h : ℚ) * a :=
    mul_le_mul_of_nonneg_right ratio an
  apply (s.pivot P).repair_feasible P x (h := h) (g := g) (a := a)
  · simpa [Minor.pivot] using regS
  · exact coeff
  · exact liftBound
  · exact dBound
  · intro t
    exact of_decide_eq_true (active t)
  · intro i close
    exact s.represented P _ regS terminal (i := i) (decide_eq_true close)
  · intro i
    rcases separated (P.slack x) ep.le Kbig approximate l
      (select_empty _ ep.le Kbig) i with close | far
    · exact Or.inl close
    · have Kge : (amplification n h : ℚ) ≤ K := by
        change (amplification n h : ℚ) ≤ ((amplification n h + 2 : ℕ) : ℚ)
        exact_mod_cast (show amplification n h ≤ amplification n h + 2 by omega)
      exact Or.inr (enlarged.trans ((mul_le_mul_of_nonneg_right Kge an).trans far.le))
  · exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl a) enlarged) (by positivity : (0 : ℚ) ≤ g)).trans_lt
      (tiny m n positive l)

/-- A rowwise residual bound for the original rational input. Each tolerance
is divided by the positive multiplier actually used to clear its row. -/
theorem recover_rational_feasible (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (h : ℕ) (x : Fin n → ℚ) (positive : 0 < h)
    (coeff : ∀ i j, |(ofRational A b).coeff i j| ≤ (h : ℤ))
    (approximate : ∀ i, A.mulVec x i ≤ b i + precision m n h / rowScale (A i) (b i)) :
    StochasticGames.BoundedLinearProgram.Feasible A b ((ofRational A b).recover h x) := by
  apply (feasible_ofRational_iff ..).mp
  apply recover_feasible _ _ x positive coeff
  intro i
  rw [slack, ofRational_mulVec, ofRational_rhs]
  let D : ℚ := rowScale (A i) (b i)
  have pos : 0 < D := by
    change (0 : ℚ) < (rowScale (A i) (b i) : ℚ)
    exact_mod_cast rowScale_pos (A i) (b i)
  have inequality : A.mulVec x i - b i ≤ precision m n h / D := by linarith [approximate i]
  have multiplied := (le_div_iff₀ pos).mp inequality
  change _ ≤ D * _ - D * _
  linarith only [multiplied]

end Kintali.LinearProgramming.System

/- A bounded witness for any feasible integer inequality system. Homogenize
inside a unit cube, apply the Collins companion's uniform positive margin
theorem to its extra coordinate, and divide by that coordinate. -/
namespace LPRounding
open StochasticGames.LinearFeasibilityGap
open StochasticGames.BoundedLinearProgram
open BigOperators
variable {m n : ℕ}
abbrev Aug (n : ℕ) := Option (Fin n)
abbrev Rows (m n : ℕ) := Fin m ⊕ (Aug n × Bool)
def chart (a : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Matrix (Rows m n) (Aug n) ℤ
  | .inl i, none => -b i
  | .inl i, some j => a i j
  | .inr (k,s), j => if j=k then (if s then 1 else -1) else 0
def rhs : Rows m n → ℤ | .inl _ => 0 | .inr _ => 1
def lim (n h : ℕ) := (n+1).factorial * h^(n+1)
def valid (a : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (x : Fin n → ℚ) :=
  ∀ i, (∑ j, (a i j:ℚ)*x j) ≤ (b i:ℚ)
private theorem chart_spec (a : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (w : Aug n → ℚ) :
    Feasible (rationalMatrix (chart a b)) (rationalRhs rhs 1) w ↔
      (∀ i, (∑ j, (a i j:ℚ)*w (some j)) ≤ (b i:ℚ)*w none) ∧ ∀ k, |w k|≤1 := by
  have realRow (i : Fin m) : (rationalMatrix (chart a b)).mulVec w (.inl i) =
      -(b i:ℚ)*w none + ∑ j, (a i j:ℚ)*w (some j) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_option,rationalMatrix,chart]
  have boxRow (k : Aug n) (s : Bool) : (rationalMatrix (chart a b)).mulVec w (.inr (k,s)) =
      if s then w k else -w k := by
    change (∑ j, (((if j=k then (if s then 1 else -1) else 0 : ℤ):ℚ)*w j)) = _
    cases s <;> simp [ite_mul]
  constructor
  · intro h
    refine ⟨fun i => ?_,fun k => ?_⟩
    · have e := h (.inl i)
      rw [realRow] at e
      simp [rationalRhs,rhs] at e
      linarith
    · have lo := h (.inr (k,false)); have hi := h (.inr (k,true))
      rw [boxRow] at lo hi
      simp [rationalRhs,rhs] at lo hi
      exact abs_le.mpr ⟨by linarith,hi⟩
  · rintro ⟨h,box⟩ (i|⟨k,s⟩)
    · rw [realRow]
      simp only [rationalRhs,rhs,Int.cast_zero,zero_div]
      linarith [h i]
    · rw [boxRow]
      have := abs_le.mp (box k)
      cases s <;> simp [rationalRhs,rhs] <;> linarith

theorem small_witness (a : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (h : ℕ)
    (hp : 0<h) (ca : ∀ i j, |a i j| ≤ (h:ℤ)) (cb : ∀ i, |b i|≤(h:ℤ))
    {x : Fin n → ℚ} (feas : valid a b x) :
    ∃ y, valid a b y ∧ ∀ j, |y j| ≤ (lim n h:ℚ) := by
  let s : ℚ := 1 + ∑ j, |x j|
  have one : 1 ≤ s := by dsimp [s]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have spos : 0<s := zero_lt_one.trans_le one
  let w : Aug n → ℚ := fun j => j.elim (1/s) (fun k => x k/s)
  have feasible : Feasible (rationalMatrix (chart a b)) (rationalRhs rhs 1) w := by
    apply (chart_spec ..).mpr
    refine ⟨fun i => ?_,?_⟩
    · change (∑ j, (a i j:ℚ)*(x j/s)) ≤ (b i:ℚ)*(1/s)
      simp only [←mul_div_assoc,←Finset.sum_div,mul_one]
      exact div_le_div_of_nonneg_right (feas i) spos.le
    · intro k
      cases k with
      | none => change |1/s|≤1; rw [abs_of_pos (one_div_pos.mpr spos),div_le_iff₀ spos,one_mul]; exact one
      | some k =>
        change |x k/s| ≤ 1
        rw [abs_div,abs_of_pos spos,div_le_iff₀ spos,one_mul]
        have e := Finset.single_le_sum (s:=Finset.univ) (fun j _ => abs_nonneg (x j)) (Finset.mem_univ k)
        dsimp [s]; linarith
  have entries (r : Rows m n) (k : Aug n) : |chart a b r k| ≤ (h:ℤ) := by
    rcases r with i|⟨j,s'⟩
    · cases k with
      | none => simpa [chart] using cb i
      | some k => exact ca i k
    · cases s' <;> by_cases same : k=j <;> simp [chart,same] <;> omega
  have bounded : Bounded (rationalMatrix (chart a b)) (rationalRhs rhs 1) :=
    ⟨1,fun z ok => ((chart_spec ..).mp ok).2⟩
  obtain ⟨z,hz,gap⟩ := exists_uniform_margin (chart a b) rhs 1 (h:ℤ) zero_lt_one
    (by exact_mod_cast hp) entries bounded none feasible (one_div_pos.mpr spos)
  obtain ⟨rows,box⟩ := (chart_spec ..).mp hz
  have gap' : 1/(lim n h:ℚ) ≤ z none := by
    simpa [determinantBound,lim] using gap
  have Bpos : (0:ℚ) < lim n h := by exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hp)
  have positive := (one_div_pos.mpr Bpos).trans_le gap'
  refine ⟨fun j => z (some j)/z none,fun i => ?_,fun j => ?_⟩
  · simp only [←mul_div_assoc,←Finset.sum_div,div_le_iff₀ positive]
    exact rows i
  · rw [abs_div,abs_of_pos positive,div_le_iff₀ positive,mul_comm]
    exact (box _).trans ((div_le_iff₀ Bpos).mp gap')
end LPRounding

/- Denominator clearing and the board's forward perturbation map, including
polynomial clocks on malformed typed inputs. The dimension controlling an
iteration is taken from an explicit row. -/
namespace LPRounding
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP idsP lenP)
open Kintali.LinearProgramming
abbrev Row := List ℚ × ℚ
abbrev Input := ℕ × List Row
abbrev IRow := List ℤ × ℤ
def mult (r : Row) := r.2.den * CapacityCost.denList r.1
def clear (r : Row) : IRow :=
  (r.1.map (System.scaleEntry (mult r)),System.scaleEntry (mult r) r.2)
def rows (z : Input) := z.2.map clear
def dimList (z : Input) := (z.2[0]?.getD ([],0)).1
def dimension (z : Input) := (dimList z).length
def factor (a : ℤ) := a.natAbs+1
def rowHeight (r : IRow) := factor r.2 * (r.1.map factor).prod
def height (z : Input) := ((rows z).map rowHeight).prod
def epsilon (z : Input) := SlackWindow.precision z.2.length (dimension z) (height z)
def delta (z : Input) := epsilon z / ((dimension z * height z + 1 : ℕ):ℚ)
def radius (z : Input) : ℚ := (lim (dimension z) (height z) : ℚ) + 1
def shift (e : ℚ) (r : IRow) : Row := (r.1.map (fun v : ℤ => (v:ℚ)),(r.2:ℚ)+e)
def perturb (z : Input) := ((dimension z,(rows z).map (shift (epsilon z))),delta z,radius z)

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem times {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x*b x) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_mulNat
theorem plus {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x+b x) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_addNat
theorem clearP : IsPolyTime clear := by
  have d : IsPolyTime mult := times (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) (isPolyTime_comp isPolyTime_fst CapacityCost.denList_poly)
  have scaleP {A : Type} [BitstringEncoding A] {a : A → ℕ} {b : A → ℚ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime (fun x => System.scaleEntry (a x) (b x)) := by
    have q := isPolyTime_comp (isPolyTime_pair ha (isPolyTime_comp hb isPolyTime_ratDen)) isPolyTime_divNat
    exact isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hb isPolyTime_ratNum)
      (isPolyTime_comp q isPolyTime_natToInt)) isPolyTime_mulInt
  exact isPolyTime_pair (isPolyTime_mapCtx isPolyTime_fst (scaleP (BudgetPadding.left d) isPolyTime_snd))
    (scaleP d isPolyTime_snd)
theorem rowsP : IsPolyTime rows := isPolyTime_comp (g:=List.map clear) isPolyTime_snd (isPolyTime_map clearP)
theorem dimListP : IsPolyTime dimList := fstP (getP (([],0):Row) isPolyTime_snd (isPolyTime_const 0))
theorem heightP : IsPolyTime height := by
  have f : IsPolyTime factor := plus isPolyTime_intNatAbs (isPolyTime_const 1)
  have r : IsPolyTime rowHeight := times (isPolyTime_comp isPolyTime_snd f)
    (isPolyTime_comp (isPolyTime_comp isPolyTime_fst (isPolyTime_map f)) CapacityCost.product_poly)
  exact isPolyTime_comp (g:=List.prod) (isPolyTime_comp rowsP (isPolyTime_map r)) CapacityCost.product_poly

theorem clockPow {f : A → ℕ} {xs : A → List B} (a : IsPolyTime f) (b : IsPolyTime xs) :
    IsPolyTime (fun x => (f x)^((xs x).length+1)) := by
  have ls := isPolyTime_mapCtx b (BudgetPadding.left (C:=B) a)
  have prod := isPolyTime_comp ls CapacityCost.product_poly
  have h (v : ℕ) (ys : List B) : (ys.map (fun _ => v)).prod = v^ys.length := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp [pow_succ,mul_comm]
  simpa only [h,pow_succ] using times prod a

private theorem clockFactorial {xs : A → List B} (b : IsPolyTime xs) : IsPolyTime (fun x => ((xs x).length+1).factorial) := by
  have vals := isPolyTime_comp (idsP b) (isPolyTime_map (plus isPolyTime_id (isPolyTime_const 1)))
  have h (n : ℕ) : ((List.range n).map fun k => k+1).prod = n.factorial := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ,ih,Nat.factorial_succ,mul_comm]
  simpa only [id_eq,h,Nat.factorial_succ] using times (plus (lenP b) (isPolyTime_const 1)) (isPolyTime_comp vals CapacityCost.product_poly)

theorem boundP : IsPolyTime (fun z : Input => lim (dimension z) (height z)) :=
  times (clockFactorial dimListP) (clockPow heightP dimListP)
theorem divisorP : IsPolyTime (fun z : Input => SlackWindow.divisor z.2.length (dimension z) (height z)) := by
  have n := lenP dimListP
  have rad := plus (times (times (times n n) heightP) boundP) (isPolyTime_const 2)
  exact times boundP (clockPow rad isPolyTime_snd)
theorem perturbP : IsPolyTime perturb := by
  have k := divisorP
  have e : IsPolyTime epsilon := isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ))
    (isPolyTime_pair (isPolyTime_const 1) k) isPolyTime_divIntRat
  have n := lenP dimListP
  have den := times k (plus (times n heightP) (isPolyTime_const 1))
  have d : IsPolyTime delta := by
    have h := isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ)) (isPolyTime_pair (isPolyTime_const (1:ℤ)) den) isPolyTime_divIntRat
    convert h using 1
    funext x
    simp [delta,epsilon,SlackWindow.precision,dimension,div_eq_mul_inv,mul_comm]
  have rad : IsPolyTime radius := isPolyTime_comp (g:=fun p : ℚ × ℚ => p.1+p.2)
    (isPolyTime_pair (isPolyTime_comp boundP isPolyTime_natToRat) (isPolyTime_const 1)) isPolyTime_addRat
  have intRat : IsPolyTime (fun z : ℤ => (z:ℚ)) := by
    simpa using isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ)) (isPolyTime_pair isPolyTime_id (isPolyTime_const 1)) isPolyTime_divIntRat
  have row := isPolyTime_snd (α:=Input) (β:=IRow)
  have shifted := isPolyTime_mapCtx rowsP (isPolyTime_pair (isPolyTime_comp (fstP row) (isPolyTime_map intRat))
    (isPolyTime_comp (isPolyTime_pair (isPolyTime_comp (sndP row) intRat) (BudgetPadding.left e)) isPolyTime_addRat))
  have ok : IsPolyTime (fun x : Input => (rows x).map (shift (epsilon x))) := by
    convert shifted using 1
    funext x
    rfl
  exact isPolyTime_pair (isPolyTime_pair n ok) (isPolyTime_pair d rad)
end LPRounding

/- The exact forward and backward mathematical specifications of the board
leaf. Only the binary-machine implementation of the rounding function is a
separate complexity obligation. -/
namespace LPRounding
open Kintali.LinearProgramming BigOperators
def readQ (xs : List ℚ) (j : ℕ) := xs[j]?.getD 0
def readI (xs : List ℤ) (j : ℕ) := xs[j]?.getD 0
def system (n : ℕ) (rs : List Row) : System (Fin rs.length) (Fin n) :=
  ⟨fun i j => readI (clear (rs.get i)).1 j.val, fun i => (clear (rs.get i)).2⟩
def workRound (z : Input) (ys : List ℚ) (n : ℕ) : List ℚ :=
  List.ofFn ((system n z.2).recover (height z) (fun j => readQ ys j.val))
def roundPoint (u : Input × List ℚ) := workRound u.1 u.2 (dimension u.1)
def shape (z : Input) := ∀ r ∈ z.2, r.1.length=z.1

theorem dim_eq {z : Input} (sh : shape z) (ne : z.1=0 ∨ z.2≠[]) : dimension z=z.1 := by
  rcases z with ⟨n,rs⟩
  cases rs with
  | nil => simpa [dimension,dimList] using (show n=0 from ne.resolve_right (by simp)).symm
  | cons r rs => exact sh r (by simp)

private theorem prod_pos {xs : List ℕ} (h : ∀ k∈xs,0<k) : 0<xs.prod := by
  induction xs with
  | nil => decide
  | cons a xs ih => exact Nat.mul_pos (h a (by simp)) (ih (fun k hk => h k (by simp [hk])))

private theorem elem_le {xs : List ℕ} (p : 0<xs.prod) {a : ℕ} (h : a∈xs) : a≤xs.prod :=
  Nat.le_of_dvd p (List.dvd_prod h)
theorem height_pos (z : Input) : 0 < height z := by
  apply prod_pos
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  intro r _
  exact Nat.mul_pos (Nat.succ_pos _) (prod_pos (by simp [factor]))

private theorem mult_pos (r : Row) : 0 < mult r :=
  Nat.mul_pos r.2.den_pos (prod_pos (by simp [Rat.den_pos]))
private theorem cast_entry (r : Row) {q : ℚ} (m : q∈r.1 ∨ q=r.2) :
    (System.scaleEntry (mult r) q : ℚ) = (mult r:ℚ)*q := by
  apply System.scaleEntry_cast
  rcases m with mem|rfl
  · exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem (f:=Rat.den) mem)) _
  · exact dvd_mul_right .. 
private theorem coeff_cast {z : Input} (sh : shape z) (i : Fin z.2.length) (j : Fin z.1) :
    ((system z.1 z.2).coeff i j:ℚ) = (mult (z.2.get i):ℚ)*readQ (z.2.get i).1 j.val := by
  let r := z.2.get i
  have bound : j.val<r.1.length := (sh r (List.get_mem _ i)).symm ▸ j.isLt
  change (((r.1.map (System.scaleEntry (mult r)))[j.val]?.getD 0:ℤ):ℚ) = _ * r.1[j.val]?.getD 0
  simp only [List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some,Option.getD_some]
  exact cast_entry r (Or.inl (List.getElem_mem ..))
private theorem scale_dot {z : Input} (sh : shape z) (i : Fin z.2.length) (x : Fin z.1 → ℚ) :
    (∑ j, ((system z.1 z.2).coeff i j:ℚ)*x j) =
      (mult (z.2.get i):ℚ) * ∑ j, readQ (z.2.get i).1 j.val*x j := by
  simp only [coeff_cast sh,Finset.mul_sum,mul_assoc]
theorem limits (z : Input) :
    (∀ i j, |(system z.1 z.2).coeff i j| ≤ (height z:ℤ)) ∧
    ∀ i, |(system z.1 z.2).rhs i| ≤ (height z:ℤ) := by
  have rowle (i : Fin z.2.length) : rowHeight (clear (z.2.get i)) ≤ height z := by
    apply elem_le (height_pos z)
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.get_mem _ i))
  have pos (r : IRow) : 0<(r.1.map factor).prod := prod_pos (by simp [factor])
  constructor
  · intro i j
    let r := clear (z.2.get i)
    change |readI r.1 j.val| ≤ _
    by_cases yes : j.val<r.1.length
    · simp only [readI,List.getElem?_eq_getElem yes,Option.getD_some]
      rw [←Int.natCast_natAbs]
      exact_mod_cast (Nat.le_succ _).trans ((elem_le (pos r) (List.mem_map_of_mem (f:=factor) (List.getElem_mem ..))).trans
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (rowle i)))
    · simp [readI,List.getElem?_eq_none (by omega : r.1.length ≤ j.val)]
  · intro i
    rw [←Int.natCast_natAbs]
    exact_mod_cast (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (pos _)).trans (rowle i))

def satisfies (n : ℕ) (rs : List Row) (x : Fin n → ℚ) :=
  ∀ r ∈ rs, ∑ j, readQ r.1 j.val*x j ≤ r.2

theorem clear_iff {z : Input} (sh : shape z) (x : Fin z.1 → ℚ) :
    valid (system z.1 z.2).coeff (system z.1 z.2).rhs x ↔ satisfies z.1 z.2 x := by
  have one (i : Fin z.2.length) :
      (∑ j, ((system z.1 z.2).coeff i j:ℚ)*x j ≤ ((system z.1 z.2).rhs i:ℚ)) ↔
      ∑ j, readQ (z.2.get i).1 j.val*x j ≤ (z.2.get i).2 := by
    rw [scale_dot sh]
    change _ ≤ (System.scaleEntry _ _ : ℚ) ↔ _
    rw [cast_entry _ (Or.inr rfl),mul_le_mul_iff_right₀ (by exact_mod_cast mult_pos (z.2.get i))]
  constructor
  · intro h r mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact (one i).mp (h i)
  · intro h i
    exact (one i).mpr (h _ (List.get_mem _ i))

theorem shifted_iff (z : Input) (x : Fin z.1 → ℚ) : satisfies z.1 (perturb z).1.2 x ↔
    ∀ i, ∑ j, ((system z.1 z.2).coeff i j:ℚ)*x j ≤ ((system z.1 z.2).rhs i:ℚ)+epsilon z := by
  have value (r : IRow) (j : ℕ) : readQ (shift (epsilon z) r).1 j = (readI r.1 j:ℚ) := by
    simp only [readQ,readI,shift,List.getElem?_map]
    cases r.1[j]? <;> rfl
  constructor
  · intro h i
    have w := h (shift (epsilon z) (clear (z.2.get i))) (List.mem_map_of_mem (List.mem_map_of_mem (List.get_mem _ i)))
    simp only [value] at w
    exact w
  · intro h r mem
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    simp only [value]
    exact h i

private theorem radii (z : Input) : 0<delta z ∧ delta z≤1 ∧ 0<radius z := by
  have hd := SlackWindow.divisor_pos z.2.length (dimension z) (positive:=height_pos z)
  have e := SlackWindow.precision_pos z.2.length (dimension z) (positive:=height_pos z)
  have den : (1:ℚ) ≤ ((dimension z * height z+1:ℕ):ℚ) := by exact_mod_cast Nat.le_add_left 1 _
  have e1 : epsilon z ≤ 1 := (div_le_iff₀ (by exact_mod_cast hd)).mpr (by simpa using (show (1:ℚ) ≤ (SlackWindow.divisor z.2.length (dimension z) (height z):ℚ) by exact_mod_cast hd))
  refine ⟨div_pos e (zero_lt_one.trans_le den), (div_le_iff₀ (zero_lt_one.trans_le den)).mpr (by simpa using e1.trans den),?_⟩
  dsimp [radius]; positivity

theorem forward {z : Input} (sh : shape z) (ne : z.1=0 ∨ z.2≠[]) {x : Fin z.1 → ℚ}
    (ok : satisfies z.1 z.2 x) :
    ∃ x₀ : Fin z.1 → ℚ, (∀ j, |x₀ j| + delta z ≤ radius z) ∧
      ∀ y : Fin z.1 → ℚ, (∀ j, |y j-x₀ j| ≤ delta z) → satisfies z.1 (perturb z).1.2 y := by
  have eq := dim_eq sh ne
  let P := system z.1 z.2
  obtain ⟨a,b⟩ := limits z
  obtain ⟨x₀,feas,small⟩ := small_witness P.coeff P.rhs (height z) (height_pos z) a b (x:=x) (by exact (clear_iff sh x).mpr ok)
  refine ⟨x₀,fun j => ?_,fun y near => (shifted_iff z y).mpr (fun i => ?_)⟩
  · simpa only [radius,eq] using add_le_add (small j) (radii z).2.1
  · have coeff (j : Fin z.1) : |(P.coeff i j:ℚ)| ≤ (height z:ℚ) := by exact_mod_cast a i j
    have per (j : Fin z.1) :
        (P.coeff i j:ℚ)*y j ≤ (P.coeff i j:ℚ)*x₀ j + (height z:ℚ)*delta z := by
      have bd : (P.coeff i j:ℚ)*(y j-x₀ j) ≤ (height z:ℚ)*delta z := (le_abs_self ((P.coeff i j:ℚ)*(y j-x₀ j))).trans (by rw [abs_mul]; exact mul_le_mul (coeff j) (near j) (abs_nonneg _) (Nat.cast_nonneg _))
      linarith
    have move := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => per j)
    rw [Finset.sum_add_distrib] at move
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at move
    have room : ((z.1:ℚ)*(height z:ℚ)+1)*delta z=epsilon z := by
      unfold delta
      rw [eq]
      push_cast
      field_simp
    have dn := (radii z).1
    linarith [feas i]

theorem backward {z : Input} (sh : shape z) (ne : z.1=0 ∨ z.2≠[]) (ys : List ℚ)
    (sat : satisfies z.1 (perturb z).1.2 (fun j => readQ ys j.val)) :
    (roundPoint (z,ys)).length=z.1 ∧ satisfies z.1 z.2 (fun j => readQ (roundPoint (z,ys)) j.val) := by
  let P := system z.1 z.2
  let x := fun j : Fin z.1 => readQ ys j.val
  let h := height z
  have exactPt := P.recover_feasible h x (height_pos z) (limits z).1 (by
    intro i
    have a := (shifted_iff z x).mp sat i
    change _ ≤ (P.rhs i:ℚ) - ∑ j, (P.coeff i j:ℚ)*x j
    rw [show SlackWindow.precision z.2.length z.1 h = epsilon z from by simp [epsilon,h,dim_eq sh ne]]
    linarith)
  have rp : roundPoint (z,ys) = List.ofFn (P.recover h x) := congrArg (workRound z ys) (dim_eq sh ne)
  rw [rp]
  simp only [List.length_ofFn,true_and]
  apply (clear_iff sh _).mp
  have eq (j : Fin z.1) : readQ (List.ofFn (P.recover h x)) j.val = P.recover h x j := by simp [readQ]
  simp only [eq]
  exact exactPt

theorem leaf_of_round (machine : ComplexityTheory.IsPolyTime roundPoint) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨perturb,roundPoint,perturbP,machine,?_⟩
  intro n rs sh ne
  let z : Input := (n,rs)
  have hs : shape z := sh
  have eq : dimension z=n := dim_eq hs ne
  dsimp only
  change 0<delta z ∧ 0<radius z ∧ (∀ r ∈ (perturb z).1.2, r.1.length=dimension z) ∧
    (dimension z=0 ∨ (perturb z).1.2≠[]) ∧ _ ∧ _
  refine ⟨(radii z).1,(radii z).2.2,?_,?_,?_,?_⟩
  · intro r mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    simpa [shift,clear,eq] using sh v hv
  · rcases ne with hn|hn
    · exact Or.inl (eq.trans hn)
    · right
      simpa [perturb,rows,z] using hn
  · rintro ⟨xs,_,sat⟩
    obtain ⟨c,bd,box⟩ := forward hs ne (x:=fun j => readQ xs j.val) sat
    change ∃ c₀ : List ℚ, c₀.length=dimension z ∧
      (∀ j : Fin (dimension z), |readQ c₀ j.val|+delta z ≤ radius z) ∧
      ∀ ys : List ℚ, ys.length=dimension z →
        (∀ j : Fin (dimension z), |readQ ys j.val-readQ c₀ j.val| ≤delta z) →
        satisfies (dimension z) (perturb z).1.2 (fun j => readQ ys j.val)
    rw [eq]
    refine ⟨List.ofFn c,List.length_ofFn,?_,?_⟩
    · intro j
      simpa [readQ,z,j.isLt] using bd j
    · intro ys _ near
      apply box
      intro j
      simpa [readQ,z,j.isLt] using near j
  · intro ys _ _ sat
    apply backward hs ne
    change satisfies (dimension z) (perturb z).1.2 (fun j => readQ ys j.val) at sat
    rw [eq] at sat
    exact sat
end LPRounding

/- Binary list-machine implementation of Bird's division-free determinant.
The companion supplies the exact stage recurrence and its coefficient bound.
The iteration clock is the number of explicit rows, and its workspace is
measured in canonical encoded bits. -/
namespace LPRounding.BirdMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open Kintali.LinearProgramming FlowMachine
variable {T : Type} [BitstringEncoding T]
abbrev Query := Grid × ℕ
def ids (M : Grid) := List.range M.length
def cells {S : Type} (n : ℕ) (f : ℕ → ℕ → S) := (List.range n).map fun i => (List.range n).map (f i)
def above (M : Grid) (i : ℕ) (f : ℕ → ℤ) := ((ids M).map (fun k => if i<k then f k else 0)).sum
def advanceTable (M F : Grid) := cells M.length fun i j =>
  (0-above M i (fun k => cell F k k))*cell M i j + above M i (fun k => cell F i k*cell M k j)
theorem entryP {f : T → Grid} {i j : T → ℕ} (hf : IsPolyTime f) (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime (fun t => cell (f t) (i t) (j t)) := getP 0 (getP [] hf hi) hj
theorem cellsP {S : Type} [BitstringEncoding S] {m : T → Grid} {f : (T × ℕ) × ℕ → S}
    (hm : IsPolyTime m) (hf : IsPolyTime f) :
    IsPolyTime (fun t => cells (m t).length (fun i j => f ((t,i),j))) :=
  isPolyTime_mapCtx (idsP hm) (isPolyTime_mapCtx (idsP (BudgetPadding.left hm)) hf)
private theorem aboveP {m : T → Grid} {i : T → ℕ} {f : T × ℕ → ℤ}
    (hm : IsPolyTime m) (hi : IsPolyTime i) (hf : IsPolyTime f) :
    IsPolyTime (fun t => above (m t) (i t) (fun k => f (t,k))) := by
  have test := notP (isPolyTime_comp (isPolyTime_pair (isPolyTime_snd (α:=T) (β:=ℕ)) (BudgetPadding.left hi)) isPolyTime_leNat)
  simpa only [above,ids,← decide_not,not_le,decide_eq_true_eq] using isPolyTime_comp
    (isPolyTime_mapCtx (idsP hm) (ifP test hf (isPolyTime_const 0))) RecoveryMachine.intSum_poly
theorem stepP : IsPolyTime (fun p : Grid × Grid => advanceTable p.1 p.2) := by
  have m : IsPolyTime (fun p : ((Grid × Grid) × ℕ) × ℕ => p.1.1.1) := fstP (fstP isPolyTime_fst)
  have v : IsPolyTime (fun p : ((Grid × Grid) × ℕ) × ℕ => p.1.1.2) := sndP (fstP isPolyTime_fst)
  have i := sndP (isPolyTime_fst (α:=(Grid × Grid) × ℕ) (β:=ℕ))
  have j := isPolyTime_snd (α:=(Grid × Grid) × ℕ) (β:=ℕ)
  have d := aboveP m i (entryP (BudgetPadding.left v) isPolyTime_snd isPolyTime_snd)
  have dot := aboveP m i (isPolyTime_comp (isPolyTime_pair
    (entryP (BudgetPadding.left v) (BudgetPadding.left i) isPolyTime_snd)
    (entryP (BudgetPadding.left m) isPolyTime_snd (BudgetPadding.left j))) isPolyTime_mulInt)
  exact cellsP isPolyTime_fst (addP (isPolyTime_comp (isPolyTime_pair (subP (isPolyTime_const 0) d)
    (entryP m i j)) isPolyTime_mulInt) dot)

private theorem above_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (f : ℕ → ℤ) :
    above (grid M) i.val f = ∑ k ∈ Finset.Ioi i, f k.val := by
  simp only [above,ids,grid,List.length_ofFn,range_map,List.sum_ofFn]
  rw [←Finset.sum_filter]
  congr 1
  ext k
  simp
theorem advance_eq {n : ℕ} (M F : Matrix (Fin n) (Fin n) ℤ) :
    advanceTable (grid M) (grid F) = grid (BirdDet.Spec.stepEntry M F) := by
  simp only [advanceTable,cells,show (grid M).length=n from List.length_ofFn,range_map]
  change List.ofFn _ = List.ofFn _
  congr 1
  funext i
  congr 1
  funext j
  have vc (A : Matrix (Fin n) (Fin n) ℤ) (s t : Fin n) : cell (grid A) s.val t.val=A s t := grid_cell A s t
  simp only [above_eq,vc,zero_sub,BirdDet.Spec.stepEntry_eq,Matrix.of_apply]

def cap (p : Query) := (2*p.1.length*p.2+1)^(p.1.length+1)*p.2
def exemplar (p : Query) := cells p.1.length fun _ _ => (cap p,cap p)
def pad (p : Query) := List.replicate ((bitEncode (exemplar p)).length+1) true
def ticks (p : Query) := (ids p.1).filter (fun i => !(decide (i=0)))
def update (u : (Query × Grid) × ℕ) := advanceTable u.1.1.1 u.1.2
def stage (p : Query) := boundedFold Prod.fst update pad p (ticks p)
def sign (t : ℕ) : ℤ := if t%2=0 then 1 else -1
def eval (p : Query) : ℤ := if p.1.length=0 then 1 else sign (ticks p).length * cell (stage p) 0 0

theorem capP : IsPolyTime cap := by
  have m := lenP (isPolyTime_fst (α:=Grid) (β:=ℕ))
  have k := LPRounding.plus (LPRounding.times (LPRounding.times (isPolyTime_const 2) m) isPolyTime_snd) (isPolyTime_const 1)
  exact LPRounding.times (LPRounding.clockPow k isPolyTime_fst) isPolyTime_snd
set_option maxHeartbeats 1600000 in
theorem evalP : IsPolyTime eval := by
  have template : IsPolyTime exemplar := cellsP isPolyTime_fst (BudgetPadding.left (BudgetPadding.left (isPolyTime_pair capP capP)))
  have budget : IsPolyTime pad := isPolyTime_comp (g:=fun v : List (List (ℕ × ℕ)) => List.replicate ((bitEncode v).length+1) true) template isPolyTime_unaryBitLenSucc
  have tick : IsPolyTime ticks := isPolyTime_comp (g:=List.filter (fun i : ℕ => !(decide (i=0)))) (idsP isPolyTime_fst) (isPolyTime_filter (notP (eqP isPolyTime_id (isPolyTime_const 0))))
  have step0 := isPolyTime_comp (g:=fun p : Grid × Grid => advanceTable p.1 p.2) (isPolyTime_pair (fstP (fstP (isPolyTime_fst (α:=Query × Grid) (β:=ℕ)))) (sndP isPolyTime_fst)) stepP
  have step : IsPolyTime update := step0
  have loop := boundedFold_poly (init:=fun p : Query => p.1) (step:=update) (budget:=pad) isPolyTime_fst step budget
  have both := isPolyTime_pair (isPolyTime_id (α:=Query)) tick
  have st' := isPolyTime_comp both loop
  have st : IsPolyTime stage := st'
  have sg : IsPolyTime (fun p => sign (ticks p).length) := by
    have test := eqP (isPolyTime_comp (isPolyTime_pair (lenP tick) (isPolyTime_const 2)) isPolyTime_modNat) (isPolyTime_const 0)
    simpa only [sign,decide_eq_true_eq] using ifP test (isPolyTime_const (1:ℤ)) (isPolyTime_const (-1:ℤ))
  unfold eval
  simpa only [decide_eq_true_eq] using ifP (eqP (lenP (isPolyTime_fst (α:=Grid) (β:=ℕ))) (isPolyTime_const 0))
    (isPolyTime_const (1:ℤ)) (isPolyTime_comp (isPolyTime_pair sg (entryP st (isPolyTime_const 0) (isPolyTime_const 0))) isPolyTime_mulInt)
end LPRounding.BirdMachine

/- Correctness and encoded workspace of the determinant machine. -/
namespace LPRounding.BirdMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open Kintali.LinearProgramming FlowMachine Computability
variable {n h : ℕ}
private theorem rep_bits {α : Type} [BitstringEncoding α] (c : α) (k : ℕ) :
    (bitEncode (List.replicate k c)).length=k*(2*(bitEncode c).length+1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih => simp [List.replicate_succ,bitEncode_cons,length_delimit,ih,Nat.succ_mul,add_comm]

private theorem budget_bound (p : Query) (M : Matrix (Fin n) (Fin n) ℤ)
    (dim : p.1.length=n) (bd : ∀ i j, |M i j| ≤ (cap p:ℤ)) : size1 (grid M) ≤ size1 (pad p) := by
  let c := (cap p,cap p)
  have one (i j : Fin n) : (bitEncode (M i j)).length ≤ (bitEncode c).length := by
    obtain ⟨lo,hi⟩ := abs_le.mp (bd i j)
    have a := encodeNat_length_mono (show (M i j).toNat ≤ cap p by omega)
    have b := encodeNat_length_mono (show (-(M i j)).toNat ≤ cap p by omega)
    simp only [c,int_bits,bitEncode_pair,length_delimit,List.length_append,bitEncode_nat_eq]
    omega
  have rows := ofFn_bits (fun i => List.ofFn (M i)) _ (fun i => ofFn_bits _ _ (one i))
  have code : (bitEncode (exemplar p)).length = n*(2*(n*(2*(bitEncode c).length+1))+1) := by
    simp [exemplar,cells,dim,rep_bits,c]
  have room := list_length_le_bitEncode_length (pad p)
  rw [show (pad p).length = (bitEncode (exemplar p)).length+1 from List.length_replicate,code] at room
  unfold size1
  exact Nat.add_le_add_right (rows.trans (by omega)) 1

private theorem steps_length (p : Query) : (ticks p).length=p.1.length-1 := by
  unfold ticks ids
  cases p.1.length with
  | zero => rfl
  | succ k => simp [List.range_succ_eq_map,List.filter_map,Function.comp_def]

def tab (M : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) := Bird.entries (Bird.stages (Bird.tabulate M) t)
private theorem tab_succ (M : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) :
    tab M (t+1) = BirdDet.Spec.stepEntry M (tab M t) := by simp [tab,Bird.stages]
private theorem fold_eq (M : Matrix (Fin n) (Fin n) ℤ) (xs : List ℕ) :
    xs.foldl (fun F _ => advanceTable (grid M) F) (grid M) = grid (tab M xs.length) := by
  induction xs using List.reverseRecOn with
  | nil => simp [tab,Bird.stages]
  | append_singleton xs x ih => simp [List.foldl_append,ih,advance_eq,tab_succ]

theorem stage_eq (M : Matrix (Fin n) (Fin n) ℤ) (bd : ∀ i j, |M i j| ≤ (h:ℤ)) :
    stage (grid M,h) = grid (tab M (n-1)) := by
  let p : Query := (grid M,h)
  have dim : p.1.length=n := List.length_ofFn
  have nt : (ticks p).length = n-1 := (steps_length p).trans (congrArg (·-1) dim)
  unfold stage
  rw [boundedFold_eq]
  · change (ticks p).foldl (fun F _ => advanceTable (grid M) F) (grid M) = _
    rw [fold_eq M,nt]
  intro pre tail t eq
  change size1 (advanceTable (grid M) (pre.foldl (fun F _ => advanceTable (grid M) F) (grid M))) ≤ size1 (pad p)
  rw [fold_eq M,advance_eq M,←tab_succ]
  apply budget_bound p _ dim
  intro i j
  have k : pre.length+1 ≤ n+1 := by
    have eq' : (ticks p).length=pre.length+(tail.length+1) := by simpa only [List.length_append,List.length_cons] using congrArg List.length eq
    omega
  have b := Bird.stages_bound (Bird.tabulate M) (h:=h) (by simpa using bd) (pre.length+1) i j
  apply b.trans
  change (((2*n*h)^(pre.length+1)*h:ℕ):ℤ) ≤ ((cap p:ℕ):ℤ)
  simp only [cap,dim,show p.2=h from rfl]
  exact_mod_cast Nat.mul_le_mul_right h ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) k))

theorem eval_eq_det (M : Matrix (Fin n) (Fin n) ℤ) (bd : ∀ i j, |M i j| ≤ (h:ℤ)) :
    eval (grid M,h) = M.det := by
  rw [←determinant_eq]
  have len : (grid M).length=n := List.length_ofFn
  have signpow (t : ℕ) : sign t=(-1:ℤ)^t := by simp [sign,neg_one_pow_eq_ite,Nat.even_iff]
  cases n with
  | zero => simp [eval,len,determinant]
  | succ k =>
    simp only [eval,len,Nat.succ_ne_zero,↓reduceIte,steps_length,Nat.add_one_sub_one,signpow,stage_eq M bd]
    change (-1:ℤ)^k * cell (grid (tab M k)) (0:Fin (k+1)).val (0:Fin (k+1)).val = _
    rw [grid_cell (tab M k) (0:Fin (k+1)) (0:Fin (k+1))]
    rfl
end LPRounding.BirdMachine

/- First empty geometric slack interval on binary encoded lists. A prefix of
an explicit list bounds every exponent, including on malformed input. -/
namespace LPRounding.SlackMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open Kintali.LinearProgramming
abbrev Query := List ℚ × (ℚ × ℕ)
def radix (p : Query) := p.2.2
def origin (p : Query) := p.2.1
def num (p : Query) := p.1.length
def indices (p : Query) := List.range (num p+1)
def power (p : Query) (l : ℕ) := ((indices p).map (fun k => if k<l then radix p else 1)).prod
def lower (p : Query) (l : ℕ) := origin p*(power p l:ℚ)
def empty (p : Query) (l : ℕ) := p.1.all fun v => !(decide (lower p l < v) && decide (v ≤ lower p (l+1)))
def selected (p : Query) := ((indices p).find? (empty p)).getD 0
def cutoff (p : Query) := lower p (selected p)
def mask (p : Query) := p.1.map fun v => decide (|v| ≤ cutoff p)
private theorem pow_prefix (n l K : ℕ) :
    ((List.range n).map (fun k => if k<l then K else 1)).prod = K^(min n l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.prod_append,ih]
    by_cases h : n<l
    · simp [h,Nat.min_eq_left h.le,pow_succ]
    · simp [h,Nat.min_eq_right (by omega : l≤n),Nat.min_eq_right (by omega : l≤n+1)]

private theorem lower_eq (p : Query) (l : ℕ) (hl : l≤num p+1) :
    lower p l = SlackWindow.lower (origin p) (radix p) l := by
  simp [lower,power,indices,pow_prefix,Nat.min_eq_right hl,SlackWindow.lower]
private theorem indicesP : IsPolyTime indices := by
  have cons : IsPolyTime (fun p : Query => (0:ℚ)::p.1) := by
    exact isPolyTime_comp (g:=fun xs : List ℚ × List ℚ => xs.1++xs.2)
      (isPolyTime_pair (isPolyTime_const [0]) isPolyTime_fst) isPolyTime_append
  exact idsP cons
variable {A : Type} [BitstringEncoding A]
theorem lowerP {p : A → Query} {l : A → ℕ} (hp : IsPolyTime p) (hl : IsPolyTime l) :
    IsPolyTime (fun x => lower (p x) (l x)) := by
  have htest := notP (isPolyTime_comp (isPolyTime_pair (BudgetPadding.left (C:=ℕ) hl) isPolyTime_snd) isPolyTime_leNat)
  have vals := isPolyTime_mapCtx (isPolyTime_comp hp indicesP) (ifP htest (BudgetPadding.left (sndP (sndP hp))) (isPolyTime_const 1))
  have powr := isPolyTime_comp (g:=List.prod) vals CapacityCost.product_poly
  simpa only [lower,power,origin,radix,←decide_not,not_le,decide_eq_true_eq] using
    isPolyTime_comp (isPolyTime_pair (fstP (sndP hp)) (isPolyTime_comp powr isPolyTime_natToRat)) isPolyTime_mulRat
theorem emptyP : IsPolyTime (fun x : Query × ℕ => empty x.1 x.2) := by
  have p : IsPolyTime (fun x : (Query × ℕ) × ℚ => x.1.1) := fstP isPolyTime_fst
  have idx := sndP (isPolyTime_fst (α:=Query × ℕ) (β:=ℚ))
  have lowerStrict := notP (PinWalk.ratLeP isPolyTime_snd (lowerP p idx))
  have upper := PinWalk.ratLeP isPolyTime_snd (lowerP p (LPRounding.plus idx (isPolyTime_const 1)))
  simpa only [empty,←decide_not,not_le] using PinWalk.allP (fstP (isPolyTime_fst (α:=Query) (β:=ℕ))) (notP (andP lowerStrict upper))
private theorem selectedP : IsPolyTime selected := by
  have v := getP 0 (PivotMachine.filterCtx indicesP emptyP) (isPolyTime_const 0)
  convert v using 1
  funext p
  rw [selected,←List.head?_filter]
  cases (indices p).filter (empty p) <;> rfl
theorem cutoffP : IsPolyTime cutoff := lowerP isPolyTime_id selectedP
theorem maskP : IsPolyTime mask := by
  have absP : IsPolyTime (fun x : ℚ => |x|) := by
    have cost := ifP (PinWalk.ratLeP (isPolyTime_const (0:ℚ)) isPolyTime_id) isPolyTime_id
      (isPolyTime_comp (isPolyTime_pair (isPolyTime_const (0:ℚ)) isPolyTime_id) isPolyTime_subRat)
    convert cost using 1
    funext x
    by_cases hx : 0≤x <;> simp [hx,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
  exact isPolyTime_mapCtx isPolyTime_fst (PinWalk.ratLeP (isPolyTime_comp isPolyTime_snd absP) (BudgetPadding.left cutoffP))

theorem cutoff_eq {m : ℕ} (s : Fin m → ℚ) (e : ℚ) (K : ℕ) :
    cutoff (List.ofFn s,e,K) = SlackWindow.lower e K (SlackWindow.select s e K).val := by
  let p : Query := (List.ofFn s,e,K)
  have sz : num p=m := List.length_ofFn
  have empt (l : Fin (m+1)) : empty p l.val = decide (SlackWindow.Empty s e K l) := by
    apply Bool.eq_iff_iff.mpr
    have lo := lower_eq p l.val (by omega)
    have hi := lower_eq p (l.val+1) (by omega)
    simp [empty,lo,hi,p,SlackWindow.Empty,origin,radix]
    constructor
    · intro h i hlt
      exact (h i).resolve_left (not_le.mpr hlt)
    · intro h i
      by_cases hlt : SlackWindow.lower e (K:ℚ) l < s i
      · exact Or.inr (h i hlt)
      · exact Or.inl (le_of_not_gt hlt)
  have ids : indices p=(List.finRange (m+1)).map Fin.val := by
    rw [indices,sz]
    apply List.ext_getElem <;> simp
  have sel : selected p = (SlackWindow.select s e K).val := by
    rw [selected,ids,List.find?_map]
    have pred : empty p ∘ Fin.val = fun l : Fin (m+1) => decide (SlackWindow.Empty s e K l) := funext empt
    rw [pred,SlackWindow.select]
    cases (List.finRange (m+1)).find? (fun l => decide (SlackWindow.Empty s e K l)) <;> rfl
  change lower p (selected p)=_
  rw [sel,lower_eq _ _ (by rw [sz]; exact (SlackWindow.select s e K).isLt.le)]
  rfl
end LPRounding.SlackMachine

/- Greedy bordered-minor search on the board's binary lists. The list of
candidate row/column pairs supplies an encoded bound for each selected pair. -/
namespace LPRounding.BorderSearch
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine FlowMachine
open Kintali.LinearProgramming
variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
def advance (ls : A → List B) (ok : (A × List B) × B → Bool) (p : A × List B) :=
  match (ls p.1).find? (fun x => ok (p,x)) with
  | none => p.2
  | some x => x::p.2
private theorem advanceP {ls : A → List B} {ok : (A × List B) × B → Bool}
    (hl : IsPolyTime ls) (ho : IsPolyTime ok) : IsPolyTime (advance ls ok) := by
  let hits := fun p : A × List B => (ls p.1).filter (fun x => ok (p,x))
  have ph : IsPolyTime hits := PivotMachine.filterCtx (BudgetPadding.left hl) ho
  have one := isPolyTime_mapCtx ph (isPolyTime_comp (g:=fun w : List B × List B => w.1++w.2)
    (isPolyTime_pair (singletonP (isPolyTime_snd (α:=A × List B) (β:=B))) (sndP isPolyTime_fst)) isPolyTime_append)
  have allv := isPolyTime_comp (isPolyTime_pair one (singletonP (isPolyTime_snd (α:=A) (β:=List B)))) isPolyTime_append
  have pick := getP ([]:List B) allv (isPolyTime_const 0)
  convert pick using 1
  funext p
  rw [advance,←List.head?_filter]
  change (match (hits p).head? with | none => p.2 | some x => x::p.2) =
    get _ (((hits p).map fun x => [x]++p.2)++[p.2]) 0
  cases hits p <;> rfl

def iterate (ls : A → List B) (ok : (A × List B) × B → Bool) (p : A × List C) :=
  p.2.foldl (fun s _ => advance ls ok (p.1,s)) []
theorem iterateP {ls : A → List B} {ok : (A × List B) × B → Bool}
    (hl : IsPolyTime ls) (ho : IsPolyTime ok) : IsPolyTime (iterate (C:=C) ls ok) := by
  let Bnd : Polynomial ℕ := Polynomial.C 4*(Polynomial.X+1)^2
  -- Make the candidate list part of the measured, fixed context of the fold.
  let ctx := fun p : A × List B => p.2
  let test := fun u : ((A × List B) × List B) × B => ok ((u.1.1.1,u.1.2),u.2)
  have t := isPolyTime_comp (g:=ok) (isPolyTime_pair
    (isPolyTime_pair (fstP (fstP (isPolyTime_fst (α:=(A × List B) × List B) (β:=B)))) (sndP isPolyTime_fst)) isPolyTime_snd) ho
  have adv := advanceP (ls:=ctx) (ok:=test) isPolyTime_snd t
  have run := isPolyTime_foldlCtx (isPolyTime_const (α:=A × List B) ([]:List B)) (BudgetPadding.left (C:=C) adv) Bnd (by
    intro p done rem
    let seq := fun xs : List C => xs.foldl (fun s _ => advance ctx test (p,s)) []
    have inv (xs : List C) : (seq xs).length≤xs.length ∧ ∀ b∈seq xs,b∈p.2 := by
      induction xs using List.reverseRecOn with
      | nil => simp [seq]
      | append_singleton xs v ih =>
        have stepEq : seq (xs++[v]) = advance ctx test (p,seq xs) := by simp [seq]
        rw [stepEq]
        simp only [List.length_append,List.length_singleton]
        unfold advance
        cases e : (ctx p).find? (fun x => test ((p,seq xs),x)) with
        | none => exact ⟨ih.1.trans (Nat.le_succ _),ih.2⟩
        | some b =>
          have mem := List.mem_of_find?_eq_some e
          exact ⟨Nat.succ_le_succ ih.1,by simpa using And.intro mem ih.2⟩
    have bound := list_bits (seq done) (bitEncode p.2).length
      (fun b hb => elem_bitEncode_le_list_bitEncode ((inv done).2 b hb))
    have c := list_length_le_bitEncode_length (done++rem)
    simp only [List.length_append] at c
    change (bitEncode (seq done)).length ≤ _
    apply bound.trans
    simp only [Bnd,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,bitEncode_pair,List.length_append,length_delimit]
    have l := (inv done).1
    obtain ⟨a,bs⟩ := p
    simp only [bitEncode_pair,List.length_append,length_delimit]
    apply (Nat.mul_le_mul (l.trans (by omega : done.length ≤ (bitEncode (done++rem)).length)) (le_refl _)).trans
    let k := 2*(2*(bitEncode a).length+1+(bitEncode bs).length)+1+(bitEncode (done++rem)).length+1
    change _ ≤ 4*k^2
    apply (Nat.mul_le_mul (show (bitEncode (done++rem)).length ≤ k by dsimp [k]; omega)
      (show 2*(bitEncode bs).length+1 ≤ k by dsimp [k]; omega)).trans
    rw [pow_two]
    omega)
  have pack := isPolyTime_pair (isPolyTime_pair (isPolyTime_fst (α:=A) (β:=List C)) (BudgetPadding.left hl)) isPolyTime_snd
  have endToEnd := isPolyTime_comp pack run
  exact endToEnd

abbrev Query := (Grid × List ℕ) × (List Bool × ℕ)
abbrev Index := ℕ × ℕ
abbrev Basis := List Index
def pairs (p : Query) := (List.range p.1.1.length).product (List.range p.1.2.length)
def minor (M : Grid) (b : Basis) := b.map fun i => b.map fun j => cell M i.1 j.2
def eligible (u : (Query × Basis) × Index) := get false u.1.1.2.1 u.2.1 &&
  !(decide (BirdMachine.eval (minor u.1.1.1.1 (u.2::u.1.2),u.1.1.2.2)=0))
def basis (p : Query) := iterate pairs eligible (p,p.1.2)
theorem minorP : IsPolyTime (fun p : Grid × Basis => minor p.1 p.2) :=
  isPolyTime_mapCtx isPolyTime_snd (isPolyTime_mapCtx (sndP isPolyTime_fst)
    (BirdMachine.entryP (fstP (fstP isPolyTime_fst)) (fstP (sndP isPolyTime_fst)) (sndP isPolyTime_snd)))
theorem basisP : IsPolyTime basis := by
  have candidates : IsPolyTime pairs := by
    exact isPolyTime_flatMapCtx (idsP (fstP isPolyTime_fst)) (isPolyTime_mapCtx (idsP (sndP (fstP isPolyTime_fst))) (isPolyTime_pair (sndP isPolyTime_fst) isPolyTime_snd))
  have p := fstP (isPolyTime_fst (α:=Query × Basis) (β:=Index))
  have b := isPolyTime_comp (isPolyTime_pair (singletonP (isPolyTime_snd (α:=Query × Basis) (β:=Index))) (sndP isPolyTime_fst)) isPolyTime_append
  have mat := isPolyTime_comp (isPolyTime_pair (fstP (fstP p)) b) minorP
  have det := isPolyTime_comp (isPolyTime_pair mat (sndP (sndP p))) BirdMachine.evalP
  have eq : IsPolyTime (fun x : (Query × Basis) × Index => decide (BirdMachine.eval (minor x.1.1.1.1 (x.2::x.1.2),x.1.1.2.2)=0)) := by
    have nn := eqP (isPolyTime_comp det isPolyTime_intNatAbs) (isPolyTime_const 0)
    simpa using nn
  have nz := notP eq
  have test : IsPolyTime eligible := andP (getP false (fstP (sndP p)) (fstP isPolyTime_snd)) nz
  have run := iterateP (C:=ℕ) candidates test
  have pack := isPolyTime_pair (isPolyTime_id (α:=Query)) (sndP isPolyTime_fst)
  have endToEnd := isPolyTime_comp pack run
  exact endToEnd
end LPRounding.BorderSearch

/- The binary search visits the identical ordered pairs used by the
companion's maximal nonsingular minor selection, including rank zero. -/
namespace LPRounding.BorderSearch
open ComplexityTheory BitstringEncoding PolyTimeLib BoundedMachine FlowMachine
open Kintali.LinearProgramming
variable {m n h : ℕ}
def rectangle (M : Matrix (Fin m) (Fin n) ℤ) := List.ofFn fun i => List.ofFn (M i)
def pack (P : System (Fin m) (Fin n)) (on : Fin m → Bool) (h : ℕ) : Query :=
  ((rectangle P.coeff,List.range n),List.ofFn on,h)
def code (s : Minor m n) : Basis := List.ofFn fun k => ((s.rows k).val,(s.cols k).val)
def index (e : Fin m × Fin n) : Index := (e.1.val,e.2.val)
theorem extend_eq (s : Minor m n) (i : Fin m) (j : Fin n) :
    code (s.extend i j) = (i.val,j.val)::code s := by simp [code,Minor.extend,List.ofFn_succ]
theorem minor_eq (P : System (Fin m) (Fin n)) (s : Minor m n) :
    minor (rectangle P.coeff) (code s) = grid (s.matrix P) := by
  simp [minor,rectangle,code,grid,List.map_ofFn,Function.comp_def,cell,BoundedMachine.get,Minor.matrix]
  rfl
private theorem pairs_eq (P : System (Fin m) (Fin n)) (on : Fin m → Bool) :
    pairs (pack P on h) = (Minor.pairs m n).map index := by
  have ids (d : ℕ) : (List.finRange d).map Fin.val=List.range d := by apply List.ext_getElem <;> simp
  change (List.range (rectangle P.coeff).length).product (List.range (List.range n).length) = _
  rw [show (rectangle P.coeff).length=m from List.length_ofFn,List.length_range,←ids m,←ids n]
  simp only [Minor.pairs,List.product,List.flatMap_map,List.map_flatMap,List.map_map,index,Function.comp_def]
private theorem test_eq (P : System (Fin m) (Fin n)) (on : Fin m → Bool) (bd : ∀ i j, |P.coeff i j| ≤ (h:ℤ))
    (s : Minor m n) (pr : Fin m × Fin n) :
    eligible ((pack P on h,code s),index pr) =
      (on pr.1 && decide (determinant ((s.extend pr.1 pr.2).matrix P) ≠ 0)) := by
  let u := s.extend pr.1 pr.2
  have bound : ∀ i j, |u.matrix P i j| ≤ (h:ℤ) := fun i j => bd _ _
  simp only [eligible,pack,index,BoundedMachine.get,List.getElem?_ofFn,pr.1.isLt,↓reduceDIte,Option.getD_some]
  have same : BirdMachine.eval (minor (rectangle P.coeff) ((pr.1.val,pr.2.val)::code s),h) = determinant (u.matrix P) := by
    rw [←extend_eq,minor_eq,determinant_eq]
    exact BirdMachine.eval_eq_det _ bound
  simp only [same,←decide_not]
  rfl
private theorem advance_eq (P : System (Fin m) (Fin n)) (on : Fin m → Bool) (bd : ∀ i j, |P.coeff i j| ≤ (h:ℤ))
    (s : Minor m n) :
    advance pairs eligible (pack P on h,code s) =
      match s.next? P on with | none => code s | some (i,j) => code (s.extend i j) := by
  simp only [advance,pairs_eq,List.find?_map,Minor.next?,Function.comp_def,test_eq P on bd]
  cases (Minor.pairs m n).find? (fun p => on p.1 && decide (determinant ((s.extend p.1 p.2).matrix P) ≠ 0)) with
  | none => rfl
  | some e => exact (extend_eq s e.1 e.2).symm
theorem basis_eq (P : System (Fin m) (Fin n)) (on : Fin m → Bool) (bd : ∀ i j, |P.coeff i j| ≤ (h:ℤ)) :
    basis (pack P on h)=code (Minor.choose P on) := by
  let p := pack P on h
  have fix (s : Minor m n) (stop : s.next? P on=none) (xs : List ℕ) :
      xs.foldl (fun a _ => advance pairs eligible (p,a)) (code s) = code s := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons]
      rw [show advance pairs eligible (p,code s)=code s by rw [advance_eq P on bd,stop]]
      exact ih
  have loop (xs : List ℕ) (s : Minor m n) :
      xs.foldl (fun a _ => advance pairs eligible (p,a)) (code s) = code (Minor.grow P on xs.length s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons k xs ih =>
      simp only [List.foldl_cons,List.length_cons,Minor.grow]
      rw [advance_eq P on bd]
      cases st : s.next? P on with
      | none => exact fix s st xs
      | some e => exact ih (s.extend e.1 e.2)
  have result := loop (List.range n) (Minor.empty m n)
  rw [List.length_range] at result
  have initial : code (Minor.empty m n) = [] := by simp [code,Minor.empty]
  rw [initial] at result
  exact result
end LPRounding.BorderSearch

/- Connect rational input rows and the supplied approximate point to the
integer matrix and nearly-tight mask read by the bordered-minor machine. -/
namespace LPRounding.PrepareRound
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open Kintali.LinearProgramming
abbrev Source := Input × List ℚ
def P (u : Source) := system (dimension u.1) u.1.2
def x (u : Source) (j : Fin (dimension u.1)) := readQ u.2 j.val
def coords (u : Source) := List.range (dimension u.1)
def coeffs (u : Source) := (rows u.1).map fun r => (coords u).map (fun j => readI r.1 j)
def slacks (u : Source) := (rows u.1).map fun r =>
  (r.2:ℚ) - BudgetPadding.total (dimension u.1) (fun j => (readI r.1 j:ℚ)*readQ u.2 j)
def window (u : Source) : SlackMachine.Query :=
  (slacks u,epsilon u.1,SlackWindow.radix (dimension u.1) (height u.1))
def compile (u : Source) : BorderSearch.Query := ((coeffs u,coords u),SlackMachine.mask (window u),height u.1)
variable {T : Type} [BitstringEncoding T]
theorem castP {f : T → ℤ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x:ℚ)) := by
  simpa using isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ)) (isPolyTime_pair hf (isPolyTime_const 1)) isPolyTime_divIntRat
theorem mulQ {f g : T → ℚ} (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => f x*g x) :=
  isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_mulRat
theorem coordsP : IsPolyTime coords := idsP (BudgetPadding.left dimListP)
theorem coeffsP : IsPolyTime coeffs :=
  isPolyTime_mapCtx (BudgetPadding.left rowsP) (isPolyTime_mapCtx (BudgetPadding.left coordsP)
    (getP (0:ℤ) (fstP (sndP isPolyTime_fst)) isPolyTime_snd))
theorem slacksP : IsPolyTime slacks := by
  have rp := isPolyTime_snd (α:=Source) (β:=IRow)
  have sum := BudgetPadding.sumP (BudgetPadding.left (C:=IRow) coordsP)
    (mulQ (castP (getP (0:ℤ) (fstP (sndP isPolyTime_fst)) isPolyTime_snd))
      (getP (0:ℚ) (sndP (fstP isPolyTime_fst)) isPolyTime_snd))
  exact isPolyTime_mapCtx (BudgetPadding.left rowsP) (isPolyTime_comp (isPolyTime_pair (castP (sndP rp)) sum) isPolyTime_subRat)
theorem compileP : IsPolyTime compile := by
  have m := lenP dimListP
  have r := LPRounding.plus (LPRounding.times (LPRounding.times (LPRounding.times m m) heightP) boundP) (isPolyTime_const 2)
  have e : IsPolyTime epsilon := isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ)) (isPolyTime_pair (isPolyTime_const 1) divisorP) isPolyTime_divIntRat
  have win : IsPolyTime window := isPolyTime_pair slacksP (BudgetPadding.left (isPolyTime_pair e r))
  have mask := isPolyTime_comp win SlackMachine.maskP
  exact isPolyTime_pair (isPolyTime_pair coeffsP coordsP) (isPolyTime_pair mask (BudgetPadding.left heightP))

theorem slacks_eq (u : Source) : slacks u=List.ofFn ((P u).slack (x u)) := by
  apply List.ext_getElem
  · simp [slacks,rows]
  · intro i h1 h2
    simp only [slacks,rows,List.getElem_map,List.getElem_ofFn,BudgetPadding.total_eq]
    rfl
theorem compile_eq (u : Source) : compile u = BorderSearch.pack (P u) ((P u).nearlyTight (height u.1) (x u)) (height u.1) := by
  have mat : coeffs u = BorderSearch.rectangle (P u).coeff := by
    apply List.ext_getElem
    · simp [coeffs,rows,BorderSearch.rectangle]
    · intro i h1 h2
      simp [coeffs,rows,coords,FlowMachine.range_map,BorderSearch.rectangle,P,system]
  have mask : SlackMachine.mask (window u) = List.ofFn ((P u).nearlyTight (height u.1) (x u)) := by
    simp only [SlackMachine.mask,window,slacks_eq,SlackMachine.cutoff_eq,List.map_ofFn]
    rfl
  rw [compile,mat,mask]
  rfl
theorem bounds (u : Source) : ∀ i j, |(P u).coeff i j| ≤ (height u.1:ℤ) :=
  (limits (dimension u.1,u.1.2)).1
end LPRounding.PrepareRound

/- Serialize the companion's pivot repair. Each adjugate entry is Bird's
determinant of a matrix with one substituted unit row. -/
namespace LPRounding.AdjugateMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine FlowMachine
open Kintali.LinearProgramming PrepareRound
abbrev Core := (Grid × BorderSearch.Basis) × ℕ
def replaced (M : Grid) (t a : ℕ) := BirdMachine.cells M.length fun i j =>
  if i=t then (if j=a then (1:ℤ) else 0) else cell M i j
def cofactor (q : Core) (a t : ℕ) := BirdMachine.eval (replaced q.1.1 t a,q.2)
def pairAt (q : Core) (a : ℕ) := BoundedMachine.get (0,0) q.1.2 a
def liftEntry (q : Core) (j t : ℕ) := ((List.range q.1.2.length).map fun a =>
  if (pairAt q a).2=j then cofactor q a t else 0).sum
def correction (q : Core) (ss : List ℚ) (j : ℕ) := BudgetPadding.total q.1.2.length fun t =>
  (liftEntry q j t:ℚ)*readQ ss (pairAt q t).1
def applyTo (q : Core) (ss ys : List ℚ) (cols : List ℕ) := cols.map fun j =>
  readQ ys j + correction q ss j / (BirdMachine.eval (q.1.1,q.2):ℚ)
variable {A : Type} [BitstringEncoding A]
private theorem replaceP {M : A → Grid} {t a : A → ℕ} (hm : IsPolyTime M) (ht : IsPolyTime t) (ha : IsPolyTime a) :
    IsPolyTime (fun u => replaced (M u) (t u) (a u)) := by
  have top := fstP (isPolyTime_fst (α:=A × ℕ) (β:=ℕ))
  have i := sndP (isPolyTime_fst (α:=A × ℕ) (β:=ℕ))
  have j := isPolyTime_snd (α:=A × ℕ) (β:=ℕ)
  have v := ifP (eqP i (isPolyTime_comp top ht)) (ifP (eqP j (isPolyTime_comp top ha))
    (isPolyTime_const (1:ℤ)) (isPolyTime_const (0:ℤ))) (BirdMachine.entryP (isPolyTime_comp top hm) i j)
  simpa only [replaced,decide_eq_true_eq] using BirdMachine.cellsP hm v
private theorem cofactorP {q : A → Core} {a t : A → ℕ} (hq : IsPolyTime q) (ha : IsPolyTime a) (ht : IsPolyTime t) :
    IsPolyTime (fun u => cofactor (q u) (a u) (t u)) := by
  have mat := replaceP (fstP (fstP hq)) ht ha
  exact isPolyTime_comp (g:=BirdMachine.eval) (isPolyTime_pair mat (sndP hq)) BirdMachine.evalP
private theorem atP {q : A → Core} {a : A → ℕ} (hq : IsPolyTime q) (ha : IsPolyTime a) :
    IsPolyTime (fun u => pairAt (q u) (a u)) := getP (0,0) (sndP (fstP hq)) ha
private theorem liftP {q : A → Core} {j t : A → ℕ} (hq : IsPolyTime q) (hj : IsPolyTime j) (ht : IsPolyTime t) :
    IsPolyTime (fun u => liftEntry (q u) (j u) (t u)) := by
  have src := BudgetPadding.left (C:=ℕ) hq
  have term := ifP (eqP (sndP (atP src isPolyTime_snd)) (BudgetPadding.left hj))
    (cofactorP src isPolyTime_snd (BudgetPadding.left ht)) (isPolyTime_const (0:ℤ))
  simpa only [liftEntry,decide_eq_true_eq] using isPolyTime_comp
    (isPolyTime_mapCtx (idsP (sndP (fstP hq))) term) RecoveryMachine.intSum_poly
private theorem corrP {q : A → Core} {ss : A → List ℚ} {j : A → ℕ} (hq : IsPolyTime q) (hs : IsPolyTime ss) (hj : IsPolyTime j) :
    IsPolyTime (fun u => correction (q u) (ss u) (j u)) := by
  let qr := BudgetPadding.left (C:=ℕ) hq
  exact BudgetPadding.sumP (idsP (sndP (fstP hq))) (mulQ (castP (liftP qr (BudgetPadding.left hj) isPolyTime_snd))
    (getP (0:ℚ) (BudgetPadding.left hs) (fstP (atP qr isPolyTime_snd))))
theorem applyP {q : A → Core} {ss ys : A → List ℚ} {cols : A → List ℕ}
    (hq : IsPolyTime q) (hs : IsPolyTime ss) (hy : IsPolyTime ys) (hc : IsPolyTime cols) :
    IsPolyTime (fun u => applyTo (q u) (ss u) (ys u) (cols u)) := by
  have det := isPolyTime_comp (isPolyTime_pair (fstP (fstP hq)) (sndP hq)) BirdMachine.evalP
  have inv : IsPolyTime (fun z : ℤ => (z:ℚ)⁻¹) := by
    have sign := ifP (BoundedMachine.ltP (isPolyTime_id (α:=ℤ)) (isPolyTime_const 0)) (isPolyTime_const (-1:ℤ)) (isPolyTime_const (1:ℤ))
    have f := isPolyTime_comp (isPolyTime_pair sign isPolyTime_intNatAbs) isPolyTime_divIntRat
    convert f using 1
    funext z
    have az : (z.natAbs:ℚ)=|(z:ℚ)| := by
      rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    by_cases hn : z<0
    · simp [hn,az,abs_of_neg (by exact_mod_cast hn : (z:ℚ)<0),one_div]
    · simp [hn,az,abs_of_nonneg (by exact_mod_cast le_of_not_gt hn : (0:ℚ)≤z),one_div]
  have den := isPolyTime_comp det inv
  have num := corrP (BudgetPadding.left hq) (BudgetPadding.left hs) isPolyTime_snd
  have div := mulQ num (BudgetPadding.left den)
  simpa only [applyTo,div_eq_mul_inv,readQ,BoundedMachine.get] using isPolyTime_mapCtx hc (isPolyTime_comp (isPolyTime_pair (getP (0:ℚ) (BudgetPadding.left hy) isPolyTime_snd) div) isPolyTime_addRat)

variable {m n h : ℕ}
def core (P : System (Fin m) (Fin n)) (s : Minor m n) (h : ℕ) : Core :=
  ((grid (s.matrix P),BorderSearch.code s),h)
private theorem replaced_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (t a : Fin k) :
    replaced (grid M) t.val a.val = grid (M.updateRow t (Pi.single a 1)) := by
  simp only [replaced,BirdMachine.cells,show (grid M).length=k from List.length_ofFn,range_map]
  change List.ofFn _ = List.ofFn _
  congr 1
  funext i
  congr 1
  funext j
  rw [grid_cell M i j]
  by_cases hi : i=t <;> by_cases hj : j=a <;> simp [Matrix.updateRow_apply,hi,hj,Fin.val_inj]
private theorem cof_eq (P : System (Fin m) (Fin n)) (s : Minor m n) (hp : 0<h)
    (bound : ∀ i j, |P.coeff i j|≤(h:ℤ)) (a t : Fin s.rank) :
    cofactor (core P s h) a.val t.val = Minor.adjugate (s.matrix P) a t := by
  have bd : ∀ i j, |((s.matrix P).updateRow t (Pi.single a 1)) i j| ≤ (h:ℤ) := by
    intro i j
    by_cases hi : i=t <;> by_cases hj : j=a <;> simp [Matrix.updateRow_apply,hi,hj,Minor.matrix,bound]
    omega
  simp only [cofactor,core,replaced_eq,BirdMachine.eval_eq_det _ bd,Minor.adjugate,Matrix.of_apply,determinant_eq]
private theorem at_eq (P : System (Fin m) (Fin n)) (s : Minor m n) (a : Fin s.rank) :
    pairAt (core P s h) a.val = ((s.rows a).val,(s.cols a).val) := by
  simp [pairAt,core,BorderSearch.code,BoundedMachine.get]
private theorem lift_eq (P : System (Fin m) (Fin n)) (s : Minor m n) (hp : 0<h)
    (bd : ∀ i j, |P.coeff i j|≤(h:ℤ)) (j : Fin n) (t : Fin s.rank) :
    liftEntry (core P s h) j.val t.val = (s.pivot P).lift j t := by
  have dim : (core P s h).1.2.length=s.rank := List.length_ofFn
  simp only [liftEntry,dim,range_map,List.sum_ofFn,at_eq,cof_eq P s hp bd,
    Minor.pivot,Matrix.mul_apply,Minor.selector,Matrix.of_apply,Fin.val_inj,ite_mul,one_mul,zero_mul]
theorem apply_eq (P : System (Fin m) (Fin n)) (s : Minor m n) (hp : 0<h)
    (bd : ∀ i j, |P.coeff i j|≤(h:ℤ)) (ys : List ℚ) (x : Fin n → ℚ) (yx : ∀ j,readQ ys j.val=x j) :
    applyTo (core P s h) (List.ofFn (P.slack x)) ys (List.range n) = List.ofFn ((s.pivot P).repair P x) := by
  rw [applyTo,range_map]
  congr 1
  funext j
  have dim : (core P s h).1.2.length=s.rank := List.length_ofFn
  have den := BirdMachine.eval_eq_det (s.matrix P) (h:=h) (fun i j => bd _ _)
  change readQ ys j.val + correction (core P s h) _ j.val / (BirdMachine.eval (grid (s.matrix P),h):ℚ) = _
  rw [den,yx]
  simp only [correction,dim,BudgetPadding.total_eq,lift_eq P s hp bd,at_eq]
  simp [readQ,Pivot.repair,Matrix.mulVec,dotProduct,Minor.pivot,div_eq_mul_inv,mul_comm,Matrix.map_apply]
end LPRounding.AdjugateMachine

/- Exact perturbation and rational recovery for the registered LP leaf.
The runtime certificate applies to every typed input under the board's
canonical bitstring encoding. The full root still uses the ellipsoid leaf. -/
namespace LPRounding
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open Kintali.LinearProgramming PrepareRound
def selectedBasis (u : Source) := BorderSearch.basis (compile u)
def recoveryCore (u : Source) : AdjugateMachine.Core :=
  ((BorderSearch.minor (coeffs u) (selectedBasis u),selectedBasis u),height u.1)
def runRound (u : Source) := AdjugateMachine.applyTo (recoveryCore u) (slacks u) u.2 (coords u)
theorem runRoundP : IsPolyTime runRound := by
  have b : IsPolyTime selectedBasis := isPolyTime_comp (g:=BorderSearch.basis) compileP BorderSearch.basisP
  have minor := isPolyTime_comp (isPolyTime_pair coeffsP b) BorderSearch.minorP
  have ctx : IsPolyTime recoveryCore := isPolyTime_pair (isPolyTime_pair minor b) (BudgetPadding.left heightP)
  exact AdjugateMachine.applyP ctx slacksP isPolyTime_snd coordsP

theorem runRound_eq (u : Source) : runRound u=roundPoint u := by
  let on := (P u).nearlyTight (height u.1) (x u)
  let s := Minor.choose (P u) on
  have basis : selectedBasis u=BorderSearch.code s := by
    unfold selectedBasis
    rw [compile_eq]
    exact BorderSearch.basis_eq _ _ (bounds u)
  have mat : coeffs u=BorderSearch.rectangle (P u).coeff := congrArg (fun v : BorderSearch.Query => v.1.1) (compile_eq u)
  have ctx : recoveryCore u=AdjugateMachine.core (P u) s (height u.1) := by
    simp only [recoveryCore,mat,basis,BorderSearch.minor_eq,AdjugateMachine.core]
  rw [runRound,ctx,slacks_eq]
  exact AdjugateMachine.apply_eq (P u) s (height_pos u.1) (bounds u) u.2 (x u) (fun _ => rfl)

theorem roundPointP : IsPolyTime roundPoint := (funext runRound_eq) ▸ runRoundP
theorem perturbation_leaf : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1_H1_R1.H1 :=
  leaf_of_round roundPointP
end LPRounding

theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1_H1_R1.H1 :=
  LPRounding.perturbation_leaf
