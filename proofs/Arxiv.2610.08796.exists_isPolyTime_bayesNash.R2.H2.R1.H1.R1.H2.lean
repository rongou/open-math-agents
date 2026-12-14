import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H1_R1
import Mathlib

-- Step Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H2.R1.H1.R1.H2
-- Credit: @amtamasi
/-! Exact coordinate endpoints for the Kintali coverage cells in Vincent Conitzer’s Bayesian game.
The monotone two-variable decision test follows the path and cycle approach of Shostak and Aspvall–Shiloach. Hochbaum–Naor Section 2 provides the one-coordinate classifier interface. Arithmetic, Cramér estimates and rational recovery adapt paynebrowning’s #35697 and #35071. The shared machine development draws on the Collins companion formalization.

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

  refine simulateSteps (C.embedF (Sum.inl 0) v1 v3) ?_ heval
  rintro ⟨_ | lf,vf,Sf⟩ y h
  · cases h
  · cases h; exact congrArg some (comp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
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

  refine simulateSteps (C.embedG v1 v2) ?_ heval
  rintro ⟨_ | lg,vg,Sg⟩ y h
  · cases h
  · cases h; exact congrArg some (comp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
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
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : fstTM.step (mkFstCfg (some 0) none (delimit (b :: xs) ++ rest) acc) =
        some (mkFstCfg (some 0) none (delimit xs ++ rest) (b :: acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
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
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b zs ih =>
    have hstep : fstTM.step (mkFstCfg (some 2) none acc (b :: zs)) =
        some (mkFstCfg (some 2) none (b :: acc) zs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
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

  refine simulateSteps (C.embedI (Sum.inl 2) v1 v3 baseStk) ?_ heval
  rintro ⟨_ | li,vi,Si⟩ y h
  · cases h
  · cases h; exact congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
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

  refine simulateSteps (C.embedS (Sum.inl 9) v1 v2 baseStk) ?_ heval
  rintro ⟨_ | ls,vs,Ss⟩ y h
  · cases h
  · cases h; exact congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inr (Sum.inl C.tmI.k₀))
      (C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
      simp [FoldData.fStmt, hw]
    · intro k hki1 _; exact Function.update_of_ne hki1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) (ws.map C.outI.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 2)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 2)) C.initVar S') := by
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _; exact Function.update_of_ne hk0 _ _
  | cons b gs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 0) (delimit gs ++ rest))
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 4)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 4)) C.initVar S') := by
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 8)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S') := by
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
      simp [FoldData.fStmt, hw]
    · intro k hks1 _; exact Function.update_of_ne hks1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) (ws.map C.outS.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 9)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 9)) C.initVar S') := by
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
      simp [FoldData.fStmt, h1]
    · intro k hk1; exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update S (Sum.inl 1) ys
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 10)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 10)) C.initVar S') := by
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
      simp [FoldData.fStmt, h2]
    · intro k hk2 _; exact Function.update_of_ne hk2 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) zs)
      (Sum.inl 0) (b :: S (Sum.inl 0))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 11)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S') := by
      change TM2.step C.fStmt ⟨_,_,_⟩ = some ⟨_,_,_⟩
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
  have run := isPolyTime_comp (isPolyTime_pair (isPolyTime_snd (α:=Bool) (β:=β × β))
    (isPolyTime_comp isPolyTime_fst flagP)) fold
  convert run using 1
  funext ⟨b,u,v⟩
  cases b <;> rfl
theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair ht he)) isPolyTime_select
private theorem consP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) :=
  PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod isPolyTime_id (fun _ => rfl)

private theorem reverseOntoP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.2.reverse ++ p.1) := by
  let step (p : (List α × List α) × α) := p.2 :: p.1.2
  have hs : IsPolyTime step := isPolyTime_comp
    (isPolyTime_pair isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd)) consP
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
  have rev := isPolyTime_comp (isPolyTime_pair (isPolyTime_const ([] : List α))
    (isPolyTime_fst (α:=List α) (β:=List α))) reverseOntoP
  simpa only [List.append_nil,List.reverse_reverse] using
    isPolyTime_comp (isPolyTime_pair isPolyTime_snd rev) reverseOntoP
private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
theorem isPolyTime_flatMap {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ]
    {h : γ → List δ} (hh : IsPolyTime h) :
    IsPolyTime (fun xs : List γ => xs.flatMap h) := by
  obtain ⟨polyH,sizeH⟩ := outputSize hh
  let B : Polynomial ℕ := Polynomial.X * polyH
  have hStep : IsPolyTime (fun p : (Bool × List δ) × γ => p.1.2 ++ h p.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd hh))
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
      exact (sizeH g).trans (poly_eval_mono polyH hg_len)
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
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 0) false (delimit (b :: xs) ++ rest) acc []) =
        some (mkAddCfg (some 0) false (delimit xs ++ rest) (b :: acc) []) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 1) false s0 (b :: zs) acc) =
        some (mkAddCfg (some 1) false s0 zs (b :: acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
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
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 3) false acc (b :: zs) []) =
        some (mkAddCfg (some 3) false (b :: acc) zs []) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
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
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 0) true (delimit (b :: xs) ++ rest) acc []) =
        some (mkLeCfg (some 0) true (delimit xs ++ rest) (b :: acc) []) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b zs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 1) true s0 (b :: zs) acc) =
        some (mkLeCfg (some 1) true s0 zs (b :: acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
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
theorem isPolyTime_unaryBitLenSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) := by
  have bits := isPolyTime_comp (readBitsP (α:=α)) (isPolyTime_map (isPolyTime_const (α:=Bool) true))
  simpa only [List.map_const',List.length_reverse,List.replicate_succ] using
    isPolyTime_comp (isPolyTime_pair (isPolyTime_const true) bits) consP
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
  have hu : IsPolyTime upd := isPolyTime_comp (isPolyTime_pair acc acc) isPolyTime_addNat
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
    isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) fold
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
theorem isPolyTime_ratNum : IsPolyTime Rat.num :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_ratDen : IsPolyTime Rat.den :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)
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
namespace FixedCoverage
open Arxiv.«2610.08796» ComplexityTheory
def tab {α : Type} (n : ℕ) (f : ℕ → α) := (List.range n).map f
lemma tab_get {α : Type} (n : ℕ) (f : ℕ → α) (i : Fin n) (d : α) :
    ((tab n f)[i.val]?).getD d = f i.val := by simp [tab, i.isLt]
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
def size1 (x : A) := (bitEncode x).length + 1
theorem sizeP : IsPolyTime (size1 (A := A)) := by
  unfold size1
  simpa only [List.length_replicate] using lenP (isPolyTime_unaryBitLenSucc (α := A))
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
def largest (xs : List ℕ) := xs.foldl max 0
lemma fold_max_mem (xs : List ℕ) (a : ℕ) : xs.foldl max a = a ∨ xs.foldl max a ∈ xs := by
  induction xs generalizing a with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    obtain h | h := ih (max a b)
    · rcases le_total a b with hab | hba
      · exact Or.inr (List.mem_cons.mpr (Or.inl (h.trans (max_eq_right hab))))
      · exact Or.inl (h.trans (max_eq_left hba))
    · exact Or.inr (List.mem_cons_of_mem _ h)
lemma fold_max_le (xs : List ℕ) (a k : ℕ) :
    xs.foldl max a ≤ k ↔ a ≤ k ∧ ∀ x ∈ xs, x ≤ k := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih => simp [ih, and_assoc]
theorem largest_poly : IsPolyTime largest := by
  have hmax : IsPolyTime (fun p : (Bool × ℕ) × ℕ => max p.1.2 p.2) := by
    have test := isPolyTime_comp (isPolyTime_pair (sndP (isPolyTime_fst (α := Bool × ℕ) (β := ℕ))) isPolyTime_snd) isPolyTime_leNat
    simpa only [max_def,decide_eq_true_eq] using isPolyTime_ite test isPolyTime_snd (sndP isPolyTime_fst)
  have h := isPolyTime_foldlCtx (isPolyTime_const 0) hmax Polynomial.X (by
    intro a done rem
    obtain eq | mem := fold_max_mem done 0
    · change (bitEncode (done.foldl max 0)).length ≤ _
      rw [eq]; exact Nat.zero_le _
    · have b := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem mem)
      exact b.trans (by simp [bitEncode_pair]))
  exact isPolyTime_comp (f := fun xs : List ℕ => (false,xs)) (g := fun p : Bool × List ℕ => p.2.foldl max 0) (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) h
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
section Machines
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
end Machines
section Serialization
variable {n m : ℕ}
end Serialization
end RecoveryMachine
end



-- Projection
section
namespace BoxProjection
open BigOperators
structure Row (n : ℕ) where
  coeff : Fin n → ℚ
  slope : ℚ
  offset : ℚ
def value (r : Row n) (x : Fin n → ℚ) (z : ℚ) :=
  (∑ j, r.coeff j * x j) + r.slope * z + r.offset
def constant (n : ℕ) (c : ℚ) : Row n := ⟨fun _ => 0,0,c⟩
def scale (c : ℚ) (r : Row n) : Row n := ⟨fun j => c*r.coeff j,c*r.slope,c*r.offset⟩
def sub (r s : Row n) : Row n := ⟨fun j => r.coeff j - s.coeff j,r.slope-s.slope,r.offset-s.offset⟩
def tail (r : Row (n+1)) : Row n := ⟨fun j => r.coeff j.succ,r.slope,r.offset⟩
def boundary (r : Row (n+1)) : Row n := scale (-(r.coeff 0)⁻¹) (tail r)
@[simp] theorem value_constant (c : ℚ) (x : Fin n → ℚ) (z : ℚ) : value (constant n c) x z = c := by
  simp [constant,value]
@[simp] theorem value_scale (c : ℚ) (r : Row n) (x : Fin n → ℚ) (z : ℚ) :
    value (scale c r) x z = c * value r x z := by
  simp only [value,scale,mul_assoc,← Finset.mul_sum]
  ring
@[simp] theorem value_sub (r s : Row n) (x : Fin n → ℚ) (z : ℚ) :
    value (sub r s) x z = value r x z - value s x z := by
  simp only [value,sub,sub_mul,Finset.sum_sub_distrib]
  ring
theorem value_cons (r : Row (n+1)) (u : ℚ) (x : Fin n → ℚ) (z : ℚ) :
    value r (Fin.cons u x) z = r.coeff 0 * u + value (tail r) x z := by
  simp only [value,tail,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring
theorem value_boundary (r : Row (n+1)) (x : Fin n → ℚ) (z : ℚ) :
    value (boundary r) x z = -value (tail r) x z / r.coeff 0 := by
  simp [boundary,div_eq_mul_inv,mul_comm]
def lowers (rs : List (Row (n+1))) := constant n 0 :: (rs.filter (fun r => 0 < r.coeff 0)).map boundary
def uppers (rs : List (Row (n+1))) := constant n 1 :: (rs.filter (fun r => r.coeff 0 < 0)).map boundary
def fixedRows (rs : List (Row (n+1))) := (rs.filter (fun r => r.coeff 0 = 0)).map tail
def eliminate (rs : List (Row (n+1))) :=
  fixedRows rs ++ (lowers rs).flatMap (fun l => (uppers rs).map fun u => sub u l)
def Sat (rs : List (Row n)) (x : Fin n → ℚ) (z : ℚ) := ∀ r ∈ rs, 0 ≤ value r x z
def Box (x : Fin n → ℚ) := ∀ j, 0 ≤ x j ∧ x j ≤ 1
theorem bounds_iff (rs : List (Row (n+1))) (x : Fin n → ℚ) (z u : ℚ) :
    (0 ≤ u ∧ u ≤ 1) ∧ Sat rs (Fin.cons u x) z ↔
    Sat (fixedRows rs) x z ∧ (∀ l ∈ lowers rs, value l x z ≤ u) ∧
      (∀ h ∈ uppers rs, u ≤ value h x z) := by
  constructor
  · rintro ⟨hu,hs⟩
    constructor
    · intro r hr
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
      obtain ⟨hq,hz⟩ := List.mem_filter.mp hq
      have hh := hs q hq
      simpa [value_cons,of_decide_eq_true hz] using hh
    constructor
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hm
      · simpa using hu.1
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hq,hp⟩ := List.mem_filter.mp hq
      rw [value_boundary,div_le_iff₀ (of_decide_eq_true hp)]
      have hh := hs q hq
      rw [value_cons] at hh
      linarith only [hh]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hm
      · simpa using hu.2
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hq,hn⟩ := List.mem_filter.mp hq
      rw [value_boundary,le_div_iff_of_neg (of_decide_eq_true hn)]
      have hh := hs q hq
      rw [value_cons] at hh
      linarith only [hh]
  · rintro ⟨hf,hl,hh⟩
    refine ⟨⟨by simpa using hl _ (List.mem_cons_self ..),by simpa using hh _ (List.mem_cons_self ..)⟩,?_⟩
    intro q hq
    rw [value_cons]
    rcases lt_trichotomy (q.coeff 0) 0 with hn|hz|hp
    · have h := hh (boundary q) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true hn⟩,rfl⟩))
      rw [value_boundary,le_div_iff_of_neg hn] at h
      linarith only [h]
    · have h := hf (tail q) (List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true hz⟩,rfl⟩)
      simpa [hz] using h
    · have h := hl (boundary q) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true hp⟩,rfl⟩))
      rw [value_boundary,div_le_iff₀ hp] at h
      linarith only [h]
theorem eliminate_iff (rs : List (Row (n+1))) (x : Fin n → ℚ) (z : ℚ) :
    Sat (eliminate rs) x z ↔ ∃ u, (0 ≤ u ∧ u ≤ 1) ∧ Sat rs (Fin.cons u x) z := by
  simp only [bounds_iff]
  constructor
  · intro hs
    let ls := (lowers rs).map (fun q => value q x z)
    have hne : ls ≠ [] := by simp [ls,lowers]
    obtain ⟨u,hu⟩ : ∃ u, ls.max? = some u := Option.isSome_iff_exists.mp (List.isSome_max?_of_ne_nil hne)
    obtain ⟨member,largest⟩ := List.max?_eq_some_iff.mp hu
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp member
    refine ⟨u,(fun q hq => hs _ (List.mem_append_left _ hq)),?_,?_⟩
    · intro q hq
      exact largest _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
    · intro q hq
      have h := hs (sub q l) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨q,hq,rfl⟩⟩))
      rw [value_sub,eq] at h
      linarith
  · rintro ⟨u,hf,hl,hh⟩ q hq
    rcases List.mem_append.mp hq with h|h
    · exact hf q h
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    rw [value_sub]
    exact sub_nonneg.mpr ((hl _ ha).trans (hh _ hb))
def project : (n : ℕ) → List (Row n) → List (Row 0)
  | 0, rs => rs
  | n+1, rs => project n (eliminate rs)
theorem project_spec (n : ℕ) (rs : List (Row n)) (z : ℚ) :
    Sat (project n rs) Fin.elim0 z ↔ ∃ x, Box x ∧ Sat rs x z := by
  induction n with
  | zero =>
    constructor
    · exact fun h => ⟨Fin.elim0,fun j => Fin.elim0 j,h⟩
    · rintro ⟨x,_,h⟩
      have eq : x = (Fin.elim0 : Fin 0 → ℚ) := Subsingleton.elim _ _
      subst x
      exact h
  | succ n ih =>
    rw [project,ih]
    constructor
    · rintro ⟨x,hb,h⟩
      obtain ⟨u,hu,hs⟩ := (eliminate_iff rs x z).mp h
      exact ⟨Fin.cons u x,Fin.forall_fin_succ.mpr ⟨hu,hb⟩,hs⟩
    · rintro ⟨x,hb,h⟩
      let y := fun i : Fin n => x i.succ
      have he : Fin.cons (x 0) y = x := by ext i; exact Fin.cases (by simp) (by simp [y]) i
      refine ⟨y,fun i => hb i.succ,(eliminate_iff rs y z).mpr ⟨x 0,hb 0,?_⟩⟩
      rwa [he]
def scalar (r : Row 0) : Row 1 := ⟨fun _ => r.slope,0,r.offset⟩
def residual (rs : List (Row n)) := (project n rs).map scalar
def numbers (rs : List (Row 0)) := rs.map (fun r => value r Fin.elim0 0)
def ends (rs : List (Row n)) : ℚ × ℚ :=
  (((numbers (lowers (residual rs))).max?).getD 0, ((numbers (uppers (residual rs))).min?).getD 1)
theorem scalar_spec (rs : List (Row n)) (z : ℚ) :
    Sat (residual rs) (Fin.cons z Fin.elim0) 0 ↔ ∃ x, Box x ∧ Sat rs x z := by
  rw [← project_spec]
  simp [Sat,residual,scalar,value]
theorem ends_spec (rs : List (Row n))
    (feasible : ∃ z, (0 ≤ z ∧ z ≤ 1) ∧ ∃ x, Box x ∧ Sat rs x z) :
    ∀ z, ((0 ≤ z ∧ z ≤ 1) ∧ ∃ x, Box x ∧ Sat rs x z) ↔ (ends rs).1 ≤ z ∧ z ≤ (ends rs).2 := by
  let lo := lowers (residual rs)
  let hi := uppers (residual rs)
  obtain ⟨a,ha⟩ : ∃ a, (numbers lo).max? = some a := Option.isSome_iff_exists.mp
    (List.isSome_max?_of_ne_nil (by simp [numbers,lo,lowers]))
  obtain ⟨b,hb⟩ : ∃ b, (numbers hi).min? = some b := Option.isSome_iff_exists.mp
    (List.isSome_min?_of_ne_nil (by simp [numbers,hi,uppers]))
  obtain ⟨z₀,hbox,hx⟩ := feasible
  have hfix := ((bounds_iff (residual rs) Fin.elim0 0 z₀).mp ⟨hbox,(scalar_spec rs z₀).mpr hx⟩).1
  intro z
  rw [← scalar_spec,bounds_iff]
  change _ ↔ ((numbers lo).max?).getD 0 ≤ z ∧ z ≤ ((numbers hi).min?).getD 1
  rw [ha,hb]
  simp only [Option.getD_some,List.max?_le_iff ha,List.le_min?_iff hb]
  simpa only [numbers,List.forall_mem_map] using
    (and_iff_right hfix : (Sat (fixedRows (residual rs)) Fin.elim0 0 ∧
      (∀ r ∈ lo, value r Fin.elim0 0 ≤ z) ∧ (∀ r ∈ hi, z ≤ value r Fin.elim0 0)) ↔ _)
end BoxProjection
end

-- ProjectionCell
section
namespace CoverageProjection
open Arxiv.«2610.08796» ComplexityTheory BoxProjection BigOperators
abbrev Mask := (List Bool × List Bool) × List (List Bool)
abbrev Query := (GameInput × Mask) × ℕ
def mark (m : Mask) (i j : ℕ) := ((m.2[i]?.getD [])[j]?).getD false
def util (g : GameInput) (x : Fin g.numTargets → ℚ) (i : Fin g.numTypes) (j : Fin g.numTargets) :=
  (1-x j)*(g.attackerPayoff i j).1+x j*(g.attackerPayoff i j).2
def Cell (g : GameInput) (m : Mask) (x : Fin g.numTargets → ℚ) :=
  (∀ j, (0 ≤ x j ∧ x j ≤ 1) ∧ (m.1.1[j.val]?.getD false = false → x j = 0) ∧
    (m.1.2[j.val]?.getD false = false → x j = 1)) ∧
  ∀ i j k, mark m i.val j.val = true → util g x i k ≤ util g x i j
def axis (j : Fin n) (a b : ℚ) : Row n := ⟨fun k => if j=k then a else 0,0,b⟩
def parameter (n : ℕ) : Row n := ⟨fun _ => 0,1,0⟩
@[simp] theorem value_axis (j : Fin n) (a b : ℚ) (x : Fin n → ℚ) (z : ℚ) :
    value (axis j a b) x z = a*x j+b := by simp [value,axis,ite_mul]
@[simp] theorem value_parameter (x : Fin n → ℚ) (z : ℚ) : value (parameter n) x z = z := by
  simp [value,parameter]
def payoff (g : GameInput) (i : Fin g.numTypes) (j : Fin g.numTargets) :=
  axis j ((g.attackerPayoff i j).2-(g.attackerPayoff i j).1) (g.attackerPayoff i j).1
@[simp] theorem value_payoff (g : GameInput) (x : Fin g.numTargets → ℚ) (z : ℚ)
    (i : Fin g.numTypes) (j : Fin g.numTargets) : value (payoff g i j) x z = util g x i j := by
  rw [payoff,value_axis,util]; ring
def statuses (g : GameInput) (m : Mask) := (List.finRange g.numTargets).flatMap fun j =>
  [if m.1.1[j.val]?.getD false then constant _ 0 else axis j (-1) 0,
   if m.1.2[j.val]?.getD false then constant _ 0 else axis j 1 (-1)]
def ties (g : GameInput) (m : Mask) := (List.finRange g.numTypes).flatMap fun i =>
  (List.finRange g.numTargets).flatMap fun j =>
    if mark m i.val j.val then
      (List.finRange g.numTargets).map fun k => sub (payoff g i j) (payoff g i k)
    else []
def rows (g : GameInput) (m : Mask) (j : Fin g.numTargets) :=
  [sub (axis j 1 0) (parameter _),sub (parameter _) (axis j 1 0)] ++ statuses g m ++ ties g m
theorem statuses_iff (g : GameInput) (m : Mask) (x : Fin g.numTargets → ℚ) (z : ℚ)
    (hb : Box x) :
    Sat (statuses g m) x z ↔ ∀ j : Fin g.numTargets,
      (m.1.1[j.val]?.getD false = false → x j = 0) ∧
      (m.1.2[j.val]?.getD false = false → x j = 1) := by
  unfold Sat statuses
  simp only [List.forall_mem_flatMap,List.mem_finRange,forall_const,List.forall_mem_cons]
  apply forall_congr'
  intro j
  have h := hb j
  cases h₁ : m.1.1[j.val]?.getD false <;> cases h₂ : m.1.2[j.val]?.getD false <;> simp <;> constructor <;> grind
theorem ties_iff (g : GameInput) (m : Mask) (x : Fin g.numTargets → ℚ) (z : ℚ) :
    Sat (ties g m) x z ↔ ∀ i j k, mark m i.val j.val = true → util g x i k ≤ util g x i j := by
  unfold Sat ties
  simp only [List.forall_mem_flatMap,List.mem_finRange,forall_const]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  cases h : mark m i.val j.val <;> simp [sub_nonneg]
theorem rows_iff (g : GameInput) (m : Mask) (j : Fin g.numTargets) (x : Fin g.numTargets → ℚ) (z : ℚ) :
    Box x ∧ Sat (rows g m j) x z ↔ Cell g m x ∧ x j = z := by
  have parts : Sat (rows g m j) x z ↔ (z ≤ x j ∧ x j ≤ z) ∧ Sat (statuses g m) x z ∧ Sat (ties g m) x z := by
    unfold rows Sat
    rw [List.forall_mem_append,List.forall_mem_append]
    simp [sub_nonneg,and_assoc]
  rw [parts,ties_iff]
  constructor
  · rintro ⟨hb,⟨lo,hi⟩,hf,ht⟩
    have hs := (statuses_iff g m x z hb).mp hf
    exact ⟨⟨fun k => ⟨hb k,hs k⟩,ht⟩,le_antisymm hi lo⟩
  · rintro ⟨hc,rfl⟩
    have hb : Box x := fun k => (hc.1 k).1
    exact ⟨hb,⟨le_rfl,le_rfl⟩,(statuses_iff g m x _ hb).mpr (fun k => (hc.1 k).2),hc.2⟩
def endpoints (p : Query) : ℚ × ℚ :=
  if h : p.2 < p.1.1.numTargets then ends (rows p.1.1 p.1.2 ⟨p.2,h⟩) else (0,0)
theorem interval_spec (g : GameInput) (m : Mask) (j : Fin g.numTargets) (h : ∃ x, Cell g m x) :
    ∀ z, (∃ x, Cell g m x ∧ x j = z) ↔
      (endpoints ((g,m),j.val)).1 ≤ z ∧ z ≤ (endpoints ((g,m),j.val)).2 := by
  have eqn (z : ℚ) : (∃ x, Cell g m x ∧ x j = z) ↔
      (0 ≤ z ∧ z ≤ 1) ∧ ∃ x, Box x ∧ Sat (rows g m j) x z := by
    constructor
    · rintro ⟨x,hc,rfl⟩
      exact ⟨(hc.1 j).1, x, (rows_iff g m j x _).mpr ⟨hc,rfl⟩⟩
    · rintro ⟨_,x,hx⟩
      exact ⟨x,(rows_iff g m j x _).mp hx⟩
  obtain ⟨x,hx⟩ := h
  intro z
  simpa only [endpoints,dif_pos j.isLt,Fin.eta] using
    (eqn z).trans (ends_spec (rows g m j) ⟨x j,(eqn _).mp ⟨x,hx,rfl⟩⟩ z)
theorem projection_obligation :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H1_R1.H2 ↔
    ∃ F : Query → ℚ × ℚ, IsPolyTime F ∧ ∀ g m, g.Valid → (∃ x, Cell g m x) →
      ∀ j : Fin g.numTargets, F ((g,m),j.val) = endpoints ((g,m),j.val) := by
  constructor
  · rintro ⟨F,hF,hs⟩
    refine ⟨F,hF,?_⟩
    intro g m hg h j
    obtain ⟨⟨a,ha,al⟩,⟨b,hb,bu⟩,bounds⟩ := hs g m hg h j
    have spec := interval_spec g m j h
    have la := (spec _).mp ⟨a,ha,al⟩
    have ub := (spec _).mp ⟨b,hb,bu⟩
    have ordered := la.1.trans la.2
    obtain ⟨l,hl,lval⟩ := (spec _).mpr ⟨le_rfl,ordered⟩
    obtain ⟨u,hu,uval⟩ := (spec _).mpr ⟨ordered,le_rfl⟩
    exact Prod.ext (le_antisymm ((bounds l hl).1.trans_eq lval) la.1)
      (le_antisymm ub.2 (uval ▸ (bounds u hu).2))
  · rintro ⟨F,hF,he⟩
    refine ⟨F,hF,?_⟩
    intro g m hg
    dsimp only
    intro h j
    rw [he g m hg h j]
    have spec := interval_spec g m j h
    obtain ⟨x,hx⟩ := h
    have w := (spec _).mp ⟨x,hx,rfl⟩
    have ordered := w.1.trans w.2
    exact ⟨(spec _).mpr ⟨le_rfl,ordered⟩,(spec _).mpr ⟨ordered,le_rfl⟩,
      fun v hv => (spec _).mp ⟨v,hv,rfl⟩⟩
end CoverageProjection
end

-- EndpointSource
section
namespace KintaliCramer
open Arxiv.«2610.08796» BigOperators BitstringEncoding
private lemma natAbs_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
private lemma sum_fin_get_eq_list_sum {α : Type*} (l : List α) (f : α → ℕ) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, List.map_cons,
      List.sum_cons] at ih ⊢
    exact congrArg (f a + ·) ih
/-- Vertex Cramér minimization: on a nonempty bounded integer polytope `A x ≤ b` with entry bound
`B`, there exists a rational vertex `xQ : Fin k → ℚ` minimizing `x coord` with
`(xQ coord).den ≤ k! * B^k`. -/
lemma polytope_min_cramer {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℤ)
    (coord : Fin k) (B : ℕ) (hA_bd : ∀ i j, (A i j).natAbs ≤ B)
    (R : ℝ)
    (hP_ne : ∃ x : Fin k → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ))
    (hP_bdd : ∀ x : Fin k → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) → ∀ j, |x j| ≤ R) :
    ∃ xQ : Fin k → ℚ,
      (∀ i, ∑ j, (A i j : ℚ) * xQ j ≤ (b i : ℚ)) ∧
      (∀ x : Fin k → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) → (xQ coord : ℝ) ≤ x coord) ∧
      (xQ coord).den ≤ Nat.factorial k * B ^ k := by
  classical
  let P : Set (Fin k → ℝ) := {x | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)}
  have hP_comp : IsCompact P := by
    have hBox : IsCompact (Set.pi Set.univ fun _ : Fin k => Set.Icc (-R) R) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : P ⊆ Set.pi Set.univ fun _ : Fin k => Set.Icc (-R) R := fun x hx j _ =>
      abs_le.mp (hP_bdd x hx j)
    have hclosed : IsClosed P := by
      have heq : P = ⋂ i : Fin m, {x : Fin k → ℝ | ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)} := by
        ext x; simp [P]
      rw [heq]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))
          continuous_const
    exact hBox.of_isClosed_subset hclosed hsub
  obtain ⟨x0, hx0P, hx0min⟩ := hP_comp.exists_isMinOn hP_ne (continuous_apply coord).continuousOn
  let Mval : ℝ := x0 coord
  let F : Set (Fin k → ℝ) := {x ∈ P | x coord = Mval}
  have hF_ne : F.Nonempty := ⟨x0, hx0P, rfl⟩
  let Arow : Fin m → (Fin k → ℝ) := fun i j => (A i j : ℝ)
  let tight (x : Fin k → ℝ) : Finset (Fin m) :=
    Finset.univ.filter fun i => ∑ j, (A i j : ℝ) * x j = (b i : ℝ)
  let rk (x : Fin k → ℝ) : ℕ :=
    Module.finrank ℝ (Submodule.span ℝ (Arow '' (tight x : Set (Fin m))))
  have hrk_le : ∀ x, rk x ≤ k := fun x => by
    have := Submodule.finrank_le (Submodule.span ℝ (Arow '' (tight x : Set (Fin m))))
    simpa [Module.finrank_fin_fun] using this
  let rkSet : Finset ℕ := (Finset.range (k + 1)).filter fun r => ∃ x ∈ F, rk x = r
  have hrkSet_ne : rkSet.Nonempty :=
    ⟨rk x0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le x0)), x0, ⟨hx0P, rfl⟩, rfl⟩⟩
  obtain ⟨xstar, hxstarF, hxstar_rk⟩ := (Finset.mem_filter.mp (Finset.max'_mem rkSet hrkSet_ne)).2
  have hxstar_maxrk : ∀ x ∈ F, rk x ≤ rk xstar := by
    intro x hxF
    rw [hxstar_rk]
    exact Finset.le_max' rkSet (rk x)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le x)), x, hxF, rfl⟩)
  have hrk_full : rk xstar = k := by
    by_contra hne
    have hlt : rk xstar < k := lt_of_le_of_ne (hrk_le xstar) hne
    let S := Submodule.span ℝ (Arow '' (tight xstar : Set (Fin m)))
    let L' : (Fin k → ℝ) →ₗ[ℝ] (S →ₗ[ℝ] ℝ) :=
      { toFun := fun d =>
          { toFun := fun v => ∑ j, v.1 j * d j
            map_add' := fun v1 v2 => by simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
        map_add' := fun d1 d2 => by ext v; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c d => by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            LinearMap.smul_apply, RingHom.id_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L') := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L'
      have h2 : Module.finrank ℝ (LinearMap.range L') ≤ Module.finrank ℝ (S →ₗ[ℝ] ℝ) :=
        Submodule.finrank_le _
      have h3 : Module.finrank ℝ (S →ₗ[ℝ] ℝ) = Module.finrank ℝ S := by
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
      have h4 : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
      have hltS : Module.finrank ℝ S < k := hlt
      omega
    have hker_ne : LinearMap.ker L' ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨d, hd_ker, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hd_orth : ∀ v ∈ S, ∑ j, v j * d j = 0 := fun v hv => by
      have := LinearMap.congr_fun (LinearMap.mem_ker.mp hd_ker) ⟨v, hv⟩
      simpa [L'] using this
    have hd_tight : ∀ i ∈ tight xstar, ∑ j, (A i j : ℝ) * d j = 0 := fun i hi =>
      hd_orth (Arow i) (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hd_coord : d coord = 0 := by
      by_contra hne0
      let Slack := (Finset.univ \ tight xstar).filter fun i => ∑ j, (A i j : ℝ) * d j ≠ 0
      let t0 : ℝ := if hSl : Slack.Nonempty then
          (Slack.image fun i => ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j|).min'
            (hSl.image _)
        else 1
      have ht0_pos : 0 < t0 := by
        by_cases hSl : Slack.Nonempty
        · have hmem : t0 ∈ Slack.image fun i =>
              ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j| := by
            simp only [t0, dif_pos hSl]; exact Finset.min'_mem _ _
          obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hmem
          have hnt : i ∉ tight xstar := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
          have hne_ad : ∑ j, (A i j : ℝ) * d j ≠ 0 := (Finset.mem_filter.mp hi).2
          have hlt_i : ∑ j, (A i j : ℝ) * xstar j < (b i : ℝ) :=
            lt_of_le_of_ne (hxstarF.1 i) fun h => hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          rw [← hi_eq]
          exact div_pos (by linarith) (abs_pos.mpr hne_ad)
        · simp only [t0, dif_neg hSl]; exact zero_lt_one
      let sgn : ℝ := if 0 < d coord then -1 else 1
      let xnew : Fin k → ℝ := fun j => xstar j + (sgn * t0) * d j
      have hxnewP : xnew ∈ P := by
        intro i
        have hcalc : ∑ j, (A i j : ℝ) * xnew j =
            (∑ j, (A i j : ℝ) * xstar j) + (sgn * t0) * ∑ j, (A i j : ℝ) * d j := by
          simp only [xnew, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcalc]
        by_cases hit : i ∈ tight xstar
        · rw [hd_tight i hit, mul_zero, add_zero]; exact hxstarF.1 i
        · by_cases had : ∑ j, (A i j : ℝ) * d j = 0
          · rw [had, mul_zero, add_zero]; exact hxstarF.1 i
          · have hiSl : i ∈ Slack :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, had⟩
            have hle_t0 : t0 ≤ ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j| := by
              have hSl : Slack.Nonempty := ⟨i, hiSl⟩
              simp only [t0, dif_pos hSl]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hiSl)
            have h1 : t0 * |∑ j, (A i j : ℝ) * d j| ≤ (b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j :=
              (le_div_iff₀ (abs_pos.mpr had)).mp hle_t0
            have h2 : (sgn * t0) * ∑ j, (A i j : ℝ) * d j ≤ t0 * |∑ j, (A i j : ℝ) * d j| := by
              have hsgn : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> simp
              calc (sgn * t0) * ∑ j, (A i j : ℝ) * d j
                  ≤ |(sgn * t0) * ∑ j, (A i j : ℝ) * d j| := le_abs_self _
                _ = |sgn| * |t0| * |∑ j, (A i j : ℝ) * d j| := by simp [abs_mul]
                _ = t0 * |∑ j, (A i j : ℝ) * d j| := by rw [hsgn, abs_of_pos ht0_pos, one_mul]
            linarith
      have hlt_M : xnew coord < Mval := by
        have hneg_prod : sgn * d coord < 0 := by
          dsimp only [sgn]; split_ifs with h
          · linarith
          · have : d coord < 0 := lt_of_le_of_ne (not_lt.mp h) hne0; linarith
        dsimp only [xnew]; rw [hxstarF.2]
        have : (sgn * t0) * d coord < 0 := by
          have : (sgn * t0) * d coord = t0 * (sgn * d coord) := by ring
          rw [this]; exact mul_neg_of_pos_of_neg ht0_pos hneg_prod
        linarith
      have hge_M : Mval ≤ xnew coord := hx0min hxnewP
      linarith
    let PosRows := (Finset.univ \ tight xstar).filter fun i => 0 < ∑ j, (A i j : ℝ) * d j
    have hPos_ne : PosRows.Nonempty := by
      by_contra hempty
      have hle0 : ∀ i, ∑ j, (A i j : ℝ) * d j ≤ 0 := by
        intro i
        by_cases hit : i ∈ tight xstar
        · rw [hd_tight i hit]
        · by_contra hgt; push Not at hgt
          exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, hgt⟩⟩
      obtain ⟨j0, hj0⟩ : ∃ j0, d j0 ≠ 0 := by
        by_contra h; push Not at h; exact hd_ne (funext h)
      let T : ℝ := (R + |xstar j0| + 1) / |d j0|
      have hT_nn : 0 ≤ T := by
        have hR0 : 0 ≤ R := le_trans (abs_nonneg (xstar j0)) (hP_bdd xstar hxstarF.1 j0)
        exact div_nonneg (by linarith [abs_nonneg (xstar j0)]) (abs_nonneg (d j0))
      let xT : Fin k → ℝ := fun j => xstar j + T * d j
      have hxTP : xT ∈ P := by
        intro i
        have hcalc : ∑ j, (A i j : ℝ) * xT j =
            (∑ j, (A i j : ℝ) * xstar j) + T * ∑ j, (A i j : ℝ) * d j := by
          simp only [xT, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcalc]
        have : T * ∑ j, (A i j : ℝ) * d j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT_nn (hle0 i)
        linarith [hxstarF.1 i]
      have hbddT := hP_bdd xT hxTP j0
      have hcalcT : T * |d j0| = R + |xstar j0| + 1 := div_mul_cancel₀ _ (abs_ne_zero.mpr hj0)
      have htri : T * |d j0| ≤ |xT j0| + |xstar j0| := by
        have : T * d j0 = xT j0 - xstar j0 := by simp [xT]
        calc T * |d j0| = |T * d j0| := by rw [abs_mul, abs_of_nonneg hT_nn]
          _ = |xT j0 - xstar j0| := by rw [this]
          _ ≤ |xT j0| + |xstar j0| := abs_sub _ _
      linarith
    let stepLen : Fin m → ℝ := fun i =>
      ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / (∑ j, (A i j : ℝ) * d j)
    obtain ⟨ihit, hihit_mem, hihit_min⟩ := PosRows.exists_min_image stepLen hPos_ne
    have hihit_nt : ihit ∉ tight xstar := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hihit_mem).1).2
    have hihit_pos : 0 < ∑ j, (A ihit j : ℝ) * d j := (Finset.mem_filter.mp hihit_mem).2
    let tstar : ℝ := stepLen ihit
    have htstar_pos : 0 < tstar := by
      have hlt_i : ∑ j, (A ihit j : ℝ) * xstar j < (b ihit : ℝ) :=
        lt_of_le_of_ne (hxstarF.1 ihit) fun h => hihit_nt (Finset.mem_filter.mpr ⟨Finset.mem_univ ihit, h⟩)
      exact div_pos (by linarith) hihit_pos
    let x' : Fin k → ℝ := fun j => xstar j + tstar * d j
    have hx'P : x' ∈ P := by
      intro i
      have hcalc : ∑ j, (A i j : ℝ) * x' j =
          (∑ j, (A i j : ℝ) * xstar j) + tstar * ∑ j, (A i j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc]
      by_cases hit : i ∈ tight xstar
      · rw [hd_tight i hit, mul_zero, add_zero]; exact hxstarF.1 i
      · by_cases hpos : 0 < ∑ j, (A i j : ℝ) * d j
        · have hiPos : i ∈ PosRows :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, hpos⟩
          have hle := hihit_min i hiPos
          have := (le_div_iff₀ hpos).mp hle
          linarith
        · have hle0 : ∑ j, (A i j : ℝ) * d j ≤ 0 := not_lt.mp hpos
          have : tstar * ∑ j, (A i j : ℝ) * d j ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt htstar_pos) hle0
          linarith [hxstarF.1 i]
    have hx'F : x' ∈ F := ⟨hx'P, by simp [x', hd_coord, hxstarF.2]⟩
    have htight_sub : tight xstar ⊆ tight x' := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      have hcalc : ∑ j, (A i j : ℝ) * x' j =
          (∑ j, (A i j : ℝ) * xstar j) + tstar * ∑ j, (A i j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc, hd_tight i hi, mul_zero, add_zero]
      exact (Finset.mem_filter.mp hi).2
    have hihit_tight' : ihit ∈ tight x' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ihit, ?_⟩
      have hcalc : ∑ j, (A ihit j : ℝ) * x' j =
          (∑ j, (A ihit j : ℝ) * xstar j) + tstar * ∑ j, (A ihit j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc]
      have hmul : tstar * ∑ j, (A ihit j : ℝ) * d j = (b ihit : ℝ) - ∑ j, (A ihit j : ℝ) * xstar j :=
        div_mul_cancel₀ _ (ne_of_gt hihit_pos)
      linarith
    have hS_lt : S < Submodule.span ℝ (Arow '' (tight x' : Set (Fin m))) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr htight_sub))) ?_
      intro heq
      have hmemS : Arow ihit ∈ S := heq ▸ Submodule.subset_span ⟨ihit, hihit_tight', rfl⟩
      linarith [hd_orth (Arow ihit) hmemS]
    have hrk_lt : rk xstar < rk x' := Submodule.finrank_lt_finrank_of_lt hS_lt
    linarith [hxstar_maxrk x' hx'F]
  have hspan_top : Submodule.span ℝ (Arow '' (tight xstar : Set (Fin m))) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrk_full)
  obtain ⟨s_sub, hs_sub, hs_basis⟩ :=
    exists_linearIndependent ℝ (Arow '' (tight xstar : Set (Fin m)))
  have hs_span : Submodule.span ℝ s_sub = ⊤ := by rw [hs_basis.1, hspan_top]
  have hs_fin : s_sub.Finite := ((tight xstar).finite_toSet.image Arow).subset hs_sub
  let _ : Fintype s_sub := hs_fin.fintype
  let bas : Module.Basis s_sub ℝ (Fin k → ℝ) :=
    Module.Basis.mk hs_basis.2 (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span])
  have hs_card : Fintype.card s_sub = k := by
    have := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun] at this; exact this.symm
  let eBasis : Fin k ≃ s_sub := (Fintype.equivFinOfCardEq hs_card).symm
  have hchoose : ∀ r : Fin k, ∃ i ∈ tight xstar, Arow i = (eBasis r).1 := fun r => by
    obtain ⟨i, hi, heq⟩ := hs_sub (eBasis r).2; exact ⟨i, hi, heq⟩
  choose σ hσ_tight hσ_eq using hchoose
  let Mℤ : Matrix (Fin k) (Fin k) ℤ := fun r j => A (σ r) j
  let Mℝ : Matrix (Fin k) (Fin k) ℝ := fun r j => (A (σ r) j : ℝ)
  let rhsℤ : Fin k → ℤ := fun r => b (σ r)
  let rhsℝ : Fin k → ℝ := fun r => (b (σ r) : ℝ)
  have hMℝ_eq : Mℝ = Mℤ.map (Int.castRingHom ℝ) := by ext r j; rfl
  have hMℝ_li : LinearIndependent ℝ (fun r : Fin k => Mℝ r) := by
    have hfun : (fun r : Fin k => Mℝ r) = (fun v : s_sub => v.1) ∘ eBasis := by
      ext r j; exact congrFun (hσ_eq r) j
    rw [hfun]; exact hs_basis.2.comp eBasis eBasis.injective
  have hMℝ_det : Mℝ.det ≠ 0 := by
    intro hdet0
    have hnot : ¬ LinearIndependent ℝ Mℝ.row := by
      rw [Matrix.linearIndependent_rows_iff_isUnit]
      intro hu
      obtain ⟨Bmat, hBmat⟩ := hu.exists_left_inv
      have h1 := congrArg Matrix.det hBmat
      rw [Matrix.det_mul, Matrix.det_one, hdet0, mul_zero] at h1
      exact one_ne_zero h1.symm
    exact hnot hMℝ_li
  have hMℤ_det : Mℤ.det ≠ 0 := by
    intro h0
    have hmap : ((Mℤ.det : ℤ) : ℝ) = Mℝ.det := by
      rw [hMℝ_eq]; exact (Int.castRingHom ℝ).map_det Mℤ
    rw [h0, Int.cast_zero] at hmap; exact hMℝ_det hmap.symm
  have hmul_xstar : Mℝ.mulVec xstar = rhsℝ := by
    ext r; simp only [Matrix.mulVec, dotProduct, Mℝ, rhsℝ]
    exact (Finset.mem_filter.mp (hσ_tight r)).2
  have hcramer_eq : Mℝ.det • xstar = Mℝ.cramer rhsℝ := by
    have h1 : Mℝ.mulVec (Mℝ.cramer rhsℝ) = Mℝ.det • rhsℝ := Matrix.mulVec_cramer Mℝ rhsℝ
    have h2 : Mℝ.mulVec (Mℝ.det • xstar) = Mℝ.det • rhsℝ := by rw [Matrix.mulVec_smul, hmul_xstar]
    have h3 : Mℝ.mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) = 0 := by
      rw [Matrix.mulVec_sub, h2, h1, sub_self]
    have hinv : Mℝ⁻¹ * Mℝ = 1 := Matrix.nonsing_inv_mul Mℝ (isUnit_iff_ne_zero.mpr hMℝ_det)
    have h4 : Mℝ.det • xstar - Mℝ.cramer rhsℝ = 0 := by
      calc Mℝ.det • xstar - Mℝ.cramer rhsℝ
          = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) := by simp
        _ = (Mℝ⁻¹ * Mℝ).mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) := by rw [hinv]
        _ = Mℝ⁻¹.mulVec (Mℝ.mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h3, Matrix.mulVec_zero]
    exact sub_eq_zero.mp h4
  let xQ : Fin k → ℚ := fun j => Rat.divInt (Mℤ.cramer rhsℤ j) Mℤ.det
  have hxQ_val : ∀ j : Fin k, (xQ j : ℝ) = xstar j := by
    intro j
    have hcram_cast : ((Mℤ.cramer rhsℤ j : ℤ) : ℝ) = Mℝ.cramer rhsℝ j := by
      simp only [Matrix.cramer_apply]
      have hupd : Mℝ.updateCol j rhsℝ = (Mℤ.updateCol j rhsℤ).map (Int.castRingHom ℝ) := by
        ext r col
        simp only [Matrix.map_apply, Matrix.updateCol_apply, Int.coe_castRingHom]
        by_cases hj : col = j <;> simp [hj, rhsℝ, rhsℤ, Mℝ, Mℤ]
      rw [hupd]; exact (Int.castRingHom ℝ).map_det (Mℤ.updateCol j rhsℤ)
    have hdet_cast : ((Mℤ.det : ℤ) : ℝ) = Mℝ.det := by
      rw [hMℝ_eq]; exact (Int.castRingHom ℝ).map_det Mℤ
    have hcoord : Mℝ.det * xstar j = Mℝ.cramer rhsℝ j := by simpa using congrFun hcramer_eq j
    have hdiv : (xQ j : ℝ) = ((Mℤ.cramer rhsℤ j : ℤ) : ℝ) / ((Mℤ.det : ℤ) : ℝ) := by
      simp only [xQ, Rat.divInt_eq_div]; push_cast; rfl
    rw [hdiv, hcram_cast, hdet_cast, ← hcoord, mul_div_cancel_left₀ _ hMℝ_det]
  have hdet_bound : Mℤ.det.natAbs ≤ Nat.factorial k * B ^ k := by
    rw [Matrix.det_apply]
    calc (∑ π : Equiv.Perm (Fin k), Equiv.Perm.sign π • ∏ r : Fin k, Mℤ (π r) r).natAbs
        ≤ ∑ π : Equiv.Perm (Fin k), (Equiv.Perm.sign π • ∏ r : Fin k, Mℤ (π r) r).natAbs :=
            Int.natAbs_sum_le _ _
      _ ≤ ∑ _π : Equiv.Perm (Fin k), B ^ k := by
            refine Finset.sum_le_sum fun π _ => ?_
            have hsign : (Equiv.Perm.sign π • ∏ r : Fin k, Mℤ (π r) r).natAbs =
                (∏ r : Fin k, Mℤ (π r) r).natAbs := by
              rw [Units.smul_def, zsmul_eq_mul, Int.natAbs_mul]
              rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
            rw [hsign, natAbs_finset_prod]
            calc ∏ r : Fin k, (Mℤ (π r) r).natAbs
                ≤ ∏ _r : Fin k, B := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
                    (fun r _ => hA_bd (σ (π r)) r)
              _ = B ^ k := by simp
      _ = Nat.factorial k * B ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have hq_den : (xQ coord).den ≤ Nat.factorial k * B ^ k := by
    have hdvd : ((xQ coord).den : ℤ) ∣ Mℤ.det := Rat.den_dvd (Mℤ.cramer rhsℤ coord) Mℤ.det
    have hdvd_nat : (xQ coord).den ∣ Mℤ.det.natAbs := Int.ofNat_dvd_left.mp hdvd
    exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hMℤ_det) hdvd_nat) hdet_bound
  refine ⟨xQ, fun i => ?_, fun x hx => ?_, hq_den⟩
  · have hreal : ∑ j, (A i j : ℝ) * (xQ j : ℝ) ≤ (b i : ℝ) := by
      simp_rw [hxQ_val]; exact hxstarF.1 i
    exact_mod_cast hreal
  · rw [hxQ_val coord, hxstarF.2]; exact hx0min hx
private lemma encodePosNum_lt_two_pow : ∀ n : PosNum, (n : ℕ) < 2 ^ (Computability.encodePosNum n).length
  | PosNum.one => by simp [Computability.encodePosNum]
  | PosNum.bit0 m => by
    have ih := encodePosNum_lt_two_pow m
    simp only [Computability.encodePosNum, List.length_cons, pow_succ, PosNum.cast_bit0]; omega
  | PosNum.bit1 m => by
    have ih := encodePosNum_lt_two_pow m
    simp only [Computability.encodePosNum, List.length_cons, pow_succ, PosNum.cast_bit1]; omega
private lemma nat_lt_two_pow_bitEncode (n : ℕ) :
    n < 2 ^ (BitstringEncoding.bitEncode n).length := by
  change n < 2 ^ (Computability.encodeNat n).length
  unfold Computability.encodeNat
  have hcast : ((n : Num) : ℕ) = n := Num.to_of_nat n
  rw [← hcast]
  cases h : (n : Num) with
  | zero => simp [Computability.encodeNum]
  | pos m => simpa [Computability.encodeNum] using encodePosNum_lt_two_pow m
private lemma bitEncode_prod_length {α β : Type*} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (BitstringEncoding.bitEncode p).length =
    2 * (BitstringEncoding.bitEncode p.1).length + 1 + (BitstringEncoding.bitEncode p.2).length := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode p.1) ++
    BitstringEncoding.bitEncode p.2).length = _
  rw [List.length_append, BitstringEncoding.length_delimit]
private lemma bitEncode_list_length_ge_len {α : Type*} [BitstringEncoding α] (l : List α) :
    l.length ≤ (BitstringEncoding.bitEncode l).length := by
  change l.length ≤ (((l.map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten).length
  simpa using BitstringEncoding.length_le_length_flatten_delimit (l.map BitstringEncoding.bitEncode)
private lemma bitEncode_list_sum_le {α : Type*} [BitstringEncoding α] (l : List α) :
    (l.map fun x => (BitstringEncoding.bitEncode x).length).sum ≤
      (BitstringEncoding.bitEncode l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (BitstringEncoding.bitEncode a).length +
        (t.map fun x => (BitstringEncoding.bitEncode x).length).sum ≤
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode a) ++
        BitstringEncoding.bitEncode t).length
    rw [List.length_append, BitstringEncoding.length_delimit]; omega
private lemma bitEncode_list_get_le {α : Type*} [BitstringEncoding α] (l : List α) (i : Fin l.length) :
    (BitstringEncoding.bitEncode (l.get i)).length ≤ (BitstringEncoding.bitEncode l).length := by
  have hmem : (BitstringEncoding.bitEncode (l.get i)).length ∈
      l.map (fun x => (BitstringEncoding.bitEncode x).length) :=
    List.mem_map_of_mem (List.get_mem l i)
  exact le_trans (List.le_sum_of_mem hmem) (bitEncode_list_sum_le l)
private lemma rat_num_lt_two_pow_bitEncode (q : ℚ) :
    q.num.natAbs < 2 ^ (BitstringEncoding.bitEncode q).length := by
  have h1 := bitEncode_prod_length (q.num, q.den)
  have h2 := bitEncode_prod_length (q.num.toNat, (-q.num).toNat)
  dsimp only at h1 h2
  have h3 := nat_lt_two_pow_bitEncode q.num.toNat
  have h4 := nat_lt_two_pow_bitEncode (-q.num).toNat
  change (BitstringEncoding.bitEncode q).length = _ at h1
  change (BitstringEncoding.bitEncode q.num).length = _ at h2
  have hlen1 : (BitstringEncoding.bitEncode q.num.toNat).length ≤ (BitstringEncoding.bitEncode q).length := by omega
  have hlen2 : (BitstringEncoding.bitEncode (-q.num).toNat).length ≤ (BitstringEncoding.bitEncode q).length := by omega
  rcases le_or_gt 0 q.num with hnn | hneg
  · have heq : q.num.natAbs = q.num.toNat := by omega
    rw [heq]; exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) hlen1)
  · have heq : q.num.natAbs = (-q.num).toNat := by omega
    rw [heq]; exact lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by norm_num) hlen2)
private lemma rat_den_lt_two_pow_bitEncode (q : ℚ) :
    q.den < 2 ^ (BitstringEncoding.bitEncode q).length := by
  have h1 := bitEncode_prod_length (q.num, q.den)
  dsimp only at h1
  change (BitstringEncoding.bitEncode q).length = _ at h1
  exact lt_of_lt_of_le (nat_lt_two_pow_bitEncode q.den)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
private lemma payoffPair_bounds (p : PayoffPair) (L : ℕ) (hL : (BitstringEncoding.bitEncode p).length ≤ L) :
    p.1.den * p.2.den ≤ 2 ^ L ∧
    (p.2.num * p.1.den - p.1.num * p.2.den).natAbs ≤ 2 ^ (2 * L) ∧
    (p.2 - p.1).den ≤ 2 ^ L ∧
    (p.2 - p.1).num.natAbs ≤ 2 ^ (2 * L) := by
  rcases p with ⟨u0, u1⟩
  have hpair_eq := bitEncode_prod_length (u0, u1)
  dsimp only at hpair_eq
  have hd0 := rat_den_lt_two_pow_bitEncode u0
  have hd1 := rat_den_lt_two_pow_bitEncode u1
  have hn0 := rat_num_lt_two_pow_bitEncode u0
  have hn1 := rat_num_lt_two_pow_bitEncode u1
  have hprod_den : u0.den * u1.den ≤ 2 ^ L := by
    calc u0.den * u1.den ≤ 2 ^ (BitstringEncoding.bitEncode u0).length *
          2 ^ (BitstringEncoding.bitEncode u1).length :=
            Nat.mul_le_mul (le_of_lt hd0) (le_of_lt hd1)
      _ = 2 ^ ((BitstringEncoding.bitEncode u0).length + (BitstringEncoding.bitEncode u1).length) :=
            (pow_add 2 _ _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcross_le : (u1.num * u0.den - u0.num * u1.den).natAbs ≤ 2 ^ (2 * L) := by
    have htri : (u1.num * u0.den - u0.num * u1.den).natAbs ≤
        u1.num.natAbs * u0.den + u0.num.natAbs * u1.den := by
      calc (u1.num * u0.den - u0.num * u1.den).natAbs
          ≤ (u1.num * u0.den).natAbs + (u0.num * u1.den).natAbs := Int.natAbs_sub_le _ _
        _ = u1.num.natAbs * u0.den + u0.num.natAbs * u1.den := by simp [Int.natAbs_mul]
    have hlen_u1 : (BitstringEncoding.bitEncode u1).length ≤ L := by omega
    have hlen_u0 : (BitstringEncoding.bitEncode u0).length ≤ L - 1 := by omega
    have hterm1 : u1.num.natAbs * u0.den < 2 ^ L * 2 ^ (L - 1) :=
      Nat.mul_lt_mul'' (lt_of_lt_of_le hn1 (Nat.pow_le_pow_right (by norm_num) hlen_u1))
        (lt_of_lt_of_le hd0 (Nat.pow_le_pow_right (by norm_num) hlen_u0))
    have hterm2 : u0.num.natAbs * u1.den < 2 ^ (L - 1) * 2 ^ L :=
      Nat.mul_lt_mul'' (lt_of_lt_of_le hn0 (Nat.pow_le_pow_right (by norm_num) hlen_u0))
        (lt_of_lt_of_le hd1 (Nat.pow_le_pow_right (by norm_num) hlen_u1))
    have hLpos : 1 ≤ L := by omega
    have hpow_eq : 2 ^ L * 2 ^ (L - 1) + 2 ^ (L - 1) * 2 ^ L = 2 ^ (2 * L) := by
      have h1 : 2 ^ (L - 1) * 2 ^ L = 2 ^ L * 2 ^ (L - 1) := Nat.mul_comm _ _
      rw [h1, ← two_mul, ← mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
    omega
  have hdiff_eq : u1 - u0 = Rat.divInt (u1.num * u0.den - u0.num * u1.den) (u1.den * u0.den) := by
    rw [Rat.divInt_eq_div]
    have hd1ne : (u1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u1.den_nz
    have hd0ne : (u0.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u0.den_nz
    conv_lhs => rw [← Rat.num_div_den u1, ← Rat.num_div_den u0]
    push_cast; field_simp [hd1ne, hd0ne]
  have hden_dvd : (u1 - u0).den ∣ u1.den * u0.den := by
    rw [hdiff_eq]
    have h := Rat.den_dvd (u1.num * u0.den - u0.num * u1.den) ((u1.den * u0.den : ℕ) : ℤ)
    exact Int.ofNat_dvd.mp (by simpa using h)
  have hden_pos : 0 < u1.den * u0.den := Nat.mul_pos u1.den_pos u0.den_pos
  have hden_le : (u1 - u0).den ≤ 2 ^ L :=
    le_trans (Nat.le_of_dvd hden_pos hden_dvd) (by simpa [Nat.mul_comm] using hprod_den)
  have hnum_le : (u1 - u0).num.natAbs ≤ 2 ^ (2 * L) := by
    have hrat_eq : ((u1 - u0).num : ℤ) * (u1.den * u0.den : ℤ) =
        (u1.num * u0.den - u0.num * u1.den) * ((u1 - u0).den : ℤ) := by
      have hq : ((u1 - u0).num : ℚ) / ((u1 - u0).den : ℚ) =
          ((u1.num * u0.den - u0.num * u1.den : ℤ) : ℚ) / ((u1.den * u0.den : ℕ) : ℚ) := by
        rw [Rat.num_div_den, hdiff_eq, Rat.divInt_eq_div]; push_cast; rfl
      have hdne1 : ((u1 - u0).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u1 - u0).den_nz
      have hdne2 : ((u1.den * u0.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
      rw [div_eq_div_iff hdne1 hdne2] at hq; exact_mod_cast hq
    have habs_eq : (u1 - u0).num.natAbs * (u1.den * u0.den) =
        (u1.num * u0.den - u0.num * u1.den).natAbs * (u1 - u0).den := by
      have := congrArg Int.natAbs hrat_eq; simpa [Int.natAbs_mul] using this
    have hden_le' : (u1 - u0).den ≤ u1.den * u0.den := Nat.le_of_dvd hden_pos hden_dvd
    have hnum_le_raw : (u1 - u0).num.natAbs ≤ (u1.num * u0.den - u0.num * u1.den).natAbs := by
      have : (u1 - u0).num.natAbs * (u1.den * u0.den) ≤
          (u1.num * u0.den - u0.num * u1.den).natAbs * (u1.den * u0.den) := by
        rw [habs_eq]; exact Nat.mul_le_mul_left _ hden_le'
      exact Nat.le_of_mul_le_mul_right this hden_pos
    exact le_trans hnum_le_raw hcross_le
  exact ⟨hprod_den, hcross_le, hden_le, hnum_le⟩
theorem encodingBounds (g : GameInput) (hg : g.Valid) :
    let L := (BitstringEncoding.bitEncode g).length
    1 ≤ L ∧ g.numTargets ≤ L ∧ g.numTypes ≤ L ∧
    (∏ θ : Fin g.numTypes, (g.prior θ).den) ≤ 2 ^ L ∧
    (∀ t : Fin g.numTargets,
      ((g.defenderPayoff t).2 - (g.defenderPayoff t).1).den ≤ 2 ^ L ∧
      ((g.defenderPayoff t).2 - (g.defenderPayoff t).1).num.natAbs ≤ 2 ^ (2 * L)) ∧
    (∀ (θ : Fin g.numTypes) (t : Fin g.numTargets),
      (g.attackerPayoff θ t).1.den * (g.attackerPayoff θ t).2.den ≤ 2 ^ L ∧
      ((g.attackerPayoff θ t).2.num * (g.attackerPayoff θ t).1.den -
        (g.attackerPayoff θ t).1.num * (g.attackerPayoff θ t).2.den).natAbs ≤ 2 ^ (2 * L)) := by
  intro L
  have hL1 := bitEncode_prod_length g
  have hL2 := bitEncode_prod_length g.2
  have htargets_le : (BitstringEncoding.bitEncode g.2.1).length ≤ L := by omega
  have htypes_le : (BitstringEncoding.bitEncode g.2.2).length ≤ L := by omega
  refine ⟨by omega, le_trans (bitEncode_list_length_ge_len g.2.1) htargets_le,
    le_trans (bitEncode_list_length_ge_len g.2.2) htypes_le, ?_, ?_, ?_⟩
  · have hprod_le : ∏ θ : Fin g.numTypes, (g.prior θ).den ≤
        ∏ θ : Fin g.numTypes, 2 ^ (BitstringEncoding.bitEncode (g.2.2.get θ)).length := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun θ _ => ?_
      have h1 := le_of_lt (rat_den_lt_two_pow_bitEncode (g.prior θ))
      have h2 : (BitstringEncoding.bitEncode (g.prior θ)).length ≤
          (BitstringEncoding.bitEncode (g.2.2.get θ)).length := by
        have := bitEncode_prod_length (g.2.2.get θ)
        change (BitstringEncoding.bitEncode (g.2.2.get θ).1).length ≤ _; omega
      exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
    rw [Finset.prod_pow_eq_pow_sum] at hprod_le
    have hsum_le : ∑ θ : Fin g.numTypes, (BitstringEncoding.bitEncode (g.2.2.get θ)).length ≤ L := by
      have hlist : ∑ θ : Fin g.numTypes, (BitstringEncoding.bitEncode (g.2.2.get θ)).length =
          (g.2.2.map fun x => (BitstringEncoding.bitEncode x).length).sum :=
        sum_fin_get_eq_list_sum g.2.2 (fun x => (BitstringEncoding.bitEncode x).length)
      rw [hlist]
      exact le_trans (bitEncode_list_sum_le g.2.2) htypes_le
    exact le_trans hprod_le (Nat.pow_le_pow_right (by norm_num) hsum_le)
  · intro t
    have hpair_le : (BitstringEncoding.bitEncode (g.defenderPayoff t)).length ≤ L :=
      le_trans (bitEncode_list_get_le g.2.1 t) htargets_le
    obtain ⟨_, _, h1, h2⟩ := payoffPair_bounds (g.defenderPayoff t) L hpair_le
    exact ⟨h1, h2⟩
  · intro θ t
    have hrow_len : (g.attackerPayoffs θ).length = g.numTargets := (hg.2.2.2.2 θ).2.1
    have hget_eq : g.attackerPayoff θ t = (g.attackerPayoffs θ).get ⟨t.val, by omega⟩ := by
      simp only [GameInput.attackerPayoff, List.getElem?_eq_getElem (by omega : t.val < (g.attackerPayoffs θ).length),
        Option.getD_some]; rfl
    have h1 : (BitstringEncoding.bitEncode (g.attackerPayoff θ t)).length ≤
        (BitstringEncoding.bitEncode (g.attackerPayoffs θ)).length := by
      rw [hget_eq]; exact bitEncode_list_get_le (g.attackerPayoffs θ) ⟨t.val, by omega⟩
    have h2 : (BitstringEncoding.bitEncode (g.attackerPayoffs θ)).length ≤
        (BitstringEncoding.bitEncode (g.2.2.get θ)).length := by
      have := bitEncode_prod_length (g.2.2.get θ)
      change (BitstringEncoding.bitEncode (g.2.2.get θ).2).length ≤ _; omega
    have h3 : (BitstringEncoding.bitEncode (g.2.2.get θ)).length ≤ L :=
      le_trans (bitEncode_list_get_le g.2.2 θ) htypes_le
    obtain ⟨ha, hb, _, _⟩ := payoffPair_bounds (g.attackerPayoff θ t) L (le_trans h1 (le_trans h2 h3))
    exact ⟨ha, hb⟩
end KintaliCramer
end

-- EndpointBounds
section
namespace EndpointBounds
open Arxiv.«2610.08796» ComplexityTheory BitstringEncoding CoverageProjection BigOperators
abbrev T (g : GameInput) := Fin g.numTargets
abbrev I (g : GameInput) := Fin g.numTypes
abbrev Idx (g : GameInput) := T g ⊕ T g ⊕ (I g × T g × T g)
def den (p : PayoffPair) : ℕ := p.1.den * p.2.den
def slope (p : PayoffPair) : ℤ := p.2.num * p.1.den - p.1.num * p.2.den
def intercept (p : PayoffPair) : ℤ := p.1.num * p.2.den
def spike {n : ℕ} (j : Fin n) (a : ℤ) (t : Fin n) : ℤ := if t=j then a else 0
def coeff (g : GameInput) (m : Mask) : Idx g → T g → ℤ
  | .inl t => spike t (-1)
  | .inr (.inl t) => spike t 1
  | .inr (.inr (i,j,k)) => fun t =>
    let p := g.attackerPayoff i k
    let q := g.attackerPayoff i j
    if mark m i.val j.val then
      spike k (slope p * den q) t - spike j (slope q * den p) t
    else 0
def rhs (g : GameInput) (m : Mask) : Idx g → ℤ
  | .inl t => if m.1.2[t.val]?.getD false then 0 else -1
  | .inr (.inl t) => if m.1.1[t.val]?.getD false then 1 else 0
  | .inr (.inr (i,j,k)) =>
    let p := g.attackerPayoff i k
    let q := g.attackerPayoff i j
    if mark m i.val j.val then intercept q * den p - intercept p * den q else 0
private theorem spike_sum {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (j : Fin n) (a : ℤ) :
    ∑ t, (spike j a t : F)*x t = (a:F)*x j := by
  simp [spike,apply_ite,ite_mul]
private theorem cleared (p : PayoffPair) (v : ℚ) :
    (intercept p : ℚ) + (slope p : ℚ)*v =
      (den p : ℚ)*((1-v)*p.1+v*p.2) := by
  have ha := Rat.mul_den_eq_num p.1
  have hb := Rat.mul_den_eq_num p.2
  push_cast [intercept,slope,den]
  rw [← ha, ← hb]
  ring
private theorem tie_iff (g : GameInput) (m : Mask) (x : T g → ℚ) (i : I g) (j k : T g) :
    (∑ t, (coeff g m (.inr (.inr (i,j,k))) t : ℚ)*x t ≤ rhs g m (.inr (.inr (i,j,k)))) ↔
      (mark m i.val j.val = true → util g x i k ≤ util g x i j) := by
  cases h : mark m i.val j.val
  · simp [coeff,rhs,h]
  simp only [coeff,rhs,h,if_true,true_implies,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,spike_sum,Int.cast_mul,Int.cast_natCast]
  let p := g.attackerPayoff i k
  let q := g.attackerPayoff i j
  have hp : (0:ℚ) < den p := by exact_mod_cast Nat.mul_pos p.1.den_pos p.2.den_pos
  have hq : (0:ℚ) < den q := by exact_mod_cast Nat.mul_pos q.1.den_pos q.2.den_pos
  have pk := cleared p (x k)
  have qj := cleared q (x j)
  change _ ↔ ((1-x k)*p.1+x k*p.2 ≤ (1-x j)*q.1+x j*q.2)
  conv_rhs => rw [← mul_le_mul_iff_right₀ (mul_pos hp hq)]
  change (slope p : ℚ)*den q*x k - (slope q : ℚ)*den p*x j ≤
    (intercept q : ℚ)*den p - (intercept p : ℚ)*den q ↔ _
  constructor <;> intro hle <;>
    nlinarith only [hle, congrArg (fun z : ℚ => z * den q) pk, congrArg (fun z : ℚ => z * den p) qj]
theorem cell_iff (g : GameInput) (m : Mask) (x : T g → ℚ) :
    Cell g m x ↔ ∀ r, ∑ t, (coeff g m r t : ℚ)*x t ≤ rhs g m r := by
  constructor
  · rintro ⟨box,ties⟩ (j|j|⟨i,j,k⟩)
    · have h := box j
      cases hs : m.1.2[j.val]?.getD false <;> simp [coeff,rhs,hs,spike_sum] <;> grind
    · have h := box j
      cases hs : m.1.1[j.val]?.getD false <;> simp [coeff,rhs,hs,spike_sum] <;> grind
    · exact (tie_iff g m x i j k).mpr (ties i j k)
  · intro h
    refine ⟨fun j => ?_,fun i j k => (tie_iff g m x i j k).mp (h _)⟩
    have hl := h (.inl j)
    have hu := h (.inr (.inl j))
    cases hs : m.1.2[j.val]?.getD false <;> cases ht : m.1.1[j.val]?.getD false <;>
      simp [coeff,rhs,spike_sum,hs,ht] at * <;> grind
private theorem bounded (g : GameInput) (m : Mask) (x : T g → ℝ)
    (h : ∀ r, ∑ t, (coeff g m r t : ℝ)*x t ≤ rhs g m r) (j : T g) : |x j| ≤ 1 := by
  have hl := h (.inl j)
  have hu := h (.inr (.inl j))
  cases hs : m.1.2[j.val]?.getD false <;> cases ht : m.1.1[j.val]?.getD false <;>
    simp [coeff,rhs,spike_sum,hs,ht,abs_le] at * <;> grind
abbrev lengthG (g : GameInput) := (bitEncode g).length
theorem entry_bound (g : GameInput) (hg : g.Valid) (m : Mask) (r : Idx g) (t : T g) :
    (coeff g m r t).natAbs ≤ 2^(3*lengthG g+1) := by
  obtain ⟨_,_,_,_,_,ha⟩ := KintaliCramer.encodingBounds g hg
  have prod (i : I g) (j k : T g) :
      (slope (g.attackerPayoff i j)*(den (g.attackerPayoff i k) : ℤ)).natAbs ≤ 2^(3*lengthG g) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    calc
      _ ≤ 2^(2*lengthG g)*2^(lengthG g) := Nat.mul_le_mul (ha i j).2 (ha i k).1
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hn : 0 < 2^(3*lengthG g) := by positivity
  rcases r with j|j|⟨i,j,k⟩
  · by_cases ht : t = j <;> simp [coeff,spike,ht,pow_succ]
    omega
  · by_cases ht : t = j <;> simp [coeff,spike,ht,pow_succ]
    omega
  · simp only [coeff]
    split
    · apply (Int.natAbs_sub_le ..).trans
      have sk (a b : T g) : (spike a (slope (g.attackerPayoff i a)*den (g.attackerPayoff i b)) t).natAbs ≤
          2^(3*lengthG g) := by unfold spike; split <;> first | exact prod i a b | simp
      have w := Nat.add_le_add (sk k j) (sk j k)
      rw [pow_succ]; omega
    · simp
/-- Every nonempty coverage cell has two attained extrema with small reduced denominators. -/
theorem endpoint_precision (g : GameInput) (hg : g.Valid) (m : Mask) (j : T g)
    (hc : ∃ x, Cell g m x) :
    let e := endpoints ((g,m),j.val)
    e.1.den ≤ 2^(5*(lengthG g+1)^2) ∧ e.2.den ≤ 2^(5*(lengthG g+1)^2) := by
  classical
  let e := Fintype.equivFin (Idx g)
  let A (r : Fin (Fintype.card (Idx g))) := coeff g m (e.symm r)
  let b (r : Fin (Fintype.card (Idx g))) := rhs g m (e.symm r)
  let B := 2^(3*lengthG g+1)
  have eqQ (x : T g → ℚ) : Cell g m x ↔ ∀ r, ∑ t, (A r t : ℚ)*x t ≤ b r := by
    rw [cell_iff]
    constructor
    · exact fun h r => h (e.symm r)
    · intro h r; simpa [A,b] using h (e r)
  have box (x : T g → ℝ) (hx : ∀ r, ∑ t, (A r t : ℝ)*x t ≤ b r) : ∀ t, |x t| ≤ 1 := by
    apply bounded g m x
    intro i; simpa [A,b] using hx (e i)
  have coeffB : ∀ r t, (A r t).natAbs ≤ B := fun r t => entry_bound g hg m _ t
  obtain ⟨v,hv⟩ := hc
  have fromQ (x : T g → ℚ) (hx : Cell g m x) : ∀ r, ∑ t, (A r t : ℝ)*(x t : ℝ) ≤ b r := by
    intro r; exact_mod_cast (eqQ x).mp hx r
  obtain ⟨lo,hlo,lmin,ld⟩ := KintaliCramer.polytope_min_cramer A b j B coeffB 1
    ⟨fun t => (v t : ℝ),fromQ v hv⟩ box
  have negR (x : T g → ℝ) (r) :
      (∑ t, ((-(A r t) : ℤ) : ℝ)*x t) = ∑ t, (A r t : ℝ)*(-x t) := by simp [Finset.sum_neg_distrib]
  obtain ⟨hi,hhi,hmin,hd⟩ := KintaliCramer.polytope_min_cramer (fun r t => -A r t) b j B
    (by simpa using coeffB) 1
    ⟨fun t => -(v t : ℝ), fun r => by simpa [negR] using fromQ v hv r⟩
    (fun x hx t => by
      have h := box (fun t => -x t) (fun r => (negR x r) ▸ hx r) t
      simpa only [abs_neg] using h)
  let z := endpoints ((g,m),j.val)
  have spec := interval_spec g m j ⟨v,hv⟩
  have hlow := (spec _).mp ⟨lo,(eqQ _).mpr hlo,rfl⟩
  have ufeas : Cell g m (fun t => -hi t) := (eqQ _).mpr fun r => by
    simpa only [Int.cast_neg,neg_mul,mul_neg] using hhi r
  have hupp := (spec _).mp ⟨_,ufeas,rfl⟩
  have order := hlow.1.trans hlow.2
  obtain ⟨vl,hvl,vlv⟩ := (spec z.1).mpr ⟨le_rfl,order⟩
  obtain ⟨vu,hvu,vuv⟩ := (spec z.2).mpr ⟨order,le_rfl⟩
  have hl : lo j ≤ vl j := by exact_mod_cast lmin _ (fromQ vl hvl)
  have hu : hi j ≤ -vu j := by
    have h := hmin (fun t => -(vu t : ℝ)) (fun r => by simpa [negR] using fromQ vu hvu r)
    exact_mod_cast h
  have eql : z.1 = lo j := le_antisymm hlow.1 (vlv ▸ hl)
  have equ : z.2 = -hi j := le_antisymm (by rw [← vuv]; linarith) hupp.2
  have hn := (KintaliCramer.encodingBounds g hg).2.1
  have bound : Nat.factorial g.numTargets * B ^ g.numTargets ≤ 2^(5*(lengthG g+1)^2) := by
    let n := g.numTargets
    let L := lengthG g
    have fac : Nat.factorial n ≤ 2^(n*n) := calc
      _ ≤ n^n := Nat.factorial_le_pow n
      _ ≤ (2^n)^n := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) n
      _ = _ := (pow_mul ..).symm
    calc
      _ ≤ 2^(n*n)*B^n := Nat.mul_le_mul_right _ fac
      _ = 2^(n*n+(3*L+1)*n) := by simp only [B,L,pow_add,pow_mul]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have h : n ≤ L := hn
        have h₁ := Nat.mul_le_mul h h
        have h₂ := Nat.mul_le_mul_left (3*L+1) h
        change n*n+(3*L+1)*n ≤ 5*(L+1)^2
        nlinarith
  change z.1.den ≤ _ ∧ z.2.den ≤ _
  rw [eql,equ,Rat.neg_den]
  exact ⟨ld.trans bound, hd.trans bound⟩
end EndpointBounds
end

-- EndpointBisection
section
open Turing Computability ComplexityTheory StateTransition BitstringEncoding
namespace OMA.Helpers
private theorem poly_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add, Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)
private theorem bitEncode_listBool_length (u : List Bool) :
    (bitEncode u).length = 3 * u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change (delimit [b] ++ bitEncode u).length = 3 * (u.length + 1)
    rw [List.length_append, length_delimit, List.length_singleton, ih]; omega
private theorem bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]
private theorem isPolyTime_iter {α : Type} [BitstringEncoding α]
    (step : α → α) (hstep : IsPolyTime step) (S : Polynomial ℕ)
    (hbound : ∀ (u : List Bool) (x : α) (k : ℕ), k ≤ u.length →
      (bitEncode (step^[k] x)).length ≤ S.eval (bitEncode (u, x)).length) :
    IsPolyTime (fun p : List Bool × α => step^[p.1.length] p.2) := by
  let upd (p : (α × α) × Bool) := step p.1.2
  have hu : IsPolyTime upd := PolyTimeLib.isPolyTime_comp (f:=fun p : (α × α) × Bool => p.1.2) (g:=step)
    (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_fst PolyTimeLib.isPolyTime_snd) hstep
  have law (xs : List Bool) (x : α) : xs.foldl (fun y _ => step y) x = step^[xs.length] x := by
    induction xs generalizing x with
    | nil => rfl
    | cons b t ih => exact ih (step x)
  have fold := PolyTimeLib.isPolyTime_foldlCtx (init:=id) (step:=upd)
    isPolyTime_id hu (S.comp (2*Polynomial.X+1)) (by
      intro x done rem
      change (bitEncode (done.foldl (fun y _ => step y) x)).length ≤ _
      rw [law]
      apply (hbound (done++rem) x done.length (by simp)).trans
      rw [Polynomial.eval_comp]
      apply poly_mono
      simp only [bitEncode_pair_len,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_ofNat,Polynomial.eval_one]
      omega)
  have swap := PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_snd (α:=List Bool) (β:=α)) PolyTimeLib.isPolyTime_fst
  simpa only [upd,law,id_eq] using PolyTimeLib.isPolyTime_comp swap fold
private theorem isPolyTime_ofSubtype_out {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : β → Prop} [DecidablePred P] (f : α → β) (hf : IsPolyTime f) (hP : ∀ x, P (f x)) :
    @IsPolyTime α (Subtype P) _ (BitstringEncoding.ofSubtype (p := P))
      (fun x => ⟨f x, hP x⟩) := by
  let _ : BitstringEncoding (Subtype P) := BitstringEncoding.ofSubtype (p := P)
  obtain ⟨Tf⟩ := hf
  exact ⟨{ tm := Tf.tm, inputAlphabet := Tf.inputAlphabet, outputAlphabet := Tf.outputAlphabet,
           time := Tf.time, outputsFun := Tf.outputsFun }⟩
private theorem encodeNat_bit1 (n : ℕ) : encodeNat (2 * n + 1) = true :: encodeNat n := by
  have h1 : ∀ p : PosNum, ((PosNum.bit1 p : ℕ) : Num) = Num.pos (PosNum.bit1 p) := fun p => by
    simpa [PosNum.cast_to_num] using Num.of_to_nat (Num.pos p.bit1)
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have := congrArg (fun m : Num => (m : ℕ)) h
      simpa [Num.to_of_nat] using this
    subst hn; rfl
  | pos p =>
    have hn : n = (p : ℕ) := by
      have := congrArg (fun m : Num => (m : ℕ)) h
      simpa [Num.to_of_nat] using this
    have h2 : 2 * n + 1 = (PosNum.bit1 p : ℕ) := by
      rw [hn]; simp; omega
    simp only [encodeNat, h2, h1, h, encodeNum, encodePosNum]
private theorem encodeNat_bit0 {n : ℕ} (hn : n ≠ 0) : encodeNat (2 * n) = false :: encodeNat n := by
  have h1 : ∀ p : PosNum, ((PosNum.bit0 p : ℕ) : Num) = Num.pos (PosNum.bit0 p) := fun p => by
    simpa [PosNum.cast_to_num] using Num.of_to_nat (Num.pos p.bit0)
  cases h : (n : Num) with
  | zero =>
    exfalso; apply hn
    have := congrArg (fun m : Num => (m : ℕ)) h
    simpa [Num.to_of_nat] using this
  | pos p =>
    have hn' : n = (p : ℕ) := by
      have := congrArg (fun m : Num => (m : ℕ)) h
      simpa [Num.to_of_nat] using this
    have h2 : 2 * n = (PosNum.bit0 p : ℕ) := by
      rw [hn']; simp; omega
    simp only [encodeNat, h2, h1, h, encodeNum, encodePosNum]
private theorem length_encodeNat (n : ℕ) : (encodeNat n).length = n.size := by
  have hpos : ∀ p : PosNum, (encodePosNum p).length = p.natSize := by
    intro p; induction p <;> simp_all [encodePosNum, PosNum.natSize]
  have hnum : ∀ m : Num, (encodeNum m).length = m.natSize := by
    intro m; cases m with
    | zero => rfl
    | pos p => exact hpos p
  calc (encodeNat n).length = (n : Num).natSize := hnum (n : Num)
    _ = n.size := by rw [Num.natSize_to_nat, Num.to_of_nat]
private theorem lt_two_pow_length_encodeNat (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  rw [length_encodeNat]; exact Nat.lt_size_self n
private theorem length_encodeNat_le {n k : ℕ} (h : n < 2 ^ k) : (encodeNat n).length ≤ k := by
  rw [length_encodeNat]; exact Nat.size_le.mpr h
private abbrev CoprimePair : Type := { p : ℕ × ℕ // p.2 ≠ 0 ∧ Nat.Coprime p.1 p.2 }
private instance instBitstringCoprimePair : BitstringEncoding CoprimePair :=
  BitstringEncoding.ofSubtype (p := fun p : ℕ × ℕ => p.2 ≠ 0 ∧ Nat.Coprime p.1 p.2)
private theorem isPolyTime_coprimeToRat :
    IsPolyTime (fun p : CoprimePair => (p.val.1 : ℚ) / (p.val.2 : ℚ)) := by
  have div := PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair
    (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_fst (α:=ℕ) (β:=ℕ)) PolyTimeRatLib.isPolyTime_natToInt)
    PolyTimeLib.isPolyTime_snd) PolyTimeRatLib.isPolyTime_divIntRat
  apply PolyTimeRatLib.isPolyTime_of_bitEncode_eq_dom (enc:=fun p : CoprimePair => p.val) div
  · intro p; rfl
  · intro p; simp
private theorem isPolyTime_natIsZero : IsPolyTime (fun n : ℕ => decide (n = 0)) := PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair isPolyTime_id (PolyTimeLib.isPolyTime_const 0)) PolyTimeRatLib.isPolyTime_eqNat
private theorem isPolyTime_natDiv2 : IsPolyTime (fun n : ℕ => n / 2) := PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair isPolyTime_id (PolyTimeLib.isPolyTime_const 2)) PolyTimeRatLib.isPolyTime_divNat
private theorem isPolyTime_natMul2Add :
    IsPolyTime (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) := by
  have d := PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 2)
    (PolyTimeLib.isPolyTime_fst (α:=ℕ) (β:=Bool))) PolyTimeLib.isPolyTime_mulNat
  exact PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair d
    (PolyTimeLib.isPolyTime_ite PolyTimeLib.isPolyTime_snd (PolyTimeLib.isPolyTime_const 1) (PolyTimeLib.isPolyTime_const 0))) PolyTimeLib.isPolyTime_addNat
private theorem isPolyTime_unaryLen {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate (bitEncode x).length false) := by
  let skip (n : ℕ) : List Bool := if n=0 then [] else [false]
  have skipP : IsPolyTime skip := by
    change IsPolyTime (fun n => skip n)
    simpa only [skip,decide_eq_true_eq] using PolyTimeLib.isPolyTime_ite isPolyTime_natIsZero
      (PolyTimeLib.isPolyTime_const ([]:List Bool)) (PolyTimeLib.isPolyTime_const [false])
  have eqn (n : ℕ) : (List.range (n+1)).flatMap skip = List.replicate n false := by
    induction n with
    | zero => simp [skip]
    | succ n ih => rw [List.range_succ,List.flatMap_append,ih]; simp [skip,List.replicate_succ']
  have ix := PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_unaryBitLenSucc (α:=α)) PolyTimeRatLib.isPolyTime_listIndices
  simpa only [List.length_replicate,eqn] using PolyTimeRatLib.isPolyTime_flatMapCtx ix
    (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd skipP)
private theorem lt_two_pow_bitEncode_nat (n : ℕ) : n < 2 ^ (bitEncode n).length :=
  lt_two_pow_length_encodeNat n
private theorem isPolyTime_boolOr : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h : (fun p : Bool × Bool => p.1 || p.2) = fun p => if p.1 then true else p.2 := by
    funext ⟨a, b⟩; cases a <;> rfl
  rw [h]
  exact PolyTimeLib.isPolyTime_ite PolyTimeLib.isPolyTime_fst (PolyTimeLib.isPolyTime_const true) PolyTimeLib.isPolyTime_snd
private theorem isPolyTime_unarySucc : IsPolyTime (fun u : List Bool => false :: u) := by
  simpa [id] using PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const [false]) isPolyTime_id) PolyTimeLib.isPolyTime_append
private def unaryMulStep (p : List Bool × List Bool) : List Bool × List Bool :=
  (p.1, p.1 ++ p.2)
private theorem unaryMulStep_iter (k : ℕ) (v acc : List Bool) :
    (unaryMulStep^[k] (v, acc)).1 = v ∧
    (unaryMulStep^[k] (v, acc)).2.length = k * v.length + acc.length := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    dsimp only [unaryMulStep]
    obtain ⟨h1, h2⟩ := ih (v ++ acc)
    refine ⟨h1, ?_⟩
    rw [h2, List.length_append, Nat.succ_mul]; omega
private theorem unaryMulStep_replicate (k m : ℕ) :
    (unaryMulStep^[k] (List.replicate m false, [])).2 = List.replicate (k * m) false := by
  suffices h : ∀ a, (unaryMulStep^[k] (List.replicate m false, List.replicate a false)).2 =
      List.replicate (k * m + a) false by
    simpa using h 0
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [Function.iterate_succ_apply]
    show (unaryMulStep^[k] (List.replicate m false, List.replicate m false ++ List.replicate a false)).2 = _
    rw [← List.replicate_add, ih (m + a)]
    congr 1; rw [Nat.succ_mul]; omega
private theorem isPolyTime_uRepeat :
    IsPolyTime (fun p : List Bool × List Bool => (unaryMulStep^[p.1.length] (p.2, [])).2) := by
  have hstep : IsPolyTime unaryMulStep :=
    PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst PolyTimeLib.isPolyTime_append
  have hiter : IsPolyTime (fun q : List Bool × (List Bool × List Bool) =>
      unaryMulStep^[q.1.length] q.2) := by
    refine isPolyTime_iter unaryMulStep hstep (3 * Polynomial.X * Polynomial.X + 4 * Polynomial.X + 4)
      (fun u ⟨v, acc⟩ k hk => ?_)
    obtain ⟨h1, h2⟩ := unaryMulStep_iter k v acc
    rw [bitEncode_pair_len, h1, bitEncode_listBool_length, bitEncode_listBool_length, h2]
    set L := (bitEncode (u, (v, acc))).length
    have hL : L = 2 * (3 * u.length) + 1 + (2 * (3 * v.length) + 1 + 3 * acc.length) := by
      dsimp only [L]
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length,
        bitEncode_listBool_length, bitEncode_listBool_length]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    have hkv : k * v.length ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
    have h3L : 3 * L * L = 3 * (L * L) := by ring
    omega
  exact PolyTimeLib.isPolyTime_comp
    (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_snd (PolyTimeLib.isPolyTime_const [])))
      hiter)
    PolyTimeLib.isPolyTime_snd
private theorem isPolyTime_polyUnary {α : Type} [BitstringEncoding α] (p : Polynomial ℕ) :
    IsPolyTime (fun x : α => List.replicate (p.eval (bitEncode x).length) false) := by
  have hpow : ∀ n : ℕ, IsPolyTime (fun x : α => List.replicate ((bitEncode x).length ^ n) false) := by
    intro n; induction n with
    | zero => simpa using (PolyTimeLib.isPolyTime_const (α := α) [false])
    | succ n ih =>
      have hfn : (fun x : α => List.replicate ((bitEncode x).length ^ (n + 1)) false) =
          fun x => (unaryMulStep^[(List.replicate ((bitEncode x).length ^ n) false).length]
            (List.replicate (bitEncode x).length false, [])).2 := by
        funext x
        rw [List.length_replicate, unaryMulStep_replicate, pow_succ]
      rw [hfn]
      simpa using PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair ih isPolyTime_unaryLen) isPolyTime_uRepeat
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfn : (fun x : α => List.replicate ((p + q).eval (bitEncode x).length) false) =
        fun x => List.replicate (p.eval (bitEncode x).length) false ++
          List.replicate (q.eval (bitEncode x).length) false := by
      funext x; rw [Polynomial.eval_add, List.replicate_add]
    rw [hfn]
    exact PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hp hq) PolyTimeLib.isPolyTime_append
  | monomial n c =>
    have hfn : (fun x : α => List.replicate ((Polynomial.monomial n c).eval (bitEncode x).length) false) =
        fun x => (unaryMulStep^[(List.replicate c false).length]
          (List.replicate ((bitEncode x).length ^ n) false, [])).2 := by
      funext x
      rw [Polynomial.eval_monomial, List.length_replicate, unaryMulStep_replicate]
    rw [hfn]
    simpa using PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const (List.replicate c false)) (hpow n))
      isPolyTime_uRepeat
private def natDivMod (p : ℕ × ℕ) : ℕ × ℕ :=
  if decide (p.2 = 0) then (0, p.1) else (p.1 / p.2, p.1 % p.2)
private theorem isPolyTime_natDivMod : IsPolyTime natDivMod := by
  change IsPolyTime (fun p => natDivMod p)
  have h := PolyTimeLib.isPolyTime_pair PolyTimeRatLib.isPolyTime_divNat PolyTimeRatLib.isPolyTime_modNat
  simpa only [natDivMod,decide_eq_true_eq] using PolyTimeLib.isPolyTime_ite
    (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd isPolyTime_natIsZero)
    (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 0) PolyTimeLib.isPolyTime_fst) h
section SearchAndCF
variable {α : Type} [BitstringEncoding α]
private theorem coprime_odd_pow2 (a k : ℕ) : Nat.Coprime (2 * a + 1) (2 ^ k) :=
  Nat.Coprime.pow_right k (by
    rw [Nat.coprime_comm]
    exact Nat.coprime_two_left.mpr ⟨a, rfl⟩)
private def bsIntStep (dec : α × ℚ → Bool) (s : α × (ℕ × ℕ)) : α × (ℕ × ℕ) :=
  let cand := s.2.1 + s.2.2
  if dec (s.1, (cand : ℚ)) then (s.1, (cand, s.2.2 / 2)) else (s.1, (s.2.1, s.2.2 / 2))
omit [BitstringEncoding α] in
private theorem bsIntStep_bound (dec : α × ℚ → Bool) (k : ℕ) (x : α) (a step : ℕ) :
    ((bsIntStep dec)^[k] (x, (a, step))).1 = x ∧
    ((bsIntStep dec)^[k] (x, (a, step))).2.2 ≤ step ∧
    ((bsIntStep dec)^[k] (x, (a, step))).2.1 + 2 * ((bsIntStep dec)^[k] (x, (a, step))).2.2 ≤
      a + 2 * step := by
  induction k generalizing a step with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : dec (x, ((a + step : ℕ) : ℚ)) = true
    · have hs : bsIntStep dec (x, (a, step)) = (x, (a + step, step / 2)) := by
        simp only [bsIntStep, h, ↓reduceIte]
      rw [hs]
      obtain ⟨h1, h2, h3⟩ := ih (a + step) (step / 2)
      refine ⟨h1, le_trans h2 (Nat.div_le_self step 2), by omega⟩
    · have hf : dec (x, ((a + step : ℕ) : ℚ)) = false := by cases h' : dec (x, ((a + step : ℕ) : ℚ)) <;> simp_all
      have hs : bsIntStep dec (x, (a, step)) = (x, (a, step / 2)) := by
        simp only [bsIntStep, hf, Bool.false_eq_true, ↓reduceIte]
      rw [hs]
      obtain ⟨h1, h2, h3⟩ := ih a (step / 2)
      refine ⟨h1, le_trans h2 (Nat.div_le_self step 2), by omega⟩
private theorem isPolyTime_bsIntIter (dec : α × ℚ → Bool) (hdec : IsPolyTime dec) :
    IsPolyTime (fun p : List Bool × (α × (ℕ × ℕ)) => (bsIntStep dec)^[p.1.length] p.2) := by
  have hstep : IsPolyTime (bsIntStep dec) := by
    have hcand : IsPolyTime (fun s : α × (ℕ × ℕ) => s.2.1 + s.2.2) :=
      PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_addNat
    have hcop : IsPolyTime (fun s : α × (ℕ × ℕ) =>
        (⟨(s.2.1 + s.2.2, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair)) :=
      isPolyTime_ofSubtype_out (fun s : α × (ℕ × ℕ) => (s.2.1 + s.2.2, 1))
        (PolyTimeLib.isPolyTime_pair hcand (PolyTimeLib.isPolyTime_const 1))
        (fun s => ⟨one_ne_zero, Nat.coprime_one_right _⟩)
    have hrat : IsPolyTime (fun s : α × (ℕ × ℕ) => ((s.2.1 + s.2.2 : ℕ) : ℚ)) := by
      have hfn : (fun s : α × (ℕ × ℕ) => ((s.2.1 + s.2.2 : ℕ) : ℚ)) =
          fun s => ((⟨(s.2.1 + s.2.2, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair).val.1 : ℚ) /
            ((⟨(s.2.1 + s.2.2, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair).val.2 : ℚ) := by
        funext s; simp
      rw [hfn]
      exact PolyTimeLib.isPolyTime_comp hcop isPolyTime_coprimeToRat
    have hcond : IsPolyTime (fun s : α × (ℕ × ℕ) => dec (s.1, ((s.2.1 + s.2.2 : ℕ) : ℚ))) :=
      PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst hrat) hdec
    have hdiv : IsPolyTime (fun s : α × (ℕ × ℕ) => s.2.2 / 2) :=
      PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_snd) isPolyTime_natDiv2
    exact PolyTimeLib.isPolyTime_ite hcond
      (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst (PolyTimeLib.isPolyTime_pair hcand hdiv))
      (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_fst) hdiv))
  refine isPolyTime_iter (bsIntStep dec) hstep (4 * Polynomial.X + 8) (fun u ⟨x, a, step⟩ k _ => ?_)
  obtain ⟨h1, h2, h3⟩ := bsIntStep_bound dec k x a step
  set st := (bsIntStep dec)^[k] (x, (a, step))
  have hstep_len : (bitEncode st.2.2).length ≤ (bitEncode step).length :=
    length_encodeNat_le (lt_of_le_of_lt h2 (lt_two_pow_length_encodeNat step))
  have ha_len : (bitEncode st.2.1).length ≤ max (bitEncode a).length ((bitEncode step).length + 1) + 1 := by
    have hlt_a : a < 2 ^ (bitEncode a).length := lt_two_pow_bitEncode_nat a
    have hlt_s : 2 * step < 2 ^ ((bitEncode step).length + 1) := by
      rw [pow_succ]; have := lt_two_pow_bitEncode_nat step; omega
    have hm1 : 2 ^ (bitEncode a).length ≤ 2 ^ max (bitEncode a).length ((bitEncode step).length + 1) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hm2 : 2 ^ ((bitEncode step).length + 1) ≤
        2 ^ max (bitEncode a).length ((bitEncode step).length + 1) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h3' : st.2.1 + 2 * st.2.2 ≤ a + 2 * step := h3
    have hlt : st.2.1 < 2 ^ (max (bitEncode a).length ((bitEncode step).length + 1) + 1) := by
      rw [pow_succ]; omega
    exact length_encodeNat_le hlt
  have hL : (bitEncode (u, (x, (a, step)))).length =
      2 * (3 * u.length) + 1 + (2 * (bitEncode x).length + 1 +
        (2 * (bitEncode a).length + 1 + (bitEncode step).length)) := by
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length]
  have hst_len : (bitEncode st).length =
      2 * (bitEncode st.1).length + 1 + (2 * (bitEncode st.2.1).length + 1 + (bitEncode st.2.2).length) := by
    rw [bitEncode_pair_len, bitEncode_pair_len]
  have h1' : st.1 = x := h1
  change (bitEncode st).length ≤ _
  rw [hst_len, h1']
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega
omit [BitstringEncoding α] in
private theorem bsIntStep_spec (dec : α × ℚ → Bool) (x : α) (q : ℚ) (B : ℕ)
    (hq0 : 0 ≤ q) (hqM : q < ((2 ^ B : ℕ) : ℚ))
    (hor : ∀ lam : ℚ, 0 ≤ lam → lam ≤ ((2 ^ B : ℕ) : ℚ) → (dec (x, lam) = true ↔ lam ≤ q)) :
    ∀ k ≤ B,
      let st := (bsIntStep dec)^[k] (x, (0, 2 ^ B / 2))
      st.1 = x ∧
      st.2.1 + 2 ^ (B - k) ≤ 2 ^ B ∧
      (st.2.1 : ℚ) ≤ q ∧
      q < ((st.2.1 + 2 ^ (B - k) : ℕ) : ℚ) ∧
      (k < B → st.2.2 = 2 ^ (B - 1 - k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, zero_add, Nat.cast_zero]
    refine ⟨trivial, le_rfl, hq0, hqM, fun hB => ?_⟩
    have hpow : 2 ^ B = 2 ^ (B - 1) * 2 := by
      conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ]
    rw [hpow, Nat.mul_div_cancel _ (by omega)]
  | succ k ih =>
    intro hk
    obtain ⟨hx, hle, hlo, hhi, hstep_eq⟩ := ih (by omega)
    have hltB : k < B := by omega
    have hs_eq : ((bsIntStep dec)^[k] (x, (0, 2 ^ B / 2))).2.2 = 2 ^ (B - 1 - k) := hstep_eq hltB
    set st := (bsIntStep dec)^[k] (x, (0, 2 ^ B / 2))
    have hpow2 : 2 ^ (B - k) = 2 ^ (B - 1 - k) + 2 ^ (B - 1 - k) := by
      have hexp : B - k = (B - 1 - k) + 1 := by omega
      rw [hexp, pow_succ]; ring
    have hnext_exp : B - (k + 1) = B - 1 - k := by omega
    have hcand_le : st.2.1 + 2 ^ (B - 1 - k) ≤ 2 ^ B := by omega
    have hcand_le_q : ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ) ≤ ((2 ^ B : ℕ) : ℚ) := by
      exact_mod_cast hcand_le
    have hdiv_step : (2 ^ (B - 1 - k)) / 2 = if k + 1 < B then 2 ^ (B - 1 - (k + 1)) else 0 := by
      split_ifs with hlt
      · have hexp : B - 1 - k = (B - 1 - (k + 1)) + 1 := by omega
        rw [hexp, pow_succ, Nat.mul_div_cancel _ (by omega)]
      · have heq0 : B - 1 - k = 0 := by omega
        rw [heq0]; rfl
    rw [Function.iterate_succ_apply']
    change let st' := bsIntStep dec st; _
    by_cases hdec_t : dec (x, ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ)) = true
    · have hst' : bsIntStep dec st = (x, (st.2.1 + 2 ^ (B - 1 - k), 2 ^ (B - 1 - k) / 2)) := by
        simp only [bsIntStep, hx, hs_eq, hdec_t, ↓reduceIte]
      have hq_ge : ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ) ≤ q :=
        (hor _ (Nat.cast_nonneg _) hcand_le_q).mp hdec_t
      dsimp only
      rw [hst', hnext_exp]
      refine ⟨rfl, by dsimp only; omega, hq_ge, ?_, fun hlt => by rw [hdiv_step, if_pos hlt]⟩
      dsimp only
      rw [show st.2.1 + 2 ^ (B - 1 - k) + 2 ^ (B - 1 - k) = st.2.1 + 2 ^ (B - k) by rw [hpow2]; ring]
      exact hhi
    · have hdec_f : dec (x, ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ)) = false := by
        cases h' : dec (x, ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ)) <;> simp_all
      have hst' : bsIntStep dec st = (x, (st.2.1, 2 ^ (B - 1 - k) / 2)) := by
        simp only [bsIntStep, hx, hs_eq, hdec_f, Bool.false_eq_true, ↓reduceIte]
      have hq_lt : q < ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ) := by
        by_contra hnot
        push Not at hnot
        exact hdec_t ((hor _ (Nat.cast_nonneg _) hcand_le_q).mpr hnot)
      dsimp only
      rw [hst', hnext_exp]
      exact ⟨rfl, by omega, hlo, hq_lt, fun hlt => by rw [hdiv_step, if_pos hlt]⟩
private def bsFracStep (dec : α × ℚ → Bool) (s : α × (ℕ × List Bool)) : α × (ℕ × List Bool) :=
  let lam : ℚ := ((2 * s.2.1 + 1 : ℕ) : ℚ) / ((2 ^ s.2.2.length : ℕ) : ℚ)
  (s.1, (2 * s.2.1 + if dec (s.1, lam) then 1 else 0, false :: s.2.2))
omit [BitstringEncoding α] in
private theorem bsFracStep_bound (dec : α × ℚ → Bool) (k : ℕ) (x : α) (a : ℕ) (ud : List Bool) :
    ((bsFracStep dec)^[k] (x, (a, ud))).1 = x ∧
    ((bsFracStep dec)^[k] (x, (a, ud))).2.2.length = ud.length + k ∧
    (bitEncode ((bsFracStep dec)^[k] (x, (a, ud))).2.1).length ≤ (bitEncode a).length + k := by
  induction k generalizing a ud with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    set b := dec (x, ((2 * a + 1 : ℕ) : ℚ) / ((2 ^ ud.length : ℕ) : ℚ))
    have hs : bsFracStep dec (x, (a, ud)) = (x, (2 * a + if b then 1 else 0, false :: ud)) := rfl
    rw [hs]
    obtain ⟨h1, h2, h3⟩ := ih (2 * a + if b then 1 else 0) (false :: ud)
    have halen : (bitEncode (2 * a + if b then 1 else 0)).length ≤ (bitEncode a).length + 1 := by
      cases b with
      | true =>
        change (encodeNat (2 * a + 1)).length ≤ (encodeNat a).length + 1
        rw [encodeNat_bit1, List.length_cons]
      | false =>
        by_cases ha : a = 0
        · subst ha; simp [PolyTimeLib.bitEncode_nat_eq, PolyTimeLib.encodeNat_zero]
        · change (encodeNat (2 * a)).length ≤ (encodeNat a).length + 1
          rw [encodeNat_bit0 ha, List.length_cons]
    refine ⟨h1, by rw [h2, List.length_cons]; omega, by omega⟩
private theorem isPolyTime_bsFracIter (dec : α × ℚ → Bool) (hdec : IsPolyTime dec) :
    IsPolyTime (fun p : List Bool × (α × (ℕ × List Bool)) => (bsFracStep dec)^[p.1.length] p.2) := by
  have hstep : IsPolyTime (bsFracStep dec) := by
    have hnum : IsPolyTime (fun s : α × (ℕ × List Bool) => 2 * s.2.1 + 1) := by
      have h : (fun s : α × (ℕ × List Bool) => 2 * s.2.1 + 1) =
          fun s => 2 * s.2.1 + if true then 1 else 0 := rfl
      rw [h]
      simpa using PolyTimeLib.isPolyTime_comp
        (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_fst) (PolyTimeLib.isPolyTime_const true))
        isPolyTime_natMul2Add
    have hden : IsPolyTime (fun s : α × (ℕ × List Bool) => 2 ^ s.2.2.length) :=
      PolyTimeLib.isPolyTime_comp (f := fun s : α × (ℕ × List Bool) => s.2.2) (g := fun u : List Bool => 2 ^ u.length)
        (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_snd) PolyTimeLib.isPolyTime_pow2Len
    have hcop : IsPolyTime (fun s : α × (ℕ × List Bool) =>
        (⟨(2 * s.2.1 + 1, 2 ^ s.2.2.length), by positivity,
          coprime_odd_pow2 s.2.1 s.2.2.length⟩ : CoprimePair)) :=
      isPolyTime_ofSubtype_out (fun s : α × (ℕ × List Bool) => (2 * s.2.1 + 1, 2 ^ s.2.2.length))
        (PolyTimeLib.isPolyTime_pair hnum hden)
        (fun s => ⟨by positivity, coprime_odd_pow2 s.2.1 s.2.2.length⟩)
    have hlam : IsPolyTime (fun s : α × (ℕ × List Bool) =>
        ((2 * s.2.1 + 1 : ℕ) : ℚ) / ((2 ^ s.2.2.length : ℕ) : ℚ)) :=
      PolyTimeLib.isPolyTime_comp hcop isPolyTime_coprimeToRat
    have hans : IsPolyTime (fun s : α × (ℕ × List Bool) =>
        dec (s.1, ((2 * s.2.1 + 1 : ℕ) : ℚ) / ((2 ^ s.2.2.length : ℕ) : ℚ))) :=
      PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst hlam) hdec
    have hna : IsPolyTime (fun s : α × (ℕ × List Bool) =>
        2 * s.2.1 + if dec (s.1, ((2 * s.2.1 + 1 : ℕ) : ℚ) / ((2 ^ s.2.2.length : ℕ) : ℚ))
          then 1 else 0) :=
      PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_fst) hans)
        isPolyTime_natMul2Add
    have hnu : IsPolyTime (fun s : α × (ℕ × List Bool) => false :: s.2.2) :=
      PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_snd) isPolyTime_unarySucc
    exact PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst (PolyTimeLib.isPolyTime_pair hna hnu)
  refine isPolyTime_iter (bsFracStep dec) hstep (6 * Polynomial.X + 8) (fun u ⟨x, a, ud⟩ k hk => ?_)
  obtain ⟨h1, h2, h3⟩ := bsFracStep_bound dec k x a ud
  set st := (bsFracStep dec)^[k] (x, (a, ud))
  have hL : (bitEncode (u, (x, (a, ud)))).length =
      2 * (3 * u.length) + 1 + (2 * (bitEncode x).length + 1 +
        (2 * (bitEncode a).length + 1 + 3 * ud.length)) := by
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len,
      bitEncode_listBool_length, bitEncode_listBool_length]
  have hst_len : (bitEncode st).length =
      2 * (bitEncode st.1).length + 1 + (2 * (bitEncode st.2.1).length + 1 + 3 * st.2.2.length) := by
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length]
  have h1' : st.1 = x := h1
  have h2' : st.2.2.length = ud.length + k := h2
  have h3' : (bitEncode st.2.1).length ≤ (bitEncode a).length + k := h3
  change (bitEncode st).length ≤ _
  rw [hst_len, h1', h2']
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega
omit [BitstringEncoding α] in
private theorem bsFracStep_spec (dec : α × ℚ → Bool) (x : α) (q : ℚ) (B a0 : ℕ)
    (ha0_lt : a0 < 2 ^ B) (hlo0 : (a0 : ℚ) ≤ q) (hhi0 : q < ((a0 + 1 : ℕ) : ℚ))
    (hor : ∀ lam : ℚ, 0 ≤ lam → lam ≤ ((2 ^ B : ℕ) : ℚ) → (dec (x, lam) = true ↔ lam ≤ q)) :
    ∀ k : ℕ,
      let st := (bsFracStep dec)^[k] (x, (a0, [false]))
      st.1 = x ∧
      st.2.2.length = k + 1 ∧
      st.2.1 < 2 ^ (B + k) ∧
      (st.2.1 : ℚ) / ((2 ^ k : ℕ) : ℚ) ≤ q ∧
      q < ((st.2.1 + 1 : ℕ) : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
  intro k
  induction k with
  | zero =>
    dsimp only
    simp only [Function.iterate_zero, id_eq, List.length_singleton, pow_zero, Nat.cast_one, div_one,
      Nat.add_zero]
    exact ⟨trivial, trivial, ha0_lt, hlo0, hhi0⟩
  | succ k ih =>
    obtain ⟨hx, hud, hlt, hlo, hhi⟩ := ih
    set st := (bsFracStep dec)^[k] (x, (a0, [false]))
    set lam : ℚ := ((2 * st.2.1 + 1 : ℕ) : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ)
    have hlam0 : 0 ≤ lam := by positivity
    have hlamM : lam ≤ ((2 ^ B : ℕ) : ℚ) := by
      have hnum_le : 2 * st.2.1 + 1 ≤ 2 ^ B * 2 ^ (k + 1) := by
        rw [← pow_add, show B + (k + 1) = (B + k) + 1 by omega, pow_succ]; omega
      have hpos : (0 : ℚ) < ((2 ^ (k + 1) : ℕ) : ℚ) := by positivity
      rw [div_le_iff₀ hpos]
      exact_mod_cast hnum_le
    rw [Function.iterate_succ_apply']
    change let st' := bsFracStep dec st; _
    have hstep_lam : ((2 * st.2.1 + 1 : ℕ) : ℚ) / ((2 ^ st.2.2.length : ℕ) : ℚ) = lam := by
      rw [hud]
    have hpow_q : ((2 ^ (k + 1) : ℕ) : ℚ) = 2 * ((2 ^ k : ℕ) : ℚ) := by
      push_cast; rw [pow_succ]; ring
    by_cases hdec_t : dec (x, lam) = true
    · have hst' : bsFracStep dec st = (x, (2 * st.2.1 + 1, false :: st.2.2)) := by
        simp only [bsFracStep, hx, hstep_lam, hdec_t, ↓reduceIte]
      have hq_ge : lam ≤ q := (hor lam hlam0 hlamM).mp hdec_t
      dsimp only
      rw [hst']
      refine ⟨rfl, by rw [List.length_cons, hud], ?_, hq_ge, ?_⟩
      · dsimp only
        have hlt' : st.2.1 < 2 ^ (B + k) := hlt
        rw [show B + (k + 1) = (B + k) + 1 by omega, pow_succ]; omega
      · have heq_hi : (((2 * st.2.1 + 1 + 1 : ℕ) : ℚ)) / ((2 ^ (k + 1) : ℕ) : ℚ) =
            ((st.2.1 + 1 : ℕ) : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
          rw [hpow_q]; push_cast; ring
        rw [heq_hi]; exact hhi
    · have hdec_f : dec (x, lam) = false := by cases h' : dec (x, lam) <;> simp_all
      have hst' : bsFracStep dec st = (x, (2 * st.2.1, false :: st.2.2)) := by
        simp only [bsFracStep, hx, hstep_lam, hdec_f, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hq_lt : q < lam := by
        by_contra hnot; push Not at hnot
        exact hdec_t ((hor lam hlam0 hlamM).mpr hnot)
      dsimp only
      rw [hst']
      refine ⟨rfl, by rw [List.length_cons, hud], ?_, ?_, hq_lt⟩
      · dsimp only
        have hlt' : st.2.1 < 2 ^ (B + k) := hlt
        rw [show B + (k + 1) = (B + k) + 1 by omega, pow_succ]; omega
      · have heq_lo : ((2 * st.2.1 : ℕ) : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ) =
            (st.2.1 : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
          rw [hpow_q]; push_cast; ring
        rw [heq_lo]; exact hlo
private abbrev CFState : Type := Bool × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
private abbrev cfDone (s : CFState) : Bool := s.1
private abbrev cfR0 (s : CFState) : ℕ := s.2.1
private abbrev cfR1 (s : CFState) : ℕ := s.2.2.1
private abbrev cfPp (s : CFState) : ℕ := s.2.2.2.1
private abbrev cfPc (s : CFState) : ℕ := s.2.2.2.2.1
private abbrev cfQp (s : CFState) : ℕ := s.2.2.2.2.2.1
private abbrev cfQc (s : CFState) : ℕ := s.2.2.2.2.2.2.1
private abbrev cfM (s : CFState) : ℕ := s.2.2.2.2.2.2.2
private def cfStep (s : CFState) : CFState :=
  if (cfDone s || decide (cfR1 s = 0)) then
    (true, (cfR0 s, (cfR1 s, (cfPp s, (cfPc s, (cfQp s, (cfQc s, cfM s)))))))
  else
    let dm := natDivMod (cfR0 s, cfR1 s)
    let t := dm.1
    let rn := dm.2
    let pn := t * cfPc s + cfPp s
    let qn := t * cfQc s + cfQp s
    if decide (qn ≤ cfM s) then
      (false, (cfR1 s, (rn, (cfPc s, (pn, (cfQc s, (qn, cfM s)))))))
    else
      (true, (cfR0 s, (cfR1 s, (cfPp s, (cfPc s, (cfQp s, (cfQc s, cfM s)))))))
private theorem cfStep_universal_bound (k : ℕ) (s : CFState) :
    let sk := cfStep^[k] s
    cfM sk = cfM s ∧
    max (cfR0 sk) (cfR1 sk) ≤ max (cfR0 s) (cfR1 s) ∧
    cfQc sk ≤ max (cfQc s) (cfM s) ∧
    cfQp sk ≤ max (cfQp s) (max (cfQc s) (cfM s)) ∧
    cfPc sk * cfR0 sk + cfPp sk * cfR1 sk = cfPc s * cfR0 s + cfPp s * cfR1 s ∧
    cfPc sk ≤ max (cfPc s) (cfPp s) + (cfPc s * cfR0 s + cfPp s * cfR1 s) ∧
    cfPp sk ≤ max (cfPc s) (cfPp s) + (cfPc s * cfR0 s + cfPp s * cfR1 s) := by
  induction k with
  | zero =>
    dsimp only
    simp only [Function.iterate_zero, id_eq]
    exact ⟨trivial, le_rfl, le_max_left _ _, le_max_left _ _, trivial, by omega, by omega⟩
  | succ k ih =>
    obtain ⟨hM, hR, hQc, hQp, hE, hPc, hPp⟩ := ih
    set sk := cfStep^[k] s
    rw [Function.iterate_succ_apply']
    change let sk' := cfStep sk; _
    by_cases hstop : cfDone sk || decide (cfR1 sk = 0)
    · have hsk' : cfStep sk =
          (true, (cfR0 sk, (cfR1 sk, (cfPp sk, (cfPc sk, (cfQp sk, (cfQc sk, cfM sk))))))) := by
        simp [cfStep, hstop]
      dsimp only
      rw [hsk']
      exact ⟨hM, hR, hQc, hQp, hE, hPc, hPp⟩
    · have hr1_ne : cfR1 sk ≠ 0 := by
        intro hz
        have : (cfDone sk || decide (cfR1 sk = 0)) = true := by simp [hz]
        exact hstop this
      have hdm : natDivMod (cfR0 sk, cfR1 sk) = (cfR0 sk / cfR1 sk, cfR0 sk % cfR1 sk) := by
        simp [natDivMod, hr1_ne]
      set t := cfR0 sk / cfR1 sk
      set rn := cfR0 sk % cfR1 sk
      set pn := t * cfPc sk + cfPp sk
      set qn := t * cfQc sk + cfQp sk
      by_cases hqle : qn ≤ cfM sk
      · have hsk' : cfStep sk = (false, (cfR1 sk, (rn, (cfPc sk, (pn, (cfQc sk, (qn, cfM sk))))))) := by
          simp only [cfStep, hstop, Bool.false_eq_true, ↓reduceIte, hdm, decide_eq_true hqle, t, rn, pn, qn]
        dsimp only
        rw [hsk']
        have hrn_lt : rn < cfR1 sk := Nat.mod_lt _ (Nat.pos_of_ne_zero hr1_ne)
        have hE' : pn * cfR1 sk + cfPc sk * rn = cfPc sk * cfR0 sk + cfPp sk * cfR1 sk := by
          have hdiv : cfR1 sk * t + rn = cfR0 sk := Nat.div_add_mod (cfR0 sk) (cfR1 sk)
          calc pn * cfR1 sk + cfPc sk * rn
              = (t * cfPc sk + cfPp sk) * cfR1 sk + cfPc sk * rn := rfl
            _ = cfPc sk * (cfR1 sk * t + rn) + cfPp sk * cfR1 sk := by ring
            _ = cfPc sk * cfR0 sk + cfPp sk * cfR1 sk := by rw [hdiv]
        have hpn_le : pn ≤ pn * cfR1 sk := Nat.le_mul_of_pos_right pn (Nat.pos_of_ne_zero hr1_ne)
        refine ⟨hM, ?_, ?_, ?_, hE'.trans hE, ?_, hPc⟩
        · simp only [cfR0, cfR1]
          have h1 : cfR1 sk ≤ max (cfR0 s) (cfR1 s) := le_trans (le_max_right _ _) hR
          exact max_le h1 (le_trans (le_of_lt hrn_lt) h1)
        · simp only [cfQc]; exact le_trans hqle (by rw [hM]; exact le_max_right _ _)
        · simp only [cfQp]; exact le_trans hQc (le_max_right _ _)
        · change pn ≤ max (cfPc s) (cfPp s) + (cfPc s * cfR0 s + cfPp s * cfR1 s)
          have hE_tot : pn * cfR1 sk + cfPc sk * rn = cfPc s * cfR0 s + cfPp s * cfR1 s := hE'.trans hE
          omega
      · have hsk' : cfStep sk =
            (true, (cfR0 sk, (cfR1 sk, (cfPp sk, (cfPc sk, (cfQp sk, (cfQc sk, cfM sk))))))) := by
          simp [cfStep, hstop, hdm, hqle, t, rn, qn]
        dsimp only
        rw [hsk']
        exact ⟨hM, hR, hQc, hQp, hE, hPc, hPp⟩
private theorem isPolyTime_cfDone : IsPolyTime cfDone :=
  PolyTimeLib.isPolyTime_fst (α := Bool) (β := ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
private theorem isPolyTime_cfT1 : IsPolyTime (fun s : CFState => s.2) := PolyTimeLib.isPolyTime_snd
private theorem isPolyTime_cfR0 : IsPolyTime cfR0 :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2) (g := Prod.fst) isPolyTime_cfT1 PolyTimeLib.isPolyTime_fst
private theorem isPolyTime_cfT2 : IsPolyTime (fun s : CFState => s.2.2) :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2) (g := Prod.snd) isPolyTime_cfT1 PolyTimeLib.isPolyTime_snd
private theorem isPolyTime_cfR1 : IsPolyTime cfR1 :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2) (g := Prod.fst) isPolyTime_cfT2 PolyTimeLib.isPolyTime_fst
private theorem isPolyTime_cfT3 : IsPolyTime (fun s : CFState => s.2.2.2) :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2) (g := Prod.snd) isPolyTime_cfT2 PolyTimeLib.isPolyTime_snd
private theorem isPolyTime_cfPp : IsPolyTime cfPp :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2) (g := Prod.fst) isPolyTime_cfT3 PolyTimeLib.isPolyTime_fst
private theorem isPolyTime_cfT4 : IsPolyTime (fun s : CFState => s.2.2.2.2) :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2) (g := Prod.snd) isPolyTime_cfT3 PolyTimeLib.isPolyTime_snd
private theorem isPolyTime_cfPc : IsPolyTime cfPc :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2) (g := Prod.fst) isPolyTime_cfT4 PolyTimeLib.isPolyTime_fst
private theorem isPolyTime_cfT5 : IsPolyTime (fun s : CFState => s.2.2.2.2.2) :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2) (g := Prod.snd) isPolyTime_cfT4 PolyTimeLib.isPolyTime_snd
private theorem isPolyTime_cfQp : IsPolyTime cfQp :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2.2) (g := Prod.fst) isPolyTime_cfT5 PolyTimeLib.isPolyTime_fst
private theorem isPolyTime_cfT6 : IsPolyTime (fun s : CFState => s.2.2.2.2.2.2) :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2.2) (g := Prod.snd) isPolyTime_cfT5 PolyTimeLib.isPolyTime_snd
private theorem isPolyTime_cfQc : IsPolyTime cfQc :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2.2.2) (g := Prod.fst) isPolyTime_cfT6 PolyTimeLib.isPolyTime_fst
private theorem isPolyTime_cfM : IsPolyTime cfM :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2.2.2) (g := Prod.snd) isPolyTime_cfT6 PolyTimeLib.isPolyTime_snd
private theorem isPolyTime_cfStep : IsPolyTime cfStep := by
  have hDone := isPolyTime_cfDone
  have hR0 := isPolyTime_cfR0
  have hR1 := isPolyTime_cfR1
  have hPp := isPolyTime_cfPp
  have hPc := isPolyTime_cfPc
  have hQp := isPolyTime_cfQp
  have hQc := isPolyTime_cfQc
  have hM := isPolyTime_cfM
  have hStop : IsPolyTime (fun s : CFState => cfDone s || decide (cfR1 s = 0)) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hDone (PolyTimeLib.isPolyTime_comp hR1 isPolyTime_natIsZero)) isPolyTime_boolOr
  have hFreeze : IsPolyTime (fun s : CFState =>
      (true, (cfR0 s, (cfR1 s, (cfPp s, (cfPc s, (cfQp s, (cfQc s, cfM s)))))))) :=
    PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const true) PolyTimeLib.isPolyTime_snd
  have hDM : IsPolyTime (fun s : CFState => natDivMod (cfR0 s, cfR1 s)) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hR0 hR1) isPolyTime_natDivMod
  have hT : IsPolyTime (fun s : CFState => (natDivMod (cfR0 s, cfR1 s)).1) :=
    PolyTimeLib.isPolyTime_comp hDM PolyTimeLib.isPolyTime_fst
  have hRn : IsPolyTime (fun s : CFState => (natDivMod (cfR0 s, cfR1 s)).2) :=
    PolyTimeLib.isPolyTime_comp hDM PolyTimeLib.isPolyTime_snd
  have hPn : IsPolyTime (fun s : CFState => (natDivMod (cfR0 s, cfR1 s)).1 * cfPc s + cfPp s) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hT hPc) PolyTimeLib.isPolyTime_mulNat) hPp)
      PolyTimeLib.isPolyTime_addNat
  have hQn : IsPolyTime (fun s : CFState => (natDivMod (cfR0 s, cfR1 s)).1 * cfQc s + cfQp s) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hT hQc) PolyTimeLib.isPolyTime_mulNat) hQp)
      PolyTimeLib.isPolyTime_addNat
  have hQle : IsPolyTime (fun s : CFState =>
      decide ((natDivMod (cfR0 s, cfR1 s)).1 * cfQc s + cfQp s ≤ cfM s)) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hQn hM) PolyTimeLib.isPolyTime_leNat
  have hAdv : IsPolyTime (fun s : CFState =>
      (false, (cfR1 s, ((natDivMod (cfR0 s, cfR1 s)).2, (cfPc s,
        ((natDivMod (cfR0 s, cfR1 s)).1 * cfPc s + cfPp s, (cfQc s,
          ((natDivMod (cfR0 s, cfR1 s)).1 * cfQc s + cfQp s, cfM s)))))))) :=
    PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const false)
      (PolyTimeLib.isPolyTime_pair hR1 (PolyTimeLib.isPolyTime_pair hRn (PolyTimeLib.isPolyTime_pair hPc
        (PolyTimeLib.isPolyTime_pair hPn (PolyTimeLib.isPolyTime_pair hQc (PolyTimeLib.isPolyTime_pair hQn hM))))))
  exact PolyTimeLib.isPolyTime_ite hStop hFreeze (PolyTimeLib.isPolyTime_ite hQle hAdv hFreeze)
private theorem isPolyTime_cfIter :
    IsPolyTime (fun p : List Bool × CFState => cfStep^[p.1.length] p.2) := by
  refine isPolyTime_iter cfStep isPolyTime_cfStep (32 * Polynomial.X + 40) (fun u s k _ => ?_)
  obtain ⟨hM, hR, hQc, hQp, _, hPc, hPp⟩ := cfStep_universal_bound k s
  set sk := cfStep^[k] s
  have hLs : (bitEncode s).length =
      2 * 1 + 1 + (2 * (bitEncode (cfR0 s)).length + 1 +
        (2 * (bitEncode (cfR1 s)).length + 1 +
          (2 * (bitEncode (cfPp s)).length + 1 +
            (2 * (bitEncode (cfPc s)).length + 1 +
              (2 * (bitEncode (cfQp s)).length + 1 +
                (2 * (bitEncode (cfQc s)).length + 1 + (bitEncode (cfM s)).length)))))) := by
    simp only [cfR0, cfR1, cfPp, cfPc, cfQp, cfQc, cfM]
    repeat rw [bitEncode_pair_len]
    rfl
  have hL : (bitEncode (u, s)).length = 2 * (3 * u.length) + 1 + (bitEncode s).length := by
    rw [bitEncode_pair_len, bitEncode_listBool_length]
  have hlen_le_of : ∀ {x y : ℕ}, x ≤ y → (bitEncode x).length ≤ (bitEncode y).length := by
    intro x y hxy
    exact length_encodeNat_le (lt_of_le_of_lt hxy (lt_two_pow_length_encodeNat y))
  have hlen_max : ∀ a b : ℕ, (bitEncode (max a b)).length ≤ max (bitEncode a).length (bitEncode b).length := by
    intro a b; rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _
  have hL_r0 : (bitEncode (cfR0 sk)).length ≤ (bitEncode s).length := by
    have := le_trans (hlen_le_of (le_trans (le_max_left _ _) hR)) (hlen_max (cfR0 s) (cfR1 s))
    omega
  have hL_r1 : (bitEncode (cfR1 sk)).length ≤ (bitEncode s).length := by
    have := le_trans (hlen_le_of (le_trans (le_max_right _ _) hR)) (hlen_max (cfR0 s) (cfR1 s))
    omega
  have hL_qc : (bitEncode (cfQc sk)).length ≤ (bitEncode s).length := by
    have := le_trans (hlen_le_of hQc) (hlen_max (cfQc s) (cfM s))
    omega
  have hL_qp : (bitEncode (cfQp sk)).length ≤ (bitEncode s).length := by
    have h1 := le_trans (hlen_le_of hQp) (hlen_max (cfQp s) (max (cfQc s) (cfM s)))
    have h2 := hlen_max (cfQc s) (cfM s)
    omega
  have hL_m : (bitEncode (cfM sk)).length ≤ (bitEncode s).length := by
    rw [hM]; omega
  have hBnd_p : max (cfPc s) (cfPp s) + (cfPc s * cfR0 s + cfPp s * cfR1 s) <
      2 ^ (2 * (bitEncode s).length + 2) := by
    have h1 : max (cfPc s) (cfPp s) < 2 ^ (bitEncode s).length := by
      have ha := lt_two_pow_bitEncode_nat (cfPc s)
      have hb := lt_two_pow_bitEncode_nat (cfPp s)
      have hpa : 2 ^ (bitEncode (cfPc s)).length ≤ 2 ^ (bitEncode s).length :=
        Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega)
      have hpb : 2 ^ (bitEncode (cfPp s)).length ≤ 2 ^ (bitEncode s).length :=
        Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega)
      omega
    have h2 : cfPc s * cfR0 s < 2 ^ (2 * (bitEncode s).length) := by
      rw [two_mul, pow_add]
      have ha : cfPc s < 2 ^ (bitEncode s).length := lt_of_lt_of_le (lt_two_pow_bitEncode_nat _)
        (Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega))
      have hb : cfR0 s < 2 ^ (bitEncode s).length := lt_of_lt_of_le (lt_two_pow_bitEncode_nat _)
        (Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega))
      exact Nat.mul_lt_mul'' ha hb
    have h3 : cfPp s * cfR1 s < 2 ^ (2 * (bitEncode s).length) := by
      rw [two_mul, pow_add]
      have ha : cfPp s < 2 ^ (bitEncode s).length := lt_of_lt_of_le (lt_two_pow_bitEncode_nat _)
        (Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega))
      have hb : cfR1 s < 2 ^ (bitEncode s).length := lt_of_lt_of_le (lt_two_pow_bitEncode_nat _)
        (Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega))
      exact Nat.mul_lt_mul'' ha hb
    have hp : 2 ^ (bitEncode s).length ≤ 2 ^ (2 * (bitEncode s).length) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ, pow_succ]; omega
  have hL_pc : (bitEncode (cfPc sk)).length ≤ 2 * (bitEncode s).length + 2 :=
    length_encodeNat_le (lt_of_le_of_lt hPc hBnd_p)
  have hL_pp : (bitEncode (cfPp sk)).length ≤ 2 * (bitEncode s).length + 2 :=
    length_encodeNat_le (lt_of_le_of_lt hPp hBnd_p)
  have hLsk : (bitEncode sk).length =
      2 * 1 + 1 + (2 * (bitEncode (cfR0 sk)).length + 1 +
        (2 * (bitEncode (cfR1 sk)).length + 1 +
          (2 * (bitEncode (cfPp sk)).length + 1 +
            (2 * (bitEncode (cfPc sk)).length + 1 +
              (2 * (bitEncode (cfQp sk)).length + 1 +
                (2 * (bitEncode (cfQc sk)).length + 1 + (bitEncode (cfM sk)).length)))))) := by
    simp only [cfR0, cfR1, cfPp, cfPc, cfQp, cfQc, cfM]
    repeat rw [bitEncode_pair_len]
    rfl
  change (bitEncode sk).length ≤ _
  rw [hLsk]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega
private def cfInit (a B : ℕ) : CFState :=
  (false, (a, (2 ^ (3 * B + 1), (0, (1, (1, (0, 2 ^ B)))))))
/-- Core loop invariants of `cfStep^[k] (cfInit a B)`:
Bézout determinant `±1`, exact linear combinations for `(a, D)`, denominator bounds,
and exponential growth `q_curr ≥ 2 ^ ((k - 1) / 2)` while active. -/
private theorem cfStep_inv (a B : ℕ) :
    ∀ k : ℕ,
      let st := cfStep^[k] (cfInit a B)
      cfM st = 2 ^ B ∧
      ((cfPc st : ℤ) * (cfQp st : ℤ) - (cfQc st : ℤ) * (cfPp st : ℤ) = 1 ∨
       (cfPc st : ℤ) * (cfQp st : ℤ) - (cfQc st : ℤ) * (cfPp st : ℤ) = -1) ∧
      cfPc st * cfR0 st + cfPp st * cfR1 st = a ∧
      cfQc st * cfR0 st + cfQp st * cfR1 st = 2 ^ (3 * B + 1) ∧
      cfQc st ≤ 2 ^ B ∧
      (1 ≤ k → 1 ≤ cfQc st) ∧
      (1 ≤ k → cfDone st = false → cfR1 st < cfR0 st) ∧
      (1 ≤ k → cfDone st = false → cfQp st ≤ cfQc st) ∧
      (2 ≤ k → cfDone st = false → 2 ^ ((k - 1) / 2) ≤ cfQc st ∧ 2 ^ ((k - 2) / 2) ≤ cfQp st) ∧
      (cfDone st = true →
        cfR1 st = 0 ∨
        (0 < cfR1 st ∧ 2 ^ B < (cfR0 st / cfR1 st) * cfQc st + cfQp st)) := by
  intro k
  induction k with
  | zero =>
    dsimp only
    simp only [Function.iterate_zero, id_eq, cfInit, cfM, cfPc, cfQp, cfQc, cfPp, cfR0, cfR1, cfDone]
    exact ⟨trivial, Or.inl (by norm_num), by ring, by ring, Nat.zero_le _,
      fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => Bool.noConfusion h⟩
  | succ k ih =>
    obtain ⟨hM, hdet, ha_eq, hD_eq, hQc_le, hQc_pos, hr_lt, hqp_le, hgrow, hdone⟩ := ih
    set st := cfStep^[k] (cfInit a B)
    rw [Function.iterate_succ_apply']
    change let st' := cfStep st; _
    by_cases hstop : cfDone st || decide (cfR1 st = 0)
    · have hst' : cfStep st =
          (true, (cfR0 st, (cfR1 st, (cfPp st, (cfPc st, (cfQp st, (cfQc st, cfM st))))))) := by
        simp [cfStep, hstop]
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        simp [st, cfInit, cfDone, cfR1] at hstop
      dsimp only
      rw [hst']
      refine ⟨hM, hdet, ha_eq, hD_eq, hQc_le, fun _ => hQc_pos hk1,
        fun _ hd => Bool.noConfusion hd, fun _ hd => Bool.noConfusion hd, fun _ hd => Bool.noConfusion hd, fun _ => ?_⟩
      cases hst_d : cfDone st with
      | true => exact hdone hst_d
      | false =>
        simp [hst_d] at hstop
        exact Or.inl hstop
    · have hd_false : cfDone st = false := by
        cases h : cfDone st <;> simp_all
      have hr1_ne : cfR1 st ≠ 0 := by
        intro hz; simp [hz] at hstop
      have hdm : natDivMod (cfR0 st, cfR1 st) = (cfR0 st / cfR1 st, cfR0 st % cfR1 st) := by
        simp [natDivMod, hr1_ne]
      set t := cfR0 st / cfR1 st
      set rn := cfR0 st % cfR1 st
      set pn := t * cfPc st + cfPp st
      set qn := t * cfQc st + cfQp st
      by_cases hqle : qn ≤ cfM st
      · have hst' : cfStep st = (false, (cfR1 st, (rn, (cfPc st, (pn, (cfQc st, (qn, cfM st))))))) := by
          simp only [cfStep, hstop, Bool.false_eq_true, ↓reduceIte, hdm, decide_eq_true hqle, t, rn, pn, qn]
        dsimp only
        rw [hst']
        have hdiv : cfR1 st * t + rn = cfR0 st := Nat.div_add_mod (cfR0 st) (cfR1 st)
        have hdet' : (pn : ℤ) * (cfQc st : ℤ) - (qn : ℤ) * (cfPc st : ℤ) = 1 ∨
            (pn : ℤ) * (cfQc st : ℤ) - (qn : ℤ) * (cfPc st : ℤ) = -1 := by
          have hid : (pn : ℤ) * (cfQc st : ℤ) - (qn : ℤ) * (cfPc st : ℤ) =
              -((cfPc st : ℤ) * (cfQp st : ℤ) - (cfQc st : ℤ) * (cfPp st : ℤ)) := by
            simp only [pn, qn]; push_cast; ring
          rcases hdet with hd1 | hd2
          · right; linarith
          · left; linarith
        have ha' : pn * cfR1 st + cfPc st * rn = a := by
          calc pn * cfR1 st + cfPc st * rn
              = cfPc st * (cfR1 st * t + rn) + cfPp st * cfR1 st := by simp only [pn]; ring
            _ = cfPc st * cfR0 st + cfPp st * cfR1 st := by rw [hdiv]
            _ = a := ha_eq
        have hD' : qn * cfR1 st + cfQc st * rn = 2 ^ (3 * B + 1) := by
          calc qn * cfR1 st + cfQc st * rn
              = cfQc st * (cfR1 st * t + rn) + cfQp st * cfR1 st := by simp only [qn]; ring
            _ = cfQc st * cfR0 st + cfQp st * cfR1 st := by rw [hdiv]
            _ = 2 ^ (3 * B + 1) := hD_eq
        have hqn_pos : 1 ≤ qn := by
          cases k with
          | zero =>
            simp only [st, Function.iterate_zero, id_eq, cfInit, cfQc, cfQp, qn]; omega
          | succ k' =>
            have ht1 : 1 ≤ t := Nat.div_pos (le_of_lt (hr_lt (by omega) hd_false))
              (Nat.pos_of_ne_zero hr1_ne)
            have hqc1 : 1 ≤ cfQc st := hQc_pos (by omega)
            have : 1 ≤ t * cfQc st := Nat.mul_pos ht1 hqc1
            omega
        have hqc_le_qn : cfQc st ≤ qn := by
          cases k with
          | zero =>
            simp only [st, Function.iterate_zero, id_eq, cfInit, cfQc, cfQp, qn]; omega
          | succ k' =>
            have ht1 : 1 ≤ t := Nat.div_pos (le_of_lt (hr_lt (by omega) hd_false))
              (Nat.pos_of_ne_zero hr1_ne)
            have : cfQc st ≤ t * cfQc st := Nat.le_mul_of_pos_left _ ht1
            omega
        refine ⟨hM, hdet', ha', hD', by dsimp only [cfQc]; omega, fun _ => hqn_pos,
          fun _ _ => Nat.mod_lt _ (Nat.pos_of_ne_zero hr1_ne),
          fun _ _ => hqc_le_qn, fun hk2 _ => ?_, fun hd => Bool.noConfusion hd⟩
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero =>
            simp only [Nat.add_sub_cancel]
            exact ⟨hqn_pos, hQc_pos (by omega)⟩
          | succ k'' =>
            obtain ⟨hg1, hg2⟩ := hgrow (by omega) hd_false
            have ht1 : 1 ≤ t := Nat.div_pos (le_of_lt (hr_lt (by omega) hd_false))
              (Nat.pos_of_ne_zero hr1_ne)
            have hqn_ge : cfQc st + cfQp st ≤ qn := by
              have : cfQc st ≤ t * cfQc st := Nat.le_mul_of_pos_left _ ht1
              show cfQc st + cfQp st ≤ t * cfQc st + cfQp st; omega
            refine ⟨?_, hg1⟩
            have hq2 : 2 * cfQp st ≤ qn := by
              have := hqp_le (by omega) hd_false; omega
            have hexp : (k'' + 1 + 1 + 1 - 1) / 2 = (k'' + 1 + 1 - 2) / 2 + 1 := by omega
            dsimp only [cfQc]
            rw [hexp, pow_succ]
            omega
      · have hst' : cfStep st =
            (true, (cfR0 st, (cfR1 st, (cfPp st, (cfPc st, (cfQp st, (cfQc st, cfM st))))))) := by
          simp [cfStep, hstop, hdm, hqle, t, rn, qn]
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          subst hk0
          have hqn1 : qn = 1 := by
            simp [qn, st, cfInit, cfQc, cfQp]
          have hM1 : 1 ≤ cfM st := by rw [hM]; exact Nat.one_le_two_pow
          exact hqle (by rw [hqn1]; exact hM1)
        dsimp only
        rw [hst']
        exact ⟨hM, hdet, ha_eq, hD_eq, hQc_le, fun _ => hQc_pos hk1,
          fun _ hd => Bool.noConfusion hd, fun _ hd => Bool.noConfusion hd, fun _ hd => Bool.noConfusion hd,
          fun _ => Or.inr ⟨Nat.pos_of_ne_zero hr1_ne, by dsimp only [cfR0, cfR1, cfQc, cfQp, qn, t] at hqle ⊢; omega⟩⟩
/-- After `2 * B + 3` steps, `cfStep` has unconditionally halted (`cfDone = true`) with
coprime denominator `≥ 1`. -/
private theorem cfStep_halts (a B : ℕ) :
    let st := cfStep^[2 * B + 3] (cfInit a B)
    cfDone st = true ∧ cfQc st ≠ 0 ∧ Nat.Coprime (cfPc st) (cfQc st) := by
  obtain ⟨_, hdet, _, _, hQc_le, hQc_pos, _, _, hgrow, _⟩ := cfStep_inv a B (2 * B + 3)
  set st := cfStep^[2 * B + 3] (cfInit a B)
  have hdone : cfDone st = true := by
    by_contra hnot
    have hdf : cfDone st = false := by cases h : cfDone st <;> simp_all
    obtain ⟨hg, _⟩ := hgrow (by omega) hdf
    have hexp : (2 * B + 3 - 1) / 2 = B + 1 := by omega
    rw [hexp, pow_succ] at hg
    have hQc_le' : cfQc st ≤ 2 ^ B := hQc_le
    have : 0 < 2 ^ B := by positivity
    omega
  have hqnz : cfQc st ≠ 0 := by have := hQc_pos (by omega); omega
  have hcop : Nat.Coprime (cfPc st) (cfQc st) := by
    rw [← Int.natAbs_natCast (cfPc st), ← Int.natAbs_natCast (cfQc st), ← Int.isCoprime_iff_nat_coprime]
    rcases hdet with hd | hd
    · exact ⟨(cfQp st : ℤ), -(cfPp st : ℤ), by linarith⟩
    · exact ⟨-(cfQp st : ℤ), (cfPp st : ℤ), by linarith⟩
  exact ⟨hdone, hqnz, hcop⟩
/-- Exact rational recovery from a `1 / (2 * M^3)` bracket via the 5-line integer triangle
inequality (no ContinuedFraction library needed). -/
private theorem cfStep_recovers (a B : ℕ) (q : ℚ)
    (hq0 : 0 ≤ q) (hqden : q.den ≤ 2 ^ B)
    (hlo : (a : ℚ) / ((2 ^ (3 * B + 1) : ℕ) : ℚ) ≤ q)
    (hhi : q < ((a + 1 : ℕ) : ℚ) / ((2 ^ (3 * B + 1) : ℕ) : ℚ)) :
    let st := cfStep^[2 * B + 3] (cfInit a B)
    ((cfPc st : ℚ) / (cfQc st : ℚ)) = q := by
  obtain ⟨_, hdet, ha_eq, hD_eq, hQc_le, _, _, _, _, hdone_spec⟩ := cfStep_inv a B (2 * B + 3)
  obtain ⟨hdone, hqnz, _⟩ := cfStep_halts a B
  set st := cfStep^[2 * B + 3] (cfInit a B)
  set M : ℕ := 2 ^ B
  set D : ℕ := 2 ^ (3 * B + 1)
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  have hD_eq_M : D = 2 * M ^ 3 := by
    simp only [D, M]; rw [pow_succ, ← pow_mul, mul_comm B 3]; ring
  set u : ℕ := q.num.toNat
  set v : ℕ := q.den
  have hv_pos : 1 ≤ v := q.pos
  have hq_eq : q = (u : ℚ) / (v : ℚ) := by
    have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
    have hu_int : (u : ℤ) = q.num := Int.toNat_of_nonneg hnum_nn
    rw [← Rat.num_div_den q, ← hu_int]; push_cast; rfl
  -- Bracket in integer form: |a * v - D * u| < v
  have hbr_lo : (a : ℤ) * (v : ℤ) ≤ (D : ℤ) * (u : ℤ) := by
    have hpos : (0 : ℚ) < (D : ℚ) * (v : ℚ) := by positivity
    have h1 : (a : ℚ) / (D : ℚ) ≤ (u : ℚ) / (v : ℚ) := by rw [← hq_eq]; exact hlo
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
    have h2 : (a : ℚ) * (v : ℚ) ≤ (D : ℚ) * (u : ℚ) := by linarith
    exact_mod_cast h2
  have hbr_hi : (D : ℤ) * (u : ℤ) < ((a : ℤ) + 1) * (v : ℤ) := by
    have h1 : (u : ℚ) / (v : ℚ) < ((a + 1 : ℕ) : ℚ) / (D : ℚ) := by rw [← hq_eq]; exact hhi
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    have h2 : (u : ℚ) * (D : ℚ) < ((a : ℚ) + 1) * (v : ℚ) := by push_cast at h1; exact h1
    have h3 : (D : ℚ) * (u : ℚ) < ((a : ℚ) + 1) * (v : ℚ) := by linarith
    exact_mod_cast h3
  have habs_br : |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)| < (v : ℤ) := by
    rw [abs_lt]; constructor <;> linarith
  -- Key identity: |a * q_curr - D * p_curr| = r_1
  have hdiff_r1 : |(a : ℤ) * (cfQc st : ℤ) - (D : ℤ) * (cfPc st : ℤ)| = (cfR1 st : ℤ) := by
    have hid : (a : ℤ) * (cfQc st : ℤ) - (D : ℤ) * (cfPc st : ℤ) =
        -((cfPc st : ℤ) * (cfQp st : ℤ) - (cfQc st : ℤ) * (cfPp st : ℤ)) * (cfR1 st : ℤ) := by
      have ha_z : (a : ℤ) = (cfPc st : ℤ) * (cfR0 st : ℤ) + (cfPp st : ℤ) * (cfR1 st : ℤ) := by
        exact_mod_cast ha_eq.symm
      have hD_z : (D : ℤ) = (cfQc st : ℤ) * (cfR0 st : ℤ) + (cfQp st : ℤ) * (cfR1 st : ℤ) := by
        exact_mod_cast hD_eq.symm
      rw [ha_z, hD_z]; ring
    rw [hid]
    rcases hdet with hd | hd
    · rw [hd]; simp
    · rw [hd]; simp
  -- Cross-multiplication identity
  have hcross : (D : ℤ) * ((cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)) =
      (cfQc st : ℤ) * ((a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)) -
      (v : ℤ) * ((a : ℤ) * (cfQc st : ℤ) - (D : ℤ) * (cfPc st : ℤ)) := by ring
  have htri : (D : ℤ) * |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| ≤
      (cfQc st : ℤ) * |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)| + (v : ℤ) * (cfR1 st : ℤ) := by
    have hD_nn : (0 : ℤ) ≤ (D : ℤ) := by positivity
    calc (D : ℤ) * |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)|
        = |(D : ℤ) * ((cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ))| := by
            rw [abs_mul, abs_of_nonneg hD_nn]
      _ = |(cfQc st : ℤ) * ((a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)) -
            (v : ℤ) * ((a : ℤ) * (cfQc st : ℤ) - (D : ℤ) * (cfPc st : ℤ))| := by rw [hcross]
      _ ≤ |(cfQc st : ℤ) * ((a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ))| +
            |(v : ℤ) * ((a : ℤ) * (cfQc st : ℤ) - (D : ℤ) * (cfPc st : ℤ))| := abs_sub _ _
      _ = (cfQc st : ℤ) * |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)| + (v : ℤ) * (cfR1 st : ℤ) := by
            rw [abs_mul, abs_mul,
              show |(cfQc st : ℤ)| = (cfQc st : ℤ) from abs_of_nonneg (Nat.cast_nonneg _),
              show |(v : ℤ)| = (v : ℤ) from abs_of_nonneg (Nat.cast_nonneg _), hdiff_r1]
  have hpcv_eq : (cfPc st : ℤ) * (v : ℤ) = (cfQc st : ℤ) * (u : ℤ) := by
    suffices hlt1 : |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| < 1 by
      have hz : |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| = 0 := by
        have := abs_nonneg ((cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)); omega
      have := abs_eq_zero.mp hz; omega
    have hM_z : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_pos
    have hD_z : (D : ℤ) = 2 * (M : ℤ) ^ 3 := by exact_mod_cast hD_eq_M
    have hqc_z : (cfQc st : ℤ) ≤ (M : ℤ) := by exact_mod_cast hQc_le
    have hqc_pos_z : (1 : ℤ) ≤ (cfQc st : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero hqnz)
    have hv_z : (v : ℤ) ≤ (M : ℤ) := by exact_mod_cast hqden
    have hv_pos_z : (1 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv_pos
    have hterm1 : (cfQc st : ℤ) * |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)| < (M : ℤ) ^ 2 := by
      have h1 : (cfQc st : ℤ) * |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)| < (cfQc st : ℤ) * (v : ℤ) :=
        mul_lt_mul_of_pos_left habs_br (by linarith)
      have h2 : (cfQc st : ℤ) * (v : ℤ) ≤ (M : ℤ) ^ 2 := by
        rw [sq]; exact mul_le_mul hqc_z hv_z (by linarith) (by linarith)
      linarith
    rcases hdone_spec hdone with hr1_zero | ⟨_, hqn_gt⟩
    · have hD_pos_z : (0 : ℤ) < (D : ℤ) := by positivity
      have hM2_le_D : (M : ℤ) ^ 2 ≤ (D : ℤ) := by
        rw [hD_z]
        have h1 : (M : ℤ) ^ 2 * 1 ≤ (M : ℤ) ^ 2 * (2 * (M : ℤ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        linarith [show (M : ℤ) ^ 2 * (2 * (M : ℤ)) = 2 * (M : ℤ) ^ 3 by ring]
      have hbound : (D : ℤ) * |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| < (D : ℤ) * 1 := by
        rw [hr1_zero] at htri; simp only [Nat.cast_zero, mul_zero, add_zero] at htri
        linarith
      exact lt_of_mul_lt_mul_left hbound (le_of_lt hD_pos_z)
    · set qn : ℕ := (cfR0 st / cfR1 st) * cfQc st + cfQp st
      have hqn_r1 : qn * cfR1 st ≤ D := by
        have hdiv : cfR1 st * (cfR0 st / cfR1 st) + cfR0 st % cfR1 st = cfR0 st :=
          Nat.div_add_mod (cfR0 st) (cfR1 st)
        have h1 : D = qn * cfR1 st + cfQc st * (cfR0 st % cfR1 st) := by
          calc D = cfQc st * cfR0 st + cfQp st * cfR1 st := hD_eq.symm
            _ = cfQc st * (cfR1 st * (cfR0 st / cfR1 st) + cfR0 st % cfR1 st) +
                  cfQp st * cfR1 st := by rw [hdiv]
            _ = qn * cfR1 st + cfQc st * (cfR0 st % cfR1 st) := by simp only [qn]; ring
        omega
      have hqn_z : (M : ℤ) + 1 ≤ (qn : ℤ) := by exact_mod_cast hqn_gt
      have hqn_r1_z : (qn : ℤ) * (cfR1 st : ℤ) ≤ (D : ℤ) := by exact_mod_cast hqn_r1
      have hvr1 : ((M : ℤ) + 1) * ((v : ℤ) * (cfR1 st : ℤ)) ≤ (M : ℤ) * (D : ℤ) := by
        have hr1_nn : (0 : ℤ) ≤ (cfR1 st : ℤ) := Nat.cast_nonneg _
        have h1 : ((M : ℤ) + 1) * (cfR1 st : ℤ) ≤ (D : ℤ) :=
          le_trans (mul_le_mul_of_nonneg_right hqn_z hr1_nn) hqn_r1_z
        have h2 : (v : ℤ) * (((M : ℤ) + 1) * (cfR1 st : ℤ)) ≤ (M : ℤ) * (D : ℤ) :=
          mul_le_mul hv_z h1 (mul_nonneg (by linarith) hr1_nn) (by linarith)
        linarith
      have hpos_f : (0 : ℤ) < 2 * (M : ℤ) * ((M : ℤ) + 1) :=
        mul_pos (by linarith) (by linarith)
      have hD_pos : (0 : ℤ) < (D : ℤ) := by positivity
      have hbig : (2 * (M : ℤ) * ((M : ℤ) + 1) * (D : ℤ)) *
          |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| <
          (2 * (M : ℤ) * ((M : ℤ) + 1) * (D : ℤ)) * 1 := by
        have hmul_tri := mul_le_mul_of_nonneg_left htri (le_of_lt hpos_f)
        have h1 : 2 * (M : ℤ) * ((M : ℤ) + 1) *
            ((cfQc st : ℤ) * |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)|) <
            ((M : ℤ) + 1) * (D : ℤ) := by
          have := mul_lt_mul_of_pos_left hterm1 hpos_f
          have heq : 2 * (M : ℤ) * ((M : ℤ) + 1) * (M : ℤ) ^ 2 = ((M : ℤ) + 1) * (D : ℤ) := by
            rw [hD_z]; ring
          linarith
        have h2 : 2 * (M : ℤ) * ((M : ℤ) + 1) * ((v : ℤ) * (cfR1 st : ℤ)) ≤
            2 * (M : ℤ) ^ 2 * (D : ℤ) := by
          have := mul_le_mul_of_nonneg_left hvr1 (show (0 : ℤ) ≤ 2 * (M : ℤ) by linarith)
          linarith [show 2 * (M : ℤ) * ((M : ℤ) + 1) * ((v : ℤ) * (cfR1 st : ℤ)) =
              2 * (M : ℤ) * (((M : ℤ) + 1) * ((v : ℤ) * (cfR1 st : ℤ))) by ring,
            show 2 * (M : ℤ) * ((M : ℤ) * (D : ℤ)) = 2 * (M : ℤ) ^ 2 * (D : ℤ) by ring]
        have h3 : ((M : ℤ) + 1) * (D : ℤ) + 2 * (M : ℤ) ^ 2 * (D : ℤ) ≤
            2 * (M : ℤ) * ((M : ℤ) + 1) * (D : ℤ) := by
          have hcoef : ((M : ℤ) + 1 + 2 * (M : ℤ) ^ 2) * (D : ℤ) ≤
              (2 * (M : ℤ) * ((M : ℤ) + 1)) * (D : ℤ) :=
            mul_le_mul_of_nonneg_right (by linarith [show 2 * (M : ℤ) * ((M : ℤ) + 1) =
              2 * (M : ℤ) ^ 2 + 2 * (M : ℤ) by ring]) (le_of_lt hD_pos)
          linarith
        linarith [show (2 * (M : ℤ) * ((M : ℤ) + 1) * (D : ℤ)) *
            |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| =
            2 * (M : ℤ) * ((M : ℤ) + 1) *
              ((D : ℤ) * |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)|) by ring]
      exact lt_of_mul_lt_mul_left hbig (le_of_lt (mul_pos hpos_f hD_pos))
  rw [hq_eq, div_eq_div_iff (by positivity) (by positivity)]
  have hpcv_eq' : (cfPc st : ℤ) * (v : ℤ) = (u : ℤ) * (cfQc st : ℤ) := by linarith
  exact_mod_cast hpcv_eq'
end SearchAndCF
end OMA.Helpers
open BitstringEncoding ComplexityTheory OMA.Helpers
theorem EndpointSearch.search_verified :
  ∀ {α : Type} [BitstringEncoding α] (dec : α × ℚ → Bool) (p : Polynomial ℕ),
    IsPolyTime dec →
    ∃ search : α → ℚ, IsPolyTime search ∧
      ∀ (x : α) (q : ℚ),
        let M : ℕ := 2 ^ p.eval (BitstringEncoding.bitEncode x).length
        0 ≤ q → q ≤ (M : ℚ) → q.den ≤ M →
        (∀ lam : ℚ, 0 ≤ lam → lam ≤ (M : ℚ) → (dec (x, lam) = true ↔ lam ≤ q)) →
        search x = q := by
  intro α _ dec p hdec
  let uB : α → List Bool := fun x => List.replicate (p.eval (bitEncode x).length) false
  let Mfn : α → ℕ := fun x => 2 ^ (uB x).length
  let Dfn : α → ℕ := fun x => 2 ^ (3 * (uB x).length + 1)
  let aInt : α → ℕ := fun x => ((bsIntStep dec)^[(uB x).length] (x, (0, Mfn x / 2))).2.1
  let uFrac : α → List Bool := fun x => uB x ++ uB x ++ uB x ++ [false]
  let aFrac : α → ℕ := fun x => ((bsFracStep dec)^[(uFrac x).length] (x, (aInt x, [false]))).2.1
  let uCF : α → List Bool := fun x => uB x ++ uB x ++ [false, false, false]
  let cfRes : α → CFState := fun x =>
    cfStep^[(uCF x).length] (false, (aFrac x, (Dfn x, (0, (1, (1, (0, Mfn x)))))))
  let search : α → ℚ := fun x =>
    if dec (x, (Mfn x : ℚ)) then (Mfn x : ℚ)
    else ((cfPc (cfRes x) : ℚ) / (cfQc (cfRes x) : ℚ))
  -- 1. Prove `IsPolyTime search` by composing our polytime building blocks.
  have huB : IsPolyTime uB := isPolyTime_polyUnary p
  have hMfn : IsPolyTime Mfn := PolyTimeLib.isPolyTime_comp (f := uB) (g := fun u : List Bool => 2 ^ u.length) huB PolyTimeLib.isPolyTime_pow2Len
  have huFrac : IsPolyTime uFrac :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair
      (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair
        (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair huB huB) PolyTimeLib.isPolyTime_append) huB) PolyTimeLib.isPolyTime_append)
      (PolyTimeLib.isPolyTime_const [false])) PolyTimeLib.isPolyTime_append
  have hDfn : IsPolyTime Dfn := by
    have hEq : Dfn = fun x => 2 ^ (uFrac x).length := by
      funext x; simp only [Dfn, uFrac, List.length_append, List.length_singleton]; congr 1; omega
    rw [hEq]
    exact PolyTimeLib.isPolyTime_comp (f := uFrac) (g := fun u : List Bool => 2 ^ u.length) huFrac PolyTimeLib.isPolyTime_pow2Len
  have huCF : IsPolyTime uCF :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair
      (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair huB huB) PolyTimeLib.isPolyTime_append)
      (PolyTimeLib.isPolyTime_const [false, false, false])) PolyTimeLib.isPolyTime_append
  have hMrat : IsPolyTime (fun x => (Mfn x : ℚ)) := by
    have hcop : IsPolyTime (fun x =>
        (⟨(Mfn x, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair)) :=
      isPolyTime_ofSubtype_out (fun x => (Mfn x, 1)) (PolyTimeLib.isPolyTime_pair hMfn (PolyTimeLib.isPolyTime_const 1))
        (fun x => ⟨one_ne_zero, Nat.coprime_one_right _⟩)
    have hEq : (fun x => (Mfn x : ℚ)) = fun x =>
        ((⟨(Mfn x, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair).val.1 : ℚ) /
        ((⟨(Mfn x, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair).val.2 : ℚ) := by
      funext x; simp
    rw [hEq]
    exact PolyTimeLib.isPolyTime_comp hcop isPolyTime_coprimeToRat
  have hCheckM : IsPolyTime (fun x => dec (x, (Mfn x : ℚ))) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair isPolyTime_id hMrat) hdec
  have haInt : IsPolyTime aInt := by
    have hprep : IsPolyTime (fun x => (uB x, (x, (0, Mfn x / 2)))) :=
      PolyTimeLib.isPolyTime_pair huB (PolyTimeLib.isPolyTime_pair isPolyTime_id
        (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 0) (PolyTimeLib.isPolyTime_comp hMfn isPolyTime_natDiv2)))
    exact PolyTimeLib.isPolyTime_comp
      (f := fun x => (bsIntStep dec)^[(uB x).length] (x, (0, Mfn x / 2)))
      (g := fun s : α × (ℕ × ℕ) => s.2.1)
      (PolyTimeLib.isPolyTime_comp (f := fun x => (uB x, (x, (0, Mfn x / 2))))
        (g := fun p : List Bool × (α × (ℕ × ℕ)) => (bsIntStep dec)^[p.1.length] p.2)
        hprep (isPolyTime_bsIntIter dec hdec))
      (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_fst)
  have haFrac : IsPolyTime aFrac := by
    have hprep : IsPolyTime (fun x => (uFrac x, (x, (aInt x, [false])))) :=
      PolyTimeLib.isPolyTime_pair huFrac (PolyTimeLib.isPolyTime_pair isPolyTime_id
        (PolyTimeLib.isPolyTime_pair haInt (PolyTimeLib.isPolyTime_const [false])))
    exact PolyTimeLib.isPolyTime_comp
      (f := fun x => (bsFracStep dec)^[(uFrac x).length] (x, (aInt x, [false])))
      (g := fun s : α × (ℕ × List Bool) => s.2.1)
      (PolyTimeLib.isPolyTime_comp (f := fun x => (uFrac x, (x, (aInt x, [false]))))
        (g := fun p : List Bool × (α × (ℕ × List Bool)) => (bsFracStep dec)^[p.1.length] p.2)
        hprep (isPolyTime_bsFracIter dec hdec))
      (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_fst)
  have hcfRes : IsPolyTime cfRes := by
    have hinit : IsPolyTime (fun x =>
        (false, (aFrac x, (Dfn x, (0, (1, (1, (0, Mfn x)))))))) :=
      PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const false)
        (PolyTimeLib.isPolyTime_pair haFrac (PolyTimeLib.isPolyTime_pair hDfn (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 0)
          (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 1) (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 1)
            (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 0) hMfn))))))
    exact PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair huCF hinit) isPolyTime_cfIter
  have hcfRat : IsPolyTime (fun x => ((cfPc (cfRes x) : ℚ) / (cfQc (cfRes x) : ℚ))) := by
    have hPc : IsPolyTime (fun x => cfPc (cfRes x)) := PolyTimeLib.isPolyTime_comp (f := cfRes) (g := cfPc) hcfRes isPolyTime_cfPc
    have hQc : IsPolyTime (fun x => cfQc (cfRes x)) := PolyTimeLib.isPolyTime_comp (f := cfRes) (g := cfQc) hcfRes isPolyTime_cfQc
    have hcop_all : ∀ x, cfQc (cfRes x) ≠ 0 ∧ Nat.Coprime (cfPc (cfRes x)) (cfQc (cfRes x)) := by
      intro x
      have hlen : (uCF x).length = 2 * (uB x).length + 3 := by
        simp only [uCF, List.length_append, List.length_cons, List.length_nil]; omega
      have hst_eq : cfRes x = cfStep^[2 * (uB x).length + 3] (cfInit (aFrac x) (uB x).length) := by
        dsimp only [cfRes, cfInit, Dfn, Mfn]; rw [hlen]
      rw [hst_eq]
      obtain ⟨_, hqnz, hcop⟩ := cfStep_halts (aFrac x) (uB x).length
      exact ⟨hqnz, hcop⟩
    have hsub : IsPolyTime (fun x =>
        (⟨(cfPc (cfRes x), cfQc (cfRes x)), hcop_all x⟩ : CoprimePair)) :=
      isPolyTime_ofSubtype_out (fun x => (cfPc (cfRes x), cfQc (cfRes x)))
        (PolyTimeLib.isPolyTime_pair hPc hQc) hcop_all
    exact PolyTimeLib.isPolyTime_comp hsub isPolyTime_coprimeToRat
  have hsearch_pt : IsPolyTime search := PolyTimeLib.isPolyTime_ite hCheckM hMrat hcfRat
  -- 2. Prove correctness on every valid `(x, q)`.
  refine ⟨search, hsearch_pt, fun x q hq0 hqM hqden hor => ?_⟩
  set B : ℕ := p.eval (bitEncode x).length
  have huB_len : (uB x).length = B := List.length_replicate
  have hM_eq : Mfn x = 2 ^ B := by simp only [Mfn, huB_len]
  dsimp only [search]
  by_cases htop : dec (x, (Mfn x : ℚ)) = true
  · rw [if_pos htop, hM_eq]
    have hge : ((2 ^ B : ℕ) : ℚ) ≤ q := by
      rw [hM_eq] at htop
      exact (hor ((2 ^ B : ℕ) : ℚ) (Nat.cast_nonneg _) le_rfl).mp htop
    exact le_antisymm hge hqM
  · rw [if_neg htop]
    have hq_ltM : q < ((2 ^ B : ℕ) : ℚ) := by
      by_contra hnot; push Not at hnot
      have hle_t : dec (x, ((2 ^ B : ℕ) : ℚ)) = true :=
        (hor ((2 ^ B : ℕ) : ℚ) (Nat.cast_nonneg _) le_rfl).mpr hnot
      rw [hM_eq] at htop; exact htop hle_t
    obtain ⟨_, haInt_le, haInt_lo, haInt_hi, _⟩ :=
      bsIntStep_spec dec x q B hq0 hq_ltM hor B le_rfl
    simp only [Nat.sub_self, pow_zero] at haInt_le haInt_lo haInt_hi
    have haInt_eq : aInt x = ((bsIntStep dec)^[B] (x, (0, 2 ^ B / 2))).2.1 := by
      simp only [aInt, huB_len, hM_eq]
    have haInt_lt : aInt x < 2 ^ B := by rw [haInt_eq]; omega
    have huFrac_len : (uFrac x).length = 3 * B + 1 := by
      simp only [uFrac, List.length_append, List.length_singleton, huB_len]; omega
    obtain ⟨_, _, _, hFrac_lo, hFrac_hi⟩ :=
      bsFracStep_spec dec x q B (aInt x) haInt_lt (by rw [haInt_eq]; exact haInt_lo)
        (by rw [haInt_eq]; exact haInt_hi) hor (3 * B + 1)
    have haFrac_eq : aFrac x = ((bsFracStep dec)^[3 * B + 1] (x, (aInt x, [false]))).2.1 := by
      simp only [aFrac, huFrac_len]
    rw [← haFrac_eq] at hFrac_lo hFrac_hi
    have huCF_len : (uCF x).length = 2 * B + 3 := by
      simp only [uCF, List.length_append, List.length_cons, List.length_nil, huB_len]; omega
    have hcf_eq : cfRes x = cfStep^[2 * B + 3] (cfInit (aFrac x) B) := by
      dsimp only [cfRes, cfInit, Dfn, Mfn]; rw [huCF_len, huB_len]
    rw [hcf_eq]
    exact cfStep_recovers (aFrac x) B q hq0 hqden hFrac_lo hFrac_hi
end



-- EndpointSearch
section
namespace EndpointSearch
open Arxiv.«2610.08796» ComplexityTheory BitstringEncoding CoverageProjection
open PolyTimeLib PolyTimeRatLib KintaliPolyExt
/-- The two yes/no cuts are both closed. Each adds only a one-coordinate inequality. -/
def CutDecisions : Prop :=
  ∃ D : Query × ℚ → Bool × Bool, IsPolyTime D ∧
    ∀ (g : GameInput) (m : Mask), g.Valid → (∃ x, Cell g m x) →
      ∀ (j : Fin g.numTargets) (q : ℚ), 0 ≤ q →
        ((D (((g,m),j.val),q)).1 = true ↔ ∃ x, Cell g m x ∧ q ≤ 1-x j) ∧
        ((D (((g,m),j.val),q)).2 = true ↔ ∃ x, Cell g m x ∧ q ≤ x j)
private theorem cut_characterization (g : GameInput) (m : Mask) (j : Fin g.numTargets)
    (hc : ∃ x, Cell g m x) (q : ℚ) :
    let e := endpoints ((g,m),j.val)
    ((∃ x, Cell g m x ∧ q ≤ 1-x j) ↔ q ≤ 1-e.1) ∧
    ((∃ x, Cell g m x ∧ q ≤ x j) ↔ q ≤ e.2) ∧
    0 ≤ e.1 ∧ e.1 ≤ 1 ∧ 0 ≤ e.2 ∧ e.2 ≤ 1 := by
  let e := endpoints ((g,m),j.val)
  have s := interval_spec g m j hc
  obtain ⟨x,hx⟩ := hc
  have w := (s _).mp ⟨x,hx,rfl⟩
  have o := w.1.trans w.2
  obtain ⟨a,ha,al⟩ := (s e.1).mpr ⟨le_rfl,o⟩
  obtain ⟨b,hb,bu⟩ := (s e.2).mpr ⟨o,le_rfl⟩
  refine ⟨⟨?_,fun h => ⟨a,ha,al ▸ h⟩⟩,⟨?_,fun h => ⟨b,hb,bu ▸ h⟩⟩,
    al ▸ (ha.1 j).1.1,al ▸ (ha.1 j).1.2,bu ▸ (hb.1 j).1.1,bu ▸ (hb.1 j).1.2⟩
  · rintro ⟨y,hy,hq⟩
    exact hq.trans (sub_le_sub_left ((s _).mp ⟨y,hy,rfl⟩).1 1)
  · rintro ⟨y,hy,hq⟩
    exact hq.trans ((s _).mp ⟨y,hy,rfl⟩).2
private noncomputable def precision : Polynomial ℕ := 5 * (Polynomial.X+1)^2
private theorem len_left {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode a).length ≤ (bitEncode (a,b)).length := by
  change _ ≤ (delimit (bitEncode a) ++ bitEncode b).length
  rw [List.length_append,length_delimit]; omega
private theorem bound_query (g : GameInput) (m : Mask) (j : ℕ) :
    2^(5*(EndpointBounds.lengthG g+1)^2) ≤ 2^precision.eval (bitEncode ((g,m),j)).length := by
  have h := (len_left g m).trans (len_left (g,m) j)
  simp only [precision,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _))
theorem board_of_decisions (decisions : CutDecisions) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H1_R1.H2 := by
  obtain ⟨D,hD,hS⟩ := decisions
  obtain ⟨low,hL,lspec⟩ := search_verified (fun x => (D x).1) precision (isPolyTime_comp hD isPolyTime_fst)
  obtain ⟨high,hH,hspec⟩ := search_verified (fun x => (D x).2) precision (isPolyTime_comp hD isPolyTime_snd)
  have lowCost := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (1:ℚ)) hL) isPolyTime_subRat
  refine projection_obligation.mpr ⟨fun x => (1 - low x, high x),
    isPolyTime_pair lowCost hH,?_⟩
  intro g m hg hc j
  let x : Query := ((g,m),j.val)
  let e := endpoints x
  let M := 2^precision.eval (bitEncode x).length
  obtain ⟨_,_,hlo,hlo',hhi,hhi'⟩ := cut_characterization g m j hc 0
  have hm : (1:ℚ) ≤ (M:ℚ) := by exact_mod_cast (Nat.one_le_two_pow (n := precision.eval (bitEncode x).length))
  obtain ⟨a,b⟩ := EndpointBounds.endpoint_precision g hg m j hc
  have l : low x = 1-e.1 := by
    apply lspec
    · exact sub_nonneg.mpr hlo'
    · exact (sub_le_self _ hlo).trans hm
    · simpa only [Rat.ofNat_sub_den] using a.trans (bound_query g m j.val)
    · intro q hq _
      exact ((hS g m hg hc j q hq).1).trans (cut_characterization g m j hc q).1
  have u : high x = e.2 := by
    apply hspec
    · exact hhi
    · exact hhi'.trans hm
    · exact b.trans (bound_query g m j.val)
    · intro q hq _
      exact ((hS g m hg hc j q hq).2).trans (cut_characterization g m j hc q).2.1
  change (1-low x,high x) = e
  rw [l,u,sub_sub_cancel]
end EndpointSearch
end

-- SparseCuts
section
namespace SparseCuts
open Arxiv.«2610.08796» ComplexityTheory CoverageProjection EndpointSearch
open PolyTimeLib PolyTimeRatLib KintaliPolyExt
abbrev Row := (ℕ × ℚ) × (ℕ × ℚ) × ℚ
abbrev Input := Query × ℚ
def Holds (x : ℕ → ℚ) (r : Row) := r.1.2*x r.1.1 - r.2.1.2*x r.2.1.1 ≤ r.2.2
def Feasible (rows : List Row) := ∃ x, ∀ r ∈ rows, Holds x r
def Monotone (rows : List Row) := ∀ r ∈ rows, 0 ≤ r.1.2 ∧ 0 ≤ r.2.1.2
def upper (j : ℕ) (b : ℚ) : Row := ((j,1),(j,0),b)
def lower (j : ℕ) (b : ℚ) : Row := ((j,0),(j,1),-b)
def pay (g : GameInput) (i j : ℕ) : PayoffPair :=
  ((g.2.2[i]?.getD (0,[])).2[j]?).getD (0,0)
def tie (g : GameInput) (i j k : ℕ) : Row :=
  let a := pay g i j
  let b := pay g i k
  ((j,a.1-a.2),(k,b.1-b.2),a.1-b.1)
def rows (up : Bool) (p : Input) : List Row :=
  let g := p.1.1.1
  let m := p.1.1.2
  let ts := List.range g.numTargets
  let cut := if up then lower p.1.2 p.2 else upper p.1.2 (1-p.2)
  [cut] ++ ts.map (fun j => lower j (if m.1.2[j]?.getD false then 0 else 1)) ++
    ts.map (fun j => upper j (if m.1.1[j]?.getD false then 1 else 0)) ++
    (List.range g.numTypes).flatMap fun i => ts.flatMap fun j =>
      if mark m i j then ts.map (fun k => tie g i j k) else []
@[simp] private theorem lower_iff (v : ℕ → ℚ) (j : ℕ) (b : ℚ) : Holds v (lower j b) ↔ b ≤ v j := by
  simp [Holds,lower]
@[simp] private theorem upper_iff (v : ℕ → ℚ) (j : ℕ) (b : ℚ) : Holds v (upper j b) ↔ v j ≤ b := by
  simp [Holds,upper]
private theorem pay_fin (g : GameInput) (i : Fin g.numTypes) (j : Fin g.numTargets) :
    pay g i.val j.val = g.attackerPayoff i j := by
  simp only [pay,GameInput.attackerPayoff,GameInput.attackerPayoffs,
    List.getElem?_eq_getElem (show i.val < g.2.2.length from i.isLt),Option.getD_some]
  rfl
private theorem tie_iff (g : GameInput) (i : Fin g.numTypes) (j k : Fin g.numTargets) (v : ℕ → ℚ) :
    Holds v (tie g i.val j.val k.val) ↔ util g (fun t => v t.val) i k ≤ util g (fun t => v t.val) i j := by
  simp only [Holds,tie,pay_fin,util]
  constructor <;> intro h <;> linarith only [h]
private theorem holds_all (g : GameInput) (m : Mask) (j : Fin g.numTargets) (q : ℚ)
    (up : Bool) (v : ℕ → ℚ) :
    (∀ r ∈ rows up (((g,m),j.val),q), Holds v r) ↔
      Cell g m (fun t => v t.val) ∧ (if up then q ≤ v j.val else q ≤ 1-v j.val) := by
  simp only [rows,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true,List.forall_mem_map,List.mem_range,List.forall_mem_flatMap]
  constructor
  · rintro ⟨⟨⟨cut,ls⟩,us⟩,ts⟩
    refine ⟨⟨fun t => ?_,fun i a b hm => ?_⟩,?_⟩
    · have l := (lower_iff ..).mp (ls t.val t.isLt)
      have u := (upper_iff ..).mp (us t.val t.isLt)
      cases hl : m.1.2[t.val]?.getD false <;> cases hu : m.1.1[t.val]?.getD false <;>
        simp [hl,hu] at * <;> grind
    · have h := ts i.val i.isLt a.val a.isLt
      rw [hm] at h
      simp only [if_true,List.forall_mem_map,List.mem_range] at h
      exact (tie_iff g i a b v).mp (h b.val b.isLt)
    · cases up <;> simp_all
      linarith
  · rintro ⟨⟨box,ties⟩,cut⟩
    refine ⟨⟨⟨?_,fun t ht => ?_⟩,fun t ht => ?_⟩,fun i hi a ha => ?_⟩
    · cases up <;> simp_all
      linarith
    · have h := box ⟨t,ht⟩
      cases h' : m.1.2[t]?.getD false <;> simp [h'] at * <;> grind
    · have h := box ⟨t,ht⟩
      cases h' : m.1.1[t]?.getD false <;> simp [h'] at * <;> grind
    · cases hm : mark m i a
      · simp
      · simp only [if_true,List.forall_mem_map,List.mem_range]
        intro b hb
        exact (tie_iff g ⟨i,hi⟩ ⟨a,ha⟩ ⟨b,hb⟩ v).mpr (ties _ _ _ hm)
theorem compile_correct (g : GameInput) (m : Mask) (j : Fin g.numTargets) (q : ℚ) (up : Bool) :
    Feasible (rows up (((g,m),j.val),q)) ↔
      ∃ x, Cell g m x ∧ (if up then q ≤ x j else q ≤ 1-x j) := by
  constructor
  · rintro ⟨v,hv⟩; exact ⟨fun t => v t.val,(holds_all g m j q up v).mp hv⟩
  · rintro ⟨x,hx,hq⟩
    let v (t : ℕ) := if h : t < g.numTargets then x ⟨t,h⟩ else 0
    have eqn : (fun t : Fin g.numTargets => v t.val) = x := by funext t; simp [v,t.isLt]
    refine ⟨v,(holds_all g m j q up v).mpr ⟨eqn ▸ hx,?_⟩⟩
    simpa [v,j.isLt] using hq
theorem compile_monotone (g : GameInput) (hg : g.Valid) (m : Mask) (j : ℕ) (q : ℚ) (up : Bool) :
    Monotone (rows up (((g,m),j),q)) := by
  simp only [Monotone,rows,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true,List.forall_mem_map,List.mem_range,List.forall_mem_flatMap]
  refine ⟨⟨⟨?_,fun _ _ => by simp [lower]⟩,fun _ _ => by simp [upper]⟩,fun i hi a ha => ?_⟩
  · cases up <;> simp [lower,upper]
  · cases hm : mark m i a
    · simp
    · simp only [if_true,List.forall_mem_map,List.mem_range]
      intro b hb
      have slope (t : ℕ) (ht : t < g.numTargets) : (pay g i t).2 ≤ (pay g i t).1 := by
        have e := pay_fin g ⟨i,hi⟩ ⟨t,ht⟩
        change pay g i t = _ at e
        rw [e]; exact (hg.2.2.2.2 _).2.2 _
      exact ⟨sub_nonneg.mpr (slope a ha),sub_nonneg.mpr (slope b hb)⟩
end SparseCuts
end

-- SparseMachine
section
namespace SparseCuts
open Arxiv.«2610.08796» ComplexityTheory CoverageProjection EndpointSearch
open PolyTimeLib PolyTimeRatLib KintaliPolyExt BitstringEncoding
variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
theorem fstP {f : A → B × C} (h : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp h isPolyTime_fst
theorem sndP {f : A → B × C} (h : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp h isPolyTime_snd
theorem getP (d : B) {f : A → List B} {j : A → ℕ} (hf : IsPolyTime f) (hj : IsPolyTime j) :
    IsPolyTime (fun x => (f x)[j x]?.getD d) := isPolyTime_comp (isPolyTime_pair hf hj) (isPolyTime_listGetD d)
theorem subP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => f x-h x) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_subRat
private theorem plusList {f h : A → List B} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => f x ++ h x) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_append
private theorem lowerP {j : A → ℕ} {v : A → ℚ} (hj : IsPolyTime j) (hv : IsPolyTime v) :
    IsPolyTime (fun x => lower (j x) (v x)) :=
  isPolyTime_pair (isPolyTime_pair hj (isPolyTime_const (0:ℚ)))
    (isPolyTime_pair (isPolyTime_pair hj (isPolyTime_const (1:ℚ))) (isPolyTime_comp hv isPolyTime_negRat))
private theorem upperP {j : A → ℕ} {v : A → ℚ} (hj : IsPolyTime j) (hv : IsPolyTime v) :
    IsPolyTime (fun x => upper (j x) (v x)) :=
  isPolyTime_pair (isPolyTime_pair hj (isPolyTime_const (1:ℚ)))
    (isPolyTime_pair (isPolyTime_pair hj (isPolyTime_const (0:ℚ))) hv)
private theorem payP {g : A → GameInput} {i j : A → ℕ}
    (hg : IsPolyTime g) (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime (fun x => pay (g x) (i x) (j x)) :=
  getP (0,0) (sndP (getP (0,[]) (sndP (sndP hg)) hi)) hj
private theorem tieP {g : A → GameInput} {i j k : A → ℕ}
    (hg : IsPolyTime g) (hi : IsPolyTime i) (hj : IsPolyTime j) (hk : IsPolyTime k) :
    IsPolyTime (fun x => tie (g x) (i x) (j x) (k x)) := by
  have a := payP hg hi hj
  have b := payP hg hi hk
  exact isPolyTime_pair (isPolyTime_pair hj (subP (fstP a) (sndP a)))
    (isPolyTime_pair (isPolyTime_pair hk (subP (fstP b) (sndP b))) (subP (fstP a) (fstP b)))
theorem targetsP {g : A → GameInput} (h : IsPolyTime g) :
    IsPolyTime (fun x => List.range (g x).numTargets) :=
  isPolyTime_comp (g := fun xs : List PayoffPair => List.range xs.length) (fstP (sndP h)) isPolyTime_listIndices
private theorem typesP {g : A → GameInput} (h : IsPolyTime g) :
    IsPolyTime (fun x => List.range (g x).numTypes) :=
  isPolyTime_comp (g := fun xs : List (ℚ × List PayoffPair) => List.range xs.length) (sndP (sndP h)) isPolyTime_listIndices
theorem compile_cost (up : Bool) : IsPolyTime (rows up) := by
  let g (p : Input) := p.1.1.1
  let m (p : Input) := p.1.1.2
  have hg : IsPolyTime g := fstP (fstP isPolyTime_fst)
  have hm : IsPolyTime m := sndP (fstP isPolyTime_fst)
  have cut : IsPolyTime (fun p : Input => if up then lower p.1.2 p.2 else upper p.1.2 (1-p.2)) := by
    cases up
    · exact upperP (sndP isPolyTime_fst) (subP (isPolyTime_const (1:ℚ)) isPolyTime_snd)
    · exact lowerP (sndP isPolyTime_fst) isPolyTime_snd
  have ls := isPolyTime_mapCtx (targetsP hg) (lowerP isPolyTime_snd
    (isPolyTime_ite (getP false (sndP (fstP (isPolyTime_comp isPolyTime_fst hm))) isPolyTime_snd)
      (isPolyTime_const (0:ℚ)) (isPolyTime_const (1:ℚ))))
  have us := isPolyTime_mapCtx (targetsP hg) (upperP isPolyTime_snd
    (isPolyTime_ite (getP false (fstP (fstP (isPolyTime_comp isPolyTime_fst hm))) isPolyTime_snd)
      (isPolyTime_const (1:ℚ)) (isPolyTime_const (0:ℚ))))
  have gi : IsPolyTime (fun p : Input × ℕ => g p.1) := isPolyTime_comp isPolyTime_fst hg
  have gij : IsPolyTime (fun p : (Input × ℕ) × ℕ => g p.1.1) := isPolyTime_comp (fstP isPolyTime_fst) hg
  have mij : IsPolyTime (fun p : (Input × ℕ) × ℕ => m p.1.1) :=
    isPolyTime_comp (fstP isPolyTime_fst) hm
  have marked := getP false (getP [] (sndP mij) (sndP isPolyTime_fst)) isPolyTime_snd
  have costK := isPolyTime_mapCtx (targetsP gij) (tieP (isPolyTime_comp isPolyTime_fst gij)
    (sndP (fstP isPolyTime_fst)) (sndP isPolyTime_fst) isPolyTime_snd)
  have costJ := isPolyTime_flatMapCtx (targetsP gi) (isPolyTime_ite marked costK (isPolyTime_const ([] : List Row)))
  exact plusList (plusList (plusList (isPolyTime_comp cut isPolyTime_singleton) ls) us)
    (isPolyTime_flatMapCtx (typesP hg) costJ)
end SparseCuts
end

-- SparseElimination
section
namespace SparseElimination
open SparseCuts
abbrev Val := ℕ → ℚ
def Sat (rs : List Row) (x : Val) := ∀ r ∈ rs, Holds x r
def lhs (r : Row) (x : Val) := r.1.2*x r.1.1-r.2.1.2*x r.2.1.1
def wt (j : ℕ) (r : Row) := (if r.1.1=j then r.1.2 else 0)-(if r.2.1.1=j then r.2.1.2 else 0)
def drop (j : ℕ) (r : Row) : Row :=
  ((r.1.1,if r.1.1=j then 0 else r.1.2),(r.2.1.1,if r.2.1.1=j then 0 else r.2.1.2),r.2.2)
def put (x : Val) (j : ℕ) (v : ℚ) (i : ℕ) := if i=j then v else x i
theorem split_lhs (r : Row) (x : Val) (j : ℕ) (v : ℚ) :
    lhs r (put x j v) = wt j r*v + lhs (drop j r) x := by
  by_cases a : r.1.1=j <;> by_cases b : r.2.1.1=j <;> simp [wt,lhs,put,drop,a,b] <;> ring
def bound (j : ℕ) (r : Row) (x : Val) := (r.2.2 - lhs (drop j r) x)/wt j r
private theorem upper_iff (x : Val) (j : ℕ) (r : Row) (v : ℚ) (h : 0 < wt j r) :
    Holds (put x j v) r ↔ v ≤ bound j r x := by
  change lhs r _ ≤ _ ↔ _
  rw [split_lhs,bound,le_div_iff₀ h,mul_comm v]; constructor <;> intro hh <;> linarith
private theorem lower_iff (x : Val) (j : ℕ) (r : Row) (v : ℚ) (h : wt j r < 0) :
    Holds (put x j v) r ↔ bound j r x ≤ v := by
  change lhs r _ ≤ _ ↔ _
  rw [split_lhs,bound,div_le_iff_of_neg h,mul_comm v]; constructor <;> intro hh <;> linarith
private theorem neutral_iff (x : Val) (j : ℕ) (r : Row) (v : ℚ) (h : wt j r = 0) :
    Holds (put x j v) r ↔ Holds x (drop j r) := by
  change lhs r _ ≤ _ ↔ lhs _ x ≤ _
  rw [split_lhs,h,zero_mul,zero_add]; rfl
/-- Combine a negative pivot row l and a positive pivot row h by positive scaling. -/
def join (j : ℕ) (l h : Row) : Row :=
  (((drop j l).1.1, wt j h*(drop j l).1.2),
   ((drop j h).2.1.1, -wt j l*(drop j h).2.1.2),
   wt j h*l.2.2 - wt j l*h.2.2)
theorem join_spec (x : Val) (j : ℕ) (l h : Row)
    (lp : 0 ≤ l.1.2) (hn : 0 ≤ h.2.1.2) (wl : wt j l < 0) (wh : 0 < wt j h) :
    Holds x (join j l h) ↔ bound j l x ≤ bound j h x := by
  have lzero : (drop j l).2.1.2=0 := by
    by_cases a : l.1.1=j <;> by_cases b : l.2.1.1=j <;> simp [wt,a,b,drop] at *
    linarith
  have hzero : (drop j h).1.2=0 := by
    by_cases a : h.1.1=j <;> by_cases b : h.2.1.1=j <;> simp [wt,a,b,drop] at *
    linarith
  rw [bound,bound,div_le_iff_of_neg wl,div_mul_eq_mul_div,div_le_iff₀ wh]
  simp only [Holds,join,lhs,lzero,hzero,zero_mul,zero_sub,sub_zero]
  constructor <;> intro z <;> linarith only [z]
def lows (j : ℕ) (rs : List Row) := rs.filter (fun r => wt j r < 0)
def highs (j : ℕ) (rs : List Row) := rs.filter (fun r => 0 < wt j r)
def fixed (j : ℕ) (rs : List Row) := (rs.filter (fun r => wt j r = 0)).map (drop j)
def step (j : ℕ) (rs : List Row) :=
  fixed j rs ++ (lows j rs).flatMap fun l => (highs j rs).map (join j l)
/-- Lower and upper finite lists may independently be empty. -/
private theorem separator (ls us : List ℚ) (h : ∀ l ∈ ls, ∀ u ∈ us, l ≤ u) :
    ∃ v, (∀ l ∈ ls, l ≤ v) ∧ ∀ u ∈ us, v ≤ u := by
  classical
  by_cases hl : ls.toFinset.Nonempty
  · obtain ⟨l,hm,hh⟩ := ls.toFinset.exists_max_image id hl
    exact ⟨l,fun a ha => hh a (List.mem_toFinset.mpr ha),h l (List.mem_toFinset.mp hm)⟩
  · by_cases hu : us.toFinset.Nonempty
    · obtain ⟨u,_,hh⟩ := us.toFinset.exists_min_image id hu
      exact ⟨u,fun a ha => (hl ⟨a,List.mem_toFinset.mpr ha⟩).elim,fun a ha => hh a (List.mem_toFinset.mpr ha)⟩
    · exact ⟨0,fun a ha => (hl ⟨a,List.mem_toFinset.mpr ha⟩).elim,fun a ha => (hu ⟨a,List.mem_toFinset.mpr ha⟩).elim⟩
theorem project_iff (rs : List Row) (hm : Monotone rs) (x : Val) (j : ℕ) :
    Sat (step j rs) x ↔ ∃ v : ℚ, Sat rs (put x j v) := by
  have spec (r : Row) (hr : r ∈ rs) (s : Row) (hs : s ∈ rs) := join_spec x j r s (hm r hr).1 (hm s hs).2
  simp only [Sat,step,fixed,lows,highs,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,
    List.forall_mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨neutral,pairs⟩
    have pair (l) (hl : l ∈ lows j rs) (u) (hu : u ∈ highs j rs) :
        bound j l x ≤ bound j u x := by
      obtain ⟨hl',wl⟩ := List.mem_filter.mp hl
      obtain ⟨hu',wu⟩ := List.mem_filter.mp hu
      exact (spec l hl' u hu' (of_decide_eq_true wl) (of_decide_eq_true wu)).mp
        (pairs l hl' (of_decide_eq_true wl) u hu' (of_decide_eq_true wu))
    obtain ⟨v,vl,vu⟩ := separator ((lows j rs).map fun r => bound j r x) ((highs j rs).map fun r => bound j r x)
      (by simpa only [List.forall_mem_map] using pair)
    refine ⟨v,fun r hr => ?_⟩
    rcases lt_trichotomy (wt j r) 0 with hn|hz|hp
    · exact (lower_iff x j r v hn).mpr (vl _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hn⟩,rfl⟩))
    · exact (neutral_iff x j r v hz).mpr (neutral r hr hz)
    · exact (upper_iff x j r v hp).mpr (vu _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hp⟩,rfl⟩))
  · rintro ⟨v,hv⟩
    exact ⟨fun r hr hz => (neutral_iff x j r v hz).mp (hv r hr),
      fun l hl wl u hu wu => (spec l hl u hu wl wu).mpr
        (((lower_iff x j l v wl).mp (hv l hl)).trans ((upper_iff x j u v wu).mp (hv u hu)))⟩
theorem step_monotone (rs : List Row) (hm : Monotone rs) (j : ℕ) : Monotone (step j rs) := by
  have hd (r) (hr : r ∈ rs) : 0 ≤ (drop j r).1.2 ∧ 0 ≤ (drop j r).2.1.2 := by
    obtain ⟨ha,hb⟩ := hm r hr
    by_cases a : r.1.1=j <;> by_cases b : r.2.1.1=j <;> simp [drop,a,b,ha,hb]
  simp only [SparseCuts.Monotone,step,fixed,lows,highs,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    List.forall_mem_filter,decide_eq_true_eq]
  exact ⟨fun r hr _ => hd r hr,fun l hl wl h hh wh =>
    ⟨mul_nonneg wh.le (hd l hl).1,mul_nonneg (neg_nonneg.mpr wl.le) (hd h hh).2⟩⟩
end SparseElimination
end

-- SparseSolver
section
namespace SparseElimination
open SparseCuts
def Supported (ids : List ℕ) (rs : List Row) :=
  ∀ r ∈ rs, (r.1.2 ≠ 0 → r.1.1 ∈ ids) ∧ (r.2.1.2 ≠ 0 → r.2.1.1 ∈ ids)
private theorem drop_supported (ids : List ℕ) (j : ℕ) (r : Row)
    (h : (r.1.2 ≠ 0 → r.1.1 ∈ j::ids) ∧ (r.2.1.2 ≠ 0 → r.2.1.1 ∈ j::ids)) :
    ((drop j r).1.2 ≠ 0 → r.1.1 ∈ ids) ∧ ((drop j r).2.1.2 ≠ 0 → r.2.1.1 ∈ ids) := by
  constructor
  · intro hn
    by_cases he : r.1.1=j
    · simp [drop,he] at hn
    · exact (List.mem_cons.mp (h.1 (by simpa [drop,he] using hn))).resolve_left he
  · intro hn
    by_cases he : r.2.1.1=j
    · simp [drop,he] at hn
    · exact (List.mem_cons.mp (h.2 (by simpa [drop,he] using hn))).resolve_left he
theorem step_supported (ids : List ℕ) (rs : List Row) (j : ℕ) (hs : Supported (j::ids) rs) :
    Supported ids (step j rs) := by
  intro r hr
  rcases List.mem_append.mp hr with hf|hp
  · obtain ⟨s,hmem,rfl⟩ := List.mem_map.mp hf
    exact drop_supported ids j s (hs s (List.mem_filter.mp hmem).1)
  · obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    have l' := drop_supported ids j l (hs l (List.mem_filter.mp hl).1)
    have u' := drop_supported ids j u (hs u (List.mem_filter.mp hu).1)
    exact ⟨fun hn => l'.1 (right_ne_zero_of_mul hn),fun hn => u'.2 (right_ne_zero_of_mul hn)⟩
theorem step_feasible (rs : List Row) (j : ℕ) (hm : Monotone rs) :
    Feasible (step j rs) ↔ Feasible rs := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨v,hv⟩ := (project_iff rs hm x j).mp hx
    exact ⟨_,hv⟩
  · rintro ⟨x,hx⟩
    refine ⟨x,(project_iff rs hm x j).mpr ⟨x j,?_⟩⟩
    have e : put x j (x j) = x := by funext t; by_cases h : t=j <;> simp [put,h]
    simpa only [e,Sat] using hx
def project : List ℕ → List Row → List Row
  | [], rs => rs
  | j::ids, rs => project ids (step j rs)
theorem project_correct (ids : List ℕ) (rs : List Row) (hm : Monotone rs) (hs : Supported ids rs) :
    Supported [] (project ids rs) ∧ (Feasible (project ids rs) ↔ Feasible rs) := by
  induction ids generalizing rs with
  | nil => exact ⟨hs,Iff.rfl⟩
  | cons j ids ih =>
    obtain ⟨s,f⟩ := ih _ (step_monotone rs hm j) (step_supported ids rs j hs)
    exact ⟨s,f.trans (step_feasible rs j hm)⟩
def labels (rs : List Row) := rs.flatMap (fun r => [r.1.1,r.2.1.1])
def solve (rs : List Row) : Bool := (project (labels rs) rs).all (fun r => decide (0 ≤ r.2.2))
theorem solve_correct (rs : List Row) (hm : Monotone rs) : solve rs = true ↔ Feasible rs := by
  have support : Supported (labels rs) rs := by
    intro r hr
    exact ⟨fun _ => List.mem_flatMap.mpr ⟨r,hr,by simp⟩,fun _ => List.mem_flatMap.mpr ⟨r,hr,by simp⟩⟩
  obtain ⟨s,f⟩ := project_correct (labels rs) rs hm support
  rw [← f]
  simp only [solve,List.all_eq_true,decide_eq_true_eq]
  have zero (r) (hr : r ∈ project (labels rs) rs) : r.1.2=0 ∧ r.2.1.2=0 := by simpa using s r hr
  constructor
  · intro h; exact ⟨fun _ => 0,fun r hr => by simpa [Holds] using h r hr⟩
  · rintro ⟨x,hx⟩ r hr
    simpa only [Holds,(zero r hr).1,(zero r hr).2,zero_mul,sub_zero] using hx r hr
end SparseElimination
end

-- RangeDecision
section
namespace RangeDecision
open SparseCuts SparseElimination CoverageProjection EndpointSearch ComplexityTheory
open PolyTimeLib PolyTimeRatLib KintaliPolyExt
abbrev Input := (List Row × ℕ) × ℚ
def reference (p : Input) : Bool × Bool :=
  (solve (upper p.1.2 p.2 :: p.1.1),solve (lower p.1.2 p.2 :: p.1.1))
theorem reference_spec (rs : List Row) (j : ℕ) (q : ℚ) (hm : SparseCuts.Monotone rs) :
    ((reference ((rs,j),q)).1=true ↔ ∃ x, Sat rs x ∧ x j ≤ q) ∧
    ((reference ((rs,j),q)).2=true ↔ ∃ x, Sat rs x ∧ q ≤ x j) := by
  have hu : SparseCuts.Monotone (upper j q::rs) := (List.forall_mem_cons).mpr ⟨⟨zero_le_one,le_rfl⟩,hm⟩
  have hl : SparseCuts.Monotone (lower j q::rs) := (List.forall_mem_cons).mpr ⟨⟨le_rfl,zero_le_one⟩,hm⟩
  simp only [reference,solve_correct _ hu,solve_correct _ hl,Feasible,List.forall_mem_cons]
  constructor <;> apply exists_congr <;> intro x <;> simp [Sat,Holds,upper,lower,and_comm]
/-- No promise is made about answers on infeasible systems. -/
def Classification : Prop := ∃ f : Input → Bool × Bool, IsPolyTime f ∧
  ∀ rs j q, SparseCuts.Monotone rs → Feasible rs → f ((rs,j),q) = reference ((rs,j),q)
private def base (b : Bool) (p : CoverageProjection.Query) := SparseCuts.rows b (p,0)
/-- Replacing a zero cut by a tighter cut makes the old head redundant. -/
private theorem tighten (b : Bool) (p : CoverageProjection.Query) (q : ℚ) (hq : 0 ≤ q) :
    Feasible ((if b then lower p.2 q else upper p.2 (1-q)) :: base b p) ↔
      Feasible (SparseCuts.rows b (p,q)) := by
  let r (a : ℚ) := if b then lower p.2 a else upper p.2 (1-a)
  let tail := (base b p).tail
  change Feasible (r q :: r 0 :: tail) ↔ Feasible (r q :: tail)
  have relax (x : Val) (hx : Holds x (r q)) : Holds x (r 0) := by
    cases b <;> simp [r,Holds,lower,upper] at hx ⊢ <;> linarith
  simp only [Feasible,List.forall_mem_cons]
  apply exists_congr
  intro x
  exact ⟨fun ⟨h,_,hs⟩ => ⟨h,hs⟩,fun ⟨h,hs⟩ => ⟨h,relax x h,hs⟩⟩
theorem cuts_of_classifier (h : Classification) : CutDecisions := by
  obtain ⟨f,hf,spec⟩ := h
  have baseCost (b : Bool) := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := CoverageProjection.Query)) (isPolyTime_const (0:ℚ)))
    (SparseCuts.compile_cost b)
  have ctx (b : Bool) := isPolyTime_pair (isPolyTime_comp (isPolyTime_fst (β := ℚ)) (baseCost b))
    (sndP (isPolyTime_fst (α := CoverageProjection.Query) (β := ℚ)))
  have flip := subP (isPolyTime_const (1:ℚ)) (isPolyTime_snd (α := CoverageProjection.Query) (β := ℚ))
  let key (b : Bool) (p : SparseCuts.Input) := (base b p.1,p.1.2)
  refine ⟨fun p => ((f (key false p,1-p.2)).1,(f (key true p,p.2)).2),
    isPolyTime_pair (fstP (isPolyTime_comp (isPolyTime_pair (ctx false) flip) hf))
      (sndP (isPolyTime_comp (isPolyTime_pair (ctx true) isPolyTime_snd) hf)),?_⟩
  intro g m hg hc j q hq
  let p : CoverageProjection.Query := ((g,m),j.val)
  have hm (b : Bool) : SparseCuts.Monotone (base b p) := compile_monotone g hg m _ 0 b
  have hn (b : Bool) : Feasible (base b p) := by
    obtain ⟨x,hx⟩ := hc
    apply (compile_correct g m j 0 b).mpr
    refine ⟨x,hx,?_⟩
    cases b
    · exact sub_nonneg.mpr (hx.1 j).1.2
    · exact (hx.1 j).1.1
  change ((f ((base false p,j.val),1-q)).1=true ↔ _) ∧ ((f ((base true p,j.val),q)).2=true ↔ _)
  rw [spec _ _ _ (hm false) (hn false),spec _ _ _ (hm true) (hn true)]
  have upperM : SparseCuts.Monotone (upper j.val (1-q)::base false p) :=
    List.forall_mem_cons.mpr ⟨⟨zero_le_one,le_rfl⟩,hm false⟩
  have lowerM : SparseCuts.Monotone (lower j.val q::base true p) :=
    List.forall_mem_cons.mpr ⟨⟨le_rfl,zero_le_one⟩,hm true⟩
  exact ⟨(solve_correct _ upperM).trans ((tighten false p q hq).trans (compile_correct g m j q false)),
    (solve_correct _ lowerM).trans ((tighten true p q hq).trans (compile_correct g m j q true))⟩
theorem board_of_classifier (h : Classification) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H1_R1.H2 :=
  board_of_decisions (cuts_of_classifier h)
end RangeDecision
end

-- PinWalk
section
namespace PinWalk
abbrev Edge := ℕ × ℕ × ℚ × ℚ
def Edge.src (e : Edge) := e.1
def Edge.dst (e : Edge) := e.2.1
def Edge.gain (e : Edge) := e.2.2.1
def Edge.offset (e : Edge) := e.2.2.2
def Edge.eval (e : Edge) (q : ℚ) := e.gain*q+e.offset
abbrev Graph := List Edge
def Positive (g : Graph) := ∀ e ∈ g, 0 < e.gain
def Fits (g : Graph) (x : ℕ → ℚ) := ∀ e ∈ g, e.eval (x e.src) ≤ x e.dst
inductive Walk (g : Graph) : ℕ → ℕ → Type
  | nil (s) : Walk g s s
  | cons (e : Edge) (he : e ∈ g) {t} (p : Walk g e.dst t) : Walk g e.src t
namespace Walk
variable {g : Graph} {s t u : ℕ}
def vertices {s t : ℕ} : Walk g s t → List ℕ
  | .nil _ => []
  | .cons e _ p => e.src :: p.vertices
abbrev len (p : Walk g s t) := p.vertices.length
def eval {s t : ℕ} (p : Walk g s t) (q : ℚ) : ℚ := match p with
  | .nil _ => q
  | .cons e _ r => r.eval (e.eval q)
def gain {s t : ℕ} : Walk g s t → ℚ
  | .nil _ => 1
  | .cons e _ r => r.gain * e.gain
theorem affine (p : Walk g s t) (x y : ℚ) : p.eval x-p.eval y = p.gain*(x-y) := by
  induction p generalizing x y with
  | nil => simp [eval,gain]
  | cons e _ p ih =>
    simp only [eval,gain,ih,Edge.eval]; ring
theorem gain_pos (p : Walk g s t) (hg : Positive g) : 0 < p.gain := by
  induction p with
  | nil => exact zero_lt_one
  | cons e he p ih => exact mul_pos ih (hg e he)
theorem mono (p : Walk g s t) (hg : Positive g) {x y : ℚ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  linarith only [p.affine y x,mul_nonneg (p.gain_pos hg).le (sub_nonneg.mpr h)]
theorem sound (p : Walk g s t) (hg : Positive g) {x : ℕ → ℚ} (hx : Fits g x) :
    p.eval (x s) ≤ x t := by
  induction p with
  | nil => exact le_rfl
  | cons e he p ih => exact (p.mono hg (hx e he)).trans ih
def append {s t : ℕ} (p : Walk g s t) (r : Walk g t u) : Walk g s u := match p with
  | .nil _ => r
  | .cons e he w => .cons e he (w.append r)
@[simp] theorem eval_append (p : Walk g s t) (r : Walk g t u) (q : ℚ) :
    (p.append r).eval q = r.eval (p.eval q) := by
  induction p generalizing q with
  | nil => rfl
  | cons _ _ _ ih => exact ih r _
@[simp] theorem len_append (p : Walk g s t) (r : Walk g t u) :
    (p.append r).len = p.len+r.len := by
  induction p with
  | nil => simp [append,len,vertices]
  | cons _ _ _ ih => simpa only [append,len,vertices,List.length_cons,Nat.succ_add] using congrArg Nat.succ (ih r)
/-- Split at an occurrence, retaining enough evidence to splice paths at the same vertex. -/
theorem splitAt (p : Walk g s t) (v : ℕ) (hv : v ∈ p.vertices) :
    ∃ (a : Walk g s v) (b : Walk g v t), a.len+b.len=p.len ∧ 0 < b.len ∧
      ∀ q, p.eval q=b.eval (a.eval q) := by
  induction p with
  | nil => simp [vertices] at hv
  | cons e he p ih =>
    rcases List.mem_cons.mp hv with h|h
    · subst v
      exact ⟨.nil _,.cons e he p,by simp [len,vertices],by simp [len,vertices],fun _ => rfl⟩
    · obtain ⟨a,b,hlen,hpos,hval⟩ := ih h
      refine ⟨.cons e he a,b,?_,hpos,fun q => hval (e.eval q)⟩
      change a.len+1+b.len=p.len+1
      omega
/-- Repetition among the sources of a walk gives a nonempty return and a nonempty suffix. -/
theorem repeat_split (p : Walk g s t) (h : ¬p.vertices.Nodup) :
    ∃ (v : ℕ) (a : Walk g s v) (c : Walk g v v) (b : Walk g v t),
      a.len+c.len+b.len=p.len ∧ 0<c.len ∧ 0<b.len ∧
      ∀ q, p.eval q=b.eval (c.eval (a.eval q)) := by
  induction p with
  | nil => simp [vertices] at h
  | cons e he p ih =>
    by_cases hm : e.src ∈ p.vertices
    · obtain ⟨a,b,hlen,hpos,hval⟩ := p.splitAt e.src hm
      refine ⟨e.src,.nil _,.cons e he a,b,?_,by simp [len,vertices],hpos,fun q => hval (e.eval q)⟩
      change 0+(a.len+1)+b.len=p.len+1
      omega
    · obtain ⟨v,a,c,b,hlen,hc,hb,hval⟩ := ih (fun hn => h (List.nodup_cons.mpr ⟨hm,hn⟩))
      refine ⟨v,.cons e he a,c,b,?_,hc,hb,fun q => hval (e.eval q)⟩
      change a.len+1+c.len+b.len=p.len+1
      omega
theorem vertices_in (p : Walk g s t) (vs : List ℕ) (hs : ∀ e ∈ g, e.src ∈ vs) :
    p.vertices ⊆ vs := by
  induction p with
  | nil => simp [vertices]
  | cons e he _ ih => exact List.cons_subset.mpr ⟨hs e he,ih⟩
/-- A strict improvement above a feasible base at a return vertex forces gain greater than one. -/
theorem amplifier (p : Walk g s s) (hg : Positive g) {x : ℕ → ℚ} (hx : Fits g x)
    {z : ℚ} (hy : x s < z) (hr : z < p.eval z) : 1 < p.gain := by
  by_contra! hn
  linarith only [p.sound hg hx,p.affine z (x s),mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hy.le),hr]
theorem raises_above (p : Walk g s s) {q z : ℚ} (h : 1 ≤ p.gain)
    (hr : q < p.eval q) (hz : q ≤ z) : z < p.eval z := by
  linarith only [p.affine z q,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz),hr]
end Walk
end PinWalk
end

-- PinTable
section
namespace PinWalk
abbrev Entry := ℕ × ℚ × ℚ
abbrev Table := List Entry
def val (r : Entry) := r.2.1
def pick (t : Table) (v : ℕ) := (t.filter fun r => r.1 == v).maxOn? val
def stepEntry (e : Edge) (r : Entry) : Entry := (e.dst,e.eval (val r),e.gain*r.2.2)
def candidates (g : Graph) (t : Table) : Table :=
  t ++ t.flatMap fun r => (g.filter fun e => e.src == r.1).map fun e => stepEntry e r
def step (g : Graph) (vs : List ℕ) (t : Table) : Table :=
  vs.filterMap (pick (candidates g t))
def run (g : Graph) (vs : List ℕ) : ℕ → Table → Table
  | 0,t => t
  | n+1,t => run g vs n (step g vs t)
def reach (g : Graph) (vs : List ℕ) (n s : ℕ) (q : ℚ) := run g vs n [(s,q,1)]
def Dominates (t : Table) (v : ℕ) (z : ℚ) := ∃ r ∈ t, r.1=v ∧ z ≤ val r
theorem pick_sound {t : Table} {v r} (h : pick t v = some r) : r ∈ t ∧ r.1=v := by
  simpa using List.mem_filter.mp (List.maxOn?_mem h)
theorem pick_best {t : Table} {v z} (h : Dominates t v z) :
    ∃ r, pick t v=some r ∧ z ≤ val r := by
  obtain ⟨a,ha,hi,hz⟩ := h
  have hm : a ∈ t.filter (fun r => r.1 == v) := List.mem_filter.mpr ⟨ha,by simp [hi]⟩
  have hex := List.isSome_maxOn?_of_mem (f := val) hm
  have hb := List.le_apply_get_maxOn?_of_mem (f := val) hm
  change (pick t v).isSome at hex
  change val a ≤ val ((pick t v).get hex) at hb
  cases he : pick t v with
  | none => simp [he] at hex
  | some b => exact ⟨b,rfl,hz.trans (by simpa [he] using hb)⟩
theorem compressed {g vs t v z} (hv : v ∈ vs) (h : Dominates (candidates g t) v z) :
    Dominates (step g vs t) v z := by
  obtain ⟨r,hr,hz⟩ := pick_best h
  exact ⟨r,List.mem_filterMap.mpr ⟨v,hv,hr⟩,(pick_sound hr).2,hz⟩
theorem keep {g vs t v z} (hv : v ∈ vs) (h : Dominates t v z) :
    Dominates (step g vs t) v z := by
  obtain ⟨r,hr,hi,hz⟩ := h
  exact compressed hv ⟨r,List.mem_append_left _ hr,hi,hz⟩
theorem forward {g vs t} (hg : Positive g) {e : Edge} (he : e ∈ g) (hv : e.dst ∈ vs) {z}
    (h : Dominates t e.src z) : Dominates (step g vs t) e.dst (e.eval z) := by
  obtain ⟨r,hr,hi,hz⟩ := h
  have hm : e ∈ g.filter (fun e => e.src == r.1) := List.mem_filter.mpr ⟨he,by simp [hi]⟩
  refine compressed hv ⟨stepEntry e r,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨r,hr,List.mem_map_of_mem hm⟩),rfl,?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hz (hg e he).le) le_rfl
private theorem stay {g vs v z} (hv : v ∈ vs) (k : ℕ) {t : Table} (h : Dominates t v z) :
    Dominates (run g vs k t) v z := by
  induction k generalizing t with
  | zero => exact h
  | succ _ ih => exact ih (keep hv h)
private theorem follow {g vs s v} (hg : Positive g) (hd : ∀ e ∈ g, e.dst ∈ vs)
    (p : Walk g s v) (hs : s ∈ vs) (k : ℕ) (hk : p.len ≤ k) {t : Table} {q : ℚ}
    (h : Dominates t s q) : Dominates (run g vs k t) v (p.eval q) := by
  induction p generalizing k t q with
  | nil => exact stay hs k h
  | cons e he p ih =>
    cases k with
    | zero => simp [Walk.len,Walk.vertices] at hk
    | succ k =>
      exact ih (hd e he) k (Nat.le_of_succ_le_succ hk) (forward hg he (hd e he) h)
theorem reach_complete {g vs s v} (hg : Positive g) (hd : ∀ e ∈ g, e.dst ∈ vs) (hs : s ∈ vs)
    (p : Walk g s v) (n : ℕ) (hn : p.len ≤ n) (q : ℚ) :
    Dominates (reach g vs n s q) v (p.eval q) :=
  follow hg hd p hs n hn ⟨(s,q,1),by simp,rfl,le_rfl⟩
@[simp] theorem Walk.gain_append {g s v w} (p : Walk g s v) (r : Walk g v w) :
    (p.append r).gain=r.gain*p.gain := by
  induction p with
  | nil => simp [Walk.append,Walk.gain]
  | cons _ _ _ ih => simp only [Walk.append,Walk.gain,ih,mul_assoc]
def Attained (g : Graph) (s : ℕ) (q : ℚ) (k : ℕ) (r : Entry) :=
  ∃ p : Walk g s r.1, p.len ≤ k ∧ p.eval q=val r ∧ p.gain=r.2.2
private theorem advance {g s q k r} (h : Attained g s q k r) (e : Edge) (he : e ∈ g)
    (hi : e.src=r.1) : Attained g s q (k+1) (stepEntry e r) := by
  rcases r with ⟨i,z,a⟩
  change e.src=i at hi
  subst i
  obtain ⟨p,hk,hv,ha⟩ := h
  let w : Walk g e.src e.dst := .cons e he (.nil _)
  refine ⟨p.append w,?_,?_,?_⟩
  · change (p.append w).len ≤ k+1
    rw [Walk.len_append,show w.len=1 from rfl]; omega
  · change (p.append w).eval q = e.eval (val (e.src,z,a))
    rw [Walk.eval_append,hv]; rfl
  · change (p.append w).gain = e.gain*a
    rw [Walk.gain_append,ha]; simp [w,Walk.gain]
private theorem step_attained {g vs s q k t} (h : ∀ r ∈ t, Attained g s q k r) :
    ∀ r ∈ step g vs t, Attained g s q (k+1) r := by
  intro r hr
  obtain ⟨v,_,hv⟩ := List.mem_filterMap.mp hr
  rcases List.mem_append.mp (pick_sound hv).1 with old|new
  · obtain ⟨p,hk,hp,ha⟩ := h r old
    exact ⟨p,Nat.le_succ_of_le hk,hp,ha⟩
  · obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp new
    obtain ⟨e,hfilter,rfl⟩ := List.mem_map.mp he
    obtain ⟨hm,hi⟩ := List.mem_filter.mp hfilter
    exact advance (h a ha) e hm (by simpa using hi)
private theorem run_attained {g vs s q} (n : ℕ) {k t} (h : ∀ r ∈ t, Attained g s q k r) :
    ∀ r ∈ run g vs n t, Attained g s q (k+n) r := by
  induction n generalizing k t with
  | zero => exact h
  | succ n ih => simpa [run,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (step_attained (vs:=vs) h)
theorem reach_sound (g vs n s q) : ∀ r ∈ reach g vs n s q, Attained g s q n r := by
  apply (show 0+n=n from Nat.zero_add n) ▸ run_attained (g:=g) (vs:=vs) (s:=s) (q:=q) n (k:=0)
  intro r hr
  obtain rfl : r=(s,q,1) := List.mem_singleton.mp hr
  exact ⟨.nil _,Nat.zero_le _,rfl,rfl⟩
theorem step_length (g vs t) : (step g vs t).length ≤ vs.length := List.length_filterMap_le _ _
end PinWalk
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
theorem bits_height {q n} (h : Height q n) : bits q ≤ 7*(n+1)+3 := by
  have lt : 2^n < 2^(n+1) := by apply Nat.pow_lt_pow_right (by decide) (by omega)
  have enc (k : ℕ) (hk : k ≤ 2^n) : bits k ≤ n+1 :=
    encodeNat_length_le_of_lt_two_pow _ _ (hk.trans_lt lt)
  have hn := h.1
  have hp := enc q.num.toNat (by omega)
  have hm := enc (-q.num).toNat (by omega)
  have hd := enc q.den h.2
  have bq := pair_bits q.num q.den
  have bn := pair_bits q.num.toNat (-q.num).toNat
  change bits q=_ at bq
  change bits q.num=_ at bn
  omega
theorem height_mul {x y : ℚ} {a b} (hx : Height x a) (hy : Height y b) : Height (x*y) (a+b) := by
  unfold Height; rw [pow_add,Rat.num_mul,Rat.den_mul]
  exact ⟨(Int.natAbs_ediv_le_natAbs ..).trans (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx.1 hy.1),
    (Nat.div_le_self ..).trans (Nat.mul_le_mul hx.2 hy.2)⟩
theorem height_add {x y : ℚ} {a b} (hx : Height x a) (hy : Height y b) : Height (x+y) (a+b+1) := by
  have p := Nat.mul_le_mul hx.1 hy.2
  have q := Nat.mul_le_mul hy.1 hx.2
  have d := Nat.mul_le_mul hx.2 hy.2
  have t := Int.natAbs_add_le (x.num*(y.den:ℤ)) (y.num*(x.den:ℤ))
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at t
  unfold Height; rw [pow_succ,pow_add,Rat.num_add,Rat.den_add]
  rw [Nat.mul_comm (2^b) (2^a)] at q
  exact ⟨(Int.natAbs_ediv_le_natAbs ..).trans (t.trans (by omega)),(Nat.div_le_self ..).trans (by omega)⟩
private theorem edge_heights (g : Graph) (e : Edge) (he : e ∈ g) :
    Height e.gain (bits g) ∧ Height e.offset (bits g) := by
  have m : bits e ≤ bits g := elem_bitEncode_le_list_bitEncode he
  have a := pair_bits e.1 e.2
  have b := pair_bits e.2.1 e.2.2
  have c := pair_bits e.2.2.1 e.2.2.2
  change bits e=_ at a
  change bits e.2=_ at b
  change bits e.2.2=_ at c
  exact ⟨height_mono (height_bits _) (by unfold Edge.gain; omega),height_mono (height_bits _) (by unfold Edge.offset; omega)⟩
theorem walk_heights {g s v} (p : Walk g s v) (q : ℚ) (h : ℕ) (hq : Height q h) :
    Height (p.eval q) (h+(2*bits g+1)*p.len) ∧ Height p.gain ((2*bits g+1)*p.len) := by
  induction p generalizing q h with
  | nil => simpa [Walk.len,Walk.vertices,Walk.eval,Walk.gain,Height] using hq
  | cons e he p ih =>
    obtain ⟨ha,hb⟩ := edge_heights g e he
    have hev : Height (e.eval q) (bits g+h+bits g+1) := height_add (height_mul ha hq) hb
    obtain ⟨hv,hg⟩ := ih _ _ hev
    have hs := height_mul hg ha
    change Height (p.eval (e.eval q)) _ ∧ Height (p.gain*e.gain) _
    have eqn : (Walk.cons e he p).len=p.len+1 := rfl
    rw [eqn,Nat.mul_add,Nat.mul_one]
    exact ⟨height_mono hv (by omega),height_mono hs (by omega)⟩
theorem reach_heights (g vs n s q) {r} (hr : r ∈ reach g vs n s q) :
    Height (val r) (bits q+(2*bits g+1)*n) ∧ Height r.2.2 ((2*bits g+1)*n) := by
  obtain ⟨p,hk,hv,ha⟩ := reach_sound _ _ _ _ _ _ hr
  have h := walk_heights p q _ (height_bits q)
  have clock := Nat.mul_le_mul_left (2*bits g+1) hk
  exact ⟨hv ▸ height_mono h.1 (by omega),ha ▸ height_mono h.2 clock⟩
end PinWalk
end

-- PivotMachine
section
namespace PivotMachine
open SparseCuts SparseElimination ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem eqN {f h : A → ℕ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x=h x)) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_eqNat
theorem isZ {f : A → ℚ} (hf : IsPolyTime f) : IsPolyTime (fun x => decide (f x=0)) :=
  isPolyTime_comp (isPolyTime_pair hf (isPolyTime_const (0:ℚ))) isPolyTime_eqRat
private theorem leP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x≤h x)) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_leRat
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
    IsPolyTime (fun a => decide (f a ≤ h a)) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_leRat
theorem mulP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun a => f a * h a) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_mulRat
private theorem best_mem (xs : Table) (a : Entry) : xs.foldl (maxOn val) a ∈ a::xs := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rcases List.mem_cons.mp (ih (maxOn val a b)) with h|h
    · rw [List.foldl_cons,h]
      rcases maxOn_eq_or (f:=val) (x:=a) (y:=b) with k|k <;> simp [k]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
private theorem best_cost : IsPolyTime (fun p : Entry × Table => p.2.foldl (maxOn val) p.1) := by
  have z := isPolyTime_snd (α := Entry × Entry) (β := Entry)
  have a := sndP (isPolyTime_fst (α := Entry × Entry) (β := Entry))
  have branch := isPolyTime_ite (ratLeP (fstP (sndP z)) (fstP (sndP a))) a z
  have hs : IsPolyTime (fun p : (Entry × Entry) × Entry => maxOn val p.1.2 p.2) := by
    convert branch using 1
    funext x
    rw [maxOn_eq_if]
    split <;> split <;> first | rfl | (simp_all [val] <;> linarith)
  apply isPolyTime_foldlCtx isPolyTime_id hs Polynomial.X
  intro a done rem
  have h := best_mem done a
  rw [Polynomial.eval_X]
  change (bitEncode (done.foldl (maxOn val) a)).length ≤ (bitEncode (a,done++rem)).length
  conv_rhs => rw [bitEncode_pair,List.length_append,length_delimit]
  rcases List.mem_cons.mp h with h|h
  · rw [h]; omega
  · have b := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem h)
    omega
private theorem maxList_cost : IsPolyTime (fun t : Table => (t.maxOn? val).toList) := by
  let head (t : Table) := t[0]?.getD (0,0,0)
  have hh : IsPolyTime head := isPolyTime_comp (isPolyTime_pair isPolyTime_id (isPolyTime_const 0))
    (isPolyTime_listGetD (0,0,0))
  have test := PivotMachine.eqN (isPolyTime_listLength (α:=Entry)) (isPolyTime_const 0)
  have scan := isPolyTime_comp (isPolyTime_pair hh isPolyTime_id) best_cost
  have branch := isPolyTime_ite test (isPolyTime_const ([] : Table)) (isPolyTime_comp scan isPolyTime_singleton)
  convert branch using 1
  funext t
  cases t with
  | nil => rfl
  | cons r rs =>
    change [rs.foldl (maxOn val) r] = if decide ((r::rs).length=0) then [] else [(r::rs).foldl (maxOn val) (head (r::rs))]
    simp [head]
private theorem candidates_cost : IsPolyTime (fun p : Graph × Table => candidates p.1 p.2) := by
  let C := (Graph × Table) × Entry
  have r := isPolyTime_snd (α:=Graph × Table) (β:=Entry)
  have e := isPolyTime_snd (α:=C) (β:=Edge)
  have a := isPolyTime_comp (isPolyTime_fst (α:=C) (β:=Edge)) r
  have fs := PivotMachine.filterCtx (fstP (isPolyTime_fst (α:=Graph × Table) (β:=Entry)))
    (PivotMachine.eqN (fstP e) (fstP a))
  have w := fstP (sndP (sndP e))
  have off := sndP (sndP (sndP e))
  have z := isPolyTime_comp (isPolyTime_pair (mulP w (fstP (sndP a))) off) isPolyTime_addRat
  have out := isPolyTime_pair (fstP (sndP e)) (isPolyTime_pair z (mulP w (sndP (sndP a))))
  have edges : IsPolyTime (fun p : C => (p.1.1.filter fun e => e.src == p.2.1).map fun e => stepEntry e p.2) := by
    convert isPolyTime_mapCtx fs out using 1
    funext x
    simp only [C,stepEntry,Edge.dst,Edge.eval,Edge.gain,Edge.offset,Edge.src,val,Bool.beq_eq_decide_eq]
  exact isPolyTime_comp (isPolyTime_pair isPolyTime_snd (isPolyTime_flatMapCtx isPolyTime_snd edges)) isPolyTime_append
theorem step_cost : IsPolyTime (fun p : (Graph × List ℕ) × Table => step p.1.1 p.1.2 p.2) := by
  have ctx := isPolyTime_fst (α:=Graph × List ℕ) (β:=Table)
  have cs := isPolyTime_comp (isPolyTime_pair (fstP ctx) isPolyTime_snd) candidates_cost
  have compile (t : Table × List ℕ → Table) (ht : IsPolyTime t) := PivotMachine.filterCtx
    (isPolyTime_comp (isPolyTime_fst (α:=Table × List ℕ) (β:=ℕ)) ht)
    (PivotMachine.eqN (fstP (isPolyTime_snd (α:=(Table × List ℕ) × ℕ) (β:=Entry))) (sndP (isPolyTime_fst (α:=(Table × List ℕ) × ℕ) (β:=Entry))))
  have filt := compile Prod.fst isPolyTime_fst
  have middle := isPolyTime_flatMapCtx (isPolyTime_snd (α:=Table) (β:=List ℕ))
    (isPolyTime_comp filt maxList_cost)
  have res := isPolyTime_comp (isPolyTime_pair cs (sndP ctx)) middle
  simpa only [step,List.filterMap_eq_flatMap_toList,pick,Bool.beq_eq_decide_eq] using res
end PinWalk
end

-- PinClock
section
namespace PinWalk
open BoundedMachine (fstP sndP)
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
abbrev Context := (Graph × List ℕ) × (ℕ × ℚ)
def seed (p : Context) : Table := [(p.2.1,p.2.2,1)]
def timed (p : Context × List ℕ) := reach p.1.1.1 p.1.1.2 p.2.length p.1.2.1 p.1.2.2
theorem fold_eq_run (g vs) (ticks : List ℕ) (t : Table) :
    ticks.foldl (fun b _ => step g vs b) t=run g vs ticks.length t := by
  induction ticks generalizing t with
  | nil => rfl
  | cons _ _ ih => exact ih _
private theorem shape {g vs} (L : ℕ) (hvs : vs.length ≤ L) (lab : ∀ v ∈ vs, bits v ≤ L)
    {t : Table} (ht : t.length ≤ L+1 ∧ ∀ r ∈ t, bits r.1 ≤ L) (n : ℕ) :
    (run g vs n t).length ≤ L+1 ∧ ∀ r ∈ run g vs n t, bits r.1 ≤ L := by
  induction n generalizing t with
  | zero => exact ht
  | succ _ ih =>
    apply ih
    refine ⟨(step_length ..).trans (by omega),?_⟩
    intro r hr
    obtain ⟨v,hv,hp⟩ := List.mem_filterMap.mp hr
    rw [(pick_sound hp).2]
    exact lab _ hv
theorem prefix_bits (p : Context) (done rest : List ℕ) :
    bits (reach p.1.1 p.1.2 done.length p.2.1 p.2.2) ≤ 200*(bits (p,done++rest)+1)^3 := by
  rcases p with ⟨⟨g,vs⟩,s,q⟩
  let L := bits (((g,vs),(s,q)),done++rest)
  have full : L=2*(2*(2*bits g+1+bits vs)+1+(2*bits s+1+bits q))+1+bits (done++rest) := by
    simp [L,pair_bits]
  have nvs : vs.length ≤ bits vs := list_length_le_bitEncode_length _
  have ticks : done.length ≤ L := by
    have h : (done++rest).length ≤ bits (done++rest) := list_length_le_bitEncode_length _
    simp only [List.length_append] at h; omega
  have wg : bits g ≤ L := by omega
  have wq : bits q ≤ L := by omega
  let t := reach g vs done.length s q
  have sv : ∀ v ∈ vs, bits v ≤ L := fun v hv => (show bits v ≤ bits vs from elem_bitEncode_le_list_bitEncode hv).trans (by omega)
  have sh := shape (g:=g) L (by omega : vs.length ≤ L) sv (t:=[(s,q,1)])
    ⟨by simp,fun r hr => by obtain rfl := List.mem_singleton.mp hr; change bits s ≤ L; omega⟩ done.length
  let H := L+(2*L+1)*L
  have size : ∀ r ∈ t, bits r ≤ 2*L+2+3*(7*(H+1)+3) := by
    rintro ⟨i,z,a⟩ hr
    obtain ⟨hz,ha⟩ := reach_heights _ _ _ _ _ hr
    have mul : (2*bits g+1)*done.length ≤ (2*L+1)*L := by gcongr
    have vz := bits_height (height_mono hz (by dsimp [H]; omega : bits q+(2*bits g+1)*done.length ≤ H))
    have va := bits_height (height_mono ha (by dsimp [H]; omega : (2*bits g+1)*done.length ≤ H))
    have vi := sh.2 _ hr
    change bits z ≤ _ at vz
    change bits a ≤ _ at va
    change bits i ≤ _ at vi
    rw [pair_bits,pair_bits]; omega
  have tot := FlowMachine.list_bits t _ size
  change bits t ≤ 200*(L+1)^3
  apply tot.trans
  have count : t.length ≤ L+1 := sh.1
  calc
    _ ≤ (L+1)*(2*(2*L+2+3*(7*(H+1)+3))+1) := Nat.mul_le_mul_right _ count
    _ ≤ _ := by dsimp [H]; ring_nf; omega
theorem timed_cost : IsPolyTime timed := by
  have p := isPolyTime_id (α:=Context)
  have initPT := isPolyTime_comp (isPolyTime_pair (fstP (sndP p))
    (isPolyTime_pair (sndP (sndP p)) (isPolyTime_const (1:ℚ)))) isPolyTime_singleton
  have init : IsPolyTime seed := initPT
  have args := isPolyTime_fst (α:=Context × Table) (β:=ℕ)
  have upd := isPolyTime_comp (isPolyTime_pair (fstP (fstP args)) (sndP args)) step_cost
  let B : Polynomial ℕ := Polynomial.C 200 * (Polynomial.X+1)^3
  have cost := isPolyTime_foldlCtx init upd B (by
    intro ctx done rest
    change bits (done.foldl (fun b _ => step ctx.1.1 ctx.1.2 b) (seed ctx)) ≤ _
    rw [fold_eq_run]
    simpa only [B,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,bits,reach,seed] using prefix_bits ctx done rest)
  convert cost using 1
  funext a
  exact (fold_eq_run _ _ _ _).symm
end PinWalk
end

-- PinDecision
section
namespace PinWalk
def labels (g : Graph) (s : ℕ) := s :: (g.map Edge.src ++ g.map Edge.dst)
def extended (y : ℕ → ℚ) (t : Table) (v : ℕ) :=
  match pick t v with
  | none => y v
  | some r => max (y v) (val r)
theorem base_le (y : ℕ → ℚ) (t : Table) (v : ℕ) : y v ≤ extended y t v := by
  unfold extended; split <;> simp
theorem dominated_le {t v z} (y : ℕ → ℚ) (h : Dominates t v z) : z ≤ extended y t v := by
  obtain ⟨r,hr,hz⟩ := pick_best h
  exact (by simpa [extended,hr] using hz.trans (le_max_right (y v) (val r)))
theorem raised_entry {y t v} (h : y v < extended y t v) :
    ∃ a, (v,extended y t v,a) ∈ t := by
  cases he : pick t v with
  | none => simp [extended,he] at h
  | some r =>
    rcases r with ⟨i,z,a⟩
    obtain ⟨hm,rfl⟩ := pick_sound he
    change y i < extended y t i at h
    have hz : y i < z := by simpa [extended,he,val] using h
    exact ⟨a,by simpa [extended,he,val,max_eq_right hz.le] using hm⟩
def returnsOK (g : Graph) (vs : List ℕ) (n : ℕ) (r : Entry) : Bool :=
  (reach g vs n r.1 (val r)).all fun b =>
    decide (b.1 = r.1 → 1 < b.2.2 → val b ≤ val r)
def cyclesOK (g : Graph) (vs : List ℕ) (n : ℕ) (t : Table) := t.all (returnsOK g vs n)
private theorem return_safe {g vs n t} (hg : Positive g) {x : ℕ → ℚ} (hx : Fits g x)
    (h : ∀ r ∈ t, val r ≤ x r.1) : cyclesOK g vs n t = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply List.all_eq_true.mpr
  rintro ⟨i,z,a⟩ hm
  apply decide_eq_true
  intro hi ha
  change i=r.1 at hi
  subst i
  obtain ⟨p,_,hv,hgain⟩ := reach_sound _ _ _ _ _ _ hm
  change p.eval (val r)=z at hv
  change p.gain=a at hgain
  change z ≤ val r
  by_contra! fail
  have improvement := p.raises_above (hgain ▸ ha.le) (hv ▸ fail) (h r hr)
  exact (not_lt_of_ge (p.sound hg hx)) improvement
/-- If an above-base forward walk improves beyond every bounded walk, its early
repetition exposes an amplifying return. A maximizing return detects the same
obstruction, even when ties between walks are broken arbitrarily. -/
theorem detects_long {g : Graph} {s t : ℕ} {q : ℚ} (hg : Positive g) (y : ℕ → ℚ) (hy : Fits g y)
    (p : Walk g s t) (hlen : p.len ≤ (labels g s).length+1)
    (h : extended y (reach g (labels g s) (labels g s).length s q) t < p.eval q) :
    cyclesOK g (labels g s) (labels g s).length (reach g (labels g s) (labels g s).length s q) ≠ true := by
  let vs := labels g s
  let n := vs.length
  let tab := reach g vs n s q
  have hs : s ∈ vs := by simp [vs,labels]
  have src : ∀ e ∈ g, e.src ∈ vs := fun e he => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem he))
  have dst : ∀ e ∈ g, e.dst ∈ vs := fun e he => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem he))
  have short {v} (w : Walk g s v) (hw : w.len ≤ n) := dominated_le y (reach_complete hg dst hs w n hw q)
  have long : n < p.len := by
    by_contra! le
    exact (not_lt_of_ge (short p le)) h
  have dup : ¬ p.vertices.Nodup := fun hn => (Nat.not_le_of_lt long) (hn.length_le_of_subset (p.vertices_in vs src))
  obtain ⟨v,a,c,b,hwhole,hc,hb,decomp⟩ := p.repeat_split dup
  change p.len ≤ n+1 at hlen
  have ac : a.len ≤ n := by omega
  have cc : c.len ≤ n := by omega
  have bc : (a.append b).len ≤ n := by rw [Walk.len_append]; omega
  have endAbove := lt_of_le_of_lt (base_le y tab t) h
  have yv : y v < a.eval q := by
    by_contra! small
    have d := (b.mono hg ((c.mono hg small).trans (c.sound hg hy))).trans (b.sound hg hy)
    rw [decomp] at endAbove
    exact (not_lt_of_ge d) endAbove
  have raised : a.eval q < c.eval (a.eval q) := by
    by_contra! small
    have w := (b.mono hg small).trans (show b.eval (a.eval q) ≤ extended y tab t by simpa using short (a.append b) bc)
    rw [decomp] at h
    exact (not_lt_of_ge w) h
  obtain ⟨⟨i,z,gain⟩,hz,hi,large⟩ := reach_complete hg dst hs a n ac q
  change i=v at hi
  subst i
  change a.eval q ≤ z at large
  have ypos := yv.trans_le large
  have vz : v ∈ vs := by
    cases c with
    | nil => simp [Walk.len,Walk.vertices] at hc
    | cons e he _ => exact src e he
  have improve := c.raises_above (c.amplifier hg hy yv raised).le raised large
  obtain ⟨⟨i,u,f⟩,hu,hi,best⟩ := reach_complete hg dst vz c n cc z
  change i=v at hi
  subst i
  obtain ⟨w,_,hw,hf⟩ := reach_sound _ _ _ _ _ _ hu
  change w.eval z=u at hw
  change w.gain=f at hf
  change c.eval z ≤ u at best
  have up := improve.trans_le best
  have amp : 1<f := hf ▸ w.amplifier hg hy ypos (hw ▸ up)
  intro good
  have check := List.all_eq_true.mp (List.all_eq_true.mp good _ hz) _ hu
  exact (not_le_of_gt up) (of_decide_eq_true check rfl amp)
abbrev Bounds := List (ℕ × ℚ)
def below (caps : Bounds) (x : ℕ → ℚ) := ∀ b ∈ caps, x b.1 ≤ b.2
def above (floors : Bounds) (x : ℕ → ℚ) := ∀ b ∈ floors, b.2 ≤ x b.1
def capsOK (caps : Bounds) (t : Table) := t.all fun r => caps.all fun b =>
  decide (r.1=b.1 → val r ≤ b.2)
def canRaise (g : Graph) (caps : Bounds) (s : ℕ) (q : ℚ) :=
  let vs := labels g s
  let t := reach g vs vs.length s q
  capsOK caps t && cyclesOK g vs vs.length t
theorem canRaise_spec (g : Graph) (floors caps : Bounds) (s : ℕ) (q : ℚ) (hg : Positive g)
    (base : ∃ y, Fits g y ∧ above floors y ∧ below caps y) :
    canRaise g caps s q=true ↔ ∃ x, Fits g x ∧ above floors x ∧ below caps x ∧ q ≤ x s := by
  let vs := labels g s
  let n := vs.length
  let tab := reach g vs n s q
  have hs : s ∈ vs := by simp [vs,labels]
  have dst : ∀ e ∈ g, e.dst ∈ vs := fun _ he => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem he))
  change (capsOK caps tab && cyclesOK g vs n tab) = true ↔ _
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨cap,cyc⟩
    obtain ⟨y,hy,hl,hh⟩ := base
    let x := extended y tab
    refine ⟨x,?_,fun b hb => (hl b hb).trans (base_le y tab b.1),?_,?_⟩
    · intro e he
      by_contra! fail
      have yi : y e.src < x e.src := by
        by_contra! small
        have hh' := add_le_add (mul_le_mul_of_nonneg_left small (hg e he).le) (le_refl e.offset)
        exact (not_lt_of_ge (hh'.trans ((hy e he).trans (base_le y tab e.dst)))) fail
      obtain ⟨a,ha⟩ := raised_entry yi
      obtain ⟨p,plen,hp,_⟩ := reach_sound _ _ _ _ _ _ ha
      let edge : Walk g e.src e.dst := .cons e he (.nil _)
      let w := p.append edge
      have nw : w.len ≤ n+1 := by change (p.append edge).len ≤ n+1; rw [Walk.len_append,show edge.len=1 from rfl]; omega
      have ev : w.eval q=e.eval (x e.src) := by change (p.append edge).eval q=_; rw [Walk.eval_append,hp]; rfl
      exact detects_long hg y hy w nw (ev ▸ fail) cyc
    · intro b hb
      by_contra! fail
      obtain ⟨a,ha⟩ := raised_entry ((hh b hb).trans_lt fail)
      have chk := List.all_eq_true.mp (List.all_eq_true.mp cap _ ha) _ hb
      exact (not_le_of_gt fail) (of_decide_eq_true chk rfl)
    · exact dominated_le y (reach_complete hg dst hs (.nil s) n (Nat.zero_le _) q)
  · rintro ⟨x,hx,_,hi,hq⟩
    have bound : ∀ r ∈ tab, val r ≤ x r.1 := by
      intro r hr
      obtain ⟨p,_,hv,_⟩ := reach_sound _ _ _ _ _ _ hr
      exact hv ▸ (p.mono hg hq).trans (p.sound hg hx)
    refine ⟨?_,return_safe hg hx bound⟩
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro b hb
    exact decide_eq_true (fun e => (bound r hr).trans (e ▸ hi b hb))
end PinWalk
end

-- PinRows
section
namespace PinWalk
open SparseCuts SparseElimination
def binary (r : Row) := decide (0 < r.1.2 ∧ 0 < r.2.1.2)
def rowEdge (r : Row) : Edge := ⟨r.1.1,r.2.1.1,r.1.2/r.2.1.2,-r.2.2/r.2.1.2⟩
def graph (rs : List Row) := (rs.filter binary).map rowEdge
def capTest (r : Row) := decide (0 < r.1.2 ∧ r.2.1.2 = 0)
def floorTest (r : Row) := decide (r.1.2=0 ∧ 0 < r.2.1.2)
def caps (rs : List Row) : Bounds := (rs.filter capTest).map fun r => (r.1.1,r.2.2/r.1.2)
def floors (rs : List Row) : Bounds := (rs.filter floorTest).map fun r => (r.2.1.1,-r.2.2/r.2.1.2)
theorem graph_pos (rs : List Row) : Positive (graph rs) := by
  rintro e h
  obtain ⟨r,hm,rfl⟩ := List.mem_map.mp h
  have pos := of_decide_eq_true (List.mem_filter.mp hm).2
  exact div_pos pos.1 pos.2
private theorem edge_iff (x : Val) (r : Row) (hb : 0 < r.2.1.2) :
    (rowEdge r).eval (x (rowEdge r).src) ≤ x (rowEdge r).dst ↔ Holds x r := by
  change r.1.2/r.2.1.2*x r.1.1+(-r.2.2)/r.2.1.2 ≤ x r.2.1.1 ↔ _
  rw [div_mul_eq_mul_div,← add_div,div_le_iff₀ hb]
  unfold Holds
  constructor <;> intro h <;> linarith only [h]
theorem normalize (rs : List Row) (hm : SparseCuts.Monotone rs) (base : Feasible rs) (x : Val) :
    Fits (graph rs) x ∧ above (floors rs) x ∧ below (caps rs) x ↔ Sat rs x := by
  simp only [Fits,above,below,graph,caps,floors,List.forall_mem_map,List.forall_mem_filter,
    binary,capTest,floorTest,decide_eq_true_eq,and_imp,Sat]
  constructor
  · rintro ⟨bin,lo,hi⟩ r hr
    obtain ⟨ha,hb⟩ := hm r hr
    rcases ha.eq_or_lt with za|pa <;> rcases hb.eq_or_lt with zb|pb
    · obtain ⟨y,hy⟩ := base
      simpa [Holds,← za,← zb] using hy r hr
    · have b := (div_le_iff₀ pb).mp (lo r hr za.symm pb)
      simp only [Holds,← za,zero_mul,zero_sub]; linarith only [b]
    · have b := (le_div_iff₀ pa).mp (hi r hr pa zb.symm)
      simp only [Holds,← zb,zero_mul,sub_zero]; linarith only [b]
    · exact (edge_iff x r pb).mp (bin r hr pa pb)
  · intro sat
    constructor
    · exact fun r hr _ hb => (edge_iff x r hb).mpr (sat r hr)
    constructor
    · intro r hr za pb
      have h := sat r hr
      simp only [Holds,za,zero_mul,zero_sub] at h
      apply (div_le_iff₀ pb).mpr
      linarith only [h]
    · intro r hr pa zb
      have h := sat r hr
      simp only [Holds,zb,zero_mul,sub_zero] at h
      apply (le_div_iff₀ pa).mpr
      linarith only [h]
def raiseRows (rs : List Row) (s : ℕ) (q : ℚ) := canRaise (graph rs) (caps rs) s q
theorem raiseRows_spec (rs : List Row) (s : ℕ) (q : ℚ) (hm : SparseCuts.Monotone rs) (base : Feasible rs) :
    raiseRows rs s q = true ↔ ∃ x, Sat rs x ∧ q ≤ x s := by
  obtain ⟨y,hy⟩ := base
  have norm := normalize rs hm ⟨y,hy⟩
  rw [raiseRows,canRaise_spec _ (floors rs) _ _ _ (graph_pos rs) ⟨y,(norm y).mpr hy⟩]
  apply exists_congr
  intro x
  rw [← norm]
  tauto
def flip (r : Row) : Row := (r.2.1,r.1,r.2.2)
private theorem flip_sat (rs : List Row) (x : Val) :
    Sat (rs.map flip) x ↔ Sat rs (fun v => -x v) := by
  simp only [Sat,List.forall_mem_map,Holds,flip,mul_neg]
  apply forall₂_congr
  intro r _
  constructor <;> intro h <;> linarith only [h]
def classify (p : RangeDecision.Input) : Bool × Bool :=
  (raiseRows (p.1.1.map flip) p.1.2 (-p.2),raiseRows p.1.1 p.1.2 p.2)
theorem classify_spec (rs : List Row) (s : ℕ) (q : ℚ) (hm : SparseCuts.Monotone rs) (base : Feasible rs) :
    classify ((rs,s),q)=RangeDecision.reference ((rs,s),q) := by
  have fm : SparseCuts.Monotone (rs.map flip) := by
    intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact (hm r hr).symm
  have neg (x : Val) : Sat rs x → Sat (rs.map flip) (fun v => -x v) := by
    rw [flip_sat]; simp
  obtain ⟨y,hy⟩ := base
  have fb : Feasible (rs.map flip) := ⟨_,neg y hy⟩
  have r := RangeDecision.reference_spec rs s q hm
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr
  · change raiseRows (rs.map flip) s (-q)=true ↔ _
    rw [raiseRows_spec _ _ _ fm fb,r.1]
    constructor
    · rintro ⟨x,hx,hq⟩
      exact ⟨_,(flip_sat ..).mp hx,by linarith⟩
    · rintro ⟨x,hx,hq⟩
      exact ⟨_,neg x hx,neg_le_neg hq⟩
  · exact (raiseRows_spec rs s q hm ⟨y,hy⟩).trans r.2.symm
theorem board_of_cost (h : ComplexityTheory.IsPolyTime classify) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H1_R1.H2 :=
  RangeDecision.board_of_classifier ⟨classify,h,classify_spec⟩
end PinWalk
end

-- PinFinal
section
namespace PinWalk
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt SparseCuts
variable {A : Type} [BitstringEncoding A]
private theorem implyP {p q : A → Prop} [DecidablePred p] [DecidablePred q]
    (hp : IsPolyTime (fun a => decide (p a))) (hq : IsPolyTime (fun a => decide (q a))) :
    IsPolyTime (fun a => decide (p a → q a)) := by
  convert isPolyTime_ite hp hq (isPolyTime_const true) using 1
  funext x; by_cases h : p x <;> simp [h]
private theorem labels_cost : IsPolyTime (fun p : Graph × ℕ => labels p.1 p.2) := by
  have ctx := isPolyTime_fst (α:=Graph) (β:=ℕ)
  have src := isPolyTime_comp ctx (isPolyTime_map (isPolyTime_fst (α:=ℕ) (β:=ℕ × ℚ × ℚ)))
  have dst := isPolyTime_comp ctx (isPolyTime_map (fstP (isPolyTime_snd (α:=ℕ) (β:=ℕ × ℚ × ℚ))))
  have ids := isPolyTime_comp (isPolyTime_pair src dst) isPolyTime_append
  have hd := isPolyTime_comp (isPolyTime_snd (α:=Graph) (β:=ℕ)) isPolyTime_singleton
  exact isPolyTime_comp (isPolyTime_pair hd ids) isPolyTime_append
private theorem propagateP {g : A → Graph} {vs : A → List ℕ} {s : A → ℕ} {q : A → ℚ}
    (hg : IsPolyTime g) (hv : IsPolyTime vs) (hs : IsPolyTime s) (hq : IsPolyTime q) :
    IsPolyTime (fun x => reach (g x) (vs x) (vs x).length (s x) (q x)) :=
  isPolyTime_comp (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hg hv) (isPolyTime_pair hs hq)) hv) timed_cost
abbrev TestContext := (Graph × Bounds) × (ℕ × ℚ)
theorem raise_cost : IsPolyTime (fun p : TestContext => canRaise p.1.1 p.1.2 p.2.1 p.2.2) := by
  have p := isPolyTime_id (α:=TestContext)
  have g := fstP (fstP p)
  have s := fstP (sndP p)
  have vs := isPolyTime_comp (isPolyTime_pair g s) labels_cost
  have tab := propagateP g vs s (sndP (sndP p))
  have r := isPolyTime_snd (α:=TestContext) (β:=Entry)
  have ret := propagateP (isPolyTime_comp isPolyTime_fst g) (isPolyTime_comp isPolyTime_fst vs) (fstP r) (fstP (sndP r))
  have b := isPolyTime_snd (α:=TestContext × Entry) (β:=Entry)
  have old := isPolyTime_comp (isPolyTime_fst (α:=TestContext × Entry) (β:=Entry)) r
  have ok := implyP (PivotMachine.eqN (fstP b) (fstP old)) (implyP
    (PivotMachine.ltP (isPolyTime_const (1:ℚ)) (sndP (sndP b))) (ratLeP (fstP (sndP b)) (fstP (sndP old))))
  have cyc := allP tab (allP ret ok)
  have upper := isPolyTime_snd (α:=TestContext × Entry) (β:=ℕ × ℚ)
  have row := isPolyTime_comp (isPolyTime_fst (α:=TestContext × Entry) (β:=ℕ × ℚ)) r
  have cap := allP tab (allP (isPolyTime_comp isPolyTime_fst (sndP (fstP p)))
    (implyP (PivotMachine.eqN (fstP row) (fstP upper)) (ratLeP (fstP (sndP row)) (sndP upper))))
  exact isPolyTime_comp (isPolyTime_pair cap cyc) isPolyTime_and
private theorem inv_cost : IsPolyTime (fun q : ℚ => q⁻¹) := by
  let f (q : ℚ) := ((q.den : ℤ) : ℚ) / (q.num.toNat : ℚ)
  have hf : IsPolyTime f := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_comp isPolyTime_ratDen isPolyTime_natToInt)
      (isPolyTime_comp isPolyTime_ratNum isPolyTime_intToNat)) isPolyTime_divIntRat
  have eqn (q : ℚ) (h : 0 ≤ q) : f q = q⁻¹ := by
    have hn : 0 ≤ q.num := Rat.num_nonneg.mpr h
    have hn' : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
    calc
      f q = (q.den : ℚ) / (q.num : ℚ) := by simp [f,hn']
      _ = ((q.num : ℚ) / q.den)⁻¹ := (inv_div _ _).symm
      _ = q⁻¹ := by rw [Rat.num_div_den]
  have test0 := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (0:ℚ)) isPolyTime_id) isPolyTime_leRat
  have h := isPolyTime_ite test0 hf (isPolyTime_comp (isPolyTime_comp isPolyTime_negRat hf) isPolyTime_negRat)
  convert h using 1
  funext q
  by_cases hq : 0 ≤ q
  · simp [hq,eqn q hq]
  · simp [hq,eqn (-q) (by linarith),inv_neg]
private theorem divP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => f x / h x) := by simpa only [div_eq_mul_inv] using mulP hf (isPolyTime_comp hh inv_cost)
private theorem normalize_cost : IsPolyTime (fun rs : List Row => (graph rs,caps rs)) := by
  have r := isPolyTime_id (α:=Row)
  have a := sndP (fstP r)
  have b := sndP (fstP (sndP r))
  have c := sndP (sndP r)
  have z := isPolyTime_const (α:=Row) (0:ℚ)
  have pos := PivotMachine.ltP z a
  have bin : IsPolyTime binary := by
    convert BoundedMachine.andP pos (PivotMachine.ltP z b) using 1
    funext x; simp [binary]
  have cap : IsPolyTime capTest := by
    convert BoundedMachine.andP pos (PivotMachine.isZ b) using 1
    funext x; simp [capTest]
  have edge : IsPolyTime rowEdge := isPolyTime_pair (fstP (fstP r)) (isPolyTime_pair (fstP (fstP (sndP r)))
    (isPolyTime_pair (divP a b) (divP (isPolyTime_comp c isPolyTime_negRat) b)))
  have ceil := isPolyTime_pair (fstP (fstP r)) (divP c a)
  have input := isPolyTime_id (α:=List Row)
  have ge := isPolyTime_comp (PivotMachine.filterCtx input (isPolyTime_comp isPolyTime_snd bin)) (isPolyTime_map edge)
  have ct := isPolyTime_comp (PivotMachine.filterCtx input (isPolyTime_comp isPolyTime_snd cap)) (isPolyTime_map ceil)
  exact isPolyTime_pair ge ct
theorem classify_cost : IsPolyTime classify := by
  have r := isPolyTime_id (α:=Row)
  have neg : IsPolyTime flip := isPolyTime_pair (fstP (sndP r)) (isPolyTime_pair (fstP r) (sndP (sndP r)))
  have p := isPolyTime_id (α:=RangeDecision.Input)
  have rs := fstP (fstP p)
  have s := sndP (fstP p)
  have q := sndP p
  have f := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp rs normalize_cost) (isPolyTime_pair s q)) raise_cost
  have rev := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp rs (isPolyTime_map neg)) normalize_cost)
    (isPolyTime_pair s (isPolyTime_comp q isPolyTime_negRat))) raise_cost
  exact isPolyTime_pair rev f
theorem endpoints : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H1_R1.H2 :=
  board_of_cost classify_cost
end PinWalk
end

theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H1_R1.H2 := PinWalk.endpoints
