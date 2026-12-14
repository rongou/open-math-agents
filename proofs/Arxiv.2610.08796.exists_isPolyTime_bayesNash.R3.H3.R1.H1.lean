import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1
import Mathlib
-- Step Arxiv.2610.08796.exists_isPolyTime_bayesNash.R3.H3.R1.H1
-- Credit: @amtamasi
/-! Fixed-rational-pressure allocation and exact quota sweep for Shiva Kintali’s algorithm
for Vincent Conitzer’s Bayesian simple security games. Sweep correctness and the marked
contact use Robert Thomas Collins’s companion at 37e6f2f922555172c46ea3e29426e9132cb45d35.
The finite-machine library, Cramer estimates, binary search, and board reduction adapt
paynebrowning’s OMA #35697, #35071 and #35280.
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
end KintaliCramer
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
end PinWalk
end

-- PivotMachine
section
namespace PivotMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem eqN {f h : A → ℕ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x=h x)) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_eqNat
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
end PinWalk
end

-- ProfileCheck
section
namespace BudgetPadding
open Arxiv.«2610.08796» FixedCoverage
open ComplexityTheory PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP lenP andP eqP)
def total (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
theorem total_eq (n : ℕ) (f : ℕ → ℚ) : total n f=∑ j : Fin n, f j.val := by
  rw [total,FlowMachine.range_map,List.sum_ofFn]
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem left {f : A → B} (h : IsPolyTime f) {C : Type} [BitstringEncoding C] :
    IsPolyTime (fun x : A × C => f x.1) := isPolyTime_comp isPolyTime_fst h
theorem sumP {n : A → ℕ} {f : A × ℕ → ℚ} (hn : IsPolyTime (fun x => List.range (n x)))
    (hf : IsPolyTime f) : IsPolyTime (fun x => total (n x) fun i => f (x,i)) :=
  isPolyTime_comp (isPolyTime_mapCtx hn hf) RecoveryMachine.ratSum_poly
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
variable [DecidableEq Record]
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

-- RouteMachine
section
namespace StaticRouting
open Function BigOperators ComplexityTheory BitstringEncoding PolyTimeLib
open BoundedMachine (fstP sndP idsP getP eqP notP)
open Kintali.QuotaSweep.Routing
abbrev Graph := List ℕ
def jump (g : Graph) (v : ℕ) := (0::g)[v]?.getD 0
def ticks (g : Graph) := List.range (g.length+1)
def walk (g : Graph) (u k : ℕ) :=
  (ticks g).foldl (fun s i => if i<k then jump g s else s) u
theorem walk_eq (g : Graph) (u k : ℕ) : walk g u k = (jump g)^[min (g.length+1) k] u := by
  suffices aux : ∀ n, (List.range n).foldl (fun s i => if i<k then jump g s else s) u =
      (jump g)^[min n k] u by exact aux _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    by_cases hn : n<k
    · rw [if_pos hn,min_eq_left hn.le,min_eq_left (show n+1≤k by omega),iterate_succ_apply']
    · rw [if_neg hn,min_eq_right (by omega),min_eq_right (by omega)]
variable {A : Type} [BitstringEncoding A]
theorem prefixedP {g : A → Graph} (hg : IsPolyTime g) : IsPolyTime (fun x => 0::g x) :=
  isPolyTime_comp (g:=fun p : Graph × Graph => p.1 ++ p.2) (isPolyTime_pair (isPolyTime_const [0]) hg) isPolyTime_append
theorem ticksP {g : A → Graph} (hg : IsPolyTime g) : IsPolyTime (fun x => ticks (g x)) := by
  simpa [ticks] using idsP (prefixedP hg)
theorem jumpP {g : A → Graph} {v : A → ℕ} (hg : IsPolyTime g) (hv : IsPolyTime v) :
    IsPolyTime (fun x => jump (g x) (v x)) := getP 0 (prefixedP hg) hv
theorem walkP {g : A → Graph} {u k : A → ℕ} (hg : IsPolyTime g) (hu : IsPolyTime u) (hk : IsPolyTime k) :
    IsPolyTime (fun x => walk (g x) (u x) (k x)) := by
  let step (p : (((Graph × ℕ × ℕ) × ℕ) × ℕ)) :=
    if p.2<p.1.1.2.2 then jump p.1.1.1 p.1.2 else p.1.2
  have c := fstP (isPolyTime_fst (α:=(Graph × ℕ × ℕ) × ℕ) (β:=ℕ))
  have s := sndP (isPolyTime_fst (α:=(Graph × ℕ × ℕ) × ℕ) (β:=ℕ))
  have cond := notP (isPolyTime_comp (isPolyTime_pair (sndP (sndP c)) isPolyTime_snd) isPolyTime_leNat)
  have stepCost : IsPolyTime step := by
    simpa only [step,← decide_not,not_le,decide_eq_true_eq] using isPolyTime_ite cond (jumpP (fstP c) s) s
  have cost := isPolyTime_foldlCtx (fstP (isPolyTime_snd (α:=Graph) (β:=ℕ × ℕ))) stepCost Polynomial.X (by
    intro ctx done rest
    have mem (d : List ℕ) (v : ℕ) : d.foldl (fun s i => step ((ctx,s),i)) v ∈ v::0::ctx.1 := by
      induction d generalizing v with
      | nil => simp
      | cons i ds ih =>
        rw [List.foldl_cons]
        rcases List.mem_cons.mp (ih _) with eqn|h
        · rw [eqn]
          by_cases lt : i<ctx.2.2
          · simp only [step,if_pos lt,jump]
            cases get : (0::ctx.1)[v]? with
            | none => simp
            | some x => exact List.mem_cons_of_mem _ (List.mem_of_getElem? get)
          · simp [step,lt]
        · exact List.mem_cons_of_mem _ h
    have sz := mem done ctx.2.1
    have gb := PinWalk.pair_bits ctx.1 ctx.2
    have ub := PinWalk.pair_bits ctx.2.1 ctx.2.2
    have wb := PinWalk.pair_bits ctx (done++rest)
    change PinWalk.bits ctx = _ at gb
    change PinWalk.bits ctx.2 = _ at ub
    simp only [List.mem_cons] at sz
    change PinWalk.bits _ ≤ Polynomial.eval _ Polynomial.X
    rw [Polynomial.eval_X]
    change _ ≤ PinWalk.bits (ctx,done++rest)
    rcases sz with eqn|eqn|h
    · rw [eqn]; omega
    · rw [eqn]; change 0≤_; omega
    · exact (elem_bitEncode_le_list_bitEncode h).trans (by change PinWalk.bits ctx.1≤_; omega))
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hg (isPolyTime_pair hu hk)) (ticksP hg)) cost
def code {V : Type} {n} (index : V ≃ Fin n) : Option V → ℕ
  | none => 0
  | some v => (index v).val+1
def graph {V : Type} {n} (index : V ≃ Fin n) (next : V → Option V) : Graph :=
  List.ofFn fun i => code index (next (index.symm i))
theorem code_inj {V : Type} {n} (index : V ≃ Fin n) : Function.Injective (code index) := by
  rintro (_|a) (_|b) h <;> simp_all [code]
  exact index.injective (Fin.ext h)
theorem jump_correct {V : Type} {n} (index : V ≃ Fin n) (next : V → Option V) (v) :
    jump (graph index next) (code index v) = code index (advance next v) := by
  cases v with
  | none => rfl
  | some a => simp [jump,graph,code,advance,(index a).isLt]
theorem walk_correct {V : Type} {n} (index : V ≃ Fin n) (next : V → Option V) (u : V) {k} (hk : k≤n+1) :
    walk (graph index next) (code index (some u)) k = code index ((advance next)^[k] (some u)) := by
  rw [walk_eq,show (graph index next).length=n by simp [graph],min_eq_right hk]
  exact ((show Function.Semiconj (code index) (advance next) (jump (graph index next)) from
    fun v => (jump_correct index next v).symm).iterate_right k (some u)).symm
end StaticRouting
end

-- RouteRates
section
namespace StaticRouting
open Function BigOperators ComplexityTheory BitstringEncoding PolyTimeLib
open BoundedMachine (fstP sndP idsP getP eqP notP)
open Kintali.QuotaSweep.Routing
def visits (g : Graph) (seed dest off : ℕ) :=
  !((ticks g).all fun k => !(decide (walk g seed (k+off) = dest)))
def arrivalAt (g : Graph) (a : List ℚ) (k v : ℕ) :=
  BudgetPadding.total g.length fun u => if walk g (u+1) k=v then a[u]?.getD 0 else 0
def outgoing (g : Graph) (a : List ℚ) (v : ℕ) :=
  BudgetPadding.total (g.length+1) fun k => arrivalAt g a k v
variable {A : Type} [BitstringEncoding A]
theorem visitsP {g : A → Graph} {src dst off : A → ℕ} (hg : IsPolyTime g)
    (hs : IsPolyTime src) (hd : IsPolyTime dst) (ho : IsPolyTime off) :
    IsPolyTime (fun x => visits (g x) (src x) (dst x) (off x)) := by
  have add := isPolyTime_comp (isPolyTime_pair isPolyTime_snd (BudgetPadding.left (C:=ℕ) ho)) isPolyTime_addNat
  exact notP (PinWalk.allP (ticksP hg) (notP (eqP (walkP (BudgetPadding.left hg) (BudgetPadding.left hs) add) (BudgetPadding.left hd))))
theorem arrivalP {g : A → Graph} {a : A → List ℚ} {k v : A → ℕ}
    (hg : IsPolyTime g) (ha : IsPolyTime a) (hk : IsPolyTime k) (hv : IsPolyTime v) :
    IsPolyTime (fun x => arrivalAt (g x) (a x) (k x) (v x)) := by
  have i := isPolyTime_snd (α:=A) (β:=ℕ)
  have src := isPolyTime_comp (isPolyTime_pair i (isPolyTime_const 1)) isPolyTime_addNat
  exact BudgetPadding.sumP (idsP hg) (by
    simpa only [decide_eq_true_eq] using isPolyTime_ite (eqP (walkP (BudgetPadding.left hg) src (BudgetPadding.left hk))
      (BudgetPadding.left hv)) (getP (0:ℚ) (BudgetPadding.left ha) i) (isPolyTime_const (0:ℚ)))
theorem outgoingP {g : A → Graph} {a : A → List ℚ} {v : A → ℕ}
    (hg : IsPolyTime g) (ha : IsPolyTime a) (hv : IsPolyTime v) :
    IsPolyTime (fun x => outgoing (g x) (a x) (v x)) :=
  BudgetPadding.sumP (ticksP hg) (arrivalP (BudgetPadding.left hg) (BudgetPadding.left ha) isPolyTime_snd (BudgetPadding.left hv))
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
variable (index : V ≃ Fin n) (next : V → Option V)
def amounts (index : V ≃ Fin n) (q : V → ℚ) := List.ofFn fun i => q (index.symm i)
omit [Fintype V] [DecidableEq V] in
private theorem visits_iff (u v : V) (off : ℕ) (ho : off≤1) :
    visits (graph index next) (code index (some u)) (code index (some v)) off = true ↔
    ∃ k : Fin (n+1), (advance next)^[k.val+off] (some u)=some v := by
  rw [visits,← List.any_eq_not_all_not,List.any_eq_true]
  simp only [ticks,List.mem_range,show (graph index next).length=n by simp [graph],decide_eq_true_eq]
  constructor
  · rintro ⟨k,hk,hit⟩
    exact ⟨⟨k,hk⟩,code_inj index ((walk_correct index next u (by omega : k+off≤n+1)).symm.trans hit)⟩
  · rintro ⟨k,hk⟩
    exact ⟨k.val,k.isLt,(walk_correct index next u (by have h:=k.isLt; omega : k.val+off≤n+1)).trans (congrArg (code index) hk)⟩
theorem cycle_correct (u : V) :
    visits (graph index next) (code index (some u)) (code index (some u)) 1 = cyclic next u := by
  apply Bool.eq_iff_iff.mpr
  rw [visits_iff index next u u 1 le_rfl]
  rw [cyclic,decide_eq_true_eq]
  rw [show Fintype.card (Option V)=n+1 by rw [Fintype.card_option,Fintype.card_congr index,Fintype.card_fin]]
theorem membership_correct (u v : V) :
    visits (graph index next) (code index (some u)) (code index (some v)) 0 = onCycle next u v := by
  apply Bool.eq_iff_iff.mpr
  rw [visits_iff index next u v 0 (by decide)]
  rw [onCycle,decide_eq_true_eq]
  rw [show Fintype.card (Option V)=n+1 by rw [Fintype.card_option,Fintype.card_congr index,Fintype.card_fin]]
  simp only [Nat.add_zero]
theorem arrival_correct (q : V → ℚ) (v : V) {k} (hk : k≤n+1) :
    arrivalAt (graph index next) (amounts index q) k (code index (some v))=arrival next q k v := by
  unfold arrivalAt
  rw [show (graph index next).length=n by simp [graph],BudgetPadding.total_eq]
  unfold arrival
  apply Fintype.sum_equiv index.symm
  intro i
  have walkEq := walk_correct index next (index.symm i) hk
  rw [show code index (some (index.symm i))=i.val+1 by simp [code]] at walkEq
  change (if walk (graph index next) (i.val+1) k=code index (some v) then _ else _) = _
  rw [walkEq]
  simp [code_inj index |>.eq_iff,amounts,i.isLt]
theorem outgoing_correct (q : V → ℚ) (v : V) :
    outgoing (graph index next) (amounts index q) (code index (some v))=pathRate next q v := by
  unfold outgoing pathRate
  rw [show (graph index next).length=n by simp [graph],BudgetPadding.total_eq,
    Fintype.card_option,Fintype.card_congr index,Fintype.card_fin,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  exact arrival_correct index next q v k.isLt.le
end StaticRouting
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

-- RouteBranch
section
namespace StaticRouting
open Kintali.QuotaSweep Kintali.QuotaSweep.Book
open ComplexityTheory BitstringEncoding PolyTimeLib
open BoundedMachine (fstP sndP eqP getP)
def seedCode (g : Graph) (order : List ℕ) :=
  ((order.filter fun b => visits g b b 1)[0]?).getD 0
def speedCode (g : Graph) (order : List ℕ) : ℚ := if seedCode g order=0 then 1 else 0
def flowCode (g : Graph) (order : List ℕ) (a : List ℚ) (v : ℕ) : ℚ :=
  if seedCode g order=0 then outgoing g a v else if visits g (seedCode g order) v 0 then 1 else 0
variable {A : Type} [BitstringEncoding A]
theorem seedP {g : A → Graph} {order : A → List ℕ} (hg : IsPolyTime g) (ho : IsPolyTime order) :
    IsPolyTime (fun x => seedCode (g x) (order x)) :=
  getP 0 (PivotMachine.filterCtx ho (visitsP (BudgetPadding.left hg) isPolyTime_snd isPolyTime_snd (isPolyTime_const 1))) (isPolyTime_const 0)
theorem speedP {g : A → Graph} {order : A → List ℕ} (hg : IsPolyTime g) (ho : IsPolyTime order) :
    IsPolyTime (fun x => speedCode (g x) (order x)) := by
  simpa only [speedCode,decide_eq_true_eq] using isPolyTime_ite (eqP (seedP hg ho) (isPolyTime_const 0))
    (isPolyTime_const (1:ℚ)) (isPolyTime_const 0)
theorem flowP {g : A → Graph} {order : A → List ℕ} {a : A → List ℚ} {v : A → ℕ}
    (hg : IsPolyTime g) (ho : IsPolyTime order) (ha : IsPolyTime a) (hv : IsPolyTime v) :
    IsPolyTime (fun x => flowCode (g x) (order x) (a x) (v x)) := by
  have s := seedP hg ho
  simpa only [flowCode,decide_eq_true_eq] using isPolyTime_ite (eqP s (isPolyTime_const 0)) (outgoingP hg ha hv)
    (isPolyTime_ite (visitsP hg s hv (isPolyTime_const 0)) (isPolyTime_const (1:ℚ)) (isPolyTime_const 0))
variable {B S E : Type} [DecidableEq B] [DecidableEq S] [DecidableEq E] [Fintype B] [Fintype S]
variable {n : ℕ} (idx : Vertex B S ≃ Fin n) (K : Book B S E) (x : Record B S E → ℚ)
def orderCodes (idx : Vertex B S ≃ Fin n) (K : Book B S E) :=
  K.buyerOrder.map fun b => code idx (some (.inl b))
theorem seed_correct :
    seedCode (graph idx (K.next x)) (orderCodes idx K) =
      code idx ((K.cycleBuyer x).map Sum.inl) := by
  unfold seedCode orderCodes cycleBuyer
  induction K.buyerOrder with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.filter_cons,cycle_correct,List.find?_cons]
    cases Routing.cyclic (K.next x) (Sum.inl b) <;> simp [ih]
theorem speed_correct : speedCode (graph idx (K.next x)) (orderCodes idx K)=K.speed x := by
  rw [speedCode,seed_correct,speed,hasCycle]
  cases K.cycleBuyer x <;> simp [code]
theorem flow_correct (rate : S → ℚ) (v : Vertex B S) :
    flowCode (graph idx (K.next x)) (orderCodes idx K) (amounts idx (injection rate)) (code idx (some v)) =
      K.through x rate v := by
  rw [flowCode,seed_correct,through,hasCycle,aroundCycle]
  cases h : K.cycleBuyer x with
  | none => simpa [code] using outgoing_correct idx (K.next x) (injection rate) v
  | some b =>
    simp only [Option.map_some,Option.isSome_some,↓reduceIte]
    rw [if_neg (show code idx (some (.inl b))≠0 by simp [code])]
    simp only [membership_correct,Routing.around]
end StaticRouting
end

-- EventArithmetic
section
namespace StaticRouting
open KintaliPolyExt ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP getP idsP eqP)
open BudgetPadding (left)
abbrev Port := ℕ × ℕ
abbrev Network := (Graph × List ℕ × List ℚ) × (List Port × List Port)
abbrev RawFrame := Network × (ℚ × (ℚ × List ℚ))
def via (net : Network) (v : ℕ) := flowCode net.1.1 net.1.2.1 net.1.2.2 v
def holding (z : RawFrame) (i : ℕ) := z.2.2.2[i]?.getD 0
def candidates (z : RawFrame) :=
  (if seedCode z.1.1.1 z.1.1.2.1=0 then [z.2.1-z.2.2.1] else []) ++
  ((z.1.2.1.filter fun p => decide (0<via z.1 p.1)).map fun p => holding z p.2 / via z.1 p.1)
def minimum (xs : List ℚ) := xs.foldl min (xs[0]?.getD 0)
def duration (z : RawFrame) := minimum (candidates z)
def sumPorts (net : Network) (ps : List Port) (r : ℕ) :=
  (ps.map fun p => if p.2=r then via net p.1 else 0).sum
def moved (z : RawFrame) (r : ℕ) :=
  holding z r + duration z * (sumPorts z.1 z.1.2.2 r - sumPorts z.1 z.1.2.1 r)
def numericEvent (z : RawFrame) : ℚ × List ℚ :=
  if z.2.2.1 < z.2.1 then
    (z.2.2.1 + duration z * speedCode z.1.1.1 z.1.1.2.1, (List.range z.2.2.2.length).map (moved z))
  else z.2.2
variable {A : Type} [BitstringEncoding A]
theorem viaP {n : A → Network} {v : A → ℕ} (hn : IsPolyTime n) (hv : IsPolyTime v) :
    IsPolyTime (fun p => via (n p) (v p)) :=
  flowP (fstP (fstP hn)) (fstP (sndP (fstP hn))) (sndP (sndP (fstP hn))) hv
def posInv (q : ℚ) : ℚ := ((q.den:ℤ):ℚ)/(q.num.toNat:ℚ)
theorem posInvP : IsPolyTime posInv :=
  isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ))
    (isPolyTime_pair (isPolyTime_comp isPolyTime_ratDen isPolyTime_natToInt)
      (isPolyTime_comp isPolyTime_ratNum isPolyTime_intToNat)) isPolyTime_divIntRat
theorem posInv_eq {q : ℚ} (h : 0<q) : posInv q=q⁻¹ := by
  have hn := Rat.num_nonneg.mpr h.le
  have eqn : (q.num.toNat:ℚ)=(q.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
  calc
    _ = (q.den:ℚ)/(q.num:ℚ) := by simp [posInv,eqn]
    _ = ((q.num:ℚ)/q.den)⁻¹ := (inv_div _ _).symm
    _ = q⁻¹ := by rw [Rat.num_div_den]
theorem candidatesP : IsPolyTime candidates := by
  let z := isPolyTime_id (α:=RawFrame)
  have n := fstP z
  have hi := fstP (sndP z)
  have t := fstP (sndP (sndP z))
  have xs := sndP (sndP (sndP z))
  have a := seedP (fstP (fstP n)) (fstP (sndP (fstP n)))
  have sub := isPolyTime_comp (isPolyTime_pair hi t) isPolyTime_subRat
  have first := isPolyTime_ite (eqP a (isPolyTime_const 0)) (isPolyTime_comp sub isPolyTime_singleton) (isPolyTime_const ([] : List ℚ))
  have p := isPolyTime_snd (α:=RawFrame) (β:=Port)
  have speed := viaP (left n) (fstP p)
  have eligible := PivotMachine.filterCtx (fstP (sndP n)) (PivotMachine.ltP (isPolyTime_const 0) speed)
  have m := getP (0:ℚ) (left xs) (sndP p)
  have rest := isPolyTime_mapCtx eligible (PinWalk.mulP m (isPolyTime_comp speed posInvP))
  have cost := isPolyTime_comp (g:=fun p : List ℚ × List ℚ => p.1++p.2) (isPolyTime_pair first rest) isPolyTime_append
  convert cost using 1
  funext f
  unfold candidates
  simp only [decide_eq_true_eq]
  congr 1
  apply List.map_congr_left
  intro p hp
  have positive := of_decide_eq_true (List.mem_filter.mp hp).2
  change holding f p.2 / via f.1 p.1 = holding f p.2 * posInv (via f.1 p.1)
  rw [posInv_eq positive,div_eq_mul_inv]
private theorem min_mem (xs : List ℚ) (a : ℚ) : xs.foldl min a ∈ a::xs := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp (ih (min a b)) with eqn|mem
    · rw [eqn]; rcases le_total a b with h|h
      · simp [min_eq_left h]
      · simp [min_eq_right h]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
theorem minimumP : IsPolyTime minimum := by
  have prev := sndP (isPolyTime_fst (α:=ℚ × ℚ) (β:=ℚ))
  have new := isPolyTime_snd (α:=ℚ × ℚ) (β:=ℚ)
  have step : IsPolyTime (fun p : (ℚ × ℚ) × ℚ => min p.1.2 p.2) := by
    simpa only [min_def,decide_eq_true_eq] using isPolyTime_ite (PinWalk.ratLeP prev new) prev new
  have cost := isPolyTime_foldlCtx (isPolyTime_id (α:=ℚ)) step Polynomial.X (by
    intro a pre tail
    rw [Polynomial.eval_X]
    change PinWalk.bits (pre.foldl min a)≤PinWalk.bits (a,pre++tail)
    rw [PinWalk.pair_bits]
    rcases List.mem_cons.mp (min_mem pre a) with h|h
    · rw [h]; omega
    · have b : PinWalk.bits (pre.foldl min a)≤PinWalk.bits (pre++tail) := elem_bitEncode_le_list_bitEncode (List.mem_append_left tail h)
      omega)
  exact isPolyTime_comp (g:=fun p : ℚ × List ℚ => p.2.foldl min p.1) (isPolyTime_pair (getP (0:ℚ) (isPolyTime_id (α:=List ℚ)) (isPolyTime_const 0)) isPolyTime_id) cost
theorem sumPortsP {n : A → Network} {ps : A → List Port} {r : A → ℕ}
    (hn : IsPolyTime n) (hp : IsPolyTime ps) (hr : IsPolyTime r) :
    IsPolyTime (fun a => sumPorts (n a) (ps a) (r a)) := by
  have p := isPolyTime_snd (α:=A) (β:=Port)
  have vals := isPolyTime_mapCtx hp (isPolyTime_ite (eqP (sndP p) (left hr)) (viaP (left hn) (fstP p)) (isPolyTime_const (0:ℚ)))
  simpa only [sumPorts,decide_eq_true_eq] using isPolyTime_comp vals RecoveryMachine.ratSum_poly
theorem numericEventP : IsPolyTime numericEvent := by
  let z := isPolyTime_id (α:=RawFrame)
  have n := fstP z
  have t := fstP (sndP (sndP z))
  have xs := sndP (sndP (sndP z))
  have d : IsPolyTime duration := isPolyTime_comp (g:=minimum) candidatesP minimumP
  have speed := speedP (fstP (fstP n)) (fstP (sndP (fstP n)))
  have newT := isPolyTime_comp (isPolyTime_pair t (PinWalk.mulP d speed)) isPolyTime_addRat
  have i := isPolyTime_snd (α:=RawFrame) (β:=ℕ)
  have loss := sumPortsP (left n) (left (fstP (sndP n))) i
  have gain := sumPortsP (left n) (left (sndP (sndP n))) i
  have rate := isPolyTime_comp (isPolyTime_pair gain loss) isPolyTime_subRat
  have update := isPolyTime_comp (isPolyTime_pair (getP (0:ℚ) (left xs) i) (PinWalk.mulP (left d) rate)) isPolyTime_addRat
  have table := isPolyTime_mapCtx (idsP xs) update
  convert isPolyTime_ite (PivotMachine.ltP t (fstP (sndP z))) (isPolyTime_pair newT table) (sndP (sndP z)) using 1
  funext f
  by_cases more : f.2.2.1<f.2.1 <;> simp [numericEvent,moved,holding,BoundedMachine.get,more]
end StaticRouting
end

-- QuotaComparison
section
namespace QuotaComparison
open BigOperators
variable {E L R : Type} [Fintype E] [Fintype L] [Fintype R]
  [DecidableEq L] [DecidableEq R]
def used (side : E → L) (f : E → ℚ) (u : L) := ∑ e, if side e=u then f e else 0
def Reject (side : E → L) (rank : E → ℕ) (cap : L → ℚ) (f : E → ℚ) (e : E) :=
  used side f (side e)=cap (side e) ∧ ∀ d, side d=side e → rank e<rank d → f d=0
def Stable (l : E → L) (r : E → R) (br sr : E → ℕ) (a : L → ℚ) (b : R → ℚ) (x : E → ℚ) :=
  (∀ e, 0≤x e) ∧ (∀ i, used l x i≤a i) ∧ (∀ j, used r x j≤b j) ∧
    ∀ e, Reject l br a x e ∨ Reject r sr b x e
def Strict (side : E → L) (rank : E → ℕ) := ∀ e d, side e=side d → rank e=rank d → e=d
omit [Fintype L] in
private theorem opposite {s : E → L} {rank : E → ℕ} (strict : Strict s rank)
    {a b : L → ℚ} {x y : E → ℚ} (xn : ∀ e, 0≤x e) (yn : ∀ e, 0≤y e)
    {i j : E} (same : s i=s j) (gain : x i<y i) (loss : y j<x j)
    (atX : Reject s rank a x i) : ¬Reject s rank b y j := by
  intro atY
  rcases lt_trichotomy (rank i) (rank j) with lt|eq|gt
  · have zero := atX.2 j same.symm lt
    linarith only [zero,loss,yn j]
  · have eqn := strict i j same eq
    subst j
    exact (not_lt_of_ge gain.le) loss
  · have zero := atY.2 i same gt
    linarith only [zero,gain,xn i]
private theorem sum_used (s : E → L) (f : E → ℚ) (P : L → Prop) [DecidablePred P] :
    (∑ i, if P i then used s f i else 0) = ∑ e, if P (s e) then f e else 0 := by
  classical
  calc
    _ = ∑ i, ∑ e, if s e=i then (if P i then f e else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : P i <;> simp [h,used]
    _ = _ := by rw [Finset.sum_comm]; simp
/-- If left capacities weakly decrease and right capacities weakly increase,
every left endpoint's unused balance weakly decreases, for any stable choices. -/
theorem outside_mono {l : E → L} {r : E → R} {br sr : E → ℕ}
    (bl : Strict l br) (sl : Strict r sr)
    {a A : L → ℚ} {b B : R → ℚ} {x y : E → ℚ}
    (hx : Stable l r br sr a b x) (hy : Stable l r br sr A B y)
    (ac : ∀ i, A i ≤ a i) (bc : ∀ j, b j ≤ B j) (i₀ : L) :
    A i₀-used l y i₀ ≤ a i₀-used l x i₀ := by
  classical
  by_contra! bad
  let buyers (i : L) := (i=i₀) ∨ ∃ e, l e=i ∧ x e<y e ∧ Reject l br a x e
  let sites (j : R) := ∃ e, r e=j ∧ y e<x e ∧ Reject r sr B y e
  have smaller : used l y i₀ < used l x i₀ := by linarith only [bad,ac i₀]
  have short : used l y i₀ < A i₀ := by linarith only [bad,hx.2.1 i₀]
  have buyers_le i (hi : buyers i) : used l y i ≤ used l x i := by
    rcases hi with h|⟨e,h,_,rej⟩
    · exact h ▸ smaller.le
    · subst i; exact (hy.2.1 _).trans ((ac _).trans_eq rej.1.symm)
  have sites_ge j (hj : sites j) : used r x j ≤ used r y j := by
    obtain ⟨e,eqn,_,rej⟩ := hj
    subst j; exact (hx.2.2.1 _).trans ((bc _).trans_eq rej.1.symm)
  have lost e (h : y e<x e) (left : buyers (l e)) : sites (r e) := by
    apply Exists.intro e
    refine ⟨rfl,h,(hy.2.2.2 e).resolve_left ?_⟩
    rcases left with atBase|⟨d,hd,hg,reject⟩
    · intro reject
      exact short.ne (by simpa only [atBase] using reject.1)
    · exact opposite bl hx.1 hy.1 hd hg h reject
  have gained e (h : x e<y e) (right : sites (r e)) : buyers (l e) := by
    obtain ⟨d,hd,hl,reject⟩ := right
    exact Or.inr ⟨e,rfl,h,(hx.2.2.2 e).resolve_right (opposite sl hy.1 hx.1 hd hl h reject)⟩
  have inequality : (∑ e, if sites (r e) then y e-x e else 0) ≤
      ∑ e, if buyers (l e) then y e-x e else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases a' : buyers (l e) <;> by_cases b' : sites (r e) <;> simp [a',b']
    · exact le_of_not_gt (fun h => b' (lost e h a'))
    · exact le_of_not_gt (fun h => a' (gained e h b'))
  have leftneg : (∑ i, if buyers i then used l y i else 0) < ∑ i, if buyers i then used l x i else 0 := by
    apply Finset.sum_lt_sum
    · intro i _; by_cases hb : buyers i <;> simp [hb,buyers_le i]
    · exact ⟨i₀,Finset.mem_univ _,by simpa [buyers] using smaller⟩
  have rightpos : (∑ j, if sites j then used r x j else 0) ≤ ∑ j, if sites j then used r y j else 0 := by
    apply Finset.sum_le_sum
    intro j _; by_cases hs : sites j <;> simp [hs,sites_ge j]
  rw [sum_used,sum_used] at leftneg rightpos
  have split (P : E → Prop) [DecidablePred P] :
      (∑ e, if P e then y e-x e else 0) =
      (∑ e, if P e then y e else 0) - ∑ e, if P e then x e else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _; by_cases h : P e <;> simp [h]
  rw [split,split] at inequality
  linarith
end QuotaComparison
end

-- QuotaSensitivity
section
namespace QuotaComparison
open BigOperators
variable {E L R : Type} [Fintype E] [Fintype L] [Fintype R]
  [DecidableEq L] [DecidableEq R]
omit [Fintype L] [Fintype R] in
theorem swap {l : E → L} {r : E → R} {br sr a b x} (h : Stable l r br sr a b x) :
    Stable r l sr br b a x :=
  ⟨h.1,h.2.2.1,h.2.1,fun e => (h.2.2.2 e).symm⟩
def purchase (l : E → L) (selected : L → Bool) (x : E → ℚ) :=
  ∑ i, if selected i then used l x i else 0
theorem purchase_edges (l : E → L) (sel : L → Bool) (x : E → ℚ) :
    purchase l sel x = ∑ e, if sel (l e) then x e else 0 := by
  classical
  unfold purchase
  calc
    _ = ∑ i, ∑ e, if l e=i then (if sel i then x e else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      cases sel i <;> simp [used]
    _ = _ := by rw [Finset.sum_comm]; simp
theorem sum_balance (l : E → L) (x : E → ℚ) : ∑ i, used l x i = ∑ e, x e := by
  simpa [purchase] using purchase_edges l (fun _ => true) x
theorem pressure_sensitivity {l : E → L} {r : E → R} {br sr : E → ℕ}
    (bl : Strict l br) (sl : Strict r sr) {a : L → ℚ} {rate : R → ℚ}
    (hr : ∀ j, 0≤rate j) {s t : ℚ} (hst : s≤t) {x y : E → ℚ}
    (hx : Stable l r br sr a (fun j => s*rate j) x)
    (hy : Stable l r br sr a (fun j => t*rate j) y) (sel : L → Bool) :
    0 ≤ purchase l sel y - purchase l sel x ∧
    purchase l sel y - purchase l sel x ≤ (t-s)*(∑ j,rate j) := by
  have increase (j : R) := mul_le_mul_of_nonneg_right hst (hr j)
  have buyers (i : L) : 0 ≤ used l y i - used l x i := by
    have h := outside_mono bl sl hx hy (fun _ => le_rfl) increase i
    linarith
  have sites (j : R) : used r y j - used r x j ≤ (t-s)*rate j := by
    have h := outside_mono sl bl (swap hy) (swap hx) increase (fun _ => le_rfl) j
    linarith
  have diff : purchase l sel y - purchase l sel x =
      ∑ i, if sel i then used l y i - used l x i else 0 := by
    unfold purchase
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : sel i <;> simp
  rw [diff]
  constructor
  · exact Finset.sum_nonneg fun i _ => by cases sel i <;> simp [buyers]
  · calc
      _ ≤ ∑ i, (used l y i-used l x i) := by
        apply Finset.sum_le_sum
        intro i _; cases sel i <;> simp [buyers]
      _ = ∑ j, (used r y j-used r x j) := by simp only [Finset.sum_sub_distrib,sum_balance]
      _ ≤ ∑ j, (t-s)*rate j := Finset.sum_le_sum fun j _ => sites j
      _ = _ := (Finset.mul_sum ..).symm
theorem private_unique {l : E → L} {r : E → R} {br sr : E → ℕ}
    (bl : Strict l br) (sl : Strict r sr) {a : L → ℚ} {rate : R → ℚ}
    (hr : ∀ j, 0≤rate j) {t : ℚ} {x y : E → ℚ}
    (hx : Stable l r br sr a (fun j => t*rate j) x)
    (hy : Stable l r br sr a (fun j => t*rate j) y) (sel : L → Bool) :
    purchase l sel x = purchase l sel y := by
  have h := pressure_sensitivity bl sl hr (le_refl t) hx hy sel
  linarith [h.1,h.2]
end QuotaComparison
end

-- QuotaMarket
section
namespace QuotaMarket
open QuotaComparison BigOperators ComplexityTheory BitstringEncoding PolyTimeLib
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
def supplyAt (z : Input) (i : Fin (buys z).length) := (buys z).get i
def rateAt (z : Input) (j : Fin (rates z).length) := (rates z).get j
def privateAt (z : Input) (i : Fin (buys z).length) := decide (z.1 ≤ i.val)
structure Valid (z : Input) : Prop where
  buys_pos : ∀ a ∈ buys z, 0<a
  sites_pos : ∀ d ∈ rates z, 0<d
  indices : ∀ e : Edge z, buyer z e<(buys z).length ∧ site z e<(rates z).length
  prefs : ∀ i j : Edge z, i≠j → buyer z i=buyer z j → rank z i≠rank z j ∧ buyer z i<z.1
  pos : 0<target z
  high : target z < ∑ e : Edge z, if z.1≤buyer z e then (buys z)[buyer z e]?.getD 0 else 0
def l {z} (h : Valid z) (e : Edge z) : Fin (buys z).length := ⟨buyer z e,(h.indices e).1⟩
def r {z} (h : Valid z) (e : Edge z) : Fin (rates z).length := ⟨site z e,(h.indices e).2⟩
def edgeVal {z : Input} (a : List ℚ) (e : Edge z) := a[e.val]?.getD 0
def Good {z : Input} (h : Valid z) (t : ℚ) (x : Edge z → ℚ) :=
  Stable (l h) (r h) (rank z) Fin.val (supplyAt z) (fun j => t*rateAt z j) x
theorem strict_left {z : Input} (h : Valid z) : Strict (l h) (rank z) := by
  intro i j eqn same
  by_contra ne
  exact (h.prefs i j ne (congrArg Fin.val eqn)).1 same
theorem strict_right {z : Input} (h : Valid z) : Strict (r h) Fin.val :=
  fun _ _ _ eqn => Fin.ext eqn
theorem nonneg {z : Input} (h : Valid z) (j) : 0≤rateAt z j :=
  (h.sites_pos _ (List.get_mem ..)).le
theorem edge_le_used {E L : Type} [Fintype E] [DecidableEq L] (s : E → L) {x : E → ℚ}
    (nn : ∀ e, 0≤x e) (e : E) : x e≤used s x (s e) := by
  have a := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun d => if s d=s e then x d else 0) (fun d _ => by split <;> simp_all) (Finset.mem_univ e)
  simpa [used] using a
def L (z : Input) := PinWalk.bits z
def B (z : Input) := 2^(L z)
def U (z : Input) := 4*(B z)^3
private theorem lengths (z : Input) :
    PinWalk.bits (buys z)≤L z ∧ PinWalk.bits (rates z)≤L z ∧
    PinWalk.bits (bids z)≤L z ∧ PinWalk.bits (target z)≤L z := by
  rcases z with ⟨k,bs,ss,es,T⟩
  simp only [buys,rates,bids,target,L,PinWalk.pair_bits]
  omega
theorem size (z : Input) : (bids z).length≤L z := (list_length_le_bitEncode_length _).trans (lengths z).2.2.1
theorem supply_size (z : Input) (i) : PinWalk.Height (supplyAt z i) (L z) :=
  PinWalk.height_mono (PinWalk.height_bits _) ((elem_bitEncode_le_list_bitEncode (List.get_mem ..)).trans (lengths z).1)
theorem rate_size (z : Input) (j) : PinWalk.Height (rateAt z j) (L z) :=
  PinWalk.height_mono (PinWalk.height_bits _) ((elem_bitEncode_le_list_bitEncode (List.get_mem ..)).trans (lengths z).2.1)
theorem target_size (z : Input) : PinWalk.Height (target z) (L z) :=
  PinWalk.height_mono (PinWalk.height_bits _) (lengths z).2.2.2
theorem supply_le (z : Input) (i) : supplyAt z i ≤ (B z:ℚ) := by
  let a := supplyAt z i
  have n := (supply_size z i).1
  have up : (a.num:ℚ) ≤ B z := by
    exact_mod_cast (Int.le_natAbs (a:=a.num)).trans (Int.ofNat_le.mpr n)
  change a ≤ (B z:ℚ)
  rw [← Rat.num_div_den a]
  apply (div_le_iff₀ (by exact_mod_cast a.den_pos)).mpr
  have b0 : 0 ≤ (B z:ℚ) := Nat.cast_nonneg _
  have d1 : (1:ℚ) ≤ a.den := by exact_mod_cast a.den_pos
  nlinarith only [up,mul_nonneg b0 (sub_nonneg.mpr d1)]
theorem rate_lower {z : Input} (h : Valid z) (j) : (1:ℚ)≤(B z:ℚ)*rateAt z j := by
  let d := rateAt z j
  have pos : 0<d := h.sites_pos _ (List.get_mem ..)
  have n : 1≤d.num := Rat.num_pos.mpr pos
  have den : (d.den:ℚ) ≤ B z := by exact_mod_cast (rate_size z j).2
  have one : (1:ℚ)≤(d.num:ℚ) := by exact_mod_cast n
  change 1≤(B z:ℚ)*d
  rw [← Rat.num_div_den d,← mul_div_assoc]
  apply (le_div_iff₀ (by exact_mod_cast d.den_pos)).mpr
  nlinarith only [den,mul_nonneg (Nat.cast_nonneg (α:=ℚ) (B z)) (sub_nonneg.mpr one)]
theorem edge_bound {z : Input} {h : Valid z} {t x} (ok : Good h t x) (e : Edge z) : x e≤B z :=
  ((edge_le_used _ ok.1 e).trans (ok.2.1 _)).trans (supply_le z _)
theorem purchase_zero {z : Input} {h : Valid z} {x} (ok : Good h 0 x) :
    purchase (l h) (privateAt z) x=0 := by
  have zero (e : Edge z) : x e=0 := le_antisymm
    ((edge_le_used _ ok.1 e).trans (by simpa using ok.2.2.1 (r h e))) (ok.1 e)
  simp [purchase_edges,zero]
theorem end_purchase {z : Input} {h : Valid z} {x} (ok : Good h (U z) x) :
    target z < purchase (l h) (privateAt z) x := by
  have eb := edge_bound ok
  have bpos : 0<(B z:ℚ) := by exact_mod_cast Nat.two_pow_pos _
  have nb : (bids z).length≤B z := (size z).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have slack j : used (r h) x j < (U z:ℚ)*rateAt z j := by
    have le : used (r h) x j ≤ (∑ _ : Edge z, (B z:ℚ)) := by
      apply Finset.sum_le_sum
      intro e _; split <;> first | exact eb _ | exact bpos.le
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at le
    have below := mul_le_mul_of_nonneg_right (show ((bids z).length:ℚ)≤B z by exact_mod_cast nb) bpos.le
    have last := mul_le_mul_of_nonneg_left (rate_lower h j) (mul_nonneg bpos.le bpos.le)
    simp only [U,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    nlinarith only [le,below,last,mul_pos bpos bpos]
  rw [purchase_edges]
  apply h.high.trans_eq
  apply Finset.sum_congr rfl
  intro e _
  by_cases priv : z.1≤buyer z e
  · have full := ((ok.2.2.2 e).resolve_right (fun no => (slack _).ne no.1)).1
    have alone : used (l h) x (l h e) = x e := by
      unfold used
      rw [Finset.sum_eq_single e]
      · simp
      · intro k _ ne
        have diff : l h k≠l h e := by
          intro eqn
          have orig := congrArg Fin.val eqn
          have lt := (h.prefs e k (Ne.symm ne) orig.symm).2
          omega
        simp [diff]
      · simp
    simp only [privateAt,l,priv,decide_true,if_true]
    rw [← alone,full]
    simp [supplyAt,l,List.getElem?_eq_getElem (h.indices e).1]
  · simp [privateAt,l,priv]
end QuotaMarket
end

-- QuotaFace
section
namespace QuotaComparison
open BigOperators
variable {n u v : ℕ}
structure Rule (n : ℕ) where
  first : ℤ
  mult : ℤ
  keep : Fin n → Bool
  rhs : ℤ
def Rule.coeff (r : Rule n) : Fin (n+1) → ℤ :=
  Fin.cases r.first (fun e => if r.keep e then r.mult else 0)
def Rule.test (r : Rule n) (t : ℚ) (x : Fin n → ℚ) :=
  (r.first:ℚ)*(-t) + (r.mult:ℚ)*(∑ e, if r.keep e then x e else 0) ≤ r.rhs
def Rule.neg (r : Rule n) : Rule n := ⟨-r.first,-r.mult,r.keep,-r.rhs⟩
def Rule.rev (r : Rule n) (t : ℚ) (x : Fin n → ℚ) :=
  (r.rhs:ℚ) ≤ (r.first:ℚ)*(-t) + (r.mult:ℚ)*(∑ e, if r.keep e then x e else 0)
theorem neg_test (r : Rule n) (t x) : r.neg.test t x ↔ r.rev t x := by
  unfold Rule.test Rule.rev Rule.neg
  push_cast
  constructor <;> intro h <;> nlinarith only [h]
theorem rule_dot {K : Type} [Field K] [CharZero K] (r : Rule n) (z : Fin (n+1) → K) :
    (∑ j, (r.coeff j : K)*z j) =
      (r.first:K)*z 0 + (r.mult:K)*(∑ e, if r.keep e then z e.succ else 0) := by
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  cases h : r.keep e <;> simp [Rule.coeff,h]
def emptyRule : Rule n := ⟨0,0,fun _ => false,0⟩
def timeLo : Rule n := ⟨1,0,fun _ => false,0⟩
def timeHi (U : ℕ) : Rule n := ⟨-1,0,fun _ => false,U⟩
def edge (i : Fin n) (b : ℤ) : Rule n := ⟨0,1,fun e => decide (e=i),b⟩
def supply (s : Fin n → Bool) (a : ℚ) : Rule n := ⟨0,a.den,s,a.num⟩
def quota (s : Fin n → Bool) (d : ℚ) : Rule n := ⟨d.num,d.den,s,0⟩
private theorem mul_den (a : ℚ) : (a.den:ℚ)*a=a.num := by
  conv_lhs => rhs; rw [← Rat.num_div_den a]
  field_simp
@[simp] theorem supply_test (s : Fin n → Bool) (a t x) :
    (supply s a).test t x ↔ (∑ e, if s e then x e else 0) ≤ a := by
  simp only [Rule.test,supply,Int.cast_zero,zero_mul,zero_add,Int.cast_natCast]
  rw [← mul_den a]
  exact mul_le_mul_iff_right₀ (by exact_mod_cast a.den_pos)
@[simp] theorem supply_rev (s : Fin n → Bool) (a t x) :
    (supply s a).rev t x ↔ a ≤ ∑ e, if s e then x e else 0 := by
  simp only [Rule.rev,supply,Int.cast_zero,zero_mul,zero_add,Int.cast_natCast]
  rw [← mul_den a]
  exact mul_le_mul_iff_right₀ (by exact_mod_cast a.den_pos)
@[simp] theorem quota_test (s : Fin n → Bool) (a t x) :
    (quota s a).test t x ↔ (∑ e, if s e then x e else 0) ≤ t*a := by
  simp only [Rule.test,quota,Int.cast_natCast,Int.cast_zero]
  rw [← mul_den a,← mul_le_mul_iff_right₀ (a:= (a.den:ℚ)) (by exact_mod_cast a.den_pos) (b:= ∑ e, if s e then x e else 0) (c:=t*a)]
  rw [show (a.den:ℚ)*a*(-t) = -((a.den:ℚ)*(t*a)) by ring]
  rw [add_comm,← sub_eq_add_neg,sub_nonpos]
  exact Iff.rfl
@[simp] theorem quota_rev (s : Fin n → Bool) (a t x) :
    (quota s a).rev t x ↔ t*a ≤ ∑ e, if s e then x e else 0 := by
  simp only [Rule.rev,quota,Int.cast_natCast,Int.cast_zero]
  rw [← mul_den a,← mul_le_mul_iff_right₀ (a:= (a.den:ℚ)) (by exact_mod_cast a.den_pos) (b:=t*a) (c:= ∑ e, if s e then x e else 0)]
  rw [show (a.den:ℚ)*a*(-t) = -((a.den:ℚ)*(t*a)) by ring]
  rw [add_comm,← sub_eq_add_neg,sub_nonneg]
  exact Iff.rfl
inductive Row (n u v : ℕ)
  | lo | hi | low (e : Fin n) | high (e : Fin n) | zero (e : Fin n)
  | buy (i : Fin u) | buyEq (i : Fin u) | site (j : Fin v) | siteEq (j : Fin v)
  | target
  deriving DecidableEq, Fintype
structure Face (n u v : ℕ) where
  l : Fin n → Fin u
  r : Fin n → Fin v
  a : Fin u → ℚ
  d : Fin v → ℚ
  selected : Fin u → Bool
  T : ℚ
  U : ℕ
  x : Fin n → ℚ
  t : ℚ
def Face.rule (f : Face n u v) : Row n u v → Rule n
  | .lo => timeLo
  | .hi => timeHi f.U
  | .low e => (edge e 0).neg
  | .high e => edge e f.U
  | .zero e => if f.x e=0 then edge e 0 else emptyRule
  | .buy i => supply (fun e => decide (f.l e=i)) (f.a i)
  | .buyEq i => if used f.l f.x i=f.a i then (supply (fun e => decide (f.l e=i)) (f.a i)).neg else emptyRule
  | .site j => quota (fun e => decide (f.r e=j)) (f.d j)
  | .siteEq j => if used f.r f.x j=f.t*f.d j then (quota (fun e => decide (f.r e=j)) (f.d j)).neg else emptyRule
  | .target => supply (fun e => f.selected (f.l e)) f.T
def Face.OK (f : Face n u v) (t : ℚ) (x : Fin n → ℚ) := ∀ k, (f.rule k).test t x
@[simp] theorem simple_empty (t x) : (emptyRule (n:=n)).test t x := by simp [Rule.test,emptyRule]
@[simp] theorem simple_lo (t x) : (timeLo (n:=n)).test t x ↔ 0≤t := by simp [Rule.test,timeLo]
@[simp] theorem simple_hi (U t x) : (timeHi (n:=n) U).test t x ↔ t≤U := by simp [Rule.test,timeHi]
@[simp] theorem simple_edge (e : Fin n) (b t x) : (edge e b).test t x ↔ x e≤b := by simp [Rule.test,edge]
@[simp] theorem simple_edge_rev (e : Fin n) (b t x) : (edge e b).rev t x ↔ (b:ℚ)≤x e := by simp [Rule.rev,edge]
theorem Face.initial (f : Face n u v) {br sr} (h : Stable f.l f.r br sr f.a (fun j => f.t*f.d j) f.x)
    (time : 0≤f.t ∧ f.t≤f.U) (cap : ∀ e, f.x e≤f.U) (purchase_le : purchase f.l f.selected f.x≤f.T) :
    f.OK f.t f.x := by
  rw [purchase_edges] at purchase_le
  intro k
  cases k with
  | lo => exact simple_lo .. |>.mpr time.1
  | hi => exact simple_hi .. |>.mpr time.2
  | low e => simpa [Face.rule,neg_test] using h.1 e
  | high e => simpa [Face.rule] using cap e
  | zero e => by_cases eqn : f.x e=0 <;> simp [Face.rule,eqn]
  | buy i => simpa [Face.rule,used] using h.2.1 i
  | buyEq i =>
    by_cases eqn : used f.l f.x i=f.a i
    · simp only [Face.rule,if_pos eqn,neg_test,supply_rev,decide_eq_true_eq]
      exact eqn.ge
    · simp [Face.rule,eqn]
  | site j => simpa [Face.rule,used] using h.2.2.1 j
  | siteEq j =>
    by_cases eqn : used f.r f.x j=f.t*f.d j
    · simp only [Face.rule,if_pos eqn,neg_test,quota_rev,decide_eq_true_eq]
      exact eqn.ge
    · simp [Face.rule,eqn]
  | target => simpa [Face.rule] using purchase_le
theorem Face.preserve (f : Face n u v) {br sr} (h : Stable f.l f.r br sr f.a (fun j => f.t*f.d j) f.x)
    {t x} (feas : f.OK t x) : Stable f.l f.r br sr f.a (fun j => t*f.d j) x ∧
      0≤t ∧ t≤f.U ∧ purchase f.l f.selected x≤f.T := by
  have nn (e : Fin n) : 0≤x e := by simpa [Face.rule,neg_test] using feas (.low e)
  have zeros e (z : f.x e=0) : x e=0 := le_antisymm (by simpa [Face.rule,z] using feas (.zero e)) (nn e)
  have buyers (i : Fin u) : used f.l x i≤f.a i := by simpa [Face.rule,used] using feas (.buy i)
  have sites (j : Fin v) : used f.r x j≤t*f.d j := by simpa [Face.rule,used] using feas (.site j)
  refine ⟨⟨nn,buyers,sites,fun e => ?_⟩,by simpa [Face.rule] using feas .lo,
    by simpa [Face.rule] using feas .hi,by simpa [Face.rule,purchase_edges] using feas .target⟩
  rcases h.2.2.2 e with a|b
  · left
    exact ⟨le_antisymm (buyers _) (by unfold used; simpa only [Face.rule,if_pos a.1,neg_test,supply_rev,decide_eq_true_eq] using feas (.buyEq (f.l e))),
      fun d eqn lt => zeros d (a.2 d eqn lt)⟩
  · right
    exact ⟨le_antisymm (sites _) (by unfold used; simpa only [Face.rule,if_pos b.1,neg_test,quota_rev,decide_eq_true_eq] using feas (.siteEq (f.r e))),
      fun d eqn lt => zeros d (b.2 d eqn lt)⟩
end QuotaComparison
end

-- QuotaVertex
section
namespace QuotaComparison
open BigOperators
variable {n u v : ℕ}
private def Small (r : Rule n) (B : ℕ) := r.first.natAbs ≤ B ∧ r.mult.natAbs ≤ B
private theorem neg_small {r : Rule n} {B : ℕ} (h : Small r B) : Small r.neg B := by
  simpa only [Small,Rule.neg,Int.natAbs_neg] using h
private theorem small (f : Face n u v) (B : ℕ) (hb : 1≤B)
    (bu : ∀ i,(f.a i).den≤B) (si : ∀ j,(f.d j).num.natAbs≤B ∧ (f.d j).den≤B)
    (tg : f.T.den≤B) (k : Row n u v) : Small (f.rule k) B := by
  have empty : Small (emptyRule (n:=n)) B := by simp [Small,emptyRule]
  have edge' (e : Fin n) (b : ℤ) : Small (edge e b) B := by simp [Small,edge,hb]
  have buy (i : Fin u) : Small (supply (fun e => decide (f.l e=i)) (f.a i)) B := by simp [Small,supply,bu]
  have site (j : Fin v) : Small (quota (fun e => decide (f.r e=j)) (f.d j)) B := si j
  cases k with
  | lo => simpa [Face.rule,Small,timeLo] using hb
  | hi => simpa [Face.rule,Small,timeHi] using hb
  | low e => exact neg_small (edge' e 0)
  | high e => exact edge' e _
  | zero e => simp only [Face.rule]; split <;> first | exact edge' e _ | exact empty
  | buy i => exact buy i
  | buyEq i => simp only [Face.rule]; split <;> first | exact neg_small (buy i) | exact empty
  | site j => exact site j
  | siteEq j => simp only [Face.rule]; split <;> first | exact neg_small (site j) | exact empty
  | target => simpa [Small,Face.rule,supply] using tg
theorem Face.vertex (f : Face n u v) (B : ℕ) (hb : 1≤B)
    (bu : ∀ i,(f.a i).den≤B) (si : ∀ j,(f.d j).num.natAbs≤B ∧ (f.d j).den≤B)
    (tg : f.T.den≤B) (start : f.OK f.t f.x) :
    ∃ t x, f.t≤t ∧ f.OK t x ∧ t.den≤(n+1).factorial * B^(n+1) := by
  classical
  let eqv := Fintype.equivFin (Row n u v)
  let rows := Fintype.card (Row n u v)
  let A (i : Fin rows) := (f.rule (eqv.symm i)).coeff
  let b (i : Fin rows) := (f.rule (eqv.symm i)).rhs
  have size (i j) : (A i j).natAbs≤B := by
    let r := f.rule (eqv.symm i)
    have h : Small r B := small f B hb bu si tg _
    change (r.coeff j).natAbs≤B
    cases j using Fin.cases with
    | zero => exact h.1
    | succ e => cases he : r.keep e <;> simp [Rule.coeff,he,h.2]
  let z : Fin (n+1) → ℚ := Fin.cases (-f.t) f.x
  have startQ (i : Fin rows) : ∑ j,(A i j : ℚ)*z j ≤ b i := by
    change ∑ j, ((f.rule (eqv.symm i)).coeff j : ℚ)*z j ≤ (f.rule (eqv.symm i)).rhs
    rw [rule_dot]
    exact start _
  have startR (i : Fin rows) : ∑ j,(A i j : ℝ)*(z j : ℝ) ≤ b i := by exact_mod_cast startQ i
  have box (w : Fin (n+1) → ℝ) (hw : ∀ i, ∑ j,(A i j : ℝ)*w j ≤ b i) (j) : |w j| ≤ f.U := by
    have raw (k : Row n u v) : (∑ j, ((f.rule k).coeff j : ℝ)*w j)≤(f.rule k).rhs := by
      simpa only [A,b,Equiv.symm_apply_apply] using hw (eqv k)
    cases j using Fin.cases with
    | zero =>
      have high := raw .lo
      have low := raw .hi
      simp [rule_dot,Face.rule,timeLo,timeHi] at high low
      exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) f.U]⟩
    | succ e =>
      have high := raw (.high e)
      have low := raw (.low e)
      simp [rule_dot,Face.rule,edge,Rule.neg] at high low
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) f.U],high⟩
  obtain ⟨w,hw,minimal,den⟩ := KintaliCramer.polytope_min_cramer A b 0 B size f.U
    ⟨fun j => (z j:ℝ),startR⟩ box
  have cmp : w 0≤z 0 := by exact_mod_cast minimal _ startR
  refine ⟨-w 0,fun e => w e.succ,by change w 0≤ -f.t at cmp; linarith,?_,by simpa using den⟩
  intro k
  have row := hw (eqv k)
  simp only [A,b,Equiv.symm_apply_apply,rule_dot] at row
  simpa only [Rule.test,neg_neg] using row
end QuotaComparison
end

-- QuotaContact
section
namespace QuotaComparison
open BigOperators
private theorem last_small (P : ℚ → Prop) (U D : ℕ) (start : P 0)
    (range : ∀ t : ℚ, P t → 0 ≤ t ∧ t ≤ U)
    (extendP : ∀ t, P t → ∃ s, t ≤ s ∧ P s ∧ s.den ≤ D) :
    ∃ s, P s ∧ s.den ≤ D ∧ ∀ t, P t → t ≤ s := by
  classical
  let pairs := (Finset.range (U*D+1)) ×ˢ (Finset.range (D+1))
  let vals := (pairs.image fun z : ℕ × ℕ => (z.1:ℚ)/(z.2:ℚ)).filter (fun s => P s ∧ s.den ≤ D)
  have mem s (hp : P s) (hd : s.den ≤ D) : s ∈ vals := by
    obtain ⟨lo,hi⟩ := range s hp
    have sn : 0 ≤ s.num := Rat.num_nonneg.mpr lo
    have repr : (s.num.toNat:ℚ)/(s.den:ℚ)=s := by
      rw [← Int.cast_natCast (R:=ℚ) s.num.toNat,Int.toNat_of_nonneg sn,Rat.num_div_den]
    have bound := (div_le_iff₀ (by exact_mod_cast s.den_pos : (0:ℚ)<s.den)).mp (repr.trans_le hi)
    have bound' : s.num.toNat ≤ U*s.den := by exact_mod_cast bound
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(s.num.toNat,s.den),?_,repr⟩,hp,hd⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (bound'.trans (Nat.mul_le_mul_left U hd))),Finset.mem_range.mpr (by omega)⟩
  obtain ⟨a,_,ha,ad⟩ := extendP 0 start
  have ne : vals.Nonempty := ⟨a,mem a ha ad⟩
  let s := vals.max' ne
  have spec := (Finset.mem_filter.mp (vals.max'_mem ne)).2
  refine ⟨s,spec.1,spec.2,?_⟩
  intro t ht
  obtain ⟨b,le,pb,db⟩ := extendP t ht
  exact le.trans (vals.le_max' b (mem b pb db))
theorem static_contact {n u v : ℕ} (l : Fin n → Fin u) (r : Fin n → Fin v) (br sr : Fin n → ℕ)
    (bl : Strict l br) (sl : Strict r sr) (a : Fin u → ℚ) (d : Fin v → ℚ) (rates : ∀ j,0 ≤ d j)
    (selected : Fin u → Bool) (T : ℚ) (U B : ℕ) (hb : 1 ≤ B)
    (bu : ∀ i,(a i).den ≤ B) (si : ∀ j,(d j).num.natAbs ≤ B ∧ (d j).den ≤ B) (tg : T.den ≤ B)
    (F : ℚ → Fin n → ℚ) (valid : ∀ t, 0 ≤ t → Stable l r br sr a (fun j => t*d j) (F t))
    (cap : ∀ t : ℚ, 0 ≤ t → t ≤ U → ∀ e, F t e ≤ U)
    (beginAt : purchase l selected (F 0) ≤ T) (endAt : T<purchase l selected (F U)) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ U ∧ q.den ≤ (n+1).factorial*B^(n+1) ∧ purchase l selected (F q)=T ∧
      ∀ t, 0 ≤ t → (purchase l selected (F t) ≤ T ↔ t ≤ q) := by
  let m (t : ℚ) := purchase l selected (F t)
  let P (t : ℚ) := (0 ≤ t ∧ t ≤ U) ∧ m t ≤ T
  have mono {s t : ℚ} (hs : 0 ≤ s) (hst : s ≤ t) : m s ≤ m t :=
    sub_nonneg.mp (pressure_sensitivity bl sl rates hst (valid s hs) (valid t (hs.trans hst)) selected).1
  have dom (t : ℚ) (hp : P t) : ∃ q, t ≤ q ∧ P q ∧ q.den ≤ (n+1).factorial*B^(n+1) := by
    let face : Face n u v := ⟨l,r,a,d,selected,T,U,F t,t⟩
    have hf := valid t hp.1.1
    have init := face.initial hf hp.1 (cap t hp.1.1 hp.1.2) hp.2
    obtain ⟨q,x,hq,ok,den⟩ := face.vertex B hb bu si tg init
    obtain ⟨stable,lo,hi,below⟩ := face.preserve hf ok
    have ident := private_unique bl sl rates stable (valid q lo) selected
    exact ⟨q,hq,⟨⟨lo,hi⟩,ident.ge.trans below⟩,den⟩
  obtain ⟨q,hq,den,last⟩ := last_small P U _ ⟨⟨le_rfl,Nat.cast_nonneg _⟩,beginAt⟩ (fun _ h => h.1) dom
  obtain ⟨⟨qlo,qhi⟩,qval⟩ := hq
  have belowU : q<(U:ℚ) := lt_of_le_of_ne qhi (fun h => by subst q; exact (not_lt_of_ge qval) endAt)
  have eqn : m q=T := by
    apply le_antisymm qval
    by_contra! lt
    let C := ∑ j,d j
    have Cnn : 0 ≤ C := Finset.sum_nonneg fun j _ => rates j
    let step := min (((U:ℚ)-q)/2) ((T-m q)/(C+1))
    have pos : 0<step := lt_min (by linarith) (div_pos (sub_pos.mpr lt) (by linarith))
    have inRange : q+step ≤ U := by have h := min_le_left (((U:ℚ)-q)/2) ((T-m q)/(C+1)); dsimp [step]; linarith
    have cost : step*(C+1) ≤ T-m q := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have sens := (pressure_sensitivity bl sl rates (show q ≤ q+step by linarith)
      (valid q qlo) (valid (q+step) (by linarith)) selected).2
    change m (q+step)-m q ≤ (q+step-q)*C at sens
    have newVal : m (q+step) ≤ T := by nlinarith only [cost,sens,pos]
    have impossible := last _ ⟨⟨by linarith,inRange⟩,newVal⟩
    linarith
  refine ⟨q,qlo,qhi,den,eqn,fun t ht => ⟨?_,fun le => (mono ht le).trans_eq eqn⟩⟩
  intro accept
  by_cases h : t ≤ (U:ℚ)
  · exact last _ ⟨⟨ht,h⟩,accept⟩
  · exact False.elim ((not_lt_of_ge ((mono (Nat.cast_nonneg U) (le_of_not_ge h)).trans accept)) endAt)
end QuotaComparison
end

-- QuotaRoute
section
namespace QuotaMarket
open QuotaComparison BigOperators ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP getP)
abbrev Sweep := OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H1
def Static : Prop := ∃ F : Input × ℚ → List ℚ, IsPolyTime F ∧
  ∀ z (h : Valid z) t, 0 ≤ t → Good h t (edgeVal (F (z,t)))
def mass (z : Input) (x : List ℚ) :=
  BudgetPadding.total (bids z).length fun e =>
    if decide (z.1 ≤ ((bids z)[e]?.getD (0,0,0)).1) then x[e]?.getD 0 else 0
theorem mass_eq {z} (h : Valid z) (x : List ℚ) :
    mass z x = purchase (l h) (privateAt z) (edgeVal x) := by
  simp [mass,BudgetPadding.total_eq,purchase_edges,privateAt,l,buyer,edgeVal]
  apply Finset.sum_congr rfl
  intro i _
  by_cases le : z.1 ≤ (bids z)[i.val].1 <;> simp [le]
theorem mass_cost : IsPolyTime (fun p : Input × List ℚ => mass p.1 p.2) := by
  have z := isPolyTime_fst (α:=Input) (β:=List ℚ)
  have b := fstP (sndP (sndP (sndP z)))
  have e := isPolyTime_snd (α:=Input × List ℚ) (β:=ℕ)
  have edge := getP ((0,0,0):Bid) (BudgetPadding.left b) e
  have priv := isPolyTime_comp (isPolyTime_pair (BudgetPadding.left (fstP z)) (fstP edge)) isPolyTime_leNat
  have x := getP (0:ℚ) (BudgetPadding.left (isPolyTime_snd (α:=Input) (β:=List ℚ))) e
  exact BudgetPadding.sumP (BoundedMachine.idsP b) (isPolyTime_ite priv x (isPolyTime_const (0:ℚ)))
noncomputable def prec : Polynomial ℕ := 6*(Polynomial.X+1)^2
theorem precision (z : Input) :
    let M := 2^prec.eval (L z)
    U z ≤ M ∧ ((bids z).length+1).factorial*(B z)^((bids z).length+1) ≤ M := by
  let n := (bids z).length+1
  have cap : n ≤ L z+1 := Nat.succ_le_succ (size z)
  have fac : n.factorial ≤ 2^(n*n) := calc
    _ ≤ n^n := Nat.factorial_le_pow _
    _ ≤ (2^n)^n := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
    _ = _ := (pow_mul ..).symm
  have exp : prec.eval (L z)=6*(L z+1)^2 := by simp [prec]
  rw [exp]
  constructor
  · change 4*(2^(L z))^3 ≤ _
    rw [← pow_mul,show 4=2^2 by decide,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  · change n.factorial*(2^(L z))^n ≤ _
    calc
      _ ≤ 2^(n*n)*(2^L z)^n := Nat.mul_le_mul_right _ fac
      _ = 2^(n*n+L z*n) := by simp only [pow_add,pow_mul]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith only [Nat.mul_le_mul cap cap,Nat.mul_le_mul_left (L z) cap]
/-- Total private mass at a specified pressure, with existence of a stable
allocation realizing the reported mass on valid queries. -/
def StaticValue := ∃ v : Input × ℚ → ℚ, IsPolyTime v ∧ ∀ z (h : Valid z) t, 0 ≤ t →
  ∃ x : Edge z → ℚ, Good h t x ∧ purchase (l h) (privateAt z) x=v (z,t)
/-- Recovery at a supplied contact pressure. Only feasible contacts are promised. -/
def ContactRecovery := ∃ R : Input × ℚ → List ℚ, IsPolyTime R ∧ ∀ z (h : Valid z) t, 0 ≤ t →
  (∃ x : Edge z → ℚ, Good h t x ∧ purchase (l h) (privateAt z) x=target z) →
  Good h t (edgeVal (R (z,t))) ∧ mass z (R (z,t))=target z
theorem value_and_recovery (stat : Static) : StaticValue ∧ ContactRecovery := by
  obtain ⟨F,cost,spec⟩ := stat
  refine ⟨⟨fun p => mass p.1 (F p),isPolyTime_comp (g:=fun p : Input × List ℚ => mass p.1 p.2) (isPolyTime_pair isPolyTime_fst cost) mass_cost,
    fun z h t ht => ⟨_,spec z h t ht,(mass_eq h _).symm⟩⟩,F,cost,?_⟩
  rintro z h t ht ⟨x,stable,contact⟩
  have ok := spec z h t ht
  exact ⟨ok,(mass_eq h _).trans ((private_unique (strict_left h) (strict_right h)
    (nonneg h) ok stable _).trans contact)⟩
theorem value_cut {v : Input × ℚ → ℚ}
    (sv : ∀ z (h : Valid z) t, 0 ≤ t → ∃ x : Edge z → ℚ, Good h t x ∧ purchase (l h) (privateAt z) x=v (z,t))
    {z : Input} (h : Valid z) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ ((2^prec.eval (L z):ℕ):ℚ) ∧ q.den ≤ 2^prec.eval (L z) ∧
      v (z,q)=target z ∧ ∀ t, 0 ≤ t → (v (z,t) ≤ target z ↔ t ≤ q) := by
  classical
  let F (t : ℚ) := if ht : 0 ≤ t then (sv z h t ht).choose else fun _ => 0
  have spec (t : ℚ) (ht : 0 ≤ t) : Good h t (F t) ∧ purchase (l h) (privateAt z) (F t)=v (z,t) := by
    simpa [F,ht] using (sv z h t ht).choose_spec
  have one : 1 ≤ B z := Nat.one_le_two_pow
  have bound : B z ≤ U z := by
    change B z ≤ 4*(B z)^3
    nlinarith [Nat.pow_le_pow_left one 2,Nat.mul_le_mul_left (B z) (Nat.pow_le_pow_left one 2)]
  obtain ⟨q,lo,hi,den,atq,cut⟩ := static_contact (l h) (r h) _ _ (strict_left h) (strict_right h)
    (supplyAt z) (rateAt z) (nonneg h) (privateAt z) (target z) (U z) (B z) one
    (fun i => (supply_size z i).2) (rate_size z) (target_size z).2 F (fun t ht => (spec t ht).1)
    (fun t ht _ e => (edge_bound (spec t ht).1 e).trans (by exact_mod_cast bound))
    (by rw [purchase_zero (spec 0 le_rfl).1]; exact h.pos.le) (end_purchase (spec _ (Nat.cast_nonneg _)).1)
  exact ⟨q,lo,hi.trans (by exact_mod_cast (precision z).1),den.trans (precision z).2,
    (spec q lo).2.symm.trans atq,fun t ht => (spec t ht).2 ▸ cut t ht⟩
theorem sweep_of_values (hv : StaticValue) (hr : ContactRecovery) : Sweep := by
  obtain ⟨v,vc,sv⟩ := hv
  obtain ⟨R,rc,sr⟩ := hr
  let dec (p : Input × ℚ) := decide (v p ≤ target p.1)
  have dc : IsPolyTime dec := PinWalk.ratLeP vc (sndP (sndP (sndP (sndP isPolyTime_fst))))
  obtain ⟨search,sc,ss⟩ := EndpointSearch.search_verified dec prec dc
  refine ⟨fun z => (search z,R (z,search z)),isPolyTime_pair sc (isPolyTime_comp (isPolyTime_pair isPolyTime_id sc) rc),?_⟩
  intro nR bu si es T
  dsimp only
  intro bpos spos idx prefs tp high
  let z : Input := (nR,bu,si,es,T)
  have h : Valid z := ⟨bpos,spos,idx,prefs,tp,high⟩
  obtain ⟨q,lo,hi,den,atq,cut⟩ := value_cut sv h
  have result := ss z q lo hi den (fun t ht _ => by simpa only [dec,decide_eq_true_eq] using cut t ht)
  change search z = q at result
  obtain ⟨x,hx,mx⟩ := sv z h q lo
  obtain ⟨ok,mt⟩ := sr z h q lo ⟨x,hx,mx.trans atq⟩
  change 0 ≤ search z ∧ _
  rw [result]
  let f := edgeVal (z:=z) (R (z,q))
  have sumL (i : Fin bu.length) : (∑ e : Edge z, if buyer z e=i.val then f e else 0)=used (l h) f i := by
    unfold used
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : buyer z e=i.val
    · rw [if_pos he,if_pos (show l h e=i from Fin.ext he)]
    · rw [if_neg he,if_neg (show l h e≠i from fun eqn => he (congrArg Fin.val eqn))]
  have sumR (j : Fin si.length) : (∑ e : Edge z, if site z e=j.val then f e else 0)=used (r h) f j := by
    unfold used
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : site z e=j.val
    · rw [if_pos he,if_pos (show r h e=j from Fin.ext he)]
    · rw [if_neg he,if_neg (show r h e≠j from fun eqn => he (congrArg Fin.val eqn))]
  refine ⟨lo,ok.1,?_,?_,?_,?_⟩
  · intro i
    by_cases lt : i<bu.length
    · change (∑ e : Edge z, if buyer z e=i then f e else 0) ≤ bu[i]?.getD 0
      rw [sumL ⟨i,lt⟩,List.getElem?_eq_getElem lt]
      exact ok.2.1 ⟨i,lt⟩
    · have off (e : Edge z) : buyer z e ≠ i := by have b := (h.indices e).1; change buyer z e<bu.length at b; omega
      change (∑ e : Edge z, if buyer z e=i then f e else 0) ≤ bu[i]?.getD 0
      simp [off,List.getElem?_eq_none (by omega : bu.length ≤ i)]
  · intro j
    by_cases lt : j<si.length
    · change (∑ e : Edge z, if site z e=j then f e else 0) ≤ q*si[j]?.getD 0
      rw [sumR ⟨j,lt⟩,List.getElem?_eq_getElem lt]
      exact ok.2.2.1 ⟨j,lt⟩
    · have off (e : Edge z) : site z e ≠ j := by have b := (h.indices e).2; change site z e<si.length at b; omega
      change (∑ e : Edge z, if site z e=j then f e else 0) ≤ q*si[j]?.getD 0
      simp [off,List.getElem?_eq_none (by omega : si.length ≤ j)]
  · change (∑ e : Edge z, if z.1 ≤ buyer z e then f e else 0)=target z
    calc
      _ = purchase (l h) (privateAt z) f := by
        rw [purchase_edges]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : z.1 ≤ buyer z e <;> simp [privateAt,l,he]
      _ = _ := (mass_eq h _).symm.trans mt
  · intro e
    rcases ok.2.2.2 e with left|right
    · left
      refine ⟨?_,fun d same lt => left.2 d (Fin.ext same) lt⟩
      change (∑ k : Edge z, if buyer z k=buyer z e then f k else 0)=bu[buyer z e]?.getD 0
      apply (sumL (l h e)).trans
      rw [List.getElem?_eq_getElem (show buyer z e < bu.length from (h.indices e).1)]
      exact left.1
    · right
      refine ⟨?_,fun d same lt => right.2 d (Fin.ext same) lt⟩
      change (∑ k : Edge z, if site z k=site z e then f k else 0)=q*si[site z e]?.getD 0
      apply (sumR (r h e)).trans
      rw [List.getElem?_eq_getElem (show site z e < si.length from (h.indices e).2)]
      exact right.1
theorem sweep_of_static (h : Static) : Sweep :=
  sweep_of_values (value_and_recovery h).1 (value_and_recovery h).2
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
theorem outside_antitone {x y : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ}
    {t u : ℚ} (hr : ∀ s, 0 ≤ rate s) (htu : t ≤ u)
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x)
    (hy : K.market.StableOn K.retainedRecords (quota rate mass u) y) (b : B) :
    y (outside b) ≤ x (outside b) := by
  rw [quota_eq_pressureQuota] at hx hy
  let isSite : Vertex B S → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hside (e : Record B S E) (he : (K.market.ends e).card = 2) :
      (∑ v ∈ K.market.ends e, Market.side isSite v) = 0 := by
    rcases e with e | b | s
    · change (∑ v ∈ K.market.ends (bid e), Market.side isSite v) = 0
      simp [K.ends_bid, Market.side, isSite]
    · change (K.market.ends (outside b)).card = 2 at he
      simp [K.ends_outside] at he
    · change (K.market.ends (vacancy s)).card = 2 at he
      simp [K.ends_vacancy] at he
  have hinj (v : Vertex B S) : 0 ≤ injection rate v := by cases v <;> simp [injection, hr]
  have hout (b : B) (e : Record B S E) (he : e ∈ ({outside b} : Finset _)) :
      ∃ v, isSite v = false ∧ K.market.ends e = {v} := by
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨.inl b, rfl, K.ends_outside b⟩
  simpa [Market.coverage] using
    (Market.coverage_antitone hside hinj htu (by decide : (0 : ℚ) < 1) hout hy hx b)
theorem privateOutside_antitone {p : Finset B} {x y : Record B S E → ℚ}
    {rate : S → ℚ} {mass : B → ℚ} {t u : ℚ}
    (hr : ∀ s, 0 ≤ rate s) (htu : t ≤ u)
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x)
    (hy : K.market.StableOn K.retainedRecords (quota rate mass u) y) :
    privateOutside p y ≤ privateOutside p x :=
  Finset.sum_le_sum fun b _ => K.outside_antitone hr htu hx hy b
/-- Purchases of all ordinary bids at a site. -/
def sitePurchases (s : S) (x : Record B S E → ℚ) : ℚ :=
  ∑ e : E, if K.site e = s then x (bid e) else 0
theorem vacancy_balance {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ} {t : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x) (s : S) :
    K.sitePurchases s x + x (vacancy s) = rate s * t := by
  have h := hx.balance (.inr s)
  simpa [Fintype.sum_sum_type, sitePurchases, K.ends_bid, K.ends_outside, K.ends_vacancy,
    quota, eq_comm] using h
theorem buyer_balance {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ} {t : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x) (b : B) :
    (∑ e : E, if K.buyer e = b then x (bid e) else 0) + x (outside b) = mass b := by
  have h := hx.balance (.inl b)
  simpa [Fintype.sum_sum_type, K.ends_bid, K.ends_outside, K.ends_vacancy, quota, eq_comm] using h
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
/-- Build the association list eagerly; the next state holds only this table. -/
 def snapshot (x : Record B S E → ℚ) : List (Record B S E × ℚ) :=
  K.records.map fun e => (e, x e)
local instance : BEq (Record B S E) := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq (Record B S E) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl
/-- Taking the completed table as a data argument prevents a partial
application from postponing the table construction until every lookup. -/
 def saved (t : ℚ) (entries : List (Record B S E × ℚ)) : State B S E :=
  ⟨t, fun e => (entries.lookup e).getD 0⟩
@[simp] theorem saved_pressure (t : ℚ) (entries : List (Record B S E × ℚ)) :
    (saved t entries).pressure = t := rfl
@[simp] theorem snapshot_eq (t : ℚ) (x : Record B S E → ℚ) :
    (saved t (K.snapshot x)).allocation = x := by
  funext e
  simp [saved, snapshot, List.lookup_graph x (K.complete e)]
variable [Fintype B] [Fintype S]
def segment (P : Parameters B S) (z : State B S E) (δ : ℚ) : State B S E :=
  saved (z.pressure + δ * K.speed z.allocation)
    (K.snapshot (K.move z.allocation (K.through z.allocation P.rate) δ))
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
/-- Run from a pressure below the upper endpoint with the private outside
total above target. A budget tie stops before processing further cycles. -/
def run (P : Parameters B S) : ℕ → State B S E → State B S E
  | 0, z => z
  | fuel + 1, z =>
    let finish := K.segment P z (K.duration z.allocation P.rate z.pressure P.upper)
    if privateOutside P.privateBuyers finish.allocation ≤ P.target then
      K.segment P z (K.budgetTime P z)
    else if P.upper ≤ finish.pressure then finish
    else run P fuel finish
def firstContact (P : Parameters B S) [Fintype E] : State B S E :=
  K.run P (Fintype.card (Record B S E) + 1) ⟨0, initial P.mass⟩
variable [Fintype E]
def Feasible (P : Parameters B S) (z : State B S E) : Prop :=
  K.market.StableOn K.retainedRecords (quota P.rate P.mass z.pressure) z.allocation
theorem feasible_segment {P : Parameters B S} {z : State B S E} (hz : K.Feasible P z)
    (hr : ∀ s, 0 ≤ P.rate s) {δ : ℚ} (hδ : 0 ≤ δ)
    (hle : δ ≤ K.duration z.allocation P.rate z.pressure P.upper) :
    K.Feasible P (K.segment P z δ) := by
  simpa [Feasible, segment] using K.stable_segment hz hr hδ hle
structure SweepResult (P : Parameters B S) (start finish : State B S E) : Prop where
  stable : K.Feasible P finish
  advances : start.pressure ≤ finish.pressure
  bounded : finish.pressure ≤ P.upper
  budget : P.target ≤ privateOutside P.privateBuyers finish.allocation
  stops : privateOutside P.privateBuyers finish.allocation = P.target ∨ finish.pressure = P.upper
  first : ∀ (y : State B S E), K.Feasible P y → y.pressure < finish.pressure →
    P.target < privateOutside P.privateBuyers y.allocation
private theorem crossing_first {P : Parameters B S} {z : State B S E} {δ : ℚ}
    (hz : K.Feasible P z) (hr : ∀ s, 0 ≤ P.rate s)
    (hstart : P.target < privateOutside P.privateBuyers z.allocation)
    (hle : δ ≤ K.duration z.allocation P.rate z.pressure P.upper) (hs : K.budgetSlope P z < 0)
    (hc : privateOutside P.privateBuyers (K.segment P z δ).allocation = P.target)
    (y : State B S E) (hy : K.Feasible P y)
    (ht : y.pressure < (K.segment P z δ).pressure) :
    P.target < privateOutside P.privateBuyers y.allocation := by
  by_cases h : y.pressure ≤ z.pressure
  · exact hstart.trans_le (K.privateOutside_antitone hr h hy hz)
  · have htime := lt_of_not_ge h
    have hspeed : K.speed z.allocation = 1 := by
      by_cases hcycle : K.hasCycle z.allocation = true
      · simp [segment, speed, hcycle] at ht
        exact False.elim (ht.asymm htime)
      · simp [speed, hcycle]
    simp only [segment, saved_pressure, hspeed, mul_one] at ht
    let u := y.pressure - z.pressure
    have hu : 0 ≤ u := sub_nonneg.mpr htime.le
    have hud : u < δ := by dsimp [u]; linarith
    have hmid := K.feasible_segment hz hr hu (hud.le.trans hle)
    have heq : (K.segment P z u).pressure = y.pressure := by simp [segment, hspeed, u]
    have hcompare := K.privateOutside_antitone (p := P.privateBuyers) hr heq.ge hy hmid
    rw [K.budget_affine] at hc hcompare
    linarith [mul_lt_mul_of_neg_right hud hs]
/-- The full event count includes one final segment for the upper pressure or budget. -/
theorem run_spec (P : Parameters B S) (hr : ∀ s, 0 ≤ P.rate s)
    (fuel : ℕ) (z : State B S E) (hz : K.Feasible P z)
    (ht : z.pressure < P.upper) (hb : P.target < privateOutside P.privateBuyers z.allocation)
    (hcount : (K.remaining z.allocation).card < fuel) :
    K.SweepResult P z (K.run P fuel z) := by
  induction fuel generalizing z with
  | zero => omega
  | succ n ih =>
    let δ := K.duration z.allocation P.rate z.pressure P.upper
    let finish := K.segment P z δ
    have hw := fun b => K.worst_positive_of_flow (x := z.allocation) hr (b := b)
    have hd : 0 < δ := K.duration_pos hw ht
    have hsf : K.Feasible P finish := K.feasible_segment hz hr hd.le le_rfl
    have hspeed : 0 ≤ K.speed z.allocation := by unfold speed; split <;> decide
    have hadv : z.pressure ≤ finish.pressure := le_add_of_nonneg_right (mul_nonneg hd.le hspeed)
    have hcap : finish.pressure ≤ P.upper := K.pressure_le_upper ht.le
    change K.SweepResult P z (if privateOutside P.privateBuyers finish.allocation ≤ P.target then
      K.segment P z (K.budgetTime P z) else if P.upper ≤ finish.pressure then finish
      else K.run P n finish)
    split
    · rename_i hcross
      obtain ⟨hu, hle, hs, heq⟩ := K.crossing_time hd hb hcross
      refine ⟨K.feasible_segment hz hr hu.le hle, le_add_of_nonneg_right (mul_nonneg hu.le hspeed),
        ?_, heq.ge, Or.inl heq, K.crossing_first hz hr hb hle hs heq⟩
      exact (add_le_add_right (mul_le_mul_of_nonneg_right hle hspeed) z.pressure).trans hcap
    · rename_i hmiss
      have hmore := lt_of_not_ge hmiss
      split
      · rename_i hupper
        refine ⟨hsf, hadv, hcap, hmore.le, Or.inr (le_antisymm hcap hupper), ?_⟩
        intro y hy hlt
        exact hmore.trans_le (K.privateOutside_antitone hr hlt.le hy hsf)
      · rename_i hbelow
        have hbelow' := lt_of_not_ge hbelow
        have he := (K.upper_or_exhaustion z.allocation P.rate z.pressure P.upper).resolve_left
          hbelow'.ne
        obtain ⟨b, hrate, hzero⟩ := he
        have hnew := K.move_purchases (x := z.allocation) (K.through_nonneg hr z.allocation) hd.le
        have hlt : (K.remaining finish.allocation).card < (K.remaining z.allocation).card := by
          simpa [finish, segment] using K.remaining_card_lt hnew (hw b hrate) hzero
        have subrun := ih finish hsf hbelow' hmore (by omega)
        exact ⟨subrun.stable, hadv.trans subrun.advances, subrun.bounded, subrun.budget, subrun.stops, subrun.first⟩
theorem firstContact_spec {P : Parameters B S} (hr : ∀ s, 0 ≤ P.rate s)
    (hm : ∀ b, 0 ≤ P.mass b) (hu : 0 < P.upper)
    (hb : P.target < ∑ b ∈ P.privateBuyers, P.mass b) :
    K.SweepResult P ⟨0, initial P.mass⟩ (K.firstContact P) :=
  K.run_spec P hr _ _ (K.initial_stable P.rate hm) hu hb
    (Nat.lt_succ_of_le (Finset.card_le_univ _))
end Book
end Kintali.QuotaSweep
end

-- Kintali.QuotaSweep.Contact
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] [Fintype E] (K : Book B S E)
/-- A stable allocation in the same restriction at every nonnegative rational pressure. -/
def atPressure (rate : S → ℚ) (mass : B → ℚ) (t : ℚ) : Record B S E → ℚ :=
  if 0 < t then (K.firstContact ⟨rate, mass, ∅, t, -1⟩).allocation else initial mass
theorem atPressure_stable {rate : S → ℚ} {mass : B → ℚ} (hr : ∀ s, 0 ≤ rate s)
    (hm : ∀ b, 0 ≤ mass b) {t : ℚ} (ht : 0 ≤ t) :
    K.market.StableOn K.retainedRecords (quota rate mass t) (K.atPressure rate mass t) := by
  by_cases hp : 0 < t
  · let P : Parameters B S := ⟨rate, mass, ∅, t, -1⟩
    have h := K.firstContact_spec (P := P) hr hm hp (by simp [P])
    have hu := h.stops.resolve_left (by simp [privateOutside, P])
    have hs := h.stable
    unfold Feasible at hs
    rw [hu] at hs
    simpa [atPressure, hp, P] using hs
  · have he := le_antisymm (le_of_not_gt hp) ht
    subst t
    simpa [atPressure] using K.initial_stable rate hm
end Kintali.QuotaSweep.Book
end

-- StaticBook
section
namespace StaticBook
open QuotaMarket QuotaComparison Kintali Kintali.QuotaSweep
abbrev Buyers (z : Input) := Fin (buys z).length
abbrev Sites (z : Input) := Fin (rates z).length
abbrev V (z : Input) := Vertex (Buyers z) (Sites z)
abbrev R (z : Input) := Record (Buyers z) (Sites z) (Edge z)
def ceiling (z : Input) := (Finset.univ.sup (rank z))+1
theorem rank_lt (z : Input) (e : Edge z) : rank z e < ceiling z :=
  Nat.lt_succ_of_le (Finset.le_sup (f:=rank z) (Finset.mem_univ e))
def ends {z : Input} (h : Valid z) : R z → Finset (V z)
  | .inl e => {.inl (l h e), .inr (r h e)}
  | .inr v => {v}
def priority (z : Input) : V z → R z → ℕ
  | .inl _, .inl e => rank z e
  | .inr _, .inl e => e.val
  | .inl _, .inr _ => ceiling z
  | .inr _, .inr _ => (bids z).length
private theorem left_mem {z} (h : Valid z) (b : Buyers z) (e : Edge z) :
    Sum.inl b ∈ ends h (bid e) ↔ b=l h e := by simp [ends]
private theorem right_mem {z} (h : Valid z) (s : Sites z) (e : Edge z) :
    Sum.inr s ∈ ends h (bid e) ↔ s=r h e := by simp [ends]
private theorem lower {z} (v w : V z) (e : Edge z) :
    priority z v (bid e)<priority z v (.inr w) := by
  cases v with
  | inl b => exact rank_lt z e
  | inr s => exact e.isLt
def market {z} (h : Valid z) : Market (V z) (R z) where
  ends := ends h
  rank := priority z
  degree := by rintro (e|v) <;> simp [ends]
  rank_injective := by
    rintro v (e|i) (f|j) he hf eqn
    · apply congrArg Sum.inl
      cases v with
      | inl b => exact strict_left h e f (((left_mem h _ _).mp he).symm.trans ((left_mem h _ _).mp hf)) eqn
      | inr s => exact Fin.ext eqn
    · exact False.elim ((lower v j e).ne eqn)
    · exact False.elim ((lower v i f).ne eqn.symm)
    · simp only [ends,Finset.mem_singleton] at he hf
      exact congrArg Sum.inr (he.symm.trans hf)
  slack_last := by
    rintro (e|i) deg v hv (f|j) hf ne
    · simp [ends] at deg
    · simp [ends] at deg
    · exact lower v i f
    · simp only [ends,Finset.mem_singleton] at hv hf
      exact False.elim (ne (congrArg Sum.inr (hf.symm.trans hv)))
def records (z : Input) : List (R z) :=
  (List.finRange (bids z).length).map Sum.inl ++
  (List.finRange (buys z).length).map (Sum.inr ∘ Sum.inl) ++
  (List.finRange (rates z).length).map (Sum.inr ∘ Sum.inr)
def book {z} (h : Valid z) : Book (Buyers z) (Sites z) (Edge z) where
  market := market h
  buyer := l h
  site := r h
  ends_bid := fun _ => rfl
  ends_outside := fun _ => rfl
  ends_vacancy := fun _ => rfl
  records := records z
  complete := by rintro (e|b|s) <;> simp [records]
  retained := Finset.univ
theorem project {z} (h : Valid z) {t : ℚ} {x : R z → ℚ}
    (ok : (market h).StableOn (book h).retainedRecords (Book.quota (rateAt z) (supplyAt z) t) x) :
    Good h t (fun e => x (bid e)) := by
  have buy (b : Buyers z) : used (l h) (fun e => x (bid e)) b+x (outside b)=supplyAt z b :=
    (book h).buyer_balance ok b
  have sell (s : Sites z) : used (r h) (fun e => x (bid e)) s+x (vacancy s)=t*rateAt z s := by
    rw [mul_comm]; exact (book h).vacancy_balance ok s
  refine ⟨fun e => ok.nonneg _,fun b => (le_add_of_nonneg_right (ok.nonneg _)).trans_eq (buy b),
    fun s => (le_add_of_nonneg_right (ok.nonneg _)).trans_eq (sell s),?_⟩
  intro e
  have no := ok.stable (bid e) ((book h).mem_retainedRecords.mpr (Finset.mem_univ e))
  have reject : ¬(market h).Accepts x (.inl (l h e)) (bid e) ∨ ¬(market h).Accepts x (.inr (r h e)) (bid e) := by
    by_contra! both
    apply no
    refine ⟨(book h).bid_degree e,?_⟩
    intro v hv
    change v ∈ ends h (bid e) at hv
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact both.1
    · exact both.2
  rcases reject with hb|hs
  · left
    have hz : x (outside (l h e))=0 := le_antisymm (le_of_not_gt (fun hp => hb ⟨outside (l h e),Finset.mem_singleton_self _,rank_lt z e,hp⟩)) (ok.nonneg _)
    refine ⟨by simpa only [hz,add_zero] using buy (l h e),?_⟩
    intro d he lt
    exact le_antisymm (le_of_not_gt (fun hp => hb ⟨bid d,(left_mem h _ _).mpr he.symm,lt,hp⟩)) (ok.nonneg _)
  · right
    have hz : x (vacancy (r h e))=0 := le_antisymm (le_of_not_gt (fun hp => hs ⟨vacancy (r h e),Finset.mem_singleton_self _,e.isLt,hp⟩)) (ok.nonneg _)
    refine ⟨by simpa only [hz,add_zero] using sell (r h e),?_⟩
    intro d he lt
    exact le_antisymm (le_of_not_gt (fun hp => hs ⟨bid d,(right_mem h _ _).mpr he.symm,lt,hp⟩)) (ok.nonneg _)
end StaticBook
end

-- StochasticGames.Precision
section
namespace StochasticGames
namespace Precision
/-- A scale clears a rational constant when the scaled value is an integer. -/
def Clears (D : ℕ) (q : ℚ) : Prop := ∃ z : ℤ, (D : ℚ) * q = (z : ℚ)
theorem Clears.zero (D : ℕ) : Clears D 0 := ⟨0, by simp⟩
theorem Clears.one (D : ℕ) : Clears D 1 := ⟨D, by simp⟩
theorem Clears.add {D : ℕ} {a b : ℚ} (ha : Clears D a) (hb : Clears D b) :
    Clears D (a + b) := by
  obtain ⟨p, pEq⟩ := ha
  obtain ⟨q, qEq⟩ := hb
  exact ⟨p + q, by rw [mul_add, pEq, qEq, Int.cast_add]⟩
theorem Clears.sub {D : ℕ} {a b : ℚ} (ha : Clears D a) (hb : Clears D b) :
    Clears D (a - b) := by
  obtain ⟨p, pEq⟩ := ha
  obtain ⟨q, qEq⟩ := hb
  exact ⟨p - q, by rw [mul_sub, pEq, qEq, Int.cast_sub]⟩
/-- A single integer scale computed from the literal input constants. -/
def denominator (constants : List ℚ) : ℕ :=
  (constants.map Rat.den).prod
theorem denominator_pos (constants : List ℚ) : 0 < denominator constants := by
  induction constants with
  | nil => decide
  | cons head tail ih =>
      exact Nat.mul_pos head.den_pos ih
private theorem divides_denominator {q : ℚ} {constants : List ℚ} (member : q ∈ constants) :
    q.den ∣ denominator constants := by
  induction constants with
  | nil => simp at member
  | cons head tail ih =>
      change q.den ∣ head.den * denominator tail
      rcases List.mem_cons.mp member with equals | inTail
      · subst head
        exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (ih inTail) _
theorem denominator_clears {q : ℚ} {constants : List ℚ} (member : q ∈ constants) :
    Clears (denominator constants) q := by
  obtain ⟨k, factorization⟩ := divides_denominator member
  refine ⟨q.num * (k : ℤ), ?_⟩
  rw [factorization, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  calc
    (q.den : ℚ) * (k : ℚ) * q = (q * (q.den : ℚ)) * (k : ℚ) := by ring
    _ = (q.num : ℚ) * (k : ℚ) := by rw [q.mul_den_eq_num]
end Precision
end StochasticGames
end

-- Kintali.QuotaSweep.Arithmetic
section
open scoped BigOperators
open StochasticGames.Precision
namespace Kintali.QuotaSweep.Arithmetic
theorem clears_multiple {d : ℕ} {x : ℚ} (h : Clears d x) (c : ℕ) : Clears (d*c) x := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i * (c : ℤ), ?_⟩
  push_cast
  calc
    _ = ((d : ℚ) * x) * c := by ring
    _ = _ := by rw [hi]
theorem clears_mul {d e : ℕ} {x y : ℚ} (hx : Clears d x) (hy : Clears e y) :
    Clears (d*e) (x*y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  refine ⟨i*j, ?_⟩
  push_cast
  calc
    _ = ((d : ℚ)*x)*((e : ℚ)*y) := by ring
    _ = _ := by rw [hi,hj]
theorem denominator_dvd {d : ℕ} {x : ℚ} (hd : 0 < d) (hx : Clears d x) : x.den ∣ d := by
  obtain ⟨i, hi⟩ := hx
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : x = (i : ℚ) / d := (eq_div_iff hd').mpr (by simpa [mul_comm] using hi)
  rw [he]
  have h := Rat.den_dvd i (d : ℤ)
  exact_mod_cast (by simpa [Rat.divInt_eq_div] using h :
    (((i : ℚ) / (d : ℚ)).den : ℤ) ∣ (d : ℤ))
/-- A common scale and a uniform bound for integer numerators on that scale. -/
def Bounded (D N : ℕ) (q : ℚ) : Prop := Clears D q ∧ |(D : ℚ)*q| ≤ N
theorem bounded_zero (D N : ℕ) : Bounded D N 0 := ⟨Clears.zero D, by simp⟩
theorem bounded_mono {D N M : ℕ} {q : ℚ} (h : Bounded D N q) (hle : N ≤ M) :
    Bounded D M q := ⟨h.1, h.2.trans (by exact_mod_cast hle)⟩
theorem bounded_neg {D N : ℕ} {q : ℚ} (h : Bounded D N q) : Bounded D N (-q) :=
  ⟨by simpa using (Clears.zero D).sub h.1, by simpa using h.2⟩
theorem bounded_sub {D M N : ℕ} {x y : ℚ} (hx : Bounded D M x) (hy : Bounded D N y) :
    Bounded D (M+N) (x-y) := by
  refine ⟨hx.1.sub hy.1, ?_⟩
  rw [mul_sub, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add hx.2 hy.2)
theorem clears_sum {A : Type*} {D : ℕ} (s : Finset A) {f : A → ℚ}
    (h : ∀ a ∈ s, Clears D (f a)) : Clears D (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Clears.zero D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun b hb => h b (by simp [hb])))
theorem bounded_sum {A : Type*} {D N : ℕ} (s : Finset A) {f : A → ℚ}
    (h : ∀ a ∈ s, Bounded D N (f a)) : Bounded D (s.card*N) (∑ a ∈ s, f a) := by
  refine ⟨clears_sum s fun a ha => (h a ha).1, ?_⟩
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a ha => (h a ha).2).trans_eq
    (by simp))
/-- A positive rate with bounded integer numerator gives a strictly positive
factor no larger than that bound. This one factor works for every affine record. -/
private theorem affine_ratio_pos {B D N : ℕ} {gap q : ℚ} (hD : 0 < D)
    (hg : Clears B gap) (hq : Bounded D N q) (hp : 0 < q) :
    ∃ c : ℕ, 0 < c ∧ c ≤ N ∧ ∀ v slope : ℚ, Clears B v → Clears D slope →
      Clears (B*c) (v + (gap/q)*slope) := by
  obtain ⟨k, hk⟩ := hq.1
  have hkq : (0 : ℚ) < k := hk ▸ mul_pos (by exact_mod_cast hD) hp
  have hkpos : 0 < k := by exact_mod_cast hkq
  let c := k.toNat
  have hc : (c : ℚ) = (D : ℚ)*q := by
    rw [hk]
    exact_mod_cast Int.toNat_of_nonneg hkpos.le
  refine ⟨c, by dsimp [c]; omega, ?_, ?_⟩
  · have hb := hq.2
    rw [abs_of_pos (mul_pos (by exact_mod_cast hD) hp), ← hc] at hb
    exact_mod_cast hb
  · intro v slope hv hs
    obtain ⟨a, ha⟩ := hv
    obtain ⟨g, hgap⟩ := hg
    obtain ⟨j, hj⟩ := hs
    refine ⟨a*c + g*j, ?_⟩
    push_cast
    calc
      _ = ((B : ℚ)*v)*c + ((B : ℚ)*gap)*((D : ℚ)*slope) := by
        rw [hc]
        field_simp [hp.ne']
      _ = _ := by rw [ha, hgap, hj]
theorem affine_ratio {B D N : ℕ} {gap q : ℚ} (hD : 0 < D)
    (hg : Clears B gap) (hq : Bounded D N q) :
    ∃ c : ℕ, 0 < c ∧ c ≤ max 1 N ∧ ∀ v slope : ℚ, Clears B v → Clears D slope →
      Clears (B*c) (v + (gap/q)*slope) := by
  rcases lt_trichotomy q 0 with hn | rfl | hp
  · obtain ⟨c, hc, hb, h⟩ := affine_ratio_pos hD
      (show Clears B (-gap) by simpa using (Clears.zero B).sub hg) (bounded_neg hq) (neg_pos.mpr hn)
    exact ⟨c, hc, hb.trans (le_max_right ..), by simpa using h⟩
  · exact ⟨1, by decide, le_max_left .., fun v _ hv _ => by simpa using hv⟩
  · obtain ⟨c, hc, hb, h⟩ := affine_ratio_pos hD hg hq hp
    exact ⟨c, hc, hb.trans (le_max_right ..), h⟩
theorem affine_cap {B D : ℕ} {v gap slope : ℚ} (hv : Clears B v) (hg : Clears B gap)
    (hs : Clears D slope) : Clears (B*D) (v + gap*slope) :=
  (clears_multiple hv D).add (clears_mul hg hs)
end Kintali.QuotaSweep.Arithmetic
end

-- Kintali.QuotaSweep.Scale
section
open scoped BigOperators
open StochasticGames.Precision
open Kintali.QuotaSweep.Arithmetic
namespace Kintali.QuotaSweep
namespace Routing
variable {V : Type*} [DecidableEq V] [Fintype V]
def rateBound (V : Type*) [Fintype V] (D A : ℕ) : ℕ :=
  max D (Fintype.card (Option V) * (Fintype.card V * A))
theorem path_bounded {D A : ℕ} {inject : V → ℚ} (h : ∀ v, Bounded D A (inject v))
    (next : V → Option V) (v : V) : Bounded D (rateBound V D A) (pathRate next inject v) := by
  apply bounded_mono _ (le_max_right ..)
  have harr (k : ℕ) : Bounded D (Fintype.card V * A) (arrival next inject k v) := by
    apply bounded_sum Finset.univ
    intro u _
    split
    · exact h u
    · exact bounded_zero D A
  simpa [pathRate] using bounded_sum (Finset.range (Fintype.card (Option V))) (fun k _ => harr k)
end Routing
namespace Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] (K : Book B S E)
def recordBound (B S : Type*) [Fintype B] [Fintype S] (D A : ℕ) : ℕ :=
  Fintype.card S * Routing.rateBound (Vertex B S) D A +
  Fintype.card B * Routing.rateBound (Vertex B S) D A
/-- Per-event factor for the common denominator. -/
def factorBound (B S : Type*) [Fintype B] [Fintype S] (D A : ℕ) : ℕ :=
  max 1 (max D (max (Routing.rateBound (Vertex B S) D A)
    (Fintype.card B * recordBound B S D A)))
theorem through_bounded {D A : ℕ} {rate : S → ℚ} (hr : ∀ s, Bounded D A (rate s))
    (x : Record B S E → ℚ) (v : Vertex B S) :
    Bounded D (Routing.rateBound (Vertex B S) D A) (K.through x rate v) := by
  unfold through
  split
  · rcases K.aroundCycle_zero_or_one x v with h | h <;> rw [h]
    · exact bounded_zero _ _
    · exact bounded_mono ⟨Clears.one D, by simp⟩ (le_max_left D _ )
  · exact Routing.path_bounded (fun v => by
      cases v with
      | inl _ => exact bounded_zero D A
      | inr s => exact hr s) _ _
theorem direction_bounded {D A : ℕ} {rate : S → ℚ} (hr : ∀ s, Bounded D A (rate s))
    (x : Record B S E → ℚ) (r : Record B S E) :
    Bounded D (recordBound B S D A) (K.direction x (K.through x rate) r) := by
  apply bounded_sub
  · apply bounded_sum Finset.univ
    intro s _
    split
    · exact K.through_bounded hr x _
    · exact bounded_zero _ _
  · apply bounded_sum Finset.univ
    intro b _
    split
    · exact K.through_bounded hr x _
    · exact bounded_zero _ _
/-- A single scale for the pressure, allocation and two stopping constants. -/
structure Scale (P : Parameters B S) (z : State B S E) (d : ℕ) : Prop where
  pressure : Clears d z.pressure
  allocation : ∀ e, Clears d (z.allocation e)
  target : Clears d P.target
  upper : Clears d P.upper
private theorem segment_scale {D A d : ℕ} {P : Parameters B S} {z : State B S E}
    (hr : ∀ s, Bounded D A (P.rate s)) (h : Scale P z d) (δ : ℚ) (c : ℕ)
    (hδ : ∀ v slope : ℚ, Clears d v → Clears D slope → Clears (d*c) (v + δ*slope)) :
    Scale P (K.segment P z δ) (d*c) := by
  have hs : Clears D (K.speed z.allocation) := by
    unfold speed
    split
    · exact Clears.zero _
    · exact Clears.one _
  refine ⟨hδ _ _ h.pressure hs, ?_, clears_multiple h.target c, clears_multiple h.upper c⟩
  intro e
  simp only [segment, snapshot_eq, move]
  exact hδ _ _ (h.allocation e) (K.direction_bounded hr _ e).1
theorem duration_scale {D A d : ℕ} {P : Parameters B S} {z : State B S E}
    (hD : 0 < D) (hr : ∀ s, Bounded D A (P.rate s)) (h : Scale P z d) :
    ∃ c : ℕ, 0 < c ∧ c ≤ factorBound B S D A ∧
      Scale P (K.segment P z (K.duration z.allocation P.rate z.pressure P.upper)) (d*c) := by
  let δ := K.duration z.allocation P.rate z.pressure P.upper
  have hm : δ ∈ K.times z.allocation P.rate z.pressure P.upper := K.duration_mem ..
  have cases' : δ = P.upper-z.pressure ∨ δ ∈ K.exhaustions z.allocation P.rate := by
    by_cases hc : K.hasCycle z.allocation = true
    · exact Or.inr (by simpa [times, hc] using hm)
    · simpa [times, hc] using hm
  rcases cases' with hc | he
  · refine ⟨D, hD, (le_max_left ..).trans (le_max_right ..), K.segment_scale hr h _ D ?_⟩
    intro v slope hv hs
    change Clears (d*D) (v+δ*slope)
    rw [hc]
    exact affine_cap hv (h.upper.sub h.pressure) hs
  · obtain ⟨b, _, hb⟩ := K.mem_exhaustions.mp he
    obtain ⟨c, hp, hc, ha⟩ := affine_ratio hD (h.allocation (K.worst z.allocation b))
      (K.through_bounded hr z.allocation (.inl b))
    refine ⟨c, hp, hc.trans (max_le_max_left 1 ?_), K.segment_scale hr h _ c ?_⟩
    · exact (le_max_left ..).trans (le_max_right ..)
    · intro v slope hv hs
      change Clears (d*c) (v+δ*slope)
      rw [← hb]
      exact ha _ _ hv hs
end Book
end Kintali.QuotaSweep
end

-- StaticStages
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book
open Kintali.QuotaSweep.Arithmetic StochasticGames.Precision
open BigOperators ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
abbrev Query := Input × ℚ
abbrev Snapshot := ℚ × List ℚ
abbrev St (z : Input) := State (Buyers z) (Sites z) (Edge z)
def params (p : Query) : Parameters (Buyers p.1) (Sites p.1) :=
  ⟨rateAt p.1,supplyAt p.1,∅,p.2,-1⟩
def start (p : Query) : St p.1 := ⟨0,initial (supplyAt p.1)⟩
def event (p : Query) (h : Valid p.1) (s : St p.1) : St p.1 :=
  if s.pressure<p.2 then
    (book h).segment (params p) s ((book h).duration s.allocation (rateAt p.1) s.pressure p.2)
  else s
def stateAt (p : Query) (h : Valid p.1) (j : ℕ) := (event p h)^[j] (start p)
def pack {z} (s : St z) : Snapshot := (s.pressure,(records z).map s.allocation)
def count (z : Input) := (bids z).length + (buys z).length + (rates z).length
theorem count_eq (z : Input) : count z = Fintype.card (R z) := by simp [count,R,Record,Nat.add_assoc]
theorem num_records (z : Input) : (records z).length=count z := by simp [records,count,Nat.add_assoc]
theorem run_prefix (p : Query) (h : Valid p.1) (k : ℕ) (s : St p.1) (under : s.pressure < p.2) :
    (event p h)^[k] s = (book h).run (params p) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,Book.run]
    let t := event p h s
    have he : (book h).segment (params p) s ((book h).duration s.allocation (rateAt p.1) s.pressure p.2)=t :=
      (if_pos under : event p h s=_).symm
    simp only [params,privateOutside,Finset.sum_empty,show ¬(0:ℚ)≤ -1 by decide,if_false]
    change (event p h)^[k] t = if p.2 ≤ _ then _ else _
    dsimp only [params] at he
    rw [he]
    split
    · rename_i le
      exact Function.iterate_fixed (f:=event p h) (by exact if_neg (not_lt_of_ge le) : event p h t=t) k
    · rename_i more
      exact ih t (lt_of_not_ge more)
theorem last_good (p : Query) (h : Valid p.1) (ht : 0≤p.2) :
    Good h p.2 (fun e => (stateAt p h (count p.1+1)).allocation (bid e)) := by
  rcases ht.eq_or_lt with zero|pos
  · have fixed : event p h (start p)=start p := if_neg (by change ¬(0:ℚ)<p.2; rw [← zero]; exact lt_irrefl _)
    rw [stateAt,Function.iterate_fixed fixed]
    apply project h
    rw [← zero]
    exact (book h).initial_stable _ (fun _ => (h.buys_pos _ (List.get_mem ..)).le)
  · rw [stateAt,run_prefix p h _ _ pos,count_eq]
    have out := (book h).atPressure_stable (nonneg h) (fun i => (h.buys_pos (supplyAt p.1 i) (List.get_mem ..)).le) pos.le
    simpa only [atPressure,if_pos pos,firstContact,params,start] using project h out
def constants (p : Query) := p.2 :: (buys p.1 ++ rates p.1)
def scale (p : Query) := denominator (constants p)
def limit (p : Query) := 2^(PinWalk.bits p+1)
def base (p : Query) := scale p + limit p + 2
def factor (p : Query) := (base p)^10
private theorem len_data (p : Query) : (buys p.1).length≤PinWalk.bits p ∧
    (rates p.1).length≤PinWalk.bits p ∧ (bids p.1).length≤PinWalk.bits p := by
  rcases p with ⟨⟨k,b,s,e,T⟩,t⟩
  have bnd := list_length_le_bitEncode_length b
  have snd := list_length_le_bitEncode_length s
  have endb := list_length_le_bitEncode_length e
  change b.length≤PinWalk.bits b at bnd
  change s.length≤PinWalk.bits s at snd
  change e.length≤PinWalk.bits e at endb
  simp only [buys,rates,bids,PinWalk.pair_bits]
  omega
private theorem abs_rat {q : ℚ} {M : ℕ} (h : q.num.natAbs ≤ M) : |q| ≤ (M:ℚ) := by
  have id := Rat.mul_den_eq_num q
  have a : |q| * (q.den:ℚ) ≤ M := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) q.den),← abs_mul,id,← Int.cast_abs]
    have ih := Int.ofNat_le.mpr h
    rw [Int.natCast_natAbs] at ih
    exact_mod_cast ih
  have one : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  nlinarith [mul_nonneg (abs_nonneg q) (sub_nonneg.mpr one)]
theorem values (p : Query) : |p.2|≤(limit p:ℚ) ∧
    (∀ b, |supplyAt p.1 b|≤(limit p:ℚ)) ∧ ∀ j, |rateAt p.1 j|≤(limit p:ℚ) := by
  have eqn := PinWalk.pair_bits p.1 p.2
  change PinWalk.bits p=_ at eqn
  have up : L p.1≤PinWalk.bits p+1 := by unfold L; omega
  exact ⟨abs_rat ((PinWalk.height_mono (PinWalk.height_bits _) (by omega : PinWalk.bits p.2≤PinWalk.bits p+1)).1),
    fun i => abs_rat (PinWalk.height_mono (supply_size p.1 i) up).1,
    fun j => abs_rat (PinWalk.height_mono (rate_size p.1 j) up).1⟩
private theorem rates_bounded (p : Query) (j) :
    Bounded (scale p) (scale p*limit p) (rateAt p.1 j) := by
  refine ⟨denominator_clears (List.mem_cons_of_mem _ (List.mem_append_right _ (List.get_mem ..))),?_⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((values p).2.2 j) (Nat.cast_nonneg _)
private theorem initial_clear (p : Query) : Scale (params p) (start p) (scale p) := by
  refine ⟨Clears.zero _,?_,⟨-(scale p:ℤ),by simp [params]⟩,denominator_clears (List.mem_cons_self ..)⟩
  rintro (e|b|s)
  · exact Clears.zero _
  · exact denominator_clears (List.mem_cons_of_mem _ (List.mem_append_left _ (List.get_mem ..)))
  · exact Clears.zero _
private theorem factor_le (p : Query) :
    factorBound (Buyers p.1) (Sites p.1) (scale p) (scale p*limit p) ≤ factor p := by
  let c := base p
  have one : 1≤c := by dsimp [c,base]; omega
  have a : scale p ≤ c := by dsimp [c,base]; omega
  have b : limit p ≤ c := by dsimp [c,base]; omega
  have lm : PinWalk.bits p ≤ limit p := by
    exact (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have nb := (len_data p).1.trans (lm.trans b)
  have ns := (len_data p).2.1.trans (lm.trans b)
  have nv : (buys p.1).length+(rates p.1).length+1 ≤ c := by
    have sumle : (buys p.1).length+(rates p.1).length ≤ PinWalk.bits p := by
      rcases p with ⟨⟨k,bs,ss,es,T⟩,t⟩
      have hb : bs.length≤PinWalk.bits bs := list_length_le_bitEncode_length _
      have hs : ss.length≤PinWalk.bits ss := list_length_le_bitEncode_length _
      simp only [buys,rates,PinWalk.pair_bits]; omega
    dsimp [c,base]; omega
  have prod : scale p*limit p≤c*c := Nat.mul_le_mul a b
  have small (k : ℕ) (hk : 1≤k) : c ≤ c^k := by simpa using Nat.pow_le_pow_right one hk
  have rate : Kintali.QuotaSweep.Routing.rateBound (Vertex (Buyers p.1) (Sites p.1)) (scale p) (scale p*limit p) ≤ c^4 := by
    simp only [Kintali.QuotaSweep.Routing.rateBound,Vertex,Fintype.card_option,Fintype.card_sum,Buyers,Sites,Fintype.card_fin,max_le_iff]
    exact ⟨a.trans (small _ (by decide)),(Nat.mul_le_mul nv (Nat.mul_le_mul (by omega : (buys p.1).length+(rates p.1).length≤c) prod)).trans_eq (by ring)⟩
  have recB : recordBound (Buyers p.1) (Sites p.1) (scale p) (scale p*limit p) ≤ c^5 := by
    unfold recordBound
    rw [← Nat.add_mul]
    simp only [Buyers,Sites,Fintype.card_fin]
    exact (Nat.mul_le_mul (by omega : (rates p.1).length+(buys p.1).length≤c) rate).trans_eq (by ring)
  unfold factorBound factor
  simp only [max_le_iff]
  refine ⟨one_le_pow₀ one,a.trans (small _ (by decide)),rate.trans (Nat.pow_le_pow_right one (by decide : 4≤10)),?_⟩
  simpa only [Buyers,Fintype.card_fin] using ((Nat.mul_le_mul nb recB).trans_eq (by ring : c*c^5=c^6)).trans (Nat.pow_le_pow_right one (by decide : 6≤10))
theorem prefix_scale (p : Query) (h : Valid p.1) (k : ℕ) :
    ∃ d : ℕ, 0<d ∧ d ≤ scale p*(factor p)^k ∧ Scale (params p) (stateAt p h k) d := by
  induction k with
  | zero => exact ⟨scale p,denominator_pos _,by simp,initial_clear p⟩
  | succ k ih =>
    obtain ⟨d,dp,db,clear⟩ := ih
    rw [stateAt,Function.iterate_succ_apply']
    change ∃ d', 0<d' ∧ d'≤_ ∧ Scale _ (event p h (stateAt p h k)) d'
    unfold event
    split
    · obtain ⟨f,fp,fb,ok⟩ := (book h).duration_scale (P:=params p) (denominator_pos (constants p)) (rates_bounded p) clear
      exact ⟨d*f,Nat.mul_pos dp fp,(Nat.mul_le_mul db (fb.trans (factor_le p))).trans_eq (by ring),ok⟩
    · exact ⟨d,dp,db.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (by unfold factor base; positivity) (Nat.le_succ _))),clear⟩
end StaticBook
end

-- EventView
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book StaticRouting
open BigOperators
def vertexIndex (z : Input) : V z ≃ Fin ((buys z).length+(rates z).length) := finSumFinEquiv
def slot (z : Input) : R z → ℕ
  | .inl e => e.val
  | .inr (.inl b) => (bids z).length+b.val
  | .inr (.inr s) => (bids z).length+(buys z).length+s.val
theorem slot_inj (z : Input) : Function.Injective (slot z) := by
  rintro (e|b|s) (f|c|j) eqn <;> simp only [slot] at eqn <;>
    first | exact congrArg Sum.inl (Fin.ext (by omega)) | exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega)) |
      exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega)) | omega
theorem packed_get {z} (s : St z) (u : R z) : (pack s).2[slot z u]?.getD 0=s.allocation u := by
  simp only [pack,records,List.map_append,List.map_map,Function.comp_def]
  rcases u with e|b|j
  · simp only [slot]
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by simp)]
    simp [e.isLt]
  · simp only [slot]
    rw [List.getElem?_append_left (by simp),List.getElem?_append_right (by simp)]
    simp [b.isLt]
  · simp only [slot]
    rw [List.getElem?_append_right (by simp)]
    simp [j.isLt]
def network (p : Query) (h : Valid p.1) (s : St p.1) : Network :=
  let K := book h
  let idx := vertexIndex p.1
  ((graph idx (K.next s.allocation),orderCodes idx K,amounts idx (injection (rateAt p.1))),
    List.ofFn (fun b : Buyers p.1 => (code idx (some (.inl b)),slot p.1 (K.worst s.allocation b))),
    List.ofFn (fun j : Sites p.1 => (code idx (some (.inr j)),slot p.1 (K.proposal s.allocation j))))
def raw (p : Query) (h : Valid p.1) (s : St p.1) : RawFrame := (network p h s,p.2,pack s)
private theorem via_ok (p : Query) (h : Valid p.1) (s : St p.1) (v : V p.1) :
    via (network p h s) (code (vertexIndex p.1) (some v)) = (book h).through s.allocation (rateAt p.1) v :=
  flow_correct (vertexIndex p.1) (book h) s.allocation (rateAt p.1) v
private theorem graph_zero (p : Query) (h : Valid p.1) (s : St p.1) :
    seedCode (network p h s).1.1 (network p h s).1.2.1=0 ↔ (book h).hasCycle s.allocation=false := by
  change seedCode (graph _ _) (orderCodes _ _)=0 ↔ _
  rw [seed_correct,hasCycle]
  cases (book h).cycleBuyer s.allocation <;> simp [code]
private theorem candidates_ok (p : Query) (h : Valid p.1) (s : St p.1) (q : ℚ) :
    q ∈ candidates (raw p h s) ↔ q ∈ (book h).times s.allocation (rateAt p.1) s.pressure p.2 := by
  unfold candidates times
  have buy : ∀ b : Buyers p.1, holding (raw p h s) (slot p.1 ((book h).worst s.allocation b)) =
      s.allocation ((book h).worst s.allocation b) := fun b => packed_get s _
  have src := via_ok p h s
  change q ∈ ((if seedCode (network p h s).1.1 (network p h s).1.2.1=0 then [p.2-s.pressure] else []) ++ _) ↔ _
  simp only [graph_zero]
  have inner : q ∈ (((network p h s).2.1.filter fun t => decide (0<via (network p h s) t.1)).map
      fun t => holding (raw p h s) t.2 / via (network p h s) t.1) ↔ q ∈ (book h).exhaustions s.allocation (rateAt p.1) := by
    rw [Book.mem_exhaustions]
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨a,⟨ha,pos⟩,eqn⟩
      obtain ⟨b,rfl⟩ := List.mem_ofFn.mp ha
      exact ⟨b,by simpa only [src] using pos,by simpa only [buy,src] using eqn⟩
    · rintro ⟨b,pos,eqn⟩
      refine ⟨_,⟨List.mem_ofFn.mpr ⟨b,rfl⟩,?_⟩,?_⟩
      · simpa only [src] using pos
      · simpa only [buy,src] using eqn
  dsimp only [raw] at inner ⊢
  rw [List.mem_append]
  apply (or_congr Iff.rfl inner).trans
  cases (book h).hasCycle s.allocation <;> simp
private theorem minimum_cert (xs : List ℚ) {d : ℚ} (hd : d ∈ xs) (lo : ∀ y ∈ xs, d≤y) :
    minimum xs=d := by
  have aux (ys : List ℚ) (a : ℚ) (le : d≤a) (all : ∀ y ∈ ys,d≤y)
      (hit : a=d ∨ d ∈ ys) : ys.foldl min a=d := by
    induction ys generalizing a with
    | nil => simpa using hit
    | cons b bs ih =>
      rw [List.foldl_cons]
      have hb := all b (by simp)
      apply ih (min a b) (le_min le hb) (fun y hy => all y (by simp [hy]))
      rcases hit with rfl|hit
      · exact Or.inl (min_eq_left hb)
      · rcases List.mem_cons.mp hit with rfl|mem
        · exact Or.inl (min_eq_right le)
        · exact Or.inr mem
  cases xs with
  | nil => simp at hd
  | cons a as => exact aux (a::as) a (lo _ (by simp)) lo (Or.inr hd)
theorem duration_ok (p : Query) (h : Valid p.1) (s : St p.1) :
    StaticRouting.duration (raw p h s)=(book h).duration s.allocation (rateAt p.1) s.pressure p.2 := by
  apply minimum_cert
  · exact (candidates_ok ..).mpr ((book h).duration_mem ..)
  · intro y hy
    exact Finset.min'_le _ y ((candidates_ok ..).mp hy)
private theorem gain_ok (p : Query) (h : Valid p.1) (s : St p.1) (u : R p.1) :
    sumPorts (network p h s) (network p h s).2.2 (slot p.1 u)=
      (book h).received s.allocation ((book h).through s.allocation (rateAt p.1)) u := by
  unfold sumPorts received
  change ((List.ofFn _).map _).sum=_
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,(slot_inj p.1).eq_iff,via_ok]
private theorem loss_ok (p : Query) (h : Valid p.1) (s : St p.1) (u : R p.1) :
    sumPorts (network p h s) (network p h s).2.1 (slot p.1 u)=
      (book h).released s.allocation ((book h).through s.allocation (rateAt p.1)) u := by
  unfold sumPorts released
  change ((List.ofFn _).map _).sum=_
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,(slot_inj p.1).eq_iff,via_ok]
theorem moved_ok (p : Query) (h : Valid p.1) (s : St p.1) (u : R p.1) :
    moved (raw p h s) (slot p.1 u) =
      (book h).move s.allocation ((book h).through s.allocation (rateAt p.1))
      ((book h).duration s.allocation (rateAt p.1) s.pressure p.2) u := by
  unfold moved Book.move direction
  rw [duration_ok]
  change (pack s).2[slot p.1 u]?.getD 0 + _ * (sumPorts (network p h s) _ _ - sumPorts (network p h s) _ _)=_
  dsimp only [raw]
  rw [packed_get,gain_ok,loss_ok]
theorem enumMap {X : Type} (n : ℕ) (f : ℕ → X) :
    (List.range n).map f=(List.finRange n).map (fun i => f i.val) := by
  apply List.ext_getElem <;> simp
theorem slot_order (z : Input) : (records z).map (slot z)=List.range (count z) := by
  unfold records count
  rw [List.range_add,List.range_add]
  simp only [List.map_append,List.map_map,Function.comp_def,slot]
  rw [enumMap _ (fun i => (bids z).length+(buys z).length+i),enumMap _ (fun i => (bids z).length+i)]
  congr 2
  apply List.ext_getElem <;> simp
theorem numeric_correct (p : Query) (h : Valid p.1) (s : St p.1) :
    numericEvent (raw p h s)=pack (event p h s) := by
  by_cases more : s.pressure<p.2
  · have sp := speed_correct (vertexIndex p.1) (book h) s.allocation
    change speedCode (network p h s).1.1 (network p h s).1.2.1 = _ at sp
    simp only [numericEvent,raw,pack,event,more,if_pos,List.length_map,num_records]
    rw [← slot_order,List.map_map]
    apply Prod.ext
    · change s.pressure+StaticRouting.duration (raw p h s)*speedCode (network p h s).1.1 (network p h s).1.2.1=_
      rw [duration_ok,sp]; rfl
    · apply List.map_congr_left
      intro e _
      change moved (raw p h s) (slot p.1 e)=_
      rw [moved_ok]
      simp only [Book.segment,Book.snapshot_eq,params]
  · simp only [numericEvent,raw,pack,event,more,if_false]
end StaticBook
end

-- SelectRecord
section
namespace StaticSelect
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP getP)
variable {A : Type} [BitstringEncoding A] {X : Type} [BitstringEncoding X]
def pick (better : X → X → Bool) (a b : X) := if better a b then b else a
omit [BitstringEncoding X] in
private theorem fold_mem (better : X → X → Bool) (xs : List X) (a : X) : xs.foldl (pick better) a ∈ a::xs := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rcases List.mem_cons.mp (ih (pick better a b)) with eqn|mem
    · rw [List.foldl_cons,eqn]; cases eqb : better a b <;> simp [pick,eqb]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
def choose (better : X → X → Bool) (d : X) (xs : List X) := xs.foldl (pick better) (xs[0]?.getD d)
theorem chooseP {better : X → X → Bool} (hc : IsPolyTime (fun p : X × X => better p.1 p.2))
    {xs : A → List X} {d : A → X} (hl : IsPolyTime xs) (hd : IsPolyTime d) (dummy : X) :
    IsPolyTime (fun a => choose better (d a) (xs a)) := by
  have old := sndP (isPolyTime_fst (α:=X × X) (β:=X))
  have new := isPolyTime_snd (α:=X × X) (β:=X)
  have step : IsPolyTime (fun p : (X × X) × X => pick better p.1.2 p.2) :=
    isPolyTime_ite (isPolyTime_comp (isPolyTime_pair old new) hc) new old
  have fold := isPolyTime_foldlCtx (isPolyTime_id (α:=X)) step Polynomial.X (by
    intro a pre tail
    rw [Polynomial.eval_X]
    change PinWalk.bits (pre.foldl (pick better) a)≤PinWalk.bits (a,pre++tail)
    rw [PinWalk.pair_bits]
    rcases List.mem_cons.mp (fold_mem better pre a) with h|h
    · rw [h]; omega
    · have b : PinWalk.bits (pre.foldl (pick better) a)≤PinWalk.bits (pre++tail) := elem_bitEncode_le_list_bitEncode (List.mem_append_left tail h)
      omega)
  have head := isPolyTime_ite (BoundedMachine.eqP (BoundedMachine.lenP hl) (isPolyTime_const 0)) hd (getP dummy hl (isPolyTime_const 0))
  have out := isPolyTime_comp (g:=fun p : X × List X => p.2.foldl (pick better) p.1) (isPolyTime_pair head hl) fold
  convert out using 1
  funext a
  cases eqn : xs a <;> simp [choose,BoundedMachine.get]
omit [BitstringEncoding X] in
theorem choose_map {Y : Type} (better : X → X → Bool) (encode : Y → X)
    (rel : Y → Y → Prop) [DecidableRel rel] (matching : ∀ a b, better (encode a) (encode b)=decide (rel b a))
    (xs : List Y) (d : Y) :
    choose better (encode d) (xs.map encode)=encode ((xs.foldl (List.argAux rel) none).getD d) := by
  have seeded (ys : List Y) (seed : Y) :
      (ys.map encode).foldl (pick better) (encode seed) =
        encode ((ys.foldl (List.argAux rel) (some seed)).getD d) := by
    induction ys generalizing seed with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,List.foldl_cons,List.argAux,pick,matching,decide_eq_true_eq]
      by_cases yes : rel y seed <;> simp [yes,ih]
  cases xs with
  | nil => rfl
  | cons x xs =>
    change (xs.map encode).foldl (pick better) (pick better (encode x) (encode x))=_
    rw [show pick better (encode x) (encode x)=encode x by simp [pick]]
    exact seeded xs x
end StaticSelect
end

-- BidCompiler
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book StaticRouting StaticSelect
abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × ℕ
abbrev Stored := Query × Snapshot
def bcode (b : ℕ) := b+1
def scode (z : Input) (s : ℕ) := (buys z).length+s+1
def rawBid (z : Input) (i : ℕ) := (bids z)[i]?.getD (0,0,0)
def bidRow (z : Input) (i : ℕ) : Row :=
  let d := rawBid z i
  ((bcode d.1,scode z d.2.1),(d.2.2,i),i)
def outsideRow (z : Input) (b : ℕ) : Row :=
  ((bcode b,0),(ceiling z,(bids z).length),(bids z).length+b)
def vacancyRow (z : Input) (j : ℕ) : Row :=
  ((0,scode z j),(ceiling z,(bids z).length),(bids z).length+(buys z).length+j)
def row (z : Input) : R z → Row
  | .inl e => bidRow z e.val
  | .inr (.inl b) => outsideRow z b.val
  | .inr (.inr j) => vacancyRow z j.val
def rows (z : Input) :=
  (List.range (bids z).length).map (bidRow z) ++ (List.range (buys z).length).map (outsideRow z) ++
  (List.range (rates z).length).map (vacancyRow z)
theorem row_table (z : Input) : rows z=(records z).map (row z) := by
  simp only [rows,records,enumMap,List.map_append,List.map_map]
  rfl
theorem row_slot (z : Input) (u : R z) : (row z u).2.2=slot z u := by rcases u with e|b|j <;> rfl
theorem buyer_rank (z : Input) (b : Buyers z) (u : R z) : (row z u).2.1.1=priority z (.inl b) u := by
  rcases u with e|b|j
  · simp [row,bidRow,rawBid,rank,priority]
  · rfl
  · rfl
theorem site_rank (z : Input) (j : Sites z) (u : R z) : (row z u).2.1.2=priority z (.inr j) u := by
  rcases u with e|b|j <;> rfl
private theorem ownerB {z} (h : Valid z) (b : Buyers z) (r : R z) :
    (row z r).1.1=bcode b.val ↔ Sum.inl b ∈ ends h r := by
  rcases r with e|a|j <;>
    simp [row,bidRow,rawBid,bcode,outsideRow,vacancyRow,ends,l,QuotaMarket.buyer,Fin.ext_iff,eq_comm]
private theorem ownerS {z} (h : Valid z) (j : Sites z) (e : Edge z) :
    (row z (bid e)).1.2=scode z j.val ↔ (book h).site e=j := by
  simp [row,bidRow,scode,rawBid,book,r,QuotaMarket.site,Fin.ext_iff,e.isLt]
def acceptRow (rs : List Row) (xs : List ℚ) (e : Row) :=
  rs.any fun d => decide (d.1.1=e.1.1 ∧ e.2.1.1<d.2.1.1 ∧ 0<xs[d.2.2]?.getD 0)
def bidsFor (z : Input) (xs : List ℚ) (b : ℕ) :=
  (rows z).filter fun d => decide (d.1.1=bcode b ∧ 0<xs[d.2.2]?.getD 0)
def offersFor (z : Input) (xs : List ℚ) (j : ℕ) :=
  (rows z).filter fun d => decide (d.1.1≠0 ∧ d.1.2=scode z j) && acceptRow (rows z) xs d
def worstRow (z : Input) (xs : List ℚ) (b : ℕ) :=
  choose (fun a d : Row => decide (a.2.1.1<d.2.1.1)) (outsideRow z b) (bidsFor z xs b)
def proposedRow (z : Input) (xs : List ℚ) (j : ℕ) :=
  choose (fun a d : Row => decide (d.2.1.2<a.2.1.2)) (vacancyRow z j) (offersFor z xs j)
theorem accept_ok {z} (h : Valid z) (s : St z) (e : Edge z) :
    acceptRow (rows z) (pack s).2 (row z (bid e))=(book h).accepts s.allocation (.inl (l h e)) (bid e) := by
  apply Bool.eq_iff_iff.mpr
  rw [Book.accepts_iff,acceptRow,List.any_eq_true,row_table]
  simp only [List.mem_map,decide_eq_true_eq]
  have own : (row z (bid e)).1.1=bcode (l h e).val := by simp [row,bidRow,rawBid,l,QuotaMarket.buyer,e.isLt]
  constructor
  · rintro ⟨_,⟨d,_,rfl⟩,hb,lt,hp⟩
    refine ⟨d,(ownerB h _ d).mp (hb.trans own),?_,?_⟩
    · change priority z (.inl (l h e)) (bid e)<priority z (.inl (l h e)) d
      simpa only [buyer_rank z (l h e)] using lt
    · simpa only [row_slot,packed_get] using hp
  · rintro ⟨d,hb,lt,hp⟩
    refine ⟨_,⟨d,(book h).complete d,rfl⟩,((ownerB h _ _).mpr hb).trans own.symm,?_,?_⟩
    · change priority z (.inl (l h e)) (bid e)<priority z (.inl (l h e)) d at lt
      simpa only [buyer_rank z (l h e)] using lt
    · simpa only [row_slot,packed_get] using hp
private theorem filter_map_eq {X Y : Type} (xs : List X) (enc : X → Y) (a : Y → Bool) (b : X → Bool)
    (eqn : ∀ x, a (enc x)=b x) : (xs.map enc).filter a = (xs.filter b).map enc := by
  induction xs with
  | nil => rfl
  | cons r rs ih => cases h : b r <;> simp [eqn,h,ih]
theorem worst_ok {z} (h : Valid z) (s : St z) (b : Buyers z) :
    worstRow z (pack s).2 b.val = row z ((book h).worst s.allocation b) := by
  have selectedList : bidsFor z (pack s).2 b.val=((book h).holdings s.allocation b).map (row z) := by
    rw [bidsFor,row_table]
    apply filter_map_eq
    intro u
    simp only [row_slot,packed_get,ownerB h]
    rfl
  rw [worstRow,selectedList]
  refine choose_map (fun a d : Row => decide (a.2.1.1<d.2.1.1)) (row z) (fun d a => (market h).rank (.inl b) a < (market h).rank (.inl b) d) ?_ ((book h).holdings s.allocation b) (outside b)
  intro a d
  simp only [buyer_rank z b]
  rfl
theorem proposal_ok {z} (h : Valid z) (s : St z) (j : Sites z) :
    proposedRow z (pack s).2 j.val=row z ((book h).proposal s.allocation j) := by
  have selectedList : offersFor z (pack s).2 j.val=((book h).offers s.allocation j).map (row z) := by
    rw [offersFor,row_table]
    apply filter_map_eq
    intro u
    rcases u with e|b|k
    · have yes : (row z (bid e)).1.1≠0 := Nat.succ_ne_zero _
      change (decide ((row z (bid e)).1.1≠0 ∧ (row z (bid e)).1.2=scode z j.val) && acceptRow _ _ _) =
        (decide (e ∈ (book h).retained ∧ (book h).site e=j) && _)
      rw [← row_table,accept_ok h]
      have retained : e ∈ (book h).retained := Finset.mem_univ _
      apply congrArg (fun t : Bool => t && (book h).accepts s.allocation (.inl (l h e)) (bid e))
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,and_iff_right yes,and_iff_right retained,ownerS h]
    · simp [row,outsideRow,scode]
    · simp [row,vacancyRow]
  rw [proposedRow,selectedList]
  refine choose_map (fun a d : Row => decide (d.2.1.2<a.2.1.2)) (row z) (fun d a => (market h).rank (.inr j) d < (market h).rank (.inr j) a) ?_ ((book h).offers s.allocation j) (vacancy j)
  intro a d
  simp only [site_rank z j]
  rfl
end StaticBook
end

-- CompileNetwork
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book StaticRouting
def buyerPorts (u : Stored) := (List.range (buys u.1.1).length).map fun b =>
  (bcode b,worstRow u.1.1 u.2.2 b)
def sitePorts (u : Stored) := (List.range (rates u.1.1).length).map fun j =>
  (scode u.1.1 j,proposedRow u.1.1 u.2.2 j)
def compile (u : Stored) : Network :=
  let bs := buyerPorts u
  let ss := sitePorts u
  (((bs.map (fun d => d.2.1.2)) ++ (ss.map (fun d => d.2.1.1)), bs.map Prod.fst,
    ((buys u.1.1).map fun _ => (0:ℚ)) ++ rates u.1.1),
    bs.map (fun d => (d.1,d.2.2.2)),ss.map (fun d => (d.1,d.2.2.2)))
private theorem buy_next (p : Query) (h : Valid p.1) (s : St p.1) (b : Buyers p.1) :
    (row p.1 ((book h).worst s.allocation b)).1.2=code (vertexIndex p.1) ((book h).next s.allocation (.inl b)) := by
  simp only [Book.next]
  cases he : (book h).worst s.allocation b with
  | inl e => simp [row,bidRow,scode,rawBid,code,vertexIndex,book,r,QuotaMarket.site,e.isLt]
  | inr v =>
    rcases v with a|j
    · rfl
    · have inc := (book h).worst_incident s.allocation b
      rw [he] at inc
      simp [book,market,ends] at inc
private theorem site_next (p : Query) (h : Valid p.1) (s : St p.1) (j : Sites p.1) :
    (row p.1 ((book h).proposal s.allocation j)).1.1=code (vertexIndex p.1) ((book h).next s.allocation (.inr j)) := by
  simp only [Book.next]
  cases he : (book h).proposal s.allocation j with
  | inl e => simp [row,bidRow,bcode,rawBid,code,vertexIndex,book,l,QuotaMarket.buyer,e.isLt]
  | inr v =>
    rcases v with b|a
    · have inc := (book h).proposal_incident s.allocation j
      rw [he] at inc
      simp [book,market,ends] at inc
    · rfl
private theorem splitVertices {z} {X : Type} (f : V z → X) :
    (List.ofFn fun i => f ((vertexIndex z).symm i))=
      (List.finRange (buys z).length).map (fun b => f (.inl b)) ++
      (List.finRange (rates z).length).map (fun j => f (.inr j)) := by
  rw [List.ofFn_add]
  change (List.ofFn fun b => f (finSumFinEquiv.symm (Fin.castAdd _ b))) ++ (List.ofFn fun j => f (finSumFinEquiv.symm (Fin.natAdd _ j))) = _
  simp only [List.ofFn_eq_map,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]
private theorem order_eq (z : Input) (h : Valid z) :
    (book h).buyerOrder=List.finRange (buys z).length := by
  simp [Book.buyerOrder,book,records,List.filterMap_map,Function.comp_def]
theorem compile_correct (p : Query) (h : Valid p.1) (s : St p.1) :
    compile (p,pack s)=network p h s := by
  have bs : buyerPorts (p,pack s)=(List.finRange (buys p.1).length).map fun b => (bcode b.val,row p.1 ((book h).worst s.allocation b)) := by
    rw [buyerPorts,enumMap]; apply List.map_congr_left; intro b _; rw [worst_ok h]
  have ss : sitePorts (p,pack s)=(List.finRange (rates p.1).length).map fun j => (scode p.1 j.val,row p.1 ((book h).proposal s.allocation j)) := by
    rw [sitePorts,enumMap]; apply List.map_congr_left; intro j _; rw [proposal_ok h]
  unfold compile network
  simp only [bs,ss,List.map_map,Function.comp_def]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  all_goals dsimp only [Prod.fst,Prod.snd]
  · unfold graph
    rw [splitVertices (fun v => code (vertexIndex p.1) ((book h).next s.allocation v))]
    simp only [buy_next,site_next]
  · simp [orderCodes,order_eq,code,vertexIndex,bcode]
  · unfold amounts
    rw [splitVertices (injection (rateAt p.1))]
    simp [injection,rateAt,List.map_const']
  · simp [List.ofFn_eq_map,code,vertexIndex,bcode,row_slot]
  · simp [List.ofFn_eq_map,code,vertexIndex,scode,row_slot]
end StaticBook
end

-- StaticClock
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book
open Kintali.QuotaSweep.Arithmetic StochasticGames.Precision
open Computability BigOperators ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP lenP getP idsP)
abbrev readB {A : Type} [BitstringEncoding A] {f : A → Input} (hf : IsPolyTime f) := fstP (sndP hf)
abbrev readS {A : Type} [BitstringEncoding A] {f : A → Input} (hf : IsPolyTime f) := fstP (sndP (sndP hf))
abbrev readE {A : Type} [BitstringEncoding A] {f : A → Input} (hf : IsPolyTime f) := fstP (sndP (sndP (sndP hf)))
variable {A X : Type} [BitstringEncoding A] [BitstringEncoding X]
theorem catP {f g : A → List X} (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun a => f a ++ g a) :=
  isPolyTime_comp (g:=fun p : List X × List X => p.1++p.2) (isPolyTime_pair hf hg) isPolyTime_append
theorem fillP {Y : Type} [BitstringEncoding Y] {f : A → List X} (hf : IsPolyTime f) (val : Y) :
    IsPolyTime (fun a => (f a).map fun _ => val) := isPolyTime_mapCtx hf (isPolyTime_const val)
def clock (p : Query) : List Bool :=
  [true] ++ (bids p.1).map (fun _ => true) ++ (buys p.1).map (fun _ => true) ++ (rates p.1).map (fun _ => true)
theorem clockP : IsPolyTime clock :=
  catP (catP (catP (isPolyTime_const [true]) (fillP (readE isPolyTime_fst) true))
    (fillP (readB isPolyTime_fst) true)) (fillP (readS isPolyTime_fst) true)
theorem clock_length (p : Query) : (clock p).length=count p.1+1 := by simp [clock,count]
def ceilingNum (p : Query) := scale p * factor p^(clock p).length * (limit p)^2
theorem ceilingNumP : IsPolyTime ceilingNum := by
  have z := isPolyTime_fst (α:=Input) (β:=ℚ)
  have consts := catP (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) (catP (readB z) (readS z))
  have den : IsPolyTime scale := isPolyTime_comp (g:=CapacityCost.denList) consts CapacityCost.denList_poly
  have lim : IsPolyTime limit := by
    change IsPolyTime (fun p : Query => 2^((bitEncode p).length+1))
    simpa using isPolyTime_pow2BitLenPow (α:=Query) 0
  have add {f g : Query → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) : IsPolyTime (fun p => f p+g p) := isPolyTime_comp (isPolyTime_pair a b) isPolyTime_addNat
  have bas : IsPolyTime base := add (add den lim) (isPolyTime_const 2)
  have power (f : Query → ℕ) (hf : IsPolyTime f) (ticks : Query → List Bool) (ht : IsPolyTime ticks) :
      IsPolyTime (fun p => (f p)^(ticks p).length) := by
    have mul := isPolyTime_comp (isPolyTime_mapCtx ht (BudgetPadding.left (C:=Bool) hf)) CapacityCost.product_poly
    simpa only [List.map_const',List.prod_replicate] using mul
  have fac : IsPolyTime factor := power base bas (fun _ => List.replicate 10 true) (isPolyTime_const _)
  have mag : IsPolyTime (fun p => (limit p)^2) := by simpa only [pow_two] using isPolyTime_comp (isPolyTime_pair lim lim) isPolyTime_mulNat
  have mul {f g : Query → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) : IsPolyTime (fun p => f p*g p) := isPolyTime_comp (isPolyTime_pair a b) isPolyTime_mulNat
  exact mul (mul den (power factor fac clock clockP)) mag
theorem prefix_feasible (p : Query) (h : Valid p.1) (ht : 0≤p.2) (k : ℕ) :
    let s := stateAt p h k
    0 ≤ s.pressure ∧ s.pressure≤p.2 ∧ (book h).Feasible (params p) s := by
  induction k with
  | zero => exact ⟨le_rfl,ht,(book h).initial_stable _ (fun _ => (h.buys_pos _ (List.get_mem ..)).le)⟩
  | succ k ih =>
    rcases ih with ⟨nn,cap,ok⟩
    rw [stateAt,Function.iterate_succ_apply']
    let s := stateAt p h k
    change 0≤(event p h s).pressure ∧ (event p h s).pressure≤p.2 ∧ (book h).Feasible (params p) (event p h s)
    by_cases more : s.pressure<p.2
    · rw [event,if_pos more]
      have hr := nonneg h
      have delta := (book h).duration_pos (fun b => (book h).worst_positive_of_flow (x:=s.allocation) hr (b:=b)) more
      have speedNN : 0≤(book h).speed s.allocation := by unfold speed; split <;> decide
      exact ⟨nn.trans (le_add_of_nonneg_right (mul_nonneg delta.le speedNN)),
        (book h).pressure_le_upper cap,(book h).feasible_segment ok hr delta.le le_rfl⟩
    · simpa only [event,if_neg more] using And.intro nn (And.intro cap ok)
private theorem atomHeight (p : Query) (h : Valid p.1) (ht : 0≤p.2) {j} (hj : j≤(clock p).length) :
    let s := stateAt p h j
    PinWalk.Height s.pressure (PinWalk.bits (ceilingNum p)) ∧
      ∀ e, PinWalk.Height (s.allocation e) (PinWalk.bits (ceilingNum p)) := by
  let s := stateAt p h j
  obtain ⟨d,dp,db,c⟩ := prefix_scale p h j
  obtain ⟨nn,cap,ok⟩ := prefix_feasible p h ht j
  have hp : 0<factor p := by unfold factor base; positivity
  have lm : 1≤limit p := Nat.one_le_two_pow
  have mag : 1≤(limit p)^2 := one_le_pow₀ lm
  have bound : d * (limit p)^2 ≤ ceilingNum p :=
    Nat.mul_le_mul_right _ (db.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hj)))
  have lim2 : (limit p:ℚ) ≤ ((limit p)^2:ℕ) := by exact_mod_cast (by nlinarith : limit p ≤ (limit p)^2)
  have rat {q : ℚ} (clr : Clears d q) (lo : 0≤q) (hi : q≤((limit p)^2:ℕ)) :
      PinWalk.Height q (PinWalk.bits (ceilingNum p)) := by
    have den := Nat.le_of_dvd dp (denominator_dvd dp clr)
    have num : (q.num:ℚ) ≤ (d * (limit p)^2 : ℕ) := by
      rw [← Rat.mul_den_eq_num,Nat.cast_mul,mul_comm q]
      exact mul_le_mul (by exact_mod_cast den) hi lo (Nat.cast_nonneg _)
    have un : q.num.natAbs ≤ d*(limit p)^2 := by
      have z : q.num≤(d*(limit p)^2:ℕ) := by exact_mod_cast num
      have pos := Rat.num_nonneg.mpr lo
      omega
    have nb : ceilingNum p ≤ 2^(PinWalk.bits (ceilingNum p)) := by
      simpa [PinWalk.bits,bitEncode_nat_eq,ofBitsLE_encodeNat] using (ofBitsLE_lt_two_pow (encodeNat (ceilingNum p))).le
    exact ⟨un.trans (bound.trans nb),den.trans ((Nat.le_mul_of_pos_right _ (by omega : 0<(limit p)^2)).trans (bound.trans nb))⟩
  have pressureCap : s.pressure≤(limit p:ℚ) := cap.trans ((le_abs_self _).trans (values p).1)
  refine ⟨rat c.pressure nn (pressureCap.trans lim2),fun e => rat (c.allocation e) (ok.nonneg _) ?_⟩
  have inc := (book h).market.degree e
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<((book h).market.ends e).card by omega)
  have used := Finset.single_le_sum (f:=fun f => if v ∈ (book h).market.ends f then s.allocation f else 0)
    (fun f _ => by split; exact ok.nonneg _; exact le_rfl) (Finset.mem_univ e)
  rw [if_pos hv,ok.balance] at used
  apply used.trans
  cases v with
  | inl b => exact ((le_abs_self _).trans ((values p).2.1 b)).trans lim2
  | inr j =>
    change rateAt p.1 j*s.pressure≤_
    rw [Nat.cast_pow,pow_two]
    exact mul_le_mul ((le_abs_self _).trans ((values p).2.2 j)) pressureCap nn (Nat.cast_nonneg _)
def pad (p : Query) := (true::clock p).flatMap fun _ =>
  (List.replicate 40 true).flatMap fun _ => List.replicate (PinWalk.bits (ceilingNum p)+1) true
theorem padP : IsPolyTime pad := by
  have ws : IsPolyTime (fun p : Query => List.replicate (PinWalk.bits (ceilingNum p)+1) true) := isPolyTime_comp (g:=fun n : ℕ => List.replicate ((bitEncode n).length+1) true) ceilingNumP isPolyTime_unaryBitLenSucc
  have block := isPolyTime_flatMapCtx (isPolyTime_const (α:=Query) (List.replicate 40 true)) (BudgetPadding.left (C:=Bool) ws)
  have h := isPolyTime_flatMapCtx (catP (isPolyTime_const [true]) clockP) (BudgetPadding.left (C:=Bool) block)
  exact h
private theorem flat_length {A B : Type} (xs : List A) (ys : List B) : (xs.flatMap (fun _ => ys)).length=xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
theorem prefix_fit (p : Query) (h : Valid p.1) (ht : 0≤p.2) {k} (hk : k≤(clock p).length) :
    BoundedMachine.size1 (pack (stateAt p h k))≤BoundedMachine.size1 (pad p) := by
  obtain ⟨hp,ha⟩ := atomHeight p h ht hk
  let W := PinWalk.bits (ceilingNum p)
  let N := count p.1
  let s := stateAt p h k
  have pressure := PinWalk.bits_height hp
  have items := FlowMachine.list_bits ((records p.1).map s.allocation) (7*(W+1)+3) (by
    intro q hq; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq; exact PinWalk.bits_height (ha e))
  have padded : (pad p).length=(N+2)*(40*(W+1)) := by
    simp only [pad,flat_length,List.length_replicate,List.length_cons,clock_length,N,W]
  have width : (pad p).length≤PinWalk.bits (pad p) := list_length_le_bitEncode_length _
  simp only [List.length_map,num_records] at items
  change PinWalk.bits ((records p.1).map s.allocation)≤_ at items
  change PinWalk.bits (pack s)+1≤PinWalk.bits (pad p)+1
  rw [pack,PinWalk.pair_bits]
  change PinWalk.bits s.pressure≤7*(W+1)+3 at pressure
  change PinWalk.bits ((records p.1).map s.allocation)≤N*(2*(7*(W+1)+3)+1) at items
  rw [padded] at width
  nlinarith only [pressure,items,width,(show 0≤N*W by omega)]
/-- Encoded clipping budget as an integer, for executing the same certified machine
without constructing its unary padding on every sweep event. -/
def storageLimit (p : Query) :=
  3 * ((count p.1+2)*(40*(PinWalk.bits (ceilingNum p)+1))) + 1
theorem storageLimit_eq (p : Query) : storageLimit p=BoundedMachine.size1 (pad p) := by
  have bits (xs : List Bool) : (bitEncode xs).length=3*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      change (delimit [b] ++ bitEncode xs).length=3*(xs.length+1)
      rw [List.length_append,length_delimit,List.length_singleton,ih]
      omega
  simp only [storageLimit,BoundedMachine.size1,bits,pad,flat_length,List.length_replicate,
    List.length_cons,clock_length]
end StaticBook
end

-- EventClosure
section
namespace StaticBook
open QuotaMarket ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib Kintali.QuotaSweep
open BoundedMachine (fstP sndP idsP getP)
def initialTable (p : Query) : Snapshot :=
  (0,(bids p.1).map (fun _ => 0) ++ buys p.1 ++ (rates p.1).map (fun _ => 0))
theorem initialTableP : IsPolyTime initialTable :=
  isPolyTime_pair (isPolyTime_const 0) (catP (catP (fillP (readE isPolyTime_fst) (0:ℚ))
    (readB isPolyTime_fst)) (fillP (readS isPolyTime_fst) (0:ℚ)))
theorem init_eq (p : Query) : initialTable p=pack (start p) := by
  unfold initialTable pack start records
  congr 1
  simp only [List.map_append,List.map_map,Function.comp_def,Book.initial,supplyAt]
  simp [List.map_const']
def takeBids (p : Query × Snapshot) := FixedCoverage.tab (bids p.1.1).length fun i => p.2.2[i]?.getD 0
theorem takeP : IsPolyTime takeBids :=
  isPolyTime_mapCtx (idsP (readE (fstP isPolyTime_fst))) (getP 0 (BudgetPadding.left (sndP isPolyTime_snd)) isPolyTime_snd)
theorem take_eq (p : Query) (s : St p.1) (e : Edge p.1) :
    edgeVal (takeBids (p,pack s)) e=s.allocation (bid e) := by
  rw [edgeVal,takeBids,FixedCoverage.tab_get]
  simp only [pack,records,List.map_append,List.map_map,Function.comp_def]
  rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by simp)]
  simp [e.isLt]
def simulate (F : Query × Snapshot → Snapshot) (p : Query) :=
  takeBids (p,BoundedMachine.boundedFold initialTable (fun u : (Query × Snapshot) × Bool => F u.1) pad p (clock p))
theorem simulate_spec {F : Query × Snapshot → Snapshot} (fc : IsPolyTime F)
    (refineF : ∀ p (h : Valid p.1), 0≤p.2 → ∀ k, k<(clock p).length →
      F (p,pack (stateAt p h k))=pack (stateAt p h (k+1))) :
    IsPolyTime (simulate F) ∧ ∀ z (h : Valid z) t, 0≤t → Good h t (edgeVal (simulate F (z,t))) := by
  let step (p : (Query × Snapshot) × Bool) := F p.1
  have sc : IsPolyTime step := isPolyTime_comp isPolyTime_fst fc
  let execute (p : Query) := BoundedMachine.boundedFold initialTable step pad p (clock p)
  have ec : IsPolyTime execute := isPolyTime_comp (isPolyTime_pair isPolyTime_id clockP)
    (BoundedMachine.boundedFold_poly initialTableP sc padP)
  refine ⟨?_,?_⟩
  · change IsPolyTime (fun p : Query => takeBids (p,execute p))
    exact isPolyTime_comp (isPolyTime_pair isPolyTime_id ec) takeP
  intro z h t ht
  let p : Query := (z,t)
  have reach (xs : List Bool) (hx : xs.length≤(clock p).length) :
      xs.foldl (fun a b => step ((p,a),b)) (initialTable p) = pack (stateAt p h xs.length) := by
    induction xs using List.reverseRecOn with
    | nil => exact init_eq p
    | append_singleton xs b ih =>
      simp only [List.length_append,List.length_singleton] at hx ⊢
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih (by omega)]
      exact refineF p h ht _ (by omega)
  have final : execute p=pack (stateAt p h (clock p).length) := by
    unfold execute
    rw [BoundedMachine.boundedFold_eq p (clock p) (by
      intro pre tail b eqn
      have len := congrArg List.length eqn
      simp only [List.length_append,List.length_cons] at len
      rw [reach pre (by omega)]
      change BoundedMachine.size1 (F (p,pack (stateAt p h pre.length))) ≤ _
      rw [refineF p h ht _ (by omega)]
      exact prefix_fit p h ht (by omega))]
    exact reach _ le_rfl
  change Good h t (edgeVal (takeBids (p,execute p)))
  rw [final,clock_length]
  have agree : edgeVal (takeBids (p,pack (stateAt p h (count z+1)))) =
      fun e : Edge z => (stateAt p h (count z+1)).allocation (bid e) := funext (take_eq p _)
  rw [agree]
  exact last_good p h ht
end StaticBook
end

-- CompileCost
section
namespace StaticBook
open QuotaMarket StaticRouting StaticSelect ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP idsP lenP eqP andP notP)
open BudgetPadding (left)
variable {A X : Type} [BitstringEncoding A] [BitstringEncoding X]
private theorem nadd {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x+b x) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_addNat
private theorem nlt {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => decide (a x<b x)) := by
  simpa only [← decide_not,not_le] using notP (isPolyTime_comp (isPolyTime_pair hb ha) isPolyTime_leNat)
theorem ceilingP {z : A → Input} (hz : IsPolyTime z) : IsPolyTime (fun x => ceiling (z x)) := by
  let maxRank (a : Input) := IntegerMachine.largest ((bids a).map fun e => e.2.2)
  have eqn (a : Input) : maxRank a=Finset.univ.sup (rank a) := by
    apply le_antisymm
    · apply (IntegerMachine.fold_max_le _ _ _).mpr
      refine ⟨Nat.zero_le _,?_⟩
      intro v mem
      obtain ⟨e,me,rfl⟩ := List.mem_map.mp mem
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp me
      exact Finset.le_sup (f:=rank a) (Finset.mem_univ i)
    · apply Finset.sup_le
      intro i _
      have upper := ((IntegerMachine.fold_max_le _ _ _).mp (le_refl (maxRank a))).2
      exact upper _ (List.mem_map.mpr ⟨(bids a).get i,List.get_mem ..,rfl⟩)
  have ranks := isPolyTime_mapCtx (readE hz) (sndP (sndP (isPolyTime_snd (α:=A) (β:=Bid))))
  have mx := isPolyTime_comp ranks IntegerMachine.largest_poly
  have result := nadd mx (isPolyTime_const 1)
  change IsPolyTime (fun x => maxRank (z x)+1) at result
  simpa only [eqn,ceiling] using result
private theorem bidRowP {z : A → Input} {i : A → ℕ} (hz : IsPolyTime z) (hi : IsPolyTime i) :
    IsPolyTime (fun x => bidRow (z x) (i x)) := by
  have b := getP ((0,0,0):Bid) (readE hz) hi
  exact isPolyTime_pair (isPolyTime_pair (nadd (fstP b) (isPolyTime_const 1))
    (nadd (nadd (lenP (readB hz)) (fstP (sndP b))) (isPolyTime_const 1)))
    (isPolyTime_pair (isPolyTime_pair (sndP (sndP b)) hi) hi)
private theorem outsideRowP {z : A → Input} {i : A → ℕ} (hz : IsPolyTime z) (hi : IsPolyTime i) :
    IsPolyTime (fun x => outsideRow (z x) (i x)) :=
  isPolyTime_pair (isPolyTime_pair (nadd hi (isPolyTime_const 1)) (isPolyTime_const 0))
    (isPolyTime_pair (isPolyTime_pair (ceilingP hz) (lenP (readE hz))) (nadd (lenP (readE hz)) hi))
private theorem vacancyRowP {z : A → Input} {i : A → ℕ} (hz : IsPolyTime z) (hi : IsPolyTime i) :
    IsPolyTime (fun x => vacancyRow (z x) (i x)) :=
  isPolyTime_pair (isPolyTime_pair (isPolyTime_const 0) (nadd (nadd (lenP (readB hz)) hi) (isPolyTime_const 1)))
    (isPolyTime_pair (isPolyTime_pair (ceilingP hz) (lenP (readE hz))) (nadd (nadd (lenP (readE hz)) (lenP (readB hz))) hi))
theorem rowsP {z : A → Input} (hz : IsPolyTime z) : IsPolyTime (fun x => rows (z x)) :=
  catP (catP (isPolyTime_mapCtx (idsP (readE hz)) (bidRowP (left hz) isPolyTime_snd))
    (isPolyTime_mapCtx (idsP (readB hz)) (outsideRowP (left hz) isPolyTime_snd)))
    (isPolyTime_mapCtx (idsP (readS hz)) (vacancyRowP (left hz) isPolyTime_snd))
private theorem anyP {xs : A → List X} {f : A × X → Bool} (hl : IsPolyTime xs) (hf : IsPolyTime f) :
    IsPolyTime (fun x => (xs x).any (fun d => f (x,d))) := by
  simpa only [List.any_eq_not_all_not] using notP (PinWalk.allP hl (notP hf))
theorem acceptP {rs : A → List Row} {xs : A → List ℚ} {e : A → Row}
    (hr : IsPolyTime rs) (hx : IsPolyTime xs) (he : IsPolyTime e) :
    IsPolyTime (fun x => acceptRow (rs x) (xs x) (e x)) := by
  have d := isPolyTime_snd (α:=A) (β:=Row)
  have test := andP (eqP (fstP (fstP d)) (left (fstP (fstP he))))
    (andP (nlt (left (fstP (fstP (sndP he)))) (fstP (fstP (sndP d))))
      (PivotMachine.ltP (isPolyTime_const 0) (getP (0:ℚ) (left hx) (sndP (sndP d)))))
  convert anyP hr test using 1
  funext x
  unfold acceptRow
  apply congrArg (fun q => (rs x).any q)
  funext d
  apply Bool.eq_iff_iff.mpr
  simp [BoundedMachine.get]
  intros
  exact decide_eq_true_iff.symm
theorem worstP {z : A → Input} {xs : A → List ℚ} {b : A → ℕ} (hz : IsPolyTime z) (hx : IsPolyTime xs) (hb : IsPolyTime b) :
    IsPolyTime (fun x => worstRow (z x) (xs x) (b x)) := by
  have d := isPolyTime_snd (α:=A) (β:=Row)
  have select := andP (eqP (fstP (fstP d)) (left (nadd hb (isPolyTime_const 1))))
    (PivotMachine.ltP (isPolyTime_const 0) (getP (0:ℚ) (left hx) (sndP (sndP d))))
  have filt : IsPolyTime (fun x => bidsFor (z x) (xs x) (b x)) := by
    convert PivotMachine.filterCtx (rowsP hz) select using 1
    funext x
    apply congrArg (fun q => (rows (z x)).filter q)
    funext d
    apply Bool.eq_iff_iff.mpr
    simp [bcode,BoundedMachine.get]
    exact decide_eq_true_iff.trans (and_congr_right fun _ => decide_eq_true_iff.symm)
  have f := isPolyTime_fst (α:=Row) (β:=Row)
  have s := isPolyTime_snd (α:=Row) (β:=Row)
  exact chooseP (nlt (fstP (fstP (sndP f))) (fstP (fstP (sndP s)))) filt (outsideRowP hz hb) default
theorem proposalP {z : A → Input} {xs : A → List ℚ} {j : A → ℕ} (hz : IsPolyTime z) (hx : IsPolyTime xs) (hj : IsPolyTime j) :
    IsPolyTime (fun x => proposedRow (z x) (xs x) (j x)) := by
  have d := isPolyTime_snd (α:=A) (β:=Row)
  have rs := rowsP hz
  have eligible := andP (andP (notP (eqP (fstP (fstP d)) (isPolyTime_const 0)))
    (eqP (sndP (fstP d)) (left (nadd (nadd (lenP (readB hz)) hj) (isPolyTime_const 1))))) (acceptP (left rs) (left hx) d)
  have filt : IsPolyTime (fun x => offersFor (z x) (xs x) (j x)) := by
    convert PivotMachine.filterCtx rs eligible using 1
    funext x
    apply congrArg (fun q => (rows (z x)).filter q)
    funext d
    apply Bool.eq_iff_iff.mpr
    simp [scode,buys]
    intro _
    exact decide_eq_true_iff
  have f := isPolyTime_fst (α:=Row) (β:=Row)
  have s := isPolyTime_snd (α:=Row) (β:=Row)
  exact chooseP (nlt (sndP (fstP (sndP s))) (sndP (fstP (sndP f)))) filt (vacancyRowP hz hj) default
theorem compileP : IsPolyTime compile := by
  have z := fstP (isPolyTime_fst (α:=Query) (β:=Snapshot))
  have xs := sndP (isPolyTime_snd (α:=Query) (β:=Snapshot))
  have i := isPolyTime_snd (α:=Stored) (β:=ℕ)
  have bs : IsPolyTime buyerPorts := isPolyTime_mapCtx (idsP (readB z))
    (isPolyTime_pair (nadd i (isPolyTime_const 1)) (worstP (left z) (left xs) i))
  have ss : IsPolyTime sitePorts := isPolyTime_mapCtx (idsP (readS z))
    (isPolyTime_pair (nadd (nadd (left (lenP (readB z))) i) (isPolyTime_const 1)) (proposalP (left z) (left xs) i))
  have e := isPolyTime_snd (α:=Stored) (β:=ℕ × Row)
  have arrows := catP (isPolyTime_mapCtx bs (sndP (fstP (sndP e)))) (isPolyTime_mapCtx ss (fstP (fstP (sndP e))))
  have ports := isPolyTime_pair (fstP e) (sndP (sndP (sndP e)))
  exact isPolyTime_pair (isPolyTime_pair arrows (isPolyTime_pair (isPolyTime_mapCtx bs (fstP e))
    (catP (fillP (readB z) (0:ℚ)) (readS z)))) (isPolyTime_pair (isPolyTime_mapCtx bs ports) (isPolyTime_mapCtx ss ports))
def update (u : Stored) := numericEvent (compile u,u.1.2,u.2)
theorem updateP : IsPolyTime update :=
  isPolyTime_comp (g:=numericEvent) (isPolyTime_pair compileP (isPolyTime_pair (sndP isPolyTime_fst) isPolyTime_snd)) numericEventP
theorem update_correct : ∀ p (h : Valid p.1), 0≤p.2 → ∀ k, k<(clock p).length →
    update (p,pack (stateAt p h k))=pack (stateAt p h (k+1)) := by
  intro p h _ k _
  unfold update
  rw [compile_correct]
  exact (numeric_correct p h (stateAt p h k)).trans (by simp only [stateAt,Function.iterate_succ_apply'])
def fixedSolve (p : Query) :=
  let budget := storageLimit p
  let initial := initialTable p
  takeBids (p,(clock p).foldl (fun s _ =>
    let next := update (p,s)
    if BoundedMachine.size1 next ≤ budget then next else initial) initial)
theorem fixedSolve_eq : fixedSolve=simulate update := by
  funext p
  simp only [fixedSolve,simulate,BoundedMachine.boundedFold,BoundedMachine.clip,storageLimit_eq]
theorem fixedSolve_spec : IsPolyTime fixedSolve ∧
    ∀ z (h : Valid z) t, 0≤t → Good h t (edgeVal (fixedSolve (z,t))) :=
  fixedSolve_eq.symm ▸ simulate_spec updateP update_correct
theorem fixed_pressure : Static := ⟨fixedSolve,fixedSolve_spec⟩
theorem quota_sweep : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H1 :=
  sweep_of_static fixed_pressure
end StaticBook
end

theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H1 := StaticBook.quota_sweep
