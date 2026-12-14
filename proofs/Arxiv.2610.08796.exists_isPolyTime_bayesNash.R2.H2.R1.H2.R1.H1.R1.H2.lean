import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Arxiv.2610.08796.exists_isPolyTime_bayesNash.R3.H1.R1.H2
-- Credit: @amtamasi

/-!
Bounded full-dimensional rational feasibility in the binary finite-machine
model. The ellipsoid algorithm is due to Khachiyan. The exact LP interface
and finite-machine arithmetic library are from @paynebrowning's board
reductions and OMA proof #35697. This is the LP dependency in Shiva Kintali's
algorithm for Vincent Conitzer's Bayesian simple security games. The list
clocks and clipped folds reuse @amtamasi's fixed-coverage development. This
proof implements a rational rank-one cut with a uniform storage grid, proves
the determinant clock and verifies exact separation, storage bounds and the
encoded iteration. For the game algorithm and LP interface see
https://shivakintali.github.io/papers/SecurityGames-short.pdf and
https://github.com/lefttosolve2/open-math-agents/pull/34819.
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

namespace PivotMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A : Type} [BitstringEncoding A]
private theorem leP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x≤h x)) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_leRat
theorem ltP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x<h x)) := by
  convert isPolyTime_comp (leP hh hf) isPolyTime_not using 1
  funext x; by_cases ht : h x ≤ f x <;> simp [ht,lt_of_not_ge,not_lt_of_ge]
end PivotMachine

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

namespace StaticBook
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A X : Type} [BitstringEncoding A] [BitstringEncoding X]
theorem catP {f g : A → List X} (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun a => f a ++ g a) :=
  isPolyTime_comp (g:=fun p : List X × List X => p.1++p.2) (isPolyTime_pair hf hg) isPolyTime_append
theorem fillP {Y : Type} [BitstringEncoding Y] {f : A → List X} (hf : IsPolyTime f) (val : Y) :
    IsPolyTime (fun a => (f a).map fun _ => val) := isPolyTime_mapCtx hf (isPolyTime_const val)
end StaticBook

namespace LPRounding
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
abbrev Row := List ℚ × ℚ
abbrev Input := ℕ × List Row
def dimList (z : Input) := (z.2[0]?.getD ([],0)).1
def dimension (z : Input) := (dimList z).length
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem times {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x*b x) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_mulNat
theorem plus {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x+b x) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_addNat
theorem dimListP : IsPolyTime dimList := fstP (getP (([],0):Row) isPolyTime_snd (isPolyTime_const 0))
def shape (z : Input) := ∀ r ∈ z.2, r.1.length=z.1

theorem dim_eq {z : Input} (sh : shape z) (ne : z.1=0 ∨ z.2≠[]) : dimension z=z.1 := by
  rcases z with ⟨n,rs⟩
  cases rs with
  | nil => simpa [dimension,dimList] using (show n=0 from ne.resolve_right (by simp)).symm
  | cons r rs => exact sh r (by simp)
end LPRounding

/- Rational central cuts for the full-dimensional ellipsoid step. A scale
within a factor of two of the square root suffices for this update. -/
namespace EllipsoidCut
def boost (u t : ℚ) := 2/(u-2*t)
def inflate (u t : ℚ) := 1+t/(u*(u-2*t))

private theorem central_identity {u t s : ℚ} (u0 : u ≠ 0) (gap : u-2*t ≠ 0) :
    -2*s/u+t/u^2+boost u t*(-s+t/u)^2 =
      (inflate u t-1)+boost u t*(s^2-s) := by
  unfold boost inflate
  field_simp
  ring

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
abbrev Form (V : Type*) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] V →ₗ[ℚ] ℚ

def updatedValue (B : Form V) (w v : V) (u τ : ℚ) : ℚ :=
  let t := B w w/τ^2
  let z := v+(1/(u*τ)) • w
  (B z z + boost u t*(B w z / τ)^2)/inflate u t

theorem retains_half {B : Form V} (symm : ∀ a b, B a b = B b a)
    (psd : ∀ a, 0 ≤ B a a) (w v : V) {u τ : ℚ}
    (ud : 2 < u) (pos : 0 < τ) (wd : 0 < B w w)
    (norm : B w w ≤ τ^2) (old : B v v ≤ 1) (cut : B w v ≤ 0) :
    updatedValue B w v u τ ≤ 1 := by
  let d := B w w
  let a := B w v
  let t := d/τ^2
  let s := -a/τ
  have hτ : τ ≠ 0 := pos.ne'
  have hu : u ≠ 0 := by linarith
  have d0 : d ≠ 0 := wd.ne'
  have ts : 0 < t := div_pos wd (sq_pos_of_pos pos)
  have t1 : t ≤ 1 := (div_le_one (sq_pos_of_pos pos)).mpr norm
  have gap : 0 < u-2*t := by linarith
  have u0 : 0 < u := by linarith
  have bb : 0 ≤ boost u t := (div_pos (by decide) gap).le
  have cc : 0 < inflate u t := by unfold inflate; positivity
  have schwarz : a^2 ≤ d*B v v := by
    have nonneg := psd (d • v - a • w)
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, ←symm w v] at nonneg
    change 0 ≤ d*(d*B v v-a*a)-a*(d*a-a*d) at nonneg
    apply (mul_le_mul_iff_right₀ (show 0 < d from wd)).mp
    nlinarith only [nonneg]
  have s0 : 0 ≤ s := div_nonneg (neg_nonneg.mpr cut) pos.le
  have s1 : s ≤ 1 := by
    apply (div_le_one pos).mpr
    have h := mul_le_mul_of_nonneg_left old wd.le
    change d * B v v ≤ d*1 at h
    change d ≤ τ^2 at norm
    nlinarith [schwarz]
  have ss : s^2-s ≤ 0 := by nlinarith [mul_nonneg s0 (sub_nonneg.mpr s1)]
  have hw : B w (v+(1/(u*τ)) • w)/τ = -s+t/u := by
    simp only [map_add,map_smul,smul_eq_mul]
    dsimp [s,t,a,d]
    field_simp
  have hz : B (v+(1/(u*τ)) • w) (v+(1/(u*τ)) • w) =
      B v v + (-2*s/u+t/u^2) := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,←symm w v]
    dsimp [s,t,a,d]
    field_simp
    ring
  change (B _ _+boost u t*(B w _/τ)^2)/inflate u t ≤ 1
  rw [div_le_one cc, hw, hz, add_assoc, central_identity hu gap.ne']
  linarith [mul_nonpos_of_nonneg_of_nonpos bb ss]

/-- Log of the shape determinant multiplier for the rank-one update. -/
theorem log_multiplier {n : ℕ} (hn : 0 < n) {t : ℝ} (lo : 1/4 ≤ t) (hi : t ≤ 1) :
    let u : ℝ := n+2
    Real.log ((1+t/(u*(u-2*t)))^n * (1-2*t/u)) ≤ -1/(4*u) := by
  dsimp only
  let u : ℝ := n+2
  change Real.log ((1+t/(u*(u-2*t)))^n * (1-2*t/u)) ≤ -1/(4*u)
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have t0 : 0 < t := by linarith
  have u0 : 0 < u := by dsimp [u]; positivity
  have gap : 0 < u-2*t := by dsimp [u]; linarith
  have pos : 0 < 1-2*t/u := sub_pos.mpr ((div_lt_one u0).mpr (by linarith))
  have inc : 0 < t/(u*(u-2*t)) := div_pos t0 (mul_pos u0 gap)
  have H : 0 < 1+t/(u*(u-2*t)) := by linarith
  rw [Real.log_mul (pow_pos H _).ne' pos.ne',Real.log_pow]
  have a := Real.log_le_sub_one_of_pos H
  have b := Real.log_le_sub_one_of_pos pos
  have bound : (n:ℝ)*(t/(u*(u-2*t))) ≤ t/u := by
    rw [←mul_div_assoc,div_le_div_iff₀ (mul_pos u0 gap) u0]
    have le : (n:ℝ) ≤ u-2*t := by dsimp [u]; linarith
    nlinarith [mul_nonneg (mul_pos t0 u0).le (sub_nonneg.mpr le)]
  have last : 1/(4*u) ≤ t/u := by rw [div_le_div_iff₀ (by positivity) u0]; nlinarith [mul_nonneg u0.le (sub_nonneg.mpr lo)]
  rw [add_sub_cancel_left] at a
  rw [show 1-2*t/u-1 = -2*(t/u) by ring] at b
  rw [show -1/(4*u) = -(1/(4*u)) by ring]
  linarith [mul_le_mul_of_nonneg_left a n0.le]

end EllipsoidCut

/- Binary finite-machine normalization for a rational central cut. The machine
looks up a power of two at the midpoint of the input's canonical bit string.
This gives a factor-two upper approximation to the positive square root. -/
namespace EllipsoidCut
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt

private theorem powers_length (k : ℕ) : (revPows k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [revPows, ih]

private theorem powers_get (k i : ℕ) (h : i < k) :
    (revPows k)[i]?.getD 1 = 2 ^ (k - 1 - i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [revPows]
    | succ i =>
      simp only [revPows, List.getElem?_cons_succ]
      rw [ih i (by omega)]
      congr 1
      omega

def upperPower (n : ℕ) : ℕ :=
  let ps := revPows (encodeNat n).length
  2 * BoundedMachine.get 1 ps (ps.length / 2)

theorem upperPowerP : IsPolyTime upperPower := by
  have ps := isPolyTime_powersDesc
  have mid := isPolyTime_comp (isPolyTime_pair (BoundedMachine.lenP ps) (isPolyTime_const 2)) isPolyTime_divNat
  exact LPRounding.times (isPolyTime_const 2) (BoundedMachine.getP 1 ps mid)

theorem upperPower_bounds {n : ℕ} (hn : 0 < n) :
    n ≤ upperPower n ^ 2 ∧ upperPower n ^ 2 ≤ 4 * n := by
  rcases encodeNat_canonical n with empty | last
  · have e := ofBitsLE_encodeNat n
    rw [empty] at e
    change 0 = n at e
    omega
  let k := (encodeNat n).length
  have hp : 0 < k := List.length_pos_iff.mpr (getLast?_ne_nil last)
  have lo := two_pow_pred_le_of_getLast_true last
  have hi := ofBitsLE_lt_two_pow (encodeNat n)
  rw [ofBitsLE_encodeNat] at lo hi
  change 2^(k-1) ≤ n at lo
  change n < 2^k at hi
  have e : upperPower n = 2^(k-1-k/2+1) := by
    change 2*((revPows k)[(revPows k).length/2]?.getD 1) = _
    rw [powers_length, powers_get _ _ (by omega), pow_succ]
    exact Nat.mul_comm _ _
  rw [e, ← pow_mul]
  constructor
  · exact hi.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      _ ≤ 2^((k-1)+2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4*2^(k-1) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ lo

def scale (q : ℚ) : ℚ := (upperPower (q.num.natAbs * q.den) : ℚ) / (q.den : ℚ)

theorem scaleP : IsPolyTime scale := by
  have p := LPRounding.times (isPolyTime_comp isPolyTime_ratNum isPolyTime_intNatAbs) isPolyTime_ratDen
  have u := isPolyTime_comp (isPolyTime_comp p upperPowerP) isPolyTime_natToInt
  unfold scale
  simpa only [Int.cast_natCast] using
    isPolyTime_comp (g := fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ)) (isPolyTime_pair u isPolyTime_ratDen) isPolyTime_divIntRat

theorem scale_bounds {q : ℚ} (hq : 0 < q) :
    0 < scale q ∧ q ≤ scale q ^ 2 ∧ scale q ^ 2 ≤ 4*q := by
  have hnum := Rat.num_pos.mpr hq
  have hden : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
  have absnum : (q.num.natAbs : ℤ) = q.num := by rw [Int.natCast_natAbs, abs_of_pos hnum]
  have hnat : 0 < q.num.natAbs := by omega
  obtain ⟨lo,hi⟩ := upperPower_bounds (Nat.mul_pos hnat q.den_pos)
  let v := upperPower (q.num.natAbs*q.den)
  have ve : 0 < v := by
    have hp := Nat.mul_pos hnat q.den_pos
    change _ ≤ v^2 at lo
    by_contra! h
    have hv : v = 0 := by omega
    rw [hv] at lo
    exact (Nat.not_le_of_gt hp) (by simpa only [Nat.zero_pow (by decide : 0 < 2)] using lo)
  have aq : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) absnum
  have qd := (div_eq_iff hden.ne').mp (Rat.num_div_den q)
  have l : (q.num.natAbs:ℚ)*q.den ≤ (v:ℚ)^2 := by exact_mod_cast lo
  have h : (v:ℚ)^2 ≤ 4*((q.num.natAbs:ℚ)*q.den) := by exact_mod_cast hi
  rw [aq, qd] at l h
  change 0 < (v:ℚ)/q.den ∧ q ≤ ((v:ℚ)/q.den)^2 ∧ ((v:ℚ)/q.den)^2 ≤ 4*q
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hden), div_le_iff₀ (sq_pos_of_pos hden)]
  exact ⟨div_pos (by exact_mod_cast ve) hden, by linarith, by linarith⟩

end EllipsoidCut

/- Determinant decrease for the rational rank-one shape update. The cut
normal is a, w is the current shape times a, and d is their pairing. -/
namespace EllipsoidCut
open Matrix
variable {n : ℕ}
abbrev Shape (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def nextShape (A : Shape n) (a : Fin n → ℚ) (τ : ℚ) : Shape n :=
  let w := A *ᵥ a
  let u : ℚ := n+2
  let t := (a ⬝ᵥ w)/τ^2
  inflate u t • (A * (1+replicateCol Unit a *
    replicateRow Unit (fun i => (-2/(u*τ^2))*w i)))

theorem det_next (A : Shape n) (a : Fin n → ℚ) {τ : ℚ} (pos : 0 < τ) :
    let u : ℚ := n+2
    let t := (a ⬝ᵥ A *ᵥ a)/τ^2
    (nextShape A a τ).det = A.det * (inflate u t)^n * (1-2*t/u) := by
  let w := A *ᵥ a
  let u : ℚ := n+2
  let t := (a ⬝ᵥ w)/τ^2
  have dot : (fun i => (-2/(u*τ^2))*w i) ⬝ᵥ a = (-2/(u*τ^2))*(a ⬝ᵥ w) := by
    rw [dotProduct_comm a w]
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  have form : 1 + (-2/(u*τ^2))*(a ⬝ᵥ w) = 1-2*t/u := by
    dsimp only [t]
    have hu : u ≠ 0 := by dsimp [u]; positivity
    field_simp [pos.ne']
    ring
  have rank := det_one_add_replicateCol_mul_replicateRow (ι:=Unit) a (fun i => (-2/(u*τ^2))*w i)
  rw [dot,form] at rank
  unfold nextShape
  dsimp only
  rw [det_smul,det_mul,Fintype.card_fin]
  rw [show (1+replicateCol Unit a * replicateRow Unit (fun i => (-2/(u*τ^2))*w i) : Matrix (Fin n) (Fin n) ℚ).det = _ from rank]
  change inflate u t^n * (A.det*(1-2*t/u)) = A.det*inflate u t^n*(1-2*t/u)
  ring

theorem normalized_det_progress (A : Shape n) (a : Fin n → ℚ) (hn : 0 < n)
    (det_pos : 0 < A.det) (d_pos : 0 < a ⬝ᵥ A *ᵥ a) :
    let τ := scale (a ⬝ᵥ A *ᵥ a)
    Real.log (((nextShape A a τ).det : ℝ) / (A.det : ℝ)) ≤ -1/(4*((n:ℝ)+2)) := by
  let d := a ⬝ᵥ A *ᵥ a
  let τ := scale d
  let t := d/τ^2
  let u : ℚ := n+2
  obtain ⟨pos,lower,upper⟩ := scale_bounds d_pos
  have sq : 0 < τ^2 := sq_pos_of_pos pos
  have lo : 1/4 ≤ t := (le_div_iff₀ sq).mpr (by linarith)
  have hi : t ≤ 1 := (div_le_one sq).mpr lower
  have rat : (nextShape A a τ).det / A.det = inflate u t^n * (1-2*t/u) := by
    rw [det_next A a pos]
    change A.det*inflate u t^n*(1-2*t/u)/A.det = _
    field_simp
  have ratio := congrArg (fun x : ℚ => (x:ℝ)) rat
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, inflate,u] at ratio
  change Real.log (((nextShape A a τ).det : ℝ) / (A.det : ℝ)) ≤ _
  rw [ratio]
  have lower_real := (Rat.cast_le (K:=ℝ)).mpr lo
  norm_num at lower_real
  exact log_multiplier hn lower_real (by exact_mod_cast hi)

end EllipsoidCut

/- Unrounded rational central cut on explicit binary lists. The runtime of
one invocation is unconditional, including on malformed lists. -/
namespace EllipsoidCut.Machine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open BudgetPadding (left total sumP)
abbrev Vec := List ℚ
abbrev Mat := List Vec
abbrev Input := (Vec × Mat) × Vec

def dot (a b : Vec) := total a.length fun j => get 0 a j * get 0 b j
def imageVec (p : Input) := p.1.2.map (fun row => dot row p.2)
def measure (p : Input) := dot p.2 (imageVec p)
def indices (p : Input) := List.range p.1.1.length
def dim (p : Input) : ℚ := (p.1.1.length:ℚ)+2
def tau (p : Input) := scale (measure p)
def fraction (p : Input) := measure p/(tau p*tau p)
def gain (p : Input) := inflate (dim p) (fraction p)
def shift (p : Input) : ℚ := 1/(dim p*tau p)
def coeff (p : Input) : ℚ := 2/(dim p*(tau p*tau p))
def run (p : Input) : Vec × Mat :=
  ((indices p).map (fun i => get 0 p.1.1 i - shift p * get 0 (imageVec p) i),
   (indices p).map (fun i => (indices p).map (fun j =>
    gain p * (get 0 (get [] p.1.2 i) j - coeff p * get 0 (imageVec p) i * get 0 (imageVec p) j))))

variable {S : Type} [BitstringEncoding S]
private theorem mul {f g : S → ℚ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x*g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_mulRat
private theorem sub {f g : S → ℚ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x-g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_subRat
private theorem add {f g : S → ℚ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x+g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_addRat

-- Rational reciprocal machine from the earlier checked breakpoint calculation.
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

private theorem divQ {f g : S → ℚ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x/g x) := by
  simpa only [div_eq_mul_inv] using mul hf (isPolyTime_comp hg inv_cost)
private theorem dotP {a b : S → Vec} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => dot (a x) (b x)) := sumP (idsP ha)
  (mul (getP (0:ℚ) (left ha) isPolyTime_snd) (getP (0:ℚ) (left hb) isPolyTime_snd))
theorem runP : IsPolyTime run := by
  have c := fstP (isPolyTime_fst (α:=Vec × Mat) (β:=Vec))
  have m := sndP (isPolyTime_fst (α:=Vec × Mat) (β:=Vec))
  have a := isPolyTime_snd (α:=Vec × Mat) (β:=Vec)
  have w : IsPolyTime imageVec := isPolyTime_mapCtx m (dotP isPolyTime_snd (left a))
  have d : IsPolyTime measure := dotP a w
  have ids : IsPolyTime indices := idsP c
  have u : IsPolyTime dim := add (isPolyTime_comp (lenP c) isPolyTime_natToRat) (isPolyTime_const 2)
  have τ : IsPolyTime tau := isPolyTime_comp (g:=EllipsoidCut.scale) d EllipsoidCut.scaleP
  have t : IsPolyTime fraction := divQ d (mul τ τ)
  have C : IsPolyTime gain := add (isPolyTime_const 1)
    (divQ t (mul u (sub u (mul (isPolyTime_const 2) t))))
  have h : IsPolyTime shift := divQ (isPolyTime_const 1) (mul u τ)
  have k : IsPolyTime coeff := divQ (isPolyTime_const 2) (mul u (mul τ τ))
  have i := isPolyTime_snd (α:=Input) (β:=ℕ)
  have wi := getP (0:ℚ) (left w) i
  have cen := isPolyTime_mapCtx ids (sub (getP (0:ℚ) (left c) i) (mul (left h) wi))
  have row := getP ([]:Vec) (left m) i
  have j := isPolyTime_snd (α:=Input × ℕ) (β:=ℕ)
  have entry := getP (0:ℚ) (left row) j
  have prod := mul (left (mul (left k) wi)) (getP (0:ℚ) (left (left w)) j)
  exact isPolyTime_pair cen (isPolyTime_mapCtx ids (isPolyTime_mapCtx (left ids)
    (mul (left (left C)) (sub entry prod))))

open Matrix
variable {n : ℕ}
def rows (A : Shape n) := List.ofFn fun i => List.ofFn (A i)
def input (c : Fin n → ℚ) (A : Shape n) (a : Fin n → ℚ) : Input := ((List.ofFn c,rows A),List.ofFn a)
private theorem read_vec (v : Fin n → ℚ) (i : Fin n) : get 0 (List.ofFn v) i.val = v i := by
  simp [BoundedMachine.get,i.isLt]
private theorem dot_eq (a b : Fin n → ℚ) : dot (List.ofFn a) (List.ofFn b) = a ⬝ᵥ b := by
  simp [dot,BudgetPadding.total_eq,read_vec,dotProduct]
private theorem image_eq (c a : Fin n → ℚ) (A : Shape n) :
    imageVec (input c A a) = List.ofFn (A *ᵥ a) := by
  simp only [imageVec,input,rows,List.map_ofFn,Function.comp_def,dot_eq]
  rfl
theorem run_eq (c a : Fin n → ℚ) (A : Shape n) :
    let d := a ⬝ᵥ A *ᵥ a
    let τ := scale d
    let u : ℚ := n+2
    let w := A *ᵥ a
    run (input c A a) =
      (List.ofFn (fun i => c i-(1/(u*τ))*w i),rows (nextShape A a τ)) := by
  let w := A *ᵥ a
  let d := a ⬝ᵥ w
  let τ := scale d
  let u : ℚ := n+2
  have dim_eq : dim (input c A a) = u := by simp [dim,input,u]
  have d_eq : measure (input c A a) = d := by
    rw [measure,image_eq]
    exact dot_eq _ _
  have ids_eq : indices (input c A a) = List.range n := by simp [indices,input]
  have Aij (i j : Fin n) : get 0 (get [] (rows A) i.val) j.val = A i j := by
    simp [rows,BoundedMachine.get,i.isLt,j.isLt]
  have outer (i j : Fin n) :
      (A*(1+replicateCol Unit a * replicateRow Unit (fun k => (-2/(u*τ^2))*w k)) : Matrix (Fin n) (Fin n) ℚ) i j =
      A i j - 2/(u*(τ*τ))*w i*w j := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc]
    simp only [Matrix.add_apply,Matrix.mul_apply,replicateCol,replicateRow,Matrix.of_apply,
      Fintype.sum_unique]
    change A i j + w i * ((-2/(u*τ^2))*w j) = _
    rw [sq]
    ring
  dsimp only
  simp only [run,ids_eq,FlowMachine.range_map,shift,coeff,gain,fraction,dim_eq,tau,d_eq,image_eq]
  congr 1
  · exact congrArg List.ofFn (funext fun i => by rw [show (input c A a).1.1=List.ofFn c from rfl,read_vec,read_vec])
  · unfold rows
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    change inflate u (d/(τ*τ))*(get 0 (get [] (rows A) i.val) j.val-2/(u*(τ*τ))*get 0 (List.ofFn w) i.val*get 0 (List.ofFn w) j.val) = _
    rw [Aij,read_vec,read_vec]
    change _ = inflate u (d/τ^2) * _
    rw [outer,sq]

end EllipsoidCut.Machine

/- Rounding a rational shape onto a common grid. The diagonal allowance
bounds the error on every rational vector in any dimension. -/
namespace EllipsoidCut.Grid
open Matrix BigOperators
variable {n : ℕ}

def quad (A : Shape n) (x : Fin n → ℚ) := ∑ i, ∑ j, x i * A i j * x j
def mass (x : Fin n → ℚ) := ∑ i, (x i)^2
def mesh (k : ℕ) (q : ℚ) : ℚ := (⌊(k:ℚ)*q⌋ : ℚ)/k

theorem mesh_error {k : ℕ} (hk : 0 < k) (q : ℚ) : |mesh k q - q| ≤ 1/(k:ℚ) := by
  have pos : (0:ℚ) < k := by exact_mod_cast hk
  have lower := Int.floor_le ((k:ℚ)*q)
  have upper := Int.lt_floor_add_one ((k:ℚ)*q)
  rw [abs_le,mesh,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> field_simp [pos.ne'] <;> nlinarith

private theorem entry_error {A B : Shape n} {e : ℚ} (he : 0 ≤ e)
    (err : ∀ i j, |B i j-A i j| ≤ e) (x : Fin n → ℚ) :
    quad B x - quad A x ≤ n*e*mass x := by
  have one (i j : Fin n) :
      x i * B i j * x j - x i * A i j * x j ≤ e/2*((x i)^2+(x j)^2) := by
    calc
      _ = x i*(B i j-A i j)*x j := by ring
      _ ≤ |x i*(B i j-A i j)*x j| := le_abs_self _
      _ = |B i j-A i j| *(|x i| *|x j|) := by rw [abs_mul,abs_mul]; ring
      _ ≤ e*(|x i| *|x j|) := mul_le_mul_of_nonneg_right (err i j) (by positivity)
      _ ≤ _ := by
        have diff := sq_nonneg (|x i|-|x j|)
        nlinarith [mul_nonneg he diff, sq_abs (x i), sq_abs (x j),
          mul_nonneg he (sq_nonneg (|x i|-|x j|)),
          congrArg (fun v : ℚ => e*v) (sq_abs (x i)),congrArg (fun v : ℚ => e*v) (sq_abs (x j))]
  unfold quad
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, e/2*((x i)^2+(x j)^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [←Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => one i j
    _ = _ := by
      simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,mass]
      ring

def rounded (k : ℕ) (A : Shape n) : Shape n := fun i j =>
  mesh k (A i j) + if i=j then (n:ℚ)/k else 0

theorem rounded_sandwich (A : Shape n) {k : ℕ} (hk : 0 < k) (x : Fin n → ℚ) :
    quad A x ≤ quad (rounded k A) x ∧
    quad (rounded k A) x ≤ quad A x + (2*n/k)*mass x := by
  let B : Shape n := fun i j => mesh k (A i j)
  have e : (0:ℚ) ≤ 1/k := by positivity
  have err (i j) : |B i j-A i j| ≤ 1/(k:ℚ) := mesh_error hk _
  have ub := entry_error e err x
  have lb := entry_error (A:=B) (B:=A) e (fun i j => by rw [abs_sub_comm]; exact err i j) x
  have eqn : quad (rounded k A) x = quad B x + (n/k:ℚ)*mass x := by
    unfold quad rounded mass
    simp only [mul_add,add_mul,Finset.sum_add_distrib]
    congr 1
    simp only [mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eqn]
  constructor <;> linarith [show (n:ℚ)/k = n*(1/k) by ring,
    show (n:ℚ)/k*mass x = n*(1/k)*mass x by ring,
    show (2*n/k:ℚ)*mass x = 2*(n*(1/k)*mass x) by ring]

open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
def quotient (p : ℤ × ℕ) : ℤ :=
  if p.1 < 0 then -(((p.1.natAbs-1)/p.2 : ℕ) : ℤ)-1 else ((p.1.natAbs/p.2 : ℕ):ℤ)

theorem quotient_eq (z : ℤ) {k : ℕ} (hp : 0 < k) : quotient (z,k) = z/k := by
  cases k with
  | zero => omega
  | succ k =>
    cases z with
    | ofNat a => simp [quotient]
    | negSucc a =>
      simp only [quotient,Int.negSucc_lt_zero,if_true,Int.natAbs_negSucc,
        Nat.succ_sub_one,Int.negSucc_ediv_ofNat_succ]
      change -(↑(a/(k+1)):ℤ)-1 = Int.negSucc (a/(k+1))
      omega

theorem quotientP : IsPolyTime quotient := by
  have z := isPolyTime_fst (α:=ℤ) (β:=ℕ)
  have a := isPolyTime_comp z isPolyTime_intNatAbs
  have div {v : ℤ × ℕ → ℕ} (hv : IsPolyTime v) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_pair hv isPolyTime_snd) isPolyTime_divNat) isPolyTime_natToInt
  have small := isPolyTime_comp (isPolyTime_pair a (isPolyTime_const 1)) isPolyTime_subNat
  have neg := BoundedMachine.subP (BoundedMachine.subP (isPolyTime_const (0:ℤ)) (div small)) (isPolyTime_const 1)
  unfold quotient
  simpa only [zero_sub,decide_eq_true_eq] using
    BoundedMachine.ifP (BoundedMachine.ltP z (isPolyTime_const 0)) neg (div a)

theorem floorP : IsPolyTime (fun q : ℚ => ⌊q⌋) := by
  have h := isPolyTime_comp (isPolyTime_pair isPolyTime_ratNum isPolyTime_ratDen) quotientP
  convert h using 1
  funext q
  exact Rat.floor_def'.trans (quotient_eq q.num q.den_pos).symm

theorem meshP : IsPolyTime (fun p : ℕ × ℚ => mesh p.1 p.2) := by
  have scaled := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_natToRat)
    (isPolyTime_snd (α:=ℕ) (β:=ℚ))) isPolyTime_mulRat
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_comp scaled floorP) isPolyTime_fst) isPolyTime_divIntRat

/-- Explicit common denominator and numerator magnitude for storing each entry. -/
theorem rounded_code (A : Shape n) {k : ℕ} (hk : 0 < k) (i j : Fin n) :
    ∃ m : ℤ, rounded k A i j = (m:ℚ)/k ∧ (|m|:ℚ) ≤ k*|A i j|+1+n := by
  let m := ⌊(k:ℚ)*A i j⌋
  have pos : (0:ℚ) < k := by exact_mod_cast hk
  have lo : (k:ℚ)*A i j < (m:ℚ)+1 := Int.lt_floor_add_one _
  have hi : (m:ℚ) ≤ (k:ℚ)*A i j := Int.floor_le _
  have lp := mul_le_mul_of_nonneg_left (neg_abs_le (A i j)) pos.le
  have hp := mul_le_mul_of_nonneg_left (le_abs_self (A i j)) pos.le
  by_cases eqn : i=j
  · refine ⟨m+n,?_,?_⟩
    · simp [rounded,mesh,m,eqn,add_div]
    · rw [Int.cast_add,Int.cast_natCast,abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) n]
  · refine ⟨m,by simp [rounded,mesh,m,eqn],?_⟩
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) n]

end EllipsoidCut.Grid

/- Determinant comparison for positive rational shapes, by completing squares
and eliminating a pivot. No spectral extension of the base field is needed. -/
namespace EllipsoidCut.Order
open Matrix BigOperators Grid
abbrev Vec (n : ℕ) := Fin n → ℚ
def Sym {n} (A : Shape n) := ∀ i j, A i j = A j i
def Positive {n} (A : Shape n) := ∀ x : Vec n, x ≠ 0 → 0 < quad A x
def Below {n} (A B : Shape n) := ∀ x : Vec n, quad A x ≤ quad B x

variable {n : ℕ}
def pivot (A : Shape (n+1)) := A 0 0
def tailRow (A : Shape (n+1)) (x : Vec n) := ∑ j, A 0 j.succ * x j
def schur (A : Shape (n+1)) : Shape n := fun i j =>
  A i.succ j.succ - A i.succ 0 * A 0 j.succ / pivot A

theorem pivot_eq (A : Shape (n+1)) : quad A (Fin.cons 1 (0 : Vec n)) = pivot A := by
  simp [quad,Fin.sum_univ_succ,pivot]
theorem pivot_pos (A : Shape (n+1)) (h : Positive A) : 0 < pivot A := by
  rw [←pivot_eq]
  apply h
  intro e
  have := congrFun e 0
  norm_num at this

private theorem complete (A : Shape (n+1)) (s : Sym A) (hp : pivot A ≠ 0) (x : Vec n) (t : ℚ) :
    quad A (Fin.cons t x) = quad (schur A) x + pivot A*(t+tailRow A x/pivot A)^2 := by
  have elem (i j : Fin n) : x i*schur A i j*x j =
      x i*A i.succ j.succ*x j - (A 0 i.succ*x i)*(A 0 j.succ*x j)/pivot A := by
    rw [schur,s i.succ 0]; ring
  have corr : (∑ i, ∑ j, (A 0 i.succ*x i)*(A 0 j.succ*x j)/pivot A) =
      (tailRow A x)^2/pivot A := by
    simp only [←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul,tailRow,sq]
  have left : (∑ j : Fin n, t*A 0 j.succ*x j) = t*tailRow A x := by
    simp only [mul_assoc,tailRow,Finset.mul_sum]
  have right : (∑ i : Fin n, x i*A i.succ 0*t) = tailRow A x*t := by
    rw [tailRow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [s i.succ 0,mul_comm (x i)]
  simp only [quad,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,elem,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,corr,left,right]
  change t*pivot A*t+_+_ = _
  field_simp
  ring

private theorem tail_ne {x : Vec n} (hx : x ≠ 0) (t : ℚ) : (Fin.cons t x : Vec (n+1)) ≠ 0 := by
  intro e
  apply hx
  funext i
  exact congrFun e i.succ

private theorem min_eq (A : Shape (n+1)) (s : Sym A) (hp : pivot A ≠ 0) (x : Vec n) :
    quad A (Fin.cons (-(tailRow A x/pivot A)) x) = quad (schur A) x := by
  rw [complete A s hp]
  ring

private theorem det_pivot (A : Shape (n+1)) (hp : pivot A ≠ 0) :
    A.det = pivot A*(schur A).det := by
  let b : Vec (n+1) := Fin.cons 0 (fun i => - A i.succ 0 / pivot A)
  let e : Vec (n+1) := Fin.cons 1 0
  let E : Shape (n+1) := 1 + replicateCol Unit b * replicateRow Unit e
  have dE : E.det=1 := by
    rw [show E.det = 1+e ⬝ᵥ b from det_one_add_replicateCol_mul_replicateRow (ι:=Unit) b e]
    simp [dotProduct,e,b,Fin.sum_univ_succ]
  have row (j : Fin (n+1)) : (∑ k, e k * A k j) = A 0 j := by simp [e,Fin.sum_univ_succ]
  have elim (i j) : (E*A) i j = A i j + b i * A 0 j := by
    rw [show E*A = A + replicateCol Unit b * (replicateRow Unit e * A) by
      simp only [E,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc]]
    simp [Matrix.mul_apply,replicateRow,replicateCol,row]
  have first : (E*A) 0 0 = pivot A := by simp [elim,b,pivot]
  have below (i : Fin n) : (E*A) i.succ 0 = 0 := by
    rw [elim]; change _ + (-_ / pivot A)*pivot A = 0
    field_simp
    ring
  have sub : (E*A).submatrix (Fin.succAbove 0) Fin.succ = schur A := by
    ext i j
    simp only [submatrix_apply,Fin.succAbove_zero,elim,b,Fin.cons_succ,schur]
    ring
  have eqn := det_succ_column_zero (E*A)
  rw [Fin.sum_univ_succ] at eqn
  simp only [Fin.val_zero,pow_zero,one_mul,first,sub,below,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero] at eqn
  rw [det_mul,dE,one_mul] at eqn
  exact eqn

theorem det_compare {A B : Shape n} (sa : Sym A) (sb : Sym B)
    (pa : Positive A) (le : Below A B) : 0 < A.det ∧ A.det ≤ B.det := by
  induction n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n ih =>
    have pb : Positive B := fun x hx => (pa x hx).trans_le (le x)
    have a := pivot_pos A pa
    have b := pivot_pos B pb
    have pivotLe : pivot A ≤ pivot B := by simpa only [pivot_eq] using le (Fin.cons 1 (0 : Vec n))
    have sy {M : Shape (n+1)} (sm : Sym M) : Sym (schur M) := by
      intro i j
      simp only [schur]
      rw [sm i.succ j.succ,sm i.succ 0,sm j.succ 0]
      ring
    have pd : Positive (schur A) := by
      intro x hx
      rw [← min_eq A sa a.ne' x]
      exact pa _ (tail_ne hx _)
    have order : Below (schur A) (schur B) := by
      intro x
      rw [← min_eq B sb b.ne' x]
      apply le_trans _ (le _)
      rw [complete A sa a.ne']
      exact le_add_of_nonneg_right (mul_nonneg a.le (sq_nonneg _))
    obtain ⟨positive,cmp⟩ := ih (sy sa) (sy sb) pd order
    rw [det_pivot A a.ne',det_pivot B b.ne']
    exact ⟨mul_pos a positive,mul_le_mul pivotLe cmp positive.le b.le⟩

end EllipsoidCut.Order

/- A uniform grid from the promised interior cube. The same denominator works
at all iterations because each containing shape is wide in every direction. -/
namespace EllipsoidCut.Precision
open Matrix BigOperators Grid _root_.EllipsoidCut.Order
variable {n : ℕ}
def support (A : Shape n) (c p : Vec n) := ∀ v : Vec n, (v ⬝ᵥ (p-c))^2 ≤ quad A v
def cube (o : Vec n) (δ : ℚ) (p : Vec n) := ∀ i, |p i - o i| ≤ δ
def width (v : Vec n) := ∑ i, |v i|
def stepSize (n : ℕ) : ℚ := 1/(64*(n+1)*(n+2))
def denom (n : ℕ) (δ : ℚ) : ℕ := 128*(n+1)^2*(n+2)*δ.den^2
def expanded (A : Shape n) : Shape n := ((1+stepSize n)^2) • A
def store (δ : ℚ) (A : Shape n) := rounded (denom n δ) (expanded A)
def center (δ : ℚ) (c : Vec n) : Vec n := fun i => mesh (denom n δ) (c i)

theorem weights (n : ℕ) (δ : ℚ) (hd : 0 < δ) :
    0 < denom n δ ∧ 0 < stepSize n ∧ stepSize n ≤ 1 ∧
    1/(denom n δ:ℚ) ≤ stepSize n*δ ∧ 2*n/(denom n δ:ℚ) ≤ stepSize n*δ^2 := by
  have dp := δ.den_pos
  have D : (1:ℚ) ≤ δ.den := by exact_mod_cast dp
  have one : (1:ℚ) ≤ δ*δ.den := by rw [Rat.mul_den_eq_num]; exact_mod_cast (Rat.num_pos.mpr hd)
  have sq : (1:ℚ) ≤ (δ*δ.den)^2 := by nlinarith [sq_nonneg (δ*δ.den-1)]
  have dp' : (0:ℚ) < δ.den := by positivity
  have n0 : (0:ℚ) ≤ n := by positivity
  simp only [denom,stepSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  refine ⟨by positivity,by positivity,(div_le_one (by positivity)).mpr (by nlinarith),?_,?_⟩
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr one) (show 0 ≤ (δ.den:ℚ)*((n:ℚ)+1) by positivity),
      mul_nonneg (sub_nonneg.mpr D) (show 0 ≤ (n:ℚ)+1 by positivity)]
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr sq) (show 0 ≤ (n:ℚ)+1 by positivity)]

theorem width_sq (v : Vec n) : mass v ≤ width v ^ 2 := by
  simpa only [mass,width,sq_abs] using
    (Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun i => |v i|) (fun i _ => abs_nonneg _))

theorem cube_width {A : Shape n} {c o : Vec n} {δ : ℚ} (hd : 0 ≤ δ)
    (inside : ∀ p, cube o δ p → support A c p) (v : Vec n) :
    (δ*width v)^2 ≤ quad A v := by
  let f : Vec n := fun i => if 0 ≤ v i then δ else -δ
  have absF (i) : |f i| = δ := by dsimp [f]; split <;> simp [abs_of_nonneg hd]
  have dot : v ⬝ᵥ f = δ*width v := by
    rw [dotProduct,width,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ v i
    · simp [f,h,abs_of_nonneg h,mul_comm]
    · simp [f,h,abs_of_neg (lt_of_not_ge h),mul_comm]
  have plus := inside (o+f) (fun i => by simpa only [Pi.add_apply,add_sub_cancel_left,absF] using le_refl δ) v
  have minus := inside (o-f) (fun i => by simpa only [Pi.sub_apply,sub_sub_cancel_left,abs_neg,absF] using le_refl δ) v
  rw [show o+f-c=(o-c)+f by abel,dotProduct_add,dot] at plus
  rw [show o-f-c=(o-c)-f by abel,dotProduct_sub,dot] at minus
  nlinarith [sq_nonneg (v ⬝ᵥ (o-c))]

theorem lower_shape {A : Shape n} {c o : Vec n} {δ : ℚ} (hd : 0 ≤ δ)
    (inside : ∀ p, cube o δ p → support A c p) (v : Vec n) : δ^2*mass v ≤ quad A v := by
  exact (mul_le_mul_of_nonneg_left (width_sq v) (sq_nonneg δ)).trans
    (by simpa only [mul_pow] using cube_width hd inside v)

theorem quad_scale (A : Shape n) (v : Vec n) (s : ℚ) :
    quad (s • A) v = s*quad A v := by
  simp only [quad,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem drift (δ : ℚ) (c v : Vec n) (hk : 0 < denom n δ) :
    |v ⬝ᵥ (c-center δ c)| ≤ 1/(denom n δ:ℚ)*width v := by
  unfold dotProduct width
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,mul_comm (1/_)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change |c i-mesh (denom n δ) (c i)| ≤ _
  rw [abs_sub_comm]
  exact mesh_error hk _

theorem rounded_support {A : Shape n} {c o p : Vec n} {δ : ℚ} (hd : 0 < δ)
    (inside : ∀ y, cube o δ y → support A c y) (point : support A c p) :
    support (store δ A) (center δ c) p := by
  obtain ⟨hk,he,_,small,_⟩ := weights n δ hd
  intro v
  let s := v ⬝ᵥ (p-c)
  let b := v ⬝ᵥ (c-center δ c)
  let w := δ*width v
  let e := stepSize n
  let Q := quad A v
  have qs : s^2 ≤ Q := point v
  have qw : w^2 ≤ Q := cube_width hd.le inside v
  have wpos : 0 ≤ width v := Finset.sum_nonneg fun i _ => abs_nonneg _
  have db : |b| ≤ e*w := (drift δ c v hk).trans (by
    dsimp [w,e]; rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right small wpos)
  have sb : |s| *w ≤ Q := by nlinarith [sq_nonneg (|s|-w),sq_abs s]
  have b2 := mul_self_le_mul_self (abs_nonneg b) db
  have cross := mul_le_mul_of_nonneg_left db (abs_nonneg s)
  have scaled := mul_le_mul_of_nonneg_left sb he.le
  have scaled2 := mul_le_mul_of_nonneg_left qw (sq_nonneg e)
  have dest := (rounded_sandwich (expanded A) hk v).1
  rw [expanded,quad_scale] at dest
  apply le_trans _ dest
  rw [show p-center δ c = (p-c)+(c-center δ c) by abel,dotProduct_add]
  change (s+b)^2 ≤ (1+e)^2*Q
  have cross' : s*b ≤ |s| *|b| := by rw [←abs_mul]; exact le_abs_self _
  nlinarith only [qs,b2,cross,scaled,scaled2,cross',sq_abs b,show |b| *|b|=b^2 by rw [←sq,sq_abs]]

theorem rounding_upper {A : Shape n} {c o : Vec n} {δ : ℚ} (hd : 0 < δ)
    (inside : ∀ y, cube o δ y → support A c y) (v : Vec n) :
    quad (store δ A) v ≤ (1+4*stepSize n)*quad A v := by
  obtain ⟨hk,he,one,_,small⟩ := weights n δ hd
  have low := lower_shape hd.le inside v
  have m : 0 ≤ mass v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have q := (mul_nonneg (sq_nonneg δ) m).trans low
  have hi := (rounded_sandwich (expanded A) hk v).2
  rw [expanded,quad_scale] at hi
  apply hi.trans
  nlinarith only [mul_le_mul_of_nonneg_right small m,mul_le_mul_of_nonneg_left low he.le,
    mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr one)) q]

end EllipsoidCut.Precision

/- Determinant contraction after precision rounding and an explicit iteration
limit in the board's binary input sizes. -/
namespace EllipsoidCut.Precision
open Matrix BigOperators Grid _root_.EllipsoidCut.Order
variable {n : ℕ}

theorem positive_from_cube {A : Shape n} {c o : Vec n} {δ : ℚ} (hd : 0 < δ)
    (inside : ∀ y, cube o δ y → support A c y) : Positive A := by
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by contrapose! hx; ext j; exact hx j
  have h := Finset.single_le_sum (f:=fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (mul_pos (sq_pos_of_pos hd) ((sq_pos_of_ne_zero hi).trans_le h)).trans_le (lower_shape hd.le inside x)

theorem stored_sym {A : Shape n} (sa : Sym A) (δ : ℚ) : Sym (store δ A) := by
  intro i j
  simp only [store,rounded,expanded,Matrix.smul_apply,smul_eq_mul,sa i j,eq_comm]

theorem det_lower {A : Shape n} (sa : Sym A) {c o : Vec n} {δ : ℚ} (hd : 0 < δ)
    (inside : ∀ y, cube o δ y → support A c y) : (δ^2)^n ≤ A.det := by
  let I : Shape n := δ^2 • (1 : Shape n)
  have identity (v : Vec n) : quad I v = δ^2*mass v := by
    rw [show I=δ^2 • (1:Shape n) from rfl,quad_scale]
    simp [quad,Matrix.one_apply,Grid.mass,mul_ite,ite_mul,sq]
  have sy : Sym I := by intro i j; simp [I,Matrix.one_apply,eq_comm]
  have pos : Positive I := by
    intro v hv
    rw [identity]
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by contrapose! hv; ext j; exact hv j
    exact mul_pos (sq_pos_of_pos hd) ((sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum
      (f:=fun j => (v j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)))
  have le : Below I A := fun v => (identity v).le.trans (lower_shape hd.le inside v)
  simpa [I,Matrix.det_smul] using (det_compare sy sa pos le).2

theorem stored_progress {A : Shape n} (a : Vec n) {δ : ℚ} (c o : Vec n)
    (hd : 0 < δ) (hn : 0 < n) (da : 0 < A.det) (d : 0 < a ⬝ᵥ A *ᵥ a)
    (sr : Sym (nextShape A a (scale (a ⬝ᵥ A *ᵥ a))))
    (inside : ∀ y, cube o δ y → support (nextShape A a (scale (a ⬝ᵥ A *ᵥ a))) c y) :
    let R := nextShape A a (scale (a ⬝ᵥ A *ᵥ a))
    Real.log (((store δ R).det:ℝ)/(A.det:ℝ)) ≤ -1/(8*((n:ℝ)+2)) := by
  let R := nextShape A a (scale (a ⬝ᵥ A *ᵥ a))
  let e := stepSize n
  let h := 1+4*e
  have hp := positive_from_cube hd inside
  have sp : Positive (store δ R) := by
    have inc := (weights n δ hd).2.1
    intro v hv
    have room := (rounded_sandwich (expanded R) (weights n δ hd).1 v).1
    rw [expanded,quad_scale] at room
    exact (mul_pos (by positivity) (hp v hv)).trans_le room
  have sh : Sym (h • R) := by intro i j; exact congrArg (h*·) (sr i j)
  have le : Below (store δ R) (h • R) := by intro v; rw [quad_scale]; exact rounding_upper hd inside v
  obtain ⟨pos,upper⟩ := det_compare (stored_sym sr δ) sh sp le
  have rpos := (det_compare sr sr hp (fun _ => le_rfl)).1
  rw [Matrix.det_smul,Fintype.card_fin] at upper
  have dr : (0:ℝ)<R.det := by exact_mod_cast rpos
  have ds : (0:ℝ)<(store δ R).det := by exact_mod_cast pos
  have dA : (0:ℝ)<A.det := by exact_mod_cast da
  have hr : (0:ℚ)<h := by dsimp [h,e,stepSize]; positivity
  have hr' : (0:ℝ)<(h:ℝ) := by exact_mod_cast hr
  have castUpper : ((store δ R).det:ℝ) ≤ (h:ℝ)^n*(R.det:ℝ) := by exact_mod_cast upper
  have ul := Real.log_le_log ds castUpper
  rw [Real.log_mul (pow_pos hr' _).ne' dr.ne',Real.log_pow] at ul
  have contraction := normalized_det_progress A a hn da d
  change Real.log ((R.det:ℝ)/(A.det:ℝ)) ≤ _ at contraction
  rw [Real.log_div dr.ne' dA.ne'] at contraction
  change Real.log (((store δ R).det:ℝ)/(A.det:ℝ)) ≤ _
  rw [Real.log_div ds.ne' dA.ne']
  have logh := Real.log_le_sub_one_of_pos hr'
  have budget : (n:ℝ)*((h:ℝ)-1) ≤ 1/(8*((n:ℝ)+2)) := by
    dsimp only [h,e,stepSize]
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have halves : 1/(4*((n:ℝ)+2))=2*(1/(8*((n:ℝ)+2))) := by field_simp; ring
  simp only [neg_div] at contraction ⊢
  linarith [mul_le_mul_of_nonneg_left logh (Nat.cast_nonneg (α:=ℝ) n)]

def logBudget (n : ℕ) (radius δ : ℚ) := n + 2*PinWalk.bits radius + 2*PinWalk.bits δ + 1
def ticks (n : ℕ) (radius δ : ℚ) := 8*(n+2)*n*logBudget n radius δ+1

theorem clock_exhausts (n : ℕ) (radius δ : ℚ) (hr : 0 < radius) (hd : 0 < δ) (hn : 0 < n)
    (D : ℕ → ℝ) (pos : ∀ i, 0 < D i)
    (initial : D 0 ≤ ((n:ℝ)*(radius:ℝ)^2)^n)
    (floorD : ((δ:ℝ)^2)^n ≤ D (ticks n radius δ))
    (cuts : ∀ i < ticks n radius δ, Real.log (D (i+1)/D i) ≤ -1/(8*((n:ℝ)+2))) : False := by
  let T := ticks n radius δ
  have hR : (0:ℝ)<(radius:ℝ) := by exact_mod_cast hr
  have hδ : (0:ℝ)<(δ:ℝ) := by exact_mod_cast hd
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have ln2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have Rbound : (radius:ℝ) ≤ 2^PinWalk.bits radius := by
    have num := (PinWalk.height_bits radius).1
    have h0 := Rat.num_pos.mpr hr
    have den : (1:ℚ) ≤ radius.den := by exact_mod_cast radius.den_pos
    have x : radius ≤ (radius.num.natAbs : ℚ) := by
      have h := mul_le_mul_of_nonneg_left den hr.le
      rw [Rat.mul_den_eq_num,mul_one] at h
      have eqn : (radius.num.natAbs : ℤ)=radius.num := by rw [Int.natCast_natAbs,abs_of_pos h0]
      exact h.trans_eq (by simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a:ℚ)) eqn.symm)
    exact_mod_cast x.trans (show (radius.num.natAbs:ℚ) ≤ 2^PinWalk.bits radius by exact_mod_cast num)
  have δbound : 1/(δ:ℝ) ≤ 2^PinWalk.bits δ := by
    have one : (1:ℚ) ≤ δ*δ.den := by rw [Rat.mul_den_eq_num]; exact_mod_cast Rat.num_pos.mpr hd
    have q : 1/δ ≤ (δ.den:ℚ) := (div_le_iff₀ hd).mpr (by linarith)
    have bound := (PinWalk.height_bits δ).2
    exact_mod_cast q.trans (show (δ.den:ℚ) ≤ 2^PinWalk.bits δ by exact_mod_cast bound)
  have logcap {q : ℝ} (hq : 0<q) {k : ℕ} (cap : q ≤ 2^k) : Real.log q ≤ k := by
    have h := Real.log_le_log hq cap
    rw [Real.log_pow] at h
    exact h.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr ln2)])
  have r := logcap hR Rbound
  have tiny := logcap (one_div_pos.mpr hδ) δbound
  rw [Real.log_div one_ne_zero hδ.ne',Real.log_one,zero_sub] at tiny
  have head := Real.log_le_log (pos 0) initial
  have tail := Real.log_le_log (pow_pos (sq_pos_of_pos hδ) n) floorD
  rw [Real.log_pow,Real.log_mul hN.ne' (sq_pos_of_pos hR).ne',Real.log_pow] at head
  rw [Real.log_pow,Real.log_pow] at tail
  have spread : Real.log (D 0) - Real.log (D T) ≤ (n:ℝ)*(logBudget n radius δ:ℕ) := by
    have nn := Real.log_le_sub_one_of_pos hN
    simp only [logBudget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    push_cast at head tail
    nlinarith [mul_nonneg hN.le (sub_nonneg.mpr r),mul_nonneg hN.le (sub_nonneg.mpr tiny),
      mul_nonneg hN.le (sub_nonneg.mpr nn)]
  have dx : ∀ j ≤ T, Real.log (D j) ≤ Real.log (D 0)-(j:ℝ)/(8*((n:ℝ)+2)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h := cuts j (by omega)
      rw [Real.log_div (pos _).ne' (pos _).ne'] at h
      simp only [neg_div] at h
      rw [Nat.cast_succ,add_div]
      linarith [ih (by omega)]
  have final := dx T le_rfl
  have gap : (n:ℝ)*(logBudget n radius δ:ℕ) < (T:ℝ)/(8*((n:ℝ)+2)) := by
    rw [lt_div_iff₀ (by positivity)]
    simp only [T,ticks,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith
  linarith

end EllipsoidCut.Precision

/- The primal rational rank-one shape encloses every retained point. Express
the displacement in the old shape and pair the rank-one precision update with
its inverse on an arbitrary support direction. -/
namespace EllipsoidCut.Precision
open Matrix BigOperators Grid _root_.EllipsoidCut.Order
variable {n : ℕ}
def rawCenter (A : Shape n) (c a : Vec n) :=
  c - (1/(((n:ℚ)+2)*scale (a ⬝ᵥ A *ᵥ a))) • (A *ᵥ a)
def raw (A : Shape n) (a : Vec n) := nextShape A a (scale (a ⬝ᵥ A *ᵥ a))

theorem raw_entry (A : Shape n) (a : Vec n) (τ : ℚ) (i j : Fin n) :
    let w := A *ᵥ a
    let u : ℚ := n+2
    nextShape A a τ i j = inflate u ((a ⬝ᵥ w)/τ^2) * (A i j - 2/(u*τ^2)*w i*w j) := by
  dsimp only
  unfold nextShape
  rw [Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.mul_apply,replicateCol,
    replicateRow,Matrix.of_apply,Fintype.sum_unique]
  change _ * (A i j + (A *ᵥ a) i * ((-2/_)*(A *ᵥ a) j)) = _
  ring

theorem raw_sym {A : Shape n} (sa : Sym A) (a : Vec n) : Sym (raw A a) := by
  intro i j
  simp only [raw,raw_entry,sa i j]
  ring

private theorem cs {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Form V)
    (s : ∀ x y, B x y = B y x) (p : ∀ x, 0 ≤ B x x) (x y : V) :
    (B x y)^2 ≤ B x x*B y y := by
  have disc := discrim_le_zero (a:=B x x) (b:=2*B x y) (c:=B y y) (fun q => by
    have h := p (q • x+y)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,s y x] at h
    linarith)
  unfold discrim at disc
  linarith

theorem raw_support {A : Shape n} {a c p : Vec n} (hn : 0 < n) (sa : Sym A) (pa : Positive A)
    (ha : a ≠ 0) (old : support A c p) (cut : a ⬝ᵥ (p-c) ≤ 0) :
    support (raw A a) (rawCenter A c a) p := by
  let B : Form (Vec n) := A.toBilin'
  let w := A *ᵥ a
  let d := B a a
  let τ := scale d
  let u : ℚ := n+2
  let t := d/τ^2
  let f := 2/(u*τ^2)
  let g := boost u t/τ^2
  let C := inflate u t
  let z := A⁻¹ *ᵥ (p-c)
  let y := z + (1/(u*τ)) • a
  have dot (i j : Vec n) : B i j = i ⬝ᵥ A *ᵥ j := Matrix.toBilin'_apply' ..
  have quadB (i : Vec n) : B i i = quad A i := Matrix.toBilin'_apply ..
  have trans : Aᵀ=A := by ext i j; exact sa j i
  have sym (i j : Vec n) : B i j = B j i := by
    simpa only [dot,trans] using Matrix.dotProduct_transpose_mulVec A i j
  have psd (i : Vec n) : 0 ≤ B i i := by
    by_cases h : i=0
    · simp [h]
    · exact (quadB i).symm ▸ (pa i h).le
  have de : a ⬝ᵥ A *ᵥ a = d := (dot a a).symm
  have dpos : 0 < d := by change 0 < B a a; rw [quadB]; exact pa a ha
  obtain ⟨τpos,upper,_⟩ := scale_bounds dpos
  have sqp := sq_pos_of_pos τpos
  have t0 : 0 < t := div_pos dpos sqp
  have t1 : t ≤ 1 := (div_le_one sqp).mpr upper
  have u2 : 2 < u := by dsimp [u]; exact_mod_cast (by omega : 2 < n+2)
  have u0 : 0 < u := by linarith
  have gap : 0 < u-2*t := by linarith
  have gp : 0 ≤ g := div_nonneg (div_nonneg (by decide) gap.le) sqp.le
  have cp : 0 < C := by dsimp [C,inflate]; positivity
  have inv := (det_compare sa sa pa (fun _ => le_rfl)).1
  have Az : A *ᵥ z = p-c := by
    rw [show A *ᵥ z = (A*A⁻¹) *ᵥ (p-c) from Matrix.mulVec_mulVec ..,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr inv.ne'),Matrix.one_mulVec]
  have oz := old z
  rw [← Az,←dot,←quadB] at oz
  have bz : B z z ≤ 1 := by nlinarith
  have az : B a z ≤ 0 := by rwa [dot,Az]
  have ref := retains_half sym psd a z u2 τpos dpos upper bz az
  let J : Form (Vec n) := B + g • (B a).smulRight (B a)
  have Jdef (x v : Vec n) : J x v = B x v + g*(B a x*B a v) := rfl
  have Jsym (x v : Vec n) : J x v = J v x := by rw [Jdef,Jdef,sym x v]; ring
  have Jpos (x : Vec n) : 0 ≤ J x x := by rw [Jdef]; exact add_nonneg (psd _) (mul_nonneg gp (mul_self_nonneg _))
  have Jy : J y y ≤ C := by
    change (B y y+boost u t*(B a y/τ)^2)/C ≤ 1 at ref
    rw [div_le_one cp] at ref
    apply le_trans _ ref
    rw [Jdef]; dsimp only [g]; rw [div_pow]; exact le_of_eq (by ring)
  have cancel : g*(1-f*d)=f := by
    have fact : 1-f*d = (u-2*t)/u := by dsimp only [f,t]; field_simp [u0.ne',ne_of_gt (show 0<τ from τpos)]
    rw [fact]; dsimp only [g,f,boost]; field_simp [gap.ne']
  intro v
  let U := v-(f*B a v) • a
  have dual (k : Vec n) : J U k = B v k := by
    simp only [Jdef,U,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    change B v k + g*(B a v*B a k) - f*B a v*(B a k+g*(d*B a k)) = B v k
    linear_combination (B a v*B a k)*cancel
  have Jnorm : J U U = B v v-f*(B a v)^2 := by
    rw [dual]; simp only [U,map_sub,map_smul,smul_eq_mul,sym v a]; ring
  have cc := (cs J Jsym Jpos U y).trans (mul_le_mul_of_nonneg_left Jy (Jpos U))
  rw [dual,Jnorm] at cc
  have atC : p-rawCenter A c a = A *ᵥ y := by
    rw [show A *ᵥ y = A *ᵥ z + (1/(u*τ)) • w by rw [Matrix.mulVec_add,Matrix.mulVec_smul],Az,rawCenter,de]
    change p-(c-(1/(u*τ)) • w) = (p-c)+(1/(u*τ)) • w
    abel
  rw [atC,←dot]
  apply cc.trans_eq
  have sumw : ∑ i, v i*w i = B a v := (dot v a).symm.trans (sym v a)
  have corr : (∑ i, ∑ j, f*(v i*w i)*(v j*w j)) = f*(B a v)^2 := by
    simp only [←Finset.mul_sum,←Finset.sum_mul,sumw,sq]
    ring
  have entry (i j) : v i*raw A a i j*v j =
      C*(v i*A i j*v j-f*(v i*w i)*(v j*w j)) := by
    rw [raw,raw_entry,de]
    change v i*(C*(A i j-f*w i*w j))*v j = _
    ring
  symm
  calc
    quad (raw A a) v = ∑ i, ∑ j, C*(v i*A i j*v j-f*(v i*w i)*(v j*w j)) := by simp only [quad,entry]
    _ = C*(quad A v - ∑ i, ∑ j, f*(v i*w i)*(v j*w j)) := by
      simp only [quad,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
    _ = _ := by rw [corr,quadB,mul_comm]
end EllipsoidCut.Precision

/- A finite sequence of rounded states for rational half-spaces. Feasible
centers are absorbing, and every other center supplies an exact central cut. -/
namespace EllipsoidCut.Solver
open Matrix BigOperators Grid Precision _root_.EllipsoidCut.Order
variable {n : ℕ}
abbrev State (n : ℕ) := Vec n × Shape n
abbrev Row (n : ℕ) := Vec n × ℚ
def feasible (rs : List (Row n)) (p : Vec n) := ∀ r ∈ rs, r.1 ⬝ᵥ p ≤ r.2
def violated (rs : List (Row n)) (c : Vec n) := rs.filter fun r => decide (r.2 < r.1 ⬝ᵥ c)
def big (R : ℚ) := R.num.natAbs+1
def diagVal (n : ℕ) (R : ℚ) := n*(big R)^2
def start (n : ℕ) (R : ℚ) : State n := (0,(diagVal n R:ℚ) • (1:Shape n))
def move (δ : ℚ) (s : State n) (a : Vec n) : State n :=
  (center δ (rawCenter s.2 s.1 a), store δ (raw s.2 a))
def step (rs : List (Row n)) (δ : ℚ) (s : State n) : State n :=
  match violated rs s.1 with
  | [] => s
  | r::_ => move δ s r.1
def stage (rs : List (Row n)) (δ R : ℚ) (j : ℕ) := (step rs δ)^[j] (start n R)
def clock (n : ℕ) (R δ : ℚ) := ticks n (big R:ℚ) δ
theorem big_pos (R : ℚ) : 0 < big R := Nat.succ_pos _
theorem radius_bound {R : ℚ} (h : 0 < R) : R ≤ (big R:ℚ) := by
  have h0 := Rat.num_pos.mpr h
  have den : (1:ℚ) ≤ R.den := by exact_mod_cast R.den_pos
  have b := mul_le_mul_of_nonneg_left den h.le
  rw [Rat.mul_den_eq_num,mul_one] at b
  have eqn : (R.num.natAbs:ℤ)=R.num := by rw [Int.natCast_natAbs,abs_of_pos h0]
  unfold big
  push_cast
  linarith [show (R.num.natAbs:ℚ)=(R.num:ℚ) by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) eqn]

theorem initial_support {p : Vec n} {R : ℚ} (hR : 0 < R) (bd : ∀ i, |p i| ≤ R) :
    support (start n R).2 (start n R).1 p := by
  intro v
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℚ) Finset.univ v p
  have cap (i) : p i ^2 ≤ (big R:ℚ)^2 := by
    have b := (bd i).trans (radius_bound hR)
    nlinarith [mul_self_le_mul_self (abs_nonneg _) b,sq_abs (p i)]
  have tot := Finset.sum_le_sum fun i (_ : i∈Finset.univ) => cap i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tot
  change (v ⬝ᵥ (p-0))^2 ≤ quad ((diagVal n R:ℚ) • (1:Shape n)) v
  rw [sub_zero,quad_scale]
  simp only [quad,Matrix.one_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,←sq,diagVal,Nat.cast_mul,Nat.cast_pow]
  exact cs.trans (by nlinarith [mul_le_mul_of_nonneg_left tot (Finset.sum_nonneg (fun i (_ : i∈Finset.univ) => sq_nonneg (v i)))])

theorem empty_iff (rs : List (Row n)) (p : Vec n) : violated rs p=[] ↔ feasible rs p := by
  simp [violated,feasible,List.filter_eq_nil_iff]
theorem stationary (rs : List (Row n)) (δ : ℚ) (s : State n) (h : feasible rs s.1) : step rs δ s=s := by
  rw [step,(empty_iff ..).mpr h]
theorem stage_succ (rs : List (Row n)) (δ R : ℚ) (j : ℕ) :
    stage rs δ R (j+1) = step rs δ (stage rs δ R j) := Function.iterate_succ_apply' ..
theorem stays {rs : List (Row n)} {δ R : ℚ} {i j : ℕ} (h : i ≤ j)
    (ok : feasible rs (stage rs δ R i).1) : feasible rs (stage rs δ R j).1 := by
  induction j,h using Nat.le_induction with
  | base => exact ok
  | succ j _ ih => rw [stage_succ,stationary _ _ _ ih]; exact ih

structure Good (o : Vec n) (δ : ℚ) (s : State n) : Prop where
  sym : Sym s.2
  cubeSupport : ∀ p, cube o δ p → support s.2 s.1 p

theorem step_good {rs : List (Row n)} {o : Vec n} {δ : ℚ} {s : State n} (hn : 0<n)
    (hd : 0<δ) (promise : ∀ p, cube o δ p → feasible rs p) (good : Good o δ s) :
    Good o δ (step rs δ s) ∧ (¬feasible rs s.1 →
      Real.log (((step rs δ s).2.det:ℝ)/(s.2.det:ℝ)) ≤ -1/(8*((n:ℝ)+2))) := by
  cases pick : violated rs s.1 with
  | nil =>
    rw [step,pick]
    exact ⟨good,fun bad => False.elim (bad ((empty_iff ..).mp pick))⟩
  | cons r tail =>
    have mem : r ∈ violated rs s.1 := by simp [pick]
    obtain ⟨inList,strict⟩ : r ∈ rs ∧ r.2 < r.1 ⬝ᵥ s.1 := by simpa [violated] using mem
    have atO := promise o (fun i => by simpa using hd.le) r inList
    have nz : r.1 ≠ 0 := by intro eq; simp only [eq,zero_dotProduct] at atO strict; linarith
    have pos := positive_from_cube hd good.cubeSupport
    have d : 0 < r.1 ⬝ᵥ s.2 *ᵥ r.1 := by
      rw [←Matrix.toBilin'_apply',Matrix.toBilin'_apply]; exact pos _ nz
    have inside (p) (hp : cube o δ p) : support (raw s.2 r.1) (rawCenter s.2 s.1 r.1) p := by
      apply raw_support hn good.sym pos nz (good.cubeSupport p hp)
      rw [dotProduct_sub]
      linarith [promise p hp r inList]
    have sym := raw_sym good.sym r.1
    rw [step,pick]
    exact ⟨⟨stored_sym sym δ,fun p h => rounded_support hd inside (inside p h)⟩,fun _ =>
      stored_progress _ _ _ hd hn (det_compare good.sym good.sym pos (fun _ => le_rfl)).1 d sym inside⟩

theorem stage_good {rs : List (Row n)} {o : Vec n} {δ R : ℚ} (hn : 0<n) (hd : 0<δ) (hr : 0<R)
    (box : ∀ p, cube o δ p → ∀ i, |p i| ≤ R) (promise : ∀ p, cube o δ p → feasible rs p) (j : ℕ) :
    Good o δ (stage rs δ R j) := by
  induction j with
  | zero =>
    refine ⟨?_,fun p h => initial_support hr (box p h)⟩
    intro i j
    simp [stage,start,Matrix.one_apply,eq_comm]
  | succ j ih => rw [stage_succ]; exact (step_good hn hd promise ih).1

theorem finishes {rs : List (Row n)} {o : Vec n} {δ R : ℚ} (hn : 0<n) (hd : 0<δ) (hr : 0<R)
    (box : ∀ p, cube o δ p → ∀ i, |p i| ≤ R) (promise : ∀ p, cube o δ p → feasible rs p)
    {N : ℕ} (hN : clock n R δ ≤ N) : feasible rs (stage rs δ R N).1 := by
  apply stays hN
  by_contra bad
  let D := fun j => ((stage rs δ R j).2.det:ℝ)
  have gs := stage_good hn hd hr box promise
  have pos (i) : 0 < D i := by
    have p := positive_from_cube hd (gs i).cubeSupport
    dsimp only [D]
    exact_mod_cast (det_compare (gs i).sym (gs i).sym p (fun _ => le_rfl)).1
  apply clock_exhausts n (big R:ℚ) δ (by exact_mod_cast big_pos R) hd hn D pos
  · simp [D,stage,start,diagVal]
  · dsimp only [D]
    exact_mod_cast det_lower (gs (clock n R δ)).sym hd (gs _).cubeSupport
  · intro i hi
    have bad' : ¬feasible rs (stage rs δ R i).1 := fun yes => bad (stays hi.le yes)
    simpa only [D,stage_succ] using (step_good hn hd promise (gs i)).2 bad'

end EllipsoidCut.Solver

/- Canonical bit-size bound on the entire encoded center and shape for every
promised prefix. Valid inputs can therefore use an unconditionally clipped
finite-machine fold. -/
namespace EllipsoidCut.Solver
open Matrix BigOperators Grid Precision _root_.EllipsoidCut.Order
variable {n : ℕ}

def limit (n : ℕ) (R : ℚ) (t : ℕ) := 4^t * (diagVal n R + big R + 1)
def heightCap (n : ℕ) (δ R : ℚ) (t : ℕ) := denom n δ * (3*limit n R t+2)
def ratBits (n : ℕ) (δ R : ℚ) (t : ℕ) := 7*(PinWalk.bits (heightCap n δ R t)+1)+3
def pack (s : State n) : Machine.Vec × Machine.Mat := (List.ofFn s.1,Machine.rows s.2)
def common (k : ℕ) (q : ℚ) := ∃ m : ℤ, q=(m:ℚ)/k

private theorem at_unit (A : Shape n) (i j : Fin n) :
    A.toBilin' (Pi.single i 1) (Pi.single j 1) = A i j := by simp

theorem diag_test (A : Shape n) (i : Fin n) : quad A (Pi.single i 1) = A i i := by
  rw [← at_unit A i i,Matrix.toBilin'_apply]; rfl

theorem stored_diag {A : Shape n} {a c o : Vec n} {δ : ℚ} (hd : 0 < δ)
    (hn : 0<n) (d : 0 < a ⬝ᵥ A *ᵥ a) (i : Fin n) (pos : 0 ≤ A i i)
    (inside : ∀ y, cube o δ y → support (raw A a) c y) :
    store δ (raw A a) i i ≤ 4*A i i := by
  have ub := rounding_upper hd inside (Pi.single i 1)
  rw [diag_test,diag_test] at ub
  have small := (weights n δ hd).2.1
  have e : stepSize n ≤ 1/4 := by unfold stepSize; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Nat.cast_nonneg (α:=ℚ) n]
  let τ := scale (a ⬝ᵥ A *ᵥ a)
  let u : ℚ := n+2
  let t := (a ⬝ᵥ A *ᵥ a)/τ^2
  obtain ⟨tp,lb,_⟩ := scale_bounds d
  have t0 : 0 ≤ t := div_nonneg d.le (sq_nonneg _)
  have t1 : t ≤ 1 := (div_le_one (sq_pos_of_pos tp)).mpr lb
  have u3 : 3 ≤ u := by dsimp [u]; exact_mod_cast (by omega : 3 ≤ n+2)
  have gap : 1 ≤ u-2*t := by linarith
  have pp : 0 < u*(u-2*t) := mul_pos (by linarith) (by linarith)
  have C0 : 0 ≤ inflate u t := by unfold inflate; positivity
  have C2 : inflate u t ≤ 2 := by
    unfold inflate
    have h : t/(u*(u-2*t)) ≤ 1 := (div_le_one pp).mpr (by nlinarith [mul_le_mul_of_nonneg_left gap (show 0 ≤ u by linarith)])
    linarith
  let w := (A *ᵥ a) i
  have nz : 0 ≤ 2/(u*τ^2)*w*w := by rw [mul_assoc]; exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _))) (mul_self_nonneg _)
  have rawle : raw A a i i ≤ 2*A i i := by
    rw [raw,raw_entry]
    change inflate u t*(A i i-2/(u*τ^2)*w*w) ≤ _
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ nz) C0).trans (mul_le_mul_of_nonneg_right C2 pos)
  exact ub.trans ((mul_le_mul_of_nonneg_left rawle (by positivity)).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr e) pos]))

theorem state_bounds {rs : List (Row n)} {o : Vec n} {δ R : ℚ} (hn : 0<n) (hd : 0<δ) (hr : 0<R)
    (box : ∀ p, cube o δ p → ∀ i, |p i| ≤ R) (promise : ∀ p, cube o δ p → feasible rs p) (t : ℕ) :
    let s := stage rs δ R t
    (∀ i, s.2 i i ≤ (limit n R t:ℚ)) ∧
    (∀ i, common (denom n δ) (s.1 i)) ∧ (∀ i j, common (denom n δ) (s.2 i j)) := by
  have K := (weights n δ hd).1
  have grid (z : ℚ) : common (denom n δ) (mesh (denom n δ) z) := ⟨_,rfl⟩
  induction t with
  | zero =>
    change (∀ i, _ ≤ _) ∧ _ ∧ _
    constructor
    · intro i; simp [stage,start,limit]; linarith [Nat.cast_nonneg (α:=ℚ) (big R)]
    constructor
    · intro i; exact ⟨0,by simp [stage,start]⟩
    · intro i j
      refine ⟨if i=j then ((diagVal n R*denom n δ : ℕ):ℤ) else 0,?_⟩
      by_cases h : i=j <;> simp [stage,start,h,Nat.ne_of_gt K]
  | succ t ih =>
    let s := stage rs δ R t
    have gs := stage_good hn hd hr box promise t
    have inc : limit n R (t+1)=4*limit n R t := by simp [limit,pow_succ]; ring
    rw [stage_succ]
    cases eqn : violated rs s.1 with
    | nil =>
      have same : step rs δ s=s := stationary _ _ _ ((empty_iff ..).mp eqn)
      rw [same,inc,Nat.cast_mul,Nat.cast_ofNat]
      exact ⟨fun i => (ih.1 i).trans (by linarith [Nat.cast_nonneg (α:=ℚ) (limit n R t)]),ih.2⟩
    | cons r tail =>
      have mem : r ∈ violated rs s.1 := by simp [eqn]
      obtain ⟨mem,strict⟩ : r∈rs ∧ r.2 < r.1 ⬝ᵥ s.1 := by simpa [violated] using mem
      have atO := promise o (fun i => by simpa using hd.le) r mem
      have nz : r.1 ≠ 0 := by intro eq; simp only [eq,zero_dotProduct] at strict atO; linarith
      have p := positive_from_cube hd gs.cubeSupport
      have d : 0<r.1 ⬝ᵥ s.2 *ᵥ r.1 := by rw [←Matrix.toBilin'_apply',Matrix.toBilin'_apply]; exact p _ nz
      have inside (y) (h : cube o δ y) : support (raw s.2 r.1) (rawCenter s.2 s.1 r.1) y := by
        apply raw_support hn gs.sym p nz (gs.cubeSupport y h)
        rw [dotProduct_sub]; linarith [promise y h r mem]
      change (∀ i, (step rs δ s).2 i i ≤ _) ∧ _
      rw [step,eqn,inc,Nat.cast_mul,Nat.cast_ofNat]
      refine ⟨fun i => (stored_diag hd hn d i ?_ inside).trans (mul_le_mul_of_nonneg_left (ih.1 i) (by norm_num)),fun _ => grid _,?_⟩
      · have lower := lower_shape hd.le gs.cubeSupport (Pi.single i 1)
        rw [diag_test] at lower
        exact (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans lower
      · intro i j
        obtain ⟨m,hm,_⟩ := rounded_code (expanded (raw s.2 r.1)) K i j
        exact ⟨m,hm⟩

theorem encoded_entry {k cap : ℕ} (hk : 0<k) {q : ℚ} (cm : common k q)
    (den : k ≤ cap) (size : (k:ℚ)*|q| ≤ cap) :
    PinWalk.bits q ≤ 7*(PinWalk.bits cap+1)+3 := by
  obtain ⟨m,hm⟩ := cm
  have dvd := Rat.den_dvd m (k:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast,←hm] at dvd
  have denle : q.den ≤ k := Nat.le_of_dvd hk (by exact_mod_cast dvd)
  have num : q.num.natAbs ≤ cap := by
    have eqn := congrArg abs (Rat.mul_den_eq_num q)
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) q.den),←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at eqn
    exact_mod_cast (show (q.num.natAbs:ℚ) ≤ cap from eqn ▸
      ((mul_le_mul_of_nonneg_left (show (q.den:ℚ) ≤ k by exact_mod_cast denle) (abs_nonneg q)).trans (by simpa only [mul_comm] using size)))
  have exp : cap ≤ 2^(PinWalk.bits cap) := by
    simpa only [PinWalk.bits,PolyTimeLib.bitEncode_nat_eq,PolyTimeLib.ofBitsLE_encodeNat] using
      (PolyTimeLib.ofBitsLE_lt_two_pow (Computability.encodeNat cap)).le
  exact PinWalk.bits_height ⟨num.trans exp,denle.trans (den.trans exp)⟩

theorem entry_bounds {rs : List (Row n)} {o : Vec n} {δ R : ℚ} (hn : 0<n) (hd : 0<δ) (hr : 0<R)
    (box : ∀ p, cube o δ p → ∀ i, |p i| ≤ R) (promise : ∀ p, cube o δ p → feasible rs p) {t T : ℕ} (ht : t ≤ T) :
    let s := stage rs δ R t
    (∀ i, PinWalk.bits (s.1 i) ≤ ratBits n δ R T) ∧ ∀ i j, PinWalk.bits (s.2 i j) ≤ ratBits n δ R T := by
  let s := stage rs δ R t
  let L := limit n R T
  have gs := stage_good hn hd hr box promise t
  have bounds := state_bounds hn hd hr box promise t
  have le : limit n R t ≤ L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)
  have base : big R ≤ L := by
    change _ ≤ 4^T*_
    have p : 1 ≤ 4^T := Nat.one_le_pow _ _ (by decide)
    nlinarith [Nat.mul_le_mul_right (diagVal n R+big R+1) p]
  have diag (i) : s.2 i i ≤ (L:ℚ) := (bounds.1 i).trans (by exact_mod_cast le)
  have sym := gs.sym
  have pos := positive_from_cube hd gs.cubeSupport
  have entries (i j) : |s.2 i j| ≤ (L:ℚ) := by
    have h (v : Vec n) : 0 ≤ quad s.2 v := by
      by_cases hv : v=0
      · simp [hv,quad]
      · exact (pos v hv).le
    let ei : Vec n := Pi.single i 1
    let ej : Vec n := Pi.single j 1
    have plus := h (ei+ej)
    have minus := h (ei-ej)
    unfold quad at plus minus
    rw [←Matrix.toBilin'_apply] at plus minus
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,ei,ej,at_unit] at plus minus
    have cross : s.2 j i = s.2 i j := sym j i
    rw [abs_le]; constructor <;> linarith [diag i,diag j,cross]
  have K := (weights n δ hd).1
  have fits {q : ℚ} (grid : common (denom n δ) q) (size : |q| ≤ 3*(L:ℚ)+1) : PinWalk.bits q ≤ ratBits n δ R T := by
    apply encoded_entry K grid
    · unfold heightCap; nlinarith [Nat.zero_le (denom n δ*limit n R T)]
    · unfold heightCap
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨?_,fun i j => fits (bounds.2.2 i j) ((entries i j).trans (by linarith [Nat.cast_nonneg (α:=ℚ) L]))⟩
  intro i
  have admissible : cube o δ o := fun j => by simpa using hd.le
  have dir := gs.cubeSupport o admissible (Pi.single i 1)
  rw [diag_test,single_dotProduct,one_mul,Pi.sub_apply] at dir
  have sqcap : (o i - s.1 i)^2 ≤ (L:ℚ) := dir.trans (diag i)
  have dist : |s.1 i - o i| ≤ (L:ℚ)+1 := by
    rw [abs_sub_comm]; nlinarith [sq_abs (o i-s.1 i),sq_nonneg (|o i-s.1 i|-1/2)]
  have oBound := (box o admissible i).trans ((radius_bound hr).trans (by exact_mod_cast base : (big R:ℚ) ≤ L))
  apply fits (bounds.2.1 i)
  have h := abs_add_le (s.1 i-o i) (o i)
  rw [sub_add_cancel] at h
  linarith [Nat.cast_nonneg (α:=ℚ) L]

def stateBits (n : ℕ) (δ R : ℚ) (T : ℕ) :=
  let row := n*(2*ratBits n δ R T+1)
  2*row+1+n*(2*row+1)

theorem state_bits {rs : List (Row n)} {o : Vec n} {δ R : ℚ} (hn : 0<n) (hd : 0<δ) (hr : 0<R)
    (box : ∀ p, cube o δ p → ∀ i, |p i| ≤ R) (promise : ∀ p, cube o δ p → feasible rs p) {t T : ℕ} (ht : t ≤ T) :
    PinWalk.bits (pack (stage rs δ R t)) ≤ stateBits n δ R T := by
  obtain ⟨c,a⟩ := entry_bounds hn hd hr box promise ht
  have cv := FlowMachine.ofFn_bits _ _ c
  have ma := FlowMachine.ofFn_bits _ _ (fun i => FlowMachine.ofFn_bits _ _ (a i))
  rw [pack,PinWalk.pair_bits]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ cv) _) ma

end EllipsoidCut.Solver

/- Box faces and the public list representation for the promised feasibility leaf
of paynebrowning's LP reduction. The executable specification reads its dimension
from an explicit row, including on malformed inputs. -/
namespace EllipsoidCut.Solver
open Matrix BigOperators Precision _root_.EllipsoidCut.Order
variable {n : ℕ}
abbrev Input := LPRounding.Input × (ℚ × ℚ)
def readVec (n : ℕ) (xs : List ℚ) : Vec n := fun i => xs[i.val]?.getD 0
def axis {n : ℕ} (i : Fin n) : Vec n := Pi.single i 1
def augment (n : ℕ) (rs : List LPRounding.Row) (R : ℚ) : List (Row n) :=
  rs.map (fun r => (readVec n r.1,r.2)) ++
    List.ofFn (fun i : Fin n => (axis i,R)) ++ List.ofFn (fun i : Fin n => (-axis i,R))
theorem augment_iff {rs : List LPRounding.Row} {R : ℚ} (p : Vec n) :
    feasible (augment n rs R) p ↔ (∀ i, |p i| ≤ R) ∧
      ∀ r ∈ rs, readVec n r.1 ⬝ᵥ p ≤ r.2 := by
  simp only [feasible,augment,List.mem_append,List.mem_map,List.mem_ofFn,axis]
  constructor
  · intro h
    refine ⟨fun i => abs_le.mpr ⟨?_,?_⟩,?_⟩
    · have k := h (-Pi.single i 1,R) (Or.inr ⟨i,rfl⟩)
      simp only [neg_dotProduct,single_dotProduct,one_mul] at k
      linarith
    · simpa using h (Pi.single i 1,R) (Or.inl (Or.inr ⟨i,rfl⟩))
    · intro r hr; exact h _ (Or.inl (Or.inl ⟨r,hr,rfl⟩))
  · rintro ⟨box,rows⟩ r ((⟨u,hu,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)
    · exact rows u hu
    · simpa using (abs_le.mp (box i)).2
    · simpa using neg_le.mpr (abs_le.mp (box i)).1

def answerAt (n : ℕ) (rs : List LPRounding.Row) (δ R : ℚ) (T : ℕ) :=
  List.ofFn (stage (augment n rs R) δ R T).1
def answer (z : Input) :=
  let d := LPRounding.dimension z.1
  answerAt d z.1.2 z.2.1 z.2.2 (clock d z.2.2 z.2.1)

def promiseAt (n : ℕ) (rs : List LPRounding.Row) (δ R : ℚ) :=
  0 < δ ∧ 0 < R ∧ ∃ v : Vec n,
    (∀ p, cube v δ p → ∀ i, |p i| ≤ R) ∧
    (∀ p, cube v δ p → feasible (augment n rs R) p)
def Promised (q : Input) := promiseAt (LPRounding.dimension q.1) q.1.2 q.2.1 q.2.2

theorem leaf_of_machine (f : Input → List ℚ) (machine : ComplexityTheory.IsPolyTime f)
    (T : Input → ℕ) (time : ∀ q, clock (LPRounding.dimension q.1) q.2.2 q.2.1 ≤ T q)
    (agrees : ∀ q, Promised q → f q = answerAt (LPRounding.dimension q.1) q.1.2 q.2.1 q.2.2 (T q)) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨f,machine,?_⟩
  intro n rs δ R hd hr shape nonempty witness
  obtain ⟨o,_,ob,inside⟩ := witness
  let q : Input := ((n,rs),δ,R)
  let v := readVec n o
  have goodBox : ∀ p, cube v δ p → ∀ i, |p i| ≤ R := by
    intro p hp i
    have h := abs_add_le (p i - v i) (v i)
    rw [sub_add_cancel] at h
    have small : |p i-v i| ≤ δ := hp i
    have cap : |v i|+δ ≤ R := ob i
    linarith
  have promise : ∀ p, cube v δ p → feasible (augment n rs R) p := by
    intro p hp
    refine (augment_iff _).mpr ⟨goodBox p hp,?_⟩
    have h := inside (List.ofFn p) (by simp) (fun j => by simpa [readVec,v,j.isLt] using hp j)
    intro r mem
    simpa [readVec,dotProduct] using h r mem
  have dim : LPRounding.dimension (n,rs)=n := LPRounding.dim_eq shape nonempty
  have ok : Promised q := by change promiseAt (LPRounding.dimension (n,rs)) rs δ R; rw [dim]; exact ⟨hd,hr,v,goodBox,promise⟩
  let p := (stage (augment n rs R) δ R (T q)).1
  have out : f q = List.ofFn p := by
    have h := agrees q ok
    change f q = answerAt (LPRounding.dimension (n,rs)) rs δ R (T q) at h
    rw [dim] at h
    exact h
  change (f q).length = n ∧ _
  rw [out]
  refine ⟨List.length_ofFn,?_⟩
  have hT : clock n R δ ≤ T q := by simpa only [q,dim] using time q
  have sol : feasible (augment n rs R) p := by
    by_cases hn : 0<n
    · exact finishes hn hd hr goodBox promise hT
    · have z : n=0 := by omega
      have unique : p=v := funext fun i => False.elim (by have hi := i.isLt; omega)
      rw [unique]
      exact promise v (fun _ => by simpa using hd.le)
  obtain ⟨box,rows⟩ := (augment_iff _).mp sol
  constructor
  · intro i; simpa [i.isLt] using box i
  · intro r hr'
    simpa [dotProduct,readVec] using rows r hr'
end EllipsoidCut.Solver

/- A unary iteration clock and a unary workspace budget in the board's binary
machine model. Both are constructible on all typed inputs. -/
namespace EllipsoidCut.Solver
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP lenP)
open LPRounding (times plus)
open Precision
abbrev RawInput := LPRounding.Input × (ℚ × ℚ)
abbrev Unary {S : Type} [BitstringEncoding S] (f : S → ℕ) :=
  IsPolyTime (fun x => List.replicate (f x) true)
variable {S X : Type} [BitstringEncoding S] [BitstringEncoding X]
private theorem constU (n : ℕ) : Unary (fun _ : S => n) := isPolyTime_const _
private theorem lengthU {f : S → List X} (h : IsPolyTime f) : Unary (fun x => (f x).length) := by
  simpa only [List.map_const'] using StaticBook.fillP h true
private theorem addU {f g : S → ℕ} (hf : Unary f) (hg : Unary g) : Unary (fun x => f x+g x) := by
  simpa only [List.replicate_append_replicate] using StaticBook.catP hf hg
private theorem mulU {f g : S → ℕ} (hf : Unary f) (hg : Unary g) : Unary (fun x => f x*g x) := by
  have eqn (a b : ℕ) : (List.replicate a true).flatMap (fun _ => List.replicate b true) = List.replicate (a*b) true := by
    induction a with
    | zero => simp
    | succ a ih => simp [List.replicate_succ,ih,List.replicate_append_replicate,Nat.succ_mul,Nat.add_comm]
  simpa only [eqn] using isPolyTime_flatMapCtx hf (BudgetPadding.left (C:=Bool) hg)
private theorem bitsU {f : S → X} (hf : IsPolyTime f) : Unary (fun x => PinWalk.bits (f x)+1) :=
  isPolyTime_comp (g:=fun v : X => List.replicate ((bitEncode v).length+1) true) hf isPolyTime_unaryBitLenSucc
def stop (n : ℕ) (R δ : ℚ) := 8*(n+2)*n*(n+2*(PinWalk.bits (big R:ℚ)+1)+2*(PinWalk.bits δ+1)+1)+1
theorem clock_le_stop (n : ℕ) (R δ : ℚ) : clock n R δ ≤ stop n R δ := by
  unfold clock ticks logBudget stop
  gcongr <;> omega
def dimQ (q : RawInput) := LPRounding.dimension q.1
def countQ (q : RawInput) := stop (dimQ q) q.2.2 q.2.1
def gridQ (q : RawInput) := denom (dimQ q) q.2.1
def padQ (q : RawInput) := List.replicate (stateBits (dimQ q) q.2.1 q.2.2 (countQ q)) true
theorem dimU : Unary dimQ := lengthU (isPolyTime_comp isPolyTime_fst LPRounding.dimListP)
theorem dimP : IsPolyTime dimQ := lenP (isPolyTime_comp isPolyTime_fst LPRounding.dimListP)
theorem bigP : IsPolyTime big := plus (isPolyTime_comp isPolyTime_ratNum isPolyTime_intNatAbs) (isPolyTime_const 1)
theorem countU : Unary countQ := by
  have b := isPolyTime_comp (sndP (isPolyTime_snd (α:=LPRounding.Input) (β:=ℚ × ℚ))) bigP
  have δ := fstP (isPolyTime_snd (α:=LPRounding.Input) (β:=ℚ × ℚ))
  exact addU (mulU (mulU (mulU (constU 8) (addU dimU (constU 2))) dimU)
    (addU (addU (addU dimU (mulU (constU 2) (bitsU (isPolyTime_comp b isPolyTime_natToRat))))
    (mulU (constU 2) (bitsU δ))) (constU 1))) (constU 1)
theorem gridP : IsPolyTime gridQ := by
  have a := plus dimP (isPolyTime_const 1)
  have d := isPolyTime_comp (fstP (isPolyTime_snd (α:=LPRounding.Input) (β:=ℚ × ℚ))) isPolyTime_ratDen
  change IsPolyTime (fun q : RawInput => denom (dimQ q) q.2.1)
  simpa only [denom,sq] using times (times (times (isPolyTime_const 128) (times a a))
    (plus dimP (isPolyTime_const 2))) (times d d)
theorem capP : IsPolyTime (fun q : RawInput => heightCap (dimQ q) q.2.1 q.2.2 (countQ q)) := by
  let b (q : RawInput) := big q.2.2
  have hb : IsPolyTime b := isPolyTime_comp (sndP isPolyTime_snd) bigP
  have pow := isPolyTime_comp (isPolyTime_mapCtx countU (isPolyTime_const (4:ℕ))) CapacityCost.product_poly
  have pow' : IsPolyTime (fun q : RawInput => 4^countQ q) := by
    simpa only [List.map_replicate,List.prod_replicate] using pow
  simpa only [heightCap,limit,diagVal,sq,b,gridQ] using times gridP
    (plus (times (isPolyTime_const 3) (times pow' (plus (plus (times dimP (times hb hb)) hb) (isPolyTime_const 1)))) (isPolyTime_const 2))
theorem padP : IsPolyTime padQ := by
  have entry := addU (mulU (constU 7) (bitsU capP)) (constU 3)
  have row := mulU dimU (addU (mulU (constU 2) entry) (constU 1))
  have head := addU (mulU (constU 2) row) (constU 1)
  exact addU head (mulU dimU head)
end EllipsoidCut.Solver

/- Explicit binary state transition, using exact separation and the existing
single-cut and grid machines. The input dimension is bounded by an explicit list. -/
namespace EllipsoidCut.Solver
open Matrix Grid Precision _root_.EllipsoidCut.Order
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open BudgetPadding (left sumP)
abbrev Store := Machine.Vec × Machine.Mat
abbrev StepArg := RawInput × Store
def ids (q : RawInput) := List.range (dimQ q)
def tab {X : Type} (q : RawInput) (f : ℕ → X) := (ids q).map f
def cell (i j : ℕ) (x : ℚ) : ℚ := if i=j then x else 0
def lists (q : RawInput) : List LPRounding.Row :=
  q.1.2.map (fun r => (tab q (get 0 r.1),r.2)) ++
  tab q (fun i => (tab q (fun j => cell i j 1),q.2.2)) ++
  tab q (fun i => (tab q (fun j => cell i j (-1)),q.2.2))
def init (q : RawInput) : Store :=
  (tab q (fun _ => 0),tab q (fun i => tab q (fun j => cell i j (diagVal (dimQ q) q.2.2:ℚ))))
def hits (p : StepArg) := (lists p.1).filter fun r => decide (r.2 < Machine.dot r.1 p.2.1)
def roundedList (q : RawInput) (s : Store) : Store :=
  (s.1.map (mesh (gridQ q)),tab q (fun i => tab q (fun j =>
     mesh (gridQ q) ((1+stepSize (dimQ q))^2*get 0 (get [] s.2 i) j) +
     cell i j ((dimQ q:ℚ)/(gridQ q:ℚ)))))
def update (p : StepArg) : Store := if (hits p).length=0 then p.2 else
  roundedList p.1 (Machine.run (p.2,(get (([],0):LPRounding.Row) (hits p) 0).1))
variable {S X : Type} [BitstringEncoding S] [BitstringEncoding X]
theorem idsCost : IsPolyTime ids := idsP (isPolyTime_comp isPolyTime_fst LPRounding.dimListP)
theorem tabP {q : S → RawInput} {f : S × ℕ → X} (hq : IsPolyTime q) (hf : IsPolyTime f) :
    IsPolyTime (fun s => tab (q s) (fun i => f (s,i))) :=
  isPolyTime_mapCtx (isPolyTime_comp hq idsCost) hf
theorem cellP {i j : S → ℕ} {x : S → ℚ} (hi : IsPolyTime i) (hj : IsPolyTime j) (hx : IsPolyTime x) :
    IsPolyTime (fun s => cell (i s) (j s) (x s)) := by
  simpa only [cell,decide_eq_true_eq] using ifP (eqP hi hj) hx (isPolyTime_const 0)
theorem listsP : IsPolyTime lists := by
  let r := isPolyTime_snd (α:=RawInput) (β:=LPRounding.Row)
  have orig := isPolyTime_mapCtx (sndP (isPolyTime_fst (α:=LPRounding.Input) (β:=ℚ × ℚ)))
    (isPolyTime_pair (tabP isPolyTime_fst (getP (0:ℚ) (left (fstP r)) isPolyTime_snd)) (sndP r))
  have face (v : ℚ) := tabP (isPolyTime_id (α:=RawInput)) (isPolyTime_pair
    (tabP isPolyTime_fst (cellP (left isPolyTime_snd) isPolyTime_snd (isPolyTime_const v)))
    (left (sndP isPolyTime_snd)))
  exact StaticBook.catP (StaticBook.catP orig (face 1)) (face (-1))
theorem initP : IsPolyTime init := by
  have b := isPolyTime_comp (sndP (isPolyTime_snd (α:=LPRounding.Input) (β:=ℚ × ℚ))) bigP
  have d : IsPolyTime (fun q : RawInput => (diagVal (dimQ q) q.2.2:ℚ)) := by
    simpa only [diagVal,sq] using isPolyTime_comp (LPRounding.times dimP (LPRounding.times b b)) isPolyTime_natToRat
  exact isPolyTime_pair (tabP isPolyTime_id (isPolyTime_const 0)) (tabP isPolyTime_id (tabP isPolyTime_fst
    (cellP (left isPolyTime_snd) isPolyTime_snd (left (left d)))))
private theorem prodQ {a b : S → ℚ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => a s*b s) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_mulRat
private theorem sumQ {a b : S → ℚ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => a s+b s) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_addRat
theorem hitsP : IsPolyTime hits := by
  have a := fstP (isPolyTime_snd (α:=StepArg) (β:=LPRounding.Row))
  have b := left (fstP (isPolyTime_snd (α:=RawInput) (β:=Store))) (C:=LPRounding.Row)
  have dot : IsPolyTime (fun z : StepArg × LPRounding.Row => Machine.dot z.2.1 z.1.2.1) := sumP (idsP a)
    (prodQ (getP 0 (left a) isPolyTime_snd) (getP 0 (left b) isPolyTime_snd))
  exact PivotMachine.filterCtx (isPolyTime_comp isPolyTime_fst listsP) (PivotMachine.ltP (sndP isPolyTime_snd) dot)
theorem roundedP : IsPolyTime (fun p : StepArg => roundedList p.1 p.2) := by
  let q := isPolyTime_fst (α:=RawInput) (β:=Store)
  have k := isPolyTime_comp q gridP
  have d := isPolyTime_comp q dimP
  have dk := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp d isPolyTime_natToInt) k) isPolyTime_divIntRat
  have divisor := LPRounding.times (LPRounding.times (isPolyTime_const 64) (LPRounding.plus d (isPolyTime_const 1))) (LPRounding.plus d (isPolyTime_const 2))
  have e : IsPolyTime (fun p : StepArg => stepSize (dimQ p.1)) := by
    simpa only [stepSize,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Int.cast_one] using
      isPolyTime_comp (isPolyTime_pair (isPolyTime_const (1:ℤ)) divisor) isPolyTime_divIntRat
  have g := sumQ (isPolyTime_const 1) e
  have meshC {A : Type} [BitstringEncoding A] {k : A → ℕ} {v : A → ℚ} (hk : IsPolyTime k) (hv : IsPolyTime v) :=
    isPolyTime_comp (isPolyTime_pair hk hv) meshP
  have a := sndP (isPolyTime_snd (α:=RawInput) (β:=Store))
  have ent := getP (0:ℚ) (left (getP ([]:List ℚ) (left a) isPolyTime_snd)) isPolyTime_snd
  have matrix := tabP q (tabP (left q) (sumQ (meshC (left (left k)) (prodQ (left (left (prodQ g g))) ent))
    (cellP (left isPolyTime_snd) isPolyTime_snd (left (left dk)))))
  simpa only [roundedList,sq,Int.cast_natCast] using isPolyTime_pair
    (isPolyTime_mapCtx (fstP (isPolyTime_snd (α:=RawInput) (β:=Store))) (meshC (left k) isPolyTime_snd)) matrix
theorem updateP : IsPolyTime update := by
  have a := fstP (getP (([],0):LPRounding.Row) hitsP (isPolyTime_const 0))
  have raw := isPolyTime_comp (isPolyTime_pair isPolyTime_snd a) Machine.runP
  change IsPolyTime (fun x => update x)
  simpa only [update,decide_eq_true_eq] using ifP (eqP (lenP hitsP) (isPolyTime_const 0)) isPolyTime_snd
    (isPolyTime_comp (isPolyTime_pair isPolyTime_fst raw) roundedP)
end EllipsoidCut.Solver

/- Exact correspondence of list states and the mathematical rounded solver. -/
namespace EllipsoidCut.Solver
open Matrix BigOperators Grid Precision _root_.EllipsoidCut.Order
open BoundedMachine (get)
private theorem tab_eq (q : RawInput) {X : Type} (f : ℕ → X) :
    tab q f = List.ofFn (fun i : Fin (dimQ q) => f i.val) := FlowMachine.range_map f
def encodeRow {n} (r : Row n) : LPRounding.Row := (List.ofFn r.1,r.2)
def constraints (q : RawInput) := augment (dimQ q) q.1.2 q.2.2
private theorem axis_eq {n} (i j : Fin n) : axis i j = cell i.val j.val 1 := by
  by_cases h : i=j
  · simp [axis,cell,h]
  · simp [axis,Pi.single_eq_of_ne (Ne.symm h),cell,Fin.val_ne_of_ne h]
theorem lists_eq (q : RawInput) : lists q = (constraints q).map encodeRow := by
  have pos (i : Fin (dimQ q)) : (fun j : Fin (dimQ q) => cell i.val j.val 1) = axis i :=
    funext fun j => (axis_eq i j).symm
  have neg (i : Fin (dimQ q)) : (fun j : Fin (dimQ q) => cell i.val j.val (-1)) = -axis i := by
    funext j
    rw [Pi.neg_apply,axis_eq]
    by_cases h : i.val=j.val <;> simp [cell,h]
  simp only [constraints,augment,lists,List.map_append,List.map_map,List.map_ofFn,Function.comp_def,
    encodeRow,tab_eq,pos,neg]
  rfl
theorem init_eq (q : RawInput) : init q = pack (start (dimQ q) q.2.2) := by
  simp only [init,pack,start,Machine.rows,tab_eq]
  congr 2
  funext i
  apply congrArg List.ofFn
  funext j
  by_cases h : i=j
  · simp [cell,h]
  · simp [cell,h,Fin.val_ne_of_ne h]
private theorem dot_eq {n} (a b : Vec n) : Machine.dot (List.ofFn a) (List.ofFn b) = a ⬝ᵥ b := by
  simp [Machine.dot,BudgetPadding.total_eq,dotProduct,BoundedMachine.get]
private theorem filter_eq {X Y : Type} (xs : List X) (enc : X → Y) (a : Y → Bool) (b : X → Bool)
    (eqn : ∀ x, a (enc x)=b x) : (xs.map enc).filter a = (xs.filter b).map enc := by
  induction xs with
  | nil => rfl
  | cons h t ih => cases hb : b h <;> simp [eqn,hb,ih]
theorem hits_eq (q : RawInput) (s : State (dimQ q)) :
    hits (q,pack s) = (violated (constraints q) s.1).map encodeRow := by
  rw [hits,lists_eq,violated]
  apply filter_eq
  intro r
  simp only [encodeRow,pack,dot_eq]
theorem rounded_eq (q : RawInput) (c : Vec (dimQ q)) (A : Shape (dimQ q)) :
    roundedList q (pack (c,A)) = pack (center q.2.1 c,store q.2.1 A) := by
  simp only [roundedList,tab_eq,pack,Machine.rows,List.map_ofFn,Function.comp_def,
    store,expanded,gridQ,cell]
  congr 2
  funext i
  apply congrArg List.ofFn
  funext j
  simp [rounded,BoundedMachine.get,i.isLt,j.isLt,Fin.ext_iff]
theorem update_eq (q : RawInput) (s : State (dimQ q)) :
    update (q,pack s) = pack (step (constraints q) q.2.1 s) := by
  rw [update,hits_eq,step]
  cases eqn : violated (constraints q) s.1 with
  | nil => rfl
  | cons r tail =>
    simp only [List.map_cons,List.length_cons,Nat.add_one_ne_zero,if_false]
    change roundedList q (Machine.run (Machine.input s.1 s.2 r.1)) = _
    rw [Machine.run_eq]
    exact rounded_eq q (rawCenter s.2 s.1 r.1) (raw s.2 r.1)
end EllipsoidCut.Solver

/- The bounded full-dimensional feasibility premise of the board's LP
reduction. The polynomial-time machine clips each update to the realizable
workspace on every input. The promise proves that clipping preserves every
state used for correctness. -/
namespace EllipsoidCut.Solver
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib BoundedMachine
open Precision
def tickList (q : RawInput) := List.replicate (countQ q) true
def advance (p : StepArg × Bool) := update p.1
def compute (q : RawInput) : List ℚ := if dimQ q=0 then [] else
  (boundedFold init advance padQ q (tickList q)).1
theorem computeP : IsPolyTime compute := by
  have a : IsPolyTime advance := isPolyTime_comp (f:=Prod.fst) (g:=update) (isPolyTime_fst (α:=StepArg) (β:=Bool)) updateP
  have h := boundedFold_poly (step:=advance) (init:=init) (budget:=padQ) initP a padP
  have folded : IsPolyTime (fun q : RawInput => boundedFold init advance padQ q (tickList q)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_id countU) h
  change IsPolyTime (fun x => compute x)
  simpa only [compute,decide_eq_true_eq] using ifP (eqP dimP (isPolyTime_const 0))
    (isPolyTime_const ([]:List ℚ)) (fstP folded)

private theorem prefix_eq (q : RawInput) (xs : List Bool) :
    xs.foldl (fun s b => advance ((q,s),b)) (init q) =
    pack (stage (constraints q) q.2.1 q.2.2 xs.length) := by
  induction xs using List.reverseRecOn with
  | nil => exact init_eq q
  | append_singleton l b ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,List.length_nil]
    rw [ih,stage_succ]
    exact update_eq q _
theorem compute_eq (q : RawInput) (promised : Promised q) :
    compute q = answerAt (dimQ q) q.1.2 q.2.1 q.2.2 (countQ q) := by
  by_cases z : dimQ q=0
  · rw [compute,if_pos z]
    symm
    apply List.eq_nil_of_length_eq_zero
    simpa only [answerAt,List.length_ofFn] using z
  · have hn : 0<dimQ q := Nat.pos_of_ne_zero z
    obtain ⟨hd,hr,o,box,promise⟩ := promised
    have agree := boundedFold_eq (init:=init) (step:=advance) (budget:=padQ) q (tickList q) (by
      intro pre tail b eqn
      have len := congrArg List.length eqn
      simp only [tickList,List.length_append,List.length_cons,List.length_replicate] at len
      have bound : pre.length+1 ≤ countQ q := by omega
      rw [prefix_eq]
      change size1 (update (q,_)) ≤ _
      rw [update_eq,←stage_succ]
      have fits := state_bits hn hd hr box promise bound
      have pad := list_length_le_bitEncode_length (padQ q)
      simp only [padQ,List.length_replicate] at pad
      exact Nat.add_le_add_right (fits.trans pad) 1)
    rw [compute,if_neg z,agree,prefix_eq]
    simp only [tickList,List.length_replicate]
    rfl

theorem full_dimensional : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1_H1_R1.H2 :=
  leaf_of_machine compute computeP countQ (fun q => clock_le_stop (dimQ q) q.2.2 q.2.1) compute_eq

end EllipsoidCut.Solver

theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R2_H2_R1_H2_R1_H1_R1.H2 :=
  EllipsoidCut.Solver.full_dimensional
