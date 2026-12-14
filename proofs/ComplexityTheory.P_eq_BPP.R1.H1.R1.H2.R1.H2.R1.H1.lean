import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PaddingCollapse

open ComplexityTheory BitstringEncoding StateTransition Turing

section Helpers

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

private def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

end Helpers

section OutputLengthBound

private def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]; have := ih₂ v S; omega
      · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

private lemma stmtMaxPushes_le_maxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ maxPushes tm := by
  unfold maxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

private lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * maxPushes tm
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h
          nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_maxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * maxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * maxPushes tm :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + maxPushes tm + steps * maxPushes tm :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * maxPushes tm := by
                rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList; dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

private noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (maxPushes h.tm)

private lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    simpa using initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
  rw [hhalt] at hlen
  have hmul : hout.steps * maxPushes h.tm ≤ h.time.eval (eα a).length * maxPushes h.tm :=
    Nat.mul_le_mul_right _ hout.steps_le_m
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

end OutputLengthBound

section Composition

private inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

private inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

private def CompΓ (βΓ : Type) (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => βΓ
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def embedLeft {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

private def embedRight {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ βΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.left k) l =
      mkCompStk scr (Function.update S₁ k l) S₂ := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl
  | right k' => simp [mkCompStk, Function.update]; rfl

private lemma update_mkCompStk_right {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.right k) l =
      mkCompStk scr S₁ (Function.update S₂ k l) := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' => simp [mkCompStk, Function.update]; rfl
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl

private lemma update_mkCompStk_scratch {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr scr' : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x; cases x <;> (simp [mkCompStk, Function.update]; rfl)

private lemma stepAux_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option βΓ) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (βΓ := βΓ) (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .rev1 .left), (vo, r.var, v₂), mkCompStk scr r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_left]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih => simp only [embedLeft, TM2.stepAux, mkCompStk]; exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_left]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih => simp only [embedLeft, TM2.stepAux]; exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]; cases f v₁; exact ih₂ v₁ S₁; exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

private lemma stepAux_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option βΓ) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (βΓ := βΓ) (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .done .right), (vo, v₁, r.var), mkCompStk scr S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_right]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih => simp only [embedRight, TM2.stepAux, mkCompStk]; exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]; erw [update_mkCompStk_right]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih => simp only [embedRight, TM2.stepAux]; exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]; cases f v₂; exact ih₂ v₂ S₂; exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

private lemma iterate_step_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState), mkCompStk [] S₁ (fun _ => [])⟩) =
        some ⟨some .rev1, (none, v₁', M₂.initialState), mkCompStk [] S₁' (fun _ => [])⟩ := by
  intro steps; induction steps with
  | zero => intro l v₁ v₁' S₁ S₁' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩) = _
      have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩ =
          some (TM2.stepAux (embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l))
            (none, v₁, M₂.initialState) (mkCompStk [] S₁ (fun _ => []))) := by simp [TM2.step, hm]
      rw [hMstep] at h; rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂), mkCompStk [] (fun _ => []) S₂⟩) =
        some ⟨some .done, (none, M₁.initialState, v₂'), mkCompStk [] (fun _ => []) S₂'⟩ := by
  intro steps; induction steps with
  | zero => intro l v₂ v₂' S₂ S₂' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩) = _
      have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩ =
          some (TM2.stepAux (embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l))
            (none, M₁.initialState, v₂) (mkCompStk [] (fun _ => []) S₂)) := by simp [TM2.step, hm]
      rw [hMstep] at h; rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₂' rs S₂' h

private theorem tm2_comp
    {α β γ : Type} {eα : α → List Bool} {eβ : β → List Bool} {eγ : γ → List Bool}
    {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let M₁ := h1.tm
  let M₂ := h2.tm
  let : Fintype M₁.K := M₁.kFin
  let : Fintype M₂.K := M₂.kFin
  let : Fintype M₁.Λ := M₁.ΛFin
  let : Fintype M₂.Λ := M₂.ΛFin
  let : Fintype M₁.σ := M₁.σFin
  let : Fintype M₂.σ := M₂.σFin
  let : Fintype (CompStack M₁.K M₂.K) :=
    Fintype.ofEquiv (Unit ⊕ (M₁.K ⊕ M₂.K))
      { toFun := fun
          | .inl () => .scratch
          | .inr (.inl k) => .left k
          | .inr (.inr k) => .right k
        invFun := fun
          | .scratch => .inl ()
          | .left k => .inr (.inl k)
          | .right k => .inr (.inr k)
        left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
        right_inv := fun x => by cases x <;> rfl }
  let : Fintype (CompLabel M₁.Λ M₂.Λ) :=
    Fintype.ofEquiv (Fin 3 ⊕ (M₁.Λ ⊕ M₂.Λ))
      { toFun := fun
          | .inl 0 => .rev1
          | .inl 1 => .rev2
          | .inl 2 => .done
          | .inr (.inl l) => .left l
          | .inr (.inr l) => .right l
        invFun := fun
          | .rev1 => .inl 0
          | .rev2 => .inl 1
          | .done => .inl 2
          | .left l => .inr (.inl l)
          | .right l => .inr (.inr l)
        left_inv := fun x => by
          rcases x with i | (l | l)
          · fin_cases i <;> rfl
          · rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ Bool M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun
        | .left l₁ => embedLeft (βΓ := Bool) (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (βΓ := Bool) (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
          mkCompStk acc (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkCompStk_left]; congr 1; funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: acc) (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
              h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1; erw [update_mkCompStk_left, update_mkCompStk_scratch]
          dsimp only [mkCompStk]; congr 1
          · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
          · funext k; by_cases hk : k = M₁.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev2 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk xs (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkCompStk [] (fun _ => []) (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1; erw [update_mkCompStk_scratch]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: xs) (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk xs (fun _ => []) (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
          congr 1; congr 1; erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]; congr 1; funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + Polynomial.C 2 * outputPoly h1 + Polynomial.C 3 + h2.time.comp (outputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (eα a).length
      let y := eβ (f a)
      have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (eα a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (eα a))).stk (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map h1.inputAlphabet.invFun (eα a)))
          (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (h1.time.eval n) := by
        rw [hinit_eq]
        exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
      have hp2 : EvalsToInTime tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩)
          (y.length + 1) := by simpa using hrev1 y []
      have hp3 : EvalsToInTime tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have hinit_nil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hrev2 y.reverse []
        rw [hinit_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h
        exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
          (some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))))
          1 := by
        rw [hhalt_eq]
        exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [Polynomial.eval_comp]; exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
      exact evalsToInTime_mono hchain hbound }⟩

private lemma isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨m1⟩ := hf
  obtain ⟨m2⟩ := hg
  exact tm2_comp m1 m2

end Composition

section BitListFacts

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_length (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := rfl

end BitListFacts

section UnaryPoly

private def unaryPoly (p : Polynomial ℕ) (x : List Bool) : List Bool :=
  List.replicate (p.eval x.length) true

private def pushTrueN : ℕ → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) →
    TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)
  | 0, q => q
  | n + 1, q => .push () (fun _ => true) (pushTrueN n q)

private lemma stepAux_pushTrueN (n : ℕ) (q : TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool))
    (v : Option Bool) (S : ∀ _ : Unit, List Bool) :
    TM2.stepAux (pushTrueN n q) v S =
      TM2.stepAux q v (Function.update S () (List.replicate n true ++ S ())) := by
  induction n generalizing S with
  | zero =>
      simp only [pushTrueN, List.replicate_zero, List.nil_append]
      congr 1
  | succ n ih =>
      simp only [pushTrueN, TM2.stepAux]
      rw [ih]
      congr 1; funext u; cases u
      simp only [Function.update_self, List.replicate_succ]
      have hrep : List.replicate n true ++ true :: S () = true :: (List.replicate n true ++ S ()) := by
        clear ih; induction n with
        | zero => rfl
        | succ k ihk => simp [List.replicate_succ, ihk]
      rw [hrep]; rfl

private lemma rawPolyTime_constUnary (c : ℕ) :
    Nonempty (TM2ComputableInPolyTime id id (fun _ : List Bool => List.replicate c true)) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun s => s.isSome)
            (.load (fun _ => none) (.goto fun _ => ()))
            (.load (fun _ => none) (pushTrueN c .halt))) }
  have hclear : ∀ xs : List Bool,
      EvalsToInTime tm.step
        ⟨some (), none, fun _ => xs⟩
        (some ⟨none, none, fun _ => List.replicate c true⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        have hs : tm.step ⟨some (), none, fun _ => []⟩ =
            some ⟨none, none, fun _ => List.replicate c true⟩ := by
          change some (TM2.stepAux (tm.m ()) _ _) = _
          dsimp only [tm, TM2.stepAux]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          rw [stepAux_pushTrueN]
          simp only [TM2.stepAux, Function.update_self, List.append_nil]
          congr 1
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        have hs : tm.step ⟨some (), none, fun _ => b :: xs⟩ =
            some ⟨some (), none, fun _ => xs⟩ := by
          change some (TM2.stepAux (tm.m ()) _ _) = _
          dsimp only [tm, TM2.stepAux]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1
        exact evalsToInTime_step hs ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun xs => by
      have hi : initList tm (List.map (Equiv.refl Bool).invFun xs) =
          ⟨some (), none, fun _ => xs⟩ := by
        unfold initList; congr 1; funext u; cases u; simp [tm]
      have hh : haltList tm (List.map (Equiv.refl Bool).invFun (List.replicate c true)) =
          ⟨none, none, fun _ => List.replicate c true⟩ := by
        unfold haltList; congr 1; funext u; cases u; simp [tm]
      unfold TM2OutputsInTime
      simp only [Option.map_some, id_eq]
      rw [hi, hh]
      refine evalsToInTime_mono (hclear xs) ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega }⟩

private inductive MulStack (K : Type)
  | io | xCopy | rev | buf1 | buf2
  | sub : K → MulStack K
  deriving DecidableEq

private inductive MulLabel (Λ : Type)
  | dup | load | drain | outer | innerCopy | innerRest | clear
  | sub : Λ → MulLabel Λ

private def MulΓ (M : FinTM2) : MulStack M.K → Type
  | .sub k => M.Γ k
  | _ => Bool

private def mkMulStk {M : FinTM2} (io xCopy rev buf1 buf2 : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : MulStack M.K, List (MulΓ M k)
  | .io => io | .xCopy => xCopy | .rev => rev | .buf1 => buf1 | .buf2 => buf2 | .sub k => S k

private lemma updMul_io {M : FinTM2} (io io' xc r b1 b2 : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mkMulStk io xc r b1 b2 S) .io io' = mkMulStk io' xc r b1 b2 S := by
  funext k; cases k <;> (simp [mkMulStk, Function.update]; rfl)

private lemma updMul_xc {M : FinTM2} (io xc xc' r b1 b2 : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mkMulStk io xc r b1 b2 S) .xCopy xc' = mkMulStk io xc' r b1 b2 S := by
  funext k; cases k <;> (simp [mkMulStk, Function.update]; rfl)

private lemma updMul_rev {M : FinTM2} (io xc r r' b1 b2 : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mkMulStk io xc r b1 b2 S) .rev r' = mkMulStk io xc r' b1 b2 S := by
  funext k; cases k <;> (simp [mkMulStk, Function.update]; rfl)

private lemma updMul_b1 {M : FinTM2} (io xc r b1 b1' b2 : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mkMulStk io xc r b1 b2 S) .buf1 b1' = mkMulStk io xc r b1' b2 S := by
  funext k; cases k <;> (simp [mkMulStk, Function.update]; rfl)

private lemma updMul_b2 {M : FinTM2} (io xc r b1 b2 b2' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mkMulStk io xc r b1 b2 S) .buf2 b2' = mkMulStk io xc r b1 b2' S := by
  funext k; cases k <;> (simp [mkMulStk, Function.update]; rfl)

private lemma updMul_sub {M : FinTM2} (io xc r b1 b2 : List Bool) (S : ∀ k, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    Function.update (mkMulStk io xc r b1 b2 S) (.sub k) l =
      mkMulStk io xc r b1 b2 (Function.update S k l) := by
  funext x; cases x with
  | sub k' =>
      by_cases h : k' = k
      · subst h; simp [mkMulStk, Function.update]; rfl
      · simp [mkMulStk, Function.update, h]; rfl
  | _ => simp [mkMulStk, Function.update]; rfl

private def embedMul {M : FinTM2} :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (MulΓ M) (MulLabel M.Λ) (Option Bool × M.σ)
  | .push k f q => .push (.sub k) (fun s => f s.2) (embedMul q)
  | .peek k f q => .peek (.sub k) (fun s o => (s.1, f s.2 o)) (embedMul q)
  | .pop k f q => .pop (.sub k) (fun s o => (s.1, f s.2 o)) (embedMul q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedMul q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedMul q₁) (embedMul q₂)
  | .goto f => .goto (fun s => .sub (f s.2))
  | .halt => .goto (fun _ => .drain)

private lemma stepAux_embedMul {M : FinTM2} (q : TM2.Stmt M.Γ M.Λ M.σ) (vo : Option Bool)
    (v : M.σ) (io xc r b1 b2 : List Bool) (S : ∀ k, List (M.Γ k)) :
    let res := TM2.stepAux q v S
    TM2.stepAux (embedMul q) (vo, v) (mkMulStk io xc r b1 b2 S) =
      ⟨some (res.l.elim .drain .sub), (vo, res.var), mkMulStk io xc r b1 b2 res.stk⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [embedMul, TM2.stepAux, mkMulStk]; erw [updMul_sub]
      exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih => simp only [embedMul, TM2.stepAux, mkMulStk]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
      simp only [embedMul, TM2.stepAux, mkMulStk]; erw [updMul_sub]
      exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih => simp only [embedMul, TM2.stepAux]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedMul, TM2.stepAux]; cases f v
      · exact ih₂ v S
      · exact ih₁ v S
  | goto f => simp [embedMul, TM2.stepAux]
  | halt => simp [embedMul, TM2.stepAux]

private lemma iterate_embedMul {M : FinTM2}
    (m_host : MulLabel M.Λ → TM2.Stmt (MulΓ M) (MulLabel M.Λ) (Option Bool × M.σ))
    (hm : ∀ l : M.Λ, m_host (.sub l) = embedMul (M.m l)) (xc : List Bool) :
    ∀ (steps : ℕ) (l : M.Λ) (v v' : M.σ) (S S' : ∀ k, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v', S'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.sub l), (none, v), mkMulStk [] xc [] [] [] S⟩) =
        some ⟨some .drain, (none, v'), mkMulStk [] xc [] [] [] S'⟩ := by
  intro steps; induction steps with
  | zero => intro l v v' S S' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v v' S S' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v, S⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.sub l), (none, v), mkMulStk [] xc [] [] [] S⟩) = _
      have hM : M.step ⟨some l, v, S⟩ = some (TM2.stepAux (M.m l) v S) := rfl
      have hH : TM2.step m_host ⟨some (.sub l), (none, v), mkMulStk [] xc [] [] [] S⟩ =
          some (TM2.stepAux (embedMul (M.m l)) (none, v) (mkMulStk [] xc [] [] [] S)) := by
        simp [TM2.step, hm]
      rw [hM] at h; rw [hH, stepAux_embedMul]
      rcases hr : TM2.stepAux (M.m l) v S with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hn : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hn, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v' rs S' h

private lemma rawPolyTime_mulByLen {f : List Bool → List Bool}
    (hf : Nonempty (TM2ComputableInPolyTime id id f)) :
    Nonempty (TM2ComputableInPolyTime id id (fun x => List.replicate (x.length * (f x).length) true)) := by
  obtain ⟨h⟩ := hf
  let M := h.tm
  let : Fintype M.K := M.kFin
  let : Fintype M.Λ := M.ΛFin
  let : Fintype M.σ := M.σFin
  let : Fintype (MulStack M.K) :=
    Fintype.ofEquiv (Fin 5 ⊕ M.K)
      { toFun := fun
          | .inl 0 => .io | .inl 1 => .xCopy | .inl 2 => .rev
          | .inl 3 => .buf1 | .inl 4 => .buf2 | .inr k => .sub k
        invFun := fun
          | .io => .inl 0 | .xCopy => .inl 1 | .rev => .inl 2
          | .buf1 => .inl 3 | .buf2 => .inl 4 | .sub k => .inr k
        left_inv := fun x => by
          rcases x with i | k
          · fin_cases i <;> rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let : Fintype (MulLabel M.Λ) :=
    Fintype.ofEquiv (Fin 7 ⊕ M.Λ)
      { toFun := fun
          | .inl 0 => .dup | .inl 1 => .load | .inl 2 => .drain | .inl 3 => .outer
          | .inl 4 => .innerCopy | .inl 5 => .innerRest | .inl 6 => .clear | .inr l => .sub l
        invFun := fun
          | .dup => .inl 0 | .load => .inl 1 | .drain => .inl 2 | .outer => .inl 3
          | .innerCopy => .inl 4 | .innerRest => .inl 5 | .clear => .inl 6 | .sub l => .inr l
        left_inv := fun x => by
          rcases x with i | l
          · fin_cases i <;> rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := MulStack M.K
      k₀ := .io
      k₁ := .io
      Γ := MulΓ M
      Λ := MulLabel M.Λ
      main := .dup
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := (inferInstance : Fintype Bool)
      m := fun
        | .dup =>
            .pop .io (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .xCopy (fun s => s.1.getD false)
                  (.push .rev (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .dup))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .load)))
        | .load =>
            .pop .rev (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.sub M.k₀) (fun s => h.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .load)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .sub M.main)))
        | .sub l => embedMul (M.m l)
        | .drain =>
            .pop (.sub M.k₁) (fun s o => (o.map (fun _ => true), s.2))
              (.branch (fun s => s.1.isSome)
                (.push .buf1 (fun _ => true)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .drain)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .outer)))
        | .outer =>
            .pop .xCopy (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .innerCopy))
                (.load (fun s => (none, s.2)) (.goto fun _ => .clear)))
        | .innerCopy =>
            .pop .buf1 (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .buf2 (fun _ => true)
                  (.push .io (fun _ => true)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .innerCopy))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .innerRest)))
        | .innerRest =>
            .pop .buf2 (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .buf1 (fun _ => true)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .innerRest)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .outer)))
        | .clear =>
            .pop .buf1 (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .clear))
                (.load (fun s => (none, s.2)) .halt)) }
  have hdup : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .dup, (none, M.initialState), mkMulStk xs acc acc [] [] (fun _ => [])⟩
        (some ⟨some .load, (none, M.initialState),
          mkMulStk [] (xs.reverse ++ acc) (xs.reverse ++ acc) [] [] (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hs : tm.step ⟨some .dup, (none, M.initialState), mkMulStk [] acc acc [] [] (fun _ => [])⟩ =
            some ⟨some .load, (none, M.initialState), mkMulStk [] acc acc [] [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .dup) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updMul_io]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hs : tm.step ⟨some .dup, (none, M.initialState), mkMulStk (b :: xs) acc acc [] [] (fun _ => [])⟩ =
            some ⟨some .dup, (none, M.initialState), mkMulStk xs (b :: acc) (b :: acc) [] [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .dup) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updMul_io, updMul_xc, updMul_rev]; rfl
        have hr := ih (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have hload : ∀ (xs xc acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .load, (none, M.initialState),
          mkMulStk [] xc xs [] [] (initList M (acc.map h.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.sub M.main), (none, M.initialState),
          mkMulStk [] xc [] [] [] (initList M ((xs.reverse ++ acc).map h.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro xc acc
        have hs : tm.step ⟨some .load, (none, M.initialState),
              mkMulStk [] xc [] [] [] (initList M (acc.map h.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.sub M.main), (none, M.initialState),
              mkMulStk [] xc [] [] [] (initList M (acc.map h.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .load) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updMul_rev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro xc acc
        have hs : tm.step ⟨some .load, (none, M.initialState),
              mkMulStk [] xc (b :: xs) [] [] (initList M (acc.map h.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .load, (none, M.initialState),
              mkMulStk [] xc xs [] [] (initList M ((b :: acc).map h.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .load) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updMul_rev, updMul_sub]; dsimp only [mkMulStk]; congr 1; funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih xc (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have hdrain : ∀ (ys : List Bool) (xc : List Bool) (k : ℕ),
      EvalsToInTime tm.step
        ⟨some .drain, (none, M.initialState),
          mkMulStk [] xc [] (List.replicate k true) [] (haltList M (ys.map h.outputAlphabet.invFun)).stk⟩
        (some ⟨some .outer, (none, M.initialState),
          mkMulStk [] xc [] (List.replicate (ys.length + k) true) [] (fun _ => [])⟩)
        (ys.length + 1) := by
    intro ys; induction ys with
    | nil =>
        intro xc k
        have hs : tm.step ⟨some .drain, (none, M.initialState),
              mkMulStk [] xc [] (List.replicate k true) [] (haltList M ([].map h.outputAlphabet.invFun)).stk⟩ =
            some ⟨some .outer, (none, M.initialState),
              mkMulStk [] xc [] (List.replicate k true) [] (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map h.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m .drain) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]; rw [hhd]
          simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updMul_sub]; congr 1; funext j
          by_cases hj : j = M.k₁
          · subst hj; simp
          · simp [haltList, hj]
        simp only [List.length_nil, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b ys ih =>
        intro xc k
        have hs : tm.step ⟨some .drain, (none, M.initialState),
              mkMulStk [] xc [] (List.replicate k true) []
                (haltList M ((b :: ys).map h.outputAlphabet.invFun)).stk⟩ =
            some ⟨some .drain, (none, M.initialState),
              mkMulStk [] xc [] (List.replicate (k + 1) true) []
                (haltList M (ys.map h.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((b :: ys).map h.outputAlphabet.invFun)).stk M.k₁ =
              h.outputAlphabet.invFun b :: ys.map h.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m .drain) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]; rw [hhd]
          simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [updMul_sub, updMul_b1]; dsimp only [mkMulStk]; congr 1
          funext j
          by_cases hj : j = M.k₁
          · subst hj; simp [haltList]
          · simp [haltList, hj]
        have hr := ih xc (k + 1)
        have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
        rw [hlen] at hr
        exact evalsToInTime_step hs hr
  have hcopy : ∀ (m k j : ℕ) (xc : List Bool),
      EvalsToInTime tm.step
        ⟨some .innerCopy, (none, M.initialState),
          mkMulStk (List.replicate k true) xc [] (List.replicate m true) (List.replicate j true) (fun _ => [])⟩
        (some ⟨some .innerRest, (none, M.initialState),
          mkMulStk (List.replicate (m + k) true) xc [] [] (List.replicate (m + j) true) (fun _ => [])⟩)
        (m + 1) := by
    intro m; induction m with
    | zero =>
        intro k j xc
        have hs : tm.step ⟨some .innerCopy, (none, M.initialState),
              mkMulStk (List.replicate k true) xc [] [] (List.replicate j true) (fun _ => [])⟩ =
            some ⟨some .innerRest, (none, M.initialState),
              mkMulStk (List.replicate k true) xc [] [] (List.replicate j true) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .innerCopy) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updMul_b1]
        simp only [List.replicate_zero, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ m ih =>
        intro k j xc
        have hs : tm.step ⟨some .innerCopy, (none, M.initialState),
              mkMulStk (List.replicate k true) xc [] (List.replicate (m + 1) true)
                (List.replicate j true) (fun _ => [])⟩ =
            some ⟨some .innerCopy, (none, M.initialState),
              mkMulStk (List.replicate (k + 1) true) xc [] (List.replicate m true)
                (List.replicate (j + 1) true) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .innerCopy) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [updMul_b1, updMul_b2, updMul_io]; rfl
        have hr := ih (k + 1) (j + 1) xc
        have hk : m + (k + 1) = m + 1 + k := by omega
        have hj : m + (j + 1) = m + 1 + j := by omega
        rw [hk, hj] at hr
        exact evalsToInTime_step hs hr
  have hrest : ∀ (m j k : ℕ) (xc : List Bool),
      EvalsToInTime tm.step
        ⟨some .innerRest, (none, M.initialState),
          mkMulStk (List.replicate k true) xc [] (List.replicate j true) (List.replicate m true) (fun _ => [])⟩
        (some ⟨some .outer, (none, M.initialState),
          mkMulStk (List.replicate k true) xc [] (List.replicate (m + j) true) [] (fun _ => [])⟩)
        (m + 1) := by
    intro m; induction m with
    | zero =>
        intro j k xc
        have hs : tm.step ⟨some .innerRest, (none, M.initialState),
              mkMulStk (List.replicate k true) xc [] (List.replicate j true) [] (fun _ => [])⟩ =
            some ⟨some .outer, (none, M.initialState),
              mkMulStk (List.replicate k true) xc [] (List.replicate j true) [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .innerRest) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updMul_b2]
        simp only [List.replicate_zero, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ m ih =>
        intro j k xc
        have hs : tm.step ⟨some .innerRest, (none, M.initialState),
              mkMulStk (List.replicate k true) xc [] (List.replicate j true)
                (List.replicate (m + 1) true) (fun _ => [])⟩ =
            some ⟨some .innerRest, (none, M.initialState),
              mkMulStk (List.replicate k true) xc [] (List.replicate (j + 1) true)
                (List.replicate m true) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .innerRest) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [updMul_b2, updMul_b1]; rfl
        have hr := ih (j + 1) k xc
        have hj : m + (j + 1) = m + 1 + j := by omega
        rw [hj] at hr
        exact evalsToInTime_step hs hr
  have houter : ∀ (xs : List Bool) (m k : ℕ),
      EvalsToInTime tm.step
        ⟨some .outer, (none, M.initialState),
          mkMulStk (List.replicate k true) xs [] (List.replicate m true) [] (fun _ => [])⟩
        (some ⟨some .clear, (none, M.initialState),
          mkMulStk (List.replicate (xs.length * m + k) true) [] [] (List.replicate m true) [] (fun _ => [])⟩)
        (xs.length * (2 * m + 3) + 1) := by
    intro xs; induction xs with
    | nil =>
        intro m k
        have hs : tm.step ⟨some .outer, (none, M.initialState),
              mkMulStk (List.replicate k true) [] [] (List.replicate m true) [] (fun _ => [])⟩ =
            some ⟨some .clear, (none, M.initialState),
              mkMulStk (List.replicate k true) [] [] (List.replicate m true) [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .outer) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updMul_xc]
        simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro m k
        have hs : tm.step ⟨some .outer, (none, M.initialState),
              mkMulStk (List.replicate k true) (b :: xs) [] (List.replicate m true) [] (fun _ => [])⟩ =
            some ⟨some .innerCopy, (none, M.initialState),
              mkMulStk (List.replicate k true) xs [] (List.replicate m true) [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .outer) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [updMul_xc]
        have hc := hcopy m k 0 xs
        have hr := hrest m 0 (m + k) xs
        have ho := ih m (m + k)
        simp only [Nat.add_zero] at hc hr
        have hstep1 := evalsToInTime_step hs ((hc.trans _ _ _ _ _ _ hr).trans _ _ _ _ _ _ ho)
        have hmul : xs.length * m + (m + k) = (b :: xs).length * m + k := by
          simp only [List.length_cons]; ring
        rw [hmul] at hstep1
        refine evalsToInTime_mono hstep1 ?_
        simp only [List.length_cons]; ring_nf; omega
  have hclear : ∀ (m k : ℕ),
      EvalsToInTime tm.step
        ⟨some .clear, (none, M.initialState),
          mkMulStk (List.replicate k true) [] [] (List.replicate m true) [] (fun _ => [])⟩
        (some ⟨none, (none, M.initialState),
          mkMulStk (List.replicate k true) [] [] [] [] (fun _ => [])⟩)
        (m + 1) := by
    intro m; induction m with
    | zero =>
        intro k
        have hs : tm.step ⟨some .clear, (none, M.initialState),
              mkMulStk (List.replicate k true) [] [] [] [] (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState),
              mkMulStk (List.replicate k true) [] [] [] [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .clear) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updMul_b1]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ m ih =>
        intro k
        have hs : tm.step ⟨some .clear, (none, M.initialState),
              mkMulStk (List.replicate k true) [] [] (List.replicate (m + 1) true) [] (fun _ => [])⟩ =
            some ⟨some .clear, (none, M.initialState),
              mkMulStk (List.replicate k true) [] [] (List.replicate m true) [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .clear) _ _) = _
          dsimp only [tm, TM2.stepAux, mkMulStk, MulΓ]
          simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [updMul_b1]
        exact evalsToInTime_step hs (ih k)
  let T : Polynomial ℕ :=
    Polynomial.C 5 * Polynomial.X + Polynomial.C 6 + h.time +
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) * outputPoly h
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun xs => by
      have hi : initList tm (List.map (Equiv.refl Bool).invFun xs) =
          ⟨some .dup, (none, M.initialState), mkMulStk xs [] [] [] [] (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | io => simp [tm, mkMulStk]; exact List.map_id _
        | _ => rfl
      have hh : haltList tm (List.map (Equiv.refl Bool).invFun (List.replicate (xs.length * (f xs).length) true)) =
          ⟨none, (none, M.initialState),
            mkMulStk (List.replicate (xs.length * (f xs).length) true) [] [] [] [] (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | io => simp [tm, mkMulStk]; exact List.map_id _
        | _ => rfl
      unfold TM2OutputsInTime; simp only [Option.map_some, id_eq]; rw [hi, hh]
      have hp1 : EvalsToInTime tm.step
          ⟨some .dup, (none, M.initialState), mkMulStk xs [] [] [] [] (fun _ => [])⟩
          (some ⟨some .load, (none, M.initialState),
            mkMulStk [] xs.reverse xs.reverse [] [] (fun _ => [])⟩)
          (xs.length + 1) := by simpa using hdup xs []
      have hp2 : EvalsToInTime tm.step
          ⟨some .load, (none, M.initialState),
            mkMulStk [] xs.reverse xs.reverse [] [] (fun _ => [])⟩
          (some ⟨some (.sub M.main), (none, M.initialState),
            mkMulStk [] xs.reverse [] [] [] (initList M (xs.map h.inputAlphabet.invFun)).stk⟩)
          (xs.length + 1) := by
        have hnil : (initList M ([].map h.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h2 := hload xs.reverse xs.reverse []
        rw [hnil, List.reverse_reverse, List.append_nil, List.length_reverse] at h2
        exact h2
      have hp3_raw := h.outputsFun xs
      have hp3 : EvalsToInTime tm.step
          ⟨some (.sub M.main), (none, M.initialState),
            mkMulStk [] xs.reverse [] [] [] (initList M (xs.map h.inputAlphabet.invFun)).stk⟩
          (some ⟨some .drain, (none, M.initialState),
            mkMulStk [] xs.reverse [] [] [] (haltList M ((f xs).map h.outputAlphabet.invFun)).stk⟩)
          (h.time.eval xs.length) :=
        ⟨⟨hp3_raw.steps, iterate_embedMul tm.m (fun _ => rfl) xs.reverse hp3_raw.steps
          M.main M.initialState M.initialState _ _ hp3_raw.evals_in_steps⟩, hp3_raw.steps_le_m⟩
      have hp4 : EvalsToInTime tm.step
          ⟨some .drain, (none, M.initialState),
            mkMulStk [] xs.reverse [] [] [] (haltList M ((f xs).map h.outputAlphabet.invFun)).stk⟩
          (some ⟨some .outer, (none, M.initialState),
            mkMulStk [] xs.reverse [] (List.replicate (f xs).length true) [] (fun _ => [])⟩)
          ((f xs).length + 1) := by simpa using hdrain (f xs) xs.reverse 0
      have hp5 : EvalsToInTime tm.step
          ⟨some .outer, (none, M.initialState),
            mkMulStk [] xs.reverse [] (List.replicate (f xs).length true) [] (fun _ => [])⟩
          (some ⟨some .clear, (none, M.initialState),
            mkMulStk (List.replicate (xs.length * (f xs).length) true) [] []
              (List.replicate (f xs).length true) [] (fun _ => [])⟩)
          (xs.length * (2 * (f xs).length + 3) + 1) := by
        simpa [List.length_reverse] using houter xs.reverse (f xs).length 0
      have hp6 := hclear (f xs).length (xs.length * (f xs).length)
      have hchain := (((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5).trans _ _ _ _ _ _ hp6)
      refine evalsToInTime_mono hchain ?_
      have hflen : (f xs).length ≤ (outputPoly h).eval xs.length := output_length_le_outputPoly h xs
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith }⟩

private inductive AddStack (K₁ K₂ : Type)
  | io | rev1 | rev2
  | left : K₁ → AddStack K₁ K₂
  | right : K₂ → AddStack K₁ K₂
  deriving DecidableEq

private inductive AddLabel (Λ₁ Λ₂ : Type)
  | dup | load1 | load2 | drain1 | drain2
  | left : Λ₁ → AddLabel Λ₁ Λ₂
  | right : Λ₂ → AddLabel Λ₁ Λ₂

private def AddΓ (M₁ M₂ : FinTM2) : AddStack M₁.K M₂.K → Type
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂
  | _ => Bool

private def mkAddStk {M₁ M₂ : FinTM2} (io r1 r2 : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : AddStack M₁.K M₂.K, List (AddΓ M₁ M₂ k)
  | .io => io | .rev1 => r1 | .rev2 => r2 | .left k₁ => S₁ k₁ | .right k₂ => S₂ k₂

private lemma updAdd_io {M₁ M₂ : FinTM2} (io io' r1 r2 : List Bool) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkAddStk io r1 r2 S₁ S₂) .io io' = mkAddStk io' r1 r2 S₁ S₂ := by
  funext k; cases k <;> (simp [mkAddStk, Function.update]; rfl)

private lemma updAdd_r1 {M₁ M₂ : FinTM2} (io r1 r1' r2 : List Bool) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkAddStk io r1 r2 S₁ S₂) .rev1 r1' = mkAddStk io r1' r2 S₁ S₂ := by
  funext k; cases k <;> (simp [mkAddStk, Function.update]; rfl)

private lemma updAdd_r2 {M₁ M₂ : FinTM2} (io r1 r2 r2' : List Bool) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkAddStk io r1 r2 S₁ S₂) .rev2 r2' = mkAddStk io r1 r2' S₁ S₂ := by
  funext k; cases k <;> (simp [mkAddStk, Function.update]; rfl)

private lemma updAdd_left {M₁ M₂ : FinTM2} (io r1 r2 : List Bool) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkAddStk io r1 r2 S₁ S₂) (.left k) l =
      mkAddStk io r1 r2 (Function.update S₁ k l) S₂ := by
  funext x; cases x with
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkAddStk, Function.update]; rfl
      · simp [mkAddStk, Function.update, h]; rfl
  | _ => simp [mkAddStk, Function.update]; rfl

private lemma updAdd_right {M₁ M₂ : FinTM2} (io r1 r2 : List Bool) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkAddStk io r1 r2 S₁ S₂) (.right k) l =
      mkAddStk io r1 r2 S₁ (Function.update S₂ k l) := by
  funext x; cases x with
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkAddStk, Function.update]; rfl
      · simp [mkAddStk, Function.update, h]; rfl
  | _ => simp [mkAddStk, Function.update]; rfl

private def embedAddL {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (AddΓ M₁ M₂) (AddLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedAddL q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedAddL q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedAddL q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedAddL q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedAddL q₁) (embedAddL q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .drain1)

private def embedAddR {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (AddΓ M₁ M₂) (AddLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedAddR q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedAddR q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedAddR q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedAddR q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedAddR q₁) (embedAddR q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .drain2)

private lemma stepAux_embedAddL {M₁ M₂ : FinTM2} (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option Bool)
    (v₁ : M₁.σ) (v₂ : M₂.σ) (io r1 r2 : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let res := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedAddL (M₂ := M₂) q) (vo, v₁, v₂) (mkAddStk io r1 r2 S₁ S₂) =
      ⟨some (res.l.elim .drain1 .left), (vo, res.var, v₂), mkAddStk io r1 r2 res.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih => simp only [embedAddL, TM2.stepAux, mkAddStk]; erw [updAdd_left]; exact ih v₁ _
  | peek k f q ih => simp only [embedAddL, TM2.stepAux, mkAddStk]; exact ih _ S₁
  | pop k f q ih => simp only [embedAddL, TM2.stepAux, mkAddStk]; erw [updAdd_left]; exact ih _ _
  | load f q ih => simp only [embedAddL, TM2.stepAux]; exact ih _ S₁
  | branch f q₁ q₂ ih₁ ih₂ => simp only [embedAddL, TM2.stepAux]; cases f v₁; exact ih₂ v₁ S₁; exact ih₁ v₁ S₁
  | goto f => simp [embedAddL, TM2.stepAux]
  | halt => simp [embedAddL, TM2.stepAux]

private lemma stepAux_embedAddR {M₁ M₂ : FinTM2} (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option Bool)
    (v₁ : M₁.σ) (v₂ : M₂.σ) (io r1 r2 : List Bool) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let res := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedAddR (M₁ := M₁) q) (vo, v₁, v₂) (mkAddStk io r1 r2 S₁ S₂) =
      ⟨some (res.l.elim .drain2 .right), (vo, v₁, res.var), mkAddStk io r1 r2 S₁ res.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih => simp only [embedAddR, TM2.stepAux, mkAddStk]; erw [updAdd_right]; exact ih v₂ _
  | peek k f q ih => simp only [embedAddR, TM2.stepAux, mkAddStk]; exact ih _ S₂
  | pop k f q ih => simp only [embedAddR, TM2.stepAux, mkAddStk]; erw [updAdd_right]; exact ih _ _
  | load f q ih => simp only [embedAddR, TM2.stepAux]; exact ih _ S₂
  | branch f q₁ q₂ ih₁ ih₂ => simp only [embedAddR, TM2.stepAux]; cases f v₂; exact ih₂ v₂ S₂; exact ih₁ v₂ S₂
  | goto f => simp [embedAddR, TM2.stepAux]
  | halt => simp [embedAddR, TM2.stepAux]

private lemma iterate_embedAddL {M₁ M₂ : FinTM2}
    (m_host : AddLabel M₁.Λ M₂.Λ → TM2.Stmt (AddΓ M₁ M₂) (AddLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedAddL (M₂ := M₂) (M₁.m l))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState), mkAddStk [] [] [] S₁ S₂⟩) =
        some ⟨some .drain1, (none, v₁', M₂.initialState), mkAddStk [] [] [] S₁' S₂⟩ := by
  intro steps; induction steps with
  | zero => intro l v₁ v₁' S₁ S₁' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState), mkAddStk [] [] [] S₁ S₂⟩) = _
      have hM : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hH : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState), mkAddStk [] [] [] S₁ S₂⟩ =
          some (TM2.stepAux (embedAddL (M₂ := M₂) (M₁.m l)) (none, v₁, M₂.initialState)
            (mkAddStk [] [] [] S₁ S₂)) := by simp [TM2.step, hm]
      rw [hM] at h; rw [hH, stepAux_embedAddL]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hn : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hn, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₁' rs S₁' h

private lemma iterate_embedAddR {M₁ M₂ : FinTM2}
    (m_host : AddLabel M₁.Λ M₂.Λ → TM2.Stmt (AddΓ M₁ M₂) (AddLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedAddR (M₁ := M₁) (M₂.m l)) (io : List Bool) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂), mkAddStk io [] [] (fun _ => []) S₂⟩) =
        some ⟨some .drain2, (none, M₁.initialState, v₂'), mkAddStk io [] [] (fun _ => []) S₂'⟩ := by
  intro steps; induction steps with
  | zero => intro l v₂ v₂' S₂ S₂' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkAddStk io [] [] (fun _ => []) S₂⟩) = _
      have hM : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hH : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
            mkAddStk io [] [] (fun _ => []) S₂⟩ =
          some (TM2.stepAux (embedAddR (M₁ := M₁) (M₂.m l)) (none, M₁.initialState, v₂)
            (mkAddStk io [] [] (fun _ => []) S₂)) := by simp [TM2.step, hm]
      rw [hM] at h; rw [hH, stepAux_embedAddR]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hn : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hn, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v₂' rs S₂' h

private lemma rawPolyTime_addUnary {f g : List Bool → List Bool}
    (hf : Nonempty (TM2ComputableInPolyTime id id f))
    (hg : Nonempty (TM2ComputableInPolyTime id id g)) :
    Nonempty (TM2ComputableInPolyTime id id (fun x => List.replicate ((f x).length + (g x).length) true)) := by
  obtain ⟨h1⟩ := hf
  obtain ⟨h2⟩ := hg
  let M₁ := h1.tm
  let M₂ := h2.tm
  let : Fintype M₁.K := M₁.kFin
  let : Fintype M₂.K := M₂.kFin
  let : Fintype M₁.Λ := M₁.ΛFin
  let : Fintype M₂.Λ := M₂.ΛFin
  let : Fintype M₁.σ := M₁.σFin
  let : Fintype M₂.σ := M₂.σFin
  let : Fintype (AddStack M₁.K M₂.K) :=
    Fintype.ofEquiv (Fin 3 ⊕ (M₁.K ⊕ M₂.K))
      { toFun := fun
          | .inl 0 => .io | .inl 1 => .rev1 | .inl 2 => .rev2
          | .inr (.inl k) => .left k | .inr (.inr k) => .right k
        invFun := fun
          | .io => .inl 0 | .rev1 => .inl 1 | .rev2 => .inl 2
          | .left k => .inr (.inl k) | .right k => .inr (.inr k)
        left_inv := fun x => by
          rcases x with i | (k | k)
          · fin_cases i <;> rfl
          · rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let : Fintype (AddLabel M₁.Λ M₂.Λ) :=
    Fintype.ofEquiv (Fin 5 ⊕ (M₁.Λ ⊕ M₂.Λ))
      { toFun := fun
          | .inl 0 => .dup | .inl 1 => .load1 | .inl 2 => .load2
          | .inl 3 => .drain1 | .inl 4 => .drain2
          | .inr (.inl l) => .left l | .inr (.inr l) => .right l
        invFun := fun
          | .dup => .inl 0 | .load1 => .inl 1 | .load2 => .inl 2
          | .drain1 => .inl 3 | .drain2 => .inl 4
          | .left l => .inr (.inl l) | .right l => .inr (.inr l)
        left_inv := fun x => by
          rcases x with i | (l | l)
          · fin_cases i <;> rfl
          · rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := AddStack M₁.K M₂.K
      k₀ := .io
      k₁ := .io
      Γ := AddΓ M₁ M₂
      Λ := AddLabel M₁.Λ M₂.Λ
      main := .dup
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := (inferInstance : Fintype Bool)
      m := fun
        | .dup =>
            .pop .io (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .rev1 (fun s => s.1.getD false)
                  (.push .rev2 (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .dup))))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .load1)))
        | .load1 =>
            .pop .rev1 (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.left M₁.k₀) (fun s => h1.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .load1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .load2)))
        | .load2 =>
            .pop .rev2 (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .load2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .left M₁.main)))
        | .left l => embedAddL (M₂ := M₂) (M₁.m l)
        | .right l => embedAddR (M₁ := M₁) (M₂.m l)
        | .drain1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map (fun _ => true), s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .io (fun _ => true)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .drain1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .drain2 =>
            .pop (.right M₂.k₁) (fun s o => (o.map (fun _ => true), s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .io (fun _ => true)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .drain2)))
                (.load (fun s => (none, s.2.1, s.2.2)) .halt)) }
  have hdup : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .dup, (none, M₁.initialState, M₂.initialState), mkAddStk xs acc acc (fun _ => []) (fun _ => [])⟩
        (some ⟨some .load1, (none, M₁.initialState, M₂.initialState),
          mkAddStk [] (xs.reverse ++ acc) (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hs : tm.step ⟨some .dup, (none, M₁.initialState, M₂.initialState),
              mkAddStk [] acc acc (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .load1, (none, M₁.initialState, M₂.initialState),
              mkAddStk [] acc acc (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .dup) _ _) = _
          dsimp only [tm, TM2.stepAux, mkAddStk, AddΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updAdd_io]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hs : tm.step ⟨some .dup, (none, M₁.initialState, M₂.initialState),
              mkAddStk (b :: xs) acc acc (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .dup, (none, M₁.initialState, M₂.initialState),
              mkAddStk xs (b :: acc) (b :: acc) (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .dup) _ _) = _
          dsimp only [tm, TM2.stepAux, mkAddStk, AddΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updAdd_io, updAdd_r1, updAdd_r2]; rfl
        have hr := ih (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have hload1 : ∀ (xs r2 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .load1, (none, M₁.initialState, M₂.initialState),
          mkAddStk [] xs r2 (initList M₁ (acc.map h1.inputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .load2, (none, M₁.initialState, M₂.initialState),
          mkAddStk [] [] r2 (initList M₁ ((xs.reverse ++ acc).map h1.inputAlphabet.invFun)).stk (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro r2 acc
        have hs : tm.step ⟨some .load1, (none, M₁.initialState, M₂.initialState),
              mkAddStk [] [] r2 (initList M₁ (acc.map h1.inputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .load2, (none, M₁.initialState, M₂.initialState),
              mkAddStk [] [] r2 (initList M₁ (acc.map h1.inputAlphabet.invFun)).stk (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .load1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkAddStk, AddΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updAdd_r1]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro r2 acc
        have hs : tm.step ⟨some .load1, (none, M₁.initialState, M₂.initialState),
              mkAddStk [] (b :: xs) r2 (initList M₁ (acc.map h1.inputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .load1, (none, M₁.initialState, M₂.initialState),
              mkAddStk [] xs r2 (initList M₁ ((b :: acc).map h1.inputAlphabet.invFun)).stk (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .load1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkAddStk, AddΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updAdd_r1, updAdd_left]; dsimp only [mkAddStk]; congr 1; funext k
          by_cases hk : k = M₁.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih r2 (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have hload2 : ∀ (xs acc : List Bool) (S₁ : ∀ k, List (M₁.Γ k)),
      EvalsToInTime tm.step
        ⟨some .load2, (none, M₁.initialState, M₂.initialState),
          mkAddStk [] [] xs S₁ (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
          mkAddStk [] [] [] S₁ (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc S₁
        have hs : tm.step ⟨some .load2, (none, M₁.initialState, M₂.initialState),
              mkAddStk [] [] [] S₁ (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
              mkAddStk [] [] [] S₁ (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .load2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkAddStk, AddΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updAdd_r2]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc S₁
        have hs : tm.step ⟨some .load2, (none, M₁.initialState, M₂.initialState),
              mkAddStk [] [] (b :: xs) S₁ (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .load2, (none, M₁.initialState, M₂.initialState),
              mkAddStk [] [] xs S₁ (initList M₂ ((b :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .load2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkAddStk, AddΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updAdd_r2, updAdd_right]; dsimp only [mkAddStk]; congr 1; funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih (b :: acc) S₁
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have hdrain1 : ∀ (ys : List Bool) (k : ℕ) (S₂ : ∀ k, List (M₂.Γ k)),
      EvalsToInTime tm.step
        ⟨some .drain1, (none, M₁.initialState, M₂.initialState),
          mkAddStk (List.replicate k true) [] [] (haltList M₁ (ys.map h1.outputAlphabet.invFun)).stk S₂⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkAddStk (List.replicate (ys.length + k) true) [] [] (fun _ => []) S₂⟩)
        (ys.length + 1) := by
    intro ys; induction ys with
    | nil =>
        intro k S₂
        have hs : tm.step ⟨some .drain1, (none, M₁.initialState, M₂.initialState),
              mkAddStk (List.replicate k true) [] []
                (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk S₂⟩ =
            some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkAddStk (List.replicate k true) [] [] (fun _ => []) S₂⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m .drain1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkAddStk, AddΓ]; rw [hhd]
          simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updAdd_left]; congr 1; funext j
          by_cases hj : j = M₁.k₁
          · subst hj; simp
          · simp [haltList, hj]
        simp only [List.length_nil, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b ys ih =>
        intro k S₂
        have hs : tm.step ⟨some .drain1, (none, M₁.initialState, M₂.initialState),
              mkAddStk (List.replicate k true) [] []
                (haltList M₁ ((b :: ys).map h1.outputAlphabet.invFun)).stk S₂⟩ =
            some ⟨some .drain1, (none, M₁.initialState, M₂.initialState),
              mkAddStk (List.replicate (k + 1) true) [] []
                (haltList M₁ (ys.map h1.outputAlphabet.invFun)).stk S₂⟩ := by
          have hhd : (haltList M₁ ((b :: ys).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
              h1.outputAlphabet.invFun b :: ys.map h1.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m .drain1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkAddStk, AddΓ]; rw [hhd]
          simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [updAdd_left, updAdd_io]; dsimp only [mkAddStk]; congr 1
          funext j
          by_cases hj : j = M₁.k₁
          · subst hj; simp [haltList]
          · simp [haltList, hj]
        have hr := ih (k + 1) S₂
        have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
        rw [hlen] at hr
        exact evalsToInTime_step hs hr
  have hdrain2 : ∀ (ys : List Bool) (k : ℕ),
      EvalsToInTime tm.step
        ⟨some .drain2, (none, M₁.initialState, M₂.initialState),
          mkAddStk (List.replicate k true) [] [] (fun _ => [])
            (haltList M₂ (ys.map h2.outputAlphabet.invFun)).stk⟩
        (some ⟨none, (none, M₁.initialState, M₂.initialState),
          mkAddStk (List.replicate (ys.length + k) true) [] [] (fun _ => []) (fun _ => [])⟩)
        (ys.length + 1) := by
    intro ys; induction ys with
    | nil =>
        intro k
        have hs : tm.step ⟨some .drain2, (none, M₁.initialState, M₂.initialState),
              mkAddStk (List.replicate k true) [] [] (fun _ => [])
                (haltList M₂ ([].map h2.outputAlphabet.invFun)).stk⟩ =
            some ⟨none, (none, M₁.initialState, M₂.initialState),
              mkAddStk (List.replicate k true) [] [] (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₂ ([].map h2.outputAlphabet.invFun)).stk M₂.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m .drain2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkAddStk, AddΓ]; rw [hhd]
          simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updAdd_right]; congr 1; funext j
          by_cases hj : j = M₂.k₁
          · subst hj; simp
          · simp [haltList, hj]
        simp only [List.length_nil, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b ys ih =>
        intro k
        have hs : tm.step ⟨some .drain2, (none, M₁.initialState, M₂.initialState),
              mkAddStk (List.replicate k true) [] [] (fun _ => [])
                (haltList M₂ ((b :: ys).map h2.outputAlphabet.invFun)).stk⟩ =
            some ⟨some .drain2, (none, M₁.initialState, M₂.initialState),
              mkAddStk (List.replicate (k + 1) true) [] [] (fun _ => [])
                (haltList M₂ (ys.map h2.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M₂ ((b :: ys).map h2.outputAlphabet.invFun)).stk M₂.k₁ =
              h2.outputAlphabet.invFun b :: ys.map h2.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m .drain2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkAddStk, AddΓ]; rw [hhd]
          simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [updAdd_right, updAdd_io]; dsimp only [mkAddStk]; congr 1
          funext j
          by_cases hj : j = M₂.k₁
          · subst hj; simp [haltList]
          · simp [haltList, hj]
        have hr := ih (k + 1)
        have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
        rw [hlen] at hr
        exact evalsToInTime_step hs hr
  let T : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + h1.time + h2.time + outputPoly h1 + outputPoly h2
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun xs => by
      have hi : initList tm (List.map (Equiv.refl Bool).invFun xs) =
          ⟨some .dup, (none, M₁.initialState, M₂.initialState),
            mkAddStk xs [] [] (fun _ => []) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | io => simp [tm, mkAddStk]; exact List.map_id _
        | _ => rfl
      have hh : haltList tm (List.map (Equiv.refl Bool).invFun
            (List.replicate ((f xs).length + (g xs).length) true)) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkAddStk (List.replicate ((f xs).length + (g xs).length) true) [] []
              (fun _ => []) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | io => simp [tm, mkAddStk]; exact List.map_id _
        | _ => rfl
      unfold TM2OutputsInTime; simp only [Option.map_some, id_eq]; rw [hi, hh]
      have hp1 : EvalsToInTime tm.step
          ⟨some .dup, (none, M₁.initialState, M₂.initialState),
            mkAddStk xs [] [] (fun _ => []) (fun _ => [])⟩
          (some ⟨some .load1, (none, M₁.initialState, M₂.initialState),
            mkAddStk [] xs.reverse xs.reverse (fun _ => []) (fun _ => [])⟩)
          (xs.length + 1) := by simpa using hdup xs []
      have hp2 : EvalsToInTime tm.step
          ⟨some .load1, (none, M₁.initialState, M₂.initialState),
            mkAddStk [] xs.reverse xs.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some .load2, (none, M₁.initialState, M₂.initialState),
            mkAddStk [] [] xs.reverse (initList M₁ (xs.map h1.inputAlphabet.invFun)).stk (fun _ => [])⟩)
          (xs.length + 1) := by
        have hnil : (initList M₁ ([].map h1.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hload1 xs.reverse xs.reverse []
        rw [hnil, List.reverse_reverse, List.append_nil, List.length_reverse] at h
        exact h
      have hp3 : EvalsToInTime tm.step
          ⟨some .load2, (none, M₁.initialState, M₂.initialState),
            mkAddStk [] [] xs.reverse (initList M₁ (xs.map h1.inputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkAddStk [] [] [] (initList M₁ (xs.map h1.inputAlphabet.invFun)).stk
              (initList M₂ (xs.map h2.inputAlphabet.invFun)).stk⟩)
          (xs.length + 1) := by
        have hnil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hload2 xs.reverse [] (initList M₁ (xs.map h1.inputAlphabet.invFun)).stk
        rw [hnil, List.reverse_reverse, List.append_nil, List.length_reverse] at h
        exact h
      have hp4_raw := h1.outputsFun xs
      have hp4 : EvalsToInTime tm.step
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkAddStk [] [] [] (initList M₁ (xs.map h1.inputAlphabet.invFun)).stk
              (initList M₂ (xs.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .drain1, (none, M₁.initialState, M₂.initialState),
            mkAddStk [] [] [] (haltList M₁ ((f xs).map h1.outputAlphabet.invFun)).stk
              (initList M₂ (xs.map h2.inputAlphabet.invFun)).stk⟩)
          (h1.time.eval xs.length) :=
        ⟨⟨hp4_raw.steps, iterate_embedAddL tm.m (fun _ => rfl) _ hp4_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .drain1, (none, M₁.initialState, M₂.initialState),
            mkAddStk [] [] [] (haltList M₁ ((f xs).map h1.outputAlphabet.invFun)).stk
              (initList M₂ (xs.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkAddStk (List.replicate (f xs).length true) [] [] (fun _ => [])
              (initList M₂ (xs.map h2.inputAlphabet.invFun)).stk⟩)
          ((f xs).length + 1) := by simpa using hdrain1 (f xs) 0 _
      have hp6_raw := h2.outputsFun xs
      have hp6 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkAddStk (List.replicate (f xs).length true) [] [] (fun _ => [])
              (initList M₂ (xs.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .drain2, (none, M₁.initialState, M₂.initialState),
            mkAddStk (List.replicate (f xs).length true) [] [] (fun _ => [])
              (haltList M₂ ((g xs).map h2.outputAlphabet.invFun)).stk⟩)
          (h2.time.eval xs.length) :=
        ⟨⟨hp6_raw.steps, iterate_embedAddR tm.m (fun _ => rfl) _ hp6_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp6_raw.evals_in_steps⟩, hp6_raw.steps_le_m⟩
      have hp7 : EvalsToInTime tm.step
          ⟨some .drain2, (none, M₁.initialState, M₂.initialState),
            mkAddStk (List.replicate (f xs).length true) [] [] (fun _ => [])
              (haltList M₂ ((g xs).map h2.outputAlphabet.invFun)).stk⟩
          (some ⟨none, (none, M₁.initialState, M₂.initialState),
            mkAddStk (List.replicate ((f xs).length + (g xs).length) true) [] []
              (fun _ => []) (fun _ => [])⟩)
          ((g xs).length + 1) := by
        simpa [Nat.add_comm] using hdrain2 (g xs) (f xs).length
      have hchain := ((((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5).trans _ _ _ _ _ _ hp6).trans _ _ _ _ _ _ hp7)
      refine evalsToInTime_mono hchain ?_
      have hf1 : (f xs).length ≤ (outputPoly h1).eval xs.length := output_length_le_outputPoly h1 xs
      have hg1 : (g xs).length ≤ (outputPoly h2).eval xs.length := output_length_le_outputPoly h2 xs
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega }⟩

private lemma rawPolyTime_unaryPoly (p : Polynomial ℕ) :
    Nonempty (TM2ComputableInPolyTime id id (unaryPoly p)) := by
  induction p using Polynomial.induction_on' with
  | add f g ihf ihg =>
      have h := rawPolyTime_addUnary ihf ihg
      have heq : (fun x : List Bool => List.replicate ((unaryPoly f x).length + (unaryPoly g x).length) true) =
          unaryPoly (f + g) := by
        funext x; simp [unaryPoly, Polynomial.eval_add]
      rwa [heq] at h
  | monomial n c =>
      induction n with
      | zero =>
          have h := rawPolyTime_constUnary c
          have heq : (fun _ : List Bool => List.replicate c true) = unaryPoly (Polynomial.monomial 0 c) := by
            funext x; simp [unaryPoly]
          rwa [heq] at h
      | succ n ihn =>
          have h := rawPolyTime_mulByLen ihn
          have heq : (fun x : List Bool => List.replicate (x.length * (unaryPoly (Polynomial.monomial n c) x).length) true) =
              unaryPoly (Polynomial.monomial (n + 1) c) := by
            funext x
            simp only [unaryPoly, List.length_replicate, Polynomial.eval_monomial, pow_succ]
            congr 1; ring
          rwa [heq] at h

end UnaryPoly

section ProdSnd

private inductive PSndStack (K : Type)
  | io | aRev | rev
  | sub : K → PSndStack K
  deriving DecidableEq

private inductive PSndLabel (Λ : Type)
  | parseA | toRev | toSub | fromSub | toIO | restoreA
  | sub : Λ → PSndLabel Λ

private def PSndΓ (M : FinTM2) : PSndStack M.K → Type
  | .sub k => M.Γ k
  | _ => Bool

private def mkPSndStk {M : FinTM2} (io aRev rev : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : PSndStack M.K, List (PSndΓ M k)
  | .io => io | .aRev => aRev | .rev => rev | .sub k => S k

private lemma updPSnd_io {M : FinTM2} (io io' aRev rev : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mkPSndStk io aRev rev S) .io io' = mkPSndStk io' aRev rev S := by
  funext k; cases k <;> (simp [mkPSndStk, Function.update]; rfl)

private lemma updPSnd_aRev {M : FinTM2} (io aRev aRev' rev : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mkPSndStk io aRev rev S) .aRev aRev' = mkPSndStk io aRev' rev S := by
  funext k; cases k <;> (simp [mkPSndStk, Function.update]; rfl)

private lemma updPSnd_rev {M : FinTM2} (io aRev rev rev' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mkPSndStk io aRev rev S) .rev rev' = mkPSndStk io aRev rev' S := by
  funext k; cases k <;> (simp [mkPSndStk, Function.update]; rfl)

private lemma updPSnd_sub {M : FinTM2} (io aRev rev : List Bool) (S : ∀ k, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    Function.update (mkPSndStk io aRev rev S) (.sub k) l =
      mkPSndStk io aRev rev (Function.update S k l) := by
  funext x; cases x with
  | sub k' =>
      by_cases h : k' = k
      · subst h; simp [mkPSndStk, Function.update]; rfl
      · simp [mkPSndStk, Function.update, h]; rfl
  | _ => simp [mkPSndStk, Function.update]; rfl

private def embedPSnd {M : FinTM2} :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (PSndΓ M) (PSndLabel M.Λ) (Option Bool × M.σ)
  | .push k f q => .push (.sub k) (fun s => f s.2) (embedPSnd q)
  | .peek k f q => .peek (.sub k) (fun s o => (s.1, f s.2 o)) (embedPSnd q)
  | .pop k f q => .pop (.sub k) (fun s o => (s.1, f s.2 o)) (embedPSnd q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedPSnd q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedPSnd q₁) (embedPSnd q₂)
  | .goto f => .goto (fun s => .sub (f s.2))
  | .halt => .goto (fun _ => .fromSub)

private lemma stepAux_embedPSnd {M : FinTM2} (q : TM2.Stmt M.Γ M.Λ M.σ) (vo : Option Bool)
    (v : M.σ) (io aRev rev : List Bool) (S : ∀ k, List (M.Γ k)) :
    let res := TM2.stepAux q v S
    TM2.stepAux (embedPSnd q) (vo, v) (mkPSndStk io aRev rev S) =
      ⟨some (res.l.elim .fromSub .sub), (vo, res.var), mkPSndStk io aRev rev res.stk⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [embedPSnd, TM2.stepAux, mkPSndStk]; erw [updPSnd_sub]
      exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih => simp only [embedPSnd, TM2.stepAux, mkPSndStk]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
      simp only [embedPSnd, TM2.stepAux, mkPSndStk]; erw [updPSnd_sub]
      exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih => simp only [embedPSnd, TM2.stepAux]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedPSnd, TM2.stepAux]; cases f v
      · exact ih₂ v S
      · exact ih₁ v S
  | goto f => simp [embedPSnd, TM2.stepAux]
  | halt => simp [embedPSnd, TM2.stepAux]

private lemma iterate_embedPSnd {M : FinTM2}
    (m_host : PSndLabel M.Λ → TM2.Stmt (PSndΓ M) (PSndLabel M.Λ) (Option Bool × M.σ))
    (hm : ∀ l : M.Λ, m_host (.sub l) = embedPSnd (M.m l)) (aRev : List Bool) :
    ∀ (steps : ℕ) (l : M.Λ) (v v' : M.σ) (S S' : ∀ k, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v', S'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.sub l), (none, v), mkPSndStk [] aRev [] S⟩) =
        some ⟨some .fromSub, (none, v'), mkPSndStk [] aRev [] S'⟩ := by
  intro steps; induction steps with
  | zero => intro l v v' S S' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v v' S S' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v, S⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.sub l), (none, v), mkPSndStk [] aRev [] S⟩) = _
      have hM : M.step ⟨some l, v, S⟩ = some (TM2.stepAux (M.m l) v S) := rfl
      have hH : TM2.step m_host ⟨some (.sub l), (none, v), mkPSndStk [] aRev [] S⟩ =
          some (TM2.stepAux (embedPSnd (M.m l)) (none, v) (mkPSndStk [] aRev [] S)) := by
        simp [TM2.step, hm]
      rw [hM] at h; rw [hH, stepAux_embedPSnd]
      rcases hr : TM2.stepAux (M.m l) v S with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hn : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hn, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v' rs S' h

private lemma isPolyTime_prod_snd {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {g : β → γ} (hg : IsPolyTime g) :
    IsPolyTime (fun p : α × β => (p.1, g p.2)) := by
  obtain ⟨hM⟩ := hg
  let M := hM.tm
  let : Fintype M.K := M.kFin
  let : Fintype M.Λ := M.ΛFin
  let : Fintype M.σ := M.σFin
  let : Fintype (PSndStack M.K) :=
    Fintype.ofEquiv (Fin 3 ⊕ M.K)
      { toFun := fun
          | .inl 0 => .io | .inl 1 => .aRev | .inl 2 => .rev | .inr k => .sub k
        invFun := fun
          | .io => .inl 0 | .aRev => .inl 1 | .rev => .inl 2 | .sub k => .inr k
        left_inv := fun x => by
          rcases x with i | k
          · fin_cases i <;> rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let : Fintype (PSndLabel M.Λ) :=
    Fintype.ofEquiv (Fin 6 ⊕ M.Λ)
      { toFun := fun
          | .inl 0 => .parseA | .inl 1 => .toRev | .inl 2 => .toSub
          | .inl 3 => .fromSub | .inl 4 => .toIO | .inl 5 => .restoreA | .inr l => .sub l
        invFun := fun
          | .parseA => .inl 0 | .toRev => .inl 1 | .toSub => .inl 2
          | .fromSub => .inl 3 | .toIO => .inl 4 | .restoreA => .inl 5 | .sub l => .inr l
        left_inv := fun x => by
          rcases x with i | l
          · fin_cases i <;> rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := PSndStack M.K
      k₀ := .io
      k₁ := .io
      Γ := PSndΓ M
      Λ := PSndLabel M.Λ
      main := .parseA
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := (inferInstance : Fintype Bool)
      m := fun
        | .parseA =>
            .pop .io (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop .io (fun s o => (o, s.2))
                  (.push .aRev (fun _ => true)
                    (.push .aRev (fun s => s.1.getD false)
                      (.load (fun s => (none, s.2)) (.goto fun _ => .parseA)))))
                (.push .aRev (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .toRev))))
        | .toRev =>
            .pop .io (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .rev (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .toRev)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .toSub)))
        | .toSub =>
            .pop .rev (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.sub M.k₀) (fun s => hM.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .toSub)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .sub M.main)))
        | .sub l => embedPSnd (M.m l)
        | .fromSub =>
            .pop (.sub M.k₁) (fun s o => (o.map hM.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .rev (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .fromSub)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .toIO)))
        | .toIO =>
            .pop .rev (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .io (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .toIO)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .restoreA)))
        | .restoreA =>
            .pop .aRev (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .io (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .restoreA)))
                (.load (fun s => (none, s.2)) .halt)) }
  have hparseA : ∀ (s rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .parseA, (none, M.initialState), mkPSndStk (delimit s ++ rest) acc [] (fun _ => [])⟩
        (some ⟨some .toRev, (none, M.initialState), mkPSndStk rest ((delimit s).reverse ++ acc) [] (fun _ => [])⟩)
        (s.length + 1) := by
    intro s; induction s with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some .parseA, (none, M.initialState),
              mkPSndStk (delimit [] ++ rest) acc [] (fun _ => [])⟩ =
            some ⟨some .toRev, (none, M.initialState),
              mkPSndStk rest ((delimit []).reverse ++ acc) [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .parseA) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ, delimit]
          simp only [List.cons_append, List.nil_append, List.head?_cons, List.tail_cons,
            List.reverse_singleton]
          change some (TM2.Cfg.mk (some (PSndLabel.toRev : PSndLabel M.Λ)) (none, M.initialState) _) = _
          congr 1; congr 1; erw [updPSnd_io, updPSnd_aRev]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons c s ih =>
        intro rest acc
        have hs : tm.step ⟨some .parseA, (none, M.initialState),
              mkPSndStk (delimit (c :: s) ++ rest) acc [] (fun _ => [])⟩ =
            some ⟨some .parseA, (none, M.initialState),
              mkPSndStk (delimit s ++ rest) (c :: true :: acc) [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .parseA) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ, delimit]
          simp only [List.cons_append, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
          erw [updPSnd_io]; dsimp only [mkPSndStk]
          simp only [List.head?_cons, List.tail_cons, Option.getD_some]
          congr 1; congr 1; erw [updPSnd_io, updPSnd_aRev, updPSnd_aRev]; rfl
        have hr := ih rest (c :: true :: acc)
        have hrev : (delimit s).reverse ++ c :: true :: acc = (delimit (c :: s)).reverse ++ acc := by
          simp [delimit]
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have htoRev : ∀ (xs aRev acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .toRev, (none, M.initialState), mkPSndStk xs aRev acc (fun _ => [])⟩
        (some ⟨some .toSub, (none, M.initialState), mkPSndStk [] aRev (xs.reverse ++ acc) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro aRev acc
        have hs : tm.step ⟨some .toRev, (none, M.initialState), mkPSndStk [] aRev acc (fun _ => [])⟩ =
            some ⟨some .toSub, (none, M.initialState), mkPSndStk [] aRev acc (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .toRev) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updPSnd_io]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro aRev acc
        have hs : tm.step ⟨some .toRev, (none, M.initialState), mkPSndStk (b :: xs) aRev acc (fun _ => [])⟩ =
            some ⟨some .toRev, (none, M.initialState), mkPSndStk xs aRev (b :: acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .toRev) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updPSnd_io, updPSnd_rev]; rfl
        have hr := ih aRev (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have htoSub : ∀ (xs aRev acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .toSub, (none, M.initialState),
          mkPSndStk [] aRev xs (initList M (acc.map hM.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.sub M.main), (none, M.initialState),
          mkPSndStk [] aRev [] (initList M ((xs.reverse ++ acc).map hM.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro aRev acc
        have hs : tm.step ⟨some .toSub, (none, M.initialState),
              mkPSndStk [] aRev [] (initList M (acc.map hM.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.sub M.main), (none, M.initialState),
              mkPSndStk [] aRev [] (initList M (acc.map hM.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .toSub) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updPSnd_rev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro aRev acc
        have hs : tm.step ⟨some .toSub, (none, M.initialState),
              mkPSndStk [] aRev (b :: xs) (initList M (acc.map hM.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .toSub, (none, M.initialState),
              mkPSndStk [] aRev xs (initList M ((b :: acc).map hM.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .toSub) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updPSnd_rev, updPSnd_sub]; dsimp only [mkPSndStk]; congr 1; funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih aRev (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have hfromSub : ∀ (ys aRev acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .fromSub, (none, M.initialState),
          mkPSndStk [] aRev acc (haltList M (ys.map hM.outputAlphabet.invFun)).stk⟩
        (some ⟨some .toIO, (none, M.initialState),
          mkPSndStk [] aRev (ys.reverse ++ acc) (fun _ => [])⟩)
        (ys.length + 1) := by
    intro ys; induction ys with
    | nil =>
        intro aRev acc
        have hs : tm.step ⟨some .fromSub, (none, M.initialState),
              mkPSndStk [] aRev acc (haltList M ([].map hM.outputAlphabet.invFun)).stk⟩ =
            some ⟨some .toIO, (none, M.initialState), mkPSndStk [] aRev acc (fun _ => [])⟩ := by
          have hhd : (haltList M ([].map hM.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m .fromSub) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ]; rw [hhd]
          simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updPSnd_sub]; congr 1; funext j
          by_cases hj : j = M.k₁
          · subst hj; simp
          · simp [haltList, hj]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b ys ih =>
        intro aRev acc
        have hs : tm.step ⟨some .fromSub, (none, M.initialState),
              mkPSndStk [] aRev acc (haltList M ((b :: ys).map hM.outputAlphabet.invFun)).stk⟩ =
            some ⟨some .fromSub, (none, M.initialState),
              mkPSndStk [] aRev (b :: acc) (haltList M (ys.map hM.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M ((b :: ys).map hM.outputAlphabet.invFun)).stk M.k₁ =
              hM.outputAlphabet.invFun b :: ys.map hM.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m .fromSub) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ]; rw [hhd]
          simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
            Option.getD_some]
          congr 1; congr 1; erw [updPSnd_sub, updPSnd_rev]; dsimp only [mkPSndStk]; congr 1
          · exact congrArg (· :: acc) (hM.outputAlphabet.right_inv b)
          · funext j; by_cases hj : j = M.k₁
            · subst hj; simp [haltList]
            · simp [haltList, hj]
        have hr := ih aRev (b :: acc)
        have hrev : ys.reverse ++ b :: acc = (b :: ys).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have htoIO : ∀ (xs aRev acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .toIO, (none, M.initialState), mkPSndStk acc aRev xs (fun _ => [])⟩
        (some ⟨some .restoreA, (none, M.initialState), mkPSndStk (xs.reverse ++ acc) aRev [] (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro aRev acc
        have hs : tm.step ⟨some .toIO, (none, M.initialState), mkPSndStk acc aRev [] (fun _ => [])⟩ =
            some ⟨some .restoreA, (none, M.initialState), mkPSndStk acc aRev [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .toIO) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updPSnd_rev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro aRev acc
        have hs : tm.step ⟨some .toIO, (none, M.initialState), mkPSndStk acc aRev (b :: xs) (fun _ => [])⟩ =
            some ⟨some .toIO, (none, M.initialState), mkPSndStk (b :: acc) aRev xs (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .toIO) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updPSnd_rev, updPSnd_io]; rfl
        have hr := ih aRev (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have hrestoreA : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .restoreA, (none, M.initialState), mkPSndStk acc xs [] (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkPSndStk (xs.reverse ++ acc) [] [] (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hs : tm.step ⟨some .restoreA, (none, M.initialState), mkPSndStk acc [] [] (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkPSndStk acc [] [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .restoreA) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updPSnd_aRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hs : tm.step ⟨some .restoreA, (none, M.initialState), mkPSndStk acc (b :: xs) [] (fun _ => [])⟩ =
            some ⟨some .restoreA, (none, M.initialState), mkPSndStk (b :: acc) xs [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .restoreA) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPSndStk, PSndΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updPSnd_aRev, updPSnd_io]; rfl
        have hr := ih (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  let T : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 6 + hM.time + Polynomial.C 2 * outputPoly hM
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun p => by
      let sa := bitEncode p.1
      let sb := bitEncode p.2
      let sy := bitEncode (g p.2)
      have henc_in : bitEncode p = delimit sa ++ sb := rfl
      have henc_out : bitEncode (p.1, g p.2) = delimit sa ++ sy := rfl
      have hi : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some .parseA, (none, M.initialState),
            mkPSndStk (delimit sa ++ sb) [] [] (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | io => simp [tm, mkPSndStk, henc_in]; exact List.map_id (delimit sa ++ sb)
        | _ => rfl
      have hh : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (p.1, g p.2))) =
          ⟨none, (none, M.initialState),
            mkPSndStk (delimit sa ++ sy) [] [] (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | io => simp [tm, mkPSndStk, henc_out]; exact List.map_id (delimit sa ++ sy)
        | _ => rfl
      unfold TM2OutputsInTime; simp only [Option.map_some]
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (p.1, g p.2)))))
        (T.eval (bitEncode p).length)
      rw [hi, hh]
      have hp1 : EvalsToInTime tm.step
          ⟨some .parseA, (none, M.initialState), mkPSndStk (delimit sa ++ sb) [] [] (fun _ => [])⟩
          (some ⟨some .toRev, (none, M.initialState), mkPSndStk sb (delimit sa).reverse [] (fun _ => [])⟩)
          (sa.length + 1) := by simpa using hparseA sa sb []
      have hp2 : EvalsToInTime tm.step
          ⟨some .toRev, (none, M.initialState), mkPSndStk sb (delimit sa).reverse [] (fun _ => [])⟩
          (some ⟨some .toSub, (none, M.initialState), mkPSndStk [] (delimit sa).reverse sb.reverse (fun _ => [])⟩)
          (sb.length + 1) := by simpa using htoRev sb (delimit sa).reverse []
      have hp3 : EvalsToInTime tm.step
          ⟨some .toSub, (none, M.initialState), mkPSndStk [] (delimit sa).reverse sb.reverse (fun _ => [])⟩
          (some ⟨some (.sub M.main), (none, M.initialState),
            mkPSndStk [] (delimit sa).reverse [] (initList M (sb.map hM.inputAlphabet.invFun)).stk⟩)
          (sb.length + 1) := by
        have hnil : (initList M ([].map hM.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := htoSub sb.reverse (delimit sa).reverse []
        rw [hnil, List.reverse_reverse, List.append_nil, List.length_reverse] at h
        exact h
      have hp4_raw := hM.outputsFun p.2
      have hp4 : EvalsToInTime tm.step
          ⟨some (.sub M.main), (none, M.initialState),
            mkPSndStk [] (delimit sa).reverse [] (initList M (sb.map hM.inputAlphabet.invFun)).stk⟩
          (some ⟨some .fromSub, (none, M.initialState),
            mkPSndStk [] (delimit sa).reverse [] (haltList M (sy.map hM.outputAlphabet.invFun)).stk⟩)
          (hM.time.eval sb.length) :=
        ⟨⟨hp4_raw.steps, iterate_embedPSnd tm.m (fun _ => rfl) (delimit sa).reverse hp4_raw.steps
          M.main M.initialState M.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .fromSub, (none, M.initialState),
            mkPSndStk [] (delimit sa).reverse [] (haltList M (sy.map hM.outputAlphabet.invFun)).stk⟩
          (some ⟨some .toIO, (none, M.initialState),
            mkPSndStk [] (delimit sa).reverse sy.reverse (fun _ => [])⟩)
          (sy.length + 1) := by simpa using hfromSub sy (delimit sa).reverse []
      have hp6 : EvalsToInTime tm.step
          ⟨some .toIO, (none, M.initialState), mkPSndStk [] (delimit sa).reverse sy.reverse (fun _ => [])⟩
          (some ⟨some .restoreA, (none, M.initialState), mkPSndStk sy (delimit sa).reverse [] (fun _ => [])⟩)
          (sy.length + 1) := by simpa using htoIO sy.reverse (delimit sa).reverse []
      have hp7 : EvalsToInTime tm.step
          ⟨some .restoreA, (none, M.initialState), mkPSndStk sy (delimit sa).reverse [] (fun _ => [])⟩
          (some ⟨none, (none, M.initialState), mkPSndStk (delimit sa ++ sy) [] [] (fun _ => [])⟩)
          ((delimit sa).length + 1) := by simpa using hrestoreA (delimit sa).reverse sy
      have hchain := ((((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5).trans _ _ _ _ _ _ hp6).trans _ _ _ _ _ _ hp7)
      refine evalsToInTime_mono hchain ?_
      have hlen_in : (bitEncode p).length = 2 * sa.length + 1 + sb.length := by
        rw [henc_in, List.length_append, length_delimit]
      have hMtime_le : hM.time.eval sb.length ≤ hM.time.eval (bitEncode p).length :=
        poly_eval_mono hM.time (by omega)
      have hsylen_le : sy.length ≤ (outputPoly hM).eval (bitEncode p).length := by
        have h1 := output_length_le_outputPoly hM p.2
        have h2 := poly_eval_mono (outputPoly hM) (show sb.length ≤ (bitEncode p).length by omega)
        exact le_trans h1 h2
      simp only [T, length_delimit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega }⟩

end ProdSnd

section SmallGadgets

private lemma isPolyTime_andBool : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Bool × Bool
      initialState := (false, false)
      m := fun _ =>
        .pop () (fun s _ => s)
          (.pop () (fun s o => (o.getD false, s.2))
            (.pop () (fun s _ => s)
              (.pop () (fun s o => (s.1, o.getD false))
                (.push () (fun s => s.1 && s.2)
                  (.load (fun _ => (false, false)) .halt))))) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun p =>
      { steps := 1
        evals_in_steps := by
          rcases p with ⟨a, b⟩
          cases a <;> cases b <;> rfl
        steps_le_m := by simp } }⟩

private inductive TakeStack
  | io | cnt | rev
  deriving DecidableEq

private inductive TakeLabel
  | skipMask | takeOut | drainIO | toIO

private def mkTakeStk (io cnt rev : List Bool) : ∀ _ : TakeStack, List Bool
  | .io => io | .cnt => cnt | .rev => rev

private lemma updTake_io (io io' cnt rev : List Bool) :
    Function.update (mkTakeStk io cnt rev) .io io' = mkTakeStk io' cnt rev := by
  funext k; cases k <;> rfl

private lemma updTake_cnt (io cnt cnt' rev : List Bool) :
    Function.update (mkTakeStk io cnt rev) .cnt cnt' = mkTakeStk io cnt' rev := by
  funext k; cases k <;> rfl

private lemma updTake_rev (io cnt rev rev' : List Bool) :
    Function.update (mkTakeStk io cnt rev) .rev rev' = mkTakeStk io cnt rev' := by
  funext k; cases k <;> rfl

private lemma isPolyTime_takeLen :
    IsPolyTime (fun p : List Bool × List Bool => p.2.take p.1.length) := by
  let : Fintype TakeStack :=
    Fintype.ofEquiv (Fin 3)
      { toFun := fun | 0 => .io | 1 => .cnt | 2 => .rev
        invFun := fun | .io => 0 | .cnt => 1 | .rev => 2
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun k => by cases k <;> rfl }
  let : Fintype TakeLabel :=
    Fintype.ofEquiv (Fin 4)
      { toFun := fun | 0 => .skipMask | 1 => .takeOut | 2 => .drainIO | 3 => .toIO
        invFun := fun | .skipMask => 0 | .takeOut => 1 | .drainIO => 2 | .toIO => 3
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun l => by cases l <;> rfl }
  let tm : FinTM2 :=
    { K := TakeStack
      k₀ := .io
      k₁ := .io
      Γ := fun _ => Bool
      Λ := TakeLabel
      main := .skipMask
      σ := Option Bool × Option Bool
      initialState := (none, none)
      m := fun
        | .skipMask =>
            .pop .io (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop .io (fun s _ => s)
                  (.pop .io (fun s _ => s)
                    (.pop .io (fun s _ => s)
                      (.pop .io (fun s _ => s)
                        (.pop .io (fun s _ => s)
                          (.push .cnt (fun _ => false)
                            (.load (fun _ => (none, none)) (.goto fun _ => .skipMask))))))))
                (.load (fun _ => (none, none)) (.goto fun _ => .takeOut)))
        | .takeOut =>
            .pop .cnt (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.pop .io (fun s o => (o, s.2))
                  (.branch (fun s => s.1.isSome)
                    (.pop .io (fun s o => (s.1, o))
                      (.pop .io (fun s _ => s)
                        (.push .rev (fun _ => true)
                          (.push .rev (fun s => s.2.getD false)
                            (.push .rev (fun _ => false)
                              (.load (fun _ => (none, none)) (.goto fun _ => .takeOut)))))))
                    (.load (fun _ => (none, none)) (.goto fun _ => .takeOut))))
                (.load (fun _ => (none, none)) (.goto fun _ => .drainIO)))
        | .drainIO =>
            .pop .io (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun _ => (none, none)) (.goto fun _ => .drainIO))
                (.load (fun _ => (none, none)) (.goto fun _ => .toIO)))
        | .toIO =>
            .pop .rev (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .io (fun s => s.1.getD false)
                  (.load (fun _ => (none, none)) (.goto fun _ => .toIO)))
                (.load (fun _ => (none, none)) .halt)) }
  have hskip : ∀ (mask rest : List Bool) (k : ℕ),
      EvalsToInTime tm.step
        ⟨some .skipMask, (none, none), mkTakeStk (delimit (bitEncode mask) ++ rest) (List.replicate k false) []⟩
        (some ⟨some .takeOut, (none, none), mkTakeStk rest (List.replicate (mask.length + k) false) []⟩)
        (mask.length + 1) := by
    intro mask; induction mask with
    | nil =>
        intro rest k
        have hs : tm.step ⟨some .skipMask, (none, none),
              mkTakeStk (delimit (bitEncode ([] : List Bool)) ++ rest) (List.replicate k false) []⟩ =
            some ⟨some .takeOut, (none, none), mkTakeStk rest (List.replicate k false) []⟩ := by
          rw [delimit_bitEncode_nil]
          change some (TM2.stepAux (tm.m .skipMask) _ _) = _
          dsimp only [tm, TM2.stepAux, mkTakeStk]
          simp only [List.cons_append, List.nil_append, List.head?_cons, List.tail_cons]
          change some (TM2.Cfg.mk (some TakeLabel.takeOut) (none, none) _) = _
          congr 1; congr 1; exact updTake_io _ _ _ _
        simp only [List.length_nil, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b mask ih =>
        intro rest k
        have hs : tm.step ⟨some .skipMask, (none, none),
              mkTakeStk (delimit (bitEncode (b :: mask)) ++ rest) (List.replicate k false) []⟩ =
            some ⟨some .skipMask, (none, none),
              mkTakeStk (delimit (bitEncode mask) ++ rest) (List.replicate (k + 1) false) []⟩ := by
          rw [delimit_bitEncode_cons]
          change some (TM2.stepAux (tm.m .skipMask) _ _) = _
          dsimp only [tm, TM2.stepAux, mkTakeStk]
          simp only [List.cons_append, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
          erw [updTake_io]; dsimp only [mkTakeStk]
          simp only [List.tail_cons]
          erw [updTake_io]; dsimp only [mkTakeStk]
          simp only [List.tail_cons]
          erw [updTake_io]; dsimp only [mkTakeStk]
          simp only [List.tail_cons]
          erw [updTake_io]; dsimp only [mkTakeStk]
          simp only [List.tail_cons]
          erw [updTake_io]; dsimp only [mkTakeStk]
          congr 1; congr 1; erw [updTake_io, updTake_cnt]; dsimp only [mkTakeStk]
          simp only [List.tail_cons]
          rfl
        have hr := ih rest (k + 1)
        have hlen : mask.length + (k + 1) = (b :: mask).length + k := by simp; omega
        rw [hlen] at hr
        exact evalsToInTime_step hs hr
  have htake : ∀ (m : ℕ) (out acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .takeOut, (none, none), mkTakeStk (bitEncode out) (List.replicate m false) acc⟩
        (some ⟨some .drainIO, (none, none),
          mkTakeStk (bitEncode (out.drop m)) [] ((bitEncode (out.take m)).reverse ++ acc)⟩)
        (m + 1) := by
    intro m; induction m with
    | zero =>
        intro out acc
        have hs : tm.step ⟨some .takeOut, (none, none),
              mkTakeStk (bitEncode out) [] acc⟩ =
            some ⟨some .drainIO, (none, none),
              mkTakeStk (bitEncode out) [] acc⟩ := by
          change some (TM2.stepAux (tm.m .takeOut) _ _) = _
          dsimp only [tm, TM2.stepAux, mkTakeStk]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; exact updTake_cnt _ _ _ _
        simp only [List.replicate_zero, List.drop_zero, List.take_zero, bitEncode_list_nil,
          List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ m ih =>
        intro out acc
        cases out with
        | nil =>
            have hs : tm.step ⟨some .takeOut, (none, none),
                  mkTakeStk [] (List.replicate (m + 1) false) acc⟩ =
                some ⟨some .takeOut, (none, none),
                  mkTakeStk [] (List.replicate m false) acc⟩ := by
              change some (TM2.stepAux (tm.m .takeOut) _ _) = _
              dsimp only [tm, TM2.stepAux, mkTakeStk]
              simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
                cond_true]
              erw [updTake_cnt]; dsimp only [mkTakeStk]
              simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
              congr 1; congr 1; exact updTake_io _ _ _ _
            have hr := ih [] acc
            simp only [List.drop_nil, List.take_nil] at hr ⊢
            rw [← bitEncode_list_nil] at hs ⊢
            exact evalsToInTime_step hs hr
        | cons c out' =>
            have hs : tm.step ⟨some .takeOut, (none, none),
                  mkTakeStk (bitEncode (c :: out')) (List.replicate (m + 1) false) acc⟩ =
                some ⟨some .takeOut, (none, none),
                  mkTakeStk (bitEncode out') (List.replicate m false) (false :: c :: true :: acc)⟩ := by
              rw [bitEncode_list_cons]
              change some (TM2.stepAux (tm.m .takeOut) _ _) = _
              dsimp only [tm, TM2.stepAux, mkTakeStk]
              simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
                cond_true]
              erw [updTake_cnt]; dsimp only [mkTakeStk]
              simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
              erw [updTake_io]; dsimp only [mkTakeStk]
              simp only [List.head?_cons, List.tail_cons]
              erw [updTake_io]; dsimp only [mkTakeStk]
              simp only [List.tail_cons, Option.getD_some]
              congr 1; congr 1; erw [updTake_io, updTake_rev, updTake_rev, updTake_rev]; rfl
            have hr := ih out' (false :: c :: true :: acc)
            have hrev : (bitEncode (out'.take m)).reverse ++ false :: c :: true :: acc =
                (bitEncode ((c :: out').take (m + 1))).reverse ++ acc := by
              simp [List.take_succ_cons, bitEncode_list_cons]
            rw [hrev] at hr
            rw [List.drop_succ_cons]
            exact evalsToInTime_step hs hr
  have hdrain : ∀ (xs rev : List Bool),
      EvalsToInTime tm.step
        ⟨some .drainIO, (none, none), mkTakeStk xs [] rev⟩
        (some ⟨some .toIO, (none, none), mkTakeStk [] [] rev⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro rev
        have hs : tm.step ⟨some .drainIO, (none, none), mkTakeStk [] [] rev⟩ =
            some ⟨some .toIO, (none, none), mkTakeStk [] [] rev⟩ := by
          change some (TM2.stepAux (tm.m .drainIO) _ _) = _
          dsimp only [tm, TM2.stepAux, mkTakeStk]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; exact updTake_io _ _ _ _
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro rev
        have hs : tm.step ⟨some .drainIO, (none, none), mkTakeStk (b :: xs) [] rev⟩ =
            some ⟨some .drainIO, (none, none), mkTakeStk xs [] rev⟩ := by
          change some (TM2.stepAux (tm.m .drainIO) _ _) = _
          dsimp only [tm, TM2.stepAux, mkTakeStk]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1; congr 1; exact updTake_io _ _ _ _
        exact evalsToInTime_step hs (ih rev)
  have htoIO : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .toIO, (none, none), mkTakeStk acc [] xs⟩
        (some ⟨none, (none, none), mkTakeStk (xs.reverse ++ acc) [] []⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hs : tm.step ⟨some .toIO, (none, none), mkTakeStk acc [] []⟩ =
            some ⟨none, (none, none), mkTakeStk acc [] []⟩ := by
          change some (TM2.stepAux (tm.m .toIO) _ _) = _
          dsimp only [tm, TM2.stepAux, mkTakeStk]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; exact updTake_rev _ _ _ _
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hs : tm.step ⟨some .toIO, (none, none), mkTakeStk acc [] (b :: xs)⟩ =
            some ⟨some .toIO, (none, none), mkTakeStk (b :: acc) [] xs⟩ := by
          change some (TM2.stepAux (tm.m .toIO) _ _) = _
          dsimp only [tm, TM2.stepAux, mkTakeStk]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updTake_rev, updTake_io]; rfl
        have hr := ih (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun := fun p => by
      have hi : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some .skipMask, (none, none), mkTakeStk (delimit (bitEncode p.1) ++ bitEncode p.2) [] []⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | io => simp [tm, mkTakeStk]; rfl
        | _ => rfl
      have hh : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (p.2.take p.1.length))) =
          ⟨none, (none, none), mkTakeStk (bitEncode (p.2.take p.1.length)) [] []⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | io => simp [tm, mkTakeStk]
        | _ => rfl
      unfold TM2OutputsInTime; simp only [Option.map_some]
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode (p.2.take p.1.length)))))
        ((Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode p).length)
      rw [hi, hh]
      have hp1 : EvalsToInTime tm.step
          ⟨some .skipMask, (none, none), mkTakeStk (delimit (bitEncode p.1) ++ bitEncode p.2) [] []⟩
          (some ⟨some .takeOut, (none, none),
            mkTakeStk (bitEncode p.2) (List.replicate p.1.length false) []⟩)
          (p.1.length + 1) := by simpa using hskip p.1 (bitEncode p.2) 0
      have hp2 : EvalsToInTime tm.step
          ⟨some .takeOut, (none, none),
            mkTakeStk (bitEncode p.2) (List.replicate p.1.length false) []⟩
          (some ⟨some .drainIO, (none, none),
            mkTakeStk (bitEncode (p.2.drop p.1.length)) [] (bitEncode (p.2.take p.1.length)).reverse⟩)
          (p.1.length + 1) := by simpa using htake p.1.length p.2 []
      have hp3 := hdrain (bitEncode (p.2.drop p.1.length)) (bitEncode (p.2.take p.1.length)).reverse
      have hp4 : EvalsToInTime tm.step
          ⟨some .toIO, (none, none), mkTakeStk [] [] (bitEncode (p.2.take p.1.length)).reverse⟩
          (some ⟨none, (none, none), mkTakeStk (bitEncode (p.2.take p.1.length)) [] []⟩)
          ((bitEncode (p.2.take p.1.length)).length + 1) := by
        simpa using htoIO (bitEncode (p.2.take p.1.length)).reverse []
      have hchain := (((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans _ _ _ _ _ _ hp4)
      refine evalsToInTime_mono hchain ?_
      have hlen_in : (bitEncode p).length = 6 * p.1.length + 1 + 3 * p.2.length := by
        change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
        rw [List.length_append, length_delimit, bitEncode_list_length, bitEncode_list_length]; omega
      have hd_le : (bitEncode (p.2.drop p.1.length)).length ≤ 3 * p.2.length := by
        rw [bitEncode_list_length, List.length_drop]; omega
      have ht_le : (bitEncode (p.2.take p.1.length)).length ≤ 3 * p.2.length := by
        rw [bitEncode_list_length, List.length_take]; omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega }⟩

end SmallGadgets

section PrepR

private inductive PrepRStack
  | io | yRev | yFwd | xRev | rRev
  deriving DecidableEq

private inductive PrepRLabel
  | decY | revY | undel | takeR | drainIO | pushR | encX | failIO | failX

private def mkPRStk (io yRev yFwd xRev rRev : List Bool) : ∀ _ : PrepRStack, List Bool
  | .io => io | .yRev => yRev | .yFwd => yFwd | .xRev => xRev | .rRev => rRev

private lemma updPR_io (io io' yr yf xr rr : List Bool) :
    Function.update (mkPRStk io yr yf xr rr) .io io' = mkPRStk io' yr yf xr rr := by
  funext k; cases k <;> rfl

private lemma updPR_yr (io yr yr' yf xr rr : List Bool) :
    Function.update (mkPRStk io yr yf xr rr) .yRev yr' = mkPRStk io yr' yf xr rr := by
  funext k; cases k <;> rfl

private lemma updPR_yf (io yr yf yf' xr rr : List Bool) :
    Function.update (mkPRStk io yr yf xr rr) .yFwd yf' = mkPRStk io yr yf' xr rr := by
  funext k; cases k <;> rfl

private lemma updPR_xr (io yr yf xr xr' rr : List Bool) :
    Function.update (mkPRStk io yr yf xr rr) .xRev xr' = mkPRStk io yr yf xr' rr := by
  funext k; cases k <;> rfl

private lemma updPR_rr (io yr yf xr rr rr' : List Bool) :
    Function.update (mkPRStk io yr yf xr rr) .rRev rr' = mkPRStk io yr yf xr rr' := by
  funext k; cases k <;> rfl

private lemma isPolyTime_prepR :
    IsPolyTime (fun p : List Bool × List Bool =>
      match undelimit p.1 with
      | none => (false, ([], []))
      | some (x, pad) => (true, (x, p.2.take pad.length))) := by
  let : Fintype PrepRStack :=
    Fintype.ofEquiv (Fin 5)
      { toFun := fun | 0 => .io | 1 => .yRev | 2 => .yFwd | 3 => .xRev | 4 => .rRev
        invFun := fun | .io => 0 | .yRev => 1 | .yFwd => 2 | .xRev => 3 | .rRev => 4
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun k => by cases k <;> rfl }
  let : Fintype PrepRLabel :=
    Fintype.ofEquiv (Fin 9)
      { toFun := fun
          | 0 => .decY | 1 => .revY | 2 => .undel | 3 => .takeR | 4 => .drainIO
          | 5 => .pushR | 6 => .encX | 7 => .failIO | 8 => .failX
        invFun := fun
          | .decY => 0 | .revY => 1 | .undel => 2 | .takeR => 3 | .drainIO => 4
          | .pushR => 5 | .encX => 6 | .failIO => 7 | .failX => 8
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun l => by cases l <;> rfl }
  let tm : FinTM2 :=
    { K := PrepRStack
      k₀ := .io
      k₁ := .io
      Γ := fun _ => Bool
      Λ := PrepRLabel
      main := .decY
      σ := Option Bool × Option Bool
      initialState := (none, none)
      m := fun
        | .decY =>
            .pop .io (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop .io (fun s _ => s)
                  (.pop .io (fun s _ => s)
                    (.pop .io (fun s o => (s.1, o))
                      (.pop .io (fun s _ => s)
                        (.pop .io (fun s _ => s)
                          (.push .yRev (fun s => s.2.getD false)
                            (.load (fun _ => (none, none)) (.goto fun _ => .decY))))))))
                (.load (fun _ => (none, none)) (.goto fun _ => .revY)))
        | .revY =>
            .pop .yRev (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .yFwd (fun s => s.1.getD false)
                  (.load (fun _ => (none, none)) (.goto fun _ => .revY)))
                (.load (fun _ => (none, none)) (.goto fun _ => .undel)))
        | .undel =>
            .pop .yFwd (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop .yFwd (fun s o => (s.1, o))
                  (.branch (fun s => s.2.isSome)
                    (.push .xRev (fun s => s.2.getD false)
                      (.load (fun _ => (none, none)) (.goto fun _ => .undel)))
                    (.load (fun _ => (none, none)) (.goto fun _ => .failIO))))
                (.branch (fun s => s.1 == some false)
                  (.load (fun _ => (none, none)) (.goto fun _ => .takeR))
                  (.load (fun _ => (none, none)) (.goto fun _ => .failIO))))
        | .takeR =>
            .pop .yFwd (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.pop .io (fun s o => (o, s.2))
                  (.branch (fun s => s.1.isSome)
                    (.pop .io (fun s o => (s.1, o))
                      (.pop .io (fun s _ => s)
                        (.push .rRev (fun _ => true)
                          (.push .rRev (fun s => s.2.getD false)
                            (.push .rRev (fun _ => false)
                              (.load (fun _ => (none, none)) (.goto fun _ => .takeR)))))))
                    (.load (fun _ => (none, none)) (.goto fun _ => .takeR))))
                (.load (fun _ => (none, none)) (.goto fun _ => .drainIO)))
        | .drainIO =>
            .pop .io (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun _ => (none, none)) (.goto fun _ => .drainIO))
                (.load (fun _ => (none, none)) (.goto fun _ => .pushR)))
        | .pushR =>
            .pop .rRev (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .io (fun s => s.1.getD false)
                  (.load (fun _ => (none, none)) (.goto fun _ => .pushR)))
                (.push .io (fun _ => false)
                  (.load (fun _ => (none, none)) (.goto fun _ => .encX))))
        | .encX =>
            .pop .xRev (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .io (fun _ => false)
                  (.push .io (fun _ => true)
                    (.push .io (fun s => s.1.getD false)
                      (.push .io (fun _ => true)
                        (.push .io (fun _ => true)
                          (.push .io (fun _ => true)
                            (.load (fun _ => (none, none)) (.goto fun _ => .encX))))))))
                (.push .io (fun _ => false)
                  (.push .io (fun _ => true)
                    (.push .io (fun _ => true)
                      (.load (fun _ => (none, none)) .halt)))))
        | .failIO =>
            .pop .io (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun _ => (none, none)) (.goto fun _ => .failIO))
                (.load (fun _ => (none, none)) (.goto fun _ => .failX)))
        | .failX =>
            .pop .xRev (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun _ => (none, none)) (.goto fun _ => .failX))
                (.push .io (fun _ => false)
                  (.push .io (fun _ => false)
                    (.push .io (fun _ => false)
                      (.push .io (fun _ => true)
                        (.load (fun _ => (none, none)) .halt)))))) }
  have hdecY : ∀ (ys rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .decY, (none, none), mkPRStk (delimit (bitEncode ys) ++ rest) acc [] [] []⟩
        (some ⟨some .revY, (none, none), mkPRStk rest (ys.reverse ++ acc) [] [] []⟩)
        (ys.length + 1) := by
    intro ys; induction ys with
    | nil =>
        intro rest acc
        have hs : tm.step ⟨some .decY, (none, none),
              mkPRStk (delimit (bitEncode ([] : List Bool)) ++ rest) acc [] [] []⟩ =
            some ⟨some .revY, (none, none), mkPRStk rest acc [] [] []⟩ := by
          rw [delimit_bitEncode_nil]
          change some (TM2.stepAux (tm.m .decY) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.cons_append, List.nil_append, List.head?_cons, List.tail_cons]
          change some (TM2.Cfg.mk (some PrepRLabel.revY) (none, none) _) = _
          congr 1; congr 1; exact updPR_io _ _ _ _ _ _
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b ys ih =>
        intro rest acc
        have hs : tm.step ⟨some .decY, (none, none),
              mkPRStk (delimit (bitEncode (b :: ys)) ++ rest) acc [] [] []⟩ =
            some ⟨some .decY, (none, none),
              mkPRStk (delimit (bitEncode ys) ++ rest) (b :: acc) [] [] []⟩ := by
          rw [delimit_bitEncode_cons]
          change some (TM2.stepAux (tm.m .decY) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.cons_append, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
          erw [updPR_io]; dsimp only [mkPRStk]; simp only [List.tail_cons]
          erw [updPR_io]; dsimp only [mkPRStk]; simp only [List.tail_cons]
          erw [updPR_io]; dsimp only [mkPRStk]; simp only [List.head?_cons, List.tail_cons]
          erw [updPR_io]; dsimp only [mkPRStk]; simp only [List.tail_cons]
          erw [updPR_io]; dsimp only [mkPRStk]
          simp only [Option.getD_some]
          congr 1; congr 1; erw [updPR_io, updPR_yr]; rfl
        have hr := ih rest (b :: acc)
        have hrev : ys.reverse ++ b :: acc = (b :: ys).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have hrevY : ∀ (ys io acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .revY, (none, none), mkPRStk io ys acc [] []⟩
        (some ⟨some .undel, (none, none), mkPRStk io [] (ys.reverse ++ acc) [] []⟩)
        (ys.length + 1) := by
    intro ys; induction ys with
    | nil =>
        intro io acc
        have hs : tm.step ⟨some .revY, (none, none), mkPRStk io [] acc [] []⟩ =
            some ⟨some .undel, (none, none), mkPRStk io [] acc [] []⟩ := by
          change some (TM2.stepAux (tm.m .revY) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; exact updPR_yr _ _ _ _ _ _
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b ys ih =>
        intro io acc
        have hs : tm.step ⟨some .revY, (none, none), mkPRStk io (b :: ys) acc [] []⟩ =
            some ⟨some .revY, (none, none), mkPRStk io ys (b :: acc) [] []⟩ := by
          change some (TM2.stepAux (tm.m .revY) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updPR_yr, updPR_yf]; rfl
        have hr := ih io (b :: acc)
        have hrev : ys.reverse ++ b :: acc = (b :: ys).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have hfailX : ∀ (xs : List Bool),
      EvalsToInTime tm.step
        ⟨some .failX, (none, none), mkPRStk [] [] [] xs []⟩
        (some ⟨none, (none, none), mkPRStk (bitEncode (false, (([] : List Bool), ([] : List Bool)))) [] [] [] []⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        have hs : tm.step ⟨some .failX, (none, none), mkPRStk [] [] [] [] []⟩ =
            some ⟨none, (none, none), mkPRStk (bitEncode (false, (([] : List Bool), ([] : List Bool)))) [] [] [] []⟩ := by
          change some (TM2.stepAux (tm.m .failX) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updPR_xr, updPR_io, updPR_io, updPR_io, updPR_io]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        have hs : tm.step ⟨some .failX, (none, none), mkPRStk [] [] [] (b :: xs) []⟩ =
            some ⟨some .failX, (none, none), mkPRStk [] [] [] xs []⟩ := by
          change some (TM2.stepAux (tm.m .failX) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1; congr 1; exact updPR_xr _ _ _ _ _ _
        exact evalsToInTime_step hs ih
  have hfailIO : ∀ (io xs : List Bool),
      EvalsToInTime tm.step
        ⟨some .failIO, (none, none), mkPRStk io [] [] xs []⟩
        (some ⟨none, (none, none), mkPRStk (bitEncode (false, (([] : List Bool), ([] : List Bool)))) [] [] [] []⟩)
        (io.length + xs.length + 2) := by
    intro io
    have hio : ∀ (xs : List Bool),
        EvalsToInTime tm.step
          ⟨some .failIO, (none, none), mkPRStk io [] [] xs []⟩
          (some ⟨some .failX, (none, none), mkPRStk [] [] [] xs []⟩)
          (io.length + 1) := by
      induction io with
      | nil =>
          intro xs
          have hs : tm.step ⟨some .failIO, (none, none), mkPRStk [] [] [] xs []⟩ =
              some ⟨some .failX, (none, none), mkPRStk [] [] [] xs []⟩ := by
            change some (TM2.stepAux (tm.m .failIO) _ _) = _
            dsimp only [tm, TM2.stepAux, mkPRStk]
            simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
            congr 1; congr 1; exact updPR_io _ _ _ _ _ _
          exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
      | cons b io ih =>
          intro xs
          have hs : tm.step ⟨some .failIO, (none, none), mkPRStk (b :: io) [] [] xs []⟩ =
              some ⟨some .failIO, (none, none), mkPRStk io [] [] xs []⟩ := by
            change some (TM2.stepAux (tm.m .failIO) _ _) = _
            dsimp only [tm, TM2.stepAux, mkPRStk]
            simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
            congr 1; congr 1; exact updPR_io _ _ _ _ _ _
          exact evalsToInTime_step hs (ih xs)
    intro xs
    refine evalsToInTime_mono ((hio xs).trans _ _ _ _ _ _ (hfailX xs)) ?_; omega
  have hundel_some : ∀ (n : ℕ) (z io acc x pad : List Bool),
      z.length ≤ n → undelimit z = some (x, pad) →
      EvalsToInTime tm.step
        ⟨some .undel, (none, none), mkPRStk io [] z acc []⟩
        (some ⟨some .takeR, (none, none), mkPRStk io [] pad (x.reverse ++ acc) []⟩)
        (z.length + 1) := by
    intro n; induction n with
    | zero =>
        intro z io acc x pad hz h
        cases z with
        | nil => simp [undelimit] at h
        | cons _ _ => simp at hz
    | succ n ih =>
        intro z io acc x pad hz h
        cases z with
        | nil => simp [undelimit] at h
        | cons b1 rest =>
            cases b1 with
            | false =>
                simp [undelimit] at h; rcases h with ⟨rfl, rfl⟩
                have hs : tm.step ⟨some .undel, (none, none), mkPRStk io [] (false :: rest) acc []⟩ =
                    some ⟨some .takeR, (none, none), mkPRStk io [] rest acc []⟩ := by
                  change some (TM2.stepAux (tm.m .undel) _ _) = _
                  dsimp only [tm, TM2.stepAux, mkPRStk]
                  simp only [List.head?_cons, List.tail_cons]
                  change some (TM2.Cfg.mk (some PrepRLabel.takeR) (none, none) _) = _
                  congr 1; congr 1; exact updPR_yf _ _ _ _ _ _
                refine evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) ?_
                simp
            | true =>
                cases rest with
                | nil => simp [undelimit] at h
                | cons b2 rest2 =>
                    cases h' : undelimit rest2 with
                    | none => simp [undelimit, h'] at h
                    | some pair =>
                        rcases pair with ⟨x', pad'⟩
                        simp only [undelimit, h', Option.map_some, Option.some.injEq,
                          Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        have hs : tm.step ⟨some .undel, (none, none),
                              mkPRStk io [] (true :: b2 :: rest2) acc []⟩ =
                            some ⟨some .undel, (none, none), mkPRStk io [] rest2 (b2 :: acc) []⟩ := by
                          change some (TM2.stepAux (tm.m .undel) _ _) = _
                          dsimp only [tm, TM2.stepAux, mkPRStk]
                          simp only [List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
                          erw [updPR_yf]; dsimp only [mkPRStk]
                          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
                            Option.getD_some]
                          congr 1; congr 1; erw [updPR_yf, updPR_xr]; rfl
                        have hr := ih rest2 io (b2 :: acc) x' pad' (by simp at hz; omega) h'
                        have hrev : x'.reverse ++ b2 :: acc = (b2 :: x').reverse ++ acc := by simp
                        rw [hrev] at hr
                        refine evalsToInTime_mono (evalsToInTime_step hs hr) ?_
                        simp
  have hundel_none : ∀ (n : ℕ) (z io acc : List Bool),
      z.length ≤ n → undelimit z = none →
      EvalsToInTime tm.step
        ⟨some .undel, (none, none), mkPRStk io [] z acc []⟩
        (some ⟨none, (none, none), mkPRStk (bitEncode (false, (([] : List Bool), ([] : List Bool)))) [] [] [] []⟩)
        (z.length + io.length + acc.length + 3) := by
    intro n; induction n with
    | zero =>
        intro z io acc hz h
        cases z with
        | nil =>
            have hs : tm.step ⟨some .undel, (none, none), mkPRStk io [] [] acc []⟩ =
                some ⟨some .failIO, (none, none), mkPRStk io [] [] acc []⟩ := by
              change some (TM2.stepAux (tm.m .undel) _ _) = _
              dsimp only [tm, TM2.stepAux, mkPRStk]
              simp only [List.head?_nil, List.tail_nil]
              change some (TM2.Cfg.mk (some PrepRLabel.failIO) (none, none) _) = _
              congr 1; congr 1; exact updPR_yf _ _ _ _ _ _
            refine evalsToInTime_mono (evalsToInTime_step hs (hfailIO io acc)) ?_; simp
        | cons _ _ => simp at hz
    | succ n ih =>
        intro z io acc hz h
        cases z with
        | nil =>
            have hs : tm.step ⟨some .undel, (none, none), mkPRStk io [] [] acc []⟩ =
                some ⟨some .failIO, (none, none), mkPRStk io [] [] acc []⟩ := by
              change some (TM2.stepAux (tm.m .undel) _ _) = _
              dsimp only [tm, TM2.stepAux, mkPRStk]
              simp only [List.head?_nil, List.tail_nil]
              change some (TM2.Cfg.mk (some PrepRLabel.failIO) (none, none) _) = _
              congr 1; congr 1; exact updPR_yf _ _ _ _ _ _
            refine evalsToInTime_mono (evalsToInTime_step hs (hfailIO io acc)) ?_; simp
        | cons b1 rest =>
            cases b1 with
            | false => simp [undelimit] at h
            | true =>
                cases rest with
                | nil =>
                    have hs : tm.step ⟨some .undel, (none, none), mkPRStk io [] [true] acc []⟩ =
                        some ⟨some .failIO, (none, none), mkPRStk io [] [] acc []⟩ := by
                      change some (TM2.stepAux (tm.m .undel) _ _) = _
                      dsimp only [tm, TM2.stepAux, mkPRStk]
                      simp only [List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
                      erw [updPR_yf]; dsimp only [mkPRStk]
                      simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
                      congr 1; congr 1; exact updPR_yf _ _ _ _ _ _
                    refine evalsToInTime_mono (evalsToInTime_step hs (hfailIO io acc)) ?_; simp
                | cons b2 rest2 =>
                    simp only [undelimit, Option.map_eq_none_iff] at h
                    have hs : tm.step ⟨some .undel, (none, none),
                          mkPRStk io [] (true :: b2 :: rest2) acc []⟩ =
                        some ⟨some .undel, (none, none), mkPRStk io [] rest2 (b2 :: acc) []⟩ := by
                      change some (TM2.stepAux (tm.m .undel) _ _) = _
                      dsimp only [tm, TM2.stepAux, mkPRStk]
                      simp only [List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
                      erw [updPR_yf]; dsimp only [mkPRStk]
                      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
                        Option.getD_some]
                      congr 1; congr 1; erw [updPR_yf, updPR_xr]; rfl
                    have hr := ih rest2 io (b2 :: acc) (by simp at hz; omega) h
                    refine evalsToInTime_mono (evalsToInTime_step hs hr) ?_; simp; omega
  have htakeR : ∀ (pad r xr acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .takeR, (none, none), mkPRStk (bitEncode r) [] pad xr acc⟩
        (some ⟨some .drainIO, (none, none),
          mkPRStk (bitEncode (r.drop pad.length)) [] [] xr ((bitEncode (r.take pad.length)).reverse ++ acc)⟩)
        (pad.length + 1) := by
    intro pad; induction pad with
    | nil =>
        intro r xr acc
        have hs : tm.step ⟨some .takeR, (none, none), mkPRStk (bitEncode r) [] [] xr acc⟩ =
            some ⟨some .drainIO, (none, none), mkPRStk (bitEncode r) [] [] xr acc⟩ := by
          change some (TM2.stepAux (tm.m .takeR) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; exact updPR_yf _ _ _ _ _ _
        simp only [List.length_nil, List.drop_zero, List.take_zero, bitEncode_list_nil,
          List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b pad' ih =>
        intro r xr acc
        cases r with
        | nil =>
            have hs : tm.step ⟨some .takeR, (none, none), mkPRStk [] [] (true :: pad') xr acc⟩ =
                some ⟨some .takeR, (none, none), mkPRStk [] [] pad' xr acc⟩ := by
              change some (TM2.stepAux (tm.m .takeR) _ _) = _
              dsimp only [tm, TM2.stepAux, mkPRStk]
              simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
              erw [updPR_yf]; dsimp only [mkPRStk]
              simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
              congr 1; congr 1; exact updPR_io _ _ _ _ _ _
            have hs' : tm.step ⟨some .takeR, (none, none), mkPRStk [] [] (false :: pad') xr acc⟩ =
                some ⟨some .takeR, (none, none), mkPRStk [] [] pad' xr acc⟩ := by
              change some (TM2.stepAux (tm.m .takeR) _ _) = _
              dsimp only [tm, TM2.stepAux, mkPRStk]
              simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
              erw [updPR_yf]; dsimp only [mkPRStk]
              simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
              congr 1; congr 1; exact updPR_io _ _ _ _ _ _
            have hr := ih [] xr acc
            simp only [List.length_cons, List.drop_nil, List.take_nil, bitEncode_list_nil,
              List.reverse_nil, List.nil_append] at hr ⊢
            cases b
            · exact evalsToInTime_step hs' hr
            · exact evalsToInTime_step hs hr
        | cons c r' =>
            have hs : ∀ b : Bool, tm.step
                  ⟨some .takeR, (none, none), mkPRStk (bitEncode (c :: r')) [] (b :: pad') xr acc⟩ =
                some ⟨some .takeR, (none, none),
                  mkPRStk (bitEncode r') [] pad' xr (false :: c :: true :: acc)⟩ := by
              intro b
              rw [bitEncode_list_cons]
              change some (TM2.stepAux (tm.m .takeR) _ _) = _
              dsimp only [tm, TM2.stepAux, mkPRStk]
              simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
              erw [updPR_yf]; dsimp only [mkPRStk]
              simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
              erw [updPR_io]; dsimp only [mkPRStk]
              simp only [List.head?_cons, List.tail_cons]
              erw [updPR_io]; dsimp only [mkPRStk]
              simp only [List.tail_cons, Option.getD_some]
              congr 1; congr 1; erw [updPR_io, updPR_rr, updPR_rr, updPR_rr]; rfl
            have hr := ih r' xr (false :: c :: true :: acc)
            have hrev : (bitEncode (r'.take pad'.length)).reverse ++ false :: c :: true :: acc =
                (bitEncode ((c :: r').take pad'.length.succ)).reverse ++ acc := by
              simp [List.take_succ_cons, bitEncode_list_cons]
            rw [hrev] at hr
            simp only [List.length_cons, List.drop_succ_cons]
            exact evalsToInTime_step (hs b) hr
  have hdrainIO : ∀ (xs xr rr : List Bool),
      EvalsToInTime tm.step
        ⟨some .drainIO, (none, none), mkPRStk xs [] [] xr rr⟩
        (some ⟨some .pushR, (none, none), mkPRStk [] [] [] xr rr⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro xr rr
        have hs : tm.step ⟨some .drainIO, (none, none), mkPRStk [] [] [] xr rr⟩ =
            some ⟨some .pushR, (none, none), mkPRStk [] [] [] xr rr⟩ := by
          change some (TM2.stepAux (tm.m .drainIO) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; exact updPR_io _ _ _ _ _ _
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro xr rr
        have hs : tm.step ⟨some .drainIO, (none, none), mkPRStk (b :: xs) [] [] xr rr⟩ =
            some ⟨some .drainIO, (none, none), mkPRStk xs [] [] xr rr⟩ := by
          change some (TM2.stepAux (tm.m .drainIO) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1; congr 1; exact updPR_io _ _ _ _ _ _
        exact evalsToInTime_step hs (ih xr rr)
  have hpushR : ∀ (rr xr acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .pushR, (none, none), mkPRStk acc [] [] xr rr⟩
        (some ⟨some .encX, (none, none), mkPRStk (false :: (rr.reverse ++ acc)) [] [] xr []⟩)
        (rr.length + 1) := by
    intro rr; induction rr with
    | nil =>
        intro xr acc
        have hs : tm.step ⟨some .pushR, (none, none), mkPRStk acc [] [] xr []⟩ =
            some ⟨some .encX, (none, none), mkPRStk (false :: acc) [] [] xr []⟩ := by
          change some (TM2.stepAux (tm.m .pushR) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updPR_rr, updPR_io]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b rr ih =>
        intro xr acc
        have hs : tm.step ⟨some .pushR, (none, none), mkPRStk acc [] [] xr (b :: rr)⟩ =
            some ⟨some .pushR, (none, none), mkPRStk (b :: acc) [] [] xr rr⟩ := by
          change some (TM2.stepAux (tm.m .pushR) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [updPR_rr, updPR_io]; rfl
        have hr := ih xr (b :: acc)
        have hrev : rr.reverse ++ b :: acc = (b :: rr).reverse ++ acc := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  have hencX : ∀ (xs suffix r' : List Bool),
      EvalsToInTime tm.step
        ⟨some .encX, (none, none),
          mkPRStk (delimit (bitEncode suffix) ++ bitEncode r') [] [] xs []⟩
        (some ⟨none, (none, none),
          mkPRStk (bitEncode (true, (xs.reverse ++ suffix, r'))) [] [] [] []⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro suffix r'
        have hs : tm.step ⟨some .encX, (none, none),
              mkPRStk (delimit (bitEncode suffix) ++ bitEncode r') [] [] [] []⟩ =
            some ⟨none, (none, none),
              mkPRStk (bitEncode (true, (suffix, r'))) [] [] [] []⟩ := by
          change some (TM2.stepAux (tm.m .encX) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updPR_xr, updPR_io, updPR_io, updPR_io]; rfl
        rw [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro suffix r'
        have hs : tm.step ⟨some .encX, (none, none),
              mkPRStk (delimit (bitEncode suffix) ++ bitEncode r') [] [] (b :: xs) []⟩ =
            some ⟨some .encX, (none, none),
              mkPRStk (delimit (bitEncode (b :: suffix)) ++ bitEncode r') [] [] xs []⟩ := by
          change some (TM2.stepAux (tm.m .encX) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPRStk]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1
          erw [updPR_xr, updPR_io, updPR_io, updPR_io, updPR_io, updPR_io, updPR_io]
          rw [delimit_bitEncode_cons]; rfl
        have hr := ih (b :: suffix) r'
        have hrev : xs.reverse ++ b :: suffix = (b :: xs).reverse ++ suffix := by simp
        rw [hrev] at hr
        exact evalsToInTime_step hs hr
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 10
    outputsFun := fun p => by
      rcases p with ⟨y, r⟩
      have hlen_in : (bitEncode (y, r)).length = 6 * y.length + 1 + 3 * r.length := by
        change (delimit (bitEncode y) ++ bitEncode r).length = _
        rw [List.length_append, length_delimit, bitEncode_list_length, bitEncode_list_length]; omega
      have hi : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (y, r))) =
          ⟨some .decY, (none, none), mkPRStk (delimit (bitEncode y) ++ bitEncode r) [] [] [] []⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | io => simp [tm, mkPRStk]; rfl
        | _ => rfl
      have hh : ∀ (out : Bool × List Bool × List Bool),
          haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode out)) =
          ⟨none, (none, none), mkPRStk (bitEncode out) [] [] [] []⟩ := by
        intro out; unfold haltList; congr 1; funext k; cases k with
        | io => simp [tm, mkPRStk]
        | _ => rfl
      unfold TM2OutputsInTime; simp only [Option.map_some]
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (y, r))))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode _))))
        ((Polynomial.C 3 * Polynomial.X + Polynomial.C 10).eval (bitEncode (y, r)).length)
      rw [hi, hh]
      have hp1 : EvalsToInTime tm.step
          ⟨some .decY, (none, none), mkPRStk (delimit (bitEncode y) ++ bitEncode r) [] [] [] []⟩
          (some ⟨some .revY, (none, none), mkPRStk (bitEncode r) y.reverse [] [] []⟩)
          (y.length + 1) := by
        have h := hdecY y (bitEncode r) []; rw [List.append_nil] at h; exact h
      have hp2 : EvalsToInTime tm.step
          ⟨some .revY, (none, none), mkPRStk (bitEncode r) y.reverse [] [] []⟩
          (some ⟨some .undel, (none, none), mkPRStk (bitEncode r) [] y [] []⟩)
          (y.length + 1) := by
        have h := hrevY y.reverse (bitEncode r) []
        rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h; exact h
      cases hu : undelimit y with
      | none =>
          have hp3 := hundel_none y.length y (bitEncode r) [] le_rfl hu
          have hchain := (hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3
          refine evalsToInTime_mono hchain ?_
          rw [bitEncode_list_length] at *
          simp only [List.length_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega
      | some pair =>
          rcases pair with ⟨x, pad⟩
          have hp3 : EvalsToInTime tm.step
              ⟨some .undel, (none, none), mkPRStk (bitEncode r) [] y [] []⟩
              (some ⟨some .takeR, (none, none), mkPRStk (bitEncode r) [] pad x.reverse []⟩)
              (y.length + 1) := by
            have h := hundel_some y.length y (bitEncode r) [] x pad le_rfl hu
            rw [List.append_nil] at h; exact h
          have hp4 : EvalsToInTime tm.step
              ⟨some .takeR, (none, none), mkPRStk (bitEncode r) [] pad x.reverse []⟩
              (some ⟨some .drainIO, (none, none),
                mkPRStk (bitEncode (r.drop pad.length)) [] [] x.reverse (bitEncode (r.take pad.length)).reverse⟩)
              (pad.length + 1) := by
            have h := htakeR pad r x.reverse []; rw [List.append_nil] at h; exact h
          have hp5 := hdrainIO (bitEncode (r.drop pad.length)) x.reverse (bitEncode (r.take pad.length)).reverse
          have hp6 : EvalsToInTime tm.step
              ⟨some .pushR, (none, none), mkPRStk [] [] [] x.reverse (bitEncode (r.take pad.length)).reverse⟩
              (some ⟨some .encX, (none, none),
                mkPRStk (delimit (bitEncode ([] : List Bool)) ++ bitEncode (r.take pad.length)) [] [] x.reverse []⟩)
              ((bitEncode (r.take pad.length)).length + 1) := by
            have h := hpushR (bitEncode (r.take pad.length)).reverse x.reverse []
            rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h
            rw [delimit_bitEncode_nil, List.singleton_append]; exact h
          have hp7 : EvalsToInTime tm.step
              ⟨some .encX, (none, none),
                mkPRStk (delimit (bitEncode ([] : List Bool)) ++ bitEncode (r.take pad.length)) [] [] x.reverse []⟩
              (some ⟨none, (none, none),
                mkPRStk (bitEncode (true, (x, r.take pad.length))) [] [] [] []⟩)
              (x.length + 1) := by
            have h := hencX x.reverse [] (r.take pad.length)
            rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h; exact h
          have hchain := ((((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
            _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5).trans _ _ _ _ _ _ hp6).trans _ _ _ _ _ _ hp7)
          have hxpad_le : x.length + pad.length ≤ y.length := by
            have hle : ∀ (n : ℕ) (y1 x1 pad1 : List Bool),
                y1.length ≤ n → undelimit y1 = some (x1, pad1) → x1.length + pad1.length ≤ y1.length := by
              intro n; induction n with
              | zero =>
                  intro y1 x1 pad1 hz h
                  cases y1 with
                  | nil => simp [undelimit] at h
                  | cons _ _ => simp at hz
              | succ n ih =>
                  intro y1 x1 pad1 hz h
                  cases y1 with
                  | nil => simp [undelimit] at h
                  | cons b1 rest =>
                      cases b1 with
                      | false => simp [undelimit] at h; rcases h with ⟨rfl, rfl⟩; simp
                      | true =>
                          cases rest with
                          | nil => simp [undelimit] at h
                          | cons b2 rest2 =>
                              simp only [undelimit, Option.map_eq_some_iff] at h
                              rcases h with ⟨⟨x2, pad2⟩, h', heq⟩
                              injection heq with hx hp
                              subst hx; subst hp
                              have := ih rest2 x2 pad2 (by simp at hz; omega) h'
                              simp; omega
            exact hle y.length y x pad le_rfl hu
          refine evalsToInTime_mono hchain ?_
          have hd_le : (bitEncode (r.drop pad.length)).length ≤ 3 * r.length := by
            rw [bitEncode_list_length, List.length_drop]; omega
          have ht_le : (bitEncode (r.take pad.length)).length ≤ 3 * r.length := by
            rw [bitEncode_list_length, List.length_take]; omega
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega }⟩

end PrepR

section PrepG

private inductive PGStack (K : Type)
  | io | uCopy | pSave
  | sub : K → PGStack K
  deriving DecidableEq

private inductive PGLabel (Λ : Type)
  | parseU | emitU | emitP | emitMask
  | sub : Λ → PGLabel Λ

private def PGΓ (M : FinTM2) : PGStack M.K → Type
  | .sub k => M.Γ k
  | _ => Bool

private def mkPGStk {M : FinTM2} (io uCopy pSave : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : PGStack M.K, List (PGΓ M k)
  | .io => io | .uCopy => uCopy | .pSave => pSave | .sub k => S k

private lemma updPG_io {M : FinTM2} (io io' uc ps : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mkPGStk io uc ps S) .io io' = mkPGStk io' uc ps S := by
  funext k; cases k <;> (simp [mkPGStk, Function.update]; rfl)

private lemma updPG_uc {M : FinTM2} (io uc uc' ps : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mkPGStk io uc ps S) .uCopy uc' = mkPGStk io uc' ps S := by
  funext k; cases k <;> (simp [mkPGStk, Function.update]; rfl)

private lemma updPG_ps {M : FinTM2} (io uc ps ps' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (mkPGStk io uc ps S) .pSave ps' = mkPGStk io uc ps' S := by
  funext k; cases k <;> (simp [mkPGStk, Function.update]; rfl)

private lemma updPG_sub {M : FinTM2} (io uc ps : List Bool) (S : ∀ k, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    Function.update (mkPGStk io uc ps S) (.sub k) l =
      mkPGStk io uc ps (Function.update S k l) := by
  funext x; cases x with
  | sub k' =>
      by_cases h : k' = k
      · subst h; simp [mkPGStk, Function.update]; rfl
      · simp [mkPGStk, Function.update, h]; rfl
  | _ => simp [mkPGStk, Function.update]; rfl

private def embedPG {M : FinTM2} :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (PGΓ M) (PGLabel M.Λ) (Option Bool × M.σ)
  | .push k f q => .push (.sub k) (fun s => f s.2) (embedPG q)
  | .peek k f q => .peek (.sub k) (fun s o => (s.1, f s.2 o)) (embedPG q)
  | .pop k f q => .pop (.sub k) (fun s o => (s.1, f s.2 o)) (embedPG q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedPG q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedPG q₁) (embedPG q₂)
  | .goto f => .goto (fun s => .sub (f s.2))
  | .halt => .goto (fun _ => .emitU)

private lemma stepAux_embedPG {M : FinTM2} (q : TM2.Stmt M.Γ M.Λ M.σ) (vo : Option Bool)
    (v : M.σ) (io uc ps : List Bool) (S : ∀ k, List (M.Γ k)) :
    let res := TM2.stepAux q v S
    TM2.stepAux (embedPG q) (vo, v) (mkPGStk io uc ps S) =
      ⟨some (res.l.elim .emitU .sub), (vo, res.var), mkPGStk io uc ps res.stk⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [embedPG, TM2.stepAux, mkPGStk]; erw [updPG_sub]
      exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih => simp only [embedPG, TM2.stepAux, mkPGStk]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
      simp only [embedPG, TM2.stepAux, mkPGStk]; erw [updPG_sub]
      exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih => simp only [embedPG, TM2.stepAux]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedPG, TM2.stepAux]; cases f v
      · exact ih₂ v S
      · exact ih₁ v S
  | goto f => simp [embedPG, TM2.stepAux]
  | halt => simp [embedPG, TM2.stepAux]

private lemma iterate_embedPG {M : FinTM2}
    (m_host : PGLabel M.Λ → TM2.Stmt (PGΓ M) (PGLabel M.Λ) (Option Bool × M.σ))
    (hm : ∀ l : M.Λ, m_host (.sub l) = embedPG (M.m l)) (io uc : List Bool) :
    ∀ (steps : ℕ) (l : M.Λ) (v v' : M.σ) (S S' : ∀ k, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v', S'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.sub l), (none, v), mkPGStk io uc [] S⟩) =
        some ⟨some .emitU, (none, v'), mkPGStk io uc [] S'⟩ := by
  intro steps; induction steps with
  | zero => intro l v v' S S' h; simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v v' S S' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v, S⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.sub l), (none, v), mkPGStk io uc [] S⟩) = _
      have hM : M.step ⟨some l, v, S⟩ = some (TM2.stepAux (M.m l) v S) := rfl
      have hH : TM2.step m_host ⟨some (.sub l), (none, v), mkPGStk io uc [] S⟩ =
          some (TM2.stepAux (embedPG (M.m l)) (none, v) (mkPGStk io uc [] S)) := by
        simp [TM2.step, hm]
      rw [hM] at h; rw [hH, stepAux_embedPG]
      rcases hr : TM2.stepAux (M.m l) v S with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero => simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢; rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hn : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hn, iterate_bind_none] at h; nomatch h
      | some l' => exact ih l' rv v' rs S' h

private lemma isPolyTime_prepG (p : Polynomial ℕ) :
    IsPolyTime (fun arg : List Bool × ℕ =>
      (List.replicate (p.eval arg.1.length) false,
        (List.replicate ((Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p).eval arg.1.length) false,
         arg.2))) := by
  obtain ⟨hP⟩ := rawPolyTime_unaryPoly p
  let MP := hP.tm
  let : Fintype MP.K := MP.kFin
  let : Fintype MP.Λ := MP.ΛFin
  let : Fintype MP.σ := MP.σFin
  let : Fintype (PGStack MP.K) :=
    Fintype.ofEquiv (Fin 3 ⊕ MP.K)
      { toFun := fun | .inl 0 => .io | .inl 1 => .uCopy | .inl 2 => .pSave | .inr k => .sub k
        invFun := fun | .io => .inl 0 | .uCopy => .inl 1 | .pSave => .inl 2 | .sub k => .inr k
        left_inv := fun x => by
          rcases x with i | k
          · fin_cases i <;> rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let : Fintype (PGLabel MP.Λ) :=
    Fintype.ofEquiv (Fin 4 ⊕ MP.Λ)
      { toFun := fun
          | .inl 0 => .parseU | .inl 1 => .emitU | .inl 2 => .emitP | .inl 3 => .emitMask
          | .inr l => .sub l
        invFun := fun
          | .parseU => .inl 0 | .emitU => .inl 1 | .emitP => .inl 2 | .emitMask => .inl 3
          | .sub l => .inr l
        left_inv := fun x => by
          rcases x with i | l
          · fin_cases i <;> rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let invP := hP.inputAlphabet.invFun
  let tm : FinTM2 :=
    { K := PGStack MP.K
      k₀ := .io
      k₁ := .io
      Γ := PGΓ MP
      Λ := PGLabel MP.Λ
      main := .parseU
      σ := Option Bool × MP.σ
      initialState := (none, MP.initialState)
      Γk₀Fin := (inferInstance : Fintype Bool)
      m := fun
        | .parseU =>
            .pop .io (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop .io (fun s _ => s)
                  (.pop .io (fun s _ => s)
                    (.pop .io (fun s _ => s)
                      (.pop .io (fun s _ => s)
                        (.pop .io (fun s _ => s)
                          (.push .uCopy (fun _ => false)
                            (.push .uCopy (fun _ => false)
                              (.push (.sub MP.k₀) (fun _ => invP false)
                                (.load (fun s => (none, s.2)) (.goto fun _ => .parseU))))))))))
                (.push .uCopy (fun _ => false)
                  (.push .io (fun _ => false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .sub MP.main)))))
        | .sub l => embedPG (MP.m l)
        | .emitU =>
            .pop .uCopy (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .io (fun _ => false)
                  (.push .io (fun _ => true)
                    (.push .io (fun _ => false)
                      (.push .io (fun _ => true)
                        (.push .io (fun _ => true)
                          (.push .io (fun _ => true)
                            (.load (fun s => (none, s.2)) (.goto fun _ => .emitU))))))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .emitP)))
        | .emitP =>
            .pop (.sub MP.k₁) (fun s o => (o.map (fun _ => true), s.2))
              (.branch (fun s => s.1.isSome)
                (.push .pSave (fun _ => false)
                  (.push .io (fun _ => false)
                    (.push .io (fun _ => true)
                      (.push .io (fun _ => false)
                        (.push .io (fun _ => true)
                          (.push .io (fun _ => true)
                            (.push .io (fun _ => true)
                              (.load (fun s => (none, s.2)) (.goto fun _ => .emitP)))))))))
                (.push .io (fun _ => false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .emitMask))))
        | .emitMask =>
            .pop .pSave (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .io (fun _ => false)
                  (.push .io (fun _ => true)
                    (.push .io (fun _ => false)
                      (.push .io (fun _ => true)
                        (.push .io (fun _ => true)
                          (.push .io (fun _ => true)
                            (.load (fun s => (none, s.2)) (.goto fun _ => .emitMask))))))))
                (.load (fun s => (none, s.2)) .halt)) }
  have hrep_snoc : ∀ (k : ℕ) (a : Bool),
      List.replicate k a ++ [a] = List.replicate (k + 1) a := fun k a => by
    induction k with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  have hparseU : ∀ (u rest : List Bool) (k m : ℕ),
      EvalsToInTime tm.step
        ⟨some .parseU, (none, MP.initialState),
          mkPGStk (delimit (bitEncode u) ++ rest) (List.replicate k false) []
            (initList MP ((List.replicate m false).map invP)).stk⟩
        (some ⟨some (.sub MP.main), (none, MP.initialState),
          mkPGStk (false :: rest) (List.replicate (2 * u.length + 1 + k) false) []
            (initList MP ((List.replicate (u.length + m) false).map invP)).stk⟩)
        (u.length + 1) := by
    intro u; induction u with
    | nil =>
        intro rest k m
        have hs : tm.step ⟨some .parseU, (none, MP.initialState),
              mkPGStk (delimit (bitEncode ([] : List Bool)) ++ rest) (List.replicate k false) []
                (initList MP ((List.replicate m false).map invP)).stk⟩ =
            some ⟨some (.sub MP.main), (none, MP.initialState),
              mkPGStk (false :: rest) (List.replicate (1 + k) false) []
                (initList MP ((List.replicate m false).map invP)).stk⟩ := by
          rw [delimit_bitEncode_nil]
          change some (TM2.stepAux (tm.m .parseU) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPGStk, PGΓ]
          simp only [List.cons_append, List.nil_append, List.head?_cons, List.tail_cons]
          change some (TM2.Cfg.mk (some (PGLabel.sub MP.main)) (none, MP.initialState) _) = _
          congr 1; congr 1; erw [updPG_io, updPG_uc, updPG_io]; dsimp only [mkPGStk]; congr 1
          rw [Nat.add_comm 1 k, List.replicate_succ]
        simp only [List.length_nil, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b u ih =>
        intro rest k m
        have hs : tm.step ⟨some .parseU, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (b :: u)) ++ rest) (List.replicate k false) []
                (initList MP ((List.replicate m false).map invP)).stk⟩ =
            some ⟨some .parseU, (none, MP.initialState),
              mkPGStk (delimit (bitEncode u) ++ rest) (List.replicate (k + 2) false) []
                (initList MP ((List.replicate (m + 1) false).map invP)).stk⟩ := by
          rw [delimit_bitEncode_cons]
          change some (TM2.stepAux (tm.m .parseU) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPGStk, PGΓ]
          simp only [List.cons_append, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
          erw [updPG_io]; dsimp only [mkPGStk]; simp only [List.tail_cons]
          erw [updPG_io]; dsimp only [mkPGStk]; simp only [List.tail_cons]
          erw [updPG_io]; dsimp only [mkPGStk]; simp only [List.tail_cons]
          erw [updPG_io]; dsimp only [mkPGStk]; simp only [List.tail_cons]
          erw [updPG_io]; dsimp only [mkPGStk]
          congr 1; congr 1; erw [updPG_io, updPG_uc, updPG_uc, updPG_sub]; dsimp only [mkPGStk]
          simp only [List.tail_cons]
          congr 1
          funext j; by_cases hj : j = MP.k₀
          · subst hj; simp [initList, List.replicate_succ]
          · simp [initList, hj]
        have hr := ih rest (k + 2) (m + 1)
        have huc : 2 * u.length + 1 + (k + 2) = 2 * (b :: u).length + 1 + k := by simp; omega
        have hm : u.length + (m + 1) = (b :: u).length + m := by simp; omega
        rw [huc, hm] at hr
        exact evalsToInTime_step hs hr
  have hemitU : ∀ (k m : ℕ) (rest : List Bool) (S : ∀ j, List (MP.Γ j)),
      EvalsToInTime tm.step
        ⟨some .emitU, (none, MP.initialState),
          mkPGStk (delimit (bitEncode (List.replicate m false)) ++ rest) (List.replicate k false) [] S⟩
        (some ⟨some .emitP, (none, MP.initialState),
          mkPGStk (delimit (bitEncode (List.replicate (k + m) false)) ++ rest) [] [] S⟩)
        (k + 1) := by
    intro k; induction k with
    | zero =>
        intro m rest S
        have hs : tm.step ⟨some .emitU, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (List.replicate m false)) ++ rest) [] [] S⟩ =
            some ⟨some .emitP, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (List.replicate m false)) ++ rest) [] [] S⟩ := by
          change some (TM2.stepAux (tm.m .emitU) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPGStk, PGΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; exact updPG_uc _ _ _ _ _
        simp only [List.replicate_zero, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro m rest S
        have hs : tm.step ⟨some .emitU, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (List.replicate m false)) ++ rest)
                (List.replicate (k + 1) false) [] S⟩ =
            some ⟨some .emitU, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (List.replicate (m + 1) false)) ++ rest)
                (List.replicate k false) [] S⟩ := by
          change some (TM2.stepAux (tm.m .emitU) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPGStk, PGΓ]
          simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [updPG_uc, updPG_io, updPG_io, updPG_io, updPG_io, updPG_io, updPG_io]
          rw [delimit_bitEncode_cons]; rfl
        have hr := ih (m + 1) rest S
        have hkm : k + (m + 1) = k + 1 + m := by omega
        rw [hkm] at hr
        exact evalsToInTime_step hs hr
  have hemitP : ∀ (ys : List Bool) (m k : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some .emitP, (none, MP.initialState),
          mkPGStk (delimit (bitEncode (List.replicate m false)) ++ rest) [] (List.replicate k false)
            (haltList MP (ys.map hP.outputAlphabet.invFun)).stk⟩
        (some ⟨some .emitMask, (none, MP.initialState),
          mkPGStk (false :: delimit (bitEncode (List.replicate (ys.length + m) false)) ++ rest) []
            (List.replicate (ys.length + k) false) (fun _ => [])⟩)
        (ys.length + 1) := by
    intro ys; induction ys with
    | nil =>
        intro m k rest
        have hs : tm.step ⟨some .emitP, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (List.replicate m false)) ++ rest) [] (List.replicate k false)
                (haltList MP ([].map hP.outputAlphabet.invFun)).stk⟩ =
            some ⟨some .emitMask, (none, MP.initialState),
              mkPGStk (false :: delimit (bitEncode (List.replicate m false)) ++ rest) []
                (List.replicate k false) (fun _ => [])⟩ := by
          have hhd : (haltList MP ([].map hP.outputAlphabet.invFun)).stk MP.k₁ = [] := by simp [haltList]
          change some (TM2.stepAux (tm.m .emitP) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPGStk, PGΓ]; rw [hhd]
          simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [updPG_sub, updPG_io]; dsimp only [mkPGStk]; congr 1
          funext j; by_cases hj : j = MP.k₁
          · subst hj; simp
          · simp [haltList, hj]
        simp only [List.length_nil, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b ys ih =>
        intro m k rest
        have hs : tm.step ⟨some .emitP, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (List.replicate m false)) ++ rest) [] (List.replicate k false)
                (haltList MP ((b :: ys).map hP.outputAlphabet.invFun)).stk⟩ =
            some ⟨some .emitP, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (List.replicate (m + 1) false)) ++ rest) []
                (List.replicate (k + 1) false) (haltList MP (ys.map hP.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList MP ((b :: ys).map hP.outputAlphabet.invFun)).stk MP.k₁ =
              hP.outputAlphabet.invFun b :: ys.map hP.outputAlphabet.invFun := by simp [haltList]
          change some (TM2.stepAux (tm.m .emitP) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPGStk, PGΓ]; rw [hhd]
          simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [updPG_sub, updPG_ps, updPG_io, updPG_io, updPG_io, updPG_io, updPG_io, updPG_io]
          dsimp only [mkPGStk]; congr 1
          funext j; by_cases hj : j = MP.k₁
          · subst hj; simp [haltList]
          · simp [haltList, hj]
        have hr := ih (m + 1) (k + 1) rest
        have hm : ys.length + (m + 1) = (b :: ys).length + m := by simp; omega
        have hk : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
        rw [hm, hk] at hr
        exact evalsToInTime_step hs hr
  have hemitMask : ∀ (k m : ℕ) (rest : List Bool),
      EvalsToInTime tm.step
        ⟨some .emitMask, (none, MP.initialState),
          mkPGStk (delimit (bitEncode (List.replicate m false)) ++ rest) [] (List.replicate k false)
            (fun _ => [])⟩
        (some ⟨none, (none, MP.initialState),
          mkPGStk (delimit (bitEncode (List.replicate (k + m) false)) ++ rest) [] [] (fun _ => [])⟩)
        (k + 1) := by
    intro k; induction k with
    | zero =>
        intro m rest
        have hs : tm.step ⟨some .emitMask, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (List.replicate m false)) ++ rest) [] [] (fun _ => [])⟩ =
            some ⟨none, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (List.replicate m false)) ++ rest) [] [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .emitMask) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPGStk, PGΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1; exact updPG_ps _ _ _ _ _
        simp only [List.replicate_zero, Nat.zero_add]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro m rest
        have hs : tm.step ⟨some .emitMask, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (List.replicate m false)) ++ rest) []
                (List.replicate (k + 1) false) (fun _ => [])⟩ =
            some ⟨some .emitMask, (none, MP.initialState),
              mkPGStk (delimit (bitEncode (List.replicate (m + 1) false)) ++ rest) []
                (List.replicate k false) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .emitMask) _ _) = _
          dsimp only [tm, TM2.stepAux, mkPGStk, PGΓ]
          simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [updPG_ps, updPG_io, updPG_io, updPG_io, updPG_io, updPG_io, updPG_io]
          rw [delimit_bitEncode_cons]; rfl
        have hr := ih (m + 1) rest
        have hkm : k + (m + 1) = k + 1 + m := by omega
        rw [hkm] at hr
        exact evalsToInTime_step hs hr
  let Lpoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p
  let T : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + hP.time + Polynomial.C 2 * p
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun arg => by
      rcases arg with ⟨u, i⟩
      let u0 := List.replicate u.length false
      have henc_in : bitEncode (u, i) = delimit (bitEncode u) ++ bitEncode i := rfl
      have henc_out : bitEncode (List.replicate (p.eval u.length) false,
            (List.replicate (Lpoly.eval u.length) false, i)) =
          delimit (bitEncode (List.replicate (p.eval u.length) false)) ++
            (delimit (bitEncode (List.replicate (Lpoly.eval u.length) false)) ++ bitEncode i) := rfl
      have hi : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (u, i))) =
          ⟨some .parseU, (none, MP.initialState),
            mkPGStk (delimit (bitEncode u) ++ bitEncode i) [] [] (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | io => simp [tm, mkPGStk, henc_in]; exact List.map_id (delimit (bitEncode u) ++ bitEncode i)
        | _ => rfl
      have hh : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode
            (List.replicate (p.eval u.length) false,
              (List.replicate (Lpoly.eval u.length) false, i)))) =
          ⟨none, (none, MP.initialState),
            mkPGStk (delimit (bitEncode (List.replicate (p.eval u.length) false)) ++
              (delimit (bitEncode (List.replicate (Lpoly.eval u.length) false)) ++ bitEncode i))
              [] [] (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | io =>
            simp [tm, mkPGStk, henc_out]
            exact List.map_id (delimit (bitEncode (List.replicate (p.eval u.length) false)) ++
              (delimit (bitEncode (List.replicate (Lpoly.eval u.length) false)) ++ bitEncode i))
        | _ => rfl
      unfold TM2OutputsInTime; simp only [Option.map_some]
      change EvalsToInTime tm.step
        (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode (u, i))))
        (some (haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode
          (List.replicate (p.eval u.length) false,
            (List.replicate (Lpoly.eval u.length) false, i))))))
        (T.eval (bitEncode (u, i)).length)
      rw [hi, hh]
      have hnilP : (initList MP ((List.replicate 0 false).map invP)).stk = fun _ => [] := by
        funext k; unfold initList; dsimp only; split_ifs with hk
        · cases hk; rfl
        · rfl
      have hp1 : EvalsToInTime tm.step
          ⟨some .parseU, (none, MP.initialState),
            mkPGStk (delimit (bitEncode u) ++ bitEncode i) [] [] (fun _ => [])⟩
          (some ⟨some (.sub MP.main), (none, MP.initialState),
            mkPGStk (false :: bitEncode i) (List.replicate (2 * u.length + 1) false) []
              (initList MP (u0.map invP)).stk⟩)
          (u.length + 1) := by
        have h := hparseU u (bitEncode i) 0 0
        rw [hnilP] at h
        simpa [u0] using h
      have hp2_raw := hP.outputsFun u0
      have hp2 : EvalsToInTime tm.step
          ⟨some (.sub MP.main), (none, MP.initialState),
            mkPGStk (false :: bitEncode i) (List.replicate (2 * u.length + 1) false) []
              (initList MP (u0.map invP)).stk⟩
          (some ⟨some .emitU, (none, MP.initialState),
            mkPGStk (false :: bitEncode i) (List.replicate (2 * u.length + 1) false) []
              (haltList MP ((unaryPoly p u0).map hP.outputAlphabet.invFun)).stk⟩)
          (hP.time.eval u.length) :=
        ⟨⟨hp2_raw.steps, iterate_embedPG tm.m (fun _ => rfl) (false :: bitEncode i)
          (List.replicate (2 * u.length + 1) false) hp2_raw.steps MP.main MP.initialState MP.initialState
          _ _ hp2_raw.evals_in_steps⟩,
          by have hu0len : u0.length = u.length := List.length_replicate; rw [← hu0len]; exact hp2_raw.steps_le_m⟩
      have hp3 : EvalsToInTime tm.step
          ⟨some .emitU, (none, MP.initialState),
            mkPGStk (false :: bitEncode i) (List.replicate (2 * u.length + 1) false) []
              (haltList MP ((unaryPoly p u0).map hP.outputAlphabet.invFun)).stk⟩
          (some ⟨some .emitP, (none, MP.initialState),
            mkPGStk (delimit (bitEncode (List.replicate (2 * u.length + 1) false)) ++ bitEncode i) [] []
              (haltList MP ((unaryPoly p u0).map hP.outputAlphabet.invFun)).stk⟩)
          (2 * u.length + 1 + 1) := by
        simpa [delimit_bitEncode_nil] using hemitU (2 * u.length + 1) 0 (bitEncode i) _
      have hp4 : EvalsToInTime tm.step
          ⟨some .emitP, (none, MP.initialState),
            mkPGStk (delimit (bitEncode (List.replicate (2 * u.length + 1) false)) ++ bitEncode i) [] []
              (haltList MP ((unaryPoly p u0).map hP.outputAlphabet.invFun)).stk⟩
          (some ⟨some .emitMask, (none, MP.initialState),
            mkPGStk (false :: delimit (bitEncode (List.replicate (Lpoly.eval u.length) false)) ++ bitEncode i)
              [] (List.replicate (p.eval u.length) false) (fun _ => [])⟩)
          (p.eval u.length + 1) := by
        have hulen : (unaryPoly p u0).length = p.eval u.length := by simp [unaryPoly, u0]
        have hLeq : p.eval u.length + (2 * u.length + 1) = Lpoly.eval u.length := by
          simp [Lpoly]; omega
        have h := hemitP (unaryPoly p u0) (2 * u.length + 1) 0 (bitEncode i)
        rw [hulen, Nat.add_zero, hLeq] at h
        exact h
      have hp5 : EvalsToInTime tm.step
          ⟨some .emitMask, (none, MP.initialState),
            mkPGStk (false :: delimit (bitEncode (List.replicate (Lpoly.eval u.length) false)) ++ bitEncode i)
              [] (List.replicate (p.eval u.length) false) (fun _ => [])⟩
          (some ⟨none, (none, MP.initialState),
            mkPGStk (delimit (bitEncode (List.replicate (p.eval u.length) false)) ++
              (delimit (bitEncode (List.replicate (Lpoly.eval u.length) false)) ++ bitEncode i))
              [] [] (fun _ => [])⟩)
          (p.eval u.length + 1) := by
        have h := hemitMask (p.eval u.length) 0
          (delimit (bitEncode (List.replicate (Lpoly.eval u.length) false)) ++ bitEncode i)
        simpa [delimit_bitEncode_nil] using h
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      refine evalsToInTime_mono hchain ?_
      have hlen_in : u.length ≤ (bitEncode (u, i)).length := by
        change u.length ≤ (delimit (bitEncode u) ++ bitEncode i).length
        rw [List.length_append, length_delimit, bitEncode_list_length]; omega
      have hPtime_le : hP.time.eval u.length ≤ hP.time.eval (bitEncode (u, i)).length :=
        poly_eval_mono hP.time hlen_in
      have hp_le : p.eval u.length ≤ p.eval (bitEncode (u, i)).length :=
        poly_eval_mono p hlen_in
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega }⟩

end PrepG

section Counting

private def splitEquiv (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun f := (fun i => f ⟨i.1, by omega⟩, fun j => f ⟨a + j.1, by omega⟩)
  invFun p k := if h : k.1 < a then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - a, by omega⟩
  left_inv f := by
    funext k
    by_cases h : k.1 < a
    · simp [h]
    · simp only [dif_neg h]
      congr 1
      apply Fin.ext
      simp
      omega
  right_inv p := by
    rcases p with ⟨r1, r2⟩
    ext k
    · simp [k.2]
    · have hk : ¬ (a + k.1 < a) := by omega
      simp [hk]

private lemma take_ofFn_splitEquiv_symm (a b : ℕ) (r1 : Fin a → Bool) (r2 : Fin b → Bool) :
    (List.ofFn ((splitEquiv a b).symm (r1, r2))).take a = List.ofFn r1 := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_take, List.length_ofFn] at hi1
    have hi : i < a := by omega
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    simp [splitEquiv, hi]

end Counting

theorem prove_H1 : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 p R _ hR
  let Lpoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p
  let R' : (List Bool × List Bool) → Bool := fun yr =>
    match undelimit yr.1 with
    | none => false
    | some (x, pad) => R (x, yr.2.take pad.length)
  have hR' : IsPolyTime R' := by
    let prepR : List Bool × List Bool → Bool × (List Bool × List Bool) := fun yr =>
      match undelimit yr.1 with
      | none => (false, ([], []))
      | some (x, pad) => (true, (x, yr.2.take pad.length))
    have h1' : IsPolyTime prepR := isPolyTime_prepR
    have h2' : IsPolyTime (fun p : Bool × (List Bool × List Bool) => (p.1, R p.2)) :=
      isPolyTime_prod_snd hR
    have h3' : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := isPolyTime_andBool
    have heq : R' = (fun p : Bool × Bool => p.1 && p.2) ∘
        (fun p : Bool × (List Bool × List Bool) => (p.1, R p.2)) ∘ prepR := by
      funext ⟨y, r⟩
      dsimp only [Function.comp_apply, R', prepR]
      cases undelimit y with
      | none => rfl
      | some pair => rcases pair with ⟨x, pad⟩; simp
    rw [heq]
    exact isPolyTime_comp (isPolyTime_comp h1' h2') h3'
  obtain ⟨q', G', hG', hfool'⟩ := h1 Polynomial.X R' Polynomial.natDegree_X hR'
  let q : Polynomial ℕ := q'.comp Lpoly
  let G : (List Bool × ℕ) → List Bool := fun ui =>
    (G' (List.replicate (Lpoly.eval ui.1.length) false, ui.2)).take (p.eval ui.1.length)
  have hG : IsPolyTime G := by
    let prepG : List Bool × ℕ → List Bool × (List Bool × ℕ) := fun ui =>
      (List.replicate (p.eval ui.1.length) false,
        (List.replicate (Lpoly.eval ui.1.length) false, ui.2))
    have hg1 : IsPolyTime prepG := isPolyTime_prepG p
    have hg2 : IsPolyTime (fun p : List Bool × (List Bool × ℕ) => (p.1, G' p.2)) :=
      isPolyTime_prod_snd hG'
    have hg3 : IsPolyTime (fun p : List Bool × List Bool => p.2.take p.1.length) :=
      isPolyTime_takeLen
    have heq : G = (fun p : List Bool × List Bool => p.2.take p.1.length) ∘
        (fun p : List Bool × (List Bool × ℕ) => (p.1, G' p.2)) ∘ prepG := by
      funext ⟨u, i⟩
      simp [G, prepG]
    rw [heq]
    exact isPolyTime_comp (isPolyTime_comp hg1 hg2) hg3
  refine ⟨q, G, hG, fun x => ?_⟩
  let y : List Bool := delimit x ++ List.replicate (p.eval x.length) false
  have hylen : y.length = Lpoly.eval x.length := by
    dsimp only [y, Lpoly]
    rw [List.length_append, length_delimit, List.length_replicate]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hyundel : undelimit y = some (x, List.replicate (p.eval x.length) false) :=
    undelimit_delimit x (List.replicate (p.eval x.length) false)
  have hq_eq : q.eval x.length = q'.eval y.length := by
    simp [q, Polynomial.eval_comp, hylen]
  obtain ⟨hq'_pos, hlen', habs'⟩ := hfool' y
  refine ⟨?_, ?_, ?_⟩
  · rw [hq_eq]; exact hq'_pos
  · intro i hi
    rw [hq_eq] at hi
    have hg'len := hlen' i hi
    simp only [Polynomial.eval_X] at hg'len
    have hGe : G (List.replicate x.length false, i) =
        (G' (List.replicate y.length false, i)).take (p.eval x.length) := by
      simp [G, hylen]
    rw [hGe, List.length_take, hg'len, hylen]
    have hple : p.eval x.length ≤ Lpoly.eval x.length := by
      simp only [Lpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    exact Nat.min_eq_left hple
  · have hprg_eq :
        ((Finset.range (q.eval x.length)).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card =
          ((Finset.range (q'.eval y.length)).filter
            fun i => R' (y, G' (List.replicate y.length false, i)) = true).card := by
      rw [hq_eq]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hi, h⟩ <;> refine ⟨hi, ?_⟩
      · simp only [R', hyundel, List.length_replicate]
        simpa [G, hylen] using h
      · simp only [R', hyundel, List.length_replicate] at h
        simpa [G, hylen] using h
    have hunif_eq :
        ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ (p.eval x.length) =
          ((Finset.univ.filter fun r : Fin (Polynomial.X.eval y.length) → Bool =>
            R' (y, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (Polynomial.X.eval y.length) := by
      let a := p.eval x.length
      let b := 2 * x.length + 1
      have hXlen : Polynomial.X.eval y.length = a + b := by
        simp only [Polynomial.eval_X, hylen, Lpoly, a, b, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hcard :
          (Finset.univ.filter fun r : Fin (Polynomial.X.eval y.length) → Bool =>
            R' (y, List.ofFn r) = true).card =
          (Finset.univ.filter fun r : Fin a → Bool => R (x, List.ofFn r) = true).card * 2 ^ b := by
        have hcast :
            (Finset.univ.filter fun r : Fin (Polynomial.X.eval y.length) → Bool =>
              R' (y, List.ofFn r) = true).card =
            (Finset.univ.filter fun r : Fin (a + b) → Bool =>
              R' (y, List.ofFn r) = true).card := by
          have he := Finset.card_equiv (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hXlen))
            (s := Finset.univ.filter fun r : Fin (Polynomial.X.eval y.length) → Bool =>
              R' (y, List.ofFn r) = true)
            (t := Finset.univ.filter fun r : Fin (a + b) → Bool =>
              R' (y, List.ofFn r) = true)
          refine he ?_
          intro r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hof : List.ofFn (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hXlen) r) = List.ofFn r := by
            apply List.ext_getElem
            · simp [hXlen]
            · intro i hi1 hi2
              rw [List.getElem_ofFn, List.getElem_ofFn]
              simp [Equiv.piCongrLeft', finCongr]
          rw [hof]
        rw [hcast]
        have heq_card :
            (Finset.univ.filter fun r : Fin (a + b) → Bool => R' (y, List.ofFn r) = true).card =
            ((Finset.univ.filter fun r1 : Fin a → Bool => R (x, List.ofFn r1) = true) ×ˢ
              (Finset.univ : Finset (Fin b → Bool))).card := by
          refine Finset.card_equiv (splitEquiv a b) ?_
          intro r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
          have htake : (List.ofFn r).take a = List.ofFn ((splitEquiv a b r).1) := by
            have hsymm := take_ofFn_splitEquiv_symm a b (splitEquiv a b r).1 (splitEquiv a b r).2
            simpa using hsymm
          simp only [R', hyundel, List.length_replicate, a, htake]
        rw [heq_card, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      rw [hcard, hXlen, pow_add (2 : ℚ) a b]
      push_cast
      have hbne : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
      rw [mul_div_mul_right _ _ hbne]
    rw [hprg_eq, hq_eq, hunif_eq]
    exact habs'

end PaddingCollapse

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1.H1 :=
  PaddingCollapse.prove_H1
