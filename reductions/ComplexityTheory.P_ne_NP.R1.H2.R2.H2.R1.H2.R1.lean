import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1
import Mathlib

/-!
# Reduction of Signed-Unary NAE-3SAT Hardness to Graph 3-Coloring Hardness

Formalizes the classical Karp (1972) polynomial-time reduction from Graph 3-Coloring to
signed-unary NAE-3SAT on Mathlib's `TM2ComputableInPolyTime` / `ComplexityTheory.IsPolyTime` model:

* `H1`: The explicit compiler `col3ToNae : List Bool → List Bool` is polynomial-time computable
  (`IsPolyTime col3ToNae`). On a valid unary-encoded edge list `es` with vertices `< V`,
  `col3ToNae x` allocates anchor variable `0` (representing `false` up to NAE-3SAT complementation)
  and three color indicator variables `1 + 3 * u`, `2 + 3 * u`, `3 + 3 * u` per vertex `u < V`,
  emitting:
  - one vertex clause `(x_{u,0}, x_{u,1}, x_{u,2})` per vertex `u < V` (forcing at least one color),
  - three edge clauses `(¬x_{u,k}, ¬x_{v,k}, x_0)` (`k ∈ {0, 1, 2}`) per edge `(u, v) ∈ es`
    (forbidding adjacent vertices from sharing color `k`).
  Malformed edge-list encodings map to `[false]` (which fails formula parsing and evaluates to `false`).
* `H2`: Graph 3-Coloring on unary-encoded finite edge lists is not in `P` (`¬ IsPolyTime L3Col`).
* `main`: Proves `H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1.H2` via:
  1. Exact signed-unary formula parser round-trip `formula (encF cs).length (encF cs) = some cs`,
  2. Automatic variable-index bound `bnd ((encF cs).length + 1) cs = true`,
  3. Full semantic equivalence `LN (col3ToNae x) = L3Col x` for every `x : List Bool` (using NAE
     complement symmetry to normalize the anchor bit `w[0] = false`),
  4. Polynomial-time `TM2` composition (`tm2_comp_poly`) giving `IsPolyTime LN → IsPolyTime L3Col`.
-/

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2
-- Credit: @Zauberio

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1

open ComplexityTheory Turing StateTransition
open TM2.Stmt

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma evals_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : Nonempty (EvalsToInTime f a b m)) (hle : m ≤ m') :
    Nonempty (EvalsToInTime f a b m') :=
  h.map fun e => ⟨e.toEvalsTo, e.steps_le_m.trans hle⟩

private lemma evals_step_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (hstep : f a = some b) (hrest : Nonempty (EvalsToInTime f b c m)) :
    Nonempty (EvalsToInTime f a c (m + 1)) :=
  hrest.map fun e =>
    ⟨⟨e.steps + 1, by
      rw [Function.iterate_succ_apply, show flip bind f (some a) = some b from hstep]
      exact e.evals_in_steps⟩, Nat.add_le_add_right e.steps_le_m 1⟩

private lemma evals_one {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    Nonempty (EvalsToInTime f a (some b) 1) :=
  ⟨⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩⟩

private lemma evals_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : Nonempty (EvalsToInTime f a (some b) m₁)) (h₂ : Nonempty (EvalsToInTime f b c m₂)) :
    Nonempty (EvalsToInTime f a c (m₁ + m₂)) := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  exact evals_mono ⟨EvalsToInTime.trans f m₁ m₂ a b c e₁ e₂⟩ (by omega)

private lemma tm2_comp_poly {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  refine ⟨?_⟩
  letI : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  letI : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  letI : Fintype hf.tm.K := hf.tm.kFin
  letI : Fintype hg.tm.K := hg.tm.kFin
  letI : Fintype hf.tm.Λ := hf.tm.ΛFin
  letI : Fintype hg.tm.Λ := hg.tm.ΛFin
  letI : Fintype hf.tm.σ := hf.tm.σFin
  letI : Fintype hg.tm.σ := hg.tm.σFin
  let stmtMaxPush : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ → ℕ :=
    TM2.Stmt.rec
      (motive := fun _ => ℕ)
      (fun _ _ _ n => n + 1)
      (fun _ _ _ n => n)
      (fun _ _ _ n => n)
      (fun _ _ n => n)
      (fun _ _ _ n₁ n₂ => max n₁ n₂)
      (fun _ => 0)
      0
  have hstepAux_len : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ)
      (v : hf.tm.σ) (S : ∀ k, List (hf.tm.Γ k)) (k : hf.tm.K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
    intro q
    induction q with
    | push k' fn q ih =>
      intro v S k
      have h := ih v (Function.update S k' (fn v :: S k')) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
      · simp only [Function.update_of_ne hk] at h; omega
    | peek k' fn q ih =>
      intro v S k
      exact ih (fn v (S k').head?) S k
    | pop k' fn q ih =>
      intro v S k
      have h := ih (fn v (S k').head?) (Function.update S k' (S k').tail) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
      · simp only [Function.update_of_ne hk] at h; exact h
    | load fn q ih =>
      intro v S k
      exact ih (fn v) S k
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro v S k
      dsimp only [TM2.stepAux, stmtMaxPush]
      cases fn v
      · exact (ih₂ v S k).trans (Nat.add_le_add_left (le_max_right _ _) _)
      · exact (ih₁ v S k).trans (Nat.add_le_add_left (le_max_left _ _) _)
    | goto fn =>
      intro v S k; simp [TM2.stepAux, stmtMaxPush]
    | halt =>
      intro v S k; simp [TM2.stepAux, stmtMaxPush]
  let maxP : ℕ := Finset.univ.sup fun l : hf.tm.Λ => stmtMaxPush (hf.tm.m l)
  have hiter_len : ∀ (steps : ℕ) {c c' : hf.tm.Cfg},
      (flip bind hf.tm.step)^[steps] (some c) = some c' →
      ∀ k : hf.tm.K, (c'.stk k).length ≤ (c.stk k).length + maxP * steps := by
    intro steps
    induction steps with
    | zero =>
      intro c c' h k
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp
    | succ n ih =>
      intro c c' h k
      rw [Function.iterate_succ_apply] at h
      cases hs : hf.tm.step c with
      | none =>
        have : flip bind hf.tm.step (some c) = none := hs
        rw [this, iterate_none] at h; cases h
      | some c1 =>
        have : flip bind hf.tm.step (some c) = some c1 := hs
        rw [this] at h
        have hstep1 : (c1.stk k).length ≤ (c.stk k).length + maxP := by
          cases c with
          | mk l v S =>
            cases l with
            | none => simp [FinTM2.step, TM2.step] at hs
            | some l =>
              simp only [FinTM2.step, TM2.step] at hs
              injection hs with hs
              subst hs
              have h1 := hstepAux_len (hf.tm.m l) v S k
              have h2 : stmtMaxPush (hf.tm.m l) ≤ maxP :=
                Finset.le_sup (f := fun l' : hf.tm.Λ => stmtMaxPush (hf.tm.m l')) (Finset.mem_univ l)
              dsimp only
              omega
        have h2 := ih h k
        have hmul : maxP * (n + 1) = maxP * n + maxP := by ring
        omega
  let outPoly : Polynomial ℕ := Polynomial.X + Polynomial.C maxP * hf.time
  have hout_len : ∀ a : α, (eb (f a)).length ≤ outPoly.eval (ea a).length := by
    intro a
    have h := hf.outputsFun a
    have hlen := hiter_len h.steps h.evals_in_steps hf.tm.k₁
    have hout : ((haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk hf.tm.k₁).length =
        (eb (f a)).length := by
      simp [haltList]
    have hin_all : ∀ k : hf.tm.K,
        ((initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk k).length ≤
          (ea a).length := by
      intro k
      unfold initList; dsimp only
      split_ifs with hk
      · subst hk; simp
      · simp
    have hin := hin_all hf.tm.k₁
    rw [hout] at hlen
    have hmul : maxP * h.steps ≤ maxP * hf.time.eval (ea a).length :=
      Nat.mul_le_mul_left _ h.steps_le_m
    simp only [outPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  let comb : (Unit → List βΓ) → (∀ k, List (hg.tm.Γ k)) → (∀ k, List (hf.tm.Γ k)) →
      ∀ k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K,
        List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁) :=
    fun Su S₂ S₁ k => match k with
      | Sum.inl (Sum.inl u) => Su u
      | Sum.inl (Sum.inr k₂) => S₂ k₂
      | Sum.inr k₁ => S₁ k₁
  have hcomb_u : ∀ Su S₂ S₁, comb Su S₂ S₁ (Sum.inl (Sum.inl ())) = Su () := fun _ _ _ => rfl
  have hcomb_1 : ∀ Su S₂ S₁ (k₁ : hf.tm.K), comb Su S₂ S₁ (Sum.inr k₁) = S₁ k₁ := fun _ _ _ _ => rfl
  have hupd_u : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (v : List βΓ),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inl (Sum.inl ())) v =
        comb (fun _ => v) S₂ S₁ := by
    intro d Su S₂ S₁ v; funext k
    rcases k with (u | k₂) | k₁
    · cases u; rw [@Function.update_self _ _ d]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
  have hupd_2 : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (k₂ : hg.tm.K) (v : List (hg.tm.Γ k₂)),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂)) v =
        comb Su (Function.update S₂ k₂ v) S₁ := by
    intro d Su S₂ S₁ k₂ v; funext k
    rcases k with (u | k₂') | k₁
    · cases u; rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · by_cases h : k₂' = k₂
      · subst h
        have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂')) v (Sum.inl (Sum.inr k₂')) = v :=
          @Function.update_self _ _ d (Sum.inl (Sum.inr k₂')) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_self k₂' v S₂).symm
      · have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂)) v (Sum.inl (Sum.inr k₂')) =
            comb Su S₂ S₁ (Sum.inl (Sum.inr k₂')) :=
          @Function.update_of_ne _ _ d (Sum.inl (Sum.inr k₂')) (Sum.inl (Sum.inr k₂)) (by simp [h]) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_of_ne h v S₂).symm
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
  have hupd_1 : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (k₁ : hf.tm.K) (v : List (hf.tm.Γ k₁)),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inr k₁) v =
        comb Su S₂ (Function.update S₁ k₁ v) := by
    intro d Su S₂ S₁ k₁ v; funext k
    rcases k with (u | k₂) | k₁'
    · cases u; rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · by_cases h : k₁' = k₁
      · subst h
        have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inr k₁') v (Sum.inr k₁') = v :=
          @Function.update_self _ _ d (Sum.inr k₁') v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_self k₁' v S₁).symm
      · have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inr k₁) v (Sum.inr k₁') =
            comb Su S₂ S₁ (Sum.inr k₁') :=
          @Function.update_of_ne _ _ d (Sum.inr k₁') (Sum.inr k₁) (by simp [h]) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_of_ne h v S₁).symm
  let lift1 : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => push (Sum.inr k) (fun s => fn s.2) r)
      (fun k fn _ r => peek (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun k fn _ r => pop (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun fn _ r => load (fun s => (s.1, fn s.2)) r)
      (fun fn _ _ r₁ r₂ => branch (fun s => fn s.2) r₁ r₂)
      (fun fn => goto (fun s => Sum.inl (fn s.2)))
      (goto (fun _ => Sum.inr (Sum.inl false)))
  let lift2 : TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => push (Sum.inl (Sum.inr k)) (fun s => fn s.1.2) r)
      (fun k fn _ r => peek (Sum.inl (Sum.inr k)) (fun s o => ((s.1.1, fn s.1.2 o), s.2)) r)
      (fun k fn _ r => pop (Sum.inl (Sum.inr k)) (fun s o => ((s.1.1, fn s.1.2 o), s.2)) r)
      (fun fn _ r => load (fun s => ((s.1.1, fn s.1.2), s.2)) r)
      (fun fn _ _ r₁ r₂ => branch (fun s => fn s.1.2) r₁ r₂)
      (fun fn => goto (fun s => Sum.inr (Sum.inr (fn s.1.2))))
      (load (fun s => ((none, s.1.2), s.2)) halt)
  have hstep1 : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ) (vc : Option βΓ × hg.tm.σ) (v₁ : hf.tm.σ)
      Su S₂ S₁,
      TM2.stepAux (lift1 q) (vc, v₁) (comb Su S₂ S₁) =
        let res := TM2.stepAux q v₁ S₁
        ⟨some ((res.l.map Sum.inl).getD (Sum.inr (Sum.inl false))), (vc, res.var), comb Su S₂ res.stk⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_1 _]; exact ih vc v₁ Su S₂ _
    | peek k fn q ih =>
      intro vc v₁ Su S₂ S₁; exact ih vc (fn v₁ (S₁ k).head?) Su S₂ S₁
    | pop k fn q ih =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_1 _]
      exact ih vc (fn v₁ (S₁ k).head?) Su S₂ _
    | load fn q ih =>
      intro vc v₁ Su S₂ S₁; exact ih vc (fn v₁) Su S₂ S₁
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]
      cases fn v₁
      · exact ih₂ vc v₁ Su S₂ S₁
      · exact ih₁ vc v₁ Su S₂ S₁
    | goto fn => intro vc v₁ Su S₂ S₁; rfl
    | halt => intro vc v₁ Su S₂ S₁; rfl
  have hstep2 : ∀ (q : TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ)
      Su S₂ S₁,
      TM2.stepAux (lift2 q) ((b, v₂), v₁) (comb Su S₂ S₁) =
        let res := TM2.stepAux q v₂ S₂
        ⟨res.l.map (fun l => Sum.inr (Sum.inr l)),
         ((if res.l.isSome then b else none, res.var), v₁),
         comb Su res.stk S₁⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]; rw [hupd_2 _]; exact ih b v₂ v₁ Su _ S₁
    | peek k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; exact ih b (fn v₂ (S₂ k).head?) v₁ Su S₂ S₁
    | pop k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]; rw [hupd_2 _]
      exact ih b (fn v₂ (S₂ k).head?) v₁ Su _ S₁
    | load fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; exact ih b (fn v₂) v₁ Su S₂ S₁
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]
      cases fn v₂
      · exact ih₂ b v₂ v₁ Su S₂ S₁
      · exact ih₁ b v₂ v₁ Su S₂ S₁
    | goto fn => intro b v₂ v₁ Su S₂ S₁; rfl
    | halt => intro b v₂ v₁ Su S₂ S₁; rfl
  let prog : (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ)
    | Sum.inl l₁ => lift1 (hf.tm.m l₁)
    | Sum.inr (Sum.inl false) =>
      pop (Sum.inr hf.tm.k₁) (fun s o => ((o.map hf.outputAlphabet, s.1.2), s.2)) <|
        branch (fun s => s.1.1.isSome)
          (push (Sum.inl (Sum.inl ())) (fun s => s.1.1.getD default) <| goto (fun _ => Sum.inr (Sum.inl false)))
          (goto (fun _ => Sum.inr (Sum.inl true)))
    | Sum.inr (Sum.inl true) =>
      pop (Sum.inl (Sum.inl ())) (fun s o => ((o, s.1.2), s.2)) <|
        branch (fun s => s.1.1.isSome)
          (push (Sum.inl (Sum.inr hg.tm.k₀)) (fun s => hg.inputAlphabet.invFun (s.1.1.getD default)) <|
            goto (fun _ => Sum.inr (Sum.inl true)))
          (goto (fun _ => Sum.inr (Sum.inr hg.tm.main)))
    | Sum.inr (Sum.inr l₂) => lift2 (hg.tm.m l₂)
  have hrun1 : ∀ (steps : ℕ) (vc : Option βΓ × hg.tm.σ) Su S₂ (l : hf.tm.Λ) (v v_end : hf.tm.σ)
      (S S_end : ∀ k, List (hf.tm.Γ k)),
      (flip bind hf.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inl l), (vc, v), comb Su S₂ S⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (vc, v_end), comb Su S₂ S_end⟩ := by
    intro steps
    induction steps with
    | zero => intro vc Su S₂ l v v_end S S_end heq; simp only [Function.iterate_zero_apply] at heq; cases heq
    | succ k ih =>
      intro vc Su S₂ l v v_end S S_end heq
      rw [Function.iterate_succ_apply] at heq ⊢
      have hsub : flip bind hf.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hf.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inl l), (vc, v), comb Su S₂ S⟩) =
          some (TM2.stepAux (lift1 (hf.tm.m l)) (vc, v) (comb Su S₂ S)) := rfl
      rw [hhost, hstep1]
      cases hres : TM2.stepAux (hf.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (Function.iterate_succ_apply (flip bind hf.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hf.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l1 =>
          simp only [Option.map_some, Option.getD_some]
          exact ih vc Su S₂ l1 v' v_end S' S_end heq
  have hrun2 : ∀ (steps : ℕ) (b : Option βΓ) (v₁ : hf.tm.σ) Su S₁ (l : hg.tm.Λ) (v v_end : hg.tm.σ)
      (S S_end : ∀ k, List (hg.tm.Γ k)),
      (flip bind hg.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inr (Sum.inr l)), ((b, v), v₁), comb Su S S₁⟩) =
        some ⟨none, ((none, v_end), v₁), comb Su S_end S₁⟩ := by
    intro steps
    induction steps with
    | zero => intro b v₁ Su S₁ l v v_end S S_end heq; simp only [Function.iterate_zero_apply] at heq; cases heq
    | succ k ih =>
      intro b v₁ Su S₁ l v v_end S S_end heq
      rw [Function.iterate_succ_apply] at heq ⊢
      have hsub : flip bind hg.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hg.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inr (Sum.inr l)), ((b, v), v₁), comb Su S S₁⟩) =
          some (TM2.stepAux (lift2 (hg.tm.m l)) ((b, v), v₁) (comb Su S S₁)) := rfl
      rw [hhost, hstep2]
      cases hres : TM2.stepAux (hg.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (Function.iterate_succ_apply (flip bind hg.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hg.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l2 =>
          simp only [Option.map_some, Option.isSome_some, ↓reduceIte]
          exact ih b v₁ Su S₁ l2 v' v_end S' S_end heq
  let s1 : ∀ (l : List (hf.tm.Γ hf.tm.k₁)) (k : hf.tm.K), List (hf.tm.Γ k) :=
    fun l k => if h : k = hf.tm.k₁ then h ▸ l else []
  let s2 : ∀ (l : List (hg.tm.Γ hg.tm.k₀)) (k : hg.tm.K), List (hg.tm.Γ k) :=
    fun l k => if h : k = hg.tm.k₀ then h ▸ l else []
  have hrev : ∀ (xs : List (hf.tm.Γ hf.tm.k₁)) (acc : List βΓ) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁), comb (fun _ => acc) (fun _ => []) (s1 xs)⟩
        (some ⟨some (Sum.inr (Sum.inl true)), ((none, v₂), v₁),
          comb (fun _ => (xs.map hf.outputAlphabet).reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁),
          comb (fun _ => acc) (fun _ => []) (s1 [])⟩ =
          some ⟨some (Sum.inr (Sum.inl true)), ((none, v₂), v₁),
            comb (fun _ => acc) (fun _ => []) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_1]
        have hs10 : s1 [] hf.tm.k₁ = [] := by simp [s1]
        rw [hs10]
        simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
        rw [hupd_1 _]
        have hs1_eq : Function.update (s1 []) hf.tm.k₁ [] = fun _ => [] := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [Function.update]
          · rw [Function.update_of_ne hk]; simp [s1, hk]
        rw [hs1_eq]
      simpa using evals_one hst
    | cons x xs ih =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁),
          comb (fun _ => acc) (fun _ => []) (s1 (x :: xs))⟩ =
          some ⟨some (Sum.inr (Sum.inl false)), ((some (hf.outputAlphabet x), v₂), v₁),
            comb (fun _ => hf.outputAlphabet x :: acc) (fun _ => []) (s1 xs)⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_1]
        have hs1c : s1 (x :: xs) hf.tm.k₁ = x :: xs := by simp [s1]
        rw [hs1c]
        simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
          Option.getD_some]
        rw [hupd_1 _, hupd_u _]
        have hs1_eq : Function.update (s1 (x :: xs)) hf.tm.k₁ xs = s1 xs := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [Function.update, s1]
          · rw [Function.update_of_ne hk]; simp [s1, hk]
        rw [hs1_eq]
      have hrest := ih (hf.outputAlphabet x :: acc) (some (hf.outputAlphabet x)) v₂ v₁
      have hcat : (xs.map hf.outputAlphabet).reverse ++ hf.outputAlphabet x :: acc =
          ((x :: xs).map hf.outputAlphabet).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  have hcopy : ∀ (ys : List βΓ) (acc : List (hg.tm.Γ hg.tm.k₀)) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁), comb (fun _ => ys) (s2 acc) (fun _ => [])⟩
        (some ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, v₂), v₁),
          comb (fun _ => []) (s2 ((ys.map hg.inputAlphabet.invFun).reverse ++ acc)) (fun _ => [])⟩)
        (ys.length + 1)) := by
    intro ys
    induction ys with
    | nil =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁),
          comb (fun _ => []) (s2 acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, v₂), v₁),
            comb (fun _ => []) (s2 acc) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_u, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        rw [hupd_u _]
      simpa using evals_one hst
    | cons y ys ih =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁),
          comb (fun _ => y :: ys) (s2 acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inr (Sum.inl true)), ((some y, v₂), v₁),
            comb (fun _ => ys) (s2 (hg.inputAlphabet.invFun y :: acc)) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_u, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [hupd_u _, hupd_2 _]
        have hs2a : s2 acc hg.tm.k₀ = acc := by simp [s2]
        have hs2_eq : Function.update (s2 acc) hg.tm.k₀ (hg.inputAlphabet.invFun y :: s2 acc hg.tm.k₀) =
            s2 (hg.inputAlphabet.invFun y :: acc) := by
          rw [hs2a]
          funext k
          by_cases hk : k = hg.tm.k₀
          · subst hk; simp [Function.update, s2]
          · rw [Function.update_of_ne hk]; simp [s2, hk]
        exact congrArg (fun S => some (TM2.Cfg.mk (some (Sum.inr (Sum.inl true))) ((some y, v₂), v₁)
          (comb (fun _ => ys) S (fun _ => [])))) hs2_eq
      have hrest := ih (hg.inputAlphabet.invFun y :: acc) (some y) v₂ v₁
      have hcat : (ys.map hg.inputAlphabet.invFun).reverse ++ hg.inputAlphabet.invFun y :: acc =
          ((y :: ys).map hg.inputAlphabet.invFun).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  let Tpoly : Polynomial ℕ :=
    hf.time + Polynomial.C 2 * outPoly + Polynomial.C 2 + hg.time.comp outPoly
  let tmC : FinTM2 := {
    K := (Unit ⊕ hg.tm.K) ⊕ hf.tm.K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := Sum.inr hf.tm.k₀
    k₁ := Sum.inl (Sum.inr hg.tm.k₁)
    Γ := fun k => match k with
      | Sum.inl (Sum.inl _) => βΓ
      | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
      | Sum.inr k₁ => hf.tm.Γ k₁
    Λ := hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ
    main := Sum.inl hf.tm.main
    ΛFin := inferInstance
    σ := (Option βΓ × hg.tm.σ) × hf.tm.σ
    initialState := ((none, hg.tm.initialState), hf.tm.initialState)
    σFin := inferInstance
    Γk₀Fin := hf.tm.Γk₀Fin
    m := prog
  }
  exact {
    tm := tmC
    inputAlphabet := hf.inputAlphabet
    outputAlphabet := hg.outputAlphabet
    time := Tpoly
    outputsFun := fun a => Classical.choice (by
      have h1 := hf.outputsFun a
      have h2 := hg.outputsFun (f a)
      have hev1 : Nonempty (EvalsToInTime (TM2.step prog)
          ⟨some (Sum.inl hf.tm.main), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk⟩
          (some ⟨some (Sum.inr (Sum.inl false)), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk⟩)
          (hf.time.eval (ea a).length)) :=
        ⟨⟨⟨h1.steps, hrun1 h1.steps (none, hg.tm.initialState) (fun _ => []) (fun _ => [])
          hf.tm.main hf.tm.initialState hf.tm.initialState _ _ h1.evals_in_steps⟩, h1.steps_le_m⟩⟩
      have hstk_halt1 : (haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk =
          s1 (List.map hf.outputAlphabet.invFun (eb (f a))) := by
        funext k; unfold haltList; dsimp only [s1]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_halt1] at hev1
      have hrev1 := hrev (List.map hf.outputAlphabet.invFun (eb (f a))) [] none hg.tm.initialState hf.tm.initialState
      have hmap1 : (List.map hf.outputAlphabet.invFun (eb (f a))).map hf.outputAlphabet = eb (f a) := by
        simp [List.map_map]
      rw [hmap1, List.append_nil, List.length_map] at hrev1
      have hcopy1 := hcopy (eb (f a)).reverse [] none hg.tm.initialState hf.tm.initialState
      have hmap2 : ((eb (f a)).reverse.map hg.inputAlphabet.invFun).reverse =
          List.map hg.inputAlphabet.invFun (eb (f a)) := by
        rw [← List.map_reverse, List.reverse_reverse]
      rw [hmap2, List.append_nil, List.length_reverse] at hcopy1
      have hs2_nil : s2 [] = fun _ => [] := by
        funext k; simp only [s2]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hs2_nil] at hcopy1
      have hstk_init2 : s2 (List.map hg.inputAlphabet.invFun (eb (f a))) =
          (initList hg.tm (List.map hg.inputAlphabet.invFun (eb (f a)))).stk := by
        funext k; unfold initList; dsimp only [s2]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_init2] at hcopy1
      have hev2 : Nonempty (EvalsToInTime (TM2.step prog)
          ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (initList hg.tm (List.map hg.inputAlphabet.invFun (eb (f a)))).stk (fun _ => [])⟩
          (some ⟨none, ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (haltList hg.tm (List.map hg.outputAlphabet.invFun (ec (g (f a))))).stk (fun _ => [])⟩)
          (hg.time.eval (eb (f a)).length)) :=
        ⟨⟨⟨h2.steps, hrun2 h2.steps none hf.tm.initialState (fun _ => []) (fun _ => [])
          hg.tm.main hg.tm.initialState hg.tm.initialState _ _ h2.evals_in_steps⟩, h2.steps_le_m⟩⟩
      have hcomb_init :
          initList tmC (List.map hf.inputAlphabet.invFun (ea a)) =
          ⟨some (Sum.inl hf.tm.main), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk⟩ := by
        unfold initList; congr 1; funext k
        rcases k with (⟨⟩ | k₂) | k₁
        · rfl
        · rfl
        · dsimp only [tmC, comb]
          by_cases h1' : k₁ = hf.tm.k₀
          · subst h1'; simp only [↓reduceDIte]
          · simp only [h1', Sum.inr.injEq, ↓reduceDIte]
      have hcomb_halt :
          haltList tmC (List.map hg.outputAlphabet.invFun (ec (g (f a)))) =
          ⟨none, ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => [])
              (haltList hg.tm (List.map hg.outputAlphabet.invFun (ec (g (f a))))).stk (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k
        rcases k with (⟨⟩ | k₂) | k₁
        · rfl
        · dsimp only [tmC, comb]
          by_cases h1' : k₂ = hg.tm.k₁
          · subst h1'; simp only [↓reduceDIte]
          · simp only [h1', Sum.inl.injEq, Sum.inr.injEq, ↓reduceDIte]
        · rfl
      have hchain := evals_trans (evals_trans (evals_trans hev1 hrev1) hcopy1) hev2
      have hlen_le := hout_len a
      have hg_le : hg.time.eval (eb (f a)).length ≤ (hg.time.comp outPoly).eval (ea a).length := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono hg.time hlen_le
      have htime : hf.time.eval (ea a).length + ((eb (f a)).length + 1) + ((eb (f a)).length + 1) +
          hg.time.eval (eb (f a)).length ≤ Tpoly.eval (ea a).length := by
        simp only [Tpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      have hres := evals_mono hchain htime
      change Nonempty (EvalsToInTime (TM2.step prog)
        (initList tmC (List.map hf.inputAlphabet.invFun (ea a)))
        (some (haltList tmC (List.map hg.outputAlphabet.invFun (ec (g (f a))))))
        (Tpoly.eval (ea a).length))
      rw [hcomb_init, hcomb_halt]
      exact hres)
  }

private lemma isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  rcases hf with ⟨hf⟩
  rcases hg with ⟨hg⟩
  exact tm2_comp_poly hf hg

private lemma formula_encF (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) :
    let Lit := Bool × ℕ
    let Clause := Lit × Lit × Lit
    let unary : List Bool → Option (ℕ × List Bool) :=
      List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
    let lit : List Bool → Option (Lit × List Bool)
      | [] => none
      | p :: r => (unary r).map (fun a => ((p, a.1), a.2))
    let clause : List Bool → Option (Clause × List Bool) := fun s => do
      let (a, r) ← lit s; let (b, r) ← lit r; let (c, r) ← lit r; some ((a, b, c), r)
    let formula : ℕ → List Bool → Option (List Clause) :=
      Nat.rec (fun s => if s.isEmpty then some [] else none)
        (fun _ prev s => if s.isEmpty then some [] else do
          let (c, r) ← clause s; let cs ← prev r; some (c :: cs))
    let encL := fun (l : Lit) => l.1 :: List.replicate l.2 true ++ [false]
    let encF := fun (cs : List Clause) => cs.flatMap fun c => encL c.1 ++ encL c.2.1 ++ encL c.2.2
    formula (encF cs).length (encF cs) = some cs := by
  dsimp only
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: r => (unary r).map (fun a => ((p, a.1), a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun s => do
    let (a, r) ← lit s; let (b, r) ← lit r; let (c, r) ← lit r; some ((a, b, c), r)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (c, r) ← clause s; let cs ← prev r; some (c :: cs))
  let encL := fun (l : Lit) => l.1 :: List.replicate l.2 true ++ [false]
  let encF := fun (cs : List Clause) => cs.flatMap fun c => encL c.1 ++ encL c.2.1 ++ encL c.2.2
  have hunary : ∀ (k : ℕ) (r : List Bool),
      unary (List.replicate k true ++ false :: r) = some (k, r) := by
    intro k
    induction k with
    | zero => intro r; rfl
    | succ k ih =>
      intro r
      change Option.map (fun p => (p.1 + 1, p.2)) (unary (List.replicate k true ++ false :: r)) = some (k + 1, r)
      rw [ih r]; rfl
  have hlit : ∀ (l : Lit) (r : List Bool), lit (encL l ++ r) = some (l, r) := by
    intro ⟨pol, k⟩ r
    have hrew : encL (pol, k) ++ r = pol :: (List.replicate k true ++ false :: r) := by
      simp [encL, List.append_assoc]
    rw [hrew]
    dsimp only [lit]
    rw [hunary k r]; rfl
  have hclause : ∀ (c : Clause) (r : List Bool),
      clause ((encL c.1 ++ encL c.2.1 ++ encL c.2.2) ++ r) = some (c, r) := by
    intro ⟨a, b, c⟩ r
    have hrew : (encL a ++ encL b ++ encL c) ++ r = encL a ++ (encL b ++ (encL c ++ r)) := by
      simp [List.append_assoc]
    rw [hrew]
    dsimp only [clause]
    simp only [hlit, Bind.bind, Option.bind_some]
  have hlen : ∀ (l : List Clause), l.length ≤ (encF l).length := by
    intro l
    induction l with
    | nil => simp [encF]
    | cons c l ih =>
      simp only [encF, encL, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_replicate, List.length_nil] at ih ⊢
      omega
  have hfuel : ∀ (l : List Clause) (fuel : ℕ), l.length ≤ fuel → formula fuel (encF l) = some l := by
    intro l
    induction l with
    | nil =>
      intro fuel _
      cases fuel <;> rfl
    | cons c l ih =>
      intro fuel hle
      cases fuel with
      | zero => simp at hle
      | succ fuel =>
        have hne : (encF (c :: l)).isEmpty = false := by
          have hpos : 0 < (encF (c :: l)).length := by
            have := hlen (c :: l); simp at this; omega
          cases heq : encF (c :: l) with
          | nil => rw [heq] at hpos; simp at hpos
          | cons _ _ => rfl
        change (if (encF (c :: l)).isEmpty then some [] else do
          let (c', r) ← clause (encF (c :: l)); let cs ← formula fuel r; some (c' :: cs)) = some (c :: l)
        rw [hne, if_neg (by decide)]
        have hsplit : encF (c :: l) = (encL c.1 ++ encL c.2.1 ++ encL c.2.2) ++ encF l := by
          simp [encF]
        have hle' : l.length ≤ fuel := by simp at hle; omega
        rw [hsplit, hclause c (encF l)]
        simp only [Bind.bind, Option.bind_some, ih fuel hle']
  exact hfuel cs (encF cs).length (hlen cs)

private lemma encF_lit_lt (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) :
    let Lit := Bool × ℕ
    let Clause := Lit × Lit × Lit
    let encL := fun (l : Lit) => l.1 :: List.replicate l.2 true ++ [false]
    let encF := fun (cs : List Clause) => cs.flatMap fun c => encL c.1 ++ encL c.2.1 ++ encL c.2.2
    ∀ c ∈ cs, c.1.2 < (encF cs).length + 1 ∧ c.2.1.2 < (encF cs).length + 1 ∧ c.2.2.2 < (encF cs).length + 1 := by
  dsimp only
  intro c hc
  induction cs with
  | nil => cases hc
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_replicate,
      List.length_nil]
    rcases List.mem_cons.mp hc with rfl | htl
    · omega
    · have h := ih htl
      omega

private lemma foldl_max_ge (es : List (ℕ × ℕ)) (init : ℕ) :
    init ≤ es.foldl (fun m e => max m (max e.1 e.2 + 1)) init ∧
    ∀ e ∈ es, e.1 < es.foldl (fun m e => max m (max e.1 e.2 + 1)) init ∧
      e.2 < es.foldl (fun m e => max m (max e.1 e.2 + 1)) init := by
  induction es generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have h1 := ih (max init (max hd.1 hd.2 + 1))
    refine ⟨le_trans (le_max_left _ _) h1.1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with heq | htl
    · subst heq
      have hge : max e.1 e.2 + 1 ≤ tl.foldl (fun m x => max m (max x.1 x.2 + 1)) (max init (max e.1 e.2 + 1)) :=
        le_trans (le_max_right _ _) h1.1
      omega
    · exact h1.2 e htl

private lemma nae_bool_flip (a b c : Bool) :
    (((!a || !b || !c) && (!(!a) || !(!b) || !(!c)))) =
    ((a || b || c) && (!a || !b || !c)) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma nae_edge_sat (a b : Fin 3) (r : ℕ) (hne : a ≠ b) :
    (((decide (a.val = r) == false) || (decide (b.val = r) == false) || (false == true)) &&
      (!(decide (a.val = r) == false) || !(decide (b.val = r) == false) || !(false == true))) = true := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega
  rcases hr with rfl | rfl | rfl | h3
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | decide
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | decide
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | decide
  · have ha : decide (a.val = r) = false := decide_eq_false (by omega)
    have hb : decide (b.val = r) = false := decide_eq_false (by omega)
    rw [ha, hb]; decide

/-- Karp (1972) polynomial-time reduction compiling unary-encoded finite edge lists for
Graph 3-Coloring into signed-unary NAE-3SAT instances. -/
def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let edge : List Bool → Option ((ℕ × ℕ) × List Bool) := fun s => do
    let (u, r) ← unary s; let (v, r) ← unary r; some ((u, v), r)
  let edges : ℕ → List Bool → Option (List (ℕ × ℕ)) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (e, r) ← edge s; let es ← prev r; some (e :: es))
  let encL := fun (l : Lit) => l.1 :: List.replicate l.2 true ++ [false]
  let encF := fun (cs : List Clause) => cs.flatMap fun c => encL c.1 ++ encL c.2.1 ++ encL c.2.2
  let col3ToNae : List Bool → List Bool := fun x =>
    match edges x.length x with
    | none => [false]
    | some es =>
      let V := es.foldl (fun m e => max m (max e.1 e.2 + 1)) 0
      let vClauses : List Clause := (List.range V).map fun u =>
        ((true, 1 + 3 * u), (true, 2 + 3 * u), (true, 3 + 3 * u))
      let eClauses : List Clause := es.flatMap fun e =>
        [ ((false, 1 + 3 * e.1), (false, 1 + 3 * e.2), (true, 0)),
          ((false, 2 + 3 * e.1), (false, 2 + 3 * e.2), (true, 0)),
          ((false, 3 + 3 * e.1), (false, 3 + 3 * e.2), (true, 0)) ]
      encF (vClauses ++ eClauses)
  IsPolyTime col3ToNae

/-- Graph 3-Coloring on unary-encoded finite edge lists is not in `P`. -/
def H2 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let edge : List Bool → Option ((ℕ × ℕ) × List Bool) := fun s => do
    let (u, r) ← unary s; let (v, r) ← unary r; some ((u, v), r)
  let edges : ℕ → List Bool → Option (List (ℕ × ℕ)) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (e, r) ← edge s; let es ← prev r; some (e :: es))
  let L3Col : List Bool → Bool := fun x =>
    match edges x.length x with
    | none => false
    | some es => @decide (∃ c : ℕ → Fin 3, ∀ e ∈ es, c e.1 ≠ c e.2) (Classical.propDecidable _)
  ¬ IsPolyTime L3Col

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1.H2 := by
  intro hred hhard hLN
  apply hhard
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: r => (unary r).map (fun a => ((p, a.1), a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun s => do
    let (a, r) ← lit s; let (b, r) ← lit r; let (c, r) ← lit r; some ((a, b, c), r)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (c, r) ← clause s; let cs ← prev r; some (c :: cs))
  let bnd := fun (n : ℕ) (cs : List Clause) =>
    cs.all (fun c => decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n))
  let RN := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length + 1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        bnd (p.1.length + 1) cs &&
          cs.all (fun c => (v c.1 || v c.2.1 || v c.2.2) && (!(v c.1) || !(v c.2.1) || !(v c.2.2)))
  let LN := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length + 1 ∧ RN (x, w) = true) (Classical.propDecidable _)
  let edge : List Bool → Option ((ℕ × ℕ) × List Bool) := fun s => do
    let (u, r) ← unary s; let (v, r) ← unary r; some ((u, v), r)
  let edges : ℕ → List Bool → Option (List (ℕ × ℕ)) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (e, r) ← edge s; let es ← prev r; some (e :: es))
  let encL := fun (l : Lit) => l.1 :: List.replicate l.2 true ++ [false]
  let encF := fun (cs : List Clause) => cs.flatMap fun c => encL c.1 ++ encL c.2.1 ++ encL c.2.2
  let col3ToNae : List Bool → List Bool := fun x =>
    match edges x.length x with
    | none => [false]
    | some es =>
      let V := es.foldl (fun m e => max m (max e.1 e.2 + 1)) 0
      let vClauses : List Clause := (List.range V).map fun u =>
        ((true, 1 + 3 * u), (true, 2 + 3 * u), (true, 3 + 3 * u))
      let eClauses : List Clause := es.flatMap fun e =>
        [ ((false, 1 + 3 * e.1), (false, 1 + 3 * e.2), (true, 0)),
          ((false, 2 + 3 * e.1), (false, 2 + 3 * e.2), (true, 0)),
          ((false, 3 + 3 * e.1), (false, 3 + 3 * e.2), (true, 0)) ]
      encF (vClauses ++ eClauses)
  let L3Col : List Bool → Bool := fun x =>
    match edges x.length x with
    | none => false
    | some es => @decide (∃ c : ℕ → Fin 3, ∀ e ∈ es, c e.1 ≠ c e.2) (Classical.propDecidable _)
  have hcomp : IsPolyTime (LN ∘ col3ToNae) := isPolyTime_comp hred hLN
  have heq : LN ∘ col3ToNae = L3Col := by
    funext x
    dsimp only [Function.comp_apply, col3ToNae, L3Col, LN]
    cases hedges : edges x.length x with
    | none =>
      dsimp only
      apply @decide_eq_false _ (Classical.propDecidable _)
      rintro ⟨w, _, hRN⟩
      have hbad : formula 1 [false] = none := rfl
      simp only [RN, List.length_singleton, hbad, Bool.and_false] at hRN
      exact Bool.false_ne_true hRN
    | some es =>
      dsimp only
      set V := es.foldl (fun m e => max m (max e.1 e.2 + 1)) 0
      set vClauses : List Clause := (List.range V).map fun u =>
        ((true, 1 + 3 * u), (true, 2 + 3 * u), (true, 3 + 3 * u))
      set eClauses : List Clause := es.flatMap fun e =>
        [ ((false, 1 + 3 * e.1), (false, 1 + 3 * e.2), (true, 0)),
          ((false, 2 + 3 * e.1), (false, 2 + 3 * e.2), (true, 0)),
          ((false, 3 + 3 * e.1), (false, 3 + 3 * e.2), (true, 0)) ]
      set cs := vClauses ++ eClauses
      set y := encF cs
      have hparse : formula y.length y = some cs := formula_encF cs
      have hbnd : bnd (y.length + 1) cs = true := by
        rw [List.all_eq_true]
        intro c hc
        have hlt := encF_lit_lt cs c hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hlt.1, hlt.2.1⟩, hlt.2.2⟩
      have hV_bound : ∀ e ∈ es, e.1 < V ∧ e.2 < V := (foldl_max_ge es 0).2
      have hiff : (∃ w : List Bool, w.length = y.length + 1 ∧ RN (y, w) = true) ↔
          (∃ c : ℕ → Fin 3, ∀ e ∈ es, c e.1 ≠ c e.2) := by
        constructor
        · rintro ⟨w, hw_len, hRN⟩
          simp only [RN, hw_len, decide_true, Bool.true_and, hparse, hbnd, Bool.true_and] at hRN
          have hsat0 := List.all_eq_true.mp hRN
          let w' : List Bool := if w[0]?.getD false then w.map (!·) else w
          have hw'_len : w'.length = y.length + 1 := by
            dsimp only [w']; split_ifs <;> simp [hw_len]
          have hw'_0 : w'[0]?.getD false = false := by
            have h0lt : 0 < w.length := by omega
            have h0eq : w[0]?.getD false = w[0] := by
              rw [List.getElem?_eq_getElem h0lt]; rfl
            dsimp only [w']
            by_cases h0 : w[0]?.getD false = true
            · rw [if_pos h0, List.getElem?_eq_getElem (by simp; omega)]
              simp [← h0eq, h0]
            · rw [if_neg h0]
              exact Bool.eq_false_iff.mpr h0
          have hsat : ∀ cl ∈ cs,
              let v := fun (l : Lit) => w'[l.2]?.getD false == l.1
              ((v cl.1 || v cl.2.1 || v cl.2.2) && (!(v cl.1) || !(v cl.2.1) || !(v cl.2.2))) = true := by
            intro cl hcl
            have hcl_sat := hsat0 cl hcl
            have hcl_lt := encF_lit_lt cs cl hcl
            dsimp only [w']
            by_cases h0 : w[0]?.getD false = true
            · rw [if_pos h0]
              have hflip : ∀ l : Lit, l.2 < y.length + 1 →
                  ((w.map (!·))[l.2]?.getD false == l.1) = !(w[l.2]?.getD false == l.1) := by
                intro ⟨pol, idx⟩ hidx
                have hlt : idx < w.length := by omega
                rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hlt]
                simp only [List.getElem_map, Option.getD_some]
                cases w[idx] <;> cases pol <;> decide
              simp only [hflip cl.1 hcl_lt.1, hflip cl.2.1 hcl_lt.2.1, hflip cl.2.2 hcl_lt.2.2, nae_bool_flip]
              exact hcl_sat
            · rw [if_neg h0]
              exact hcl_sat
          let col : ℕ → Fin 3 := fun u =>
            if w'[1 + 3 * u]?.getD false then 0
            else if w'[2 + 3 * u]?.getD false then 1
            else 2
          have hcol_true : ∀ u < V, w'[1 + 3 * u + (col u).val]?.getD false = true := by
            intro u hu
            have hcl_in : ((true, 1 + 3 * u), (true, 2 + 3 * u), (true, 3 + 3 * u)) ∈ cs := by
              apply List.mem_append_left
              rw [List.mem_map]
              exact ⟨u, List.mem_range.mpr hu, rfl⟩
            have hcl_ok := hsat _ hcl_in
            simp only [beq_true] at hcl_ok
            dsimp only [col]
            have ha1 : 1 + 3 * u + 1 = 2 + 3 * u := by omega
            have ha2 : 1 + 3 * u + 2 = 3 + 3 * u := by omega
            cases hb1 : w'[1 + 3 * u]?.getD false
            · rw [if_neg (by decide)]
              cases hb2 : w'[2 + 3 * u]?.getD false
              · rw [if_neg (by decide)]
                change w'[1 + 3 * u + 2]?.getD false = true
                rw [ha2]
                cases hb3 : w'[3 + 3 * u]?.getD false
                · rw [hb1, hb2, hb3] at hcl_ok; exact absurd hcl_ok Bool.false_ne_true
                · rfl
              · rw [if_pos rfl]
                change w'[1 + 3 * u + 1]?.getD false = true
                rw [ha1]; exact hb2
            · rw [if_pos rfl]
              simpa using hb1
          refine ⟨col, fun e he => ?_⟩
          intro heq_c
          have hu : e.1 < V := (hV_bound e he).1
          have hv : e.2 < V := (hV_bound e he).2
          have htu := hcol_true e.1 hu
          have htv := hcol_true e.2 hv
          rw [← heq_c] at htv
          have he_cl : ∀ k : Fin 3,
              ((false, 1 + 3 * e.1 + k.val), (false, 1 + 3 * e.2 + k.val), (true, 0)) ∈ cs := by
            intro k
            apply List.mem_append_right
            rw [List.mem_flatMap]
            refine ⟨e, he, ?_⟩
            fin_cases k
            · simp
            · simp [show 1 + 3 * e.1 + 1 = 2 + 3 * e.1 by omega,
                show 1 + 3 * e.2 + 1 = 2 + 3 * e.2 by omega]
            · simp [show 1 + 3 * e.1 + 2 = 3 + 3 * e.1 by omega,
                show 1 + 3 * e.2 + 2 = 3 + 3 * e.2 by omega]
          have hconf := hsat _ (he_cl (col e.1))
          simp only [htu, htv, hw'_0] at hconf
          exact Bool.false_ne_true hconf
        · rintro ⟨c, hc⟩
          let w : List Bool := List.ofFn fun i : Fin (y.length + 1) =>
            if i.val = 0 then false
            else
              let u := (i.val - 1) / 3
              let r := (i.val - 1) % 3
              decide ((c u).val = r)
          have hw_len : w.length = y.length + 1 := by simp [w]
          have hw_0 : w[0]?.getD false = false := by
            rw [List.getElem?_eq_getElem (by omega : 0 < w.length)]
            simp [w]
          have hw_at : ∀ u r, r < 3 → 1 + 3 * u + r < y.length + 1 →
              w[1 + 3 * u + r]?.getD false = decide ((c u).val = r) := by
            intro u r hr hlt
            rw [List.getElem?_eq_getElem (by omega : 1 + 3 * u + r < w.length)]
            have h1 : 1 + 3 * u + r ≠ 0 := by omega
            have h2 : (1 + 3 * u + r - 1) / 3 = u := by omega
            have h3 : (1 + 3 * u + r - 1) % 3 = r := by omega
            simp only [w, List.getElem_ofFn, Option.getD_some, h1, ↓reduceIte, h2, h3]
          refine ⟨w, hw_len, ?_⟩
          simp only [RN, hw_len, decide_true, Bool.true_and, hparse, hbnd, Bool.true_and]
          rw [List.all_eq_true]
          intro cl hcl
          have hcl_lt : cl.1.2 < y.length + 1 ∧ cl.2.1.2 < y.length + 1 ∧ cl.2.2.2 < y.length + 1 :=
            encF_lit_lt cs cl hcl
          rcases List.mem_append.mp hcl with hvcl | hecl
          · rw [List.mem_map] at hvcl
            rcases hvcl with ⟨u, _, rfl⟩
            dsimp only at hcl_lt
            have h0 := hw_at u 0 (by omega) (by omega)
            have h1 := hw_at u 1 (by omega) (by omega)
            have h2 := hw_at u 2 (by omega) (by omega)
            simp only [add_zero] at h0
            rw [show 1 + 3 * u + 1 = 2 + 3 * u by omega] at h1
            rw [show 1 + 3 * u + 2 = 3 + 3 * u by omega] at h2
            simp only [h0, h1, h2, beq_true]
            generalize c u = a
            fin_cases a <;> decide
          · rw [List.mem_flatMap] at hecl
            rcases hecl with ⟨e, he, hmem⟩
            have hne := hc e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl
            · dsimp only at hcl_lt
              have h1 := hw_at e.1 0 (by omega) (by omega)
              have h2 := hw_at e.2 0 (by omega) (by omega)
              simp only [add_zero] at h1 h2
              simp only [h1, h2, hw_0]
              exact nae_edge_sat (c e.1) (c e.2) 0 hne
            · dsimp only at hcl_lt
              have h1 := hw_at e.1 1 (by omega) (by omega)
              have h2 := hw_at e.2 1 (by omega) (by omega)
              rw [show 1 + 3 * e.1 + 1 = 2 + 3 * e.1 by omega] at h1
              rw [show 1 + 3 * e.2 + 1 = 2 + 3 * e.2 by omega] at h2
              simp only [h1, h2, hw_0]
              exact nae_edge_sat (c e.1) (c e.2) 1 hne
            · dsimp only at hcl_lt
              have h1 := hw_at e.1 2 (by omega) (by omega)
              have h2 := hw_at e.2 2 (by omega) (by omega)
              rw [show 1 + 3 * e.1 + 2 = 3 + 3 * e.1 by omega] at h1
              rw [show 1 + 3 * e.2 + 2 = 3 + 3 * e.2 by omega] at h2
              simp only [h1, h2, hw_0]
              exact nae_edge_sat (c e.1) (c e.2) 2 hne
      exact decide_eq_decide.mpr hiff
  rwa [heq] at hcomp

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1
