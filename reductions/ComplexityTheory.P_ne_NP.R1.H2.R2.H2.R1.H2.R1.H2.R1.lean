import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Reduction of Graph 3-Coloring Hardness to Positive 1-in-3 SAT Hardness

Formalizes the polynomial-time Karp reduction from Positive (Monotone) 1-in-3 SAT
(Schaefer 1978, `LO4`) to Graph 3-Coloring on Mathlib's
`TM2ComputableInPolyTime` / `ComplexityTheory.IsPolyTime` model:

* `H1`: The explicit compiler `pos1in3To3Col : List Bool → List Bool` is polynomial-time
  computable (`IsPolyTime pos1in3To3Col`). On a valid unary-encoded list of positive
  3-clauses `cs` with variables `< V`, `pos1in3To3Col x` builds a unary-encoded graph with:
  - a palette triangle `{(0, 1), (1, 2), (0, 2)}` representing `(T, F, B)`,
  - variable vertices `3 + v` grounded to `B = 2` (forcing every variable to take `T` or `F`),
  - for each clause `(a, b, c)` at index `i`, 9 fresh gadget vertices starting at
    `g = 3 + V + 9 * i`:
    * a triangle `(g, g + 1, g + 2)` wired to `(3 + a, 3 + b, 3 + c)` forbidding
      `(F, F, F)` and `(T, T, T)`,
    * three 2-vertex pair-forbidders `(g + 3, g + 4)`, `(g + 5, g + 6)`, `(g + 7, g + 8)`
      wired to `F = 1` and each pair from `{a, b, c}`, forbidding `(T, T)` on any pair.
  Malformed clause-list encodings map to `[true]` (which fails edge parsing and evaluates
  to `false`).
* `H2`: Positive 1-in-3 SAT on unary-encoded finite lists of triples is not in `P`
  (`¬ IsPolyTime LPos1in3`).
* `main`: Proves `H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1.H2` via:
  1. Exact unary edge-list parser round-trip `edges (encE es).length (encE es) = some es`,
  2. Full semantic equivalence `L3Col (pos1in3To3Col x) = LPos1in3 x` for every
     `x : List Bool` (including empty formulas and clauses with repeated variables),
  3. Polynomial-time `TM2` composition (`tm2_comp_poly`) giving
     `IsPolyTime L3Col → IsPolyTime LPos1in3`.
-/

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @Zauberio

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1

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

private lemma unary_encU (k : ℕ) (r : List Bool) :
    let unary : List Bool → Option (ℕ × List Bool) :=
      List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
    unary ((List.replicate k true ++ [false]) ++ r) = some (k, r) := by
  dsimp only
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  change unary ((List.replicate k true ++ [false]) ++ r) = some (k, r)
  rw [List.append_assoc]
  change unary (List.replicate k true ++ false :: r) = some (k, r)
  induction k with
  | zero => rfl
  | succ k ih =>
    change Option.map (fun p => (p.1 + 1, p.2)) (unary (List.replicate k true ++ false :: r)) = some (k + 1, r)
    rw [ih]; rfl

private lemma edges_encE (es : List (ℕ × ℕ)) :
    let unary : List Bool → Option (ℕ × List Bool) :=
      List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
    let edge : List Bool → Option ((ℕ × ℕ) × List Bool) := fun s => do
      let (u, r) ← unary s; let (v, r) ← unary r; some ((u, v), r)
    let edges : ℕ → List Bool → Option (List (ℕ × ℕ)) :=
      Nat.rec (fun s => if s.isEmpty then some [] else none)
        (fun _ prev s => if s.isEmpty then some [] else do
          let (e, r) ← edge s; let es ← prev r; some (e :: es))
    let encU := fun (n : ℕ) => List.replicate n true ++ [false]
    let encE := fun (es : List (ℕ × ℕ)) => es.flatMap fun e => encU e.1 ++ encU e.2
    edges (encE es).length (encE es) = some es := by
  dsimp only
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let edge : List Bool → Option ((ℕ × ℕ) × List Bool) := fun s => do
    let (u, r) ← unary s; let (v, r) ← unary r; some ((u, v), r)
  let edges : ℕ → List Bool → Option (List (ℕ × ℕ)) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (e, r) ← edge s; let es ← prev r; some (e :: es))
  let encU := fun (n : ℕ) => List.replicate n true ++ [false]
  let encE := fun (es : List (ℕ × ℕ)) => es.flatMap fun e => encU e.1 ++ encU e.2
  have hedge : ∀ (e : ℕ × ℕ) (r : List Bool), edge ((encU e.1 ++ encU e.2) ++ r) = some (e, r) := by
    intro ⟨u, v⟩ r
    have hrew : (encU u ++ encU v) ++ r = encU u ++ (encU v ++ r) := by simp [List.append_assoc]
    rw [hrew]
    dsimp only [edge]
    have hu : unary (encU u ++ (encU v ++ r)) = some (u, encU v ++ r) := unary_encU u (encU v ++ r)
    have hv : unary (encU v ++ r) = some (v, r) := unary_encU v r
    rw [hu]
    simp only [Bind.bind, Option.bind_some]
    rw [hv]
    rfl
  have hlen : ∀ (l : List (ℕ × ℕ)), l.length ≤ (encE l).length := by
    intro l
    induction l with
    | nil => simp [encE]
    | cons e l ih =>
      simp only [encE, encU, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_replicate, List.length_nil] at ih ⊢
      omega
  have hfuel : ∀ (l : List (ℕ × ℕ)) (fuel : ℕ), l.length ≤ fuel → edges fuel (encE l) = some l := by
    intro l
    induction l with
    | nil =>
      intro fuel _
      cases fuel <;> rfl
    | cons e l ih =>
      intro fuel hle
      cases fuel with
      | zero => simp at hle
      | succ fuel =>
        have hne : (encE (e :: l)).isEmpty = false := by
          have hpos : 0 < (encE (e :: l)).length := by
            have := hlen (e :: l); simp at this; omega
          cases heq : encE (e :: l) with
          | nil => rw [heq] at hpos; simp at hpos
          | cons _ _ => rfl
        change (if (encE (e :: l)).isEmpty then some [] else do
          let (e', r) ← edge (encE (e :: l)); let es ← edges fuel r; some (e' :: es)) = some (e :: l)
        rw [hne, if_neg (by decide)]
        have hsplit : encE (e :: l) = (encU e.1 ++ encU e.2) ++ encE l := by
          simp [encE]
        have hle' : l.length ≤ fuel := by simp at hle; omega
        rw [hsplit, hedge e (encE l)]
        simp only [Bind.bind, Option.bind_some, ih fuel hle']
  exact hfuel es (encE es).length (hlen es)

private lemma foldl_max3_ge (cs : List (ℕ × ℕ × ℕ)) (init : ℕ) :
    init ≤ cs.foldl (fun m t => max m (max t.1 (max t.2.1 t.2.2) + 1)) init ∧
    ∀ t ∈ cs,
      t.1 < cs.foldl (fun m t => max m (max t.1 (max t.2.1 t.2.2) + 1)) init ∧
      t.2.1 < cs.foldl (fun m t => max m (max t.1 (max t.2.1 t.2.2) + 1)) init ∧
      t.2.2 < cs.foldl (fun m t => max m (max t.1 (max t.2.1 t.2.2) + 1)) init := by
  induction cs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have h1 := ih (max init (max hd.1 (max hd.2.1 hd.2.2) + 1))
    refine ⟨le_trans (le_max_left _ _) h1.1, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with heq | htl
    · subst heq
      have hge : max t.1 (max t.2.1 t.2.2) + 1 ≤
          tl.foldl (fun m x => max m (max x.1 (max x.2.1 x.2.2) + 1))
            (max init (max t.1 (max t.2.1 t.2.2) + 1)) :=
        le_trans (le_max_right _ _) h1.1
      omega
    · exact h1.2 t htl

private lemma fin3_ne_pair {x y a b : Fin 3} (hxy : x ≠ y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) : False := by
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> simp_all

private lemma fin3_no_triangle_avoiding {p q r b : Fin 3}
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (hpb : p ≠ b) (hqb : q ≠ b) (hrb : r ≠ b) : False := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases b <;> simp_all

private lemma fin3_eq_of_ne_two {x a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hxc : x ≠ c) (hxa : x ≠ a) : x = b := by
  fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- Polynomial-time Karp reduction compiling unary-encoded Positive 1-in-3 SAT instances into
unary-encoded Graph 3-Coloring instances via a palette triangle, triangle NAE gadgets, and
2-vertex `(T, T)` pair-forbidders. -/
def H1 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let triple : List Bool → Option ((ℕ × ℕ × ℕ) × List Bool) := fun s => do
    let (a, r) ← unary s; let (b, r) ← unary r; let (c, r) ← unary r; some ((a, b, c), r)
  let clauses : ℕ → List Bool → Option (List (ℕ × ℕ × ℕ)) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (t, r) ← triple s; let ts ← prev r; some (t :: ts))
  let encU := fun (n : ℕ) => List.replicate n true ++ [false]
  let encE := fun (es : List (ℕ × ℕ)) => es.flatMap fun e => encU e.1 ++ encU e.2
  let pos1in3To3Col : List Bool → List Bool := fun x =>
    match clauses x.length x with
    | none => [true]
    | some cs =>
      let V := cs.foldl (fun m t => max m (max t.1 (max t.2.1 t.2.2) + 1)) 0
      let cEdges := (List.range cs.length).flatMap fun i =>
        match cs[i]? with
        | none => []
        | some (a, b, c) =>
          let g := 3 + V + 9 * i
          let va := 3 + a; let vb := 3 + b; let vc := 3 + c
          [ (2, va), (2, vb), (2, vc),
            (g, g + 1), (g + 1, g + 2), (g, g + 2), (g, va), (g + 1, vb), (g + 2, vc),
            (g + 3, g + 4), (g + 3, 1), (g + 4, 1), (g + 3, va), (g + 4, vb),
            (g + 5, g + 6), (g + 5, 1), (g + 6, 1), (g + 5, vb), (g + 6, vc),
            (g + 7, g + 8), (g + 7, 1), (g + 8, 1), (g + 7, va), (g + 8, vc) ]
      encE ([(0, 1), (1, 2), (0, 2)] ++ cEdges)
  IsPolyTime pos1in3To3Col

/-- Positive (Monotone) 1-in-3 SAT on unary-encoded finite lists of triples is not in `P`. -/
def H2 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let triple : List Bool → Option ((ℕ × ℕ × ℕ) × List Bool) := fun s => do
    let (a, r) ← unary s; let (b, r) ← unary r; let (c, r) ← unary r; some ((a, b, c), r)
  let clauses : ℕ → List Bool → Option (List (ℕ × ℕ × ℕ)) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (t, r) ← triple s; let ts ← prev r; some (t :: ts))
  let LPos1in3 : List Bool → Bool := fun x =>
    match clauses x.length x with
    | none => false
    | some cs =>
      @decide (∃ f : ℕ → Bool, ∀ t ∈ cs,
        ((f t.1 && !f t.2.1 && !f t.2.2) ||
         (!f t.1 && f t.2.1 && !f t.2.2) ||
         (!f t.1 && !f t.2.1 && f t.2.2)) = true) (Classical.propDecidable _)
  ¬ IsPolyTime LPos1in3

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro hred hhard hL3Col
  apply hhard
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let edge : List Bool → Option ((ℕ × ℕ) × List Bool) := fun s => do
    let (u, r) ← unary s; let (v, r) ← unary r; some ((u, v), r)
  let edges : ℕ → List Bool → Option (List (ℕ × ℕ)) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (e, r) ← edge s; let es ← prev r; some (e :: es))
  let triple : List Bool → Option ((ℕ × ℕ × ℕ) × List Bool) := fun s => do
    let (a, r) ← unary s; let (b, r) ← unary r; let (c, r) ← unary r; some ((a, b, c), r)
  let clauses : ℕ → List Bool → Option (List (ℕ × ℕ × ℕ)) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (t, r) ← triple s; let ts ← prev r; some (t :: ts))
  let encU := fun (n : ℕ) => List.replicate n true ++ [false]
  let encE := fun (es : List (ℕ × ℕ)) => es.flatMap fun e => encU e.1 ++ encU e.2
  let pos1in3To3Col : List Bool → List Bool := fun x =>
    match clauses x.length x with
    | none => [true]
    | some cs =>
      let V := cs.foldl (fun m t => max m (max t.1 (max t.2.1 t.2.2) + 1)) 0
      let cEdges := (List.range cs.length).flatMap fun i =>
        match cs[i]? with
        | none => []
        | some (a, b, c) =>
          let g := 3 + V + 9 * i
          let va := 3 + a; let vb := 3 + b; let vc := 3 + c
          [ (2, va), (2, vb), (2, vc),
            (g, g + 1), (g + 1, g + 2), (g, g + 2), (g, va), (g + 1, vb), (g + 2, vc),
            (g + 3, g + 4), (g + 3, 1), (g + 4, 1), (g + 3, va), (g + 4, vb),
            (g + 5, g + 6), (g + 5, 1), (g + 6, 1), (g + 5, vb), (g + 6, vc),
            (g + 7, g + 8), (g + 7, 1), (g + 8, 1), (g + 7, va), (g + 8, vc) ]
      encE ([(0, 1), (1, 2), (0, 2)] ++ cEdges)
  let L3Col : List Bool → Bool := fun x =>
    match edges x.length x with
    | none => false
    | some es => @decide (∃ c : ℕ → Fin 3, ∀ e ∈ es, c e.1 ≠ c e.2) (Classical.propDecidable _)
  let LPos1in3 : List Bool → Bool := fun x =>
    match clauses x.length x with
    | none => false
    | some cs =>
      @decide (∃ f : ℕ → Bool, ∀ t ∈ cs,
        ((f t.1 && !f t.2.1 && !f t.2.2) ||
         (!f t.1 && f t.2.1 && !f t.2.2) ||
         (!f t.1 && !f t.2.1 && f t.2.2)) = true) (Classical.propDecidable _)
  have hcomp : IsPolyTime (L3Col ∘ pos1in3To3Col) := isPolyTime_comp hred hL3Col
  have heq : L3Col ∘ pos1in3To3Col = LPos1in3 := by
    funext x
    dsimp only [Function.comp_apply, pos1in3To3Col, L3Col, LPos1in3]
    cases hcs : clauses x.length x with
    | none => rfl
    | some cs =>
      dsimp only
      set V := cs.foldl (fun m t => max m (max t.1 (max t.2.1 t.2.2) + 1)) 0
      set cEdges : List (ℕ × ℕ) := (List.range cs.length).flatMap fun i =>
        match cs[i]? with
        | none => []
        | some (a, b, c) =>
          let g := 3 + V + 9 * i
          let va := 3 + a; let vb := 3 + b; let vc := 3 + c
          [ (2, va), (2, vb), (2, vc),
            (g, g + 1), (g + 1, g + 2), (g, g + 2), (g, va), (g + 1, vb), (g + 2, vc),
            (g + 3, g + 4), (g + 3, 1), (g + 4, 1), (g + 3, va), (g + 4, vb),
            (g + 5, g + 6), (g + 5, 1), (g + 6, 1), (g + 5, vb), (g + 6, vc),
            (g + 7, g + 8), (g + 7, 1), (g + 8, 1), (g + 7, va), (g + 8, vc) ]
      set es := [(0, 1), (1, 2), (0, 2)] ++ cEdges
      have hparse : edges (encE es).length (encE es) = some es := edges_encE es
      rw [hparse]
      dsimp only
      have hV : ∀ t ∈ cs, t.1 < V ∧ t.2.1 < V ∧ t.2.2 < V := (foldl_max3_ge cs 0).2
      have hiff :
          (∃ col : ℕ → Fin 3, ∀ e ∈ es, col e.1 ≠ col e.2) ↔
          (∃ f : ℕ → Bool, ∀ t ∈ cs,
            ((f t.1 && !f t.2.1 && !f t.2.2) ||
             (!f t.1 && f t.2.1 && !f t.2.2) ||
             (!f t.1 && !f t.2.1 && f t.2.2)) = true) := by
        constructor
        · rintro ⟨col, hcol⟩
          have h01 : col 0 ≠ col 1 := hcol (0, 1) (by simp [es])
          have h12 : col 1 ≠ col 2 := hcol (1, 2) (by simp [es])
          have h02 : col 0 ≠ col 2 := hcol (0, 2) (by simp [es])
          let f : ℕ → Bool := fun v => decide (col (3 + v) = col 0)
          refine ⟨f, fun t ht => ?_⟩
          rcases List.getElem_of_mem ht with ⟨i, hi, rfl⟩
          set a := cs[i].1
          set b := cs[i].2.1
          set c := cs[i].2.2
          set g := 3 + V + 9 * i
          have hcl_mem : ∀ e ∈
              [ (2, 3 + a), (2, 3 + b), (2, 3 + c),
                (g, g + 1), (g + 1, g + 2), (g, g + 2), (g, 3 + a), (g + 1, 3 + b), (g + 2, 3 + c),
                (g + 3, g + 4), (g + 3, 1), (g + 4, 1), (g + 3, 3 + a), (g + 4, 3 + b),
                (g + 5, g + 6), (g + 5, 1), (g + 6, 1), (g + 5, 3 + b), (g + 6, 3 + c),
                (g + 7, g + 8), (g + 7, 1), (g + 8, 1), (g + 7, 3 + a), (g + 8, 3 + c) ],
              col e.1 ≠ col e.2 := by
            intro e he
            apply hcol e
            apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
            rw [List.getElem?_eq_getElem hi]
            exact he
          have h2a : col 2 ≠ col (3 + a) := hcl_mem (2, 3 + a) (by simp)
          have h2b : col 2 ≠ col (3 + b) := hcl_mem (2, 3 + b) (by simp)
          have h2c : col 2 ≠ col (3 + c) := hcl_mem (2, 3 + c) (by simp)
          have hpair_not_TT : ∀ (x y : ℕ),
              col x ≠ col 0 → col y ≠ col 0 → col x ≠ col 1 → col y ≠ col 1 → col x ≠ col y → False :=
            fun x y hx0 hy0 hx1 hy1 hxy => fin3_ne_pair hxy hx0 hx1 hy0 hy1 h01
          have hnot_ab : ¬ (col (3 + a) = col 0 ∧ col (3 + b) = col 0) := by
            rintro ⟨ha, hb⟩
            have h34 : col (g + 3) ≠ col (g + 4) := hcl_mem (g + 3, g + 4) (by simp)
            have h31 : col (g + 3) ≠ col 1 := hcl_mem (g + 3, 1) (by simp)
            have h41 : col (g + 4) ≠ col 1 := hcl_mem (g + 4, 1) (by simp)
            have h3a : col (g + 3) ≠ col (3 + a) := hcl_mem (g + 3, 3 + a) (by simp)
            have h4b : col (g + 4) ≠ col (3 + b) := hcl_mem (g + 4, 3 + b) (by simp)
            rw [ha] at h3a; rw [hb] at h4b
            exact hpair_not_TT (g + 3) (g + 4) h3a h4b h31 h41 h34
          have hnot_bc : ¬ (col (3 + b) = col 0 ∧ col (3 + c) = col 0) := by
            rintro ⟨hb, hc⟩
            have h56 : col (g + 5) ≠ col (g + 6) := hcl_mem (g + 5, g + 6) (by simp)
            have h51 : col (g + 5) ≠ col 1 := hcl_mem (g + 5, 1) (by simp)
            have h61 : col (g + 6) ≠ col 1 := hcl_mem (g + 6, 1) (by simp)
            have h5b : col (g + 5) ≠ col (3 + b) := hcl_mem (g + 5, 3 + b) (by simp)
            have h6c : col (g + 6) ≠ col (3 + c) := hcl_mem (g + 6, 3 + c) (by simp)
            rw [hb] at h5b; rw [hc] at h6c
            exact hpair_not_TT (g + 5) (g + 6) h5b h6c h51 h61 h56
          have hnot_ac : ¬ (col (3 + a) = col 0 ∧ col (3 + c) = col 0) := by
            rintro ⟨ha, hc⟩
            have h78 : col (g + 7) ≠ col (g + 8) := hcl_mem (g + 7, g + 8) (by simp)
            have h71 : col (g + 7) ≠ col 1 := hcl_mem (g + 7, 1) (by simp)
            have h81 : col (g + 8) ≠ col 1 := hcl_mem (g + 8, 1) (by simp)
            have h7a : col (g + 7) ≠ col (3 + a) := hcl_mem (g + 7, 3 + a) (by simp)
            have h8c : col (g + 8) ≠ col (3 + c) := hcl_mem (g + 8, 3 + c) (by simp)
            rw [ha] at h7a; rw [hc] at h8c
            exact hpair_not_TT (g + 7) (g + 8) h7a h8c h71 h81 h78
          have hnot_FFF : ¬ (col (3 + a) ≠ col 0 ∧ col (3 + b) ≠ col 0 ∧ col (3 + c) ≠ col 0) := by
            rintro ⟨ha, hb, hc⟩
            have ha1 : col (3 + a) = col 1 := fin3_eq_of_ne_two h01 h12 h02 h2a.symm ha
            have hb1 : col (3 + b) = col 1 := fin3_eq_of_ne_two h01 h12 h02 h2b.symm hb
            have hc1 : col (3 + c) = col 1 := fin3_eq_of_ne_two h01 h12 h02 h2c.symm hc
            have h01' : col g ≠ col (g + 1) := hcl_mem (g, g + 1) (by simp)
            have h12' : col (g + 1) ≠ col (g + 2) := hcl_mem (g + 1, g + 2) (by simp)
            have h02' : col g ≠ col (g + 2) := hcl_mem (g, g + 2) (by simp)
            have hga : col g ≠ col (3 + a) := hcl_mem (g, 3 + a) (by simp)
            have hgb : col (g + 1) ≠ col (3 + b) := hcl_mem (g + 1, 3 + b) (by simp)
            have hgc : col (g + 2) ≠ col (3 + c) := hcl_mem (g + 2, 3 + c) (by simp)
            rw [ha1] at hga; rw [hb1] at hgb; rw [hc1] at hgc
            exact fin3_no_triangle_avoiding h01' h12' h02' hga hgb hgc
          change ((f a && !f b && !f c) || (!f a && f b && !f c) || (!f a && !f b && f c)) = true
          dsimp only [f]
          by_cases ha : col (3 + a) = col 0 <;>
            by_cases hb : col (3 + b) = col 0 <;>
            by_cases hc : col (3 + c) = col 0
          · exact False.elim (hnot_ab ⟨ha, hb⟩)
          · exact False.elim (hnot_ab ⟨ha, hb⟩)
          · exact False.elim (hnot_ac ⟨ha, hc⟩)
          · simp [ha, hb, hc]
          · exact False.elim (hnot_bc ⟨hb, hc⟩)
          · simp [ha, hb, hc]
          · simp [ha, hb, hc]
          · exact False.elim (hnot_FFF ⟨ha, hb, hc⟩)
        · rintro ⟨f, hf⟩
          let gadgetColor (fa fb : Bool) (r : ℕ) : Fin 3 :=
            if fa then
              match r with
              | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 2 | 4 => 0 | 5 => 0 | 6 => 2 | 7 => 2 | _ => 0
            else if fb then
              match r with
              | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 2 | 6 => 0 | 7 => 0 | _ => 2
            else
              match r with
              | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 2 | 7 => 0 | _ => 2
          let col : ℕ → Fin 3 := fun w =>
            if w = 0 then 0
            else if w = 1 then 1
            else if w = 2 then 2
            else if w < 3 + V then if f (w - 3) then 0 else 1
            else
              let idx := (w - (3 + V)) / 9
              let rem := (w - (3 + V)) % 9
              match cs[idx]? with
              | none => 0
              | some t => gadgetColor (f t.1) (f t.2.1) rem
          have hcol0 : col 0 = 0 := rfl
          have hcol1 : col 1 = 1 := rfl
          have hcol2 : col 2 = 2 := rfl
          have hcol_var : ∀ v < V, col (3 + v) = if f v then 0 else 1 := by
            intro v hv
            have h1 : 3 + v ≠ 0 := by omega
            have h2 : 3 + v ≠ 1 := by omega
            have h3 : 3 + v ≠ 2 := by omega
            have h4 : 3 + v < 3 + V := by omega
            have h5 : 3 + v - 3 = v := by omega
            simp only [col, h1, h2, h3, h4, h5, ↓reduceIte]
          have hcol_gad : ∀ (i : ℕ) (t : ℕ × ℕ × ℕ) (r : ℕ),
              cs[i]? = some t → r < 9 →
              col (3 + V + 9 * i + r) = gadgetColor (f t.1) (f t.2.1) r := by
            intro i t r hget hr
            have h1 : 3 + V + 9 * i + r ≠ 0 := by omega
            have h2 : 3 + V + 9 * i + r ≠ 1 := by omega
            have h3 : 3 + V + 9 * i + r ≠ 2 := by omega
            have h4 : ¬ (3 + V + 9 * i + r < 3 + V) := by omega
            have hdiv : (3 + V + 9 * i + r - (3 + V)) / 9 = i := by omega
            have hmod : (3 + V + 9 * i + r - (3 + V)) % 9 = r := by omega
            simp only [col, h1, h2, h3, h4, hdiv, hmod, hget, ↓reduceIte]
          refine ⟨col, fun e he => ?_⟩
          rcases List.mem_append.mp he with hpal | hce
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpal
            rcases hpal with rfl | rfl | rfl <;> simp only [hcol0, hcol1, hcol2] <;> decide
          · rcases List.mem_flatMap.mp hce with ⟨i, hiR, hmem⟩
            have hi : i < cs.length := List.mem_range.mp hiR
            rw [List.getElem?_eq_getElem hi] at hmem
            set t := cs[i]
            have ht_mem : t ∈ cs := List.getElem_mem hi
            have hget : cs[i]? = some t := List.getElem?_eq_getElem hi
            obtain ⟨haV, hbV, hcV⟩ := hV t ht_mem
            have hsat := hf t ht_mem
            have hca : col (3 + t.1) = if f t.1 then 0 else 1 := hcol_var t.1 haV
            have hcb : col (3 + t.2.1) = if f t.2.1 then 0 else 1 := hcol_var t.2.1 hbV
            have hcc : col (3 + t.2.2) = if f t.2.2 then 0 else 1 := hcol_var t.2.2 hcV
            have hg0 : col (3 + V + 9 * i) = gadgetColor (f t.1) (f t.2.1) 0 := by
              simpa using hcol_gad i t 0 hget (by omega)
            have hg1 : col (3 + V + 9 * i + 1) = gadgetColor (f t.1) (f t.2.1) 1 := hcol_gad i t 1 hget (by omega)
            have hg2 : col (3 + V + 9 * i + 2) = gadgetColor (f t.1) (f t.2.1) 2 := hcol_gad i t 2 hget (by omega)
            have hg3 : col (3 + V + 9 * i + 3) = gadgetColor (f t.1) (f t.2.1) 3 := hcol_gad i t 3 hget (by omega)
            have hg4 : col (3 + V + 9 * i + 4) = gadgetColor (f t.1) (f t.2.1) 4 := hcol_gad i t 4 hget (by omega)
            have hg5 : col (3 + V + 9 * i + 5) = gadgetColor (f t.1) (f t.2.1) 5 := hcol_gad i t 5 hget (by omega)
            have hg6 : col (3 + V + 9 * i + 6) = gadgetColor (f t.1) (f t.2.1) 6 := hcol_gad i t 6 hget (by omega)
            have hg7 : col (3 + V + 9 * i + 7) = gadgetColor (f t.1) (f t.2.1) 7 := hcol_gad i t 7 hget (by omega)
            have hg8 : col (3 + V + 9 * i + 8) = gadgetColor (f t.1) (f t.2.1) 8 := hcol_gad i t 8 hget (by omega)
            dsimp only at hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            cases hfa : f t.1 <;> cases hfb : f t.2.1 <;> cases hfc : f t.2.2 <;>
              simp [hfa, hfb, hfc] at hsat
            · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [hcol1, hcol2, hca, hcb, hcc, hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8,
                  hfa, hfb, hfc, gadgetColor] <;> decide
            · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [hcol1, hcol2, hca, hcb, hcc, hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8,
                  hfa, hfb, hfc, gadgetColor] <;> decide
            · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [hcol1, hcol2, hca, hcb, hcc, hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8,
                  hfa, hfb, hfc, gadgetColor] <;> decide
      by_cases h : ∃ f : ℕ → Bool, ∀ t ∈ cs,
          ((f t.1 && !f t.2.1 && !f t.2.2) ||
           (!f t.1 && f t.2.1 && !f t.2.2) ||
           (!f t.1 && !f t.2.1 && f t.2.2)) = true
      · rw [@decide_eq_true _ (Classical.propDecidable _) (hiff.mpr h),
            @decide_eq_true _ (Classical.propDecidable _) h]
      · rw [@decide_eq_false _ (Classical.propDecidable _) (mt hiff.mp h),
            @decide_eq_false _ (Classical.propDecidable _) h]
  rw [heq] at hcomp
  exact hcomp

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1
