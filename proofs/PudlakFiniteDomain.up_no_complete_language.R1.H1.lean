import OMAReductions.R_PudlakFiniteDomain_up_no_complete_language_R1

/-!
# Downward closure of `UP` under polynomial-time many-one reductions

Proves `PudlakFiniteDomain.up_no_complete_language.R1.H1`: if `A` polynomial-time many-one reduces
to `B` and `B ∈ UP`, then `A ∈ UP`.

We build reusable `FinTM2` polynomial-time combinators over Mathlib's `TM2ComputableInPolyTime`:
- `tm2_output_length_bound`: output length of any poly-time `FinTM2` is polynomially bounded;
- `embedLeft_iterate` / `embedRight_iterate`: running `FinTM2` sub-machines inside a larger machine;
- `compTM2`, `prodMapLeftTM2`, `prodMkTM2`, `boolAndTM2`, and `lenLePolyTM2` (evaluating a fixed
  `Polynomial ℕ` in unary via Horner's rule).
-/

-- Step PudlakFiniteDomain.up_no_complete_language.R1.H1: hypothesis H1 of reduction PudlakFiniteDomain.up_no_complete_language.R1
-- Credit: @emirhanbakir

open ComplexityTheory Computability PudlakFiniteDomain StateTransition Turing

namespace OMA_Pudlak_UP_R1_H1

/- ### 1. General `EvalsToInTime` and `Polynomial` utilities -/

private def evalsToInTime_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def evalsToInTime_step {α : Type*} {f : α → Option α} {a b : α}
    (h : f a = some b) : EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [Function.iterate_one, flip] using h⟩, le_rfl⟩

private def evalsToInTime_trans' {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
    {m₁ m₂ : ℕ} (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) := by
  have h := EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂
  rw [Nat.add_comm] at h
  exact h

private def evalsToInTime_eq_target {α : Type*} {f : α → Option α} {a : α} {b₁ : Option α}
    {m : ℕ} (h : EvalsToInTime f a b₁ m) (b₂ : Option α) (heq : b₁ = b₂) :
    EvalsToInTime f a b₂ m :=
  heq ▸ h

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/- ### 2. `BitstringEncoding` length identities -/

private lemma bitEncode_listBool_nil :
    BitstringEncoding.bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    BitstringEncoding.bitEncode (b :: l) =
      true :: b :: false :: BitstringEncoding.bitEncode l := rfl

private lemma length_bitEncode_listBool (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [bitEncode_listBool_cons]
    simp only [List.length_cons, ih]
    omega

private lemma bitEncode_prod_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    BitstringEncoding.bitEncode (a, b) =
      BitstringEncoding.delimit (BitstringEncoding.bitEncode a) ++ BitstringEncoding.bitEncode b :=
  rfl

private lemma bitEncode_bool_eq (b : Bool) :
    BitstringEncoding.bitEncode b = [b] := rfl

private def prependPairs : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: r, acc => prependPairs r (true :: b :: acc)

private lemma prependPairs_append (r₁ r₂ acc : List Bool) :
    prependPairs (r₁ ++ r₂) acc = prependPairs r₂ (prependPairs r₁ acc) := by
  induction r₁ generalizing acc with
  | nil => rfl
  | cons b r₁ ih => exact ih (true :: b :: acc)

private lemma prependPairs_reverse_delimit (l rest : List Bool) :
    prependPairs l.reverse (false :: rest) = BitstringEncoding.delimit l ++ rest := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [List.reverse_cons, prependPairs_append, ih]
    rfl

/- ### 3. Output-length bound for any `TM2ComputableInPolyTime` -/

private def stmtPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushBound q
  | .peek _ _ q => stmtPushBound q
  | .pop _ _ q => stmtPushBound q
  | .load _ q => stmtPushBound q
  | .branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushBound q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | load f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushBound]
    cases f v
    · simp only [Bool.cond_false]
      exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [Bool.cond_true]
      exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    simp [TM2.stepAux, stmtPushBound]
  | halt =>
    simp [TM2.stepAux, stmtPushBound]

private def tmPushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtPushBound (tm.m l))

private lemma step_stk_length_le (tm : FinTM2) {c₀ c₁ : tm.Cfg}
    (h : tm.step c₀ = some c₁) (k : tm.K) :
    (c₁.stk k).length ≤ (c₀.stk k).length + tmPushBound tm := by
  cases c₀ with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some lbl =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      have hle := stepAux_stk_length_le (tm.m lbl) v S k
      have hsup : stmtPushBound (tm.m lbl) ≤ tmPushBound tm := by
        let _ := tm.ΛFin
        exact Finset.le_sup (f := fun l : tm.Λ => stmtPushBound (tm.m l)) (Finset.mem_univ lbl)
      dsimp only
      omega

private lemma iterate_step_stk_length_le (tm : FinTM2) (steps : ℕ) :
    ∀ (c₀ c₁ : tm.Cfg),
      (flip bind tm.step)^[steps] (some c₀) = some c₁ →
      ∀ k : tm.K, (c₁.stk k).length ≤ (c₀.stk k).length + steps * tmPushBound tm := by
  induction steps with
  | zero =>
    intro c₀ c₁ h k
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    intro c₀ c₁ h k
    rw [Function.iterate_succ_apply'] at h
    cases hmid : (flip bind tm.step)^[n] (some c₀) with
    | none =>
      rw [hmid] at h
      cases h
    | some cm =>
      rw [hmid] at h
      simp only [flip] at h
      have h1 := ih c₀ cm hmid k
      have h2 := step_stk_length_le tm h k
      have hmul : (n + 1) * tmPushBound tm = n * tmPushBound tm + tmPushBound tm := by ring
      omega

private lemma tm2_output_length_bound {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ (ea a).length + M.time.eval (ea a).length * tmPushBound M.tm := by
  have hout := M.outputsFun a
  have hlen := iterate_step_stk_length_le M.tm hout.steps
    (initList M.tm ((ea a).map M.inputAlphabet.invFun))
    (haltList M.tm ((eb (f a)).map M.outputAlphabet.invFun))
    hout.evals_in_steps M.tm.k₁
  have hdst : ((haltList M.tm ((eb (f a)).map M.outputAlphabet.invFun)).stk M.tm.k₁).length =
      (eb (f a)).length := by
    simp [haltList]
  have hsrc_all : ∀ k, ((initList M.tm ((ea a).map M.inputAlphabet.invFun)).stk k).length ≤
      (ea a).length := by
    intro k
    simp only [initList]
    split_ifs with h
    · subst h; simp
    · simp
  have hsrc := hsrc_all M.tm.k₁
  rw [hdst] at hlen
  have hstep : hout.steps * tmPushBound M.tm ≤ M.time.eval (ea a).length * tmPushBound M.tm :=
    Nat.mul_le_mul_right _ hout.steps_le_m
  omega

/- ### 4. Stack-update and sub-machine embedding lemmas -/

private def sumStk {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) :
    ∀ k : K₁ ⊕ K₂, List (Sum.elim Γ₁ Γ₂ k)
  | .inl k => S₁ k
  | .inr k => S₂ k

@[simp] private lemma sumStk_inl {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₁) :
    sumStk S₁ S₂ (Sum.inl k) = S₁ k := rfl

@[simp] private lemma sumStk_inr {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₂) :
    sumStk S₁ S₂ (Sum.inr k) = S₂ k := rfl

private lemma update_sum_elim_inl {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq (K₁ ⊕ K₂)]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₁) (v : List (Γ₁ k)) :
    Function.update (sumStk S₁ S₂) (Sum.inl k) v = sumStk (Function.update S₁ k v) S₂ := by
  funext x
  cases x with
  | inl k' =>
    by_cases h : k' = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]
  | inr k' =>
    simp [Function.update]

private lemma update_sum_elim_inr {K₁ K₂ : Type} [DecidableEq K₂] [DecidableEq (K₁ ⊕ K₂)]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₂) (v : List (Γ₂ k)) :
    Function.update (sumStk S₁ S₂) (Sum.inr k) v = sumStk S₁ (Function.update S₂ k v) := by
  funext x
  cases x with
  | inl k' =>
    simp [Function.update]
  | inr k' =>
    by_cases h : k' = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

private def embedStmtLeft {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    {Λ₁ Λ₂ σ₁ σ₂ : Type} (next : Λ₂) :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt (Sum.elim Γ₁ Γ₂) (Sum Λ₁ Λ₂) (σ₁ × σ₂)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (embedStmtLeft next q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (embedStmtLeft next q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (embedStmtLeft next q)
  | .load f q => .load (fun v => (f v.1, v.2)) (embedStmtLeft next q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (embedStmtLeft next q₁) (embedStmtLeft next q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr next)

private lemma stepAux_embedStmtLeft {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (next : Λ₂) (q : TM2.Stmt Γ₁ Λ₁ σ₁) (v₁ : σ₁) (v₂ : σ₂)
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (embedStmtLeft next q) (v₁, v₂) (sumStk S₁ S₂) =
      let c := TM2.stepAux q v₁ S₁
      ⟨match c.l with | some l => some (Sum.inl l) | none => some (Sum.inr next),
        (c.var, v₂), sumStk c.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
    simp only [embedStmtLeft, TM2.stepAux]
    exact (congrArg (TM2.stepAux (embedStmtLeft next q) (v₁, v₂))
      (update_sum_elim_inl S₁ S₂ k (f v₁ :: S₁ k))).trans
      (ih v₁ (Function.update S₁ k (f v₁ :: S₁ k)))
  | peek k f q ih =>
    simp only [embedStmtLeft, TM2.stepAux]
    exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
    simp only [embedStmtLeft, TM2.stepAux]
    exact (congrArg (TM2.stepAux (embedStmtLeft next q) (f v₁ (S₁ k).head?, v₂))
      (update_sum_elim_inl S₁ S₂ k (S₁ k).tail)).trans
      (ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail))
  | load f q ih =>
    simp only [embedStmtLeft, TM2.stepAux]
    exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [embedStmtLeft, TM2.stepAux]
    cases f v₁
    · exact ih₂ v₁ S₁
    · exact ih₁ v₁ S₁
  | goto f =>
    simp [embedStmtLeft, TM2.stepAux]
  | halt =>
    simp [embedStmtLeft, TM2.stepAux]

private lemma embedLeft_iterate {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (M₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁)
    (M : Sum Λ₁ Λ₂ → TM2.Stmt (Sum.elim Γ₁ Γ₂) (Sum Λ₁ Λ₂) (σ₁ × σ₂))
    (next : Λ₂) (hM : ∀ l, M (Sum.inl l) = embedStmtLeft next (M₁ l))
    (v₂ : σ₂) (S₂ : ∀ k, List (Γ₂ k)) (steps : ℕ) :
    ∀ (c₀ c₁ : TM2.Cfg Γ₁ Λ₁ σ₁),
      (flip bind (TM2.step M₁))^[steps] (some c₀) = some c₁ →
      (flip bind (TM2.step M))^[steps]
        (some ⟨match c₀.l with | some l => some (Sum.inl l) | none => some (Sum.inr next),
          (c₀.var, v₂), sumStk c₀.stk S₂⟩) =
      some ⟨match c₁.l with | some l => some (Sum.inl l) | none => some (Sum.inr next),
        (c₁.var, v₂), sumStk c₁.stk S₂⟩ := by
  induction steps with
  | zero =>
    intro c₀ c₁ h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    intro c₀ c₁ h
    rw [Function.iterate_succ_apply] at h ⊢
    dsimp only [flip, bind, Option.bind] at h ⊢
    cases c₀ with
    | mk l v S =>
      cases l with
      | none =>
        dsimp only [TM2.step] at h
        have hnone : ∀ m, (flip Option.bind (TM2.step M₁))^[m] none = none := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
        rw [hnone] at h; cases h
      | some l₀ =>
        dsimp only [TM2.step] at h ⊢
        rw [hM l₀, stepAux_embedStmtLeft]
        exact ih (TM2.stepAux (M₁ l₀) v S) c₁ h

private def embedStmtMid {K₁ K₂ K₃ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Γ₃ : K₃ → Type}
    {Λ₁ Λ₂ Λ₃ σ₁ σ₂ σ₃ : Type} (next : Λ₃) :
    TM2.Stmt Γ₂ Λ₂ σ₂ →
      TM2.Stmt (Sum.elim Γ₁ (Sum.elim Γ₂ Γ₃)) (Sum Λ₁ (Sum Λ₂ Λ₃)) (σ₁ × (σ₂ × σ₃))
  | .push k f q =>
      .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (embedStmtMid next q)
  | .peek k f q =>
      .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, (f v.2.1 o, v.2.2))) (embedStmtMid next q)
  | .pop k f q =>
      .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, (f v.2.1 o, v.2.2))) (embedStmtMid next q)
  | .load f q =>
      .load (fun v => (v.1, (f v.2.1, v.2.2))) (embedStmtMid next q)
  | .branch f q₁ q₂ =>
      .branch (fun v => f v.2.1) (embedStmtMid next q₁) (embedStmtMid next q₂)
  | .goto f =>
      .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt =>
      .goto (fun _ => Sum.inr (Sum.inr next))

private lemma stepAux_embedStmtMid {K₁ K₂ K₃ : Type} [DecidableEq K₁] [DecidableEq K₂]
    [DecidableEq K₃] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Γ₃ : K₃ → Type}
    {Λ₁ Λ₂ Λ₃ σ₁ σ₂ σ₃ : Type}
    (next : Λ₃) (q : TM2.Stmt Γ₂ Λ₂ σ₂) (v₁ : σ₁) (v₂ : σ₂) (v₃ : σ₃)
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (S₃ : ∀ k, List (Γ₃ k)) :
    TM2.stepAux (embedStmtMid next q) (v₁, (v₂, v₃)) (sumStk S₁ (sumStk S₂ S₃)) =
      let c := TM2.stepAux q v₂ S₂
      ({ l := match c.l with
              | some l => some (Sum.inr (Sum.inl l))
              | none => some (Sum.inr (Sum.inr next))
         var := (v₁, (c.var, v₃))
         stk := sumStk S₁ (sumStk c.stk S₃) } :
        TM2.Cfg (Sum.elim Γ₁ (Sum.elim Γ₂ Γ₃)) (Sum Λ₁ (Sum Λ₂ Λ₃)) (σ₁ × (σ₂ × σ₃))) := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
    simp only [embedStmtMid, TM2.stepAux]
    have hupd : Function.update (sumStk S₁ (sumStk S₂ S₃)) (Sum.inr (Sum.inl k)) (f v₂ :: S₂ k) =
        sumStk S₁ (sumStk (Function.update S₂ k (f v₂ :: S₂ k)) S₃) :=
      (update_sum_elim_inr S₁ (sumStk S₂ S₃) (Sum.inl k) (f v₂ :: S₂ k)).trans
        (congrArg (sumStk S₁) (update_sum_elim_inl S₂ S₃ k (f v₂ :: S₂ k)))
    exact (congrArg (TM2.stepAux (embedStmtMid next q) (v₁, (v₂, v₃))) hupd).trans
      (ih v₂ (Function.update S₂ k (f v₂ :: S₂ k)))
  | peek k f q ih =>
    simp only [embedStmtMid, TM2.stepAux]
    exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
    simp only [embedStmtMid, TM2.stepAux]
    have hupd : Function.update (sumStk S₁ (sumStk S₂ S₃)) (Sum.inr (Sum.inl k)) (S₂ k).tail =
        sumStk S₁ (sumStk (Function.update S₂ k (S₂ k).tail) S₃) :=
      (update_sum_elim_inr S₁ (sumStk S₂ S₃) (Sum.inl k) (S₂ k).tail).trans
        (congrArg (sumStk S₁) (update_sum_elim_inl S₂ S₃ k (S₂ k).tail))
    exact (congrArg (TM2.stepAux (embedStmtMid next q) (v₁, (f v₂ (S₂ k).head?, v₃))) hupd).trans
      (ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail))
  | load f q ih =>
    simp only [embedStmtMid, TM2.stepAux]
    exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [embedStmtMid, TM2.stepAux]
    cases f v₂
    · exact ih₂ v₂ S₂
    · exact ih₁ v₂ S₂
  | goto f =>
    simp [embedStmtMid, TM2.stepAux]
  | halt =>
    simp [embedStmtMid, TM2.stepAux]

private lemma embedMid_iterate {K₁ K₂ K₃ : Type} [DecidableEq K₁] [DecidableEq K₂] [DecidableEq K₃]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Γ₃ : K₃ → Type} {Λ₁ Λ₂ Λ₃ σ₁ σ₂ σ₃ : Type}
    (M₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂)
    (M : Sum Λ₁ (Sum Λ₂ Λ₃) →
      TM2.Stmt (Sum.elim Γ₁ (Sum.elim Γ₂ Γ₃)) (Sum Λ₁ (Sum Λ₂ Λ₃)) (σ₁ × (σ₂ × σ₃)))
    (next : Λ₃) (hM : ∀ l, M (Sum.inr (Sum.inl l)) = embedStmtMid next (M₂ l))
    (v₁ : σ₁) (v₃ : σ₃) (S₁ : ∀ k, List (Γ₁ k)) (S₃ : ∀ k, List (Γ₃ k)) (steps : ℕ) :
    ∀ (c₀ c₁ : TM2.Cfg Γ₂ Λ₂ σ₂),
      (flip bind (TM2.step M₂))^[steps] (some c₀) = some c₁ →
      (flip bind (TM2.step M))^[steps]
        (some ⟨match c₀.l with
            | some l => some (Sum.inr (Sum.inl l))
            | none => some (Sum.inr (Sum.inr next)),
          (v₁, (c₀.var, v₃)), sumStk S₁ (sumStk c₀.stk S₃)⟩) =
      some ⟨match c₁.l with
          | some l => some (Sum.inr (Sum.inl l))
          | none => some (Sum.inr (Sum.inr next)),
        (v₁, (c₁.var, v₃)), sumStk S₁ (sumStk c₁.stk S₃)⟩ := by
  induction steps with
  | zero =>
    intro c₀ c₁ h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    intro c₀ c₁ h
    rw [Function.iterate_succ_apply] at h ⊢
    dsimp only [flip, bind, Option.bind] at h ⊢
    cases c₀ with
    | mk l v S =>
      cases l with
      | none =>
        dsimp only [TM2.step] at h
        have hnone : ∀ m, (flip Option.bind (TM2.step M₂))^[m] none = none := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
        rw [hnone] at h; cases h
      | some l₀ =>
        dsimp only [TM2.step] at h ⊢
        rw [hM l₀, stepAux_embedStmtMid]
        exact ih (TM2.stepAux (M₂ l₀) v S) c₁ h

/- ### 5. Generic loop combinators (revMap, delimLoop, undelimLoop, dupLoop) -/

/-- A 1-label loop popping `src`, mapping through `Bool` via `g` and `h`, pushing onto `dst`. -/
private def revMapStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (src dst : K) (g : Γ src → Bool) (h : Bool → Γ dst) (lbl next : Λ)
    (setB : σ → Option Bool → σ) (getB : σ → Option Bool) :
    TM2.Stmt Γ Λ σ :=
  .pop src (fun v o => setB v (o.map g))
    (.branch (fun v => (getB v).isSome)
      (.push dst (fun v => h ((getB v).getD false)) (.goto fun _ => lbl))
      (.goto fun _ => next))

private def revMap_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (src dst : K) (hne : src ≠ dst)
    (g : Γ src → Bool) (h : Bool → Γ dst) (lbl next : Λ)
    (setB : σ → Option Bool → σ) (getB : σ → Option Bool)
    (hget : ∀ v o, getB (setB v o) = o)
    (hset : ∀ v o₁ o₂, setB (setB v o₁) o₂ = setB v o₂)
    (hM : M lbl = revMapStmt src dst g h lbl next setB getB)
    (S : ∀ k, List (Γ k)) :
    ∀ (l : List (Γ src)) (acc : List (Γ dst)) (v₀ : σ),
      S src = l → S dst = acc →
      EvalsToInTime (TM2.step M) ⟨some lbl, v₀, S⟩
        (some ⟨some next, setB v₀ none,
          Function.update (Function.update S src []) dst (l.reverse.map (h ∘ g) ++ acc)⟩)
        (l.length + 1) := by
  intro l
  induction l generalizing S with
  | nil =>
    intro acc v₀ hsrc hdst
    apply evalsToInTime_step
    simp only [TM2.step, hM, revMapStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil,
      Option.map_none, hget, Option.isSome_none, Bool.cond_false, List.reverse_nil, List.map_nil,
      List.nil_append]
    congr 2
    funext k
    by_cases hk1 : k = dst
    · subst hk1; simp [hdst, Function.update_of_ne hne.symm]
    · by_cases hk2 : k = src
      · subst hk2; simp [Function.update_of_ne hk1, hsrc]
      · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
  | cons x xs ih =>
    intro acc v₀ hsrc hdst
    let S' := Function.update (Function.update S src xs) dst (h (g x) :: acc)
    have hstep : TM2.step M ⟨some lbl, v₀, S⟩ = some ⟨some lbl, setB v₀ (some (g x)), S'⟩ := by
      simp only [TM2.step, hM, revMapStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons,
        Option.map_some, hget, Option.isSome_some, Bool.cond_true, Option.getD_some]
      congr 2
      funext k
      by_cases hk1 : k = dst
      · subst hk1; simp [S', hdst, Function.update_of_ne hne.symm]
      · by_cases hk2 : k = src
        · subst hk2; simp [S', Function.update_of_ne hk1]
        · simp [S', Function.update_of_ne hk1, Function.update_of_ne hk2]
    have hrest := ih (S := S') (h (g x) :: acc) (setB v₀ (some (g x)))
      (by simp [S', Function.update_of_ne hne]) (by simp [S'])
    have hcomb := evalsToInTime_trans' (evalsToInTime_step hstep) hrest
    rw [hset] at hcomb
    have hupd : Function.update (Function.update S' src []) dst
        (xs.reverse.map (h ∘ g) ++ h (g x) :: acc) =
        Function.update (Function.update S src []) dst ((x :: xs).reverse.map (h ∘ g) ++ acc) := by
      funext k
      by_cases hk1 : k = dst
      · subst hk1
        simp only [Function.update_self, List.reverse_cons, List.map_append, List.map_singleton,
          List.append_assoc, List.singleton_append, Function.comp_apply]
      · by_cases hk2 : k = src
        · subst hk2; simp [Function.update_of_ne hk1]
        · simp [S', Function.update_of_ne hk1, Function.update_of_ne hk2]
    rw [hupd] at hcomb
    exact evalsToInTime_mono hcomb (by simp; omega)

/-- A 1-label loop popping `src` (holding `l.reverse`) and pushing `b` then `true` onto `dst`. -/
private def delimLoopStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (src dst : K) (hsrc : Γ src = Bool) (hdst : Γ dst = Bool) (lbl next : Λ)
    (setB : σ → Option Bool → σ) (getB : σ → Option Bool) :
    TM2.Stmt Γ Λ σ :=
  .pop src (fun v o => setB v (o.map (cast hsrc)))
    (.branch (fun v => (getB v).isSome)
      (.push dst (fun v => cast hdst.symm ((getB v).getD false))
        (.push dst (fun _ => cast hdst.symm true) (.goto fun _ => lbl)))
      (.goto fun _ => next))

private def delimLoop_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (src dst : K) (hne : src ≠ dst)
    (hsrc : Γ src = Bool) (hdst : Γ dst = Bool) (lbl next : Λ)
    (setB : σ → Option Bool → σ) (getB : σ → Option Bool)
    (hget : ∀ v o, getB (setB v o) = o)
    (hset : ∀ v o₁ o₂, setB (setB v o₁) o₂ = setB v o₂)
    (hM : M lbl = delimLoopStmt src dst hsrc hdst lbl next setB getB)
    (S : ∀ k, List (Γ k)) :
    ∀ (r acc : List Bool) (v₀ : σ),
      S src = r.map (cast hsrc.symm) → S dst = acc.map (cast hdst.symm) →
      EvalsToInTime (TM2.step M) ⟨some lbl, v₀, S⟩
        (some ⟨some next, setB v₀ none,
          Function.update (Function.update S src []) dst
            ((prependPairs r acc).map (cast hdst.symm))⟩)
        (r.length + 1) := by
  intro r
  induction r generalizing S with
  | nil =>
    intro acc v₀ hs hd
    apply evalsToInTime_step
    simp only [TM2.step, hM, delimLoopStmt, TM2.stepAux, hs, List.map_nil, List.head?_nil,
      List.tail_nil, Option.map_none, hget, Option.isSome_none, Bool.cond_false, prependPairs]
    congr 2
    funext k
    by_cases hk1 : k = dst
    · subst hk1; simp [hd, Function.update_of_ne hne.symm]
    · by_cases hk2 : k = src
      · subst hk2; simp [Function.update_of_ne hk1, hs]
      · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
  | cons b r ih =>
    intro acc v₀ hs hd
    let S' := Function.update (Function.update S src (r.map (cast hsrc.symm))) dst
      ((true :: b :: acc).map (cast hdst.symm))
    have hcast : cast hsrc (cast hsrc.symm b) = b := by
      have : ∀ {α β : Type} (h : α = β) (x : β), cast h (cast h.symm x) = x := by rintro _ _ rfl _; rfl
      exact this hsrc b
    have hstep : TM2.step M ⟨some lbl, v₀, S⟩ = some ⟨some lbl, setB v₀ (some b), S'⟩ := by
      simp only [TM2.step, hM, delimLoopStmt, TM2.stepAux, hs, List.map_cons, List.head?_cons,
        List.tail_cons, Option.map_some, hcast, hget, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      congr 2
      funext k
      by_cases hk1 : k = dst
      · subst hk1; simp [S', hd, Function.update_of_ne hne.symm]
      · by_cases hk2 : k = src
        · subst hk2; simp [S', Function.update_of_ne hk1]
        · simp [S', Function.update_of_ne hk1, Function.update_of_ne hk2]
    have hrest := ih (S := S') (true :: b :: acc) (setB v₀ (some b))
      (by simp [S', Function.update_of_ne hne]) (by simp [S'])
    have hcomb := evalsToInTime_trans' (evalsToInTime_step hstep) hrest
    rw [hset] at hcomb
    have hupd : Function.update (Function.update S' src []) dst
        ((prependPairs r (true :: b :: acc)).map (cast hdst.symm)) =
        Function.update (Function.update S src []) dst
          ((prependPairs (b :: r) acc).map (cast hdst.symm)) := by
      funext k
      by_cases hk1 : k = dst
      · subst hk1; simp [prependPairs]
      · by_cases hk2 : k = src
        · subst hk2; simp [Function.update_of_ne hk1]
        · simp [S', Function.update_of_ne hk1, Function.update_of_ne hk2]
    rw [hupd] at hcomb
    exact evalsToInTime_mono hcomb (by simp; omega)

/- ### 6. Composition of two `TM2ComputableInPolyTime` machines -/

private inductive CompExtraΛ
  | inToTmp | tmpToM1 | m1ToTmp | tmpToM2 | m2ToTmp | tmpToOut | finish
  deriving DecidableEq

private noncomputable instance : Fintype CompExtraΛ :=
  Fintype.ofInjective (fun x : CompExtraΛ => match x with
    | .inToTmp => (0 : Fin 7) | .tmpToM1 => 1 | .m1ToTmp => 2 | .tmpToM2 => 3
    | .m2ToTmp => 4 | .tmpToOut => 5 | .finish => 6)
    (fun a b h => by cases a <;> cases b <;> simp at h <;> rfl)

private noncomputable def compTM2 {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ}
    (M₁ : TM2ComputableInPolyTime ea eb f)
    (M₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  letI := M₁.tm.kDecidableEq
  letI := M₁.tm.kFin
  letI := M₁.tm.ΛFin
  letI := M₁.tm.σFin
  letI := M₂.tm.kDecidableEq
  letI := M₂.tm.kFin
  letI := M₂.tm.ΛFin
  letI := M₂.tm.σFin
  let K := Sum M₁.tm.K (Sum M₂.tm.K (Fin 2))
  let Γ : K → Type := Sum.elim M₁.tm.Γ (Sum.elim M₂.tm.Γ (fun _ => Bool))
  let Λ := Sum M₁.tm.Λ (Sum M₂.tm.Λ CompExtraΛ)
  let σ := M₁.tm.σ × (M₂.tm.σ × Option Bool)
  let kInOut : K := Sum.inr (Sum.inr 0)
  let kTmp : K := Sum.inr (Sum.inr 1)
  let k1In : K := Sum.inl M₁.tm.k₀
  let k1Out : K := Sum.inl M₁.tm.k₁
  let k2In : K := Sum.inr (Sum.inl M₂.tm.k₀)
  let k2Out : K := Sum.inr (Sum.inl M₂.tm.k₁)
  let initVar : σ := (M₁.tm.initialState, (M₂.tm.initialState, none))
  let setB : σ → Option Bool → σ := fun v o => (v.1, (v.2.1, o))
  let getB : σ → Option Bool := fun v => v.2.2
  let prog : Λ → TM2.Stmt Γ Λ σ
    | .inl l => embedStmtLeft (Sum.inr CompExtraΛ.m1ToTmp) (M₁.tm.m l)
    | .inr (.inl l) => embedStmtMid CompExtraΛ.m2ToTmp (M₂.tm.m l)
    | .inr (.inr .inToTmp) =>
        revMapStmt kInOut kTmp id id
          (Sum.inr (Sum.inr .inToTmp)) (Sum.inr (Sum.inr .tmpToM1)) setB getB
    | .inr (.inr .tmpToM1) =>
        revMapStmt kTmp k1In id M₁.inputAlphabet.invFun
          (Sum.inr (Sum.inr .tmpToM1)) (Sum.inl M₁.tm.main) setB getB
    | .inr (.inr .m1ToTmp) =>
        revMapStmt k1Out kTmp M₁.outputAlphabet.toFun id
          (Sum.inr (Sum.inr .m1ToTmp)) (Sum.inr (Sum.inr .tmpToM2)) setB getB
    | .inr (.inr .tmpToM2) =>
        revMapStmt kTmp k2In id M₂.inputAlphabet.invFun
          (Sum.inr (Sum.inr .tmpToM2)) (Sum.inr (Sum.inl M₂.tm.main)) setB getB
    | .inr (.inr .m2ToTmp) =>
        revMapStmt k2Out kTmp M₂.outputAlphabet.toFun id
          (Sum.inr (Sum.inr .m2ToTmp)) (Sum.inr (Sum.inr .tmpToOut)) setB getB
    | .inr (.inr .tmpToOut) =>
        revMapStmt kTmp kInOut id id
          (Sum.inr (Sum.inr .tmpToOut)) (Sum.inr (Sum.inr .finish)) setB getB
    | .inr (.inr .finish) =>
        .load (fun _ => initVar) .halt
  let tm : FinTM2 :=
    { K := K
      k₀ := kInOut
      k₁ := kInOut
      Γ := Γ
      Λ := Λ
      main := Sum.inr (Sum.inr .inToTmp)
      σ := σ
      initialState := initVar
      Γk₀Fin := Bool.fintype
      m := prog }
  let C₁ := tmPushBound M₁.tm
  let C₂ := tmPushBound M₂.tm
  let pLen1 : Polynomial ℕ := Polynomial.X + M₁.time * Polynomial.C C₁
  let pTime2 : Polynomial ℕ := M₂.time.comp pLen1
  let pLen2 : Polynomial ℕ := pLen1 + pTime2 * Polynomial.C C₂
  let totalPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + M₁.time +
    Polynomial.C 2 * pLen1 + pTime2 + Polynomial.C 2 * pLen2 + Polynomial.C 10
  refine
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := totalPoly
      outputsFun := fun a => ?_ }
  let l₀ : List Bool := ea a
  let l₁ : List Bool := eb (f a)
  let l₂ : List Bool := ec (g (f a))
  have hlen1 : l₁.length ≤ pLen1.eval l₀.length := by
    simpa [pLen1, l₀, l₁, C₁] using tm2_output_length_bound M₁ a
  have htime2 : M₂.time.eval l₁.length ≤ pTime2.eval l₀.length := by
    simpa [pTime2, Polynomial.eval_comp] using poly_eval_mono M₂.time hlen1
  have hlen2 : l₂.length ≤ pLen2.eval l₀.length := by
    have h : l₂.length ≤ l₁.length + M₂.time.eval l₁.length * C₂ :=
      tm2_output_length_bound M₂ (f a)
    have h2 : M₂.time.eval l₁.length * C₂ ≤ pTime2.eval l₀.length * C₂ :=
      Nat.mul_le_mul_right C₂ htime2
    simp only [pLen2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  let e1 : ∀ k : M₁.tm.K, List (M₁.tm.Γ k) := fun _ => []
  let e2 : ∀ k : M₂.tm.K, List (M₂.tm.Γ k) := fun _ => []
  let eExt : ∀ _ : Fin 2, List Bool := fun _ => []
  -- Step 1: inToTmp
  change EvalsToInTime (TM2.step prog)
    (initList tm (l₀.map (Equiv.refl Bool).invFun))
    (some (haltList tm (l₂.map (Equiv.refl Bool).invFun)))
    (totalPoly.eval l₀.length)
  have hInit : initList tm (l₀.map (Equiv.refl Bool).invFun) =
      ⟨some (Sum.inr (Sum.inr .inToTmp)), initVar,
        sumStk e1 (sumStk e2 (Function.update eExt 0 l₀))⟩ := by
    simp only [initList, tm, kInOut]
    congr 1; funext k
    rcases k with k1 | (k2 | i)
    · simp [e1]; rfl
    · simp [e2]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, eExt, Function.update]; simp [List.map_id]; rfl
      · dsimp [Γ, Sum.elim, eExt, Function.update]; simp
        intro h; injection h with h; injection h with h; exact absurd h (by decide)
  rw [hInit]
  have h1_raw := revMap_evals prog kInOut kTmp
    (by intro h; injection h with h; injection h with h; exact absurd h (by decide)) id id
    (Sum.inr (Sum.inr .inToTmp)) (Sum.inr (Sum.inr .tmpToM1)) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk e1 (sumStk e2 (Function.update eExt 0 l₀))) l₀ [] initVar
    (by simp [kInOut, Function.update]; rfl) (by simp [kTmp, eExt, Function.update]; rfl)
  have h1 := evalsToInTime_eq_target h1_raw
    (some ⟨some (Sum.inr (Sum.inr .tmpToM1)), setB initVar none,
      sumStk e1 (sumStk e2 (Function.update eExt 1 l₀.reverse))⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · simp [kInOut, kTmp, e1, Function.update]; rfl
    · simp [kInOut, kTmp, e2, Function.update]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, kInOut, kTmp, eExt, Function.update]
        split_ifs with h
        · injection h with h; injection h with h; exact absurd h (by decide)
        · rfl
      · dsimp [Γ, Sum.elim, kInOut, kTmp, eExt, Function.update]; simp; exact List.append_nil _)
  -- Step 2: tmpToM1
  have h2_raw := revMap_evals prog kTmp k1In (by simp [kTmp, k1In]) id M₁.inputAlphabet.invFun
    (Sum.inr (Sum.inr .tmpToM1)) (Sum.inl M₁.tm.main) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk e1 (sumStk e2 (Function.update eExt 1 l₀.reverse))) l₀.reverse [] (setB initVar none)
    (by simp [kTmp, Function.update]; rfl) (by simp [k1In, e1]; rfl)
  have h2 := evalsToInTime_eq_target h2_raw
    (some ⟨some (Sum.inl M₁.tm.main), setB (setB initVar none) none,
      sumStk (initList M₁.tm (l₀.map M₁.inputAlphabet.invFun)).stk (sumStk e2 eExt)⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · by_cases hk : k1 = M₁.tm.k₀
      · subst hk; dsimp [Γ, Sum.elim, kTmp, k1In, initList, Function.update]; simp; exact List.append_nil _
      · dsimp [Γ, Sum.elim, kTmp, k1In, initList, e1, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; exact absurd h₁ hk) | exact absurd h₂ hk
    · simp [kTmp, k1In, e2, Function.update]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, kTmp, k1In, eExt, Function.update]; simp
        intro h; injection h with h; injection h with h; exact absurd h (by decide)
      · dsimp [Γ, Sum.elim, kTmp, k1In, eExt, Function.update])
  -- Step 3: run M₁
  have hM1out := M₁.outputsFun a
  have h3_iter := embedLeft_iterate M₁.tm.m prog (Sum.inr CompExtraΛ.m1ToTmp) (fun _ => rfl)
    (M₂.tm.initialState, none) (sumStk e2 eExt) hM1out.steps
    (initList M₁.tm (l₀.map M₁.inputAlphabet.invFun))
    (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)) hM1out.evals_in_steps
  have h3 : EvalsToInTime (TM2.step prog)
      ⟨some (Sum.inl M₁.tm.main), setB (setB initVar none) none,
        sumStk (initList M₁.tm (l₀.map M₁.inputAlphabet.invFun)).stk (sumStk e2 eExt)⟩
      (some ⟨some (Sum.inr (Sum.inr .m1ToTmp)), initVar,
        sumStk (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)).stk (sumStk e2 eExt)⟩)
      (M₁.time.eval l₀.length) :=
    ⟨⟨hM1out.steps, by simpa [initList, haltList, initVar, setB] using h3_iter⟩, hM1out.steps_le_m⟩
  -- Step 4: m1ToTmp
  have h4_raw := revMap_evals prog k1Out kTmp (by simp [k1Out, kTmp]) M₁.outputAlphabet.toFun id
    (Sum.inr (Sum.inr .m1ToTmp)) (Sum.inr (Sum.inr .tmpToM2)) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)).stk (sumStk e2 eExt))
    (l₁.map M₁.outputAlphabet.invFun) [] initVar
    (by simp [k1Out, haltList]; rfl) (by simp [kTmp, eExt]; rfl)
  have h4 := evalsToInTime_eq_target h4_raw
    (some ⟨some (Sum.inr (Sum.inr .tmpToM2)), setB initVar none,
      sumStk e1 (sumStk e2 (Function.update eExt 1 l₁.reverse))⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · by_cases hk : k1 = M₁.tm.k₁
      · subst hk; dsimp [Γ, Sum.elim, k1Out, kTmp, e1, Function.update]; simp
      · dsimp [Γ, Sum.elim, k1Out, kTmp, haltList, e1, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; exact absurd h₁ hk) | exact absurd h₂ hk
    · simp [k1Out, kTmp, e2, Function.update]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, k1Out, kTmp, eExt, Function.update]
        split_ifs with h
        · injection h with h; injection h with h; exact absurd h (by decide)
        · rfl
      · dsimp [Γ, Sum.elim, k1Out, kTmp, eExt, Function.update]
        simp [← List.map_reverse, List.map_map]; exact List.append_nil _)
  -- Step 5: tmpToM2
  have h5_raw := revMap_evals prog kTmp k2In
    (by intro h; injection h with h; cases h) id M₂.inputAlphabet.invFun
    (Sum.inr (Sum.inr .tmpToM2)) (Sum.inr (Sum.inl M₂.tm.main)) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk e1 (sumStk e2 (Function.update eExt 1 l₁.reverse))) l₁.reverse [] (setB initVar none)
    (by simp [kTmp, Function.update]; rfl) (by simp [k2In, e2]; rfl)
  have h5 := evalsToInTime_eq_target h5_raw
    (some ⟨some (Sum.inr (Sum.inl M₂.tm.main)), setB (setB initVar none) none,
      sumStk e1 (sumStk (initList M₂.tm (l₁.map M₂.inputAlphabet.invFun)).stk eExt)⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · simp [kTmp, k2In, e1, Function.update]; rfl
    · by_cases hk : k2 = M₂.tm.k₀
      · subst hk; dsimp [Γ, Sum.elim, kTmp, k2In, initList, Function.update]; simp; exact List.append_nil _
      · dsimp [Γ, Sum.elim, kTmp, k2In, initList, e2, Function.update]
        split_ifs with h₁ h₂ <;>
          first | rfl | exact absurd h₁ hk | exact absurd h₂ hk |
            (injection h₁ with h₁; first | (cases h₁; done) | (injection h₁ with h₁; exact absurd h₁ hk)) |
            (injection h₂ with h₂; first | (cases h₂; done) | (injection h₂ with h₂; exact absurd h₂ hk))
    · fin_cases i
      · dsimp [Γ, Sum.elim, kTmp, k2In, eExt, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; cases h₁) |
          (injection h₂ with h₂; injection h₂ with h₂; exact absurd h₂ (by decide))
      · dsimp [Γ, Sum.elim, kTmp, k2In, eExt, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; cases h₁) | exact absurd rfl h₂)
  -- Step 6: run M₂
  have hM2out := M₂.outputsFun (f a)
  have h6_iter := embedMid_iterate M₂.tm.m prog CompExtraΛ.m2ToTmp (fun _ => rfl)
    M₁.tm.initialState none e1 eExt hM2out.steps
    (initList M₂.tm (l₁.map M₂.inputAlphabet.invFun))
    (haltList M₂.tm (l₂.map M₂.outputAlphabet.invFun)) hM2out.evals_in_steps
  have h6 : EvalsToInTime (TM2.step prog)
      ⟨some (Sum.inr (Sum.inl M₂.tm.main)), setB (setB initVar none) none,
        sumStk e1 (sumStk (initList M₂.tm (l₁.map M₂.inputAlphabet.invFun)).stk eExt)⟩
      (some ⟨some (Sum.inr (Sum.inr .m2ToTmp)), initVar,
        sumStk e1 (sumStk (haltList M₂.tm (l₂.map M₂.outputAlphabet.invFun)).stk eExt)⟩)
      (M₂.time.eval l₁.length) :=
    ⟨⟨hM2out.steps, by simpa [initList, haltList, initVar, setB] using h6_iter⟩, hM2out.steps_le_m⟩
  -- Step 7: m2ToTmp
  have h7_raw := revMap_evals prog k2Out kTmp
    (by intro h; injection h with h; cases h) M₂.outputAlphabet.toFun id
    (Sum.inr (Sum.inr .m2ToTmp)) (Sum.inr (Sum.inr .tmpToOut)) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk e1 (sumStk (haltList M₂.tm (l₂.map M₂.outputAlphabet.invFun)).stk eExt))
    (l₂.map M₂.outputAlphabet.invFun) [] initVar
    (by simp [k2Out, haltList]; rfl) (by simp [kTmp, eExt]; rfl)
  have h7 := evalsToInTime_eq_target h7_raw
    (some ⟨some (Sum.inr (Sum.inr .tmpToOut)), setB initVar none,
      sumStk e1 (sumStk e2 (Function.update eExt 1 l₂.reverse))⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · simp [k2Out, kTmp, e1, Function.update]; rfl
    · by_cases hk : k2 = M₂.tm.k₁
      · subst hk
        dsimp [Γ, Sum.elim, k2Out, kTmp, e2, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; cases h₁) | exact absurd rfl h₂
      · dsimp [Γ, Sum.elim, k2Out, kTmp, haltList, e2, Function.update]
        split_ifs with h₁ h₂ h₃ <;>
          first | rfl | (injection h₁ with h₁; cases h₁) |
            (injection h₂ with h₂; injection h₂ with h₂; exact absurd h₂ hk) | exact absurd h₃ hk
    · fin_cases i
      · dsimp [Γ, Sum.elim, k2Out, kTmp, eExt, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl |
          (injection h₁ with h₁; injection h₁ with h₁; exact absurd h₁ (by decide)) |
          (injection h₂ with h₂; cases h₂)
      · dsimp [Γ, Sum.elim, k2Out, kTmp, eExt, Function.update]
        simp [← List.map_reverse, List.map_map]; exact List.append_nil _)
  -- Step 8: tmpToOut
  have h8_raw := revMap_evals prog kTmp kInOut
    (by intro h; injection h with h; injection h with h; exact absurd h (by decide)) id id
    (Sum.inr (Sum.inr .tmpToOut)) (Sum.inr (Sum.inr .finish)) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk e1 (sumStk e2 (Function.update eExt 1 l₂.reverse))) l₂.reverse [] (setB initVar none)
    (by simp [kTmp, Function.update]; rfl) (by simp [kInOut, eExt, Function.update]; rfl)
  have h8 := evalsToInTime_eq_target h8_raw
    (some ⟨some (Sum.inr (Sum.inr .finish)), setB (setB initVar none) none,
      (haltList tm (l₂.map (Equiv.refl Bool).invFun)).stk⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · simp [kTmp, kInOut, haltList, tm, e1, Function.update]; rfl
    · simp [kTmp, kInOut, haltList, tm, e2, Function.update]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, kTmp, kInOut, haltList, tm, eExt, Function.update]
        simp [List.map_id]; exact List.append_nil _
      · dsimp [Γ, Sum.elim, kTmp, kInOut, haltList, tm, eExt, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; injection h₁ with h₁; exact absurd h₁ (by decide)) | (injection h₂ with h₂; injection h₂ with h₂; exact absurd h₂ (by decide)))
  -- Step 9: finish
  have h9 : EvalsToInTime (TM2.step prog)
      ⟨some (Sum.inr (Sum.inr .finish)), setB (setB initVar none) none,
        (haltList tm (l₂.map (Equiv.refl Bool).invFun)).stk⟩
      (some (haltList tm (l₂.map (Equiv.refl Bool).invFun))) 1 := by
    apply evalsToInTime_step
    rfl
  have hall := evalsToInTime_trans' h1
    (evalsToInTime_trans' h2
      (evalsToInTime_trans' h3
        (evalsToInTime_trans' h4
          (evalsToInTime_trans' h5
            (evalsToInTime_trans' h6
              (evalsToInTime_trans' h7
                (evalsToInTime_trans' h8 h9)))))))
  refine evalsToInTime_mono hall ?_
  dsimp only [Γ, Sum.elim]
  simp only [List.length_reverse, List.length_map, totalPoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private lemma isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  rcases hf with ⟨M₁⟩
  rcases hg with ⟨M₂⟩
  exact ⟨compTM2 M₁ M₂⟩

/- ### 7. Pair left-map `(x, w) ↦ (f x, w)` -/

private inductive ProdLeftΛ
  | undelim | toM | fromM | delimEnd | delimLoop | finish
  deriving DecidableEq

private noncomputable instance : Fintype ProdLeftΛ :=
  Fintype.ofInjective (fun x : ProdLeftΛ => match x with
    | .undelim => (0 : Fin 6) | .toM => 1 | .fromM => 2
    | .delimEnd => 3 | .delimLoop => 4 | .finish => 5)
    (fun a b h => by cases a <;> cases b <;> simp at h <;> rfl)

private noncomputable def prodMapLeftTM2 {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β}
    (M : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := α))
      (BitstringEncoding.bitEncode (α := β)) f) :
    TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := α × γ))
      (BitstringEncoding.bitEncode (α := β × γ)) (fun p => (f p.1, p.2)) := by
  letI := M.tm.kDecidableEq
  letI := M.tm.kFin
  letI := M.tm.ΛFin
  letI := M.tm.σFin
  let K := Sum M.tm.K (Fin 2)
  let Γ : K → Type := Sum.elim M.tm.Γ (fun _ => Bool)
  let Λ := Sum M.tm.Λ ProdLeftΛ
  let σ := M.tm.σ × Option Bool
  let kInOut : K := Sum.inr 0
  let kTmp : K := Sum.inr 1
  let kMIn : K := Sum.inl M.tm.k₀
  let kMOut : K := Sum.inl M.tm.k₁
  let initVar : σ := (M.tm.initialState, none)
  let setB : σ → Option Bool → σ := fun v o => (v.1, o)
  let getB : σ → Option Bool := fun v => v.2
  let prog : Λ → TM2.Stmt Γ Λ σ
    | .inl l => embedStmtLeft ProdLeftΛ.fromM (M.tm.m l)
    | .inr .undelim =>
        .pop kInOut setB
          (.branch (fun v => (getB v).getD false)
            (.pop kInOut setB
              (.push kTmp (fun v => (getB v).getD false) (.goto fun _ => Sum.inr .undelim)))
            (.goto fun _ => Sum.inr .toM))
    | .inr .toM =>
        revMapStmt kTmp kMIn id M.inputAlphabet.invFun
          (Sum.inr .toM) (Sum.inl M.tm.main) setB getB
    | .inr .fromM =>
        revMapStmt kMOut kTmp M.outputAlphabet.toFun id
          (Sum.inr .fromM) (Sum.inr .delimEnd) setB getB
    | .inr .delimEnd =>
        .push kInOut (fun _ => false) (.goto fun _ => Sum.inr .delimLoop)
    | .inr .delimLoop =>
        delimLoopStmt kTmp kInOut rfl rfl (Sum.inr .delimLoop) (Sum.inr .finish) setB getB
    | .inr .finish =>
        .load (fun _ => initVar) .halt
  let tm : FinTM2 :=
    { K := K
      k₀ := kInOut
      k₁ := kInOut
      Γ := Γ
      Λ := Λ
      main := Sum.inr .undelim
      σ := σ
      initialState := initVar
      Γk₀Fin := Bool.fintype
      m := prog }
  let C := tmPushBound M.tm
  let pLen : Polynomial ℕ := Polynomial.X + M.time * Polynomial.C C
  let totalPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + M.time + Polynomial.C 2 * pLen + Polynomial.C 10
  refine
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := totalPoly
      outputsFun := fun p => ?_ }
  rcases p with ⟨x, w⟩
  let lx : List Bool := BitstringEncoding.bitEncode x
  let ly : List Bool := BitstringEncoding.bitEncode (f x)
  let lw : List Bool := BitstringEncoding.bitEncode w
  let lin : List Bool := BitstringEncoding.delimit lx ++ lw
  have hle_x : lx.length ≤ lin.length := by
    simp only [lin, List.length_append, BitstringEncoding.length_delimit]
    omega
  have htime_le : M.time.eval lx.length ≤ M.time.eval lin.length :=
    poly_eval_mono M.time hle_x
  have hly_le : ly.length ≤ pLen.eval lin.length := by
    have h1 : ly.length ≤ lx.length + M.time.eval lx.length * C :=
      tm2_output_length_bound M x
    have h2 : M.time.eval lx.length * C ≤ M.time.eval lin.length * C :=
      Nat.mul_le_mul_right C htime_le
    simp only [pLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  let eM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []
  let mkExt : List Bool → List Bool → (∀ _ : Fin 2, List Bool) :=
    fun a b i => if i = 0 then a else b
  change EvalsToInTime (TM2.step prog)
    (initList tm (lin.map (Equiv.refl Bool).invFun))
    (some (haltList tm ((BitstringEncoding.delimit ly ++ lw).map (Equiv.refl Bool).invFun)))
    (totalPoly.eval lin.length)
  have hInit : initList tm (lin.map (Equiv.refl Bool).invFun) =
      ⟨some (Sum.inr .undelim), initVar, sumStk eM (mkExt lin [])⟩ := by
    simp only [initList, tm, kInOut]
    congr 1; funext k
    rcases k with km | i
    · simp [eM]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, mkExt]; simp [List.map_id]; rfl
      · dsimp [Γ, Sum.elim, mkExt]; simp
        intro h; injection h with h; exact absurd h (by decide)
  rw [hInit]
  -- Step 1: undelim loop
  have hundelim : ∀ (l acc : List Bool) (v₀ : σ),
      EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr .undelim), v₀,
          sumStk eM (mkExt (BitstringEncoding.delimit l ++ lw) acc)⟩
        (some ⟨some (Sum.inr .toM), setB v₀ (some false),
          sumStk eM (mkExt lw (l.reverse ++ acc))⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
      intro acc v₀
      apply evalsToInTime_step
      dsimp only [TM2.step, prog, TM2.stepAux, BitstringEncoding.delimit, List.singleton_append,
        kInOut, sumStk, mkExt, getB, setB]
      simp only [↓reduceIte, Function.update, ↓reduceDIte]
      dsimp only [List.head?, List.tail, Option.getD, cond]
      simp only [List.reverse_nil, List.nil_append]
      congr 2; funext k
      rcases k with km | i
      · simp [eM, Function.update]; rfl
      · fin_cases i <;> (simp [Function.update]; try rfl)
    | cons b t ih =>
      intro acc v₀
      have hstep : TM2.step prog
          ⟨some (Sum.inr .undelim), v₀,
            sumStk eM (mkExt (BitstringEncoding.delimit (b :: t) ++ lw) acc)⟩ =
          some ⟨some (Sum.inr .undelim), setB v₀ (some b),
            sumStk eM (mkExt (BitstringEncoding.delimit t ++ lw) (b :: acc))⟩ := by
        dsimp only [TM2.step, prog, TM2.stepAux, BitstringEncoding.delimit, List.cons_append,
          kInOut, kTmp, sumStk, mkExt, getB, setB]
        simp only [↓reduceIte, Function.update, ↓reduceDIte]
        dsimp only [List.head?, List.tail, Option.getD, cond]
        congr 2; funext k
        rcases k with km | i
        · simp [eM, Function.update]; rfl
        · fin_cases i <;> (simp [Function.update]; try rfl)
      have hrest := ih (b :: acc) (setB v₀ (some b))
      have hcomb := evalsToInTime_trans' (evalsToInTime_step hstep) hrest
      have hvar : setB (setB v₀ (some b)) (some false) = setB v₀ (some false) := rfl
      rw [hvar] at hcomb
      have hrev : t.reverse ++ b :: acc = (b :: t).reverse ++ acc := by
        simp [List.reverse_cons]
      rw [hrev] at hcomb
      exact evalsToInTime_mono hcomb (by simp; omega)
  have h1 := hundelim lx [] initVar
  simp only [List.append_nil] at h1
  -- Step 2: toM
  have h2_raw := revMap_evals prog kTmp kMIn (by simp [kTmp, kMIn]) id M.inputAlphabet.invFun
    (Sum.inr .toM) (Sum.inl M.tm.main) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk eM (mkExt lw lx.reverse)) lx.reverse [] (setB initVar (some false))
    (by simp [kTmp, mkExt]; rfl) (by simp [kMIn, eM]; rfl)
  have h2 := evalsToInTime_eq_target h2_raw
    (some ⟨some (Sum.inl M.tm.main), setB (setB initVar (some false)) none,
      sumStk (initList M.tm (lx.map M.inputAlphabet.invFun)).stk (mkExt lw [])⟩) (by
    congr 2; funext k; rcases k with km | i
    · by_cases hk : km = M.tm.k₀
      · subst hk; dsimp [Γ, Sum.elim, kTmp, kMIn, initList, Function.update]; simp; exact List.append_nil _
      · dsimp [Γ, Sum.elim, kTmp, kMIn, initList, eM, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; exact absurd h₁ hk) | exact absurd h₂ hk
    · fin_cases i
      · dsimp [Γ, Sum.elim, kTmp, kMIn, mkExt, Function.update]; simp
        intro h; injection h with h; exact absurd h (by decide)
      · dsimp [Γ, Sum.elim, kTmp, kMIn, mkExt, Function.update])
  -- Step 3: run M
  have hMout := M.outputsFun x
  have h3_iter := embedLeft_iterate M.tm.m prog ProdLeftΛ.fromM (fun _ => rfl)
    none (mkExt lw []) hMout.steps
    (initList M.tm (lx.map M.inputAlphabet.invFun))
    (haltList M.tm (ly.map M.outputAlphabet.invFun)) hMout.evals_in_steps
  have h3 : EvalsToInTime (TM2.step prog)
      ⟨some (Sum.inl M.tm.main), setB (setB initVar (some false)) none,
        sumStk (initList M.tm (lx.map M.inputAlphabet.invFun)).stk (mkExt lw [])⟩
      (some ⟨some (Sum.inr .fromM), initVar,
        sumStk (haltList M.tm (ly.map M.outputAlphabet.invFun)).stk (mkExt lw [])⟩)
      (M.time.eval lx.length) :=
    ⟨⟨hMout.steps, by simpa [initList, haltList, initVar, setB] using h3_iter⟩, hMout.steps_le_m⟩
  -- Step 4: fromM
  have h4_raw := revMap_evals prog kMOut kTmp (by simp [kMOut, kTmp]) M.outputAlphabet.toFun id
    (Sum.inr .fromM) (Sum.inr .delimEnd) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk (haltList M.tm (ly.map M.outputAlphabet.invFun)).stk (mkExt lw []))
    (ly.map M.outputAlphabet.invFun) [] initVar
    (by simp [kMOut, haltList]; rfl) (by simp [kTmp, mkExt]; rfl)
  have h4 := evalsToInTime_eq_target h4_raw
    (some ⟨some (Sum.inr .delimEnd), setB initVar none, sumStk eM (mkExt lw ly.reverse)⟩) (by
    congr 2; funext k; rcases k with km | i
    · by_cases hk : km = M.tm.k₁
      · subst hk; dsimp [Γ, Sum.elim, kMOut, kTmp, eM, Function.update]; simp
      · dsimp [Γ, Sum.elim, kMOut, kTmp, haltList, eM, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; exact absurd h₁ hk) | exact absurd h₂ hk
    · fin_cases i
      · dsimp [Γ, Sum.elim, kMOut, kTmp, mkExt, Function.update]
        split_ifs with h
        · injection h with h; exact absurd h (by decide)
        · rfl
      · dsimp [Γ, Sum.elim, kMOut, kTmp, mkExt, Function.update]
        simp [← List.map_reverse, List.map_map]; exact List.append_nil _)
  -- Step 5: delimEnd
  have h5 : EvalsToInTime (TM2.step prog)
      ⟨some (Sum.inr .delimEnd), setB initVar none, sumStk eM (mkExt lw ly.reverse)⟩
      (some ⟨some (Sum.inr .delimLoop), setB initVar none,
        sumStk eM (mkExt (false :: lw) ly.reverse)⟩) 1 := by
    apply evalsToInTime_step
    simp only [TM2.step, prog, TM2.stepAux]
    congr 2; funext k
    rcases k with km | i
    · simp [kInOut, eM, Function.update]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, kInOut, mkExt, Function.update]
      · dsimp [Γ, Sum.elim, kInOut, mkExt, Function.update]
        split_ifs with h
        · injection h with h; exact absurd h (by decide)
        · rfl
  -- Step 6: delimLoop
  have h6_raw := delimLoop_evals prog kTmp kInOut
    (by intro h; injection h with h; exact absurd h (by decide)) rfl rfl
    (Sum.inr .delimLoop) (Sum.inr .finish) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk eM (mkExt (false :: lw) ly.reverse)) ly.reverse (false :: lw) (setB initVar none)
    (by dsimp [Γ, Sum.elim, kTmp, mkExt]; exact (List.map_id _).symm)
    (by dsimp [Γ, Sum.elim, kInOut, mkExt]; exact (List.map_id _).symm)
  have h6 := evalsToInTime_eq_target h6_raw
    (some ⟨some (Sum.inr .finish), setB (setB initVar none) none,
      (haltList tm ((BitstringEncoding.delimit ly ++ lw).map (Equiv.refl Bool).invFun)).stk⟩) (by
    congr 2; funext k; rcases k with km | i
    · simp [kTmp, kInOut, haltList, tm, eM, Function.update]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, kTmp, kInOut, haltList, tm, Function.update]
        simp [prependPairs_reverse_delimit]
        change List.map (fun b : Bool => b) (BitstringEncoding.delimit ly) ++
            List.map (fun b : Bool => b) lw = BitstringEncoding.delimit ly ++ lw
        simp
      · dsimp [Γ, Sum.elim, kTmp, kInOut, haltList, tm, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; exact absurd h₁ (by decide)) | (injection h₂ with h₂; exact absurd h₂ (by decide)))
  -- Step 7: finish
  have h7 : EvalsToInTime (TM2.step prog)
      ⟨some (Sum.inr .finish), setB (setB initVar none) none,
        (haltList tm ((BitstringEncoding.delimit ly ++ lw).map (Equiv.refl Bool).invFun)).stk⟩
      (some (haltList tm ((BitstringEncoding.delimit ly ++ lw).map (Equiv.refl Bool).invFun))) 1 := by
    apply evalsToInTime_step
    rfl
  have hall := evalsToInTime_trans' h1
    (evalsToInTime_trans' h2
      (evalsToInTime_trans' h3
        (evalsToInTime_trans' h4
          (evalsToInTime_trans' h5
            (evalsToInTime_trans' h6 h7)))))
  refine evalsToInTime_mono hall ?_
  dsimp only [Γ, Sum.elim]
  simp only [List.length_reverse, List.length_map, totalPoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private lemma isPolyTime_prodMap_left {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => (f p.1, p.2)) := by
  rcases hf with ⟨M⟩
  exact ⟨prodMapLeftTM2 M⟩

/- ### 8. Pairing combinator `a ↦ (g₁ a, g₂ a)` -/

private inductive ProdMkΛ
  | dup | toM1 | toM2 | fromM2 | tmp2ToOut | fromM1 | delimEnd | delimLoop | finish
  deriving DecidableEq

private noncomputable instance : Fintype ProdMkΛ :=
  Fintype.ofInjective (fun x : ProdMkΛ => match x with
    | .dup => (0 : Fin 9) | .toM1 => 1 | .toM2 => 2 | .fromM2 => 3
    | .tmp2ToOut => 4 | .fromM1 => 5 | .delimEnd => 6 | .delimLoop => 7 | .finish => 8)
    (fun a b h => by cases a <;> cases b <;> simp at h <;> rfl)

private noncomputable def prodMkTM2 {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {g₁ : α → β} {g₂ : α → γ}
    (M₁ : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := α))
      (BitstringEncoding.bitEncode (α := β)) g₁)
    (M₂ : TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := α))
      (BitstringEncoding.bitEncode (α := γ)) g₂) :
    TM2ComputableInPolyTime (BitstringEncoding.bitEncode (α := α))
      (BitstringEncoding.bitEncode (α := β × γ)) (fun a => (g₁ a, g₂ a)) := by
  letI := M₁.tm.kDecidableEq
  letI := M₁.tm.kFin
  letI := M₁.tm.ΛFin
  letI := M₁.tm.σFin
  letI := M₂.tm.kDecidableEq
  letI := M₂.tm.kFin
  letI := M₂.tm.ΛFin
  letI := M₂.tm.σFin
  let K := Sum M₁.tm.K (Sum M₂.tm.K (Fin 3))
  let Γ : K → Type := Sum.elim M₁.tm.Γ (Sum.elim M₂.tm.Γ (fun _ => Bool))
  let Λ := Sum M₁.tm.Λ (Sum M₂.tm.Λ ProdMkΛ)
  let σ := M₁.tm.σ × (M₂.tm.σ × Option Bool)
  let kInOut : K := Sum.inr (Sum.inr 0)
  let kTmp1 : K := Sum.inr (Sum.inr 1)
  let kTmp2 : K := Sum.inr (Sum.inr 2)
  let k1In : K := Sum.inl M₁.tm.k₀
  let k1Out : K := Sum.inl M₁.tm.k₁
  let k2In : K := Sum.inr (Sum.inl M₂.tm.k₀)
  let k2Out : K := Sum.inr (Sum.inl M₂.tm.k₁)
  let initVar : σ := (M₁.tm.initialState, (M₂.tm.initialState, none))
  let setB : σ → Option Bool → σ := fun v o => (v.1, (v.2.1, o))
  let getB : σ → Option Bool := fun v => v.2.2
  let prog : Λ → TM2.Stmt Γ Λ σ
    | .inl l => embedStmtLeft (Sum.inl M₂.tm.main) (M₁.tm.m l)
    | .inr (.inl l) => embedStmtMid ProdMkΛ.fromM2 (M₂.tm.m l)
    | .inr (.inr .dup) =>
        .pop kInOut setB
          (.branch (fun v => (getB v).isSome)
            (.push kTmp1 (fun v => (getB v).getD false)
              (.push kTmp2 (fun v => (getB v).getD false) (.goto fun _ => Sum.inr (Sum.inr .dup))))
            (.goto fun _ => Sum.inr (Sum.inr .toM1)))
    | .inr (.inr .toM1) =>
        revMapStmt kTmp1 k1In id M₁.inputAlphabet.invFun
          (Sum.inr (Sum.inr .toM1)) (Sum.inr (Sum.inr .toM2)) setB getB
    | .inr (.inr .toM2) =>
        revMapStmt kTmp2 k2In id M₂.inputAlphabet.invFun
          (Sum.inr (Sum.inr .toM2)) (Sum.inl M₁.tm.main) setB getB
    | .inr (.inr .fromM2) =>
        revMapStmt k2Out kTmp2 M₂.outputAlphabet.toFun id
          (Sum.inr (Sum.inr .fromM2)) (Sum.inr (Sum.inr .tmp2ToOut)) setB getB
    | .inr (.inr .tmp2ToOut) =>
        revMapStmt kTmp2 kInOut id id
          (Sum.inr (Sum.inr .tmp2ToOut)) (Sum.inr (Sum.inr .fromM1)) setB getB
    | .inr (.inr .fromM1) =>
        revMapStmt k1Out kTmp1 M₁.outputAlphabet.toFun id
          (Sum.inr (Sum.inr .fromM1)) (Sum.inr (Sum.inr .delimEnd)) setB getB
    | .inr (.inr .delimEnd) =>
        .push kInOut (fun _ => false) (.goto fun _ => Sum.inr (Sum.inr .delimLoop))
    | .inr (.inr .delimLoop) =>
        delimLoopStmt kTmp1 kInOut rfl rfl
          (Sum.inr (Sum.inr .delimLoop)) (Sum.inr (Sum.inr .finish)) setB getB
    | .inr (.inr .finish) =>
        .load (fun _ => initVar) .halt
  let tm : FinTM2 :=
    { K := K
      k₀ := kInOut
      k₁ := kInOut
      Γ := Γ
      Λ := Λ
      main := Sum.inr (Sum.inr .dup)
      σ := σ
      initialState := initVar
      Γk₀Fin := Bool.fintype
      m := prog }
  let C₁ := tmPushBound M₁.tm
  let C₂ := tmPushBound M₂.tm
  let pLen1 : Polynomial ℕ := Polynomial.X + M₁.time * Polynomial.C C₁
  let pLen2 : Polynomial ℕ := Polynomial.X + M₂.time * Polynomial.C C₂
  let totalPoly : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + M₁.time + M₂.time +
    Polynomial.C 2 * pLen1 + Polynomial.C 2 * pLen2 + Polynomial.C 12
  refine
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := totalPoly
      outputsFun := fun a => ?_ }
  let l₀ : List Bool := BitstringEncoding.bitEncode a
  let l₁ : List Bool := BitstringEncoding.bitEncode (g₁ a)
  let l₂ : List Bool := BitstringEncoding.bitEncode (g₂ a)
  have hlen1 : l₁.length ≤ pLen1.eval l₀.length := by
    simpa [pLen1, l₀, l₁, C₁] using tm2_output_length_bound M₁ a
  have hlen2 : l₂.length ≤ pLen2.eval l₀.length := by
    simpa [pLen2, l₀, l₂, C₂] using tm2_output_length_bound M₂ a
  let e1 : ∀ k : M₁.tm.K, List (M₁.tm.Γ k) := fun _ => []
  let e2 : ∀ k : M₂.tm.K, List (M₂.tm.Γ k) := fun _ => []
  let mkExt : List Bool → List Bool → List Bool → (∀ _ : Fin 3, List Bool) :=
    fun s0 s1 s2 i => match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2
  change EvalsToInTime (TM2.step prog)
    (initList tm (l₀.map (Equiv.refl Bool).invFun))
    (some (haltList tm ((BitstringEncoding.delimit l₁ ++ l₂).map (Equiv.refl Bool).invFun)))
    (totalPoly.eval l₀.length)
  have hInit : initList tm (l₀.map (Equiv.refl Bool).invFun) =
      ⟨some (Sum.inr (Sum.inr .dup)), initVar,
        sumStk e1 (sumStk e2 (mkExt l₀ [] []))⟩ := by
    simp only [initList, tm, kInOut]
    congr 1; funext k
    rcases k with k1 | (k2 | i)
    · simp [e1]; rfl
    · simp [e2]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, mkExt]; simp [List.map_id]; rfl
      · dsimp [Γ, Sum.elim, mkExt]; simp
        intro h; injection h with h; injection h with h; exact absurd h (by decide)
      · dsimp [Γ, Sum.elim, mkExt]; simp
        intro h; injection h with h; injection h with h; exact absurd h (by decide)
  rw [hInit]
  -- Step 1: dup
  have hdup : ∀ (l acc1 acc2 : List Bool) (v₀ : σ),
      EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr (Sum.inr .dup)), v₀,
          sumStk e1 (sumStk e2 (mkExt l acc1 acc2))⟩
        (some ⟨some (Sum.inr (Sum.inr .toM1)), setB v₀ none,
          sumStk e1 (sumStk e2 (mkExt [] (l.reverse ++ acc1) (l.reverse ++ acc2)))⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
      intro acc1 acc2 v₀
      apply evalsToInTime_step
      dsimp only [TM2.step, prog, TM2.stepAux, kInOut, sumStk, mkExt, getB, setB,
        List.head?, List.tail, Option.isSome, cond]
      simp only [List.reverse_nil, List.nil_append]
      congr 2; funext k
      rcases k with k1 | (k2 | i)
      · simp [e1, Function.update]; rfl
      · simp [e2, Function.update]; rfl
      · fin_cases i <;> (simp [Function.update]; try rfl)
    | cons b t ih =>
      intro acc1 acc2 v₀
      have hstep : TM2.step prog
          ⟨some (Sum.inr (Sum.inr .dup)), v₀,
            sumStk e1 (sumStk e2 (mkExt (b :: t) acc1 acc2))⟩ =
          some ⟨some (Sum.inr (Sum.inr .dup)), setB v₀ (some b),
            sumStk e1 (sumStk e2 (mkExt t (b :: acc1) (b :: acc2)))⟩ := by
        dsimp only [TM2.step, prog, TM2.stepAux, kInOut, kTmp1, kTmp2, sumStk, mkExt, getB, setB,
          List.head?, List.tail, Option.isSome, Option.getD, cond]
        congr 2; funext k
        rcases k with k1 | (k2 | i)
        · simp [e1, Function.update]; rfl
        · simp [e2, Function.update]; rfl
        · fin_cases i <;> (simp [Function.update]; try rfl)
      have hrest := ih (b :: acc1) (b :: acc2) (setB v₀ (some b))
      have hcomb := evalsToInTime_trans' (evalsToInTime_step hstep) hrest
      have hvar : setB (setB v₀ (some b)) none = setB v₀ none := rfl
      rw [hvar] at hcomb
      have hr1 : t.reverse ++ b :: acc1 = (b :: t).reverse ++ acc1 := by simp [List.reverse_cons]
      have hr2 : t.reverse ++ b :: acc2 = (b :: t).reverse ++ acc2 := by simp [List.reverse_cons]
      rw [hr1, hr2] at hcomb
      exact evalsToInTime_mono hcomb (by simp; omega)
  have h1 := hdup l₀ [] [] initVar
  simp only [List.append_nil] at h1
  -- Step 2: toM1
  have h2_raw := revMap_evals prog kTmp1 k1In (by simp [kTmp1, k1In]) id M₁.inputAlphabet.invFun
    (Sum.inr (Sum.inr .toM1)) (Sum.inr (Sum.inr .toM2)) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk e1 (sumStk e2 (mkExt [] l₀.reverse l₀.reverse))) l₀.reverse [] (setB initVar none)
    (by simp [kTmp1, mkExt]; rfl) (by simp [k1In, e1]; rfl)
  have h2 := evalsToInTime_eq_target h2_raw
    (some ⟨some (Sum.inr (Sum.inr .toM2)), setB (setB initVar none) none,
      sumStk (initList M₁.tm (l₀.map M₁.inputAlphabet.invFun)).stk
        (sumStk e2 (mkExt [] [] l₀.reverse))⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · by_cases hk : k1 = M₁.tm.k₀
      · subst hk; dsimp [Γ, Sum.elim, kTmp1, k1In, initList, Function.update]; simp; exact List.append_nil _
      · dsimp [Γ, Sum.elim, kTmp1, k1In, initList, e1, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; exact absurd h₁ hk) | exact absurd h₂ hk
    · simp [kTmp1, k1In, e2, Function.update]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, kTmp1, k1In, mkExt, Function.update]; simp
        intro h; injection h with h; injection h with h; exact absurd h (by decide)
      · dsimp [Γ, Sum.elim, kTmp1, k1In, mkExt, Function.update]
      · dsimp [Γ, Sum.elim, kTmp1, k1In, mkExt, Function.update]; simp
        intro h; injection h with h; injection h with h; exact absurd h (by decide))
  -- Step 3: toM2
  have h3_raw := revMap_evals prog kTmp2 k2In
    (by intro h; injection h with h; cases h) id M₂.inputAlphabet.invFun
    (Sum.inr (Sum.inr .toM2)) (Sum.inl M₁.tm.main) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk (initList M₁.tm (l₀.map M₁.inputAlphabet.invFun)).stk
      (sumStk e2 (mkExt [] [] l₀.reverse)))
    l₀.reverse [] (setB (setB initVar none) none)
    (by simp [kTmp2, mkExt]; rfl) (by simp [k2In, e2]; rfl)
  have h3 := evalsToInTime_eq_target h3_raw
    (some ⟨some (Sum.inl M₁.tm.main), setB (setB (setB initVar none) none) none,
      sumStk (initList M₁.tm (l₀.map M₁.inputAlphabet.invFun)).stk
        (sumStk (initList M₂.tm (l₀.map M₂.inputAlphabet.invFun)).stk (mkExt [] [] []))⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · simp [kTmp2, k2In, Function.update]; rfl
    · by_cases hk : k2 = M₂.tm.k₀
      · subst hk; dsimp [Γ, Sum.elim, kTmp2, k2In, initList, Function.update]; simp; exact List.append_nil _
      · dsimp [Γ, Sum.elim, kTmp2, k2In, initList, e2, Function.update]
        split_ifs with h₁ h₂ <;>
          first | rfl | exact absurd h₁ hk | exact absurd h₂ hk |
            (injection h₁ with h₁; first | (cases h₁; done) | (injection h₁ with h₁; exact absurd h₁ hk)) |
            (injection h₂ with h₂; first | (cases h₂; done) | (injection h₂ with h₂; exact absurd h₂ hk))
    · fin_cases i
      · dsimp [Γ, Sum.elim, kTmp2, k2In, mkExt, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; cases h₁) |
          (injection h₂ with h₂; injection h₂ with h₂; exact absurd h₂ (by decide))
      · dsimp [Γ, Sum.elim, kTmp2, k2In, mkExt, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; cases h₁) |
          (injection h₂ with h₂; injection h₂ with h₂; exact absurd h₂ (by decide))
      · dsimp [Γ, Sum.elim, kTmp2, k2In, mkExt, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; cases h₁) | exact absurd rfl h₂)
  -- Step 4: run M₁
  have hM1out := M₁.outputsFun a
  have h4_iter := embedLeft_iterate M₁.tm.m prog (Sum.inl M₂.tm.main) (fun _ => rfl)
    (M₂.tm.initialState, none)
    (sumStk (initList M₂.tm (l₀.map M₂.inputAlphabet.invFun)).stk (mkExt [] [] [])) hM1out.steps
    (initList M₁.tm (l₀.map M₁.inputAlphabet.invFun))
    (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)) hM1out.evals_in_steps
  have h4 : EvalsToInTime (TM2.step prog)
      ⟨some (Sum.inl M₁.tm.main), setB (setB (setB initVar none) none) none,
        sumStk (initList M₁.tm (l₀.map M₁.inputAlphabet.invFun)).stk
          (sumStk (initList M₂.tm (l₀.map M₂.inputAlphabet.invFun)).stk (mkExt [] [] []))⟩
      (some ⟨some (Sum.inr (Sum.inl M₂.tm.main)), initVar,
        sumStk (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)).stk
          (sumStk (initList M₂.tm (l₀.map M₂.inputAlphabet.invFun)).stk (mkExt [] [] []))⟩)
      (M₁.time.eval l₀.length) :=
    ⟨⟨hM1out.steps, by simpa [initList, haltList, initVar, setB] using h4_iter⟩, hM1out.steps_le_m⟩
  -- Step 5: run M₂
  have hM2out := M₂.outputsFun a
  have h5_iter := embedMid_iterate M₂.tm.m prog ProdMkΛ.fromM2 (fun _ => rfl)
    M₁.tm.initialState none
    (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)).stk (mkExt [] [] []) hM2out.steps
    (initList M₂.tm (l₀.map M₂.inputAlphabet.invFun))
    (haltList M₂.tm (l₂.map M₂.outputAlphabet.invFun)) hM2out.evals_in_steps
  have h5 : EvalsToInTime (TM2.step prog)
      ⟨some (Sum.inr (Sum.inl M₂.tm.main)), initVar,
        sumStk (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)).stk
          (sumStk (initList M₂.tm (l₀.map M₂.inputAlphabet.invFun)).stk (mkExt [] [] []))⟩
      (some ⟨some (Sum.inr (Sum.inr .fromM2)), initVar,
        sumStk (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)).stk
          (sumStk (haltList M₂.tm (l₂.map M₂.outputAlphabet.invFun)).stk (mkExt [] [] []))⟩)
      (M₂.time.eval l₀.length) :=
    ⟨⟨hM2out.steps, by simpa [initList, haltList, initVar] using h5_iter⟩, hM2out.steps_le_m⟩
  -- Step 6: fromM2
  have h6_raw := revMap_evals prog k2Out kTmp2
    (by intro h; injection h with h; cases h) M₂.outputAlphabet.toFun id
    (Sum.inr (Sum.inr .fromM2)) (Sum.inr (Sum.inr .tmp2ToOut)) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)).stk
      (sumStk (haltList M₂.tm (l₂.map M₂.outputAlphabet.invFun)).stk (mkExt [] [] [])))
    (l₂.map M₂.outputAlphabet.invFun) [] initVar
    (by simp [k2Out, haltList]; rfl) (by simp [kTmp2, mkExt]; rfl)
  have h6 := evalsToInTime_eq_target h6_raw
    (some ⟨some (Sum.inr (Sum.inr .tmp2ToOut)), setB initVar none,
      sumStk (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)).stk
        (sumStk e2 (mkExt [] [] l₂.reverse))⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · simp [k2Out, kTmp2, Function.update]; rfl
    · by_cases hk : k2 = M₂.tm.k₁
      · subst hk
        dsimp [Γ, Sum.elim, k2Out, kTmp2, e2, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; cases h₁) | exact absurd rfl h₂
      · dsimp [Γ, Sum.elim, k2Out, kTmp2, haltList, e2, Function.update]
        split_ifs with h₁ h₂ h₃ <;>
          first | rfl | (injection h₁ with h₁; cases h₁) |
            (injection h₂ with h₂; injection h₂ with h₂; exact absurd h₂ hk) | exact absurd h₃ hk
    · fin_cases i
      · dsimp [Γ, Sum.elim, k2Out, kTmp2, mkExt, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl |
          (injection h₁ with h₁; injection h₁ with h₁; exact absurd h₁ (by decide)) |
          (injection h₂ with h₂; cases h₂)
      · dsimp [Γ, Sum.elim, k2Out, kTmp2, mkExt, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl |
          (injection h₁ with h₁; injection h₁ with h₁; exact absurd h₁ (by decide)) |
          (injection h₂ with h₂; cases h₂)
      · dsimp [Γ, Sum.elim, k2Out, kTmp2, mkExt, Function.update]
        simp [← List.map_reverse, List.map_map]; exact List.append_nil _)
  -- Step 7: tmp2ToOut
  have h7_raw := revMap_evals prog kTmp2 kInOut
    (by intro h; injection h with h; injection h with h; exact absurd h (by decide)) id id
    (Sum.inr (Sum.inr .tmp2ToOut)) (Sum.inr (Sum.inr .fromM1)) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)).stk
      (sumStk e2 (mkExt [] [] l₂.reverse)))
    l₂.reverse [] (setB initVar none)
    (by simp [kTmp2, mkExt]; rfl) (by simp [kInOut, mkExt]; rfl)
  have h7 := evalsToInTime_eq_target h7_raw
    (some ⟨some (Sum.inr (Sum.inr .fromM1)), setB (setB initVar none) none,
      sumStk (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)).stk
        (sumStk e2 (mkExt l₂ [] []))⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · simp [kTmp2, kInOut, Function.update]; rfl
    · simp [kTmp2, kInOut, e2, Function.update]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, kTmp2, kInOut, mkExt, Function.update]; simp; exact List.append_nil _
      · dsimp [Γ, Sum.elim, kTmp2, kInOut, mkExt, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; injection h₁ with h₁; exact absurd h₁ (by decide)) | (injection h₂ with h₂; injection h₂ with h₂; exact absurd h₂ (by decide))
      · dsimp [Γ, Sum.elim, kTmp2, kInOut, mkExt, Function.update]
        split_ifs with h <;> first | rfl | (injection h with h; injection h with h; exact absurd h (by decide)))
  -- Step 8: fromM1
  have h8_raw := revMap_evals prog k1Out kTmp1 (by simp [k1Out, kTmp1]) M₁.outputAlphabet.toFun id
    (Sum.inr (Sum.inr .fromM1)) (Sum.inr (Sum.inr .delimEnd)) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk (haltList M₁.tm (l₁.map M₁.outputAlphabet.invFun)).stk
      (sumStk e2 (mkExt l₂ [] [])))
    (l₁.map M₁.outputAlphabet.invFun) [] (setB (setB initVar none) none)
    (by simp [k1Out, haltList]; rfl) (by simp [kTmp1, mkExt]; rfl)
  have h8 := evalsToInTime_eq_target h8_raw
    (some ⟨some (Sum.inr (Sum.inr .delimEnd)), setB (setB (setB initVar none) none) none,
      sumStk e1 (sumStk e2 (mkExt l₂ l₁.reverse []))⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · by_cases hk : k1 = M₁.tm.k₁
      · subst hk; dsimp [Γ, Sum.elim, k1Out, kTmp1, e1, Function.update]; simp
      · dsimp [Γ, Sum.elim, k1Out, kTmp1, haltList, e1, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; exact absurd h₁ hk) | exact absurd h₂ hk
    · simp [k1Out, kTmp1, e2, Function.update]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, k1Out, kTmp1, mkExt, Function.update]
        split_ifs with h <;> first | rfl | (injection h with h; injection h with h; exact absurd h (by decide))
      · dsimp [Γ, Sum.elim, k1Out, kTmp1, mkExt, Function.update]
        simp [← List.map_reverse, List.map_map]; exact List.append_nil _
      · dsimp [Γ, Sum.elim, k1Out, kTmp1, mkExt, Function.update]
        split_ifs with h <;> first | rfl | (injection h with h; injection h with h; exact absurd h (by decide)))
  -- Step 9: delimEnd
  have h9 : EvalsToInTime (TM2.step prog)
      ⟨some (Sum.inr (Sum.inr .delimEnd)), setB (setB (setB initVar none) none) none,
        sumStk e1 (sumStk e2 (mkExt l₂ l₁.reverse []))⟩
      (some ⟨some (Sum.inr (Sum.inr .delimLoop)), setB (setB (setB initVar none) none) none,
        sumStk e1 (sumStk e2 (mkExt (false :: l₂) l₁.reverse []))⟩) 1 := by
    apply evalsToInTime_step
    simp only [TM2.step, prog, TM2.stepAux]
    congr 2; funext k
    rcases k with k1 | (k2 | i)
    · simp [kInOut, e1, Function.update]; rfl
    · simp [kInOut, e2, Function.update]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, kInOut, mkExt, Function.update]
      · dsimp [Γ, Sum.elim, kInOut, mkExt, Function.update]
        split_ifs with h <;> first | rfl | (injection h with h; injection h with h; exact absurd h (by decide))
      · dsimp [Γ, Sum.elim, kInOut, mkExt, Function.update]
        split_ifs with h <;> first | rfl | (injection h with h; injection h with h; exact absurd h (by decide))
  -- Step 10: delimLoop
  have h10_raw := delimLoop_evals prog kTmp1 kInOut
    (by intro h; injection h with h; injection h with h; exact absurd h (by decide)) rfl rfl
    (Sum.inr (Sum.inr .delimLoop)) (Sum.inr (Sum.inr .finish)) setB getB
    (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    (sumStk e1 (sumStk e2 (mkExt (false :: l₂) l₁.reverse [])))
    l₁.reverse (false :: l₂) (setB (setB (setB initVar none) none) none)
    (by dsimp [Γ, Sum.elim, kTmp1, mkExt]; exact (List.map_id _).symm)
    (by dsimp [Γ, Sum.elim, kInOut, mkExt]; exact (List.map_id _).symm)
  have h10 := evalsToInTime_eq_target h10_raw
    (some ⟨some (Sum.inr (Sum.inr .finish)), setB (setB (setB (setB initVar none) none) none) none,
      (haltList tm ((BitstringEncoding.delimit l₁ ++ l₂).map (Equiv.refl Bool).invFun)).stk⟩) (by
    congr 2; funext k; rcases k with k1 | (k2 | i)
    · simp [kTmp1, kInOut, haltList, tm, e1, Function.update]; rfl
    · simp [kTmp1, kInOut, haltList, tm, e2, Function.update]; rfl
    · fin_cases i
      · dsimp [Γ, Sum.elim, kTmp1, kInOut, haltList, tm, Function.update]
        simp [prependPairs_reverse_delimit]
        change List.map (fun b : Bool => b) (BitstringEncoding.delimit l₁) ++
            List.map (fun b : Bool => b) l₂ = BitstringEncoding.delimit l₁ ++ l₂
        simp
      · dsimp [Γ, Sum.elim, kTmp1, kInOut, haltList, tm, Function.update]
        split_ifs with h₁ h₂ <;> first | rfl | (injection h₁ with h₁; injection h₁ with h₁; exact absurd h₁ (by decide)) | (injection h₂ with h₂; injection h₂ with h₂; exact absurd h₂ (by decide))
      · dsimp [Γ, Sum.elim, kTmp1, kInOut, haltList, tm, Function.update]
        split_ifs with h₁ h₂ h₃ <;> first | rfl | (injection h₁ with h₁; injection h₁ with h₁; exact absurd h₁ (by decide)) | (injection h₂ with h₂; injection h₂ with h₂; exact absurd h₂ (by decide)) | (injection h₃ with h₃; injection h₃ with h₃; exact absurd h₃ (by decide)))
  -- Step 11: finish
  have h11 : EvalsToInTime (TM2.step prog)
      ⟨some (Sum.inr (Sum.inr .finish)), setB (setB (setB (setB initVar none) none) none) none,
        (haltList tm ((BitstringEncoding.delimit l₁ ++ l₂).map (Equiv.refl Bool).invFun)).stk⟩
      (some (haltList tm ((BitstringEncoding.delimit l₁ ++ l₂).map (Equiv.refl Bool).invFun))) 1 := by
    apply evalsToInTime_step
    rfl
  have hall := evalsToInTime_trans' h1
    (evalsToInTime_trans' h2
      (evalsToInTime_trans' h3
        (evalsToInTime_trans' h4
          (evalsToInTime_trans' h5
            (evalsToInTime_trans' h6
              (evalsToInTime_trans' h7
                (evalsToInTime_trans' h8
                  (evalsToInTime_trans' h9
                    (evalsToInTime_trans' h10 h11)))))))))
  refine evalsToInTime_mono hall ?_
  dsimp only [Γ, Sum.elim]
  simp only [List.length_reverse, List.length_map, totalPoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private lemma isPolyTime_prodMk {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {g₁ : α → β} {g₂ : α → γ} (h₁ : IsPolyTime g₁) (h₂ : IsPolyTime g₂) :
    IsPolyTime (fun a => (g₁ a, g₂ a)) := by
  rcases h₁ with ⟨M₁⟩
  rcases h₂ with ⟨M₂⟩
  exact ⟨prodMkTM2 M₁ M₂⟩

/- ### 9. Boolean conjunction `(b₁, b₂) ↦ b₁ && b₂` in 1 step -/

private lemma isPolyTime_boolAnd : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Bool × Bool) := fun _ =>
    .pop () (fun v _ => v)
      (.pop () (fun v o => (o.getD false, v.2))
        (.pop () (fun v _ => v)
          (.pop () (fun v o => (v.1, o.getD false))
            (.push () (fun v => v.1 && v.2)
              (.load (fun _ => (false, false)) .halt)))))
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Bool × Bool
      initialState := (false, false)
      m := prog }
  refine ⟨{ tm := tm
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 1
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨b₁, b₂⟩
  have h1 : EvalsToInTime tm.step
      (initList tm ((BitstringEncoding.bitEncode (b₁, b₂)).map (Equiv.refl Bool).invFun))
      (some (haltList tm ((BitstringEncoding.bitEncode (b₁ && b₂)).map (Equiv.refl Bool).invFun))) 1 := by
    apply evalsToInTime_step
    change some (TM2.stepAux (prog ()) (false, false)
      (initList tm ([true, b₁, false, b₂])).stk) = some (haltList tm [b₁ && b₂])
    simp [prog, TM2.stepAux, initList, haltList, tm]
    congr 1
  exact evalsToInTime_mono h1 (by simp)

/- ### 10. Fixed-polynomial length check `(y, w) ↦ decide (w.length ≤ p.eval y.length)` -/

private def pushN {K Λ σ : Type} (k : K) :
    ℕ → TM2.Stmt (fun _ : K => Bool) Λ σ → TM2.Stmt (fun _ : K => Bool) Λ σ
  | 0, q => q
  | c + 1, q => .push k (fun _ => true) (pushN k c q)

private lemma stepAux_pushN {K Λ σ : Type} [DecidableEq K] (k : K) (c : ℕ)
    (q : TM2.Stmt (fun _ : K => Bool) Λ σ) (v : σ) (S : K → List Bool) :
    TM2.stepAux (pushN k c q) v S =
      TM2.stepAux q v (Function.update S k (List.replicate c true ++ S k)) := by
  induction c generalizing S with
  | zero =>
    simp [pushN]
  | succ c ih =>
    simp only [pushN, TM2.stepAux]
    rw [ih (Function.update S k (true :: S k)), Function.update_idem]
    congr 1
    funext k'
    by_cases hk : k' = k
    · subst hk
      simp only [Function.update_self]
      calc List.replicate c true ++ true :: S k'
          = (List.replicate c true ++ [true]) ++ S k' := by simp [List.append_assoc]
        _ = List.replicate (c + 1) true ++ S k' := by rw [List.replicate_succ']
        _ = true :: (List.replicate c true ++ S k') := by rw [List.replicate_succ, List.cons_append]
    · simp [Function.update_of_ne hk]

private def hornerVal (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => p.coeff p.natDegree
  | k + 1 => hornerVal p n k * n + p.coeff (p.natDegree - (k + 1))

private lemma hornerVal_eq_sum (p : Polynomial ℕ) (n : ℕ) :
    ∀ k ≤ p.natDegree,
      hornerVal p n k =
        ∑ i ∈ Finset.range (k + 1), p.coeff (p.natDegree - k + i) * n ^ i := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [hornerVal]
  | succ k ih =>
    intro hk
    rw [hornerVal, ih (by omega), Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, pow_zero, mul_one]
    have hsum : (∑ i ∈ Finset.range (k + 1), p.coeff (p.natDegree - k + i) * n ^ i * n) =
        ∑ i ∈ Finset.range (k + 1), p.coeff (p.natDegree - (k + 1) + (i + 1)) * n ^ (i + 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < k + 1 := Finset.mem_range.mp hi
      rw [show p.natDegree - (k + 1) + (i + 1) = p.natDegree - k + i by omega, pow_succ]
      ring
    rw [hsum]

private lemma hornerVal_natDegree (p : Polynomial ℕ) (n : ℕ) :
    hornerVal p n p.natDegree = p.eval n := by
  rw [hornerVal_eq_sum p n p.natDegree le_rfl, Nat.sub_self]
  simp only [Nat.zero_add]
  rw [Polynomial.eval_eq_sum_range]

private lemma hornerVal_le_eval_succ (p : Polynomial ℕ) (n : ℕ) {k : ℕ} (hk : k ≤ p.natDegree) :
    hornerVal p n k ≤ p.eval (n + 1) := by
  rw [hornerVal_eq_sum p n k hk, Polynomial.eval_eq_sum_range]
  have h1 : (∑ i ∈ Finset.range (k + 1), p.coeff (p.natDegree - k + i) * n ^ i) ≤
      ∑ i ∈ Finset.range (k + 1), p.coeff (p.natDegree - k + i) * (n + 1) ^ (p.natDegree - k + i) := by
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
    calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
      _ ≤ (n + 1) ^ (p.natDegree - k + i) :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left i _)
  refine h1.trans ?_
  have h2 : (∑ i ∈ Finset.range (k + 1),
        p.coeff (p.natDegree - k + i) * (n + 1) ^ (p.natDegree - k + i)) =
      ∑ j ∈ Finset.Ico (p.natDegree - k) (p.natDegree + 1), p.coeff j * (n + 1) ^ j := by
    refine Finset.sum_nbij (fun i => p.natDegree - k + i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ico]; omega
    · intro i₁ _ i₂ _ h; dsimp only at h; omega
    · intro j hj
      simp only [Finset.coe_Ico, Set.mem_Ico, Set.mem_image, Finset.coe_range, Set.mem_Iio] at hj ⊢
      exact ⟨j - (p.natDegree - k), by omega, by omega⟩
    · intro _ _; rfl
  rw [h2]
  exact Finset.sum_le_sum_of_subset (fun j hj => by
    have := Finset.mem_Ico.mp hj
    exact Finset.mem_range.mpr this.2)

private inductive LenΛ (d : ℕ)
  | readY
  | readW
  | addCoeff (idx : Fin (d + 1))
  | mulOuter (j : Fin d)
  | mulInner (j : Fin d)
  | mulRestore (j : Fin d)
  | moveProd (j : Fin d)
  | cmp
  | clearAcc (res : Bool)
  | clearW (res : Bool)
  | clearY (res : Bool)
  | emit (res : Bool)
  deriving DecidableEq

private noncomputable instance (d : ℕ) : Fintype (LenΛ d) := by
  let f : LenΛ d →
      Sum (Fin 3) (Sum (Fin (d + 1)) (Sum (Fin d × Fin 4) (Bool × Fin 4)))
    | .readY => .inl 0
    | .readW => .inl 1
    | .cmp => .inl 2
    | .addCoeff i => .inr (.inl i)
    | .mulOuter j => .inr (.inr (.inl (j, 0)))
    | .mulInner j => .inr (.inr (.inl (j, 1)))
    | .mulRestore j => .inr (.inr (.inl (j, 2)))
    | .moveProd j => .inr (.inr (.inl (j, 3)))
    | .clearAcc b => .inr (.inr (.inr (b, 0)))
    | .clearW b => .inr (.inr (.inr (b, 1)))
    | .clearY b => .inr (.inr (.inr (b, 2)))
    | .emit b => .inr (.inr (.inr (b, 3)))
  have hinj : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp [f] at h <;> subst_vars <;> rfl
  exact Fintype.ofInjective f hinj

private lemma isPolyTime_lenLePoly (p : Polynomial ℕ) :
    IsPolyTime (fun q : List Bool × List Bool => decide (q.2.length ≤ p.eval q.1.length)) := by
  let d := p.natDegree
  -- Stacks (Fin 6): 0=inOut, 1=stkY, 2=stkW, 3=stkAcc, 4=stkProd, 5=stkTmp
  let σ := Option Bool × Option Bool
  let initVar : σ := (none, none)
  let prog : LenΛ d → TM2.Stmt (fun _ : Fin 6 => Bool) (LenΛ d) σ
    | .readY =>
        .pop 0 (fun _ o => (o, none))
          (.branch (fun v => v.1.getD false)
            (.pop 0 (fun v _ => v)
              (.pop 0 (fun v _ => v)
                (.pop 0 (fun v _ => v)
                  (.pop 0 (fun v _ => v)
                    (.pop 0 (fun v _ => v)
                      (.push 1 (fun _ => true) (.goto fun _ => .readY)))))))
            (.goto fun _ => .readW))
    | .readW =>
        .pop 0 (fun _ o => (o, none))
          (.branch (fun v => v.1.isSome)
            (.pop 0 (fun v _ => v)
              (.pop 0 (fun v _ => v)
                (.push 2 (fun _ => true) (.goto fun _ => .readW))))
            (.goto fun _ => .addCoeff ⟨0, Nat.succ_pos d⟩))
    | .addCoeff idx =>
        pushN 3 (p.coeff (d - idx.val))
          (if h : idx.val < d then
            .goto fun _ => .mulOuter ⟨idx.val, h⟩
          else
            .goto fun _ => .cmp)
    | .mulOuter j =>
        .pop 3 (fun _ o => (o, none))
          (.branch (fun v => v.1.isSome)
            (.goto fun _ => .mulInner j)
            (.goto fun _ => .moveProd j))
    | .mulInner j =>
        .pop 1 (fun _ o => (o, none))
          (.branch (fun v => v.1.isSome)
            (.push 5 (fun _ => true)
              (.push 4 (fun _ => true) (.goto fun _ => .mulInner j)))
            (.goto fun _ => .mulRestore j))
    | .mulRestore j =>
        .pop 5 (fun _ o => (o, none))
          (.branch (fun v => v.1.isSome)
            (.push 1 (fun _ => true) (.goto fun _ => .mulRestore j))
            (.goto fun _ => .mulOuter j))
    | .moveProd j =>
        .pop 4 (fun _ o => (o, none))
          (.branch (fun v => v.1.isSome)
            (.push 3 (fun _ => true) (.goto fun _ => .moveProd j))
            (.goto fun _ => .addCoeff ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
    | .cmp =>
        .pop 2 (fun _ o => (o, none))
          (.pop 3 (fun v o => (v.1, o))
            (.branch (fun v => v.1.isNone)
              (.goto fun _ => .clearAcc true)
              (.branch (fun v => v.2.isNone)
                (.goto fun _ => .clearAcc false)
                (.goto fun _ => .cmp))))
    | .clearAcc res =>
        .pop 3 (fun _ o => (o, none))
          (.branch (fun v => v.1.isSome)
            (.goto fun _ => .clearAcc res)
            (.goto fun _ => .clearW res))
    | .clearW res =>
        .pop 2 (fun _ o => (o, none))
          (.branch (fun v => v.1.isSome)
            (.goto fun _ => .clearW res)
            (.goto fun _ => .clearY res))
    | .clearY res =>
        .pop 1 (fun _ o => (o, none))
          (.branch (fun v => v.1.isSome)
            (.goto fun _ => .clearY res)
            (.goto fun _ => .emit res))
    | .emit res =>
        .push 0 (fun _ => res) (.load (fun _ => initVar) .halt)
  let tm : FinTM2 :=
    { K := Fin 6
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := LenΛ d
      main := .readY
      σ := σ
      initialState := initVar
      m := prog }
  let pS : Polynomial ℕ := p.comp (Polynomial.X + 1)
  let totalPoly : Polynomial ℕ :=
    Polynomial.C (d + 2) * (Polynomial.C 4 * pS * (Polynomial.X + 1) + Polynomial.C 4) +
    Polynomial.C 6 * Polynomial.X + Polynomial.C 20
  refine ⟨{ tm := tm
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := totalPoly
            outputsFun := fun q => ?_ }⟩
  rcases q with ⟨y, w⟩
  let mkS : List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → (Fin 6 → List Bool) :=
    fun s0 nY nW nA nP nT i =>
      match i with
      | ⟨0, _⟩ => s0
      | ⟨1, _⟩ => List.replicate nY true
      | ⟨2, _⟩ => List.replicate nW true
      | ⟨3, _⟩ => List.replicate nA true
      | ⟨4, _⟩ => List.replicate nP true
      | ⟨5, _⟩ => List.replicate nT true
  let lin : List Bool := BitstringEncoding.bitEncode (y, w)
  have hYle : y.length ≤ lin.length := by
    simp only [lin, bitEncode_prod_eq, List.length_append, BitstringEncoding.length_delimit,
      length_bitEncode_listBool]
    omega
  have hWle : w.length ≤ lin.length := by
    simp only [lin, bitEncode_prod_eq, List.length_append, BitstringEncoding.length_delimit,
      length_bitEncode_listBool]
    omega
  change EvalsToInTime (TM2.step prog)
    (initList tm (lin.map (Equiv.refl Bool).invFun))
    (some (haltList tm ((BitstringEncoding.bitEncode (decide (w.length ≤ p.eval y.length))).map
      (Equiv.refl Bool).invFun)))
    (totalPoly.eval lin.length)
  have hInit : initList tm (lin.map (Equiv.refl Bool).invFun) =
      ⟨some .readY, initVar, mkS lin 0 0 0 0 0⟩ := by
    have hmap : lin.map (Equiv.refl Bool).invFun = lin := List.map_id lin
    simp only [initList, tm]
    congr 1; funext i; fin_cases i <;> simp [mkS, hmap]
  rw [hInit]
  -- Stage 1: readY
  have hReadY : ∀ (ys : List Bool) (k : ℕ) (v₀ : σ),
      EvalsToInTime (TM2.step prog)
        ⟨some .readY, v₀,
          mkS (BitstringEncoding.delimit (BitstringEncoding.bitEncode ys) ++
            BitstringEncoding.bitEncode w) k 0 0 0 0⟩
        (some ⟨some .readW, (some false, none),
          mkS (BitstringEncoding.bitEncode w) (k + ys.length) 0 0 0 0⟩)
        (ys.length + 1) := by
    intro ys
    induction ys with
    | nil =>
      intro k v₀
      apply evalsToInTime_step
      simp only [TM2.step, prog, TM2.stepAux, bitEncode_listBool_nil, BitstringEncoding.delimit,
        List.singleton_append, mkS, List.head?_cons, List.tail_cons, Option.getD_some,
        Bool.cond_false, List.length_nil, Nat.add_zero]
      congr 2; funext i; fin_cases i <;> simp
    | cons b t ih =>
      intro k v₀
      have hstep : TM2.step prog
          ⟨some .readY, v₀,
            mkS (BitstringEncoding.delimit (BitstringEncoding.bitEncode (b :: t)) ++
              BitstringEncoding.bitEncode w) k 0 0 0 0⟩ =
          some ⟨some .readY, (some true, none),
            mkS (BitstringEncoding.delimit (BitstringEncoding.bitEncode t) ++
              BitstringEncoding.bitEncode w) (k + 1) 0 0 0 0⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, bitEncode_listBool_cons, BitstringEncoding.delimit,
          List.cons_append, mkS, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
          Function.update_self, Function.update_of_ne]
        congr 2; funext i; fin_cases i <;> simp [List.replicate_succ]
      have hrest := ih (k + 1) (some true, none)
      have hcomb := evalsToInTime_trans' (evalsToInTime_step hstep) hrest
      rw [show k + 1 + t.length = k + (b :: t).length by simp; omega] at hcomb
      exact evalsToInTime_mono hcomb (by simp; omega)
  have hS1 := hReadY y 0 initVar
  simp only [Nat.zero_add] at hS1
  -- Stage 2: readW
  have hReadW : ∀ (ws : List Bool) (k : ℕ) (v₀ : σ),
      EvalsToInTime (TM2.step prog)
        ⟨some .readW, v₀, mkS (BitstringEncoding.bitEncode ws) y.length k 0 0 0⟩
        (some ⟨some (.addCoeff ⟨0, Nat.succ_pos d⟩), (none, none),
          mkS [] y.length (k + ws.length) 0 0 0⟩)
        (ws.length + 1) := by
    intro ws
    induction ws with
    | nil =>
      intro k v₀
      apply evalsToInTime_step
      simp only [TM2.step, prog, TM2.stepAux, bitEncode_listBool_nil, mkS, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.cond_false, List.length_nil, Nat.add_zero]
      congr 2; funext i; fin_cases i <;> simp
    | cons b t ih =>
      intro k v₀
      have hstep : TM2.step prog
          ⟨some .readW, v₀, mkS (BitstringEncoding.bitEncode (b :: t)) y.length k 0 0 0⟩ =
          some ⟨some .readW, (some true, none),
            mkS (BitstringEncoding.bitEncode t) y.length (k + 1) 0 0 0⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, bitEncode_listBool_cons, mkS, List.head?_cons,
          List.tail_cons, Option.isSome_some, Bool.cond_true, Function.update_self,
          Function.update_of_ne]
        congr 2; funext i; fin_cases i <;> simp [List.replicate_succ]
      have hrest := ih (k + 1) (some true, none)
      have hcomb := evalsToInTime_trans' (evalsToInTime_step hstep) hrest
      rw [show k + 1 + t.length = k + (b :: t).length by simp; omega] at hcomb
      exact evalsToInTime_mono hcomb (by simp; omega)
  have hS2 := hReadW w 0 (some false, none)
  simp only [Nat.zero_add] at hS2
  -- Stage 3: Horner evaluation helper lemmas
  have hMulInner : ∀ (j : Fin d) (a u nP nT : ℕ) (v₀ : σ),
      EvalsToInTime (TM2.step prog)
        ⟨some (.mulInner j), v₀, mkS [] u w.length a nP nT⟩
        (some ⟨some (.mulRestore j), (none, none), mkS [] 0 w.length a (nP + u) (nT + u)⟩)
        (u + 1) := by
    intro j a u
    induction u with
    | zero =>
      intro nP nT v₀
      apply evalsToInTime_step
      simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_zero, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.cond_false, Nat.add_zero]
      congr 2; funext i; fin_cases i <;> simp
    | succ u ih =>
      intro nP nT v₀
      have hstep : TM2.step prog ⟨some (.mulInner j), v₀, mkS [] (u + 1) w.length a nP nT⟩ =
          some ⟨some (.mulInner j), (some true, none),
            mkS [] u w.length a (nP + 1) (nT + 1)⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_succ, List.head?_cons,
          List.tail_cons, Option.isSome_some, Bool.cond_true]
        congr 2; funext i; fin_cases i <;> simp [List.replicate_succ]
      have hrest := ih (nP + 1) (nT + 1) (some true, none)
      have hcomb := evalsToInTime_trans' (evalsToInTime_step hstep) hrest
      rw [show nP + 1 + u = nP + (u + 1) by omega, show nT + 1 + u = nT + (u + 1) by omega] at hcomb
      exact evalsToInTime_mono hcomb (by omega)
  have hMulRestore : ∀ (j : Fin d) (a nY nP u : ℕ) (v₀ : σ),
      EvalsToInTime (TM2.step prog)
        ⟨some (.mulRestore j), v₀, mkS [] nY w.length a nP u⟩
        (some ⟨some (.mulOuter j), (none, none), mkS [] (nY + u) w.length a nP 0⟩)
        (u + 1) := by
    intro j a nY nP u
    induction u generalizing nY with
    | zero =>
      intro v₀
      apply evalsToInTime_step
      simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_zero, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.cond_false, Nat.add_zero]
      congr 2; funext i; fin_cases i <;> simp
    | succ u ih =>
      intro v₀
      have hstep : TM2.step prog ⟨some (.mulRestore j), v₀, mkS [] nY w.length a nP (u + 1)⟩ =
          some ⟨some (.mulRestore j), (some true, none),
            mkS [] (nY + 1) w.length a nP u⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_succ, List.head?_cons,
          List.tail_cons, Option.isSome_some, Bool.cond_true]
        congr 2; funext i; fin_cases i <;> simp [List.replicate_succ]
      have hrest := ih (nY + 1) (some true, none)
      have hcomb := evalsToInTime_trans' (evalsToInTime_step hstep) hrest
      rw [show nY + 1 + u = nY + (u + 1) by omega] at hcomb
      exact evalsToInTime_mono hcomb (by omega)
  have hMulOuter : ∀ (j : Fin d) (a nP : ℕ) (v₀ : σ),
      EvalsToInTime (TM2.step prog)
        ⟨some (.mulOuter j), v₀, mkS [] y.length w.length a nP 0⟩
        (some ⟨some (.moveProd j), (none, none), mkS [] y.length w.length 0 (nP + a * y.length) 0⟩)
        (a * (2 * y.length + 3) + 1) := by
    intro j a
    induction a with
    | zero =>
      intro nP v₀
      simp only [Nat.zero_mul, Nat.zero_add]
      apply evalsToInTime_step
      simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_zero, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.cond_false, Nat.add_zero]
      congr 2; funext i; fin_cases i <;> simp
    | succ a ih =>
      intro nP v₀
      have hstep : TM2.step prog ⟨some (.mulOuter j), v₀, mkS [] y.length w.length (a + 1) nP 0⟩ =
          some ⟨some (.mulInner j), (some true, none), mkS [] y.length w.length a nP 0⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_succ, List.head?_cons,
          List.tail_cons, Option.isSome_some, Bool.cond_true]
        congr 2; funext i; fin_cases i <;> simp
      have hin := hMulInner j a y.length nP 0 (some true, none)
      simp only [Nat.zero_add] at hin
      have hres := hMulRestore j a 0 (nP + y.length) y.length (none, none)
      simp only [Nat.zero_add] at hres
      have hrest := ih (nP + y.length) (none, none)
      have hcomb := evalsToInTime_trans' (evalsToInTime_step hstep)
        (evalsToInTime_trans' hin (evalsToInTime_trans' hres hrest))
      rw [show nP + y.length + a * y.length = nP + (a + 1) * y.length by ring] at hcomb
      exact evalsToInTime_mono hcomb (by ring_nf; omega)
  have hMoveProd : ∀ (j : Fin d) (a u : ℕ) (v₀ : σ),
      EvalsToInTime (TM2.step prog)
        ⟨some (.moveProd j), v₀, mkS [] y.length w.length a u 0⟩
        (some ⟨some (.addCoeff ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩), (none, none),
          mkS [] y.length w.length (a + u) 0 0⟩)
        (u + 1) := by
    intro j a u
    induction u generalizing a with
    | zero =>
      intro v₀
      apply evalsToInTime_step
      simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_zero, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.cond_false, Nat.add_zero]
      congr 2; funext i; fin_cases i <;> simp
    | succ u ih =>
      intro v₀
      have hstep : TM2.step prog ⟨some (.moveProd j), v₀, mkS [] y.length w.length a (u + 1) 0⟩ =
          some ⟨some (.moveProd j), (some true, none), mkS [] y.length w.length (a + 1) u 0⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_succ, List.head?_cons,
          List.tail_cons, Option.isSome_some, Bool.cond_true]
        congr 2; funext i; fin_cases i <;> simp [List.replicate_succ]
      have hrest := ih (a + 1) (some true, none)
      have hcomb := evalsToInTime_trans' (evalsToInTime_step hstep) hrest
      rw [show a + 1 + u = a + (u + 1) by omega] at hcomb
      exact evalsToInTime_mono hcomb (by omega)
  -- Run Horner from stage 0 up to stage k (≤ d):
  let B : ℕ := 4 * pS.eval lin.length * (lin.length + 1) + 4
  have hpS_bound : ∀ k ≤ d, hornerVal p y.length k ≤ pS.eval lin.length := by
    intro k hk
    have h1 := hornerVal_le_eval_succ p y.length hk
    have h2 : p.eval (y.length + 1) ≤ pS.eval lin.length := by
      simpa [pS, Polynomial.eval_comp] using poly_eval_mono p (Nat.add_le_add_right hYle 1)
    exact h1.trans h2
  have hHorner : ∀ (k : ℕ) (hk : k ≤ d),
      EvalsToInTime (TM2.step prog)
        ⟨some (.addCoeff ⟨0, Nat.succ_pos d⟩), (none, none),
          mkS [] y.length w.length 0 0 0⟩
        (some ⟨some (.addCoeff ⟨k, Nat.lt_succ_of_le hk⟩), (none, none),
          mkS [] y.length w.length (if k = 0 then 0 else hornerVal p y.length (k - 1) * y.length) 0 0⟩)
        (k * B) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using EvalsToInTime.refl (TM2.step prog)
        ⟨some (.addCoeff ⟨0, Nat.succ_pos d⟩), (none, none), mkS [] y.length w.length 0 0 0⟩
    | succ k ih =>
      intro hk
      have hk_lt : k < d := by omega
      have hprev := ih (le_of_lt hk_lt)
      set prevAcc := if k = 0 then 0 else hornerVal p y.length (k - 1) * y.length
      have hadd_eq : p.coeff (d - k) + prevAcc = hornerVal p y.length k := by
        cases k with
        | zero => simp [prevAcc, hornerVal, d]
        | succ k' =>
          simp only [prevAcc, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hornerVal, d]
          omega
      have hAdd : TM2.step prog
          ⟨some (.addCoeff ⟨k, Nat.lt_succ_of_le (le_of_lt hk_lt)⟩), (none, none),
            mkS [] y.length w.length prevAcc 0 0⟩ =
          some ⟨some (.mulOuter ⟨k, hk_lt⟩), (none, none),
            mkS [] y.length w.length (hornerVal p y.length k) 0 0⟩ := by
        simp only [TM2.step, prog, stepAux_pushN, hk_lt, ↓reduceDIte, TM2.stepAux]
        congr 2; funext i; fin_cases i <;>
          simp [mkS, ← List.replicate_add, hadd_eq]
      have hMul := hMulOuter ⟨k, hk_lt⟩ (hornerVal p y.length k) 0 (none, none)
      simp only [Nat.zero_add] at hMul
      have hMov := hMoveProd ⟨k, hk_lt⟩ 0 (hornerVal p y.length k * y.length) (none, none)
      simp only [Nat.zero_add] at hMov
      have hstep := evalsToInTime_trans' hprev
        (evalsToInTime_trans' (evalsToInTime_step hAdd)
          (evalsToInTime_trans' hMul hMov))
      have hle_step : 1 + (hornerVal p y.length k * (2 * y.length + 3) + 1) +
          (hornerVal p y.length k * y.length + 1) ≤ B := by
        have hv := hpS_bound k (le_of_lt hk_lt)
        have hmul1 : hornerVal p y.length k * (3 * y.length + 3) ≤
            pS.eval lin.length * (4 * (lin.length + 1)) :=
          Nat.mul_le_mul hv (by omega)
        dsimp only [B]
        nlinarith
      have hnorm : (if k + 1 = 0 then 0 else hornerVal p y.length (k + 1 - 1) * y.length) =
          hornerVal p y.length k * y.length := by simp
      rw [hnorm]
      refine evalsToInTime_mono hstep ?_
      have hle' : k * B + (1 + (hornerVal p y.length k * (2 * y.length + 3) + 1 +
          (hornerVal p y.length k * y.length + 1))) ≤ k * B + B := by omega
      exact hle'.trans_eq (Nat.succ_mul k B).symm
  have hS3a := hHorner d le_rfl
  -- Final addCoeff at idx = d jumps to cmp with stkAcc = p.eval y.length!
  have hFinalAdd : TM2.step prog
      ⟨some (.addCoeff ⟨d, Nat.lt_succ_self d⟩), (none, none),
        mkS [] y.length w.length (if d = 0 then 0 else hornerVal p y.length (d - 1) * y.length) 0 0⟩ =
      some ⟨some .cmp, (none, none),
        mkS [] y.length w.length (p.eval y.length) 0 0⟩ := by
    have hval : p.coeff 0 +
        (if d = 0 then 0 else hornerVal p y.length (d - 1) * y.length) = p.eval y.length := by
      rw [← hornerVal_natDegree p y.length]
      cases hd : d with
      | zero => simp [hornerVal, d, hd]
      | succ d' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [show p.natDegree = d' + 1 from hd, hornerVal, show p.natDegree - (d' + 1) = 0 by omega]
        omega
    simp only [TM2.step, prog, stepAux_pushN, lt_irrefl, ↓reduceDIte, TM2.stepAux]
    congr 2; funext i; fin_cases i
    · simp [mkS]
    · simp [mkS]
    · simp [mkS]
    · simp only [Function.update, mkS, Nat.sub_self, ← List.replicate_add, hval]
      change (if h : (3 : Fin 6) = 3 then List.replicate (Polynomial.eval y.length p) true else _) = _
      rw [dif_pos rfl]
    · simp [mkS]
    · simp [mkS]
  -- Stage 4: cmp + clearAcc + clearW + clearY + emit
  have hCmp : ∀ (a b : ℕ) (v₀ : σ),
      Σ' (a' : ℕ) (b' : ℕ) (v₁ : σ), PProd (a' ≤ a ∧ b' ≤ b)
        (EvalsToInTime (TM2.step prog)
          ⟨some .cmp, v₀, mkS [] y.length a b 0 0⟩
          (some ⟨some (.clearAcc (decide (a ≤ b))), v₁, mkS [] y.length a' b' 0 0⟩)
          (a + 1)) := by
    intro a
    induction a with
    | zero =>
      intro b v₀
      refine ⟨0, b.pred, (none, (List.replicate b true).head?), ⟨le_rfl, Nat.pred_le b⟩, ?_⟩
      apply evalsToInTime_step
      simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_zero, List.head?_nil,
        List.tail_nil, Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2), Option.isNone_none,
        Bool.cond_true, Nat.zero_le, decide_true]
      congr 2; funext i; fin_cases i <;> simp [List.tail_replicate]
    | succ a ih =>
      intro b v₀
      cases b with
      | zero =>
        refine ⟨a, 0, (some true, none), ⟨Nat.le_succ a, le_rfl⟩, ?_⟩
        refine evalsToInTime_mono (evalsToInTime_step ?_) (by omega)
        simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_succ, List.replicate_zero,
          List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
          Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2), Option.isNone_some,
          Option.isNone_none, Bool.cond_false, Bool.cond_true, Nat.not_succ_le_zero, decide_false]
        congr 2; funext i; fin_cases i <;> simp
      | succ b =>
        have hstep : TM2.step prog ⟨some .cmp, v₀, mkS [] y.length (a + 1) (b + 1) 0 0⟩ =
            some ⟨some .cmp, (some true, some true), mkS [] y.length a b 0 0⟩ := by
          simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_succ, List.head?_cons,
            List.tail_cons, Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2),
            Option.isNone_some, Bool.cond_false]
          congr 2; funext i; fin_cases i <;> simp
        rcases ih b (some true, some true) with ⟨a', b', v₁, ⟨ha', hb'⟩, hrest⟩
        refine ⟨a', b', v₁, ⟨ha'.trans (Nat.le_succ a), hb'.trans (Nat.le_succ b)⟩, ?_⟩
        have hdec : decide (a ≤ b) = decide (a + 1 ≤ b + 1) := by simp
        rw [hdec] at hrest
        exact evalsToInTime_mono (evalsToInTime_trans' (evalsToInTime_step hstep) hrest) (by omega)
  rcases hCmp w.length (p.eval y.length) (none, none) with ⟨w', a', vCmp, ⟨hw', ha'⟩, hS4a⟩
  let res : Bool := decide (w.length ≤ p.eval y.length)
  -- Clear helpers
  have hClearAcc : ∀ (u : ℕ) (v₀ : σ),
      EvalsToInTime (TM2.step prog)
        ⟨some (.clearAcc res), v₀, mkS [] y.length w' u 0 0⟩
        (some ⟨some (.clearW res), (none, none), mkS [] y.length w' 0 0 0⟩)
        (u + 1) := by
    intro u
    induction u with
    | zero =>
      intro v₀; apply evalsToInTime_step
      simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_zero, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.cond_false]
      congr 2; funext i; fin_cases i <;> simp
    | succ u ih =>
      intro v₀
      have hstep : TM2.step prog ⟨some (.clearAcc res), v₀, mkS [] y.length w' (u + 1) 0 0⟩ =
          some ⟨some (.clearAcc res), (some true, none), mkS [] y.length w' u 0 0⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_succ, List.head?_cons,
          List.tail_cons, Option.isSome_some, Bool.cond_true]
        congr 2; funext i; fin_cases i <;> simp
      exact evalsToInTime_mono (evalsToInTime_trans' (evalsToInTime_step hstep) (ih _)) (by omega)
  have hClearW : ∀ (u : ℕ) (v₀ : σ),
      EvalsToInTime (TM2.step prog)
        ⟨some (.clearW res), v₀, mkS [] y.length u 0 0 0⟩
        (some ⟨some (.clearY res), (none, none), mkS [] y.length 0 0 0 0⟩)
        (u + 1) := by
    intro u
    induction u with
    | zero =>
      intro v₀; apply evalsToInTime_step
      simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_zero, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.cond_false]
      congr 2; funext i; fin_cases i <;> simp
    | succ u ih =>
      intro v₀
      have hstep : TM2.step prog ⟨some (.clearW res), v₀, mkS [] y.length (u + 1) 0 0 0⟩ =
          some ⟨some (.clearW res), (some true, none), mkS [] y.length u 0 0 0⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_succ, List.head?_cons,
          List.tail_cons, Option.isSome_some, Bool.cond_true]
        congr 2; funext i; fin_cases i <;> simp
      exact evalsToInTime_mono (evalsToInTime_trans' (evalsToInTime_step hstep) (ih _)) (by omega)
  have hClearY : ∀ (u : ℕ) (v₀ : σ),
      EvalsToInTime (TM2.step prog)
        ⟨some (.clearY res), v₀, mkS [] u 0 0 0 0⟩
        (some ⟨some (.emit res), (none, none), mkS [] 0 0 0 0 0⟩)
        (u + 1) := by
    intro u
    induction u with
    | zero =>
      intro v₀; apply evalsToInTime_step
      simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_zero, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.cond_false]
      congr 2; funext i; fin_cases i <;> simp
    | succ u ih =>
      intro v₀
      have hstep : TM2.step prog ⟨some (.clearY res), v₀, mkS [] (u + 1) 0 0 0 0⟩ =
          some ⟨some (.clearY res), (some true, none), mkS [] u 0 0 0 0⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, mkS, List.replicate_succ, List.head?_cons,
          List.tail_cons, Option.isSome_some, Bool.cond_true]
        congr 2; funext i; fin_cases i <;> simp
      exact evalsToInTime_mono (evalsToInTime_trans' (evalsToInTime_step hstep) (ih _)) (by omega)
  have hEmit : EvalsToInTime (TM2.step prog)
      ⟨some (.emit res), (none, none), mkS [] 0 0 0 0 0⟩
      (some (haltList tm ((BitstringEncoding.bitEncode res).map (Equiv.refl Bool).invFun))) 1 := by
    apply evalsToInTime_step
    have hmap : [res].map (Equiv.refl Bool).invFun = [res] := List.map_id [res]
    simp only [TM2.step, prog, TM2.stepAux, bitEncode_bool_eq, haltList, tm]
    congr 2; funext i; fin_cases i <;> simp [mkS, hmap]
  have hall := evalsToInTime_trans' hS1
    (evalsToInTime_trans' hS2
      (evalsToInTime_trans' hS3a
        (evalsToInTime_trans' (evalsToInTime_step hFinalAdd)
          (evalsToInTime_trans' hS4a
            (evalsToInTime_trans' (hClearAcc a' vCmp)
              (evalsToInTime_trans' (hClearW w' (none, none))
                (evalsToInTime_trans' (hClearY y.length (none, none)) hEmit)))))))
  refine evalsToInTime_mono hall ?_
  have ha'_le : a' ≤ pS.eval lin.length := by
    have hpe : p.eval y.length ≤ pS.eval lin.length := by
      simpa [pS, Polynomial.eval_comp] using poly_eval_mono p (by omega : y.length ≤ lin.length + 1)
    exact ha'.trans hpe
  simp only [totalPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  dsimp only [B]
  nlinarith

end OMA_Pudlak_UP_R1_H1

theorem OMA.solution : OMA.R_PudlakFiniteDomain_up_no_complete_language_R1.H1 := by
  intro A B hred hB
  rcases hred with ⟨f, hf, hAB⟩
  rcases hB with ⟨p, R, hR, hB_acc, hB_uniq⟩
  rcases hf with ⟨M_f⟩
  let C_f := OMA_Pudlak_UP_R1_H1.tmPushBound M_f.tm
  let q : Polynomial ℕ :=
    Polynomial.X + (M_f.time.comp (Polynomial.C 3 * Polynomial.X)) * Polynomial.C C_f
  have hflen : ∀ x : List Bool, (f x).length ≤ q.eval x.length := by
    intro x
    have h : (BitstringEncoding.bitEncode (f x)).length ≤
        (BitstringEncoding.bitEncode x).length +
          M_f.time.eval (BitstringEncoding.bitEncode x).length * C_f :=
      OMA_Pudlak_UP_R1_H1.tm2_output_length_bound M_f x
    rw [OMA_Pudlak_UP_R1_H1.length_bitEncode_listBool,
      OMA_Pudlak_UP_R1_H1.length_bitEncode_listBool] at h
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  let p' : Polynomial ℕ := p.comp q
  let R' : List Bool × List Bool → Bool :=
    fun pw => decide (pw.2.length ≤ p.eval (f pw.1).length) && R (f pw.1, pw.2)
  have hR'_poly : IsPolyTime R' := by
    have h1 : IsPolyTime (fun pw : List Bool × List Bool => (f pw.1, pw.2)) :=
      OMA_Pudlak_UP_R1_H1.isPolyTime_prodMap_left ⟨M_f⟩
    have h2 : IsPolyTime (fun pw : List Bool × List Bool =>
        (decide (pw.2.length ≤ p.eval pw.1.length), R pw)) :=
      OMA_Pudlak_UP_R1_H1.isPolyTime_prodMk (OMA_Pudlak_UP_R1_H1.isPolyTime_lenLePoly p) hR
    have h3 : IsPolyTime ((fun pb : Bool × Bool => pb.1 && pb.2) ∘
        ((fun pw : List Bool × List Bool =>
          (decide (pw.2.length ≤ p.eval pw.1.length), R pw)) ∘
        (fun pw : List Bool × List Bool => (f pw.1, pw.2)))) :=
      OMA_Pudlak_UP_R1_H1.isPolyTime_comp (OMA_Pudlak_UP_R1_H1.isPolyTime_comp h1 h2)
        OMA_Pudlak_UP_R1_H1.isPolyTime_boolAnd
    exact h3
  refine ⟨p', R', hR'_poly, ?_, ?_⟩
  · intro x
    rw [hAB x, hB_acc (f x)]
    constructor
    · rintro ⟨w, hwlen, hwR⟩
      refine ⟨w, ?_, ?_⟩
      · exact hwlen.trans (by
          simpa [p', Polynomial.eval_comp] using OMA_Pudlak_UP_R1_H1.poly_eval_mono p (hflen x))
      · simp [R', hwlen, hwR]
    · rintro ⟨w, _, hwR'⟩
      simp only [R', Bool.and_eq_true, decide_eq_true_eq] at hwR'
      exact ⟨w, hwR'.1, hwR'.2⟩
  · intro x w w' _ _ hw hw'
    simp only [R', Bool.and_eq_true, decide_eq_true_eq] at hw hw'
    exact hB_uniq (f x) w w' hw.1 hw'.1 hw.2 hw'.2
