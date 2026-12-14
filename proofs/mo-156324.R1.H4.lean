import OMAReductions.R_mo_156324_R1
import Mathlib

namespace CompH4

open Turing StateTransition

private abbrev CompK (M1 M2 : TM2ComputableAux Bool Bool) : Type :=
  M1.tm.K ⊕ M2.tm.K ⊕ Unit

private abbrev CompΓ (M1 M2 : TM2ComputableAux Bool Bool) : CompK M1 M2 → Type
  | Sum.inl k => M1.tm.Γ k
  | Sum.inr (Sum.inl k) => M2.tm.Γ k
  | Sum.inr (Sum.inr ()) => Bool

private abbrev CompΛ (M1 M2 : TM2ComputableAux Bool Bool) : Type :=
  M1.tm.Λ ⊕ Bool ⊕ M2.tm.Λ

private abbrev Compσ (M1 M2 : TM2ComputableAux Bool Bool) : Type :=
  M1.tm.σ × M2.tm.σ × Option Bool

private abbrev kBuf (M1 M2 : TM2ComputableAux Bool Bool) : CompK M1 M2 :=
  Sum.inr (Sum.inr ())

private abbrev lCopy1 (M1 M2 : TM2ComputableAux Bool Bool) : CompΛ M1 M2 :=
  Sum.inr (Sum.inl false)

private abbrev lCopy2 (M1 M2 : TM2ComputableAux Bool Bool) : CompΛ M1 M2 :=
  Sum.inr (Sum.inl true)

private def liftStmt1 (M1 M2 : TM2ComputableAux Bool Bool) :
    TM2.Stmt M1.tm.Γ M1.tm.Λ M1.tm.σ → TM2.Stmt (CompΓ M1 M2) (CompΛ M1 M2) (Compσ M1 M2)
  | TM2.Stmt.push k fn q =>
      TM2.Stmt.push (Sum.inl k) (fun s => fn s.1) (liftStmt1 M1 M2 q)
  | TM2.Stmt.peek k fn q =>
      TM2.Stmt.peek (Sum.inl k) (fun s o => (fn s.1 o, s.2.1, s.2.2)) (liftStmt1 M1 M2 q)
  | TM2.Stmt.pop k fn q =>
      TM2.Stmt.pop (Sum.inl k) (fun s o => (fn s.1 o, s.2.1, s.2.2)) (liftStmt1 M1 M2 q)
  | TM2.Stmt.load fn q =>
      TM2.Stmt.load (fun s => (fn s.1, s.2.1, s.2.2)) (liftStmt1 M1 M2 q)
  | TM2.Stmt.branch fn q1 q2 =>
      TM2.Stmt.branch (fun s => fn s.1) (liftStmt1 M1 M2 q1) (liftStmt1 M1 M2 q2)
  | TM2.Stmt.goto fn =>
      TM2.Stmt.goto (fun s => Sum.inl (fn s.1))
  | TM2.Stmt.halt =>
      TM2.Stmt.goto (fun _ => lCopy1 M1 M2)

private def liftStmt2 (M1 M2 : TM2ComputableAux Bool Bool) :
    TM2.Stmt M2.tm.Γ M2.tm.Λ M2.tm.σ → TM2.Stmt (CompΓ M1 M2) (CompΛ M1 M2) (Compσ M1 M2)
  | TM2.Stmt.push k fn q =>
      TM2.Stmt.push (Sum.inr (Sum.inl k)) (fun s => fn s.2.1) (liftStmt2 M1 M2 q)
  | TM2.Stmt.peek k fn q =>
      TM2.Stmt.peek (Sum.inr (Sum.inl k)) (fun s o => (s.1, fn s.2.1 o, s.2.2)) (liftStmt2 M1 M2 q)
  | TM2.Stmt.pop k fn q =>
      TM2.Stmt.pop (Sum.inr (Sum.inl k)) (fun s o => (s.1, fn s.2.1 o, s.2.2)) (liftStmt2 M1 M2 q)
  | TM2.Stmt.load fn q =>
      TM2.Stmt.load (fun s => (s.1, fn s.2.1, s.2.2)) (liftStmt2 M1 M2 q)
  | TM2.Stmt.branch fn q1 q2 =>
      TM2.Stmt.branch (fun s => fn s.2.1) (liftStmt2 M1 M2 q1) (liftStmt2 M1 M2 q2)
  | TM2.Stmt.goto fn =>
      TM2.Stmt.goto (fun s => Sum.inr (Sum.inr (fn s.2.1)))
  | TM2.Stmt.halt =>
      TM2.Stmt.halt

private def copy1Stmt (M1 M2 : TM2ComputableAux Bool Bool) :
    TM2.Stmt (CompΓ M1 M2) (CompΛ M1 M2) (Compσ M1 M2) :=
  TM2.Stmt.pop (Sum.inl M1.tm.k₁) (fun s o => (s.1, s.2.1, o.map M1.outputAlphabet)) <|
    TM2.Stmt.branch (fun s => s.2.2.isSome)
      (TM2.Stmt.push (kBuf M1 M2) (fun s => s.2.2.getD false) <|
        TM2.Stmt.load (fun s => (s.1, s.2.1, none)) <|
          TM2.Stmt.goto (fun _ => lCopy1 M1 M2))
      (TM2.Stmt.load (fun s => (s.1, s.2.1, none)) <|
        TM2.Stmt.goto (fun _ => lCopy2 M1 M2))

private def copy2Stmt (M1 M2 : TM2ComputableAux Bool Bool) :
    TM2.Stmt (CompΓ M1 M2) (CompΛ M1 M2) (Compσ M1 M2) :=
  TM2.Stmt.pop (kBuf M1 M2) (fun s o => (s.1, s.2.1, o)) <|
    TM2.Stmt.branch (fun s => s.2.2.isSome)
      (TM2.Stmt.push (Sum.inr (Sum.inl M2.tm.k₀))
          (fun s => M2.inputAlphabet.invFun (s.2.2.getD false)) <|
        TM2.Stmt.load (fun s => (s.1, s.2.1, none)) <|
          TM2.Stmt.goto (fun _ => lCopy2 M1 M2))
      (TM2.Stmt.load (fun s => (s.1, s.2.1, none)) <|
        TM2.Stmt.goto (fun _ => Sum.inr (Sum.inr M2.tm.main)))

private abbrev compTM (M1 M2 : TM2ComputableAux Bool Bool) : FinTM2 where
  K := CompK M1 M2
  kDecidableEq := inferInstance
  kFin := by
    letI := M1.tm.kFin
    letI := M2.tm.kFin
    infer_instance
  k₀ := Sum.inl M1.tm.k₀
  k₁ := Sum.inr (Sum.inl M2.tm.k₁)
  Γ := CompΓ M1 M2
  Λ := CompΛ M1 M2
  main := Sum.inl M1.tm.main
  ΛFin := by
    letI := M1.tm.ΛFin
    letI := M2.tm.ΛFin
    infer_instance
  σ := Compσ M1 M2
  initialState := (M1.tm.initialState, M2.tm.initialState, none)
  σFin := by
    letI := M1.tm.σFin
    letI := M2.tm.σFin
    infer_instance
  Γk₀Fin := M1.tm.Γk₀Fin
  m
    | Sum.inl l => liftStmt1 M1 M2 (M1.tm.m l)
    | Sum.inr (Sum.inl false) => copy1Stmt M1 M2
    | Sum.inr (Sum.inl true) => copy2Stmt M1 M2
    | Sum.inr (Sum.inr l) => liftStmt2 M1 M2 (M2.tm.m l)

private def liftStk1 (M1 M2 : TM2ComputableAux Bool Bool)
    (S : ∀ k, List (M1.tm.Γ k)) : ∀ k : CompK M1 M2, List (CompΓ M1 M2 k)
  | Sum.inl k => S k
  | Sum.inr (Sum.inl _) => []
  | Sum.inr (Sum.inr ()) => []

private def liftStk2 (M1 M2 : TM2ComputableAux Bool Bool)
    (S : ∀ k, List (M2.tm.Γ k)) : ∀ k : CompK M1 M2, List (CompΓ M1 M2 k)
  | Sum.inl _ => []
  | Sum.inr (Sum.inl k) => S k
  | Sum.inr (Sum.inr ()) => []

private def copy1Stk (M1 M2 : TM2ComputableAux Bool Bool)
    (xs : List (M1.tm.Γ M1.tm.k₁)) (bs : List Bool) :
    ∀ k : CompK M1 M2, List (CompΓ M1 M2 k)
  | Sum.inl k =>
      @dite (List (M1.tm.Γ k)) (k = M1.tm.k₁) (M1.tm.kDecidableEq k M1.tm.k₁)
        (fun h => by rw [h]; exact xs) (fun _ => [])
  | Sum.inr (Sum.inl _) => []
  | Sum.inr (Sum.inr ()) => bs

private def copy2Stk (M1 M2 : TM2ComputableAux Bool Bool)
    (bs : List Bool) (ys : List (M2.tm.Γ M2.tm.k₀)) :
    ∀ k : CompK M1 M2, List (CompΓ M1 M2 k)
  | Sum.inl _ => []
  | Sum.inr (Sum.inl k) =>
      @dite (List (M2.tm.Γ k)) (k = M2.tm.k₀) (M2.tm.kDecidableEq k M2.tm.k₀)
        (fun h => by rw [h]; exact ys) (fun _ => [])
  | Sum.inr (Sum.inr ()) => bs

private def liftCfg1 (M1 M2 : TM2ComputableAux Bool Bool) (c : M1.tm.Cfg) :
    (compTM M1 M2).Cfg where
  l := match c.l with
    | some l => some (Sum.inl l)
    | none => some (lCopy1 M1 M2)
  var := (c.var, M2.tm.initialState, none)
  stk := liftStk1 M1 M2 c.stk

private def liftCfg2 (M1 M2 : TM2ComputableAux Bool Bool) (c : M2.tm.Cfg) :
    (compTM M1 M2).Cfg where
  l := c.l.map (fun l => Sum.inr (Sum.inr l))
  var := (M1.tm.initialState, c.var, none)
  stk := liftStk2 M1 M2 c.stk

private def copy1Cfg (M1 M2 : TM2ComputableAux Bool Bool)
    (xs : List (M1.tm.Γ M1.tm.k₁)) (bs : List Bool) : (compTM M1 M2).Cfg where
  l := some (lCopy1 M1 M2)
  var := (M1.tm.initialState, M2.tm.initialState, none)
  stk := copy1Stk M1 M2 xs bs

private def copy2Cfg (M1 M2 : TM2ComputableAux Bool Bool)
    (bs : List Bool) (ys : List (M2.tm.Γ M2.tm.k₀)) : (compTM M1 M2).Cfg where
  l := some (lCopy2 M1 M2)
  var := (M1.tm.initialState, M2.tm.initialState, none)
  stk := copy2Stk M1 M2 bs ys

private lemma iterate_bind_none {α : Type*} (step : α → Option α) (n : ℕ) :
    (flip bind step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih

private lemma update_liftStk1 (M1 M2 : TM2ComputableAux Bool Bool)
    (S : ∀ k, List (M1.tm.Γ k)) (k : M1.tm.K) (val : List (M1.tm.Γ k)) :
    Function.update (liftStk1 M1 M2 S) (Sum.inl k) val =
      liftStk1 M1 M2 (Function.update S k val) := by
  funext s
  cases s with
  | inl k' =>
      by_cases h : k' = k
      · subst h
        simp [liftStk1]
      · have h' : (Sum.inl k' : CompK M1 M2) ≠ Sum.inl k := by
          intro heq
          exact h (Sum.inl.inj heq)
        rw [Function.update_of_ne h']
        simp [liftStk1, Function.update_of_ne h]
  | inr s' =>
      cases s' with
      | inl k' =>
          have h' : (Sum.inr (Sum.inl k') : CompK M1 M2) ≠ Sum.inl k := by simp
          rw [Function.update_of_ne h']
          rfl
      | inr u =>
          cases u
          have h' : (Sum.inr (Sum.inr ()) : CompK M1 M2) ≠ Sum.inl k := by simp
          rw [Function.update_of_ne h']
          rfl

private lemma update_liftStk2 (M1 M2 : TM2ComputableAux Bool Bool)
    (S : ∀ k, List (M2.tm.Γ k)) (k : M2.tm.K) (val : List (M2.tm.Γ k)) :
    Function.update (liftStk2 M1 M2 S) (Sum.inr (Sum.inl k)) val =
      liftStk2 M1 M2 (Function.update S k val) := by
  funext s
  cases s with
  | inl k' =>
      have h' : (Sum.inl k' : CompK M1 M2) ≠ Sum.inr (Sum.inl k) := by simp
      rw [Function.update_of_ne h']
      rfl
  | inr s' =>
      cases s' with
      | inl k' =>
          by_cases h : k' = k
          · subst h
            simp [liftStk2]
          · have h' : (Sum.inr (Sum.inl k') : CompK M1 M2) ≠ Sum.inr (Sum.inl k) := by
              intro heq
              exact h (Sum.inl.inj (Sum.inr.inj heq))
            rw [Function.update_of_ne h']
            simp [liftStk2, Function.update_of_ne h]
      | inr u =>
          cases u
          have h' : (Sum.inr (Sum.inr ()) : CompK M1 M2) ≠ Sum.inr (Sum.inl k) := by simp
          rw [Function.update_of_ne h']
          rfl

private lemma stepAux_liftStmt1 (M1 M2 : TM2ComputableAux Bool Bool)
    (q : TM2.Stmt M1.tm.Γ M1.tm.Λ M1.tm.σ) (v : M1.tm.σ) (S : ∀ k, List (M1.tm.Γ k)) :
    (TM2.stepAux (liftStmt1 M1 M2 q) (v, M2.tm.initialState, none) (liftStk1 M1 M2 S) :
        (compTM M1 M2).Cfg) =
      liftCfg1 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k fn q ih =>
      simp only [liftStmt1, TM2.stepAux, liftStk1]
      rw [update_liftStk1]
      exact ih v _
  | peek k fn q ih =>
      simp only [liftStmt1, TM2.stepAux, liftStk1]
      exact ih _ S
  | pop k fn q ih =>
      simp only [liftStmt1, TM2.stepAux, liftStk1]
      rw [update_liftStk1]
      exact ih _ _
  | load fn q ih =>
      simp only [liftStmt1, TM2.stepAux]
      exact ih _ S
  | branch fn q1 q2 ih1 ih2 =>
      simp only [liftStmt1, TM2.stepAux]
      cases fn v
      · exact ih2 v S
      · exact ih1 v S
  | goto fn =>
      rfl
  | halt =>
      rfl

private lemma stepAux_liftStmt2 (M1 M2 : TM2ComputableAux Bool Bool)
    (q : TM2.Stmt M2.tm.Γ M2.tm.Λ M2.tm.σ) (v : M2.tm.σ) (S : ∀ k, List (M2.tm.Γ k)) :
    (TM2.stepAux (liftStmt2 M1 M2 q) (M1.tm.initialState, v, none) (liftStk2 M1 M2 S) :
        (compTM M1 M2).Cfg) =
      liftCfg2 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k fn q ih =>
      simp only [liftStmt2, TM2.stepAux, liftStk2]
      rw [update_liftStk2]
      exact ih v _
  | peek k fn q ih =>
      simp only [liftStmt2, TM2.stepAux, liftStk2]
      exact ih _ S
  | pop k fn q ih =>
      simp only [liftStmt2, TM2.stepAux, liftStk2]
      rw [update_liftStk2]
      exact ih _ _
  | load fn q ih =>
      simp only [liftStmt2, TM2.stepAux]
      exact ih _ S
  | branch fn q1 q2 ih1 ih2 =>
      simp only [liftStmt2, TM2.stepAux]
      cases fn v
      · exact ih2 v S
      · exact ih1 v S
  | goto fn =>
      rfl
  | halt =>
      rfl

private lemma lift_iter1 (M1 M2 : TM2ComputableAux Bool Bool) :
    ∀ (n : ℕ) (c c' : M1.tm.Cfg),
      (flip bind M1.tm.step)^[n] (some c) = some c' →
      (flip bind (compTM M1 M2).step)^[n] (some (liftCfg1 M1 M2 c)) =
        some (liftCfg1 M1 M2 c') := by
  intro n
  induction n with
  | zero =>
      intro c c' h
      simp only [Function.iterate_zero_apply] at h
      cases h
      rfl
  | succ n ih =>
      intro c c' h
      rw [Function.iterate_succ_apply] at h ⊢
      rcases c with ⟨l, v, S⟩
      cases l with
      | none =>
          change (flip bind M1.tm.step)^[n] none = some c' at h
          rw [iterate_bind_none] at h
          cases h
      | some l1 =>
          change (flip bind M1.tm.step)^[n] (some (TM2.stepAux (M1.tm.m l1) v S)) = some c' at h
          have hstep :
              (compTM M1 M2).step (liftCfg1 M1 M2 ⟨some l1, v, S⟩) =
                some (liftCfg1 M1 M2 (TM2.stepAux (M1.tm.m l1) v S)) :=
            congrArg some (stepAux_liftStmt1 M1 M2 (M1.tm.m l1) v S)
          change (flip bind (compTM M1 M2).step)^[n]
            ((compTM M1 M2).step (liftCfg1 M1 M2 ⟨some l1, v, S⟩)) = _
          rw [hstep]
          exact ih _ _ h

private lemma lift_iter2 (M1 M2 : TM2ComputableAux Bool Bool) :
    ∀ (n : ℕ) (c c' : M2.tm.Cfg),
      (flip bind M2.tm.step)^[n] (some c) = some c' →
      (flip bind (compTM M1 M2).step)^[n] (some (liftCfg2 M1 M2 c)) =
        some (liftCfg2 M1 M2 c') := by
  intro n
  induction n with
  | zero =>
      intro c c' h
      simp only [Function.iterate_zero_apply] at h
      cases h
      rfl
  | succ n ih =>
      intro c c' h
      rw [Function.iterate_succ_apply] at h ⊢
      rcases c with ⟨l, v, S⟩
      cases l with
      | none =>
          change (flip bind M2.tm.step)^[n] none = some c' at h
          rw [iterate_bind_none] at h
          cases h
      | some l2 =>
          change (flip bind M2.tm.step)^[n] (some (TM2.stepAux (M2.tm.m l2) v S)) = some c' at h
          have hstep :
              (compTM M1 M2).step (liftCfg2 M1 M2 ⟨some l2, v, S⟩) =
                some (liftCfg2 M1 M2 (TM2.stepAux (M2.tm.m l2) v S)) :=
            congrArg some (stepAux_liftStmt2 M1 M2 (M2.tm.m l2) v S)
          change (flip bind (compTM M1 M2).step)^[n]
            ((compTM M1 M2).step (liftCfg2 M1 M2 ⟨some l2, v, S⟩)) = _
          rw [hstep]
          exact ih _ _ h

private lemma copy1_step_cons (M1 M2 : TM2ComputableAux Bool Bool)
    (a : M1.tm.Γ M1.tm.k₁) (xs : List (M1.tm.Γ M1.tm.k₁)) (bs : List Bool) :
    (compTM M1 M2).step (copy1Cfg M1 M2 (a :: xs) bs) =
      some (copy1Cfg M1 M2 xs (M1.outputAlphabet a :: bs)) := by
  apply congrArg some
  dsimp only [FinTM2.step, TM2.step, copy1Cfg, compTM, copy1Stmt, TM2.stepAux, copy1Stk]
  simp only [↓reduceDIte, eq_mpr_eq_cast, cast_eq, List.head?_cons, Option.map_some,
    Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
  congr 1
  funext s
  cases s with
  | inl k =>
      have h1 : (Sum.inl k : CompK M1 M2) ≠ kBuf M1 M2 := by simp
      rw [Function.update_of_ne h1]
      by_cases h : k = M1.tm.k₁
      · subst h
        simp [copy1Stk]
      · have h2 : (Sum.inl k : CompK M1 M2) ≠ Sum.inl M1.tm.k₁ := by
          intro heq
          exact h (Sum.inl.inj heq)
        rw [Function.update_of_ne h2]
        simp [copy1Stk, h]
  | inr s' =>
      cases s' with
      | inl k =>
          have h1 : (Sum.inr (Sum.inl k) : CompK M1 M2) ≠ kBuf M1 M2 := by simp
          have h2 : (Sum.inr (Sum.inl k) : CompK M1 M2) ≠ Sum.inl M1.tm.k₁ := by simp
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          rfl
      | inr u =>
          cases u
          have h2 : (Sum.inr (Sum.inr ()) : CompK M1 M2) ≠ Sum.inl M1.tm.k₁ := by simp
          rw [Function.update_self, Function.update_of_ne h2]
          rfl

private lemma copy1_step_nil (M1 M2 : TM2ComputableAux Bool Bool) (bs : List Bool) :
    (compTM M1 M2).step (copy1Cfg M1 M2 [] bs) = some (copy2Cfg M1 M2 bs []) := by
  apply congrArg some
  dsimp only [FinTM2.step, TM2.step, copy1Cfg, copy2Cfg, compTM, copy1Stmt, TM2.stepAux, copy1Stk]
  simp only [↓reduceDIte, eq_mpr_eq_cast, cast_eq, List.head?_nil, Option.map_none,
    Option.isSome_none, cond_false, List.tail_nil]
  congr 1
  funext s
  cases s with
  | inl k =>
      by_cases h : k = M1.tm.k₁
      · subst h
        simp [copy2Stk]
      · have h2 : (Sum.inl k : CompK M1 M2) ≠ Sum.inl M1.tm.k₁ := by
          intro heq
          exact h (Sum.inl.inj heq)
        rw [Function.update_of_ne h2]
        simp [copy1Stk, copy2Stk, h]
  | inr s' =>
      cases s' with
      | inl k =>
          have h2 : (Sum.inr (Sum.inl k) : CompK M1 M2) ≠ Sum.inl M1.tm.k₁ := by simp
          rw [Function.update_of_ne h2]
          by_cases h : k = M2.tm.k₀
          · subst h
            simp [copy1Stk, copy2Stk]
          · simp [copy1Stk, copy2Stk, h]
      | inr u =>
          cases u
          have h2 : (Sum.inr (Sum.inr ()) : CompK M1 M2) ≠ Sum.inl M1.tm.k₁ := by simp
          rw [Function.update_of_ne h2]
          rfl

private lemma copy1_run (M1 M2 : TM2ComputableAux Bool Bool)
    (xs : List (M1.tm.Γ M1.tm.k₁)) (bs : List Bool) :
    (flip bind (compTM M1 M2).step)^[xs.length + 1] (some (copy1Cfg M1 M2 xs bs)) =
      some (copy2Cfg M1 M2 (xs.reverse.map M1.outputAlphabet ++ bs) []) := by
  induction xs generalizing bs with
  | nil =>
      change (compTM M1 M2).step (copy1Cfg M1 M2 [] bs) = some (copy2Cfg M1 M2 bs [])
      exact copy1_step_nil M1 M2 bs
  | cons a xs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      change (flip bind (compTM M1 M2).step)^[xs.length + 1]
        ((compTM M1 M2).step (copy1Cfg M1 M2 (a :: xs) bs)) = _
      rw [copy1_step_cons, ih (M1.outputAlphabet a :: bs)]
      simp

private lemma copy2_step_cons (M1 M2 : TM2ComputableAux Bool Bool)
    (b : Bool) (bs : List Bool) (ys : List (M2.tm.Γ M2.tm.k₀)) :
    (compTM M1 M2).step (copy2Cfg M1 M2 (b :: bs) ys) =
      some (copy2Cfg M1 M2 bs (M2.inputAlphabet.invFun b :: ys)) := by
  apply congrArg some
  dsimp only [FinTM2.step, TM2.step, copy2Cfg, compTM, copy2Stmt, TM2.stepAux, copy2Stk]
  simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
  congr 1
  funext s
  cases s with
  | inl k =>
      have h1 : (Sum.inl k : CompK M1 M2) ≠ Sum.inr (Sum.inl M2.tm.k₀) := by simp
      have h2 : (Sum.inl k : CompK M1 M2) ≠ kBuf M1 M2 := by simp
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
      rfl
  | inr s' =>
      cases s' with
      | inl k =>
          have h2 : (Sum.inr (Sum.inl k) : CompK M1 M2) ≠ kBuf M1 M2 := by simp
          by_cases h : k = M2.tm.k₀
          · subst h
            rw [Function.update_self, Function.update_of_ne h2]
            simp [copy2Stk]
          · have h1 : (Sum.inr (Sum.inl k) : CompK M1 M2) ≠ Sum.inr (Sum.inl M2.tm.k₀) := by
              intro heq
              exact h (Sum.inl.inj (Sum.inr.inj heq))
            rw [Function.update_of_ne h1, Function.update_of_ne h2]
            simp [copy2Stk, h]
      | inr u =>
          cases u
          have h1 : (Sum.inr (Sum.inr ()) : CompK M1 M2) ≠ Sum.inr (Sum.inl M2.tm.k₀) := by simp
          rw [Function.update_of_ne h1, Function.update_self]
          rfl

private lemma copy2_step_nil (M1 M2 : TM2ComputableAux Bool Bool)
    (ys : List (M2.tm.Γ M2.tm.k₀)) :
    (compTM M1 M2).step (copy2Cfg M1 M2 [] ys) =
      some (liftCfg2 M1 M2 (initList M2.tm ys)) := by
  apply congrArg some
  dsimp only [FinTM2.step, TM2.step, copy2Cfg, liftCfg2, initList, compTM, copy2Stmt, TM2.stepAux,
    copy2Stk, Option.map_some]
  simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
  congr 1
  funext s
  cases s with
  | inl k =>
      have h2 : (Sum.inl k : CompK M1 M2) ≠ kBuf M1 M2 := by simp
      rw [Function.update_of_ne h2]
      rfl
  | inr s' =>
      cases s' with
      | inl k =>
          have h2 : (Sum.inr (Sum.inl k) : CompK M1 M2) ≠ kBuf M1 M2 := by simp
          rw [Function.update_of_ne h2]
          rfl
      | inr u =>
          cases u
          rw [Function.update_self]
          rfl

private lemma copy2_run (M1 M2 : TM2ComputableAux Bool Bool)
    (bs : List Bool) (ys : List (M2.tm.Γ M2.tm.k₀)) :
    (flip bind (compTM M1 M2).step)^[bs.length + 1] (some (copy2Cfg M1 M2 bs ys)) =
      some (liftCfg2 M1 M2 (initList M2.tm (bs.reverse.map M2.inputAlphabet.invFun ++ ys))) := by
  induction bs generalizing ys with
  | nil =>
      change (compTM M1 M2).step (copy2Cfg M1 M2 [] ys) =
        some (liftCfg2 M1 M2 (initList M2.tm ys))
      exact copy2_step_nil M1 M2 ys
  | cons b bs ih =>
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      change (flip bind (compTM M1 M2).step)^[bs.length + 1]
        ((compTM M1 M2).step (copy2Cfg M1 M2 (b :: bs) ys)) = _
      rw [copy2_step_cons, ih (M2.inputAlphabet.invFun b :: ys)]
      simp

private lemma liftCfg1_init (M1 M2 : TM2ComputableAux Bool Bool)
    (xs : List (M1.tm.Γ M1.tm.k₀)) :
    liftCfg1 M1 M2 (initList M1.tm xs) = initList (compTM M1 M2) xs := by
  dsimp only [liftCfg1, initList, compTM]
  congr 1
  funext s
  cases s with
  | inl k =>
      by_cases h : k = M1.tm.k₀
      · subst h
        simp [liftStk1]
      · have h' : (Sum.inl k : CompK M1 M2) ≠ Sum.inl M1.tm.k₀ := by
          intro heq
          exact h (Sum.inl.inj heq)
        simp [liftStk1, h, h']
  | inr s' =>
      cases s' with
      | inl k =>
          have h' : (Sum.inr (Sum.inl k) : CompK M1 M2) ≠ Sum.inl M1.tm.k₀ := by simp
          simp [liftStk1, h']
      | inr u =>
          cases u
          have h' : (Sum.inr (Sum.inr ()) : CompK M1 M2) ≠ Sum.inl M1.tm.k₀ := by simp
          simp [liftStk1, h']

private lemma liftCfg1_halt (M1 M2 : TM2ComputableAux Bool Bool)
    (xs : List (M1.tm.Γ M1.tm.k₁)) :
    liftCfg1 M1 M2 (haltList M1.tm xs) = copy1Cfg M1 M2 xs [] := by
  dsimp only [liftCfg1, haltList, copy1Cfg]
  congr 1

private lemma liftCfg2_halt (M1 M2 : TM2ComputableAux Bool Bool)
    (ys : List (M2.tm.Γ M2.tm.k₁)) :
    liftCfg2 M1 M2 (haltList M2.tm ys) = haltList (compTM M1 M2) ys := by
  dsimp only [liftCfg2, haltList, compTM, Option.map_none]
  congr 1
  funext s
  cases s with
  | inl k =>
      have h' : (Sum.inl k : CompK M1 M2) ≠ Sum.inr (Sum.inl M2.tm.k₁) := by simp
      simp [liftStk2, h']
  | inr s' =>
      cases s' with
      | inl k =>
          by_cases h : k = M2.tm.k₁
          · subst h
            simp [liftStk2]
          · have h' : (Sum.inr (Sum.inl k) : CompK M1 M2) ≠ Sum.inr (Sum.inl M2.tm.k₁) := by
              intro heq
              exact h (Sum.inl.inj (Sum.inr.inj heq))
            simp [liftStk2, h, h']
      | inr u =>
          cases u
          have h' : (Sum.inr (Sum.inr ()) : CompK M1 M2) ≠ Sum.inr (Sum.inl M2.tm.k₁) := by simp
          simp [liftStk2, h']

private def maxPush {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | TM2.Stmt.push _ _ q => 1 + maxPush q
  | TM2.Stmt.peek _ _ q => maxPush q
  | TM2.Stmt.pop _ _ q => maxPush q
  | TM2.Stmt.load _ q => maxPush q
  | TM2.Stmt.branch _ q1 q2 => max (maxPush q1) (maxPush q2)
  | TM2.Stmt.goto _ => 0
  | TM2.Stmt.halt => 0

private def totalLen (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) : ℕ :=
  letI := tm.kFin
  ∑ k : tm.K, (S k).length

private lemma totalLen_update_le (tm : FinTM2) (S : ∀ k, List (tm.Γ k))
    (k : tm.K) (val : List (tm.Γ k)) (d : ℕ) (hd : val.length ≤ (S k).length + d) :
    totalLen tm (Function.update S k val) ≤ totalLen tm S + d := by
  let _ := tm.kFin
  unfold totalLen
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun s => (S s).length) (Finset.mem_univ k)]
  have hsum :
      ∑ x ∈ Finset.univ.erase k, (Function.update S k val x).length =
      ∑ x ∈ Finset.univ.erase k, (S x).length := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hne : x ≠ k := (Finset.mem_erase.mp hx).1
    rw [Function.update_of_ne hne]
  rw [hsum, Function.update_self]
  omega

private lemma totalLen_stepAux_le (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) :
    totalLen tm (TM2.stepAux q v S).stk ≤ totalLen tm S + maxPush q := by
  induction q generalizing v S with
  | push k fn q ih =>
      simp only [TM2.stepAux, maxPush]
      have h1 := ih v (Function.update S k (fn v :: S k))
      have h2 := totalLen_update_le tm S k (fn v :: S k) 1 (by simp)
      omega
  | peek k fn q ih =>
      simp only [TM2.stepAux, maxPush]
      exact ih _ S
  | pop k fn q ih =>
      simp only [TM2.stepAux, maxPush]
      have h1 := ih (fn v (S k).head?) (Function.update S k (S k).tail)
      have h2 := totalLen_update_le tm S k (S k).tail 0 (by simp)
      omega
  | load fn q ih =>
      simp only [TM2.stepAux, maxPush]
      exact ih _ S
  | branch fn q1 q2 ih1 ih2 =>
      simp only [TM2.stepAux, maxPush]
      cases fn v
      · simp only [cond_false]
        have h2 := ih2 v S
        have hle : maxPush q2 ≤ max (maxPush q1) (maxPush q2) := le_max_right _ _
        omega
      · simp only [cond_true]
        have h1 := ih1 v S
        have hle : maxPush q1 ≤ max (maxPush q1) (maxPush q2) := le_max_left _ _
        omega
  | goto fn =>
      simp [TM2.stepAux, maxPush]
  | halt =>
      simp [TM2.stepAux, maxPush]

private def stepPushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => maxPush (tm.m l))

private lemma totalLen_iter_le (tm : FinTM2) :
    ∀ (n : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[n] (some c) = some c' →
      totalLen tm c'.stk ≤ totalLen tm c.stk + stepPushBound tm * n := by
  intro n
  induction n with
  | zero =>
      intro c c' h
      simp only [Function.iterate_zero_apply] at h
      cases h
      simp
  | succ n ih =>
      intro c c' h
      rw [Function.iterate_succ_apply] at h
      rcases c with ⟨l, v, S⟩
      cases l with
      | none =>
          change (flip bind tm.step)^[n] none = some c' at h
          rw [iterate_bind_none] at h
          cases h
      | some l0 =>
          change (flip bind tm.step)^[n] (some (TM2.stepAux (tm.m l0) v S)) = some c' at h
          have h1 := ih _ _ h
          have h2 := totalLen_stepAux_le tm (tm.m l0) v S
          have h3 : maxPush (tm.m l0) ≤ stepPushBound tm := by
            let _ := tm.ΛFin
            exact Finset.le_sup (f := fun l : tm.Λ => maxPush (tm.m l)) (Finset.mem_univ l0)
          have hmul : stepPushBound tm * (n + 1) = stepPushBound tm * n + stepPushBound tm := by
            ring
          change totalLen tm c'.stk ≤ totalLen tm S + stepPushBound tm * (n + 1)
          omega

private lemma totalLen_initList (tm : FinTM2) (xs : List (tm.Γ tm.k₀)) :
    totalLen tm (initList tm xs).stk = xs.length := by
  let _ := tm.kFin
  unfold totalLen
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tm.k₀)]
  have hzero : ∑ k ∈ Finset.univ.erase tm.k₀, ((initList tm xs).stk k).length = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hne : k ≠ tm.k₀ := (Finset.mem_erase.mp hk).1
    simp [initList, hne]
  rw [hzero, add_zero]
  simp [initList]

private lemma length_le_totalLen_haltList (tm : FinTM2) (ys : List (tm.Γ tm.k₁)) :
    ys.length ≤ totalLen tm (haltList tm ys).stk := by
  let _ := tm.kFin
  unfold totalLen
  have hle : ((haltList tm ys).stk tm.k₁).length ≤ ∑ k : tm.K, ((haltList tm ys).stk k).length :=
    Finset.single_le_sum (f := fun k : tm.K => ((haltList tm ys).stk k).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ tm.k₁)
  simpa [haltList] using hle

private lemma poly_eval_mono (P : Polynomial ℕ) : Monotone (fun n => P.eval n) := by
  intro a b hab
  dsimp only
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private lemma poly_comp_aux {f g : List Bool → List Bool}
    (M1 : TM2ComputableInPolyTime (id : List Bool → List Bool) id f)
    (M2 : TM2ComputableInPolyTime (id : List Bool → List Bool) id g)
    (hfin1 : ∀ s, Finite (M1.tm.Γ s)) (hfin2 : ∀ s, Finite (M2.tm.Γ s)) :
    OMA.S_mo_156324.PolyTime id id (g ∘ f) := by
  let C1 : ℕ := stepPushBound M1.tm
  let B1 : Polynomial ℕ := Polynomial.X + Polynomial.C C1 * M1.time
  let timeComp : Polynomial ℕ :=
    M1.time + Polynomial.C 2 * B1 + Polynomial.C 2 + M2.time.comp B1
  let A1 := M1.toTM2ComputableAux
  let A2 := M2.toTM2ComputableAux
  refine ⟨{
    tm := compTM A1 A2
    inputAlphabet := M1.inputAlphabet
    outputAlphabet := M2.outputAlphabet
    time := timeComp
    outputsFun := fun x => ?_
  }, ?_⟩
  · have h1 :
        EvalsToInTime M1.tm.step (initList M1.tm (x.map M1.inputAlphabet.invFun))
          (some (haltList M1.tm ((f x).map M1.outputAlphabet.invFun)))
          (M1.time.eval x.length) := M1.outputsFun x
    have h2 :
        EvalsToInTime M2.tm.step (initList M2.tm ((f x).map M2.inputAlphabet.invFun))
          (some (haltList M2.tm ((g (f x)).map M2.outputAlphabet.invFun)))
          (M2.time.eval (f x).length) := M2.outputsFun (f x)
    have hrun1 :
        (flip bind (compTM A1 A2).step)^[h1.steps]
          (some (initList (compTM A1 A2) (x.map M1.inputAlphabet.invFun))) =
        some (copy1Cfg A1 A2 ((f x).map M1.outputAlphabet.invFun) []) := by
      rw [← liftCfg1_init A1 A2, ← liftCfg1_halt A1 A2]
      exact lift_iter1 A1 A2 h1.steps _ _ h1.evals_in_steps
    have hcopy1 :
        (flip bind (compTM A1 A2).step)^[(f x).length + 1]
          (some (copy1Cfg A1 A2 ((f x).map M1.outputAlphabet.invFun) [])) =
        some (copy2Cfg A1 A2 (f x).reverse []) := by
      have hc := copy1_run A1 A2 ((f x).map M1.outputAlphabet.invFun) []
      simpa [A1, List.map_reverse, List.map_map, Function.comp_def] using hc
    have hcopy2 :
        (flip bind (compTM A1 A2).step)^[(f x).length + 1]
          (some (copy2Cfg A1 A2 (f x).reverse [])) =
        some (liftCfg2 A1 A2 (initList M2.tm ((f x).map M2.inputAlphabet.invFun))) := by
      have hc := copy2_run A1 A2 (f x).reverse []
      simpa using hc
    have hrun2 :
        (flip bind (compTM A1 A2).step)^[h2.steps]
          (some (liftCfg2 A1 A2 (initList M2.tm ((f x).map M2.inputAlphabet.invFun)))) =
        some (haltList (compTM A1 A2) ((g (f x)).map M2.outputAlphabet.invFun)) := by
      rw [← liftCfg2_halt A1 A2]
      exact lift_iter2 A1 A2 h2.steps _ _ h2.evals_in_steps
    have hlen_fx : (f x).length ≤ B1.eval x.length := by
      have htot := totalLen_iter_le M1.tm h1.steps _ _ h1.evals_in_steps
      rw [totalLen_initList, List.length_map] at htot
      have hout := length_le_totalLen_haltList M1.tm ((f x).map M1.outputAlphabet.invFun)
      rw [List.length_map] at hout
      have hstep : C1 * h1.steps ≤ C1 * M1.time.eval x.length :=
        Nat.mul_le_mul_left C1 h1.steps_le_m
      have hevalB1 : B1.eval x.length = x.length + C1 * M1.time.eval x.length := by
        simp [B1]
      dsimp only [C1] at hstep hevalB1
      omega
    have hstep2_le : h2.steps ≤ (M2.time.comp B1).eval x.length := by
      rw [Polynomial.eval_comp]
      exact le_trans h2.steps_le_m (poly_eval_mono M2.time hlen_fx)
    refine {
      steps := h2.steps + (((f x).length + 1) + (((f x).length + 1) + h1.steps))
      evals_in_steps := ?_
      steps_le_m := ?_
    }
    · change (flip bind (compTM A1 A2).step)^[h2.steps + (((f x).length + 1) + (((f x).length + 1) + h1.steps))]
          (some (initList (compTM A1 A2) (x.map M1.inputAlphabet.invFun))) =
        some (haltList (compTM A1 A2) ((g (f x)).map M2.outputAlphabet.invFun))
      rw [Function.iterate_add_apply,
          Function.iterate_add_apply (m := (f x).length + 1),
          Function.iterate_add_apply (m := (f x).length + 1),
          hrun1, hcopy1, hcopy2, hrun2]
    · have h1le : h1.steps ≤ M1.time.eval x.length := h1.steps_le_m
      have hevalComp :
          timeComp.eval x.length =
            M1.time.eval x.length + 2 * B1.eval x.length + 2 + (M2.time.comp B1).eval x.length := by
        simp [timeComp]
      simp only [id_eq]
      omega
  · intro s
    cases s with
    | inl k => exact hfin1 k
    | inr s' =>
        cases s' with
        | inl k => exact hfin2 k
        | inr u =>
            cases u
            exact inferInstance

end CompH4

theorem OMA.solution : OMA.R_mo_156324_R1.H4 := by
  intro f g ⟨M1, hfin1⟩ ⟨M2, hfin2⟩
  exact CompH4.poly_comp_aux M1 M2 hfin1 hfin2
