import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3
import Mathlib

/-! Step H2 of ComplexityTheory.P_ne_NP.R2.H3.R3: dense 3-SAT on t ^ 4 variables is the
question whether a padded truth table has a short code.

The encoder writes the table as t ^ 4 zeros, a one, the clause mask, then the padding.
A code is a self-delimiting unary block, an assignment and a mask. The evaluator first
checks that the assignment satisfies every clause selected by the mask of the code. If
the check fails it answers true everywhere, which no table of this shape matches because
the table starts with a zero. If the check passes it reads the bit of the same layout at
the address. Agreement on all addresses forces the unary block to have length t ^ 4 and
the mask of the code to agree with the instance mask on every clause position, so the
assignment of the code satisfies the instance.

The FinTM2 combinator library (everything before the namespace OMA.R3DenseCode) is
copied unchanged from the merged Left to Solve proof of ComplexityTheory.P_ne_NP.R2.H3.R1.H1,
credit @NotoriousPyro, which reuses the Apache-2.0 Left to Solve proofs of
ComplexityTheory.P_eq_BPP.R1 and ComplexityTheory.P_eq_BPP.R1.H2.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1
open ComplexityTheory BitstringEncoding Turing Computability StateTransition

lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- If `f` is computable in polynomial time, then so is `fun p => f p.1`. -/
lemma comp_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => f p.1) := by
  obtain ⟨M⟩ := hf
  let tm := M.tm
  let e : tm.Γ tm.k₀ ≃ Bool := M.inputAlphabet
  let G : Bool ⊕ tm.K → Type := fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) tm.Γ
  let liftStmt : TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool) :=
    @TM2.Stmt.rec tm.K tm.Γ tm.Λ tm.σ
      (fun _ => TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool))
      (fun k f _ ih => TM2.Stmt.push (Sum.inr k) (fun v => f v.1) ih)
      (fun k f _ ih => TM2.Stmt.peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) ih)
      (fun k f _ ih => TM2.Stmt.pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) ih)
      (fun a _ ih => TM2.Stmt.load (fun v => (a v.1, v.2)) ih)
      (fun f _ _ ih₁ ih₂ => TM2.Stmt.branch (fun v => f v.1) ih₁ ih₂)
      (fun f => TM2.Stmt.goto (fun v => Sum.inl (f v.1)))
      TM2.Stmt.halt
  let prog : tm.Λ ⊕ Fin 3 → TM2.Stmt G (tm.Λ ⊕ Fin 3) (tm.σ × Option Bool) :=
    fun q => match q with
    | Sum.inl l => liftStmt (tm.m l)
    | Sum.inr p =>
      if p = 0 then
        .pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2 == some true)
            (.pop (Sum.inl false) (fun v o => (v.1, o)) <|
              .push (Sum.inl true) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 0)
            (.goto fun _ => Sum.inr 1)
      else if p = 1 then
        .pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2.isSome) (.goto fun _ => Sum.inr 1)
            (.goto fun _ => Sum.inr 2)
      else
        .pop (Sum.inl true) (fun v o => (v.1, o)) <|
          .branch (fun v => v.2.isSome)
            (.push (Sum.inr tm.k₀) (fun v => e.symm (v.2.getD false)) <|
              .goto fun _ => Sum.inr 2)
            (.goto fun _ => Sum.inl tm.main)
  let N : FinTM2 :=
    letI := tm.kFin
    letI := tm.ΛFin
    letI := tm.σFin
    { K := Bool ⊕ tm.K
      k₀ := Sum.inl false
      k₁ := Sum.inr tm.k₁
      Γ := G
      Λ := tm.Λ ⊕ Fin 3
      main := Sum.inr 0
      σ := tm.σ × Option Bool
      initialState := (tm.initialState, none)
      Γk₀Fin := inferInstanceAs (Fintype Bool)
      m := prog }
  let mk (i a : List Bool) (S : ∀ k, List (tm.Γ k)) : ∀ k : Bool ⊕ tm.K, List (G k) :=
    fun k => match k with
    | Sum.inl false => i
    | Sum.inl true => a
    | Sum.inr k => S k
  have upd_inp (i a : List Bool) (i' : List (G (Sum.inl false))) (S : ∀ k, List (tm.Γ k)) :
      Function.update (mk i a S) (Sum.inl false) i' = mk i' a S := by
    funext k
    rcases k with (_ | _) | k <;> simp [Function.update, mk]
  have upd_aux (i a : List Bool) (a' : List (G (Sum.inl true))) (S : ∀ k, List (tm.Γ k)) :
      Function.update (mk i a S) (Sum.inl true) a' = mk i a' S := by
    funext k
    rcases k with (_ | _) | k <;> simp [Function.update, mk]
  have upd_inr (i a : List Bool) (S : ∀ k, List (tm.Γ k)) (k : tm.K) (v : List (G (Sum.inr k))) :
      Function.update (mk i a S) (Sum.inr k) v = mk i a (Function.update S k v) := by
    funext k'
    rcases k' with (_ | _) | k'
    · simp [Function.update, mk]
    · simp [Function.update, mk]
    · by_cases h : k' = k
      · subst h
        simp [Function.update, mk]
      · simp [Function.update, mk, h]
  let liftCfg (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : N.Cfg :=
    ⟨c.l.map Sum.inl, (c.var, none), mk [] [] c.stk⟩
  let cfg (l : Fin 3) (o : Option Bool) (i a : List Bool) (S : ∀ k, List (tm.Γ k)) : N.Cfg :=
    ⟨some (Sum.inr l), (tm.initialState, o), mk i a S⟩
  have stepAux_lift (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
      TM2.stepAux (liftStmt q) (v, none) (mk [] [] S) = liftCfg (TM2.stepAux q v S) := by
    induction q generalizing v S with
    | push k f q ih =>
      change TM2.stepAux (TM2.Stmt.push (Sum.inr k) (fun v => f v.1) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      rw [upd_inr]
      exact ih _ _
    | peek k f q ih =>
      change TM2.stepAux (TM2.Stmt.peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | pop k f q ih =>
      change TM2.stepAux (TM2.Stmt.pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      rw [upd_inr]
      exact ih _ _
    | load a q ih =>
      change TM2.stepAux (TM2.Stmt.load (fun v => (a v.1, v.2)) (liftStmt q)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | branch f q₁ q₂ ih₁ ih₂ =>
      change TM2.stepAux (TM2.Stmt.branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)) (v, none) (mk [] [] S) = _
      simp only [TM2.stepAux, ih₁, ih₂]
      cases f v <;> rfl
    | goto f => rfl
    | halt => rfl
  have step_lift (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
      N.step (liftCfg c) = (tm.step c).map liftCfg := by
    rcases c with ⟨_ | l, v, S⟩
    · rfl
    · show some (TM2.stepAux (liftStmt (tm.m l)) (v, none) (mk [] [] S)) = _
      rw [stepAux_lift]
      rfl
  have iterate_lift (n : ℕ) (o : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) :
      (flip bind N.step)^[n] (o.map liftCfg) = ((flip bind tm.step)^[n] o).map liftCfg := by
    have hs : Function.Semiconj (Option.map liftCfg) (flip bind tm.step) (flip bind N.step) := by
      intro o
      rcases o with _ | c
      · rfl
      · show (tm.step c).map liftCfg = N.step (liftCfg c)
        rw [step_lift]
    exact ((hs.iterate_right n) o).symm
  have step_parse_false (o : Option Bool) (rest a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 0 o (false :: rest) a S) = some (cfg 1 (some false) rest a S) := by
    show some (TM2.stepAux (prog (Sum.inr 0)) (tm.initialState, o)
      (mk (false :: rest) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, upd_aux, cfg]
    rfl
  have step_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool)
      (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 0 o (true :: c :: rest) a S) =
        some (cfg 0 (some c) rest (c :: a) S) := by
    show some (TM2.stepAux (prog (Sum.inr 0)) (tm.initialState, o)
      (mk (true :: c :: rest) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, upd_aux, cfg]
    rfl
  have step_erase_cons (o : Option Bool) (b : Bool) (t a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 1 o (b :: t) a S) = some (cfg 1 (some b) t a S) := by
    show some (TM2.stepAux (prog (Sum.inr 1)) (tm.initialState, o)
      (mk (b :: t) a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_inp, cfg]
    rfl
  have step_erase_nil (o : Option Bool) (a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 1 o [] a S) = some (cfg 2 none [] a S) := by
    show some (TM2.stepAux (prog (Sum.inr 1)) (tm.initialState, o) (mk [] a S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, cfg]
    rfl
  have step_move_cons (o : Option Bool) (c : Bool) (a : List Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 2 o [] (c :: a) S) =
        some (cfg 2 (some c) [] a
          (Function.update S tm.k₀ (e.symm c :: S tm.k₀))) := by
    show some (TM2.stepAux (prog (Sum.inr 2)) (tm.initialState, o) (mk [] (c :: a) S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_aux, upd_inr, cfg]
    rfl
  have step_move_nil (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      N.step (cfg 2 o [] [] S) = some (liftCfg ⟨some tm.main, tm.initialState, S⟩) := by
    show some (TM2.stepAux (prog (Sum.inr 2)) (tm.initialState, o) (mk [] [] S)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk]
    rfl
  have parse_run (s : List Bool) (rest : List Bool) (a : List Bool) (o : Option Bool)
      (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg 0 o (BitstringEncoding.delimit s ++ rest) a S)) =
        some (cfg 1 (some false) rest (s.reverse ++ a) S) := by
    induction s generalizing a o with
    | nil => exact rIn_single (step_parse_false o rest a S)
    | cons c s ih =>
      have h1 := rIn_single (step_parse_true o c (BitstringEncoding.delimit s ++ rest) a S)
      have h2 := ih (c :: a) (some c)
      have := rIn_trans h1 h2
      simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using this
  have erase_run (t a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg 1 o t a S)) =
        some (cfg 2 none [] a S) := by
    induction t generalizing o with
    | nil => exact rIn_single (step_erase_nil o a S)
    | cons b t ih =>
      have := rIn_trans (rIn_single (step_erase_cons o b t a S)) (ih (some b))
      simpa [Nat.add_comm] using this
  have move_run (a : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg 2 o [] a S)) =
        some (liftCfg ⟨some tm.main, tm.initialState,
          Function.update S tm.k₀ ((a.map e.symm).reverse ++ S tm.k₀)⟩) := by
    induction a generalizing o S with
    | nil =>
      simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
      exact rIn_single (step_move_nil o S)
    | cons c a ih =>
      have := rIn_trans (rIn_single (step_move_cons o c a S)) (ih (some c) _)
      simp only [Function.update_self, Function.update_idem] at this
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this
  have initList_N (l : List Bool) :
      initList N l = cfg 0 none l [] (fun _ => []) := by
    simp only [initList, cfg, N]
    congr 1
    funext k
    rcases k with (_ | _) | k <;> rfl
  have initList_M (s : List (tm.Γ tm.k₀)) :
      liftCfg ⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ =
        liftCfg (initList tm s) := by
    simp only [initList]
    congr 3
    funext k
    by_cases h : k = tm.k₀
    · subst h
      simp
    · rw [Function.update_of_ne h, dif_neg h]
  have haltList_lift (s : List (tm.Γ tm.k₁)) : liftCfg (haltList tm s) = haltList N s := by
    simp only [liftCfg, haltList, N]
    congr 1
    funext k
    rcases k with (_ | _) | k
    · rfl
    · rfl
    · by_cases h : k = tm.k₁
      · subst h
        simp only [mk]
      · simp only [mk, dif_neg h]
        split
        · rename_i heq
          exact absurd (Sum.inr_injective (heq : (Sum.inr k : Bool ⊕ tm.K) = Sum.inr tm.k₁)) h
        · rfl
  have run_M {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {T : ℕ}
      (h : TM2OutputsInTime tm s (some out) T) :
      ∃ n ≤ T, (flip bind N.step)^[n] (some (liftCfg (initList tm s))) =
        some (haltList N out) := by
    obtain ⟨⟨n, hn⟩, hle⟩ := h
    refine ⟨n, hle, ?_⟩
    have := iterate_lift n (some (initList tm s))
    change (flip bind N.step)^[n] (Option.map liftCfg (some (initList tm s))) = _
    rw [this]
    refine (congrArg (Option.map liftCfg) hn).trans ?_
    show some (liftCfg (haltList tm out)) = _
    rw [haltList_lift]
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := M.outputAlphabet
            time := Polynomial.X + 2 + M.time
            outputsFun := fun p => ?_ }⟩
  set s := BitstringEncoding.bitEncode p.1
  set t := BitstringEncoding.bitEncode p.2
  have henc : (BitstringEncoding.toEncoding (α := α × γ)).encode p =
      BitstringEncoding.delimit s ++ t := rfl
  have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × γ)).encode p) =
      BitstringEncoding.delimit s ++ t := by
    rw [henc]; exact List.map_id _
  have hrun : ∃ n ≤ (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length,
      (flip bind N.step)^[n] (some (initList N (BitstringEncoding.delimit s ++ t))) =
        some (haltList N (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1)))) := by
    rw [initList_N]
    have h1 := parse_run s t [] none (fun _ => [])
    have h2 := erase_run t (s.reverse ++ []) (some false) (fun _ => [])
    have h3 := move_run (s.reverse ++ []) none (fun _ => [])
    have h4 := run_M (M.outputsFun p.1)
    have hcfg : (List.map e.symm (s.reverse ++ [])).reverse ++ [] =
        List.map e.invFun s := by
      simp [List.map_reverse, e]
    rw [hcfg, initList_M] at h3
    have hlen : (s.reverse ++ []).length = s.length := by simp
    rw [hlen] at h3
    exact rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4
  have hn : ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length =
      2 * s.length + 1 + t.length := by
    rw [henc]; simp [BitstringEncoding.length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (Polynomial.X + 2 + M.time).eval
        ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length := by
    rw [hn]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have := eval_mono M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega)
    omega
  have key : ∀ l : List Bool, l = BitstringEncoding.delimit s ++ t →
      TM2OutputsInTime N l
        (some (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1))))
        ((Polynomial.X + 2 + M.time).eval
          ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin

end OMA.R_ComplexityTheory_P_eq_BPP_R1


namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding Turing Computability StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono eval_mono)

/- ### Stack growth -/

/-- Number of pushes in a statement: an upper bound on how much one step grows any stack. -/
def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp; omega
    · rw [Function.update_of_ne h]; omega
  | peek k f q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | pop k f q ih =>
    refine (ih _ _).trans ?_
    simp only [stmtPushes]
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h]
  | load a q ih => exact (ih _ _).trans (by simp [stmtPushes])
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases f v
    · exact (ih₂ _ _).trans (by omega)
    · exact (ih₁ _ _).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

/-- The largest number of pushes of any statement of the machine. -/
def maxPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => stmtPushes (tm.m l)

lemma step_stk_length (tm : FinTM2) {c d : tm.Cfg} (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + maxPushes tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    cases Option.some.inj h
    refine (stepAux_stk_length _ _ _ _).trans ?_
    letI := tm.ΛFin
    have : stmtPushes (tm.m l) ≤ maxPushes tm :=
      Finset.le_sup (f := fun l => stmtPushes (tm.m l)) (Finset.mem_univ l)
    exact Nat.add_le_add_left this _

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_stk_length (tm : FinTM2) (n : ℕ) :
    ∀ (c d : tm.Cfg), (flip bind tm.step)^[n] (some c) = some d →
      ∀ j, (d.stk j).length ≤ (c.stk j).length + maxPushes tm * n := by
  induction n with
  | zero =>
    intro c d h j
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c d h j
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some d at h
    cases hc : tm.step c with
    | none => rw [hc, iterate_none] at h; exact absurd h (by simp)
    | some c' =>
      rw [hc] at h
      have h1 := ih c' d h j
      have h2 := step_stk_length tm hc j
      rw [Nat.mul_succ]; omega

lemma initList_stk_length (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm s).stk k).length ≤ s.length := by
  simp only [initList]
  split
  · rename_i h
    subst h
    rfl
  · simp

lemma haltList_stk_k₁ (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

/-- The output of a run is at most the input plus `maxPushes` per step. -/
lemma output_length_le (tm : FinTM2) {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {T : ℕ}
    (h : TM2OutputsInTime tm s (some out) T) : out.length ≤ s.length + maxPushes tm * T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have := iterate_stk_length tm n _ _ hn tm.k₁
  rw [haltList_stk_k₁] at this
  have h2 := initList_stk_length tm s tm.k₁
  have h3 : maxPushes tm * n ≤ maxPushes tm * T := Nat.mul_le_mul_left _ hle
  omega


/- ### The composed machine -/

section Comp

variable (M1 M2 : FinTM2)

/-- Stacks of the composed machine: those of `M1`, those of `M2`, and one Bool buffer. -/
abbrev compK := M1.K ⊕ (M2.K ⊕ Unit)

/-- Alphabets of the composed machine. -/
abbrev compΓ (k : compK M1 M2) : Type :=
  Sum.casesOn (motive := fun _ => Type) k M1.Γ
    (fun k => Sum.casesOn (motive := fun _ => Type) k M2.Γ (fun _ => Bool))

/-- Labels: those of `M1`, those of `M2`, and two copy phases. -/
abbrev compΛ := M1.Λ ⊕ (M2.Λ ⊕ Bool)

/-- States: both machines' states and one buffered bit. -/
abbrev compσ := M1.σ × M2.σ × Option Bool

/-- `M1`'s statements, with `halt` replaced by a jump to the copy phase. -/
def lift1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (lift1 q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (lift1 q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lift1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lift1 q₁) (lift1 q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

/-- `M2`'s statements. -/
def lift2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (lift2 q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (lift2 q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (lift2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (lift2 q₁) (lift2 q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

variable (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

/-- The program of the composed machine. Phase `false` moves `M1`'s output onto the buffer
(reversing it), phase `true` moves the buffer onto `M2`'s input (reversing it back). -/
def compProg : compΛ M1 M2 → TM2.Stmt (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2)
  | .inl l => lift1 M1 M2 (M1.m l)
  | .inr (.inl l) => lift2 M1 M2 (M2.m l)
  | .inr (.inr false) =>
    .pop (Sum.inl M1.k₁) (fun v o => (v.1, v.2.1, o.map e1)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | .inr (.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl M2.k₀)) (fun v => e2 (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr true))
        (.goto fun _ => Sum.inr (Sum.inl M2.main))

/-- The composed machine. -/
def compTM : FinTM2 :=
  letI := M1.kFin; letI := M2.kFin; letI := M1.ΛFin; letI := M2.ΛFin
  letI := M1.σFin; letI := M2.σFin
  { K := compK M1 M2
    k₀ := Sum.inl M1.k₀
    k₁ := Sum.inr (Sum.inl M2.k₁)
    Γ := compΓ M1 M2
    Λ := compΛ M1 M2
    main := Sum.inl M1.main
    σ := compσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := compProg M1 M2 e1 e2 }

/-- Stacks of the composed machine from stacks of the parts and the buffer. -/
def mkStk (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool) :
    ∀ k : compK M1 M2, List (compΓ M1 M2 k)
  | .inl k => S1 k
  | .inr (.inl k) => S2 k
  | .inr (.inr _) => a

end Comp


section CompLemmas

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

lemma mkStk_update_inl (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M1.K) (v : List (M1.Γ k)) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inl k) v =
      mkStk M1 M2 (Function.update S1 k v) S2 a := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [mkStk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

lemma mkStk_update_inr (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a : List Bool)
    (k : M2.K) (v : List (M2.Γ k)) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inl k)) v =
      mkStk M1 M2 S1 (Function.update S2 k v) a := by
  funext k'
  rcases k' with k' | k' | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [mkStk, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma mkStk_update_buf (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k)) (a a' : List Bool) :
    Function.update (mkStk M1 M2 S1 S2 a) (Sum.inr (Sum.inr ())) a' = mkStk M1 M2 S1 S2 a' := by
  funext k'
  rcases k' with k' | k' | u
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · cases u; simp [mkStk]

/-- Configurations of `M1` inside the composed machine; a halted `M1` sits at the copy phase. -/
def liftCfg1 (c : TM2.Cfg M1.Γ M1.Λ M1.σ) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.elim (some (Sum.inr (Sum.inr false))) (fun l => some (Sum.inl l)),
    (c.var, M2.initialState, none), mkStk M1 M2 c.stk (fun _ => []) []⟩

/-- Configurations of `M2` inside the composed machine. -/
def liftCfg2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (M1.initialState, c.var, none),
    mkStk M1 M2 (fun _ => []) c.stk []⟩

lemma stepAux_lift1 (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (lift1 M1 M2 q) (v, M2.initialState, none) (mkStk M1 M2 S (fun _ => []) []) =
      liftCfg1 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift1, TM2.stepAux]
    rw [show mkStk M1 M2 S (fun _ => []) [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift1, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift1, TM2.stepAux]
    rw [show mkStk M1 M2 S (fun _ => []) [] (Sum.inl k) = S k from rfl, mkStk_update_inl]
    exact ih _ _
  | load a q ih =>
    simp only [lift1, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift1, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma stepAux_lift2 (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ) (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (lift2 M1 M2 q) (M1.initialState, v, none) (mkStk M1 M2 (fun _ => []) S []) =
      liftCfg2 M1 M2 (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift2, TM2.stepAux]
    rw [show mkStk M1 M2 (fun _ => []) S [] (Sum.inr (Sum.inl k)) = S k from rfl,
      mkStk_update_inr]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift2, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift2, TM2.stepAux]
    rw [show mkStk M1 M2 (fun _ => []) S [] (Sum.inr (Sum.inl k)) = S k from rfl,
      mkStk_update_inr]
    exact ih _ _
  | load a q ih =>
    simp only [lift2, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [lift2, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift1 (l : M1.Λ) (v : M1.σ) (S : ∀ k, List (M1.Γ k)) :
    (compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩) =
      some (liftCfg1 M1 M2 (TM2.stepAux (M1.m l) v S)) := by
  show some (TM2.stepAux (lift1 M1 M2 (M1.m l)) (v, M2.initialState, none)
    (mkStk M1 M2 S (fun _ => []) [])) = _
  rw [stepAux_lift1]

lemma step_lift2 (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    (compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c) = (M2.step c).map (liftCfg2 M1 M2) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (lift2 M1 M2 (M2.m l)) (M1.initialState, v, none)
      (mkStk M1 M2 (fun _ => []) S [])) = _
    rw [stepAux_lift2]
    rfl

lemma run_lift1 (n : ℕ) : ∀ (c d : TM2.Cfg M1.Γ M1.Λ M1.σ),
    (flip bind M1.step)^[n] (some c) = some d →
      (flip bind (compTM M1 M2 e1 e2).step)^[n] (some (liftCfg1 M1 M2 c)) =
        some (liftCfg1 M1 M2 d) := by
  induction n with
  | zero =>
    intro c d h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M1.step)^[n] (M1.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M1.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M1.step)^[n] (some (TM2.stepAux (M1.m l) v S)) = some d at h
      change (flip bind (compTM M1 M2 e1 e2).step)^[n]
        ((compTM M1 M2 e1 e2).step (liftCfg1 M1 M2 ⟨some l, v, S⟩)) = _
      rw [step_lift1]
      exact ih _ _ h

lemma run_lift2 (n : ℕ) (o : Option (TM2.Cfg M2.Γ M2.Λ M2.σ)) :
    (flip bind (compTM M1 M2 e1 e2).step)^[n] (o.map (liftCfg2 M1 M2)) =
      ((flip bind M2.step)^[n] o).map (liftCfg2 M1 M2) := by
  have hs : Function.Semiconj (Option.map (liftCfg2 M1 M2)) (flip bind M2.step)
      (flip bind (compTM M1 M2 e1 e2).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M2.step c).map (liftCfg2 M1 M2) = (compTM M1 M2 e1 e2).step (liftCfg2 M1 M2 c)
      rw [step_lift2]
  exact ((hs.iterate_right n) o).symm

end CompLemmas


section CompCopy

variable (M1 M2 : FinTM2) (e1 : M1.Γ M1.k₁ → Bool) (e2 : Bool → M2.Γ M2.k₀)

/-- A configuration in one of the two copy phases. -/
def copyCfg (b : Bool) (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) : TM2.Cfg (compΓ M1 M2) (compΛ M1 M2) (compσ M1 M2) :=
  ⟨some (Sum.inr (Sum.inr b)), (M1.initialState, M2.initialState, o), mkStk M1 M2 S1 S2 a⟩

lemma step_copy0_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) (x : M1.Γ M1.k₁) (t : List (M1.Γ M1.k₁)) (h : S1 M1.k₁ = x :: t) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 false (some (e1 x)) (Function.update S1 M1.k₁ t) S2 (e1 x :: a)) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
    Option.getD_some]
  rw [show mkStk M1 M2 (Function.update S1 M1.k₁ t) S2 a (Sum.inr (Sum.inr ())) = a from rfl,
    mkStk_update_buf]
  rfl

lemma step_copy0_nil (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (a : List Bool) (h : S1 M1.k₁ = []) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 false o S1 S2 a) =
      some (copyCfg M1 M2 true none S1 S2 a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr false)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 a)) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inl M1.k₁) = S1 M1.k₁ from rfl, h, mkStk_update_inl]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
  rw [← h, Function.update_eq_self]
  rfl

lemma step_copy1_cons (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (S2 : ∀ k, List (M2.Γ k))
    (b : Bool) (a : List Bool) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o S1 S2 (b :: a)) =
      some (copyCfg M1 M2 true (some b) S1 (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀)) a) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 S1 S2 (b :: a))) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 S1 S2 (b :: a) (Sum.inr (Sum.inr ())) = b :: a from rfl, mkStk_update_buf]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some]
  rw [show mkStk M1 M2 S1 S2 a (Sum.inr (Sum.inl M2.k₀)) = S2 M2.k₀ from rfl, mkStk_update_inr]
  rfl

lemma step_copy1_nil (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)) :
    (compTM M1 M2 e1 e2).step (copyCfg M1 M2 true o (fun _ => []) S2 []) =
      some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState, S2⟩) := by
  show some (TM2.stepAux (compProg M1 M2 e1 e2 (Sum.inr (Sum.inr true)))
    (M1.initialState, M2.initialState, o) (mkStk M1 M2 (fun _ => []) S2 [])) = _
  simp only [compProg, TM2.stepAux]
  rw [show mkStk M1 M2 (fun _ => []) S2 [] (Sum.inr (Sum.inr ())) = [] from rfl, mkStk_update_buf]
  rfl

lemma copy0_run (S2 : ∀ k, List (M2.Γ k)) (out : List (M1.Γ M1.k₁)) :
    ∀ (o : Option Bool) (S1 : ∀ k, List (M1.Γ k)) (a : List Bool), S1 M1.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 false o S1 S2 a)) =
        some (copyCfg M1 M2 true none (Function.update S1 M1.k₁ []) S2
          ((out.map e1).reverse ++ a)) := by
  induction out with
  | nil =>
    intro o S1 a h
    have h' : Function.update S1 M1.k₁ [] = S1 := by rw [← h, Function.update_eq_self]
    rw [h']
    exact rIn_single (step_copy0_nil M1 M2 e1 e2 o S1 S2 a h)
  | cons x t ih =>
    intro o S1 a h
    have h1 := rIn_single (step_copy0_cons M1 M2 e1 e2 o S1 S2 a x t h)
    have h2 := ih (some (e1 x)) (Function.update S1 M1.k₁ t) (e1 x :: a) (by simp)
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 2
    · exact Function.update_idem _ _ _
    · simp

lemma copy1_run (a : List Bool) :
    ∀ (o : Option Bool) (S2 : ∀ k, List (M2.Γ k)),
      ∃ n ≤ a.length + 1, (flip bind (compTM M1 M2 e1 e2).step)^[n]
        (some (copyCfg M1 M2 true o (fun _ => []) S2 a)) =
        some (liftCfg2 M1 M2 ⟨some M2.main, M2.initialState,
          Function.update S2 M2.k₀ ((a.map e2).reverse ++ S2 M2.k₀)⟩) := by
  induction a with
  | nil =>
    intro o S2
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step_copy1_nil M1 M2 e1 e2 o S2)
  | cons b a ih =>
    intro o S2
    have h1 := rIn_single (step_copy1_cons M1 M2 e1 e2 o (fun _ => []) S2 b a)
    have h2 := ih (some b) (Function.update S2 M2.k₀ (e2 b :: S2 M2.k₀))
    obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma initList_comp (s : List (M1.Γ M1.k₀)) :
    initList (compTM M1 M2 e1 e2) s = liftCfg1 M1 M2 (initList M1 s) := by
  simp only [initList, liftCfg1]
  congr 1
  funext k
  rcases k with k | k | u
  · by_cases h : k = M1.k₀
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]
  · simp [mkStk, compTM]

lemma initList_eq_update (s : List (M2.Γ M2.k₀)) :
    (⟨some M2.main, M2.initialState, Function.update (fun _ => []) M2.k₀ s⟩ :
      TM2.Cfg M2.Γ M2.Λ M2.σ) = initList M2 s := by
  simp only [initList]
  congr 1
  funext k
  by_cases h : k = M2.k₀
  · subst h; simp
  · rw [Function.update_of_ne h, dif_neg h]

lemma haltList_update_k₁ (out : List (M1.Γ M1.k₁)) :
    Function.update (haltList M1 out).stk M1.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M1.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [haltList, h]

lemma haltList_comp (out : List (M2.Γ M2.k₁)) :
    liftCfg2 M1 M2 (haltList M2 out) = haltList (compTM M1 M2 e1 e2) out := by
  simp only [liftCfg2, haltList]
  congr 1
  funext k
  rcases k with k | k | u
  · simp [mkStk, compTM]
  · by_cases h : k = M2.k₁
    · subst h; simp [mkStk, compTM]; rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]

end CompCopy


/-- Composition of polynomial-time machines whose intermediate alphabet is `Bool`. -/
theorem tm2_comp {α β γ αΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List Bool}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ} (h1 : TM2ComputableInPolyTime ea eb f)
    (h2 : TM2ComputableInPolyTime eb ec g) : Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  classical
  let M1 := h1.tm
  let M2 := h2.tm
  let e1 : M1.Γ M1.k₁ → Bool := h1.outputAlphabet
  let e2 : Bool → M2.Γ M2.k₀ := h2.inputAlphabet.symm
  let c := maxPushes M1
  let N := compTM M1 M2 e1 e2
  let P : Polynomial ℕ := Polynomial.X + Polynomial.C c * h1.time
  let T : Polynomial ℕ := h1.time + 2 * P + 3 + h2.time.comp P
  refine ⟨⟨⟨N, h1.inputAlphabet, h2.outputAlphabet⟩, T, fun a => ?_⟩⟩
  set L := (ea a).length with hL
  set s1 : List (M1.Γ M1.k₀) := List.map h1.inputAlphabet.invFun (ea a) with hs1
  set out : List (M1.Γ M1.k₁) := List.map h1.outputAlphabet.invFun (eb (f a)) with hout
  set s2 : List (M2.Γ M2.k₀) := List.map h2.inputAlphabet.invFun (eb (f a)) with hs2
  set out2 : List (M2.Γ M2.k₁) := List.map h2.outputAlphabet.invFun (ec (g (f a))) with hout2
  have hr1 : TM2OutputsInTime M1 s1 (some out) (h1.time.eval L) := h1.outputsFun a
  have hlen := output_length_le M1 hr1
  obtain ⟨⟨n1, hn1⟩, hle1⟩ := hr1
  have hr2 : TM2OutputsInTime M2 s2 (some out2) (h2.time.eval (eb (f a)).length) :=
    h2.outputsFun (f a)
  obtain ⟨⟨n2, hn2⟩, hle2⟩ := hr2
  have A : ∃ n ≤ n1, (flip bind N.step)^[n] (some (initList N s1)) =
      some (copyCfg M1 M2 false none (haltList M1 out).stk (fun _ => []) []) := by
    refine ⟨n1, le_rfl, ?_⟩
    rw [initList_comp]
    exact run_lift1 M1 M2 e1 e2 n1 _ _ hn1
  have B := copy0_run M1 M2 e1 e2 (fun _ => []) out none (haltList M1 out).stk []
    (haltList_stk_k₁ M1 out)
  rw [haltList_update_k₁] at B
  have C := copy1_run M1 M2 e1 e2 ((out.map e1).reverse ++ []) none (fun _ => [])
  have hmid : ((((out.map e1).reverse ++ []).map e2).reverse ++ ([] : List (M2.Γ M2.k₀))) = s2 := by
    simp only [List.append_nil, List.map_reverse, List.reverse_reverse, List.map_map, hout, hs2]
    congr 1
    funext b
    simp [e1, e2]
  rw [hmid, initList_eq_update] at C
  have D : ∃ n ≤ n2, (flip bind N.step)^[n] (some (liftCfg2 M1 M2 (initList M2 s2))) =
      some (haltList N out2) := by
    refine ⟨n2, le_rfl, ?_⟩
    have := run_lift2 M1 M2 e1 e2 n2 (some (initList M2 s2))
    exact this.trans ((congrArg (Option.map (liftCfg2 M1 M2)) hn2).trans
      (congrArg some (haltList_comp M1 M2 e1 e2 out2)))
  have hall := rIn_trans (rIn_trans (rIn_trans A B) C) D
  have hs1L : s1.length = L := by simp [hs1, hL]
  have houtL : out.length = (eb (f a)).length := by simp [hout]
  have hlen' : out.length ≤ L + c * h1.time.eval L := by
    have := hlen; rw [hs1L] at this; exact this
  have hPL : P.eval L = L + c * h1.time.eval L := by
    simp [P]
  have h2b : h2.time.eval (eb (f a)).length ≤ h2.time.eval (L + c * h1.time.eval L) := by
    apply eval_mono; rw [← houtL]; exact hlen'
  have hTL : T.eval L = h1.time.eval L + 2 * (L + c * h1.time.eval L) + 3 +
      h2.time.eval (L + c * h1.time.eval L) := by
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_comp, hPL]
  have hb : n1 + (out.length + 1) + (((out.map e1).reverse ++ []).length + 1) + n2 ≤ T.eval L := by
    rw [hTL]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
      Nat.add_zero]
    have hle1' : n1 ≤ h1.time.eval L := hle1
    have hle2' : n2 ≤ h2.time.eval (eb (f a)).length := hle2
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hall hb
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨M1⟩ := hf
  obtain ⟨M2⟩ := hg
  exact tm2_comp M1 M2


/- ### Running a machine on the second component -/

section PMR

variable (M : FinTM2)

/-- Stacks: input, stash, buffer (all Bool), then `M`'s. -/
abbrev pmrΓ (k : Fin 3 ⊕ M.K) : Type := Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

abbrev pmrΛ := M.Λ ⊕ Fin 5

abbrev pmrσ := M.σ × Option Bool

/-- `M`'s statements, with `halt` replaced by a jump to phase 3. -/
def liftP : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftP q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftP q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftP q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftP q₁) (liftP q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr 3)

variable (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def pmr0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2 == some true)
      (.pop (Sum.inl 0) (fun v o => (v.1, o)) <|
        .push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 0)
      (.goto fun _ => Sum.inr 1)

def pmr1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 1)
      (.goto fun _ => Sum.inr 2)

def pmr2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 2) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

def pmr3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .push (Sum.inr M.k₁) (fun _ => eo false) <| .goto fun _ => Sum.inr 4

def pmr4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₁) (fun v => eo (v.2.getD false)) <|
        .push (Sum.inr M.k₁) (fun _ => eo true) <| .goto fun _ => Sum.inr 4)
      .halt

/-- Phases: 0 parse the first block into the stash, 1 move the rest to the buffer, 2 buffer to
`M`'s input, 3 push the block terminator, 4 stash onto the output. -/
def pmrProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then pmr0 M else if p = 1 then pmr1 M else if p = 2 then pmr2 M ei
    else if p = 3 then pmr3 M eo else pmr4 M eo

def pmrTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inr M.k₁
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := pmrProg M ei eo }

def pmrStk (i st b : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k : Fin 3 ⊕ M.K, List (pmrΓ M k)
  | .inl j => if j = 0 then i else if j = 1 then st else b
  | .inr k => S k

lemma pmrStk_update_inr (i st b : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (v : List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inr k) v = pmrStk M i st b (Function.update S k v) := by
  funext k'
  rcases k' with j | k'
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [pmrStk]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [pmrStk, Function.update_of_ne h]

lemma pmrStk_update_0 (i st b i' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 0) i' = pmrStk M i' st b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma pmrStk_update_1 (i st b st' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 1) st' = pmrStk M i st' b S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

lemma pmrStk_update_2 (i st b b' : List Bool) (S : ∀ k, List (M.Γ k)) :
    Function.update (pmrStk M i st b S) (Sum.inl 2) b' = pmrStk M i st b' S := by
  funext k'
  rcases k' with j | k'
  · fin_cases j <;> simp [pmrStk, Function.update]
  · rw [Function.update_of_ne (by simp)]; rfl

end PMR


section PMRLemmas

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

def cfgP (p : Fin 5) (o : Option Bool) (i st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st b S⟩

def liftCfgP (st : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M [] st [] c.stk⟩

lemma stepAux_liftP (st : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M [] st [] S) = liftCfgP M st (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M [] st [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | peek k f q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M [] st [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | load a q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftP (st : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩) =
      some (liftCfgP M st (TM2.stepAux (M.m l) v S)) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M [] st [] S)) = _
  rw [stepAux_liftP]


lemma run_liftP (st : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (pmrTM M ei eo).step)^[n] (some (liftCfgP M st c)) = some (liftCfgP M st d) := by
  induction n with
  | zero => intro c d h; cases Option.some.inj h; rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some d at h
      change (flip bind (pmrTM M ei eo).step)^[n]
        ((pmrTM M ei eo).step (liftCfgP M st ⟨some l, v, S⟩)) = _
      rw [step_liftP]
      exact ih _ _ h

lemma step0_true (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (true :: x :: rest) st b S) =
      some (cfgP M 0 (some x) rest (x :: st) b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step0_false (o : Option Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 0 o (false :: rest) st b S) =
      some (cfgP M 1 (some false) rest st b S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step1_cons (o : Option Bool) (x : Bool) (rest st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o (x :: rest) st b S) =
      some (cfgP M 1 (some x) rest st (x :: b) S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step1_nil (o : Option Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 1 o [] st b S) = some (cfgP M 2 none [] st b S) := by
  change some (TM2.stepAux (pmr1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr1, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step2_cons (o : Option Bool) (x : Bool) (st b : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st (x :: b) S) =
      some (cfgP M 2 (some x) [] st b (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step2_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 2 o [] st [] S) =
      some (liftCfgP M st ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (pmr2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr2, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step3 (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 3 o [] st [] S) =
      some (cfgP M 4 o [] st [] (Function.update S M.k₁ (eo false :: S M.k₁))) := by
  change some (TM2.stepAux (pmr3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [pmr3, TM2.stepAux]
  rw [show pmrStk M [] st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, pmrStk_update_inr]
  rfl

lemma step4_cons (o : Option Bool) (x : Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] (x :: st) [] S) =
      some (cfgP M 4 (some x) [] st [] (Function.update S M.k₁ (eo true :: eo x :: S M.k₁))) := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]

lemma step4_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (pmrTM M ei eo).step (cfgP M 4 o [] [] [] S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] [] S⟩ := by
  change some (TM2.stepAux (pmr4 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr4, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, pmrStk_update_2,
    pmrStk_update_inr, cfgP, liftCfgP, Function.update_idem]
  rfl

end PMRLemmas


section PMRRuns

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : Bool → M.Γ M.k₁)

lemma parse_runP (b : List Bool) (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 0 o (delimit A ++ rest) st b S)) =
        some (cfgP M 1 (some false) rest (A.reverse ++ st) b S) := by
  induction A with
  | nil => intro st o; exact rIn_single (step0_false M ei eo o rest st b S)
  | cons x A ih =>
    intro st o
    obtain ⟨n, hn, he⟩ := rIn_trans
      (rIn_single (step0_true M ei eo o x (delimit A ++ rest) st b S)) (ih (x :: st) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma move_runP (st : List Bool) (S : ∀ k, List (M.Γ k)) (B : List Bool) :
    ∀ (b : List Bool) (o : Option Bool),
      ∃ n ≤ B.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 1 o B st b S)) = some (cfgP M 2 none [] st (B.reverse ++ b) S) := by
  induction B with
  | nil => intro b o; exact rIn_single (step1_nil M ei eo o st b S)
  | cons x B ih =>
    intro b o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step1_cons M ei eo o x B st b S)) (ih (x :: b) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma buf_runP (st : List Bool) (b : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ b.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 2 o [] st b S)) =
        some (liftCfgP M st ⟨some M.main, M.initialState,
          Function.update S M.k₀ ((b.map ei).reverse ++ S M.k₀)⟩) := by
  induction b with
  | nil =>
    intro S o
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step2_nil M ei eo o st S)
  | cons x b ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step2_cons M ei eo o x st b S))
      (ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma out_runP (l : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ l.length + 1, (flip bind (pmrTM M ei eo).step)^[n]
        (some (cfgP M 4 o [] l [] S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] [] (Function.update S M.k₁
          ((l.reverse.flatMap fun x => [eo true, eo x]) ++ S M.k₁))⟩ := by
  induction l with
  | nil =>
    intro S o
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (step4_nil M ei eo o S)
  | cons x l ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (step4_cons M ei eo o x l S))
      (ih (Function.update S M.k₁ (eo true :: eo x :: S M.k₁)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma initList_pmr (l : List Bool) :
    initList (pmrTM M ei eo) l = cfgP M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgP]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, pmrTM] <;> rfl
  · simp [pmrStk, pmrTM]

lemma haltList_pmr (S : ∀ k, List (M.Γ k)) (hS : ∀ k, k ≠ M.k₁ → S k = []) (Z : List (M.Γ M.k₁)) :
    (⟨none, (M.initialState, none), pmrStk M [] [] [] (Function.update S M.k₁ Z)⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (pmrTM M ei eo) Z := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, pmrTM]
  · by_cases h : k = M.k₁
    · subst h; simp [pmrStk, pmrTM]; rfl
    · simp [pmrStk, pmrTM, h, hS k h]

end PMRRuns

lemma delimit_eq_flatMap (A : List Bool) :
    delimit A = (A.flatMap fun x => [true, x]) ++ [false] := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [delimit, ih]

theorem isPolyTime_prodMap_right {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {g : β → γ} (hg : IsPolyTime g) :
    IsPolyTime (fun p : α × β => (p.1, g p.2)) := by
  classical
  obtain ⟨H⟩ := hg
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : Bool → M.Γ M.k₁ := H.outputAlphabet.symm
  let N := pmrTM M ei eo
  let T : Polynomial ℕ := 3 * Polynomial.X + 5 + H.time
  refine ⟨⟨⟨N, Equiv.refl Bool, H.outputAlphabet⟩, T, fun p => ?_⟩⟩
  set A := bitEncode p.1 with hA
  set B := bitEncode p.2 with hB
  have henc : (BitstringEncoding.toEncoding (α := α × β)).encode p = delimit A ++ B := rfl
  have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α × β)).encode p) = delimit A ++ B := by
    rw [henc]; exact List.map_id _
  set sB : List (M.Γ M.k₀) := List.map H.inputAlphabet.invFun B with hsB
  set outM : List (M.Γ M.k₁) :=
    List.map H.outputAlphabet.invFun ((BitstringEncoding.toEncoding (α := γ)).encode (g p.2))
    with houtM
  have hr : TM2OutputsInTime M sB (some outM) (H.time.eval B.length) := H.outputsFun p.2
  have h1 := parse_runP M ei eo [] (fun _ => []) B A [] none
  have h2 := move_runP M ei eo (A.reverse ++ []) (fun _ => []) B [] (some false)
  have h3 := buf_runP M ei eo (A.reverse ++ []) (B.reverse ++ []) (fun _ => []) none
  have hmid : Function.update (fun _ => []) M.k₀
      (((B.reverse ++ []).map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
        Function.update (fun _ => []) M.k₀ sB := by
    congr 1
    simp [hsB, ei, List.map_reverse]
  rw [hmid, initList_eq_update] at h3
  have h4 : ∃ n ≤ H.time.eval B.length,
      (flip bind N.step)^[n] (some (liftCfgP M (A.reverse ++ []) (initList M sB))) =
      some (cfgP M 3 none [] (A.reverse ++ []) [] (haltList M outM).stk) := by
    obtain ⟨⟨nM, hnM⟩, hleM⟩ := hr
    exact ⟨nM, hleM, run_liftP M ei eo _ nM _ _ hnM⟩
  have h5 := rIn_single (step3 M ei eo none (A.reverse ++ []) (haltList M outM).stk)
  rw [haltList_stk_k₁] at h5
  have hS : ∀ k, k ≠ M.k₁ → (haltList M outM).stk k = [] := by
    intro k hk; simp [haltList, hk]
  have h6 : ∃ n ≤ (A.reverse ++ []).length + 1, (flip bind N.step)^[n]
      (some (cfgP M 4 none [] (A.reverse ++ []) []
        (Function.update (haltList M outM).stk M.k₁ (eo false :: outM)))) =
      some (haltList N (show List (M.Γ M.k₁) from
        ((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM)) := by
    obtain ⟨n6, hn6, he6⟩ := out_runP M ei eo (A.reverse ++ [])
      (Function.update (haltList M outM).stk M.k₁ (eo false :: outM)) none
    rw [Function.update_idem, Function.update_self] at he6
    exact ⟨n6, hn6, he6.trans (congrArg some (haltList_pmr M ei eo _ hS _))⟩
  have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5) h6
  rw [← initList_pmr] at hall
  have hout : (((A.reverse ++ []).reverse.flatMap fun x => [eo true, eo x]) ++ eo false :: outM) =
      List.map H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2)) := by
    show _ = List.map H.outputAlphabet.invFun (delimit A ++ _)
    rw [delimit_eq_flatMap]
    simp [houtM, eo, List.map_flatMap]
    rfl
  rw [hout] at hall
  have hn : ((BitstringEncoding.toEncoding (α := α × β)).encode p).length =
      2 * A.length + 1 + B.length := by
    rw [henc]; simp [length_delimit]
  have hb : A.length + 1 + (B.length + 1) + ((B.reverse ++ []).length + 1) +
      H.time.eval B.length + 1 + ((A.reverse ++ []).length + 1) ≤
      T.eval ((BitstringEncoding.toEncoding (α := α × β)).encode p).length := by
    rw [hn]
    have hTm := eval_mono H.time (show B.length ≤ 2 * A.length + 1 + B.length by omega)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, List.length_append, List.length_reverse, List.length_nil]
    omega
  have key : ∀ l : List Bool, l = delimit A ++ B →
      TM2OutputsInTime N l (some (List.map H.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := α × γ)).encode (p.1, g p.2))))
        (T.eval ((BitstringEncoding.toEncoding (α := α × β)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hall hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin


/- ### Counted iteration -/

section IT

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : M.Γ M.k₁ → Bool)

/-- 0: parse the value into the stash (reversed). -/
def it0 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) := pmr0 M

/-- 1: consume one unary tick (three bits), or finish. -/
def it1 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.pop (Sum.inl 0) (fun v o => (v.1, o)) <| .pop (Sum.inl 0) (fun v o => (v.1, o)) <|
        .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inr 4)

/-- 2: load the stash into `M`'s input, then run `M`. -/
def it2 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inr M.k₀) (fun v => ei (v.2.getD false)) <| .goto fun _ => Sum.inr 2)
      (.goto fun _ => Sum.inl M.main)

/-- 3: unload `M`'s output into the stash (reversed), then the next tick. -/
def it3 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inr M.k₁) (fun v o => (v.1, o.map eo)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 1) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 3)
      (.goto fun _ => Sum.inr 1)

/-- 4: move the stash to the output stack. -/
def it4 : TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  .pop (Sum.inl 1) (fun v o => (v.1, o)) <|
    .branch (fun v => v.2.isSome)
      (.push (Sum.inl 2) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr 4)
      .halt

def itProg : pmrΛ M → TM2.Stmt (pmrΓ M) (pmrΛ M) (pmrσ M)
  | .inl l => liftP M (M.m l)
  | .inr p =>
    if p = 0 then it0 M else if p = 1 then it1 M else if p = 2 then it2 M ei
    else if p = 3 then it3 M eo else it4 M

def itTM : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Fin 3 ⊕ M.K
    k₀ := Sum.inl 0
    k₁ := Sum.inl 2
    Γ := pmrΓ M
    Λ := pmrΛ M
    main := Sum.inr 0
    σ := pmrσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := itProg M ei eo }

def cfgI (p : Fin 5) (o : Option Bool) (i st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨some (Sum.inr p), (M.initialState, o), pmrStk M i st out S⟩

def liftCfgI (i : List Bool) (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M) :=
  ⟨c.l.elim (some (Sum.inr 3)) (fun l => some (Sum.inl l)), (c.var, none), pmrStk M i [] [] c.stk⟩

lemma stepAux_liftI (i : List Bool) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftP M q) (v, none) (pmrStk M i [] [] S) = liftCfgI M i (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M i [] [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | peek k f q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftP, TM2.stepAux]
    rw [show pmrStk M i [] [] S (Sum.inr k) = S k from rfl, pmrStk_update_inr]
    exact ih _ _
  | load a q ih => simp only [liftP, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftP, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftI (i : List Bool) (l : M.Λ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩) =
      some (liftCfgI M i (TM2.stepAux (M.m l) v S)) := by
  show some (TM2.stepAux (liftP M (M.m l)) (v, none) (pmrStk M i [] [] S)) = _
  rw [stepAux_liftI]

lemma run_liftI (i : List Bool) (n : ℕ) : ∀ (c d : TM2.Cfg M.Γ M.Λ M.σ),
    (flip bind M.step)^[n] (some c) = some d →
      (flip bind (itTM M ei eo).step)^[n] (some (liftCfgI M i c)) = some (liftCfgI M i d) := by
  induction n with
  | zero => intro c d h; cases Option.some.inj h; rfl
  | succ n ih =>
    intro c d h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some d at h
    rcases c with ⟨_ | l, v, S⟩
    · change (flip bind M.step)^[n] none = some d at h
      rw [iterate_none] at h; exact absurd h (by simp)
    · change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some d at h
      change (flip bind (itTM M ei eo).step)^[n]
        ((itTM M ei eo).step (liftCfgI M i ⟨some l, v, S⟩)) = _
      rw [step_liftI]
      exact ih _ _ h

lemma it0_true (o : Option Bool) (x : Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (true :: x :: rest) st out S) =
      some (cfgI M 0 (some x) rest (x :: st) out S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, pmrStk_update_1, cfgI]

lemma it0_false (o : Option Bool) (rest st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 0 o (false :: rest) st out S) =
      some (cfgI M 1 (some false) rest st out S) := by
  change some (TM2.stepAux (pmr0 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [pmr0, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_tick (o : Option Bool) (b : Bool) (rest st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o (true :: b :: false :: rest) st [] S) =
      some (cfgI M 2 (some false) rest st [] S) := by
  change some (TM2.stepAux (it1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it1_nil (o : Option Bool) (st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 1 o [] st [] S) = some (cfgI M 4 none [] st [] S) := by
  change some (TM2.stepAux (it1 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it1, TM2.stepAux, pmrStk, pmrStk_update_0, cfgI]

lemma it2_cons (o : Option Bool) (x : Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i (x :: st) [] S) =
      some (cfgI M 2 (some x) i st [] (Function.update S M.k₀ (ei x :: S M.k₀))) := by
  change some (TM2.stepAux (it2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_inr, cfgI]

lemma it2_nil (o : Option Bool) (i : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 2 o i [] [] S) =
      some (liftCfgI M i ⟨some M.main, M.initialState, S⟩) := by
  change some (TM2.stepAux (it2 M ei) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it2, TM2.stepAux, pmrStk, pmrStk_update_1, liftCfgI]

lemma it3_cons (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k))
    (x : M.Γ M.k₁) (t : List (M.Γ M.k₁)) (h : S M.k₁ = x :: t) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) =
      some (cfgI M 3 (some (eo x)) i (eo x :: st) [] (Function.update S M.k₁ t)) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp [pmrStk, pmrStk_update_1, cfgI]

lemma it3_nil (o : Option Bool) (i st : List Bool) (S : ∀ k, List (M.Γ k)) (h : S M.k₁ = []) :
    (itTM M ei eo).step (cfgI M 3 o i st [] S) = some (cfgI M 1 none i st [] S) := by
  change some (TM2.stepAux (it3 M eo) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp only [it3, TM2.stepAux]
  rw [show pmrStk M i st [] S (Sum.inr M.k₁) = S M.k₁ from rfl, h, pmrStk_update_inr]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
  rw [← h, Function.update_eq_self]
  rfl

lemma it4_cons (o : Option Bool) (x : Bool) (st out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] (x :: st) out S) =
      some (cfgI M 4 (some x) [] st (x :: out) S) := by
  change some (TM2.stepAux (it4 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it4, TM2.stepAux, pmrStk, pmrStk_update_1, pmrStk_update_2, cfgI]

lemma it4_nil (o : Option Bool) (out : List Bool) (S : ∀ k, List (M.Γ k)) :
    (itTM M ei eo).step (cfgI M 4 o [] [] out S) =
      some ⟨none, (M.initialState, none), pmrStk M [] [] out S⟩ := by
  change some (TM2.stepAux (it4 M) (M.initialState, o) (pmrStk M _ _ _ _)) = _
  simp [it4, TM2.stepAux, pmrStk, pmrStk_update_1]
  rfl

end IT


section ITRuns

variable (M : FinTM2) (ei : Bool → M.Γ M.k₀) (eo : M.Γ M.k₁ → Bool)

lemma parse_runI (S : ∀ k, List (M.Γ k)) (rest : List Bool) (A : List Bool) :
    ∀ (st : List Bool) (o : Option Bool),
      ∃ n ≤ A.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 0 o (delimit A ++ rest) st [] S)) =
        some (cfgI M 1 (some false) rest (A.reverse ++ st) [] S) := by
  induction A with
  | nil => intro st o; exact rIn_single (it0_false M ei eo o rest st [] S)
  | cons x A ih =>
    intro st o
    obtain ⟨n, hn, he⟩ := rIn_trans
      (rIn_single (it0_true M ei eo o x (delimit A ++ rest) st [] S)) (ih (x :: st) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    simp

lemma load_runI (i : List Bool) (st : List Bool) :
    ∀ (S : ∀ k, List (M.Γ k)) (o : Option Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 2 o i st [] S)) =
        some (liftCfgI M i ⟨some M.main, M.initialState,
          Function.update S M.k₀ ((st.map ei).reverse ++ S M.k₀)⟩) := by
  induction st with
  | nil =>
    intro S o
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact rIn_single (it2_nil M ei eo o i S)
  | cons x st ih =>
    intro S o
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it2_cons M ei eo o x i st S))
      (ih (Function.update S M.k₀ (ei x :: S M.k₀)) (some x))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    rw [Function.update_idem, Function.update_self]
    simp

lemma unload_runI (i : List Bool) (out : List (M.Γ M.k₁)) :
    ∀ (o : Option Bool) (S : ∀ k, List (M.Γ k)) (st : List Bool), S M.k₁ = out →
      ∃ n ≤ out.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 3 o i st [] S)) =
        some (cfgI M 1 none i ((out.map eo).reverse ++ st) [] (Function.update S M.k₁ [])) := by
  induction out with
  | nil =>
    intro o S st h
    have h' : Function.update S M.k₁ [] = S := by rw [← h, Function.update_eq_self]
    rw [h']
    exact rIn_single (it3_nil M ei eo o i st S h)
  | cons x t ih =>
    intro o S st h
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it3_cons M ei eo o i st S x t h))
      (ih (some (eo x)) (Function.update S M.k₁ t) (eo x :: st) (by simp))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 2
    · simp
    · exact Function.update_idem _ _ _

lemma finish_runI (S : ∀ k, List (M.Γ k)) (st : List Bool) :
    ∀ (o : Option Bool) (out : List Bool),
      ∃ n ≤ st.length + 1, (flip bind (itTM M ei eo).step)^[n]
        (some (cfgI M 4 o [] st out S)) =
        some ⟨none, (M.initialState, none), pmrStk M [] [] (st.reverse ++ out) S⟩ := by
  induction st with
  | nil => intro o out; exact rIn_single (it4_nil M ei eo o out S)
  | cons x st ih =>
    intro o out
    obtain ⟨n, hn, he⟩ := rIn_trans (rIn_single (it4_cons M ei eo o x st out S))
      (ih (some x) (x :: out))
    refine ⟨n, by simp only [List.length_cons]; omega, he.trans ?_⟩
    congr 3
    simp

lemma initList_it (l : List Bool) :
    initList (itTM M ei eo) l = cfgI M 0 none l [] [] (fun _ => []) := by
  simp only [initList, cfgI]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, itTM] <;> rfl
  · simp [pmrStk, itTM]

lemma haltList_it (out : List Bool) :
    (⟨none, (M.initialState, none), pmrStk M [] [] out (fun _ => [])⟩ :
      TM2.Cfg (pmrΓ M) (pmrΛ M) (pmrσ M)) = haltList (itTM M ei eo) out := by
  simp only [haltList]
  congr 1
  funext k
  rcases k with j | k
  · fin_cases j <;> simp [pmrStk, itTM] <;> rfl
  · simp [pmrStk, itTM]

end ITRuns

/-- The encoding of a unary counter. -/
lemma bitEncode_list_bool_cons (b : Bool) (u : List Bool) :
    bitEncode (b :: u) = true :: b :: false :: bitEncode u := rfl

theorem isPolyTime_iterate {α : Type} [BitstringEncoding α] (s : α → α) (hs : IsPolyTime s)
    (c : ℕ) (hc : ∀ a, (bitEncode (s a)).length ≤ (bitEncode a).length + c) :
    IsPolyTime (fun p : α × List Bool => s^[p.2.length] p.1) := by
  classical
  obtain ⟨H⟩ := hs
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : M.Γ M.k₁ → Bool := H.outputAlphabet
  let N := itTM M ei eo
  have hrunM : ∀ a : α, TM2OutputsInTime M (List.map H.inputAlphabet.invFun (bitEncode a))
      (some (List.map H.outputAlphabet.invFun (bitEncode (s a))))
      (H.time.eval (bitEncode a).length) := fun a => H.outputsFun a
  -- the main loop
  have loop : ∀ (u : List Bool) (a : α) (Lb : ℕ) (o : Option Bool),
      (bitEncode a).length + c * u.length ≤ Lb →
      ∃ n ≤ u.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2),
        (flip bind N.step)^[n] (some (cfgI M 1 o (bitEncode u) (bitEncode a).reverse [] fun _ => [])) =
        some (haltList N (bitEncode (s^[u.length] a))) := by
    intro u
    induction u with
    | nil =>
      intro a Lb o hL
      have h1 := rIn_single (it1_nil M ei eo o (bitEncode a).reverse (fun _ => []))
      have h2 := finish_runI M ei eo (fun _ => []) (bitEncode a).reverse none []
      obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
      refine ⟨n, ?_, he.trans ?_⟩
      · simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.zero_add,
          List.length_reverse] at hn hL ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hcu : c * (b :: u).length = c * u.length + c := by simp [Nat.mul_succ]
      have hsa : (bitEncode (s a)).length + c * u.length ≤ Lb := by
        have := hc a; omega
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : Function.update (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
            Function.update (fun _ => []) M.k₀ (List.map H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, List.map_reverse]
      rw [hmid, initList_eq_update] at h2
      have h3 : ∃ n ≤ H.time.eval (bitEncode a).length,
          (flip bind N.step)^[n] (some (liftCfgI M (bitEncode u)
            (initList M (List.map H.inputAlphabet.invFun (bitEncode a))))) =
          some (cfgI M 3 none (bitEncode u) [] []
            (haltList M (List.map H.outputAlphabet.invFun (bitEncode (s a)))).stk) := by
        obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM a
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
      have h4 := unload_runI M ei eo (bitEncode u)
        (List.map H.outputAlphabet.invFun (bitEncode (s a))) none _ [] (haltList_stk_k₁ _ _)
      rw [haltList_update_k₁] at h4
      have hout : ((List.map H.outputAlphabet.invFun (bitEncode (s a))).map eo).reverse ++ [] =
          (bitEncode (s a)).reverse := by
        simp [eo, List.map_map]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← Function.iterate_succ_apply] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by omega
      have ha' : (bitEncode a).length ≤ Lb := by omega
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := List.length_reverse
      have e2 : (List.map H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := List.length_map _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := Nat.succ_mul _ _
      rw [List.length_cons, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
      H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
      Polynomial.C (1 + c) * Polynomial.X + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact List.map_id _
    have hUlen : p.2.length ≤ U.length := by
      rw [hU]
      clear hU hin henc
      induction p.2 with
      | nil => simp
      | cons b u ih => rw [bitEncode_list_bool_cons]; simp only [List.length_cons]; omega
    set n := ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p).length with hn
    have hn' : n = 2 * A.length + 1 + U.length := by rw [hn, henc]; simp [length_delimit]
    set Lb := (1 + c) * n with hLb
    have hL : A.length + c * p.2.length ≤ Lb := by
      rw [hLb, Nat.add_mul, Nat.one_mul]
      have : c * p.2.length ≤ c * n := Nat.mul_le_mul_left _ (by omega)
      omega
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [List.append_nil] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
          H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
          Polynomial.C (1 + c) * Polynomial.X + 2).eval n := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((Polynomial.X + 1 + Polynomial.X * (2 * (Polynomial.C (1 + c) * Polynomial.X) + 3 +
            H.time.comp (Polynomial.C (1 + c) * Polynomial.X)) +
            Polynomial.C (1 + c) * Polynomial.X + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [Option.map_some]
        congr 2
        exact (List.map_id _).symm)
    exact key _ hin

end OMA.PolyTimeLib

/- Proof of `isPolyTime_const` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_const (b : β) : IsPolyTime (fun _ : α => b) := by
  let pushRev : List Bool →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) →
      TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) :=
    fun l q => l.foldr (fun x acc => .push () (fun _ => x) acc) q
  let target : List Bool := bitEncode b
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.load (fun _ => none) <| .goto fun _ => ())
        (pushRev target.reverse (.load (fun _ => none) .halt))
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have stepAux_pushRev (l : List Bool)
      (q : TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool))
      (v : Option Bool) (st : List Bool) :
      TM2.stepAux (pushRev l q) v (fun _ => st) =
        TM2.stepAux q v (fun _ => l.reverse ++ st) := by
    induction l generalizing st with
    | nil => rfl
    | cons x xs ih =>
      show TM2.stepAux (.push () (fun _ => x) (pushRev xs q)) v (fun _ => st) = _
      simp only [TM2.stepAux]
      have hupd : Function.update (fun _ : Unit => st) () (x :: st) = (fun _ : Unit => x :: st) := by
        funext k; cases k; rfl
      rw [hupd, ih (x :: st)]
      simp [List.reverse_cons, List.append_assoc]
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
    rfl
  have step_nil :
      N.step (cfg (some ()) []) = some (cfg none target) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    have hupd : Function.update (fun _ : Unit => ([] : List Bool)) () [] = (fun _ : Unit => []) := by
      funext k; cases k; rfl
    rw [hupd, stepAux_pushRev]
    simp only [TM2.stepAux, List.reverse_reverse, List.append_nil, cfg]
    rfl
  have run_all (s : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) s)) =
        some (cfg none target) := by
    induction s with
    | nil => exact rIn_single step_nil
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step_cons c s)) ih
      simpa [Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun a => ?_ }⟩
  set s := bitEncode a
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode a) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun ((toEncoding (α := β)).encode b) = target := by
    change List.map id target = target; simp
  have hb : s.length + 1 ≤
      (Polynomial.X + 1 : Polynomial ℕ).eval ((toEncoding (α := α)).encode a).length := by
    change s.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval s.length
    simp
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_all s) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_snd` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_snd : IsPolyTime (Prod.snd : α × β → β) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .pop () (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop () (fun _ _ => none) <| .goto fun _ => ())
        (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have step_true (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (true :: c :: rest)) = some (cfg (some ()) rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => true :: c :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply, beq_self_eq_true,
      Bool.cond_true]
    rfl
  have step_false (rest : List Bool) :
      N.step (cfg (some ()) (false :: rest)) = some (cfg none rest) := by
    show some (TM2.stepAux (prog ()) none (fun _ => false :: rest)) = _
    dsimp only [prog]
    simp only [TM2.stepAux, List.head?_cons, List.tail_cons, Function.update_apply]
    rfl
  have run_delimit (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n] (some (cfg (some ()) (delimit s ++ t))) =
        some (cfg none t) := by
    induction s with
    | nil => exact rIn_single (step_false t)
    | cons c s ih =>
      have h1 := rIn_single (step_true c (delimit s ++ t))
      have h := rIn_trans h1 ih
      simpa [delimit, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]
    rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]
    rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X
            outputsFun := fun p => ?_ }⟩
  set s := bitEncode p.1
  set t := bitEncode p.2
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit s ++ t := by
    change List.map id (delimit s ++ t) = _
    simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := β)).encode p.2) = t := by
    change List.map id t = t
    simp
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * s.length + 1 + t.length := by
    change (delimit s ++ t).length = _
    simp [length_delimit]
  have hb : s.length + 1 ≤
      (Polynomial.X : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono (run_delimit s t) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_dup` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_dup : IsPolyTime (fun a : α => (a, a)) := by
  let prog : Fin 3 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false) <|
            .push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 3)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2⟩
  have step0_cons (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (c :: rest) s1 s2) =
        some (cfg (some 0) rest (c :: s1) (c :: s2)) := by
    show some (TM2.stepAux (prog 0) none (mk (c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, upd2, cfg]; rfl
  have step0_nil (s1 s2 : List Bool) :
      N.step (cfg (some 0) [] s1 s2) = some (cfg (some 1) [] s1 s2) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1) s2) = some (cfg (some 1) (c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 s2 : List Bool) :
      N.step (cfg (some 1) s0 [] s2) = some (cfg (some 2) (false :: s0) [] s2) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_cons (s0 s1 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 2) s0 s1 (c :: s2)) =
        some (cfg (some 2) (true :: c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 s1 (c :: s2))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step2_nil (s0 s1 : List Bool) :
      N.step (cfg (some 2) s0 s1 []) = some (cfg none s0 s1 []) := by
    show some (TM2.stepAux (prog 2) none (mk s0 s1 [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have run0 (a s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n] (some (cfg (some 0) a s1 s2)) =
        some (cfg (some 1) [] (a.reverse ++ s1) (a.reverse ++ s2)) := by
    induction a generalizing s1 s2 with
    | nil => exact rIn_single (step0_nil s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_cons c a s1 s2)) (ih (c :: s1) (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step2_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons (delimit u ++ a) [] c r)) (ih (c :: u))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 3 * Polynomial.X + 3
            outputsFun := fun x => ?_ }⟩
  set a := bitEncode x
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := α)).encode x) = a := by
    change List.map id a = a; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × α)).encode (x, x)) = delimit a ++ a := by
    change List.map id (delimit a ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (a.length + 1) + (a.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) a [] [])) =
        some (cfg none (delimit a ++ a) [] []) := by
    have h0 := run0 a [] []
    have h1 := run1 [] a.reverse a.reverse
    have h2 := run2 [] a a.reverse
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hb : (a.length + 1) + (a.length + 1) + (a.length + 1) ≤
      (3 * Polynomial.X + 3 : Polynomial ℕ).eval ((toEncoding (α := α)).encode x).length := by
    change _ ≤ (3 * Polynomial.X + 3 : Polynomial ℕ).eval a.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_swap` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_swap : IsPolyTime (Prod.swap : α × β → β × α) := by
  let prog : Fin 4 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ o => o) <|
            .push 1 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 2 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.push 0 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 4
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 4)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2⟩
  have step0_true (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (true :: c :: rest) s1 s2) = some (cfg (some 0) rest (c :: s1) s2) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2) = some (cfg (some 1) rest s1 s2) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 1) (c :: rest) s1 s2) = some (cfg (some 1) rest s1 (c :: s2)) := by
    show some (TM2.stepAux (prog 1) none (mk (c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step1_nil (s1 s2 : List Bool) :
      N.step (cfg (some 1) [] s1 s2) = some (cfg (some 2) [] s1 s2) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1) s2) = some (cfg (some 2) (c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_nil (s0 s2 : List Bool) :
      N.step (cfg (some 2) s0 [] s2) = some (cfg (some 3) (false :: s0) [] s2) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step3_cons (s0 s1 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 3) s0 s1 (c :: s2)) =
        some (cfg (some 3) (true :: c :: s0) s1 s2) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 (c :: s2))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step3_nil (s0 s1 : List Bool) :
      N.step (cfg (some 3) s0 s1 []) = some (cfg none s0 s1 []) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have run0 (a rest s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit a ++ rest) s1 s2)) =
        some (cfg (some 1) rest (a.reverse ++ s1) s2) := by
    induction a generalizing s1 with
    | nil => exact rIn_single (step0_false rest s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_true c (delimit a ++ rest) s1 s2)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (b s1 s2 : List Bool) :
      ∃ n ≤ b.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) b s1 s2)) =
        some (cfg (some 2) [] s1 (b.reverse ++ s2)) := by
    induction b generalizing s2 with
    | nil => exact rIn_single (step1_nil s1 s2)
    | cons c b ih =>
      have h := rIn_trans (rIn_single (step1_cons c b s1 s2)) (ih (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) s0 r s2)) =
        some (cfg (some 3) (false :: (r.reverse ++ s0)) [] s2) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step2_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 c r s2)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run3 (u a r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 3) (delimit u ++ a) [] r)) =
        some (cfg none (delimit (r.reverse ++ u) ++ a) [] []) := by
    induction r generalizing u with
    | nil => exact rIn_single (step3_nil (delimit u ++ a) [])
    | cons c r ih =>
      have h1 := rIn_single (step3_cons (delimit u ++ a) [] c r)
      have h2 := ih (c :: u)
      have h := rIn_trans h1 h2
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  set a := bitEncode p.1
  set b := bitEncode p.2
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := α × β)).encode p) = delimit a ++ b := by
    change List.map id (delimit a ++ b) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := β × α)).encode p.swap) = delimit b ++ a := by
    change List.map id (delimit b ++ a) = _; simp
  have hrun : ∃ n ≤ (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none (delimit b ++ a) [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run2 [] a.reverse b.reverse
    have h3 := run3 [] a b.reverse
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2 h3
    exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
  have hlen : ((toEncoding (α := α × β)).encode p).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (b.length + 1) + (a.length + 1) + (b.length + 1) ≤
      (2 * Polynomial.X + 4 : Polynomial ℕ).eval ((toEncoding (α := α × β)).encode p).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_select` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_select :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  let prog : Fin 5 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 5) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ _ => none) <|
        .pop 0 (fun _ o => o) <|
        .pop 0 (fun v _ => v) <|
        .branch (fun v => v == some true)
          (.load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 4)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ o => o) <|
            .push 1 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) <| .goto fun _ => 3)
    else if q = 3 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) .halt)
    else
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <| .goto fun _ => 4)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 5
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 5)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (rest : List Bool) :
      N.step (cfg (some 0) (true :: true :: false :: rest) []) =
        some (cfg (some 1) rest []) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: true :: false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step0_false (rest : List Bool) :
      N.step (cfg (some 0) (true :: false :: false :: rest) []) =
        some (cfg (some 4) rest []) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: false :: false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_true (c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 1) (true :: c :: rest) s1) = some (cfg (some 1) rest (c :: s1)) := by
    show some (TM2.stepAux (prog 1) none (mk (true :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_false (rest s1 : List Bool) :
      N.step (cfg (some 1) (false :: rest) s1) = some (cfg (some 2) rest s1) := by
    show some (TM2.stepAux (prog 1) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 2) (c :: rest) s1) = some (cfg (some 2) rest s1) := by
    show some (TM2.stepAux (prog 2) none (mk (c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_nil (s1 : List Bool) :
      N.step (cfg (some 2) [] s1) = some (cfg (some 3) [] s1) := by
    show some (TM2.stepAux (prog 2) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step3_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 3) s0 (c :: s1)) = some (cfg (some 3) (c :: s0) s1) := by
    show some (TM2.stepAux (prog 3) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step3_nil (s0 : List Bool) :
      N.step (cfg (some 3) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 3) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step4_true (c : Bool) (rest : List Bool) :
      N.step (cfg (some 4) (true :: c :: rest) []) = some (cfg (some 4) rest []) := by
    show some (TM2.stepAux (prog 4) none (mk (true :: c :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step4_false (rest : List Bool) :
      N.step (cfg (some 4) (false :: rest) []) = some (cfg none rest []) := by
    show some (TM2.stepAux (prog 4) none (mk (false :: rest) [])) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have run1 (s rest s1 : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (delimit s ++ rest) s1)) =
        some (cfg (some 2) rest (s.reverse ++ s1)) := by
    induction s generalizing s1 with
    | nil => exact rIn_single (step1_false rest s1)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step1_true c (delimit s ++ rest) s1)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run2 (t s1 : List Bool) :
      ∃ n ≤ t.length + 1, (flip bind N.step)^[n] (some (cfg (some 2) t s1)) =
        some (cfg (some 3) [] s1) := by
    induction t with
    | nil => exact rIn_single (step2_nil s1)
    | cons c t ih =>
      have h := rIn_trans (rIn_single (step2_cons c t s1)) ih
      simpa [Nat.add_comm] using h
  have run3 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 3) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step3_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step3_cons s0 c r)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run4 (s t : List Bool) :
      ∃ n ≤ s.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) (delimit s ++ t) [])) =
        some (cfg none t []) := by
    induction s with
    | nil => exact rIn_single (step4_false t)
    | cons c s ih =>
      have h := rIn_trans (rIn_single (step4_true c (delimit s ++ t))) ih
      simpa [delimit, Nat.add_comm] using h
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨b, x, y⟩
  set s := bitEncode x
  set t := bitEncode y
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))) =
      true :: b :: false :: (delimit s ++ t) := by
    change List.map id (true :: b :: false :: (delimit s ++ t)) = _
    simp
  have hlen : ((toEncoding (α := Bool × (β × β))).encode (b, (x, y))).length =
      2 * s.length + t.length + 4 := by
    change (true :: b :: false :: (delimit s ++ t)).length = _
    simp [length_delimit]; omega
  cases b with
  | true =>
    have hout : List.map (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if true then x else y)) = s := by
      change List.map id s = s; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1) + (t.length + 1) + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: true :: false :: (delimit s ++ t)) [])) =
          some (cfg none s []) := by
      have h0 := rIn_single (step0_true (delimit s ++ t))
      have h1 := run1 s t []
      have h2 := run2 t s.reverse
      have h3 := run3 [] s.reverse
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3
      exact rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3
    have hb : 1 + (s.length + 1) + (t.length + 1) + (s.length + 1) ≤
        (Polynomial.X : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (true, (x, y))).length := by
      rw [hlen, Polynomial.eval_X]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  | false =>
    have hout : List.map (Equiv.refl Bool).invFun
        ((toEncoding (α := β)).encode (if false then x else y)) = t := by
      change List.map id t = t; simp
    have hrun : ∃ n ≤ 1 + (s.length + 1),
        (flip bind N.step)^[n]
          (some (cfg (some 0) (true :: false :: false :: (delimit s ++ t)) [])) =
          some (cfg none t []) :=
      rIn_trans (rIn_single (step0_false (delimit s ++ t))) (run4 s t)
    have hb : 1 + (s.length + 1) ≤
        (Polynomial.X : Polynomial ℕ).eval
          ((toEncoding (α := Bool × (β × β))).encode (false, (x, y))).length := by
      rw [hlen, Polynomial.eval_X]; omega
    rw [hin, hout]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
      rw [← init_eq, ← halt_eq] at he
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natSucc` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natSucc_incBits : List Bool → List Bool
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: isPolyTime_natSucc_incBits rest

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_natSucc : IsPolyTime Nat.succ := by
  have incBits_encodePosNum (p : PosNum) :
      isPolyTime_natSucc_incBits (Computability.encodePosNum p) =
        Computability.encodePosNum (PosNum.succ p) := by
    induction p with
    | one => rfl
    | bit0 p _ => rfl
    | bit1 p ih =>
      simp only [Computability.encodePosNum, PosNum.succ, isPolyTime_natSucc_incBits, ih]
  have incBits_encodeNat (n : ℕ) :
      isPolyTime_natSucc_incBits (Computability.encodeNat n) =
        Computability.encodeNat (Nat.succ n) := by
    unfold Computability.encodeNat
    have hsucc : ((Nat.succ n : ℕ) : Num) = Num.succ (n : Num) := by
      apply Num.to_nat_inj.1
      simp [Num.cast_succ]
    rw [hsucc]
    cases h : (n : Num) with
    | zero => rfl
    | pos p =>
      simp only [Computability.encodeNum, Num.succ, Num.succ']
      exact incBits_encodePosNum p
  let prog : Fin 2 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 2) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.push 1 (fun _ => false) <| .load (fun _ => none) <| .goto fun _ => 0)
          (.push 0 (fun _ => true) <| .load (fun _ => none) <| .goto fun _ => 1)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) <| .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (rest s1 : List Bool) :
      N.step (cfg (some 0) (true :: rest) s1) = some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none (mk (true :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1) = some (cfg (some 1) (true :: rest) s1) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step0_nil (s1 : List Bool) :
      N.step (cfg (some 0) [] s1) = some (cfg (some 1) [true] s1) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1)) = some (cfg (some 1) (c :: s0) s1) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 : List Bool) :
      N.step (cfg (some 1) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run1 (s0 r : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r)) =
        some (cfg none (r.reverse ++ s0) []) := by
    induction r generalizing s0 with
    | nil => exact rIn_single (step1_nil s0)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r)) (ih (c :: s0))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run0 (s s1 : List Bool) :
      ∃ n ≤ 2 * s.length + s1.length + 2, (flip bind N.step)^[n] (some (cfg (some 0) s s1)) =
        some (cfg none (s1.reverse ++ isPolyTime_natSucc_incBits s) []) := by
    induction s generalizing s1 with
    | nil =>
      have h := rIn_trans (rIn_single (step0_nil s1)) (run1 [true] s1)
      exact rIn_mono h (by simp; omega)
    | cons c rest ih =>
      cases c with
      | false =>
        have h := rIn_trans (rIn_single (step0_false rest s1)) (run1 (true :: rest) s1)
        exact rIn_mono h (by simp; omega)
      | true =>
        have h := rIn_trans (rIn_single (step0_true rest s1)) (ih (false :: s1))
        have h' : (false :: s1).reverse ++ isPolyTime_natSucc_incBits rest =
            s1.reverse ++ isPolyTime_natSucc_incBits (true :: rest) := by
          simp [isPolyTime_natSucc_incBits, List.reverse_cons, List.append_assoc]
        rw [h'] at h
        exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 2
            outputsFun := fun n => ?_ }⟩
  set s := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := ℕ)).encode n) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ)).encode (Nat.succ n)) = isPolyTime_natSucc_incBits s := by
    change List.map id (Computability.encodeNat (Nat.succ n)) = _
    rw [List.map_id, incBits_encodeNat]
  have hrun := run0 s []
  simp only [List.length_nil, List.reverse_nil, List.nil_append, add_zero] at hrun
  have hb : 2 * s.length + 2 ≤
      (2 * Polynomial.X + 2 : Polynomial ℕ).eval ((toEncoding (α := ℕ)).encode n).length := by
    change 2 * s.length + 2 ≤ (2 * Polynomial.X + 2 : Polynomial ℕ).eval s.length
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨m, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natDouble` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natDouble_bits : List Bool → List Bool
  | [] => []
  | c :: rest => false :: c :: rest

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_natDouble : IsPolyTime (fun n : ℕ => 2 * n) := by
  let prog : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
    .peek () (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push () (fun _ => false) <| .load (fun _ => none) .halt)
        (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := prog }
  let cfg (l : Option Unit) (s : List Bool) : N.Cfg := ⟨l, none, fun _ => s⟩
  have step_nil : N.step (cfg (some ()) []) = some (cfg none []) := by
    show some (TM2.stepAux (prog ()) none (fun _ => [])) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  have step_cons (c : Bool) (rest : List Bool) :
      N.step (cfg (some ()) (c :: rest)) = some (cfg none (false :: c :: rest)) := by
    show some (TM2.stepAux (prog ()) none (fun _ => c :: rest)) = _
    simp [prog, TM2.stepAux, cfg]; rfl
  have init_eq (l : List Bool) : initList N l = cfg (some ()) l := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l := by
    simp only [haltList, cfg, N]; rfl
  have encodeNat_double (n : ℕ) :
      Computability.encodeNat (2 * n) =
        isPolyTime_natDouble_bits (Computability.encodeNat n) := by
    unfold Computability.encodeNat
    cases h : (n : Num) with
    | zero =>
      have hn : n = 0 := by
        have := congrArg ((↑) : Num → ℕ) h
        simpa using this
      subst hn
      rfl
    | pos p =>
      have hn : (n : ℕ) = (p : ℕ) := by
        have := congrArg ((↑) : Num → ℕ) h
        simpa using this
      have h2 : ((2 * n : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
        apply Num.to_nat_inj.1
        simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, hn]
        omega
      rw [h2]
      simp only [Computability.encodeNum]
      cases hp : Computability.encodePosNum p with
      | nil => exact absurd hp (Computability.encodePosNum_nonempty p)
      | cons c rest =>
        simp only [Computability.encodePosNum, hp, isPolyTime_natDouble_bits]
  have run_bits (s : List Bool) :
      ∃ m ≤ 1, (flip bind N.step)^[m] (some (cfg (some ()) s)) =
        some (cfg none (isPolyTime_natDouble_bits s)) := by
    cases s with
    | nil => exact rIn_single step_nil
    | cons c rest => exact rIn_single (step_cons c rest)
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 1
            outputsFun := fun n => ?_ }⟩
  set s := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun ((toEncoding (α := ℕ)).encode n) = s := by
    change List.map id s = s; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ)).encode (2 * n)) = isPolyTime_natDouble_bits s := by
    change List.map id (Computability.encodeNat (2 * n)) = _
    rw [List.map_id, encodeNat_double n]
  have hb : 1 ≤ (1 : Polynomial ℕ).eval ((toEncoding (α := ℕ)).encode n).length := by
    simp
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨m, hle, he⟩ := rIn_mono (run_bits s) hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryLen` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryLen_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryLen_uEnc k

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_unaryLen :
    IsPolyTime (fun x : List Bool => List.replicate x.length false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryLen_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryLen_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryLen_uEnc, List.cons_append, ih]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryLen_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
  let prog : Fin 2 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 2) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 2
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_cons (a b c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 0) (a :: b :: c :: rest) s1) = some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none (mk (a :: b :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_nil (s1 : List Bool) :
      N.step (cfg (some 0) [] s1) = some (cfg (some 1) [] s1) := by
    show some (TM2.stepAux (prog 0) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1)) =
        some (cfg (some 1) (true :: false :: false :: s0) s1) := by
    show some (TM2.stepAux (prog 1) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s0 : List Bool) :
      N.step (cfg (some 1) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 1) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run0 (x : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (bitEncode x) (List.replicate k false))) =
        some (cfg (some 1) [] (List.replicate (x.length + k) false)) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) [] _)) = _
      simpa using rIn_single (step0_nil (List.replicate k false))
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (bitEncode (b :: xs)) (List.replicate k false)) =
          some (cfg (some 0) (bitEncode xs) (List.replicate (k + 1) false)) :=
        step0_cons true b false (bitEncode xs) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (s0 : List Bool) (k : ℕ) :
      ∃ n ≤ k + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) s0 (List.replicate k false))) =
        some (cfg none (isPolyTime_unaryLen_uEnc k ++ s0) []) := by
    induction k generalizing s0 with
    | zero => exact rIn_single (step1_nil s0)
    | succ k ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 false (List.replicate k false)))
        (ih (true :: false :: false :: s0))
      rw [uEnc_succ_append] at h
      exact rIn_mono h (by omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 2
            outputsFun := fun x => ?_ }⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode x) = bitEncode x := by
    change List.map id (bitEncode x) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate x.length false)) =
      isPolyTime_unaryLen_uEnc x.length := by
    change List.map id (bitEncode (List.replicate x.length false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (x.length + 1),
      (flip bind N.step)^[n] (some (cfg (some 0) (bitEncode x) [])) =
        some (cfg none (isPolyTime_unaryLen_uEnc x.length) []) := by
    have h0 := run0 x 0
    have h1 := run1 [] x.length
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1
    exact rIn_trans h0 h1
  have hb : (x.length + 1) + (x.length + 1) ≤
      (Polynomial.X + 2 : Polynomial ℕ).eval ((toEncoding (α := List Bool)).encode x).length := by
    change _ ≤ (Polynomial.X + 2 : Polynomial ℕ).eval (bitEncode x).length
    rw [bitEncode_len]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryAdd` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryAdd_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryAdd_uEnc k

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_unaryAdd :
    IsPolyTime (fun p : List Bool × List Bool =>
      List.replicate (p.1.length + p.2.length) false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryAdd_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryAdd_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryAdd_uEnc, List.cons_append, ih]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryAdd_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
  let prog : Fin 3 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 3) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 2)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 2
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 : List Bool) : Fin 2 → List Bool := fun k => if k = 0 then s0 else s1
  have upd0 (s0 s1 s0' : List Bool) :
      Function.update (mk s0 s1) 0 s0' = mk s0' s1 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s1' : List Bool) :
      Function.update (mk s0 s1) 1 s1' = mk s0 s1' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 3)) (s0 s1 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1⟩
  have step0_true (b1 b2 b3 b4 b5 : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 0) (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1) =
        some (cfg (some 0) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 0) none
      (mk (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1) = some (cfg (some 1) rest s1) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (a b c : Bool) (rest s1 : List Bool) :
      N.step (cfg (some 1) (a :: b :: c :: rest) s1) = some (cfg (some 1) rest (false :: s1)) := by
    show some (TM2.stepAux (prog 1) none (mk (a :: b :: c :: rest) s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step1_nil (s1 : List Bool) :
      N.step (cfg (some 1) [] s1) = some (cfg (some 2) [] s1) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1)) =
        some (cfg (some 2) (true :: false :: false :: s0) s1) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1))) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step2_nil (s0 : List Bool) :
      N.step (cfg (some 2) s0 []) = some (cfg none s0 []) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [])) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have run0 (x rest : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ rest) (List.replicate k false))) =
        some (cfg (some 1) rest (List.replicate (x.length + k) false)) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) (false :: rest) _)) = _
      simpa using rIn_single (step0_false rest (List.replicate k false))
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (delimit (bitEncode (b :: xs)) ++ rest)
            (List.replicate k false)) =
          some (cfg (some 0) (delimit (bitEncode xs) ++ rest) (List.replicate (k + 1) false)) :=
        step0_true true true b true false (delimit (bitEncode xs) ++ rest) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (y : List Bool) (k : ℕ) :
      ∃ n ≤ y.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (bitEncode y) (List.replicate k false))) =
        some (cfg (some 2) [] (List.replicate (y.length + k) false)) := by
    induction y generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 1) [] _)) = _
      simpa using rIn_single (step1_nil (List.replicate k false))
    | cons b ys ih =>
      have h1 : N.step (cfg (some 1) (bitEncode (b :: ys)) (List.replicate k false)) =
          some (cfg (some 1) (bitEncode ys) (List.replicate (k + 1) false)) :=
        step1_cons true b false (bitEncode ys) (List.replicate k false)
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run2 (s0 : List Bool) (k : ℕ) :
      ∃ n ≤ k + 1, (flip bind N.step)^[n]
        (some (cfg (some 2) s0 (List.replicate k false))) =
        some (cfg none (isPolyTime_unaryAdd_uEnc k ++ s0) []) := by
    induction k generalizing s0 with
    | zero => exact rIn_single (step2_nil s0)
    | succ k ih =>
      have h := rIn_trans (rIn_single (step2_cons s0 false (List.replicate k false)))
        (ih (true :: false :: false :: s0))
      rw [uEnc_succ_append] at h
      exact rIn_mono h (by omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] := by
    simp only [initList, cfg, N]; rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] := by
    simp only [haltList, cfg, N]; rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 3
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool × List Bool)).encode (x, y)) =
      delimit (bitEncode x) ++ bitEncode y := by
    change List.map id (delimit (bitEncode x) ++ bitEncode y) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate (x.length + y.length) false)) =
      isPolyTime_unaryAdd_uEnc (x.length + y.length) := by
    change List.map id (bitEncode (List.replicate (x.length + y.length) false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (y.length + 1) + (x.length + y.length + 1),
      (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ bitEncode y) [])) =
        some (cfg none (isPolyTime_unaryAdd_uEnc (x.length + y.length)) []) := by
    have h0 := run0 x (bitEncode y) 0
    have h1 := run1 y x.length
    have h2 := run2 [] (x.length + y.length)
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1 h2
    rw [Nat.add_comm y.length x.length] at h1
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 3 * y.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    simp only [List.length_append, length_delimit, bitEncode_len]
    omega
  have hb : (x.length + 1) + (y.length + 1) + (x.length + y.length + 1) ≤
      (Polynomial.X + 3 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_unaryMul` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_unaryMul_uEnc : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: false :: isPolyTime_unaryMul_uEnc k

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_unaryMul :
    IsPolyTime (fun p : List Bool × List Bool =>
      List.replicate (p.1.length * p.2.length) false) := by
  have uEnc_succ_append (k : ℕ) (s : List Bool) :
      isPolyTime_unaryMul_uEnc k ++ true :: false :: false :: s =
        isPolyTime_unaryMul_uEnc (k + 1) ++ s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [isPolyTime_unaryMul_uEnc, List.cons_append, ih]
  have uEnc_add (a b : ℕ) :
      isPolyTime_unaryMul_uEnc a ++ isPolyTime_unaryMul_uEnc b =
        isPolyTime_unaryMul_uEnc (a + b) := by
    induction a with
    | zero => simp [isPolyTime_unaryMul_uEnc]
    | succ a ih =>
      simp only [isPolyTime_unaryMul_uEnc, List.cons_append, ih, Nat.succ_add]
  have bitEncode_rep (k : ℕ) :
      bitEncode (List.replicate k false) = isPolyTime_unaryMul_uEnc k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: false :: bitEncode (List.replicate k false) = _
      rw [ih]; rfl
  have bitEncode_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih =>
      change (true :: b :: false :: bitEncode xs).length = _
      simp only [List.length_cons, ih]; omega
  let prog : Fin 6 → TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) (Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 1 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 0)
          (.load (fun _ => none) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 0 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none) <|
            .pop 0 (fun _ _ => none) <|
            .push 2 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 1)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else if q = 2 then
      .pop 1 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) <| .goto fun _ => 5)
    else if q = 3 then
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 3 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => false) <|
            .push 0 (fun _ => true) <|
            .load (fun _ => none) <| .goto fun _ => 3)
          (.load (fun _ => none) <| .goto fun _ => 4)
    else if q = 4 then
      .pop 3 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.push 2 (fun _ => false) <|
            .load (fun _ => none) <| .goto fun _ => 4)
          (.load (fun _ => none) <| .goto fun _ => 2)
    else
      .pop 2 (fun _ o => o) <|
        .branch (fun v => v.isSome)
          (.load (fun _ => none) <| .goto fun _ => 5)
          (.load (fun _ => none) .halt)
  let N : FinTM2 :=
    { K := Fin 4
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 6
      main := 0
      σ := Option Bool
      initialState := none
      m := prog }
  let mk (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else if k = 2 then s2 else s3
  have upd0 (s0 s1 s2 s3 s0' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 0 s0' = mk s0' s1 s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s3 s1' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 1 s1' = mk s0 s1' s2 s3 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s3 s2' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 2 s2' = mk s0 s1 s2' s3 := by
    funext k; fin_cases k <;> rfl
  have upd3 (s0 s1 s2 s3 s3' : List Bool) :
      Function.update (mk s0 s1 s2 s3) 3 s3' = mk s0 s1 s2 s3' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 6)) (s0 s1 s2 s3 : List Bool) : N.Cfg := ⟨l, none, mk s0 s1 s2 s3⟩
  have step0_true (b1 b2 b3 b4 b5 : Bool) (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 0) (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1 s2 s3) =
        some (cfg (some 0) rest (false :: s1) s2 s3) := by
    show some (TM2.stepAux (prog 0) none
      (mk (true :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2 s3) = some (cfg (some 1) rest s1 s2 s3) := by
    show some (TM2.stepAux (prog 0) none (mk (false :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (a b c : Bool) (rest s1 s2 s3 : List Bool) :
      N.step (cfg (some 1) (a :: b :: c :: rest) s1 s2 s3) =
        some (cfg (some 1) rest s1 (false :: s2) s3) := by
    show some (TM2.stepAux (prog 1) none (mk (a :: b :: c :: rest) s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, cfg]; rfl
  have step1_nil (s1 s2 s3 : List Bool) :
      N.step (cfg (some 1) [] s1 s2 s3) = some (cfg (some 2) [] s1 s2 s3) := by
    show some (TM2.stepAux (prog 1) none (mk [] s1 s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step2_cons (s0 : List Bool) (c : Bool) (s1 s2 s3 : List Bool) :
      N.step (cfg (some 2) s0 (c :: s1) s2 s3) = some (cfg (some 3) s0 s1 s2 s3) := by
    show some (TM2.stepAux (prog 2) none (mk s0 (c :: s1) s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step2_nil (s0 s2 s3 : List Bool) :
      N.step (cfg (some 2) s0 [] s2 s3) = some (cfg (some 5) s0 [] s2 s3) := by
    show some (TM2.stepAux (prog 2) none (mk s0 [] s2 s3)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step3_cons (s0 s1 : List Bool) (c : Bool) (s2 s3 : List Bool) :
      N.step (cfg (some 3) s0 s1 (c :: s2) s3) =
        some (cfg (some 3) (true :: false :: false :: s0) s1 s2 (false :: s3)) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 (c :: s2) s3)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd2, upd3, cfg]; rfl
  have step3_nil (s0 s1 s3 : List Bool) :
      N.step (cfg (some 3) s0 s1 [] s3) = some (cfg (some 4) s0 s1 [] s3) := by
    show some (TM2.stepAux (prog 3) none (mk s0 s1 [] s3)) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step4_cons (s0 s1 s2 : List Bool) (c : Bool) (s3 : List Bool) :
      N.step (cfg (some 4) s0 s1 s2 (c :: s3)) =
        some (cfg (some 4) s0 s1 (false :: s2) s3) := by
    show some (TM2.stepAux (prog 4) none (mk s0 s1 s2 (c :: s3))) = _
    simp [prog, TM2.stepAux, mk, upd2, upd3, cfg]; rfl
  have step4_nil (s0 s1 s2 : List Bool) :
      N.step (cfg (some 4) s0 s1 s2 []) = some (cfg (some 2) s0 s1 s2 []) := by
    show some (TM2.stepAux (prog 4) none (mk s0 s1 s2 [])) = _
    simp [prog, TM2.stepAux, mk, upd3, cfg]; rfl
  have step5_cons (s0 : List Bool) (c : Bool) (s2 : List Bool) :
      N.step (cfg (some 5) s0 [] (c :: s2) []) = some (cfg (some 5) s0 [] s2 []) := by
    show some (TM2.stepAux (prog 5) none (mk s0 [] (c :: s2) [])) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step5_nil (s0 : List Bool) :
      N.step (cfg (some 5) s0 [] [] []) = some (cfg none s0 [] [] []) := by
    show some (TM2.stepAux (prog 5) none (mk s0 [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have run0 (x rest : List Bool) (k : ℕ) :
      ∃ n ≤ x.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ rest) (List.replicate k false) [] [])) =
        some (cfg (some 1) rest (List.replicate (x.length + k) false) [] []) := by
    induction x generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 0) (false :: rest) _ [] [])) = _
      simpa using rIn_single (step0_false rest (List.replicate k false) [] [])
    | cons b xs ih =>
      have h1 : N.step (cfg (some 0) (delimit (bitEncode (b :: xs)) ++ rest)
            (List.replicate k false) [] []) =
          some (cfg (some 0) (delimit (bitEncode xs) ++ rest)
            (List.replicate (k + 1) false) [] []) :=
        step0_true true true b true false (delimit (bitEncode xs) ++ rest)
          (List.replicate k false) [] []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : xs.length + (k + 1) = (b :: xs).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run1 (y : List Bool) (m k : ℕ) :
      ∃ n ≤ y.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 1) (bitEncode y) (List.replicate m false) (List.replicate k false) [])) =
        some (cfg (some 2) [] (List.replicate m false) (List.replicate (y.length + k) false) []) := by
    induction y generalizing k with
    | nil =>
      change ∃ n ≤ 0 + 1, (flip bind N.step)^[n] (some (cfg (some 1) [] _ _ [])) = _
      simpa using rIn_single (step1_nil (List.replicate m false) (List.replicate k false) [])
    | cons b ys ih =>
      have h1 : N.step (cfg (some 1) (bitEncode (b :: ys))
            (List.replicate m false) (List.replicate k false) []) =
          some (cfg (some 1) (bitEncode ys)
            (List.replicate m false) (List.replicate (k + 1) false) []) :=
        step1_cons true b false (bitEncode ys) (List.replicate m false) (List.replicate k false) []
      have h := rIn_trans (rIn_single h1) (ih (k + 1))
      have hlen : ys.length + (k + 1) = (b :: ys).length + k := by simp; omega
      rw [hlen] at h
      exact rIn_mono h (by simp; omega)
  have run5 (s0 : List Bool) (r : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 5) s0 [] (List.replicate r false) [])) =
        some (cfg none s0 [] [] []) := by
    induction r with
    | zero => exact rIn_single (step5_nil s0)
    | succ r ih =>
      have h := rIn_trans (rIn_single (step5_cons s0 false (List.replicate r false))) ih
      exact rIn_mono h (by omega)
  have run3 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ r + 1, (flip bind N.step)^[n]
        (some (cfg (some 3) s0 s1 (List.replicate r false) (List.replicate t false))) =
        some (cfg (some 4) (isPolyTime_unaryMul_uEnc r ++ s0) s1 []
          (List.replicate (r + t) false)) := by
    induction r generalizing s0 t with
    | zero =>
      simp only [List.replicate_zero, isPolyTime_unaryMul_uEnc, List.nil_append, zero_add]
      exact rIn_single (step3_nil s0 s1 (List.replicate t false))
    | succ r ih =>
      have h1 : N.step (cfg (some 3) s0 s1 (List.replicate (r + 1) false)
            (List.replicate t false)) =
          some (cfg (some 3) (true :: false :: false :: s0) s1 (List.replicate r false)
            (List.replicate (t + 1) false)) :=
        step3_cons s0 s1 false (List.replicate r false) (List.replicate t false)
      have h := rIn_trans (rIn_single h1) (ih (true :: false :: false :: s0) (t + 1))
      rw [uEnc_succ_append] at h
      have hlen : r + (t + 1) = r + 1 + t := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run4 (s0 s1 : List Bool) (r t : ℕ) :
      ∃ n ≤ t + 1, (flip bind N.step)^[n]
        (some (cfg (some 4) s0 s1 (List.replicate r false) (List.replicate t false))) =
        some (cfg (some 2) s0 s1 (List.replicate (t + r) false) []) := by
    induction t generalizing r with
    | zero =>
      simp only [List.replicate_zero, zero_add]
      exact rIn_single (step4_nil s0 s1 (List.replicate r false))
    | succ t ih =>
      have h1 : N.step (cfg (some 4) s0 s1 (List.replicate r false)
            (List.replicate (t + 1) false)) =
          some (cfg (some 4) s0 s1 (List.replicate (r + 1) false)
            (List.replicate t false)) :=
        step4_cons s0 s1 (List.replicate r false) false (List.replicate t false)
      have h := rIn_trans (rIn_single h1) (ih (r + 1))
      have hlen : t + (r + 1) = t + 1 + r := by omega
      rw [hlen] at h
      exact rIn_mono h (by omega)
  have run2 (s0 : List Bool) (m r : ℕ) :
      ∃ n ≤ m * (2 * r + 3) + (r + 2), (flip bind N.step)^[n]
        (some (cfg (some 2) s0 (List.replicate m false) (List.replicate r false) [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (m * r) ++ s0) [] [] []) := by
    induction m generalizing s0 with
    | zero =>
      simp only [List.replicate_zero, zero_mul, isPolyTime_unaryMul_uEnc, List.nil_append, zero_add]
      have h := rIn_trans (rIn_single (step2_nil s0 (List.replicate r false) [])) (run5 s0 r)
      exact rIn_mono h (by omega)
    | succ m ih =>
      have h1 := rIn_single (step2_cons s0 false (List.replicate m false)
        (List.replicate r false) [])
      have h3 := run3 s0 (List.replicate m false) r 0
      have h4 := run4 (isPolyTime_unaryMul_uEnc r ++ s0) (List.replicate m false) 0 r
      have hrest := ih (isPolyTime_unaryMul_uEnc r ++ s0)
      simp only [List.replicate_zero, add_zero] at h3 h4
      have h := rIn_trans (rIn_trans (rIn_trans h1 h3) h4) hrest
      have hcat : isPolyTime_unaryMul_uEnc (m * r) ++ (isPolyTime_unaryMul_uEnc r ++ s0) =
          isPolyTime_unaryMul_uEnc ((m + 1) * r) ++ s0 := by
        rw [← List.append_assoc, uEnc_add, Nat.add_mul, one_mul]
      rw [hcat] at h
      exact rIn_mono h (by
        have : (m + 1) * (2 * r + 3) = m * (2 * r + 3) + (2 * r + 3) := by ring
        omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool × List Bool)).encode (x, y)) =
      delimit (bitEncode x) ++ bitEncode y := by
    change List.map id (delimit (bitEncode x) ++ bitEncode y) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode (List.replicate (x.length * y.length) false)) =
      isPolyTime_unaryMul_uEnc (x.length * y.length) := by
    change List.map id (bitEncode (List.replicate (x.length * y.length) false)) = _
    rw [List.map_id, bitEncode_rep]
  have hrun : ∃ n ≤ (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)),
      (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit (bitEncode x) ++ bitEncode y) [] [] [])) =
        some (cfg none (isPolyTime_unaryMul_uEnc (x.length * y.length)) [] [] []) := by
    have h0 := run0 x (bitEncode y) 0
    have h1 := run1 y x.length 0
    have h2 := run2 [] x.length y.length
    simp only [List.replicate_zero, add_zero, List.append_nil] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 3 * y.length + 1 := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    simp only [List.length_append, length_delimit, bitEncode_len]
    omega
  have hb : (x.length + 1) + (y.length + 1) +
        (x.length * (2 * y.length + 3) + (y.length + 2)) ≤
      (2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 4 : Polynomial ℕ).eval
        ((toEncoding (α := List Bool × List Bool)).encode (x, y)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    nlinarith
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

/- Proof of `isPolyTime_natLt` for the polynomial-time closure library. -/

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def isPolyTime_natLt_cmpBits (acc : Bool) : List Bool → List Bool → Bool
  | [], [] => acc
  | [], _ :: _ => true
  | _ :: _, [] => false
  | ba :: sa, bb :: sb =>
      isPolyTime_natLt_cmpBits (if ba == bb then acc else bb) sa sb

open Turing OMA.R_ComplexityTheory_P_eq_BPP_R1 in
theorem isPolyTime_natLt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have hone : ((PosNum.one : PosNum) : ℕ) = 1 := rfl
  have pos_pos : ∀ p : PosNum, 0 < (p : ℕ) := by
    intro p
    induction p with
    | one => decide
    | bit0 p ih => simp only [PosNum.cast_bit0]; omega
    | bit1 p ih => simp only [PosNum.cast_bit1]; omega
  have cmp_pos (p q : PosNum) (acc : Bool) :
      isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p) (Computability.encodePosNum q) =
        if (p : ℕ) < (q : ℕ) then true else if (p : ℕ) = (q : ℕ) then acc else false := by
    induction p generalizing q acc with
    | one =>
      cases q with
      | one => simp [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
      | bit0 q' =>
        have hq := pos_pos q'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum q' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit0]
          split_ifs <;> first | rfl | omega
      | bit1 q' =>
        have hq := pos_pos q'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum q' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit1]
          split_ifs <;> first | rfl | omega
    | bit0 p' ih =>
      cases q with
      | one =>
        have hp := pos_pos p'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum p' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit0]
          split_ifs <;> first | rfl | omega
      | bit0 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit0 p'))
            (Computability.encodePosNum (PosNum.bit0 q')) =
            isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' acc]
        simp only [PosNum.cast_bit0]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' < q' + q' by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' < q' + q') by omega,
            show (p' : ℕ) + p' ≠ q' + q' by omega]
      | bit1 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit0 p'))
            (Computability.encodePosNum (PosNum.bit1 q')) =
            isPolyTime_natLt_cmpBits true (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' true]
        simp only [PosNum.cast_bit0, PosNum.cast_bit1]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' < q' + q' + 1 by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' < q' + q' + 1) by omega,
            show (p' : ℕ) + p' ≠ q' + q' + 1 by omega]
    | bit1 p' ih =>
      cases q with
      | one =>
        have hp := pos_pos p'
        simp only [Computability.encodePosNum, isPolyTime_natLt_cmpBits]
        cases h : Computability.encodePosNum p' with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p')
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hone, PosNum.cast_bit1]
          split_ifs <;> first | rfl | omega
      | bit0 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit1 p'))
            (Computability.encodePosNum (PosNum.bit0 q')) =
            isPolyTime_natLt_cmpBits false (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' false]
        simp only [PosNum.cast_bit1, PosNum.cast_bit0]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' + 1 < q' + q' by omega]
        · simp [h, show ¬((q' : ℕ) + q' + 1 < q' + q') by omega]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' + 1 < q' + q') by omega,
            show (p' : ℕ) + p' + 1 ≠ q' + q' by omega]
      | bit1 q' =>
        have hstep : isPolyTime_natLt_cmpBits acc
            (Computability.encodePosNum (PosNum.bit1 p'))
            (Computability.encodePosNum (PosNum.bit1 q')) =
            isPolyTime_natLt_cmpBits acc (Computability.encodePosNum p')
              (Computability.encodePosNum q') := rfl
        rw [hstep, ih q' acc]
        simp only [PosNum.cast_bit1]
        rcases lt_trichotomy (p' : ℕ) (q' : ℕ) with h | h | h
        · simp [h, show (p' : ℕ) + p' + 1 < q' + q' + 1 by omega]
        · simp [h]
        · simp [show ¬(p' : ℕ) < q' by omega, show (p' : ℕ) ≠ q' by omega,
            show ¬((p' : ℕ) + p' + 1 < q' + q' + 1) by omega,
            show (p' : ℕ) + p' ≠ q' + q' by omega]
  have cmp_nat (m n : ℕ) :
      isPolyTime_natLt_cmpBits false (Computability.encodeNat m) (Computability.encodeNat n) =
        decide (m < n) := by
    unfold Computability.encodeNat
    cases hm : (m : Num) with
    | zero =>
      have hm0 : m = 0 := by have := congrArg ((↑) : Num → ℕ) hm; simpa using this
      cases hn : (n : Num) with
      | zero =>
        have hn0 : n = 0 := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        subst hm0; subst hn0; rfl
      | pos q =>
        have hnq : n = (q : ℕ) := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        have hq := pos_pos q
        simp only [Computability.encodeNum]
        cases h : Computability.encodePosNum q with
        | nil => exact absurd h (Computability.encodePosNum_nonempty q)
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hm0, hnq]
          exact (decide_eq_true hq).symm
    | pos p =>
      have hmp : m = (p : ℕ) := by have := congrArg ((↑) : Num → ℕ) hm; simpa using this
      have hp := pos_pos p
      cases hn : (n : Num) with
      | zero =>
        have hn0 : n = 0 := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        simp only [Computability.encodeNum]
        cases h : Computability.encodePosNum p with
        | nil => exact absurd h (Computability.encodePosNum_nonempty p)
        | cons c cs =>
          simp only [isPolyTime_natLt_cmpBits, hmp, hn0]
          exact (decide_eq_false (by omega)).symm
      | pos q =>
        have hnq : n = (q : ℕ) := by have := congrArg ((↑) : Num → ℕ) hn; simpa using this
        simp only [Computability.encodeNum, cmp_pos p q false, hmp, hnq]
        by_cases hlt : (p : ℕ) < (q : ℕ)
        · simp [hlt]
        · simp [hlt]
  let cmpStmt (acc : Bool) :
      TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 6) (Option Bool × Option Bool) :=
    .pop 2 (fun _ o => (o, none)) <|
      .pop 0 (fun v o => (v.1, o)) <|
      .branch (fun v => v.1.isSome)
        (.branch (fun v => v.2.isSome)
          (.branch (fun v => if v.1 == v.2 then acc else v.2.getD false)
            (.load (fun _ => (none, none)) <| .goto fun _ => 3)
            (.load (fun _ => (none, none)) <| .goto fun _ => 2))
          (.load (fun _ => (none, none)) <| .goto fun _ => 4))
        (.branch (fun v => v.2.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 5)
          (.push 0 (fun _ => acc) <| .load (fun _ => (none, none)) .halt))
  let prog : Fin 6 →
      TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 6) (Option Bool × Option Bool) := fun q =>
    if q = 0 then
      .pop 0 (fun _ o => (o, none)) <|
        .branch (fun v => v.1 == some true)
          (.pop 0 (fun _ o => (o, none)) <|
            .push 1 (fun v => v.1.getD false) <|
            .load (fun _ => (none, none)) <| .goto fun _ => 0)
          (.load (fun _ => (none, none)) <| .goto fun _ => 1)
    else if q = 1 then
      .pop 1 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false) <|
            .load (fun _ => (none, none)) <| .goto fun _ => 1)
          (.load (fun _ => (none, none)) <| .goto fun _ => 2)
    else if q = 2 then
      cmpStmt false
    else if q = 3 then
      cmpStmt true
    else if q = 4 then
      .pop 2 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 4)
          (.push 0 (fun _ => false) <| .load (fun _ => (none, none)) .halt)
    else
      .pop 0 (fun _ o => (o, none)) <|
        .branch (fun v => v.1.isSome)
          (.load (fun _ => (none, none)) <| .goto fun _ => 5)
          (.push 0 (fun _ => true) <| .load (fun _ => (none, none)) .halt)
  let N : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 0
      Γ := fun _ => Bool
      Λ := Fin 6
      main := 0
      σ := Option Bool × Option Bool
      initialState := (none, none)
      m := prog }
  let mk (s0 s1 s2 : List Bool) : Fin 3 → List Bool :=
    fun k => if k = 0 then s0 else if k = 1 then s1 else s2
  have upd0 (s0 s1 s2 s0' : List Bool) :
      Function.update (mk s0 s1 s2) 0 s0' = mk s0' s1 s2 := by
    funext k; fin_cases k <;> rfl
  have upd1 (s0 s1 s2 s1' : List Bool) :
      Function.update (mk s0 s1 s2) 1 s1' = mk s0 s1' s2 := by
    funext k; fin_cases k <;> rfl
  have upd2 (s0 s1 s2 s2' : List Bool) :
      Function.update (mk s0 s1 s2) 2 s2' = mk s0 s1 s2' := by
    funext k; fin_cases k <;> rfl
  let cfg (l : Option (Fin 6)) (s0 s1 s2 : List Bool) : N.Cfg := ⟨l, (none, none), mk s0 s1 s2⟩
  let accLab (acc : Bool) : Fin 6 := if acc then 3 else 2
  have step0_true (c : Bool) (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (true :: c :: rest) s1 s2) = some (cfg (some 0) rest (c :: s1) s2) := by
    show some (TM2.stepAux (prog 0) (none, none) (mk (true :: c :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, upd1, cfg]; rfl
  have step0_false (rest s1 s2 : List Bool) :
      N.step (cfg (some 0) (false :: rest) s1 s2) = some (cfg (some 1) rest s1 s2) := by
    show some (TM2.stepAux (prog 0) (none, none) (mk (false :: rest) s1 s2)) = _
    simp [prog, TM2.stepAux, mk, upd0, cfg]; rfl
  have step1_cons (s0 : List Bool) (c : Bool) (s1 s2 : List Bool) :
      N.step (cfg (some 1) s0 (c :: s1) s2) = some (cfg (some 1) s0 s1 (c :: s2)) := by
    show some (TM2.stepAux (prog 1) (none, none) (mk s0 (c :: s1) s2)) = _
    simp [prog, TM2.stepAux, mk, upd1, upd2, cfg]; rfl
  have step1_nil (s0 s2 : List Bool) :
      N.step (cfg (some 1) s0 [] s2) = some (cfg (some 2) s0 [] s2) := by
    show some (TM2.stepAux (prog 1) (none, none) (mk s0 [] s2)) = _
    simp [prog, TM2.stepAux, mk, upd1, cfg]; rfl
  have step4_cons (c : Bool) (sa : List Bool) :
      N.step (cfg (some 4) [] [] (c :: sa)) = some (cfg (some 4) [] [] sa) := by
    show some (TM2.stepAux (prog 4) (none, none) (mk [] [] (c :: sa))) = _
    simp [prog, TM2.stepAux, mk, upd2, cfg]; rfl
  have step4_nil :
      N.step (cfg (some 4) [] [] []) = some (cfg none [false] [] []) := by
    show some (TM2.stepAux (prog 4) (none, none) (mk [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step5_cons (c : Bool) (sb : List Bool) :
      N.step (cfg (some 5) (c :: sb) [] []) = some (cfg (some 5) sb [] []) := by
    show some (TM2.stepAux (prog 5) (none, none) (mk (c :: sb) [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step5_nil :
      N.step (cfg (some 5) [] [] []) = some (cfg none [true] [] []) := by
    show some (TM2.stepAux (prog 5) (none, none) (mk [] [] [])) = _
    simp [prog, TM2.stepAux, mk, cfg]
    congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_nil_nil (acc : Bool) :
      N.step (cfg (some (accLab acc)) [] [] []) = some (cfg none [acc] [] []) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk [] [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk [] [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_nil_cons (acc bb : Bool) (sb : List Bool) :
      N.step (cfg (some (accLab acc)) (bb :: sb) [] []) = some (cfg (some 5) sb [] []) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk (bb :: sb) [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk (bb :: sb) [] [])) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_cons_nil (acc ba : Bool) (sa : List Bool) :
      N.step (cfg (some (accLab acc)) [] [] (ba :: sa)) = some (cfg (some 4) [] [] sa) := by
    cases acc
    · show some (TM2.stepAux (prog 2) (none, none) (mk [] [] (ba :: sa))) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
    · show some (TM2.stepAux (prog 3) (none, none) (mk [] [] (ba :: sa))) = _
      simp [prog, cmpStmt, TM2.stepAux, mk, cfg]
      congr 2; funext k; fin_cases k <;> rfl
  have step_cmp_cons_cons (acc ba bb : Bool) (sa sb : List Bool) :
      N.step (cfg (some (accLab acc)) (bb :: sb) [] (ba :: sa)) =
        some (cfg (some (accLab (if ba == bb then acc else bb))) sb [] sa) := by
    cases acc <;> cases ba <;> cases bb <;> (
      dsimp only [accLab, cfg]
      simp [N, FinTM2.step, TM2.step, prog, cmpStmt, TM2.stepAux, mk]
      congr 2; funext k; fin_cases k <;> rfl)
  have run0 (a rest s1 s2 : List Bool) :
      ∃ n ≤ a.length + 1, (flip bind N.step)^[n]
        (some (cfg (some 0) (delimit a ++ rest) s1 s2)) =
        some (cfg (some 1) rest (a.reverse ++ s1) s2) := by
    induction a generalizing s1 with
    | nil => exact rIn_single (step0_false rest s1 s2)
    | cons c a ih =>
      have h := rIn_trans (rIn_single (step0_true c (delimit a ++ rest) s1 s2)) (ih (c :: s1))
      simpa [delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run1 (s0 r s2 : List Bool) :
      ∃ n ≤ r.length + 1, (flip bind N.step)^[n] (some (cfg (some 1) s0 r s2)) =
        some (cfg (some 2) s0 [] (r.reverse ++ s2)) := by
    induction r generalizing s2 with
    | nil => exact rIn_single (step1_nil s0 s2)
    | cons c r ih =>
      have h := rIn_trans (rIn_single (step1_cons s0 c r s2)) (ih (c :: s2))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using h
  have run4 (sa : List Bool) :
      ∃ n ≤ sa.length + 1, (flip bind N.step)^[n] (some (cfg (some 4) [] [] sa)) =
        some (cfg none [false] [] []) := by
    induction sa with
    | nil => exact rIn_single step4_nil
    | cons c sa ih =>
      have h := rIn_trans (rIn_single (step4_cons c sa)) ih
      simpa [Nat.add_comm] using h
  have run5 (sb : List Bool) :
      ∃ n ≤ sb.length + 1, (flip bind N.step)^[n] (some (cfg (some 5) sb [] [])) =
        some (cfg none [true] [] []) := by
    induction sb with
    | nil => exact rIn_single step5_nil
    | cons c sb ih =>
      have h := rIn_trans (rIn_single (step5_cons c sb)) ih
      simpa [Nat.add_comm] using h
  have run_cmp (sa sb : List Bool) (acc : Bool) :
      ∃ n ≤ sa.length + sb.length + 2,
        (flip bind N.step)^[n] (some (cfg (some (accLab acc)) sb [] sa)) =
          some (cfg none [isPolyTime_natLt_cmpBits acc sa sb] [] []) := by
    induction sa generalizing sb acc with
    | nil =>
      cases sb with
      | nil => exact rIn_mono (rIn_single (step_cmp_nil_nil acc)) (by omega)
      | cons bb sb =>
        have h := rIn_trans (rIn_single (step_cmp_nil_cons acc bb sb)) (run5 sb)
        exact rIn_mono h (by simp; omega)
    | cons ba sa ih =>
      cases sb with
      | nil =>
        have h := rIn_trans (rIn_single (step_cmp_cons_nil acc ba sa)) (run4 sa)
        exact rIn_mono h (by simp; omega)
      | cons bb sb =>
        have h := rIn_trans (rIn_single (step_cmp_cons_cons acc ba bb sa sb))
          (ih sb (if ba == bb then acc else bb))
        exact rIn_mono h (by simp; omega)
  have init_eq (l : List Bool) : initList N l = cfg (some 0) l [] [] := by
    simp only [initList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  have halt_eq (l : List Bool) : haltList N l = cfg none l [] [] := by
    simp only [haltList, cfg, N]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨{ tm := N
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * Polynomial.X + 4
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨m, n⟩
  set a := Computability.encodeNat m
  set b := Computability.encodeNat n
  have hin : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := ℕ × ℕ)).encode (m, n)) = delimit a ++ b := by
    change List.map id (delimit a ++ b) = _; simp
  have hout : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := Bool)).encode (decide (m < n))) =
      [isPolyTime_natLt_cmpBits false a b] := by
    change List.map id [decide (m < n)] = _
    rw [List.map_id, cmp_nat m n]
  have hrun : ∃ k ≤ (a.length + 1) + (a.length + 1) + (a.length + b.length + 2),
      (flip bind N.step)^[k] (some (cfg (some 0) (delimit a ++ b) [] [])) =
        some (cfg none [isPolyTime_natLt_cmpBits false a b] [] []) := by
    have h0 := run0 a b [] []
    have h1 := run1 b a.reverse []
    have h2 := run_cmp a b false
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1 h2
    exact rIn_trans (rIn_trans h0 h1) h2
  have hlen : ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length = 2 * a.length + 1 + b.length := by
    change (delimit a ++ b).length = _; simp [length_delimit]
  have hb : (a.length + 1) + (a.length + 1) + (a.length + b.length + 2) ≤
      (2 * Polynomial.X + 4 : Polynomial ℕ).eval ((toEncoding (α := ℕ × ℕ)).encode (m, n)).length := by
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rw [hin, hout]
  exact Classical.choice (by
    obtain ⟨k, hle, he⟩ := rIn_mono hrun hb
    rw [← init_eq, ← halt_eq] at he
    exact ⟨⟨⟨k, he⟩, hle⟩⟩)

end OMA.PolyTimeLib

namespace OMA.PolyTimeLib

open ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

theorem isPolyTime_fst : IsPolyTime (Prod.fst : α × β → α) :=
  OMA.R_ComplexityTheory_P_eq_BPP_R1.comp_fst (γ := β) id isPolyTime_id

theorem isPolyTime_comp' {f : α → β} {g : β → γ} (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun x => g (f x)) := isPolyTime_comp hf hg

theorem isPolyTime_prodMap_left {f : α → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × β => (f p.1, p.2)) := by
  have h := isPolyTime_comp' (isPolyTime_swap (α := β) (β := γ))
    (isPolyTime_comp' (isPolyTime_prodMap_right (α := β) hf) (isPolyTime_swap (α := α) (β := β)))
  exact h

theorem isPolyTime_pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) := by
  have h := isPolyTime_comp' (isPolyTime_prodMap_left (β := γ) hf)
    (isPolyTime_comp' (isPolyTime_prodMap_right (α := α) hg) (isPolyTime_dup (α := α)))
  exact h

theorem isPolyTime_ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => if c x then f x else g x) :=
  isPolyTime_comp' (isPolyTime_select (β := β)) (isPolyTime_pair hc (isPolyTime_pair hf hg))

theorem isPolyTime_unaryPoly (q : Polynomial ℕ) :
    IsPolyTime (fun x : List Bool => List.replicate (q.eval x.length) false) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]
    simpa using isPolyTime_comp' isPolyTime_unaryAdd (isPolyTime_pair hp hr)
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    induction k with
    | zero => simpa using isPolyTime_const (α := List Bool) (List.replicate a false)
    | succ k ih =>
      have h := isPolyTime_comp' isPolyTime_unaryMul (isPolyTime_pair ih isPolyTime_unaryLen)
      simpa [pow_succ, mul_assoc] using h

/- ## Assembly of H2 -/

lemma length_encodePosNum_succ (p : PosNum) :
    (Computability.encodePosNum (PosNum.succ p)).length ≤
      (Computability.encodePosNum p).length + 1 := by
  induction p with
  | one => simp [PosNum.succ, Computability.encodePosNum]
  | bit0 p _ => simp [PosNum.succ, Computability.encodePosNum]
  | bit1 p ih => simp [PosNum.succ, Computability.encodePosNum]; omega

lemma length_encodeNat_succ (n : ℕ) :
    (Computability.encodeNat (n + 1)).length ≤ (Computability.encodeNat n).length + 1 := by
  unfold Computability.encodeNat
  have : ((n + 1 : ℕ) : Num) = Num.succ (n : Num) := by
    apply Num.to_nat_inj.1; simp [Num.cast_succ]
  rw [this]
  cases h : (n : Num) with
  | zero => simp [Num.succ, Num.succ', Computability.encodeNum, Computability.encodePosNum]
  | pos p =>
    simpa [Num.succ, Num.succ', Computability.encodeNum] using length_encodePosNum_succ p

end OMA.PolyTimeLib


namespace BoundedWitness

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib Turing

theorem isPolyTime_not : IsPolyTime Bool.not := by
  obtain ⟨M⟩ := isPolyTime_id (α := Bool)
  refine ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
    outputsFun := fun a => ?_ }⟩
  convert M.outputsFun a using 1
  cases a <;> simp [Equiv.boolNot, BitstringEncoding.toEncoding]

private theorem iterate_succ_zero (n : ℕ) : Nat.succ^[n] 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]

/-- Compute a bit-list length as a binary natural via a counted loop. -/
theorem time_length : IsPolyTime (List.length : List Bool → ℕ) := by
  have size (n : ℕ) : (bitEncode n.succ).length ≤ (bitEncode n).length + 1 :=
    length_encodeNat_succ n
  have iterate := isPolyTime_iterate Nat.succ isPolyTime_natSucc 1 size
  have length : IsPolyTime (fun xs : List Bool => Nat.succ^[xs.length] 0) :=
    isPolyTime_comp' iterate (isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_id)
  simpa only [iterate_succ_zero] using length

end BoundedWitness


/- A linear-time machine for appending two lists in the pinned encoding. -/

namespace PnpBitLists

open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono)

private abbrev Stacks := Fin 2
private abbrev Label := Fin 3
private abbrev Register := Option Bool
private abbrev Statement := TM2.Stmt (fun _ : Stacks => Bool) Label Register

private def program (label : Label) : Statement :=
  if label = 0 then
    -- A first-component bit has the form true,true,true,b,true,false.
    .pop 0 (fun _ bit => bit) <|
      .branch (· == some true)
        (.pop 0 (fun s _ => s) <|
         .pop 0 (fun s _ => s) <|
         .pop 0 (fun _ bit => bit) <|
         .pop 0 (fun s _ => s) <|
         .pop 0 (fun s _ => s) <|
         .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0))
        (.load (fun _ => none) <| .goto (fun _ => 1))
  else if label = 1 then
    -- A second-component bit has the form true,b,false.
    .pop 0 (fun _ bit => bit) <|
      .branch Option.isSome
        (.pop 0 (fun _ bit => bit) <|
         .pop 0 (fun s _ => s) <|
         .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 1))
        (.load (fun _ => none) <| .goto (fun _ => 2))
  else
    -- The buffer holds the concatenation in reverse order. Frame each bit on the way back.
    .pop 1 (fun _ bit => bit) <|
      .branch Option.isSome
        (.push 0 (fun _ => false) <| .push 0 (·.getD false) <| .push 0 (fun _ => true) <|
          .load (fun _ => none) <| .goto (fun _ => 2))
        (.load (fun _ => none) .halt)

private abbrev machine : FinTM2 where
  K := Stacks
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Label
  main := 0
  σ := Register
  initialState := none
  m := program

private def stackLists (input buffer : List Bool) : Stacks → List Bool :=
  fun k => if k = 0 then input else buffer

private theorem update_input (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 0 next = stackLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_buffer (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 1 next = stackLists input next := by
  funext k
  fin_cases k <;> rfl

private def config (label : Option Label) (input buffer : List Bool) : machine.Cfg :=
  ⟨label, none, stackLists input buffer⟩

private theorem step_first (b : Bool) (rest buffer : List Bool) :
    machine.step (config (some 0) (true :: true :: true :: b :: true :: false :: rest) buffer) =
      some (config (some 0) rest (b :: buffer)) := by
  change some (TM2.stepAux (program 0) none
    (stackLists (true :: true :: true :: b :: true :: false :: rest) buffer)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_separator (rest buffer : List Bool) :
    machine.step (config (some 0) (false :: rest) buffer) = some (config (some 1) rest buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists (false :: rest) buffer)) = _
  simp [program, TM2.stepAux, stackLists, update_input, config]; rfl

private theorem step_second (b : Bool) (rest buffer : List Bool) :
    machine.step (config (some 1) (true :: b :: false :: rest) buffer) =
      some (config (some 1) rest (b :: buffer)) := by
  change some (TM2.stepAux (program 1) none (stackLists (true :: b :: false :: rest) buffer)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_second_done (buffer : List Bool) :
    machine.step (config (some 1) [] buffer) = some (config (some 2) [] buffer) := by
  change some (TM2.stepAux (program 1) none (stackLists [] buffer)) = _
  simp [program, TM2.stepAux, stackLists, update_input, config]; rfl

private theorem step_return (b : Bool) (output buffer : List Bool) :
    machine.step (config (some 2) output (b :: buffer)) =
      some (config (some 2) (true :: b :: false :: output) buffer) := by
  change some (TM2.stepAux (program 2) none (stackLists output (b :: buffer))) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_input, update_buffer, config]
  all_goals rfl

private theorem step_halt (output : List Bool) :
    machine.step (config (some 2) output []) = some (config none output []) := by
  change some (TM2.stepAux (program 2) none (stackLists output [])) = _
  simp [program, TM2.stepAux, stackLists, update_buffer, config]; rfl

private theorem encode_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

private theorem encode_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [encode_cons, ih]

private theorem encode_length (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [encode_cons, ih]; omega

private theorem run_first (xs rest buffer : List Bool) :
    ∃ n ≤ xs.length + 1, (flip bind machine.step)^[n]
      (some (config (some 0) (delimit (bitEncode xs) ++ rest) buffer)) =
        some (config (some 1) rest (xs.reverse ++ buffer)) := by
  induction xs generalizing buffer with
  | nil => exact rIn_single (step_separator rest buffer)
  | cons b xs ih =>
    have next := step_first b (delimit (bitEncode xs) ++ rest) buffer
    have run := rIn_trans (rIn_single next) (ih (b :: buffer))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem run_second (ys buffer : List Bool) :
    ∃ n ≤ ys.length + 1, (flip bind machine.step)^[n]
      (some (config (some 1) (bitEncode ys) buffer)) =
        some (config (some 2) [] (ys.reverse ++ buffer)) := by
  induction ys generalizing buffer with
  | nil => exact rIn_single (step_second_done buffer)
  | cons b ys ih =>
    have run := rIn_trans (rIn_single (step_second b (bitEncode ys) buffer)) (ih (b :: buffer))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem run_return (buffer output : List Bool) :
    ∃ n ≤ buffer.length + 1, (flip bind machine.step)^[n]
      (some (config (some 2) output buffer)) =
        some (config none (bitEncode buffer.reverse ++ output) []) := by
  induction buffer generalizing output with
  | nil => exact rIn_single (step_halt output)
  | cons b buffer ih =>
    have run := rIn_trans (rIn_single (step_return b output buffer)) (ih (true :: b :: false :: output))
    simp only [List.reverse_cons, encode_append, encode_cons, List.append_assoc]
    exact rIn_mono run (by simp; omega)

/-- Concatenation preserves every payload bit and runs in linear time in the
canonical input size. It gives the snoc operation used by the witness finder. -/
theorem isPolyTime_append :
    IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 3
            outputsFun := fun (x,y) => ?_ }⟩
  have first := run_first x (bitEncode y) []
  simp only [List.append_nil] at first
  have run := rIn_trans (rIn_trans first (run_second y x.reverse))
    (run_return (y.reverse ++ x.reverse) [])
  let n := Classical.choose run
  have hn : n ≤ (x.length+1) + (y.length+1) + ((y.reverse ++ x.reverse).length+1) :=
    (Classical.choose_spec run).1
  have path := (Classical.choose_spec run).2
  refine { steps := n, evals_in_steps := ?_, steps_le_m := ?_ }
  · change (flip bind machine.step)^[n]
        (some (initList machine (List.map id (delimit (bitEncode x) ++ bitEncode y)))) =
      some (haltList machine (List.map id (bitEncode (x ++ y))))
    have init_eq (l : List Bool) : initList machine l = config (some 0) l [] := by
      simp only [initList, config, machine]
      rfl
    have halt_eq (l : List Bool) : haltList machine l = config none l [] := by
      simp only [haltList, config, machine]
      rfl
    rw [List.map_id, List.map_id, init_eq, halt_eq]
    dsimp only [n]
    simpa only [List.reverse_append, List.reverse_reverse, List.append_nil] using path
  · change n ≤ (Polynomial.X + 3 : Polynomial ℕ).eval
      (delimit (bitEncode x) ++ bitEncode y).length
    simp only [List.length_append, List.length_reverse] at hn
    simp [encode_length]
    omega


end PnpBitLists


/- A linear-time parser for a triple-framed bit-list field and its raw suffix. -/

namespace PnpFrames

open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono)

def splitField : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: rest => ([], rest)
  | [true] => ([], [])
  | [true, b] => ([b], [])
  | true :: b :: _ :: rest => (b :: (splitField rest).1, (splitField rest).2)

private theorem encode_cons (b : Bool) (xs : List Bool) :
    bitEncode (b::xs) = true :: b :: false :: bitEncode xs := rfl

theorem split_encoded (xs tail : List Bool) :
    splitField (bitEncode xs ++ false :: tail) = (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [encode_cons]
    change (b :: (splitField (bitEncode xs ++ false :: tail)).1,
      (splitField (bitEncode xs ++ false :: tail)).2) = _
    rw [ih]

theorem split_encoded_end (xs : List Bool) : splitField (bitEncode xs) = (xs, []) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [encode_cons]
    change (b :: (splitField (bitEncode xs)).1, (splitField (bitEncode xs)).2) = _
    rw [ih]

private abbrev State := Option Bool
private abbrev Mark := Fin 2
private abbrev Tape := Fin 2
private abbrev Cmd := TM2.Stmt (fun _ : Tape => Bool) Mark State

private def skipTwo (next : Cmd) : Cmd :=
  .pop 0 (fun previous _ => previous) <| .pop 0 (fun previous _ => previous) next

private def separator : Cmd :=
  .push 0 (fun _ => false) <| .load (fun _ => none) <| .goto (fun _ => 1)

private def fieldProg (label : Mark) : Cmd :=
  if label = 0 then
    .pop 0 (fun _ v => v) <|
      .branch Option.isSome
        (.pop 0 (fun _ v => v) <|
          .pop 0 (fun old _ => old) <|
          .branch (· == some true)
            (.pop 0 (fun _ v => v) <|
              .branch Option.isSome
                (.pop 0 (fun _ v => v) <|
                  .pop 0 (fun old _ => old) <|
                  .pop 0 (fun old _ => old) <|
                  skipTwo (.push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0)))
                separator)
            separator)
        separator
  else
    .pop 1 (fun _ v => v) <|
      .branch Option.isSome
        (.push 0 (fun _ => false) <|
          .push 0 (fun _ => true) <|
          .push 0 (·.getD false) <|
          .push 0 (fun _ => true) <|
          .push 0 (fun _ => true) <|
          .push 0 (fun _ => true) <|
          .load (fun _ => none) <| .goto (fun _ => 1))
        (.load (fun _ => none) .halt)

private abbrev fieldMachine : FinTM2 where
  K := Tape
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Mark
  main := 0
  σ := State
  initialState := none
  m := fieldProg

private def stateLists (input buffer : List Bool) : Tape → List Bool :=
  fun k => if k = 0 then input else buffer

private theorem update_zero (input buffer next : List Bool) :
    Function.update (stateLists input buffer) 0 next = stateLists next buffer := by
  funext k
  fin_cases k <;> rfl

private theorem update_one (input buffer next : List Bool) :
    Function.update (stateLists input buffer) 1 next = stateLists input next := by
  funext k
  fin_cases k <;> rfl

private def cfg (label : Option Mark) (input buffer : List Bool) : fieldMachine.Cfg :=
  ⟨label, none, stateLists input buffer⟩

private theorem parse_next (b : Bool) (rest buffer : List Bool) :
    fieldMachine.step (cfg (some 0) (bitEncode (true :: b :: rest)) buffer) =
      some (cfg (some 0) (bitEncode rest.tail) (b :: buffer)) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists (bitEncode (true :: b :: rest)) buffer)) = _
  cases b <;> cases rest <;>
    simp [encode_cons, fieldProg, separator, skipTwo, TM2.stepAux,
      stateLists, update_zero, update_one, cfg]
  all_goals rfl

private theorem parse_empty (buffer : List Bool) :
    fieldMachine.step (cfg (some 0) [] buffer) = some (cfg (some 1) [false] buffer) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists [] buffer)) = _
  simp [fieldProg, separator, TM2.stepAux, stateLists, update_zero, cfg]
  rfl

private theorem parse_short (buffer : List Bool) :
    fieldMachine.step (cfg (some 0) (bitEncode [true]) buffer) = some (cfg (some 1) [false] buffer) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists (bitEncode [true]) buffer)) = _
  simp [encode_cons, fieldProg, separator, TM2.stepAux, stateLists, update_zero, cfg]
  rfl

private theorem parse_separator (rest buffer : List Bool) :
    fieldMachine.step (cfg (some 0) (bitEncode (false :: rest)) buffer) =
      some (cfg (some 1) (false :: bitEncode rest) buffer) := by
  change some (TM2.stepAux (fieldProg 0) none (stateLists (bitEncode (false :: rest)) buffer)) = _
  simp [encode_cons, fieldProg, separator, TM2.stepAux, stateLists, update_zero, cfg]
  rfl

private theorem return_next (b : Bool) (output buffer : List Bool) :
    fieldMachine.step (cfg (some 1) output (b :: buffer)) =
      some (cfg (some 1) (true :: true :: true :: b :: true :: false :: output) buffer) := by
  change some (TM2.stepAux (fieldProg 1) none (stateLists output (b :: buffer))) = _
  cases b <;> simp [fieldProg, TM2.stepAux, stateLists, update_zero, update_one, cfg]
  all_goals rfl

private theorem return_done (output : List Bool) :
    fieldMachine.step (cfg (some 1) output []) = some (cfg none output []) := by
  change some (TM2.stepAux (fieldProg 1) none (stateLists output [])) = _
  simp [fieldProg, TM2.stepAux, stateLists, update_one, cfg]
  rfl

private theorem run_parse (raw buffer : List Bool) :
    ∃ n ≤ raw.length+1, (flip bind fieldMachine.step)^[n]
      (some (cfg (some 0) (bitEncode raw) buffer)) =
      some (cfg (some 1) (false :: bitEncode (splitField raw).2)
        ((splitField raw).1.reverse ++ buffer)) := by
  match raw with
  | [] => exact rIn_single (parse_empty buffer)
  | false :: rest =>
    exact rIn_mono (rIn_single (parse_separator rest buffer)) (by simp)
  | [true] =>
    exact rIn_mono (rIn_single (parse_short buffer)) (by simp)
  | [true, b] =>
    have run := rIn_trans (rIn_single (parse_next b [] buffer)) (rIn_single (parse_empty (b :: buffer)))
    exact rIn_mono run (by simp)
  | true :: b :: c :: rest =>
    have run := rIn_trans (rIn_single (parse_next b (c :: rest) buffer)) (run_parse rest (b :: buffer))
    simp only [splitField, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)
termination_by raw.length

private theorem run_return (buffer suffix out : List Bool) :
    ∃ n ≤ buffer.length+1, (flip bind fieldMachine.step)^[n]
      (some (cfg (some 1) (delimit (bitEncode out) ++ suffix) buffer)) =
      some (cfg none (delimit (bitEncode (buffer.reverse ++ out)) ++ suffix) []) := by
  induction buffer generalizing out with
  | nil => exact rIn_single (return_done _)
  | cons b buffer ih =>
    have step := return_next b (delimit (bitEncode out) ++ suffix) buffer
    change fieldMachine.step (cfg (some 1) (delimit (bitEncode out) ++ suffix) (b :: buffer)) =
      some (cfg (some 1) (delimit (bitEncode (b :: out)) ++ suffix) buffer) at step
    have run := rIn_trans (rIn_single step) (ih (b :: out))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem size_encode (raw : List Bool) : (bitEncode raw).length = 3 * raw.length := by
  induction raw with
  | nil => rfl
  | cons b raw ih => simp [encode_cons, ih]; omega

private theorem size_left (raw : List Bool) : (splitField raw).1.length ≤ raw.length := by
  fun_induction splitField raw <;> simp_all
  all_goals omega

/-- The parser consumes canonical frames until the first separator at a frame boundary.
    Its behavior on every malformed payload is specified by the total `splitField`. -/
theorem isPolyTime_splitField : IsPolyTime splitField := by
  refine ⟨{ tm := fieldMachine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 2, outputsFun := fun raw => ?_ }⟩
  have run := rIn_trans (run_parse raw [])
    (show ∃ n ≤ ((splitField raw).1.reverse ++ []).length + 1,
      (flip bind fieldMachine.step)^[n]
        (some (cfg (some 1) (false :: bitEncode (splitField raw).2)
          ((splitField raw).1.reverse ++ []))) = _ from
          run_return ((splitField raw).1.reverse ++ []) (bitEncode (splitField raw).2) [])
  let n := Classical.choose run
  have hn : n ≤ raw.length + 1 + (((splitField raw).1.reverse ++ []).length + 1) :=
    (Classical.choose_spec run).1
  have path := (Classical.choose_spec run).2
  refine { steps := n, evals_in_steps := ?_, steps_le_m := ?_ }
  · have init_eq (l : List Bool) : initList fieldMachine l = cfg (some 0) l [] := by
      simp only [initList, cfg, fieldMachine]
      rfl
    have halt_eq (l : List Bool) : haltList fieldMachine l = cfg none l [] := by
      simp only [haltList, cfg, fieldMachine]
      rfl
    change (flip bind fieldMachine.step)^[n] (some (initList fieldMachine (List.map id (bitEncode raw)))) =
      some (haltList fieldMachine (List.map id (delimit (bitEncode (splitField raw).1) ++ bitEncode (splitField raw).2)))
    rw [List.map_id, List.map_id, init_eq, halt_eq]
    dsimp only [n]
    simpa only [List.append_nil, List.reverse_reverse] using path
  · change n ≤ (Polynomial.X + 2 : Polynomial ℕ).eval (bitEncode raw).length
    simp only [List.append_nil, List.length_reverse] at hn
    simp [size_encode]
    have := size_left raw
    omega


end PnpFrames


/- Canonical bit-list operations used by bounded witness search. -/

namespace WitnessMachinePrimitives

open ComplexityTheory BitstringEncoding Turing StateTransition Function

/-- A Boolean followed by a bit list has the same encoding as their cons. -/
theorem isPolyTime_cons : IsPolyTime (fun p : Bool × List Bool => p.1 :: p.2) := by
  let machine := idComputableInPolyTime (bitEncode : Bool × List Bool → List Bool)
  exact ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := machine.outputsFun }⟩

private def block (expand : Bool) (bit : Bool) : List Bool :=
  if expand then [false, bit, true] else [bit]

private def pushEncoded (read : Option Bool → Bool)
    (next : TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)) :
    TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool) :=
  .push true (fun _ => false) (.push true read (.push true (fun _ => true) next))

private abbrev blockMachine (expand : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop false (fun _ bit => bit) <|
      .branch Option.isSome
        (.pop false (fun _ bit => bit) <|
          .pop false (fun old _ => old) <|
            if expand then
              pushEncoded (fun _ => true) <|
                pushEncoded (fun bit => bit.getD false) <|
                  pushEncoded (fun _ => false) (.goto fun _ => ())
            else
              pushEncoded (fun bit => bit.getD false) (.goto fun _ => ()))
        .halt

private def blockCfg (expand : Bool) (label : Option Unit) (bit : Option Bool)
    (input output : List Bool) : (blockMachine expand).Cfg :=
  ⟨label, bit, fun stack => if stack then output else input⟩

private theorem blockCfg_ext (expand : Bool) {left right : (blockMachine expand).Cfg}
    (hLabel : left.l = right.l) (hState : left.var = right.var)
    (hStack : ∀ stack, left.stk stack = right.stk stack) : left = right := by
  cases left
  cases right
  cases hLabel
  cases hState
  congr 1
  exact funext hStack

private theorem blockStep (expand bit : Bool) (rest output : List Bool) (state : Option Bool) :
    (blockMachine expand).step (blockCfg expand (some ()) state (bitEncode (bit :: rest)) output) =
      some (blockCfg expand (some ()) (some bit) (bitEncode rest)
        (bitEncode (block expand bit) ++ output)) := by
  cases expand <;> apply congrArg some <;> apply blockCfg_ext <;>
    first | rfl | (intro stack; cases stack <;> rfl)

private theorem blockStop (expand : Bool) (output : List Bool) (state : Option Bool) :
    (blockMachine expand).step (blockCfg expand (some ()) state [] output) =
      some (blockCfg expand none none [] output) := by
  apply congrArg some
  apply blockCfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem bitEncode_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change true :: x :: false :: bitEncode (tail ++ ys) =
      (true :: x :: false :: bitEncode tail) ++ bitEncode ys
    rw [ih]
    rfl

private theorem blockRun (expand : Bool) (input output : List Bool) (state : Option Bool) :
    (flip bind (blockMachine expand).step)^[input.length + 1]
        (some (blockCfg expand (some ()) state (bitEncode input) output)) =
      some (blockCfg expand none none [] (bitEncode (input.reverse.flatMap (block expand)) ++ output)) := by
  induction input generalizing output state with
  | nil => exact blockStop expand output state
  | cons bit rest ih =>
    rw [List.length_cons, iterate_succ_apply]
    change (flip bind (blockMachine expand).step)^[rest.length + 1]
      ((blockMachine expand).step (blockCfg expand (some ()) state (bitEncode (bit :: rest)) output)) = _
    rw [blockStep, ih, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      bitEncode_append, List.append_assoc]

/-- Reversing input order and optionally expanding each bit takes one transition per input element. -/
private theorem isPolyTime_block (expand : Bool) :
    IsPolyTime (fun input : List Bool => input.reverse.flatMap (block expand)) := by
  refine ⟨{
    tm := blockMachine expand
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime (blockMachine expand) (List.map id (bitEncode input))
    (some (List.map id (bitEncode (input.reverse.flatMap (block expand))))) _
  simp only [List.map_id]
  refine ⟨⟨input.length + 1, ?_⟩, ?_⟩
  · have hInit : initList (blockMachine expand) (bitEncode input) =
        blockCfg expand (some ()) none (bitEncode input) [] := by
      unfold initList blockCfg
      congr 1
      funext stack
      cases stack <;> rfl
    have hHalt (output : List Bool) : haltList (blockMachine expand) output =
        blockCfg expand none none [] output := rfl
    change (flip bind (blockMachine expand).step)^[input.length + 1]
      (some (initList (blockMachine expand) (bitEncode input))) =
      some (haltList (blockMachine expand) (bitEncode (input.reverse.flatMap (block expand))))
    rw [hInit, hHalt]
    simpa only [List.append_nil] using blockRun expand input [] none
  · change input.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hSize (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
      induction xs with
      | nil => rfl
      | cons bit tail ih =>
        change (true :: bit :: false :: bitEncode tail).length = 3 * (bit :: tail).length
        simp only [List.length_cons, ih]
        omega
    rw [hSize]
    omega

/-- Reversing an ordinary bit list is polynomial-time under the canonical encoding. -/
theorem isPolyTime_reverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  have h (xs : List Bool) : xs.flatMap (block false) = xs := by
    induction xs with
    | nil => rfl
    | cons b rest ih => simp [block, ih]
  simpa only [h] using isPolyTime_block false

/-- Reframing a bit list as data, with reversed output order. -/
theorem isPolyTime_reverse_bitEncode :
    IsPolyTime (fun input : List Bool => (bitEncode input).reverse) := by
  have h (input : List Bool) : input.reverse.flatMap (block true) = (bitEncode input).reverse := by
    induction input with
    | nil => rfl
    | cons bit rest ih =>
      change (bit :: rest).reverse.flatMap (block true) =
        (true :: bit :: false :: bitEncode rest).reverse
      rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, ih]
      simp only [block, if_true, List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl
  simpa only [h] using isPolyTime_block true


end WitnessMachinePrimitives


/- Binary addressing in the lexicographic truth-table stream. -/

namespace StreamingAddresses

def index (addr : List Bool) : ℕ :=
  addr.foldl (fun j b => 2*j + cond b 1 0) 0

private theorem fold_index (addr : List Bool) (a : ℕ) :
    addr.foldl (fun j b => 2*j + cond b 1 0) a = 2^addr.length * a + index addr := by
  induction addr generalizing a with
  | nil => simp [index]
  | cons b addr ih =>
    simp only [List.foldl_cons, List.length_cons, index, Nat.mul_zero, Nat.zero_add]
    rw [ih, ih, pow_succ]
    ring

theorem index_cons (b : Bool) (addr : List Bool) :
    index (b::addr) = 2^addr.length * cond b 1 0 + index addr := by
  simpa only [index, List.foldl_cons, Nat.mul_zero, Nat.zero_add] using
    fold_index addr (cond b 1 0)

theorem address_bound (addr : List Bool) : index addr < 2^addr.length := by
  induction addr with
  | nil => decide
  | cons b addr ih =>
    cases b <;> simp [index_cons, pow_succ] <;> omega

theorem address_exists_unique (n i : ℕ) (hi : i < 2^n) :
    ∃! addr : List Bool, addr.length = n ∧ index addr = i := by
  induction n generalizing i with
  | zero =>
    have he : i = 0 := by simpa using hi
    subst i
    exact ⟨[], ⟨rfl, rfl⟩, fun _ h => List.length_eq_zero_iff.mp h.1⟩
  | succ n ih =>
    let bound := 2^n
    have htop : i < bound + bound := by simpa [bound, pow_succ, Nat.mul_two] using hi
    let b : Bool := decide (bound ≤ i)
    let j := i - bound * cond b 1 0
    have hj : j < bound := by
      by_cases high : bound ≤ i
      · simp [j,b,high]; omega
      · simp [j,b,high]; omega
    have hsum : i = bound * cond b 1 0 + j := by
      by_cases high : bound ≤ i
      · simp [j,b,high]
      · simp [j,b,high]
    obtain ⟨addr, ⟨hlen,hidx⟩, unique⟩ := ih _ hj
    refine ⟨b::addr, ⟨by simp [hlen], by rw [index_cons, hlen, hidx, ← hsum]⟩, ?_⟩
    intro other h
    cases other with
    | nil => simp at h
    | cons first tail =>
      have hlen' : tail.length = n := by simpa using h.1
      have hidx' := h.2
      rw [index_cons, hlen'] at hidx'
      have htail := address_bound tail
      rw [hlen'] at htail
      have hb : first = b := by
        cases first <;> simp [b, bound] at * <;> omega
      subst first
      apply congrArg (List.cons b)
      apply unique
      exact ⟨hlen', Nat.add_left_cancel (hidx'.trans hsum)⟩


/-- The address form of the merge query checks exactly the already-read positions.
    The lookup need only agree with its evaluator on the unique in-range addresses. -/
theorem earlier_disagreement_iff
    (n k : ℕ) (hk : k ≤ 2^n)
    (oldCode newCode : List Bool → Bool) (oldBit newBit : ℕ → Bool)
    (old_at : ∀ a : List Bool, a.length = n → oldBit (index a) = oldCode a)
    (new_at : ∀ a : List Bool, a.length = n → newBit (index a) = newCode a) :
    (∃ i < k, oldBit i ≠ newBit i) ↔
      ∃ a : List Bool, a.length = n ∧ index a < k ∧ oldCode a ≠ newCode a := by
  constructor
  · rintro ⟨i, hi, diff⟩
    obtain ⟨a, ⟨ha, index_a⟩, _⟩ := address_exists_unique n i (lt_of_lt_of_le hi hk)
    refine ⟨a, ha, index_a.symm ▸ hi, ?_⟩
    rw [← old_at a ha, ← new_at a ha, index_a]
    exact diff
  · rintro ⟨a, ha, before, diff⟩
    exact ⟨index a, before, by simpa only [old_at a ha, new_at a ha]⟩

end StreamingAddresses


/- A linear-time TM2 for the numeric value of a big-endian Boolean address. -/

namespace AddressMachine

open ComplexityTheory BitstringEncoding Turing Computability StateTransition Function

private def digit (n : ℕ) (b : Bool) : ℕ := 2 * n + cond b 1 0

private theorem encode_digit (n : ℕ) (b : Bool) :
    encodeNat (digit n b) =
      if (!(encodeNat n).isEmpty || b) then b :: encodeNat n else [] := by
  have hBit : digit n b = n.bit b := by cases b <;> simp [digit, Nat.bit]
  change encodeNum (Num.ofNat' (digit n b)) =
    if (!(encodeNum (Num.ofNat' n)).isEmpty || b) then b :: encodeNum (Num.ofNat' n) else []
  rw [hBit, Num.ofNat'_bit]
  cases h : Num.ofNat' n with
  | zero => cases b <;> rfl
  | pos p => cases p <;> cases b <;> rfl

private theorem encode_fold_bound (input : List Bool) (n : ℕ) :
    (encodeNat (input.foldl digit n)).length ≤ input.length + (encodeNat n).length := by
  induction input generalizing n with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih (digit n b)).trans ?_
    rw [encode_digit]
    split <;> simp <;> omega

/-- The binary encoding needs at most one bit per input address bit. -/
theorem index_encodedLength_le (input : List Bool) :
    (encodeNat (StreamingAddresses.index input)).length ≤ input.length := by
  change (encodeNat (input.foldl digit 0)).length ≤ input.length
  have hz : (encodeNat 0).length = 0 := rfl
  simpa only [hz, Nat.add_zero] using encode_fold_bound input 0

/-- An inclusive counter needs room for the endpoint `2^n`, which has `n + 1` bits. -/
theorem counter_encodedLength_le (n k : ℕ) (h : k ≤ 2 ^ n) :
    (encodeNat k).length ≤ n + 1 := by
  have hk : k < 2 ^ (n + 1) := by
    have hPositive : 0 < (2 : ℕ) ^ n := pow_pos (by decide) n
    rw [pow_succ]
    omega
  obtain ⟨addr, ⟨hLen, hIndex⟩, _⟩ := StreamingAddresses.address_exists_unique (n + 1) k hk
  rw [← hIndex, ← hLen]
  exact index_encodedLength_le addr

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool × Bool
  initialState := (none, false)
  m _ :=
    .pop false (fun old bit => (bit, old.2)) <|
      .branch (fun s => s.1.isSome)
        (.pop false (fun old bit => (bit, old.2)) <|
          .pop false (fun old _ => old) <|
            .peek true (fun old top => (old.1, top.isSome)) <|
              .branch (fun s => s.2 || s.1.getD false)
                (.push true (fun s => s.1.getD false) (.goto fun _ => ()))
                (.goto fun _ => ()))
        (.load (fun _ => (none, false)) .halt)

private def cfg (label : Option Unit) (state : Option Bool × Bool) (input output : List Bool) :
    machine.Cfg :=
  ⟨label, state, fun stack => if stack then output else input⟩

private theorem cfg_ext {left right : machine.Cfg}
    (hLabel : left.l = right.l) (hState : left.var = right.var)
    (hStack : ∀ stack, left.stk stack = right.stk stack) : left = right := by
  cases left
  cases right
  cases hLabel
  cases hState
  congr 1
  exact funext hStack

private abbrev nextState (b : Bool) (output : List Bool) : Option Bool × Bool :=
  (some b, output.head?.isSome)

private theorem stepDigit (n : ℕ) (b : Bool) (rest : List Bool) (old : Option Bool × Bool) :
    machine.step (cfg (some ()) old (bitEncode (b :: rest)) (encodeNat n)) =
      some (cfg (some ()) (nextState b (encodeNat n)) (bitEncode rest) (encodeNat (digit n b))) := by
  rw [encode_digit]
  generalize encodeNat n = output
  cases output <;> cases b <;> apply congrArg some <;> apply cfg_ext <;>
    first | rfl | (intro stack; cases stack <;> rfl)

private theorem stepStop (n : ℕ) (old : Option Bool × Bool) :
    machine.step (cfg (some ()) old [] (encodeNat n)) =
      some (cfg none machine.initialState [] (encodeNat n)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem run (input : List Bool) (n : ℕ) (state : Option Bool × Bool) :
    (flip bind machine.step)^[input.length + 1]
        (some (cfg (some ()) state (bitEncode input) (encodeNat n))) =
      some (cfg none machine.initialState [] (encodeNat (input.foldl digit n))) := by
  induction input generalizing n state with
  | nil => exact stepStop n state
  | cons bit rest ih =>
    rw [List.length_cons, iterate_succ_apply]
    change (flip bind machine.step)^[rest.length + 1]
      (machine.step (cfg (some ()) state (bitEncode (bit :: rest)) (encodeNat n))) = _
    rw [stepDigit]
    exact ih (digit n bit) _

/-- Canonical output is the ordinary little-endian numeral, with zero encoded by `[]`. -/
theorem isPolyTime_index : IsPolyTime StreamingAddresses.index := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime machine (List.map id (bitEncode input))
    (some (List.map id (encodeNat (input.foldl digit 0)))) _
  simp only [List.map_id]
  refine ⟨⟨input.length + 1, ?_⟩, ?_⟩
  · have hInit : initList machine (bitEncode input) =
        cfg (some ()) machine.initialState (bitEncode input) (encodeNat 0) := by
      apply cfg_ext
      · rfl
      · rfl
      · intro stack
        cases stack <;> rfl
    have hHalt (output : List Bool) : haltList machine output =
        cfg none machine.initialState [] output := rfl
    change (flip bind machine.step)^[input.length + 1]
      (some (initList machine (bitEncode input))) =
      some (haltList machine (encodeNat (input.foldl digit 0)))
    rw [hInit, hHalt]
    exact run input 0 machine.initialState
  · change input.length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hSize (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
      induction xs with
      | nil => rfl
      | cons bit tail ih =>
        change (true :: bit :: false :: bitEncode tail).length = 3 * (bit :: tail).length
        simp only [List.length_cons, ih]
        omega
    rw [hSize]
    omega


end AddressMachine


/- A linear-time transducer from canonical naturals to big-endian bit lists. -/

namespace CounterMachine

open ComplexityTheory BitstringEncoding Computability Turing StateTransition Function

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop false (fun _ bit => bit) <|
      .branch Option.isSome
        (.push true (fun _ => false) <|
          .push true (fun bit => bit.getD false) <|
            .push true (fun _ => true) (.goto fun _ => ()))
        .halt

private def cfg (label : Option Unit) (state : Option Bool) (input output : List Bool) :
    machine.Cfg :=
  ⟨label, state, fun stack => if stack then output else input⟩

private theorem cfg_ext {left right : machine.Cfg}
    (hLabel : left.l = right.l) (hState : left.var = right.var)
    (hStack : ∀ stack, left.stk stack = right.stk stack) : left = right := by
  cases left
  cases right
  cases hLabel
  cases hState
  congr 1
  exact funext hStack

private theorem step_bit (b : Bool) (rest output : List Bool) (state : Option Bool) :
    machine.step (cfg (some ()) state (b :: rest) output) =
      some (cfg (some ()) (some b) rest (true :: b :: false :: output)) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem step_stop (output : List Bool) (state : Option Bool) :
    machine.step (cfg (some ()) state [] output) = some (cfg none none [] output) := by
  apply congrArg some
  apply cfg_ext
  · rfl
  · rfl
  · intro stack
    cases stack <;> rfl

private theorem encode_snoc (xs : List Bool) (b : Bool) :
    bitEncode (xs ++ [b]) = bitEncode xs ++ [true, b, false] := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change true :: x :: false :: bitEncode (tail ++ [b]) =
      (true :: x :: false :: bitEncode tail) ++ [true, b, false]
    rw [ih]
    rfl

private theorem run (input output : List Bool) (state : Option Bool) :
    (flip bind machine.step)^[input.length + 1] (some (cfg (some ()) state input output)) =
      some (cfg none none [] (bitEncode input.reverse ++ output)) := by
  induction input generalizing output state with
  | nil => exact step_stop output state
  | cons b rest ih =>
    rw [List.length_cons, iterate_succ_apply]
    change (flip bind machine.step)^[rest.length + 1]
      (machine.step (cfg (some ()) state (b :: rest) output)) = _
    rw [step_bit, ih, List.reverse_cons, encode_snoc, List.append_assoc]
    rfl

/-- Convert a canonical natural to its minimal big-endian bit list. -/
theorem isPolyTime_reverse_bitEncode_nat :
    IsPolyTime (fun k : ℕ => (bitEncode k).reverse) := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime machine (List.map id (bitEncode input))
    (some (List.map id (bitEncode (bitEncode input).reverse))) _
  simp only [List.map_id]
  refine ⟨⟨(bitEncode input).length + 1, ?_⟩, ?_⟩
  · have hInit : initList machine (bitEncode input) =
        cfg (some ()) none (bitEncode input) [] := by
      apply cfg_ext
      · rfl
      · rfl
      · intro stack
        cases stack <;> rfl
    have hHalt (output : List Bool) : haltList machine output =
        cfg none none [] output := rfl
    change (flip bind machine.step)^[(bitEncode input).length + 1]
      (some (initList machine (bitEncode input))) =
      some (haltList machine (bitEncode (bitEncode input).reverse))
    rw [hInit, hHalt]
    simpa only [List.append_nil] using run (bitEncode input) [] none
  · change (bitEncode input).length + 1 ≤ (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, le_refl]

private theorem index_snoc (xs : List Bool) (b : Bool) :
    StreamingAddresses.index (xs ++ [b]) = 2 * StreamingAddresses.index xs + cond b 1 0 := by
  simp [StreamingAddresses.index, List.foldl_append]

private theorem index_pos (p : PosNum) :
    StreamingAddresses.index (encodePosNum p).reverse = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, List.reverse_cons, index_snoc, ih, cond_false, Nat.add_zero,
      PosNum.cast_bit0, two_mul]
  | bit1 p ih =>
    simp only [encodePosNum, List.reverse_cons, index_snoc, ih, cond_true, PosNum.cast_bit1,
      two_mul]

/-- The big-endian interpretation recovers the input counter exactly. -/
theorem index_reverse_bitEncode_nat (k : ℕ) :
    StreamingAddresses.index (bitEncode k).reverse = k := by
  change StreamingAddresses.index (encodeNum (k : Num)).reverse = k
  calc
    _ = ((k : Num) : ℕ) := by
      cases (k : Num) with
      | zero => rfl
      | pos p => exact index_pos p
    _ = k := Num.to_of_nat k

/-- Padding the minimal address with zeros preserves its index and fills its width. -/
theorem leftPad_reverse_bitEncode_nat (k width : ℕ) (h : (bitEncode k).length ≤ width) :
    let addr := List.replicate (width - (bitEncode k).length) false ++ (bitEncode k).reverse
    addr.length = width ∧ StreamingAddresses.index addr = k := by
  have hPad (n : ℕ) (xs : List Bool) :
      StreamingAddresses.index (List.replicate n false ++ xs) = StreamingAddresses.index xs := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, StreamingAddresses.index_cons, ih]
  dsimp only
  constructor
  · simp only [List.length_append, List.length_replicate, List.length_reverse]
    omega
  · rw [hPad, index_reverse_bitEncode_nat]

private abbrev tailMachine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := .pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) (.pop () (fun _ _ => ()) .halt))

private theorem tail_step (input : List Bool) :
    tailMachine.step (initList tailMachine (bitEncode input)) =
      some (haltList tailMachine (bitEncode input.tail)) := by
  cases input with
  | nil => rfl
  | cons b rest => rfl

/-- Drop a tagged bit from a canonically encoded list in one transition. -/
theorem isPolyTime_tail : IsPolyTime (List.tail : List Bool → List Bool) := by
  refine ⟨{
    tm := tailMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := ?_ }⟩
  intro input
  change TM2OutputsInTime tailMachine (List.map id (bitEncode input))
    (some (List.map id (bitEncode input.tail))) _
  simp only [List.map_id, Polynomial.eval_one]
  refine ⟨⟨1, tail_step input⟩, Nat.le_refl 1⟩


end CounterMachine


/- A total, polynomial-time codec for three raw bit-list fields. -/

namespace StreamingPayload

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib
open PnpBitLists PnpFrames WitnessMachinePrimitives

abbrev Payload := List Bool × List Bool × List Bool

def encode (q : Payload) : List Bool :=
  bitEncode q.1 ++ [false] ++ bitEncode q.2.1 ++ [false] ++ bitEncode q.2.2

def decode (q : List Bool) : Payload :=
  ((splitField q).1, (splitField (splitField q).2).1,
    (splitField (splitField (splitField q).2).2).1)

theorem decode_encode (a b c : List Bool) : decode (encode (a,b,c)) = (a,b,c) := by
  unfold decode encode
  dsimp only
  simp only [List.append_assoc, List.singleton_append]
  have first : splitField (bitEncode a ++ (false :: bitEncode b ++ false :: bitEncode c)) =
      (a, bitEncode b ++ false :: bitEncode c) := split_encoded a _
  rw [first]
  simp only [Prod.fst, Prod.snd]
  have second : splitField (bitEncode b ++ false :: bitEncode c) = (b, bitEncode c) :=
    split_encoded b _
  rw [second]
  simp only [Prod.fst, Prod.snd, split_encoded_end]

theorem bitEncode_length (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    rw [bitEncode_list_bool_cons]
    simp only [List.length_cons, ih]
    omega

theorem encode_length (a b c : List Bool) :
    (encode (a,b,c)).length = 3*a.length + 3*b.length + 3*c.length + 2 := by
  simp only [encode, List.length_append, List.length_cons, List.length_nil, bitEncode_length]
  omega

theorem isPolyTime_bitEncode : IsPolyTime (bitEncode : List Bool → List Bool) := by
  simpa only [List.reverse_reverse, Function.comp_apply] using
    (isPolyTime_comp' isPolyTime_reverse isPolyTime_reverse_bitEncode)

theorem isPolyTime_encode : IsPolyTime encode := by
  have a : IsPolyTime (fun q : Payload => bitEncode q.1) :=
    isPolyTime_comp' isPolyTime_bitEncode isPolyTime_fst
  have b : IsPolyTime (fun q : Payload => bitEncode q.2.1) :=
    isPolyTime_comp' isPolyTime_bitEncode (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have c : IsPolyTime (fun q : Payload => bitEncode q.2.2) :=
    isPolyTime_comp' isPolyTime_bitEncode (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have append {f g : Payload → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun q => f q ++ g q) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair hf hg)
  have marker : IsPolyTime (fun _ : Payload => [false]) := isPolyTime_const [false]
  have h := append (append (append (append a marker) b) marker) c
  change IsPolyTime (fun q : Payload => bitEncode q.1 ++ [false] ++
    bitEncode q.2.1 ++ [false] ++ bitEncode q.2.2)
  simpa only [encode, List.append_assoc] using h

theorem isPolyTime_decode : IsPolyTime decode := by
  have rest : IsPolyTime (fun q : List Bool => (splitField q).2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_splitField
  have second : IsPolyTime (fun q : List Bool => splitField (splitField q).2) :=
    isPolyTime_comp' isPolyTime_splitField rest
  have third : IsPolyTime (fun q : List Bool => splitField (splitField (splitField q).2).2) :=
    isPolyTime_comp' isPolyTime_splitField (isPolyTime_comp' isPolyTime_snd second)
  exact isPolyTime_pair (isPolyTime_comp' isPolyTime_fst isPolyTime_splitField)
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst second)
      (isPolyTime_comp' isPolyTime_fst third))

theorem isPolyTime_nonempty : IsPolyTime (fun l : List Bool => !l.isEmpty) := by
  have h := isPolyTime_comp' isPolyTime_natLt
    (isPolyTime_pair (isPolyTime_const (0 : ℕ)) BoundedWitness.time_length)
  convert h using 1
  funext l
  cases l <;> simp


end StreamingPayload


/- Polynomial-time numerical and Boolean wrappers for streaming witness search. -/

namespace StreamingNumbers

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib StreamingAddresses

theorem time_length : IsPolyTime (List.length : List Bool → ℕ) := BoundedWitness.time_length

theorem time_not : IsPolyTime Bool.not := BoundedWitness.isPolyTime_not

theorem time_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_const false)
  convert time using 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> rfl

theorem time_bool_eq : IsPolyTime (fun p : Bool × Bool => p.1 == p.2) := by
  have time := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_comp' time_not isPolyTime_snd)
  convert time using 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem time_nat_eq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have notLess : IsPolyTime (fun p : ℕ × ℕ => !decide (p.1 < p.2)) :=
    isPolyTime_comp' time_not isPolyTime_natLt
  have notGreater : IsPolyTime (fun p : ℕ × ℕ => !decide (p.2 < p.1)) :=
    isPolyTime_comp' (f := Prod.swap) (g := fun p : ℕ × ℕ => !decide (p.1 < p.2))
      notLess isPolyTime_swap
  have both := isPolyTime_comp' time_and (isPolyTime_pair notLess notGreater)
  convert both using 1
  funext p
  rcases p with ⟨a, b⟩
  rcases lt_trichotomy a b with left | equal | right
  · simp [left, left.ne]
  · subst b
    simp
  · simp [right, right.ne.symm]

end StreamingNumbers

/- Strict parsing of a `BitstringEncoding.delimit` field. -/

namespace R1CanonicalSplitMachine
open ComplexityTheory BitstringEncoding Turing StateTransition
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono)

/-- An empty first output means failure; true followed by a payload means success. -/
def split (raw : List Bool) : List Bool × List Bool :=
  match undelimit raw with
  | none => ([],[])
  | some (payload,rest) => (true :: payload,rest)

theorem split_delimit (payload rest : List Bool) :
    split (delimit payload ++ rest) = (true :: payload,rest) := by
  simp [split]

theorem split_success (raw payload rest : List Bool) :
    split raw = (true :: payload,rest) ↔ undelimit raw = some (payload,rest) := by
  cases h : undelimit raw with
  | none => simp [split,h]
  | some p => rcases p with ⟨a,b⟩; simp [split,h]

theorem split_failure (raw : List Bool) : split raw = ([],[]) ↔ undelimit raw = none := by
  cases h : undelimit raw with
  | none => simp [split,h]
  | some p => rcases p with ⟨a,b⟩; simp [split,h]

private abbrev State := Option Bool
private abbrev Mark := Fin 3
private abbrev Tape := Fin 2
private abbrev Cmd := TM2.Stmt (fun _ : Tape => Bool) Mark State
private def error : Cmd := .load (fun _ => none) <| .goto (fun _ => 2)
private def separator : Cmd :=
  .push 0 (fun _ => false) <| .load (fun _ => none) <| .goto (fun _ => 1)
private def program (label : Mark) : Cmd :=
  if label = 0 then
    .pop 0 (fun _ v => v) <| .branch Option.isSome
      (.pop 0 (fun _ v => v) <| .pop 0 (fun old _ => old) <|
       .branch (· == some true)
         (.pop 0 (fun _ v => v) <| .branch Option.isSome
           (.pop 0 (fun _ v => v) <| .pop 0 (fun old _ => old) <|
            .push 1 (·.getD false) <| .load (fun _ => none) <| .goto (fun _ => 0))
           error)
         separator)
      error
  else if label = 1 then
    .pop 1 (fun _ v => v) <| .branch Option.isSome
      (.push 0 (fun _ => false) <| .push 0 (fun _ => true) <|
       .push 0 (·.getD false) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .load (fun _ => none) <| .goto (fun _ => 1))
      (.push 0 (fun _ => false) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .push 0 (fun _ => true) <| .push 0 (fun _ => true) <|
       .load (fun _ => none) .halt)
  else
    .pop 1 (fun _ v => v) <| .branch Option.isSome
      (.load (fun _ => none) <| .goto (fun _ => 2))
      (.push 0 (fun _ => false) <| .load (fun _ => none) .halt)

private abbrev machine : FinTM2 where
  K := Tape
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Mark
  main := 0
  σ := State
  initialState := none
  m := program

private def stackLists (input buffer : List Bool) : Tape → List Bool :=
  fun k => if k = 0 then input else buffer
private theorem update_zero (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 0 next = stackLists next buffer := by
  funext k; fin_cases k <;> rfl
private theorem update_one (input buffer next : List Bool) :
    Function.update (stackLists input buffer) 1 next = stackLists input next := by
  funext k; fin_cases k <;> rfl
private def cfg (label : Option Mark) (input buffer : List Bool) : machine.Cfg :=
  ⟨label, none, stackLists input buffer⟩
private theorem encode_cons (b : Bool) (xs : List Bool) :
    bitEncode (b::xs) = true :: b :: false :: bitEncode xs := rfl

private theorem step_next (b : Bool) (rest buffer : List Bool) :
    machine.step (cfg (some 0) (bitEncode (true :: b :: rest)) buffer) =
      some (cfg (some 0) (bitEncode rest) (b :: buffer)) := by
  change some (TM2.stepAux (program 0) none (stackLists _ _)) = _
  cases b <;> simp [encode_cons, program, error, separator, TM2.stepAux,
    stackLists, update_zero, update_one, cfg]
  all_goals rfl
private theorem step_empty (buffer : List Bool) :
    machine.step (cfg (some 0) [] buffer) = some (cfg (some 2) [] buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists [] buffer)) = _
  simp [program, error, TM2.stepAux, stackLists, update_zero, cfg]; rfl
private theorem step_short (buffer : List Bool) :
    machine.step (cfg (some 0) (bitEncode [true]) buffer) = some (cfg (some 2) [] buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists (bitEncode [true]) buffer)) = _
  simp [encode_cons, program, error, TM2.stepAux, stackLists, update_zero, cfg]; rfl
private theorem step_separator (rest buffer : List Bool) :
    machine.step (cfg (some 0) (bitEncode (false::rest)) buffer) =
      some (cfg (some 1) (false :: bitEncode rest) buffer) := by
  change some (TM2.stepAux (program 0) none (stackLists _ _)) = _
  simp [encode_cons, program, separator, TM2.stepAux, stackLists, update_zero, cfg]; rfl

private theorem step_emit (b : Bool) (output buffer : List Bool) :
    machine.step (cfg (some 1) output (b::buffer)) =
      some (cfg (some 1) (true::true::true::b::true::false::output) buffer) := by
  change some (TM2.stepAux (program 1) none (stackLists _ _)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_zero, update_one, cfg]
  all_goals rfl
private theorem step_success (output : List Bool) :
    machine.step (cfg (some 1) output []) =
      some (cfg none (true::true::true::true::true::false::output) []) := by
  change some (TM2.stepAux (program 1) none (stackLists _ _)) = _
  simp [program, TM2.stepAux, stackLists, update_zero, update_one, cfg]; rfl
private theorem step_discard (b : Bool) (buffer : List Bool) :
    machine.step (cfg (some 2) [] (b::buffer)) = some (cfg (some 2) [] buffer) := by
  change some (TM2.stepAux (program 2) none (stackLists _ _)) = _
  cases b <;> simp [program, TM2.stepAux, stackLists, update_one, cfg]
  all_goals rfl
private theorem step_failure : machine.step (cfg (some 2) [] []) = some (cfg none [false] []) := by
  change some (TM2.stepAux (program 2) none (stackLists _ _)) = _
  simp [program, TM2.stepAux, stackLists, update_zero, update_one, cfg]; rfl

private theorem run_discard (buffer : List Bool) :
    ∃ t ≤ buffer.length+1, (flip bind machine.step)^[t]
      (some (cfg (some 2) [] buffer)) = some (cfg none [false] []) := by
  induction buffer with
  | nil => exact rIn_single step_failure
  | cons b buffer ih =>
    exact rIn_mono (rIn_trans (rIn_single (step_discard b buffer)) ih) (by simp; omega)

private theorem run_emit (buffer suffix out : List Bool) :
    ∃ t ≤ buffer.length+1, (flip bind machine.step)^[t]
      (some (cfg (some 1) (delimit (bitEncode out) ++ suffix) buffer)) =
      some (cfg none (delimit (bitEncode (true :: (buffer.reverse ++ out))) ++ suffix) []) := by
  induction buffer generalizing out with
  | nil =>
    have h := step_success (delimit (bitEncode out) ++ suffix)
    change machine.step (cfg (some 1) (delimit (bitEncode out) ++ suffix) []) =
      some (cfg none (delimit (bitEncode (true::out)) ++ suffix) []) at h
    simpa using rIn_single h
  | cons b buffer ih =>
    have h := step_emit b (delimit (bitEncode out) ++ suffix) buffer
    change machine.step (cfg (some 1) (delimit (bitEncode out) ++ suffix) (b::buffer)) =
      some (cfg (some 1) (delimit (bitEncode (b::out)) ++ suffix) buffer) at h
    have run := rIn_trans (rIn_single h) (ih (b::out))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact rIn_mono run (by simp; omega)

private theorem run_from (raw buffer : List Bool) :
    ∃ t ≤ raw.length+buffer.length+3, (flip bind machine.step)^[t]
      (some (cfg (some 0) (bitEncode raw) buffer)) =
      some (cfg none (match undelimit raw with
        | none => [false]
        | some (payload,rest) => delimit (bitEncode (true::(buffer.reverse ++ payload))) ++ bitEncode rest) []) := by
  match raw with
  | [] =>
    have run := rIn_trans (rIn_single (step_empty buffer)) (run_discard buffer)
    have h := rIn_mono run (show 1+(buffer.length+1) ≤ buffer.length+3 by omega)
    simpa [undelimit, bitEncode, BitstringEncoding.toEncoding] using h
  | false :: rest =>
    have run := rIn_trans (rIn_single (step_separator rest buffer))
      (run_emit buffer (bitEncode rest) [])
    have h := rIn_mono run (show 1+(buffer.length+1) ≤ (false::rest).length+buffer.length+3 by simp; omega)
    simp only [undelimit, List.append_nil, List.length_cons]
    simpa using h
  | [true] =>
    have run := rIn_trans (rIn_single (step_short buffer)) (run_discard buffer)
    simp only [undelimit, List.length_cons, List.length_nil]
    exact rIn_mono run (by omega)
  | true :: b :: rest =>
    have run := rIn_trans (rIn_single (step_next b rest buffer)) (run_from rest (b::buffer))
    cases hu : undelimit rest with
    | none =>
      simp only [undelimit, hu, Option.map_none, List.length_cons] at *
      exact rIn_mono run (by omega)
    | some p =>
      rcases p with ⟨payload,suffix⟩
      simp only [undelimit, hu, Option.map_some, List.length_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] at *
      exact rIn_mono run (by omega)
termination_by raw.length

/-- Strict delimiter splitting is linear-time in the canonical encoding of
the raw Boolean input. -/
theorem isPolyTime_split : IsPolyTime split := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X+3
            outputsFun := fun raw => ?_ }⟩
  exact Classical.choice (by
    have h := run_from raw []
    obtain ⟨t, ht, run⟩ := h
    refine ⟨⟨⟨t, ?_⟩, ?_⟩⟩
    · have hi (l : List Bool) : initList machine l = cfg (some 0) l [] := by
        simp only [initList, cfg, machine]; rfl
      have ho (l : List Bool) : haltList machine l = cfg none l [] := by
        simp only [haltList, cfg, machine]; rfl
      change (flip bind machine.step)^[t] (some (initList machine (List.map id (bitEncode raw)))) =
        some (haltList machine (List.map id (bitEncode (split raw))))
      rw [List.map_id, List.map_id, hi, ho]
      cases hu : undelimit raw with
      | none => simpa [split, hu, bitEncode, BitstringEncoding.toEncoding, delimit] using run
      | some p =>
        rcases p with ⟨payload,rest⟩
        simpa [split, hu, bitEncode, BitstringEncoding.toEncoding] using run
    · change t ≤ (Polynomial.X+3 : Polynomial ℕ).eval (bitEncode raw).length
      have size : ∀ xs : List Bool, xs.length ≤ (bitEncode xs).length := by
        intro xs
        induction xs with
        | nil => simp [bitEncode, BitstringEncoding.toEncoding]
        | cons b xs ih => simp only [encode_cons, List.length_cons]; omega
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
      simp only [List.length_nil, Nat.add_zero] at ht
      have hsize := size raw
      omega)


end R1CanonicalSplitMachine

/- Linear-time bridges between canonical typed inputs and raw Boolean frames. -/

namespace OMA.R1RawEncodingMachine

open Turing BitstringEncoding ComplexityTheory Function
open OMA.PolyTimeLib

private abbrev Stack := Fin 3
private abbrev Label := Bool
private abbrev Register := Option Bool
private abbrev Command := TM2.Stmt (fun _ : Stack => Bool) Label Register

def repr (framed : Bool) (bits : List Bool) : List Bool := if framed then bitEncode bits else bits

private def collect : Command :=
  .push 1 (·.getD false) (.load (fun _ => none) (.goto (fun _ => false)))

private def emit (framed : Bool) : Command :=
  let jump : Command := .load (fun _ => none) (.goto (fun _ => true))
  if framed then
    .push 2 (fun _ => false) (.push 2 (·.getD false) (.push 2 (fun _ => true) jump))
  else .push 2 (·.getD false) jump

private def program (framedInput phase : Bool) : Command :=
  if phase then
    .pop 1 (fun _ b => b) (.branch Option.isSome (emit (!framedInput)) (.load (fun _ => none) .halt))
  else
    .pop 0 (fun _ b => b) (.branch Option.isSome
      (if framedInput then .pop 0 (fun _ b => b) (.pop 0 (fun v _ => v) collect) else collect)
      (.load (fun _ => none) (.goto (fun _ => true))))

private abbrev machine (framed : Bool) : FinTM2 where
  K := Stack
  k₀ := 0
  k₁ := 2
  Γ := fun _ => Bool
  Λ := Label
  main := false
  σ := Register
  initialState := none
  m := program framed

private def stackData (input scratch output : List Bool) : Stack → List Bool :=
  fun k => if k = 0 then input else if k = 1 then scratch else output

private theorem upd0 (a b c x : List Bool) :
    Function.update (stackData a b c) 0 x = stackData x b c := by
  funext k
  fin_cases k <;> rfl

private theorem upd1 (a b c x : List Bool) :
    Function.update (stackData a b c) 1 x = stackData a x c := by
  funext k
  fin_cases k <;> rfl

private theorem upd2 (a b c x : List Bool) :
    Function.update (stackData a b c) 2 x = stackData a b x := by
  funext k
  fin_cases k <;> rfl

private def cfg (framed : Bool) (phase : Option Label) (input scratch output : List Bool) :
    (machine framed).Cfg := ⟨phase, none, stackData input scratch output⟩

private theorem step_read (framed b : Bool) (xs scratch output : List Bool) :
    (machine framed).step (cfg framed (some false) (repr framed (b::xs)) scratch output) =
      some (cfg framed (some false) (repr framed xs) (b::scratch) output) := by
  change some (TM2.stepAux (program framed false) none (stackData _ _ _)) = _
  cases framed <;> cases b <;>
    simp [program, cfg, repr, collect, stackData, upd0, upd1] <;> rfl

private theorem step_read_end (framed : Bool) (scratch output : List Bool) :
    (machine framed).step (cfg framed (some false) [] scratch output) =
      some (cfg framed (some true) [] scratch output) := by
  change some (TM2.stepAux (program framed false) none (stackData _ _ _)) = _
  cases framed <;> simp [program, cfg, stackData, upd0] <;> rfl

private theorem step_write (framed b : Bool) (xs output : List Bool) :
    (machine framed).step (cfg framed (some true) [] (b::xs) output) =
      some (cfg framed (some true) [] xs (repr (!framed) [b] ++ output)) := by
  change some (TM2.stepAux (program framed true) none (stackData _ _ _)) = _
  cases framed <;> cases b <;>
    simp [program, cfg, repr, emit, stackData, upd1, upd2] <;> rfl

private theorem step_write_end (framed : Bool) (output : List Bool) :
    (machine framed).step (cfg framed (some true) [] [] output) =
      some (cfg framed none [] [] output) := by
  change some (TM2.stepAux (program framed true) none (stackData _ _ _)) = _
  cases framed <;> simp [program, cfg, stackData, upd1] <;> rfl

private theorem repr_nil (framed : Bool) : repr framed [] = [] := by cases framed <;> rfl

private theorem repr_append (b : Bool) (xs ys : List Bool) :
    repr b (xs++ys) = repr b xs ++ repr b ys := by
  cases b
  · rfl
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
      change true :: x :: false :: bitEncode (xs++ys) =
        (true :: x :: false :: bitEncode xs) ++ bitEncode ys
      exact congrArg (fun bits => true :: x :: false :: bits) ih

private theorem read_run (framed : Bool) (xs scratch output : List Bool) :
    (flip bind (machine framed).step)^[xs.length+1]
       (some (cfg framed (some false) (repr framed xs) scratch output)) =
      some (cfg framed (some true) [] (xs.reverse++scratch) output) := by
  induction xs generalizing scratch with
  | nil =>
    simp only [repr_nil, List.length_nil, Nat.zero_add, Function.iterate_one, List.reverse_nil,
      List.nil_append]
    exact step_read_end framed scratch output
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind (machine framed).step)^[xs.length+1]
      ((machine framed).step (cfg framed (some false) (repr framed (b::xs)) scratch output)) = _
    rw [step_read, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem write_run (framed : Bool) (xs output : List Bool) :
    (flip bind (machine framed).step)^[xs.length+1]
       (some (cfg framed (some true) [] xs output)) =
      some (cfg framed none [] [] (repr (!framed) xs.reverse ++ output)) := by
  induction xs generalizing output with
  | nil =>
    simp only [repr_nil, List.length_nil, Nat.zero_add, Function.iterate_one, List.reverse_nil,
      List.nil_append]
    exact step_write_end framed output
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind (machine framed).step)^[xs.length+1]
      ((machine framed).step (cfg framed (some true) [] (b::xs) output)) = _
    rw [step_write, ih, List.reverse_cons, repr_append, List.append_assoc]

private theorem repr_length (framed : Bool) (xs : List Bool) : xs.length ≤ (repr framed xs).length := by
  cases framed
  · rfl
  · induction xs with
    | nil => decide
    | cons b xs ih =>
      change (b::xs).length ≤ (true::b::false::bitEncode xs).length
      change xs.length ≤ (bitEncode xs).length at ih
      simp only [List.length_cons] at *
      omega

noncomputable def reframe (framed : Bool) : TM2ComputableInPolyTime (repr framed) (repr (!framed)) (id : List Bool → List Bool) where
  tm := machine framed
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2*Polynomial.X+2
  outputsFun := fun xs => by
    have hi : initList (machine framed) (repr framed xs) = cfg framed (some false) (repr framed xs) [] [] := by
      simp only [initList, cfg, machine]
      congr 1
      funext k
      fin_cases k <;> rfl
    have ho : haltList (machine framed) (repr (!framed) xs) = cfg framed none [] [] (repr (!framed) xs) := by
      simp only [haltList, cfg, machine]
      congr 1
      funext k
      fin_cases k <;> rfl
    change TM2OutputsInTime (machine framed) (List.map id (repr framed xs))
      (some (List.map id (repr (!framed) xs))) _
    simp only [List.map_id]
    refine ⟨⟨(xs.length+1)+(xs.length+1), ?_⟩, ?_⟩
    · change (flip bind (machine framed).step)^[(xs.length+1)+(xs.length+1)]
        (some (initList (machine framed) (repr framed xs))) =
        some (haltList (machine framed) (repr (!framed) xs))
      rw [hi, ho, Function.iterate_add_apply, read_run, List.append_nil]
      simpa only [List.length_reverse, List.reverse_reverse, List.append_nil] using
        write_run framed xs.reverse []
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      have length := repr_length framed xs
      omega

theorem isPolyTime_encode (α : Type) [BitstringEncoding α] :
    IsPolyTime (bitEncode : α → List Bool) := by
  let wrap := reframe false
  refine ⟨{
    tm := wrap.tm
    inputAlphabet := wrap.inputAlphabet
    outputAlphabet := wrap.outputAlphabet
    time := wrap.time
    outputsFun := ?_ }⟩
  intro a
  exact wrap.outputsFun (bitEncode a)

/-- A transform on canonical bytes can be lifted to the corresponding typed function. -/
theorem typed_of_raw {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) (transform : List Bool → List Bool) (timed : IsPolyTime transform)
    (correct : ∀ a, transform (bitEncode a) = bitEncode (f a)) : IsPolyTime f := by
  obtain ⟨wrap⟩ := isPolyTime_encode α
  obtain ⟨compute⟩ := timed
  obtain ⟨comp⟩ := tm2_comp wrap compute
  obtain ⟨raw⟩ := tm2_comp comp (reframe true)
  refine ⟨{
    tm := raw.tm
    inputAlphabet := raw.inputAlphabet
    outputAlphabet := raw.outputAlphabet
    time := raw.time
    outputsFun := ?_ }⟩
  intro a
  change TM2OutputsInTime raw.tm (List.map raw.inputAlphabet.invFun (bitEncode a))
    (some (List.map raw.outputAlphabet.invFun (bitEncode (f a))))
    (raw.time.eval (bitEncode a).length)
  have h := raw.outputsFun a
  change TM2OutputsInTime raw.tm (List.map raw.inputAlphabet.invFun (bitEncode a))
    (some (List.map raw.outputAlphabet.invFun (transform (bitEncode a))))
    (raw.time.eval (bitEncode a).length) at h
  rwa [correct a] at h

private structure Raw where
  bits : List Bool

private instance : BitstringEncoding Raw where
  encode := Raw.bits
  decode := fun bits => some ⟨bits⟩
  decode_encode x := by cases x; rfl

private theorem pack_raw : IsPolyTime (Raw.mk : List Bool → Raw) := by
  let machine := reframe true
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := fun bits => ?_ }⟩
  exact machine.outputsFun bits

theorem isPolyTime_delimit : IsPolyTime delimit := by
  have pair : IsPolyTime (fun payload : Raw => (payload, ([] : List Bool))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const [])
  have h := isPolyTime_comp' (isPolyTime_encode (Raw × List Bool))
    (isPolyTime_comp' pair pack_raw)
  convert h using 1
  funext bits
  change delimit bits = delimit bits ++ []
  exact (List.append_nil _).symm

end OMA.R1RawEncodingMachine

/- A finite-state TM2 loop with a polynomial bound on every intermediate encoding.
The machine and its simulation lemmas come from the Apache-2.0 Left to Solve
proofs for ComplexityTheory.P_eq_BPP.R1.H2.
-/

namespace OMA.R1BoundedIteration

open ComplexityTheory BitstringEncoding Turing Function
open OMA.PolyTimeLib
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (rIn_single rIn_trans rIn_mono eval_mono)

theorem isPolyTime_iterate_bounded {α : Type} [BitstringEncoding α] (s : α → α) (hs : IsPolyTime s)
    (bound : Polynomial ℕ) (sizes : ∀ p : α × List Bool, ∀ i ≤ p.2.length,
      (bitEncode (s^[i] p.1)).length ≤ bound.eval (bitEncode p).length) :
    IsPolyTime (fun p : α × List Bool => s^[p.2.length] p.1) := by
  classical
  obtain ⟨H⟩ := hs
  let M := H.tm
  let ei : Bool → M.Γ M.k₀ := H.inputAlphabet.symm
  let eo : M.Γ M.k₁ → Bool := H.outputAlphabet
  let N := itTM M ei eo
  have hrunM : ∀ a : α, TM2OutputsInTime M (List.map H.inputAlphabet.invFun (bitEncode a))
      (some (List.map H.outputAlphabet.invFun (bitEncode (s a))))
      (H.time.eval (bitEncode a).length) := fun a => H.outputsFun a
  -- the main loop
  have loop : ∀ (u : List Bool) (a : α) (Lb : ℕ) (o : Option Bool),
      (∀ i ≤ u.length, (bitEncode (s^[i] a)).length ≤ Lb) →
      ∃ n ≤ u.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2),
        (flip bind N.step)^[n] (some (cfgI M 1 o (bitEncode u) (bitEncode a).reverse [] fun _ => [])) =
        some (haltList N (bitEncode (s^[u.length] a))) := by
    intro u
    induction u with
    | nil =>
      intro a Lb o hL
      have size := hL 0 (by simp)
      have h1 := rIn_single (it1_nil M ei eo o (bitEncode a).reverse (fun _ => []))
      have h2 := finish_runI M ei eo (fun _ => []) (bitEncode a).reverse none []
      obtain ⟨n, hn, he⟩ := rIn_trans h1 h2
      refine ⟨n, ?_, he.trans ?_⟩
      · simp only [List.length_nil, Nat.zero_mul, Nat.zero_add,
          List.length_reverse, Function.iterate_zero_apply] at hn size ⊢
        omega
      · refine Eq.trans ?_ (congrArg some (haltList_it M ei eo (bitEncode a)))
        congr 3
        simp
    | cons b u ih =>
      intro a Lb o hL
      have hsa : ∀ i ≤ u.length, (bitEncode (s^[i] (s a))).length ≤ Lb := by
        intro i hi
        simpa only [Function.iterate_succ_apply] using hL (i+1) (by simpa using hi)
      have ha' : (bitEncode a).length ≤ Lb := by
        simpa only [Function.iterate_zero_apply] using hL 0 (Nat.zero_le _)
      have hsa' : (bitEncode (s a)).length ≤ Lb := by
        simpa only [Function.iterate_zero_apply] using hsa 0 (Nat.zero_le _)
      have h1 := rIn_single (it1_tick M ei eo o b (bitEncode u) (bitEncode a).reverse
        (fun _ => []))
      have h2 := load_runI M ei eo (bitEncode u) (bitEncode a).reverse (fun _ => []) (some false)
      have hmid : Function.update (fun _ => []) M.k₀
          (((bitEncode a).reverse.map ei).reverse ++ ([] : List (M.Γ M.k₀))) =
            Function.update (fun _ => []) M.k₀ (List.map H.inputAlphabet.invFun (bitEncode a)) := by
        congr 1; simp [ei, List.map_reverse]
      rw [hmid, initList_eq_update] at h2
      have h3 : ∃ n ≤ H.time.eval (bitEncode a).length,
          (flip bind N.step)^[n] (some (liftCfgI M (bitEncode u)
            (initList M (List.map H.inputAlphabet.invFun (bitEncode a))))) =
          some (cfgI M 3 none (bitEncode u) [] []
            (haltList M (List.map H.outputAlphabet.invFun (bitEncode (s a)))).stk) := by
        obtain ⟨⟨nM, hnM⟩, hleM⟩ := hrunM a
        exact ⟨nM, hleM, run_liftI M ei eo _ nM _ _ hnM⟩
      have h4 := unload_runI M ei eo (bitEncode u)
        (List.map H.outputAlphabet.invFun (bitEncode (s a))) none _ [] (haltList_stk_k₁ _ _)
      rw [haltList_update_k₁] at h4
      have hout : ((List.map H.outputAlphabet.invFun (bitEncode (s a))).map eo).reverse ++ [] =
          (bitEncode (s a)).reverse := by
        simp [eo, List.map_map]
      rw [hout] at h4
      have h5 := ih (s a) Lb none hsa
      rw [← Function.iterate_succ_apply] at h5
      have hall := rIn_trans (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) h5
      refine rIn_mono hall ?_
      have hTa : H.time.eval (bitEncode a).length ≤ H.time.eval Lb := eval_mono _ (by omega)
      have e1 : (bitEncode a).reverse.length = (bitEncode a).length := List.length_reverse
      have e2 : (List.map H.outputAlphabet.invFun (bitEncode (s a))).length =
          (bitEncode (s a)).length := List.length_map _
      have e4 : (u.length + 1) * (2 * Lb + 3 + H.time.eval Lb) =
          u.length * (2 * Lb + 3 + H.time.eval Lb) + (2 * Lb + 3 + H.time.eval Lb) := Nat.succ_mul _ _
      rw [List.length_cons, e4]
      omega
  refine ⟨⟨⟨N, Equiv.refl Bool, Equiv.refl Bool⟩, ?_, fun p => ?_⟩⟩
  · exact Polynomial.X + 1 + Polynomial.X * (2 * bound + 3 +
      H.time.comp bound) +
      bound + 2
  · set A := bitEncode p.1 with hA
    set U := bitEncode p.2 with hU
    have henc : (BitstringEncoding.toEncoding (α := α × List Bool)).encode p = delimit A ++ U := rfl
    have hin : List.map ((Equiv.refl Bool : N.Γ N.k₀ ≃ Bool).invFun)
        ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p) = delimit A ++ U := by
      rw [henc]; exact List.map_id _
    have hUlen : p.2.length ≤ U.length := by
      rw [hU]
      clear hU hin henc
      induction p.2 with
      | nil => simp
      | cons b u ih => rw [bitEncode_list_bool_cons]; simp only [List.length_cons]; omega
    set n := ((BitstringEncoding.toEncoding (α := α × List Bool)).encode p).length with hn
    have hn' : n = 2 * A.length + 1 + U.length := by rw [hn, henc]; simp [length_delimit]
    set Lb := bound.eval n with hLb
    have hL : ∀ i ≤ p.2.length, (bitEncode (s^[i] p.1)).length ≤ Lb := sizes p
    have h1 := parse_runI M ei eo (fun _ => []) U A [] none
    have h2 := loop p.2 p.1 Lb (some false) hL
    simp only [List.append_nil] at h1
    have hall := rIn_trans h1 h2
    rw [← initList_it] at hall
    have hb : A.length + 1 + (p.2.length * (2 * Lb + 3 + H.time.eval Lb) + (Lb + 2)) ≤
        (Polynomial.X + 1 + Polynomial.X * (2 * bound + 3 +
          H.time.comp bound) +
          bound + 2).eval n := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
      rw [← hLb]
      have hk : p.2.length * (2 * Lb + 3 + H.time.eval Lb) ≤ n * (2 * Lb + 3 + H.time.eval Lb) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have key : ∀ l : List Bool, l = delimit A ++ U →
        TM2OutputsInTime N l (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := α)).encode (s^[p.2.length] p.1))))
          ((Polynomial.X + 1 + Polynomial.X * (2 * bound + 3 +
            H.time.comp bound) +
            bound + 2).eval n) := by
      rintro l rfl
      exact Classical.choice (by
        obtain ⟨m, hle, he⟩ := rIn_mono hall hb
        refine ⟨⟨⟨m, he.trans ?_⟩, hle⟩⟩
        rw [Option.map_some]
        congr 2
        exact (List.map_id _).symm)
    exact key _ hin

end OMA.R1BoundedIteration

/- TM2 operations on lists of arbitrary canonically encoded elements. -/

namespace OMA.R1TypedLists

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1RawEncodingMachine OMA.R1BoundedIteration
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (eval_mono)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

theorem code_cons (a : α) (xs : List α) :
    bitEncode (a::xs) = delimit (bitEncode a) ++ bitEncode xs := rfl

theorem code_nil : bitEncode ([] : List α) = [] := rfl

theorem code_append (xs ys : List α) : bitEncode (xs++ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, code_cons, ih, List.append_assoc]

theorem length_le_code (xs : List α) : xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [code_cons, List.length_cons, List.length_append, length_delimit]; omega

theorem isPolyTime_cons : IsPolyTime (fun p : α × List α => p.1 :: p.2) := by
  exact typed_of_raw _ id isPolyTime_id (by rintro ⟨a,xs⟩; rfl)

private theorem time_append_bits {D : Type} [BitstringEncoding D] {f g : D → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun z => f z ++ g z) :=
  isPolyTime_comp' PnpBitLists.isPolyTime_append (isPolyTime_pair hf hg)

theorem isPolyTime_append : IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  let split := R1CanonicalSplitMachine.split
  let transform := fun raw => (split raw).1.tail ++ (split raw).2
  have all := R1CanonicalSplitMachine.isPolyTime_split
  have tagged := isPolyTime_comp' isPolyTime_fst all
  have a := isPolyTime_comp' CounterMachine.isPolyTime_tail tagged
  have b := isPolyTime_comp' isPolyTime_snd all
  have timed : IsPolyTime transform := time_append_bits a b
  apply typed_of_raw _ transform timed
  rintro ⟨xs,ys⟩
  change ((split (delimit (bitEncode xs) ++ bitEncode ys)).1.tail ++
    (split (delimit (bitEncode xs) ++ bitEncode ys)).2) = bitEncode (xs++ys)
  rw [show split (delimit (bitEncode xs) ++ bitEncode ys) = (true::bitEncode xs,bitEncode ys)
    from R1CanonicalSplitMachine.split_delimit _ _, code_append]
  rfl

def headTail (default : α) : List α → α × List α
  | [] => (default,[])
  | a::xs => (a,xs)

theorem isPolyTime_headTail (default : α) : IsPolyTime (headTail default) := by
  let split := R1CanonicalSplitMachine.split
  let transform := fun raw =>
    if !(split raw).1.isEmpty then delimit (split raw).1.tail ++ (split raw).2
    else bitEncode (default, ([] : List α))
  have h := R1CanonicalSplitMachine.isPolyTime_split
  have a := isPolyTime_comp' isPolyTime_fst h
  have tail := isPolyTime_comp' CounterMachine.isPolyTime_tail a
  have delim := isPolyTime_comp' isPolyTime_delimit tail
  have rest := isPolyTime_comp' isPolyTime_snd h
  have tag := isPolyTime_comp' (f := fun raw => (split raw).1) StreamingPayload.isPolyTime_nonempty a
  have yes := time_append_bits delim rest
  have valid : IsPolyTime transform := isPolyTime_ite tag yes (isPolyTime_const _)
  apply typed_of_raw _ transform valid
  intro xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [code_cons]
    simp [transform, split, R1CanonicalSplitMachine.split_delimit, headTail]
    rfl

theorem isPolyTime_nonempty : IsPolyTime (fun xs : List α => !xs.isEmpty) := by
  have h := isPolyTime_comp' StreamingPayload.isPolyTime_nonempty (isPolyTime_encode (List α))
  convert h using 1
  funext xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [code_cons]
    cases bitEncode x <;> rfl

def foldStep (f : β × α → β) (p : β × List α) : β × List α :=
  match p.2 with
  | [] => p
  | a::xs => (f (p.1,a),xs)

private theorem time_foldStep (f : β × α → β) (hf : IsPolyTime f) (default : α) :
    IsPolyTime (foldStep f) := by
  have hd : IsPolyTime (fun p : β × List α => headTail default p.2) :=
    isPolyTime_comp' (isPolyTime_headTail default) isPolyTime_snd
  have a := isPolyTime_comp' isPolyTime_fst hd
  have xs := isPolyTime_comp' isPolyTime_snd hd
  have step := isPolyTime_comp' hf (isPolyTime_pair isPolyTime_fst a)
  have tag := isPolyTime_comp' (f := fun p : β × List α => p.2) isPolyTime_nonempty isPolyTime_snd
  have timed := isPolyTime_ite tag (isPolyTime_pair step xs) isPolyTime_id
  convert timed using 1
  funext p
  rcases p with ⟨b,xs⟩
  cases xs <;> rfl

theorem foldStep_iterate (f : β × α → β) (p : β × List α) (i : ℕ) :
    (foldStep f)^[i] p = ((p.2.take i).foldl (fun b a => f (b,a)) p.1,p.2.drop i) := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    rcases p with ⟨b,xs⟩
    cases xs with
    | nil => rw [Function.iterate_succ_apply]; simp [foldStep, ih]
    | cons a xs => rw [Function.iterate_succ_apply]; simp [foldStep, ih]

theorem foldl_bound_from_prefix (f : β × α → β) (hf : IsPolyTime f) (default : α)
    (bound : Polynomial ℕ) (sizes : ∀ p : β × List α, ∀ i : ℕ,
      (bitEncode ((p.2.take i).foldl (fun b a => f (b,a)) p.1)).length ≤ bound.eval (bitEncode p).length) :
    IsPolyTime (fun p : β × List α => p.2.foldl (fun b a => f (b,a)) p.1) := by
  let shape : Polynomial ℕ := 2*bound+1+Polynomial.X
  have iterated := isPolyTime_iterate_bounded (foldStep f) (time_foldStep f hf default) shape (by
    intro p n _
    rw [foldStep_iterate]
    let a := (p.1.2.take n).foldl (fun b x => f (b,x)) p.1.1
    let xs := p.1.2
    let k := (bitEncode p).length
    have hsize : (bitEncode p.1).length ≤ k := by
      change (bitEncode p.1).length ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp only [List.length_append, length_delimit]
      omega
    have acc : (bitEncode a).length ≤ bound.eval k := (sizes p.1 n).trans (eval_mono _ hsize)
    have tail : (bitEncode (xs.drop n)).length ≤ k := by
      have e := code_append (xs.take n) (xs.drop n)
      rw [List.take_append_drop] at e
      change (bitEncode (xs.drop n)).length ≤ k
      have hh : (bitEncode xs).length ≤ (bitEncode p.1).length := by
        change _ ≤ (delimit (bitEncode p.1.1) ++ bitEncode xs).length
        simp
      simp only [e, List.length_append] at hh
      omega
    change (delimit (bitEncode a) ++ bitEncode (xs.drop n)).length ≤ shape.eval k
    simp only [List.length_append, length_delimit, shape, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    omega)
  have counter : IsPolyTime (fun p : β × List α => bitEncode p.2) :=
    isPolyTime_comp' (isPolyTime_encode (List α)) isPolyTime_snd
  have run := isPolyTime_comp' iterated (isPolyTime_pair isPolyTime_id counter)
  have verdict := isPolyTime_comp' isPolyTime_fst run
  convert verdict using 1
  funext p
  change p.2.foldl (fun b a => f (b,a)) p.1 = ((foldStep f)^[(bitEncode p.2).length] p).1
  rw [foldStep_iterate, List.take_of_length_le (length_le_code p.2)]

end OMA.R1TypedLists

/- Polynomial-time maps on canonically encoded lists. -/

namespace OMA.R1ListMapTime

open ComplexityTheory BitstringEncoding Turing
open OMA.PolyTimeLib OMA.R1TypedLists
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (eval_mono)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

theorem encoded_output_bound (g : α → β) (ht : IsPolyTime g) :
    ∃ bound : Polynomial ℕ, ∀ x, (bitEncode (g x)).length ≤ bound.eval (bitEncode x).length := by
  obtain ⟨m⟩ := ht
  refine ⟨Polynomial.X + Polynomial.C (maxPushes m.tm)*m.time, ?_⟩
  intro x
  have h := output_length_le m.tm (m.outputsFun x)
  simpa only [List.length_map, bitEncode, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C] using h

theorem code_mem_le (xs : List α) (x : α) (hx : x ∈ xs) :
    (bitEncode x).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    simp only [code_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp hx with rfl | hxs
    · omega
    · have h := ih hxs
      omega

theorem map_bound (g : α → β) (dst : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, (bitEncode (g x)).length ≤ dst) :
    (bitEncode (xs.map g)).length ≤ xs.length*(2*dst+1) := by
  induction xs with
  | nil => simp [code_nil]
  | cons x xs ih =>
    have one := h x List.mem_cons_self
    have more := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, code_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def pushMap (g : α → β) (p : List β × α) : List β := p.1 ++ [g p.2]

private theorem fold_map (g : α → β) (base : List β) (xs : List α) :
    xs.foldl (fun acc a => pushMap g (acc,a)) base = base ++ xs.map g := by
  induction xs generalizing base with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    simp only [pushMap, List.map_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_map (g : α → β) (time : IsPolyTime g) (default : α) :
    IsPolyTime (List.map g) := by
  have mapped : IsPolyTime (fun p : List β × α => g p.2) := isPolyTime_comp' time isPolyTime_snd
  have singleton : IsPolyTime (fun p : List β × α => [g p.2]) :=
    isPolyTime_comp' (isPolyTime_cons (α := β))
    (isPolyTime_pair mapped (isPolyTime_const []))
  have first : IsPolyTime (fun p : List β × α => p.1) := isPolyTime_fst
  have push : IsPolyTime (pushMap g) := by
    unfold pushMap
    exact isPolyTime_comp' (isPolyTime_append (α := β)) (isPolyTime_pair first singleton)
  obtain ⟨r,hr⟩ := encoded_output_bound g time
  let bound : Polynomial ℕ := Polynomial.X + Polynomial.X*(2*r+1)
  have fold := foldl_bound_from_prefix (pushMap g) push default bound (by
    intro p i
    rw [fold_map, code_append, List.length_append]
    let n := (bitEncode p).length
    have accLen : (bitEncode p.1).length ≤ n := by
      change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp only [List.length_append, length_delimit]
      omega
    have inLen : (bitEncode p.2).length ≤ n := by
      change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp
    have count : (p.2.take i).length ≤ n := by
      rw [List.length_take]
      exact (Nat.min_le_right _ _).trans ((length_le_code p.2).trans inLen)
    have hl : ∀ x ∈ p.2.take i, (bitEncode (g x)).length ≤ r.eval n := by
      intro x hx
      exact (hr x).trans (eval_mono _ ((code_mem_le p.2 x (List.mem_of_mem_take hx)).trans inLen))
    have out := (map_bound g _ _ hl).trans (Nat.mul_le_mul_right (2*r.eval n+1) count)
    change _ ≤ bound.eval n
    simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    omega)
  have h := isPolyTime_comp' fold (isPolyTime_pair (isPolyTime_const []) isPolyTime_id)
  convert h using 1
  funext xs
  simpa using (fold_map g [] xs).symm

end OMA.R1ListMapTime

/- Number a list in polynomial time without expanding arbitrary integers in unary. -/

namespace OMA.R1ListEnumerate

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R1BoundedIteration

def tick (p : ℕ × List ℕ) : ℕ × List ℕ := (p.1+1,p.2++[p.1])

private theorem tick_time : IsPolyTime tick := by
  have n : IsPolyTime (fun p : ℕ × List ℕ => p.1) := isPolyTime_fst
  have xs : IsPolyTime (fun p : ℕ × List ℕ => p.2) := isPolyTime_snd
  have singleton : IsPolyTime (fun p : ℕ × List ℕ => [p.1]) :=
    isPolyTime_comp' (isPolyTime_cons (α := ℕ)) (isPolyTime_pair n (isPolyTime_const []))
  have emit : IsPolyTime (fun p : ℕ × List ℕ => p.2 ++ [p.1]) :=
    isPolyTime_comp' (isPolyTime_append (α := ℕ)) (isPolyTime_pair xs singleton)
  exact isPolyTime_pair (isPolyTime_comp' isPolyTime_natSucc n) emit

theorem tick_iterate (n rounds : ℕ) (xs : List ℕ) :
    tick^[rounds] (n,xs) = (n+rounds,xs++List.range' n rounds) := by
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    rw [Function.iterate_succ_apply', ih, tick, List.range'_1_concat, List.append_assoc, Nat.add_succ]
    simp [Nat.add_assoc]

private theorem nat_size_add (n k : ℕ) : (bitEncode (n+k)).length ≤ (bitEncode n).length + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := length_encodeNat_succ (n+k)
    change (bitEncode (n+k+1)).length ≤ (bitEncode (n+k)).length+1 at h
    rw [← Nat.add_assoc]
    omega

private theorem code_list_bound (xs : List ℕ) (bound : ℕ)
    (sizes : ∀ x ∈ xs, (bitEncode x).length ≤ bound) :
    (bitEncode xs).length ≤ xs.length*(2*bound+1) := by
  induction xs with
  | nil => simp [code_nil]
  | cons x xs ih =>
    have h := sizes x List.mem_cons_self
    have ht := ih (fun y hy => sizes y (List.mem_cons_of_mem _ hy))
    simp only [code_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem tick_bound (p : (ℕ × List ℕ) × List Bool) (i : ℕ) (hi : i ≤ p.2.length) :
    (bitEncode (tick^[i] p.1)).length ≤
      (Polynomial.X*(4*Polynomial.X+1)+5*Polynomial.X+1 : Polynomial ℕ).eval (bitEncode p).length := by
  rcases p with ⟨⟨n,xs⟩,fuel⟩
  change i ≤ fuel.length at hi
  let N := (bitEncode ((n,xs),fuel)).length
  have hN : N = 2*(2*(bitEncode n).length+1+(bitEncode xs).length)+1+(bitEncode fuel).length := by
    change (delimit (delimit (bitEncode n) ++ bitEncode xs) ++ bitEncode fuel).length = _
    simp only [List.length_append, length_delimit]
  have hf := length_le_code fuel
  have hiN : i ≤ N := by omega
  have ha : (bitEncode (n+i)).length ≤ 2*N := by
    have h := nat_size_add n i
    omega
  have hall : ∀ v ∈ List.range' n i, (bitEncode v).length ≤ 2*N := by
    intro v hv
    have ⟨lower,upper⟩ := List.mem_range'_1.mp hv
    have h := nat_size_add n (v-n)
    rw [Nat.add_sub_cancel' lower] at h
    omega
  have hlen := code_list_bound (List.range' n i) (2*N) hall
  simp only [List.length_range'] at hlen
  rw [show 2*(2*N) = 4*N by omega] at hlen
  have hb := Nat.mul_le_mul_right (4*N+1) hiN
  rw [tick_iterate]
  change (delimit (bitEncode (n+i)) ++ bitEncode (xs ++ List.range' n i)).length ≤ _
  simp only [code_append, List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  change 2*(bitEncode (n+i)).length+1+((bitEncode xs).length+(bitEncode (List.range' n i)).length) ≤
    N*(4*N+1)+5*N+1
  omega

private theorem range_zero (i : ℕ) : List.range' 0 i = List.range i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.range'_1_concat, List.range_succ, ih, Nat.zero_add]

theorem isPolyTime_range_of_length : IsPolyTime (fun fuel : List Bool => List.range fuel.length) := by
  have loop := isPolyTime_iterate_bounded tick tick_time _ tick_bound
  have start : IsPolyTime (fun fuel : List Bool => (((0 : ℕ), ([] : List ℕ)),fuel)) :=
    isPolyTime_pair (isPolyTime_const (0,[])) isPolyTime_id
  have h := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd loop) start
  convert h using 1
  funext fuel
  change List.range fuel.length = ((tick^[fuel.length]) (0,[])).2
  rw [tick_iterate, List.nil_append, range_zero]

theorem isPolyTime_range_of_typed_length {α : Type} [BitstringEncoding α] (default : α) :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  have mask := OMA.R1ListMapTime.isPolyTime_map (fun _ : α => false) (isPolyTime_const false) default
  have result := isPolyTime_comp' isPolyTime_range_of_length mask
  simpa only [List.length_map] using result

end OMA.R1ListEnumerate

/- A polynomial-time list filter with a shared read-only parameter. -/

namespace OMA.R1ListFilterTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists

variable {α κ : Type} [BitstringEncoding α] [BitstringEncoding κ]

theorem code_filter_le (test : α → Bool) (xs : List α) :
    (bitEncode (xs.filter test)).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases yes : test x = true
    · simp only [yes, if_true, code_cons, List.length_append]
      exact Nat.add_le_add_left ih _
    · rw [if_neg yes, code_cons, List.length_append]
      omega

private theorem code_take_le (xs : List α) (i : ℕ) :
    (bitEncode (xs.take i)).length ≤ (bitEncode xs).length := by
  have h := code_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at h
  simp only [h, List.length_append]
  omega

def keep (test : κ × α → Bool) (p : (κ × List α) × α) : κ × List α :=
  if test (p.1.1,p.2) then (p.1.1,p.1.2++[p.2]) else p.1

private theorem fold_keep (test : κ × α → Bool) (k : κ) (base xs : List α) :
    xs.foldl (fun acc x => keep test (acc,x)) (k,base) =
      (k,base ++ xs.filter (fun x => test (k,x))) := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.filter_cons]
    by_cases h : test (k,x) = true
    · have hk : keep test ((k,base),x) = (k,base++[x]) := if_pos h
      rw [hk, ih, if_pos h, List.append_assoc, List.singleton_append]
    · have hk : keep test ((k,base),x) = (k,base) := if_neg h
      rw [hk, if_neg h]
      exact ih base

theorem isPolyTime_filterWith (test : κ × α → Bool) (time : IsPolyTime test) (default : α) :
    IsPolyTime (fun p : κ × List α => p.2.filter (fun x => test (p.1,x))) := by
  let D := (κ × List α) × α
  have orig : IsPolyTime (fun p : D => p.1) := isPolyTime_fst
  have key : IsPolyTime (fun p : D => p.1.1) := isPolyTime_comp' isPolyTime_fst orig
  have base : IsPolyTime (fun p : D => p.1.2) := isPolyTime_comp' isPolyTime_snd orig
  have one : IsPolyTime (fun p : D => [p.2]) := isPolyTime_comp' (isPolyTime_cons (α := α))
    (isPolyTime_pair isPolyTime_snd (isPolyTime_const []))
  have next : IsPolyTime (fun p : D => p.1.2++[p.2]) :=
    isPolyTime_comp' (isPolyTime_append (α := α)) (isPolyTime_pair base one)
  have choose := isPolyTime_comp' time (isPolyTime_pair key isPolyTime_snd)
  have step : IsPolyTime (keep test) := isPolyTime_ite choose (isPolyTime_pair key next) orig
  have fold := foldl_bound_from_prefix (keep test) step default Polynomial.X (by
    rintro ⟨⟨k,base⟩,xs⟩ i
    rw [fold_keep]
    change (delimit (bitEncode k) ++ bitEncode (base ++ (xs.take i).filter (fun x => test (k,x)))).length ≤
      Polynomial.X.eval (delimit (delimit (bitEncode k) ++ bitEncode base) ++ bitEncode xs).length
    have hl := (code_filter_le (fun x => test (k,x)) (xs.take i)).trans (code_take_le xs i)
    simp only [Polynomial.eval_X, code_append, List.length_append, length_delimit]
    omega)
  have start : IsPolyTime (fun p : κ × List α => ((p.1,([] : List α)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd fold) start
  convert run using 1
  funext p
  change _ = (List.foldl (fun acc x => keep test (acc,x)) (p.1,[]) p.2).2
  rw [fold_keep, List.nil_append]

end OMA.R1ListFilterTime

/- Time-safe conversion of a binary variable index to bounded unary. -/

namespace OMA.R1BoundedUnary

open BitstringEncoding ComplexityTheory Function OMA.PolyTimeLib

def fill (p : ℕ × List Bool) : ℕ × List Bool :=
  if decide (p.2.length < p.1) then (p.1,p.2++[true]) else p

private theorem fill_time : IsPolyTime fill := by
  have size : IsPolyTime (fun p : ℕ × List Bool => p.2.length) :=
    isPolyTime_comp' StreamingNumbers.time_length isPolyTime_snd
  have first : IsPolyTime (fun p : ℕ × List Bool => p.1) := isPolyTime_fst
  have guard := isPolyTime_comp' isPolyTime_natLt (isPolyTime_pair size first)
  have more : IsPolyTime (fun p : ℕ × List Bool => p.2 ++ [true]) :=
    isPolyTime_comp' PnpBitLists.isPolyTime_append (isPolyTime_pair isPolyTime_snd (isPolyTime_const [true]))
  exact isPolyTime_ite guard (isPolyTime_pair first more) isPolyTime_id

private theorem code_pair_length (p : ℕ × List Bool) :
    (bitEncode p).length = 2*(bitEncode p.1).length+1+3*p.2.length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  simp only [List.length_append, length_delimit, StreamingPayload.bitEncode_length]

private theorem fill_size (p : ℕ × List Bool) : (bitEncode (fill p)).length ≤ (bitEncode p).length+3 := by
  unfold fill
  split
  · simp only [code_pair_length, List.length_append, List.length_singleton]
    omega
  · omega

theorem fill_run (n rounds : ℕ) : fill^[rounds] (n,[]) = (n,List.replicate (min n rounds) true) := by
  induction rounds with
  | zero => simp
  | succ rounds ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : rounds < n
    · simp [fill, min_eq_right h.le, h, List.replicate_succ']
    · have hle : n ≤ rounds := by omega
      simp [fill, min_eq_left hle, min_eq_left (show n ≤ rounds+1 by omega)]

/-- Produce the unary index, clipped to a supplied list length on every input. -/
def writeUnary (p : ℕ × List Bool) : List Bool := List.replicate (min p.1 p.2.length) true

theorem isPolyTime_writeUnary : IsPolyTime writeUnary := by
  have start : IsPolyTime (fun p : ℕ × List Bool => ((p.1, ([] : List Bool)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_iterate fill fill_time 3 fill_size) start
  have result := isPolyTime_comp' isPolyTime_snd run
  convert result using 1
  funext p
  exact (congrArg Prod.snd (fill_run p.1 p.2.length)).symm

theorem writeUnary_exact (i : ℕ) (budget : List Bool) (covers : i ≤ budget.length) :
    writeUnary (i,budget) = List.replicate i true := by simp [writeUnary, min_eq_left covers]

end OMA.R1BoundedUnary

/- Polynomial-time typed list lookup, with numerical indices clipped to the input. -/

namespace OMA.R1ListLookupTime

open ComplexityTheory BitstringEncoding Function
open OMA.PolyTimeLib OMA.R1TypedLists OMA.R1RawEncodingMachine OMA.R1BoundedUnary

variable {α : Type} [BitstringEncoding α]

private theorem tailCode (xs : List α) : (bitEncode xs.tail).length ≤ (bitEncode xs).length := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change (bitEncode xs).length ≤ (delimit (bitEncode x) ++ bitEncode xs).length
    simp

private theorem tail_iterate (xs : List α) (i : ℕ) : (List.tail^[i]) xs = xs.drop i := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    cases xs <;> simp

theorem isPolyTime_drop (default : α) : IsPolyTime (fun p : ℕ × List α => p.2.drop p.1) := by
  have h := isPolyTime_comp' isPolyTime_snd (isPolyTime_headTail default)
  have tail : IsPolyTime (List.tail : List α → List α) := by
    convert h using 1
    funext xs
    cases xs <;> rfl
  have loop := isPolyTime_iterate _ tail 0 (by intro xs; simpa only [Nat.add_zero] using tailCode xs)
  have code : IsPolyTime (fun p : ℕ × List α => bitEncode p.2) :=
    isPolyTime_comp' (isPolyTime_encode (List α)) isPolyTime_snd
  have fuel := isPolyTime_comp' isPolyTime_writeUnary (isPolyTime_pair isPolyTime_fst code)
  have applied := isPolyTime_comp' loop (isPolyTime_pair isPolyTime_snd fuel)
  convert applied using 1
  funext p
  change p.2.drop p.1 = (List.tail^[(writeUnary (p.1,bitEncode p.2)).length]) p.2
  rw [tail_iterate, writeUnary, List.length_replicate]
  by_cases h : p.1 ≤ (bitEncode p.2).length
  · rw [min_eq_left h]
  · have e1 : p.2.drop p.1 = [] := List.drop_eq_nil_of_le ((length_le_code p.2).trans (by omega))
    have e2 : p.2.drop (min p.1 (bitEncode p.2).length) = [] :=
      List.drop_eq_nil_of_le (le_min ((length_le_code p.2).trans (by omega)) (length_le_code p.2))
    rw [e1,e2]

theorem isPolyTime_getD (default : α) :
    IsPolyTime (fun p : ℕ × List α => p.2[p.1]?.getD default) := by
  have h := isPolyTime_comp' isPolyTime_fst (isPolyTime_headTail default)
  have first : IsPolyTime (fun xs : List α => xs.head?.getD default) := by
    convert h using 1
    funext xs
    cases xs <;> rfl
  have result := isPolyTime_comp' first (isPolyTime_drop default)
  convert result using 1
  funext p
  simp [List.head?_eq_getElem?]

end OMA.R1ListLookupTime

/- A polynomial-time map with one shared input parameter. -/

namespace OMA.R1ListMapWithTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists OMA.R1ListMapTime
open OMA.R_ComplexityTheory_P_eq_BPP_R1 (eval_mono)

variable {α β κ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding κ]

def appendMapped (g : κ × α → β) (u : (κ × List β) × α) : κ × List β :=
  (u.1.1,u.1.2 ++ [g (u.1.1,u.2)])

private theorem fold_mapWith (g : κ × α → β) (key : κ) (out : List β) (xs : List α) :
    xs.foldl (fun acc a => appendMapped g (acc,a)) (key,out) = (key,out++xs.map (fun a => g (key,a))) := by
  induction xs generalizing out with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons]
    change xs.foldl (fun acc a => appendMapped g (acc,a)) (key,out++[g (key,a)]) = _
    rw [ih]
    simp only [List.append_assoc, List.singleton_append, List.map_cons]

private theorem stepTime (g : κ × α → β) (time : IsPolyTime g) : IsPolyTime (appendMapped g) := by
  have saved : IsPolyTime (fun p : (κ × List β) × α => p.1) := isPolyTime_fst
  have key := isPolyTime_comp' isPolyTime_fst saved
  have out := isPolyTime_comp' isPolyTime_snd saved
  have elem := isPolyTime_comp' time (isPolyTime_pair key isPolyTime_snd)
  have single := isPolyTime_comp' (isPolyTime_cons (α := β))
    (isPolyTime_pair elem (isPolyTime_const []))
  have more := isPolyTime_comp' (isPolyTime_append (α := β)) (isPolyTime_pair out single)
  exact isPolyTime_pair key more

theorem isPolyTime_mapWith (g : κ × α → β) (time : IsPolyTime g) (default : α) :
    IsPolyTime (fun p : κ × List α => p.2.map (fun a => g (p.1,a))) := by
  obtain ⟨r, hr⟩ := encoded_output_bound g time
  let q : Polynomial ℕ := r.comp (3*Polynomial.X+1)
  let bound : Polynomial ℕ := Polynomial.X + Polynomial.X*(2*q+1)
  have timed := foldl_bound_from_prefix (appendMapped g) (stepTime g time) default bound (by
    rintro ⟨⟨key,out⟩,xs⟩ i
    rw [fold_mapWith]
    let k := (bitEncode ((key,out),xs)).length
    have input : k = 2*(2*(bitEncode key).length+1+(bitEncode out).length)+1+(bitEncode xs).length := by
      change (delimit (delimit (bitEncode key) ++ bitEncode out) ++ bitEncode xs).length = _
      simp only [List.length_append, length_delimit]
    have values : ∀ a ∈ xs.take i, (bitEncode (g (key,a))).length ≤ r.eval (3*k+1) := by
      intro a ha
      have he := code_mem_le xs a (List.mem_of_mem_take ha)
      have size : (bitEncode (key,a)).length ≤ 3*k+1 := by
        change (delimit (bitEncode key) ++ bitEncode a).length ≤ _
        simp only [List.length_append, length_delimit]
        omega
      exact (hr (key,a)).trans (eval_mono _ size)
    have part := map_bound (fun a => g (key,a)) (r.eval (3*k+1)) (xs.take i) values
    have count := length_le_code xs
    have hk : (xs.take i).length ≤ k := by rw [List.length_take]; omega
    have most := part.trans (Nat.mul_le_mul_right (2*r.eval (3*k+1)+1) hk)
    change (delimit (bitEncode key) ++ bitEncode (out ++ (xs.take i).map (fun a => g (key,a)))).length ≤ bound.eval k
    simp only [code_append, List.length_append, length_delimit, bound, q, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    omega)
  have setup : IsPolyTime (fun p : κ × List α => ((p.1,([] : List β)),p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const [])) isPolyTime_snd
  have run := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd timed) setup
  convert run using 1
  funext p
  change _ = (p.2.foldl (fun acc a => appendMapped g (acc,a)) (p.1,[])).2
  rw [fold_mapWith, List.nil_append]

end OMA.R1ListMapWithTime

/- Polynomial-time construction of the full occurrence label table. -/

namespace OMA.R1OccurrenceTableTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R1TypedLists OMA.R1ListMapTime

variable {α : Type} [BitstringEncoding α]

private theorem encode_flatten_bound (xs : List (List α)) :
    (bitEncode xs.flatten).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons, code_append, code_cons, List.length_append, length_delimit]
    omega

private theorem keep_append (a : List α) (xs : List (List α)) :
    xs.foldl (fun base part => base ++ part) a = a ++ xs.flatten := by
  induction xs generalizing a with
  | nil => simp
  | cons p ps ih => rw [List.foldl_cons, ih, List.flatten_cons, List.append_assoc]

theorem isPolyTime_flatten : IsPolyTime (List.flatten : List (List α) → List α) := by
  have f := foldl_bound_from_prefix (fun q : List α × List α => q.1 ++ q.2)
    (isPolyTime_append (α := α)) ([] : List α) Polynomial.X (by
      intro p i
      rw [keep_append, code_append, List.length_append]
      have hs := code_append (p.2.take i) (p.2.drop i)
      rw [List.take_append_drop] at hs
      have ht := encode_flatten_bound (p.2.take i)
      change _ ≤ Polynomial.X.eval (delimit (bitEncode p.1) ++ bitEncode p.2).length
      simp only [Polynomial.eval_X, List.length_append, length_delimit]
      simp only [hs, List.length_append] at ht ⊢
      omega)
  have done := isPolyTime_comp' f (isPolyTime_pair (isPolyTime_const []) isPolyTime_id)
  convert done using 1
  funext xs
  simpa using (keep_append [] xs).symm

end OMA.R1OccurrenceTableTime

/- A prefix bounded by the input list, even when the requested length is binary. -/

namespace OMA.GapListTakeTime

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib

private theorem filter_range_lt (k n : ℕ) :
    (List.range n).filter (fun i => decide (i < k)) = List.range (min k n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < k
    · rw [Nat.min_eq_right (by omega : n ≤ k), Nat.min_eq_right (by omega : n+1 ≤ k),
        List.range_succ]
      simp [h]
    · rw [Nat.min_eq_left (by omega : k ≤ n), Nat.min_eq_left (by omega : k ≤ n+1)]
      simp [h]

private theorem take_as_lookup {α : Type} (default : α) (xs : List α) (k : ℕ) :
    ((List.range (min k xs.length)).map (fun i => xs[i]?.getD default)) = xs.take k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.length_take] at hj
    have hxs : i < xs.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
    simp only [List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem?_eq_getElem hxs, Option.getD_some]

theorem isPolyTime_take {α : Type} [BitstringEncoding α] (default : α) :
    IsPolyTime (fun p : ℕ × List α => p.2.take p.1) := by
  let small : ℕ × ℕ → Bool := fun p => decide (p.2 < p.1)
  have swap : IsPolyTime (fun p : ℕ × ℕ => (p.2,p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have smallTime : IsPolyTime small := isPolyTime_comp' isPolyTime_natLt swap
  have range := isPolyTime_comp' (R1ListEnumerate.isPolyTime_range_of_typed_length default)
    (isPolyTime_snd (α := ℕ) (β := List α))
  have indices := isPolyTime_comp' (R1ListFilterTime.isPolyTime_filterWith small smallTime 0)
    (isPolyTime_pair isPolyTime_fst range)
  let read : List α × ℕ → α := fun p => p.1[p.2]?.getD default
  have readTime : IsPolyTime read :=
    isPolyTime_comp' (R1ListLookupTime.isPolyTime_getD default)
      (isPolyTime_pair isPolyTime_snd isPolyTime_fst)
  have composed := isPolyTime_comp' (R1ListMapWithTime.isPolyTime_mapWith read readTime 0)
    (isPolyTime_pair isPolyTime_snd indices)
  convert composed using 1
  funext p
  symm
  change ((List.range p.2.length).filter (fun i => decide (i < p.1))).map
    (fun i => p.2[i]?.getD default) = p.2.take p.1
  rw [filter_range_lt]
  exact take_as_lookup default p.2 p.1

end OMA.GapListTakeTime


/- Dense 3-SAT as a short-code truth table (step H2 of ComplexityTheory.P_ne_NP.R2.H3.R3). -/

namespace OMA.R3DenseCode

open ComplexityTheory BitstringEncoding
open OMA.PolyTimeLib OMA.R1TypedLists

/-- Both signs of every variable: position 2v holds the value of v, position 2v+1 its negation. -/
def lits (w : List Bool) : List Bool := (w.map (fun b => [b, !b])).flatten

def row (p : Bool × List Bool) : List Bool := p.2.map (fun z => p.1 || z)

def plane (p : Bool × List Bool) : List Bool := (p.2.map (fun y => row (p.1 || y, p.2))).flatten

/-- The value of every ordered 3-clause, in the order of the mask. -/
def cube (L : List Bool) : List Bool := (L.map (fun x => plane (x, L))).flatten

def agreeStep (q : (List Bool × Bool) × Bool) : List Bool × Bool :=
  ((headTail true q.1.1).2, q.1.2 && (!q.2 || (headTail true q.1.1).1))

/-- Every selected clause is true: `p.1` lists the clause values, `p.2` is the mask. -/
def agree (p : List Bool × List Bool) : Bool :=
  (p.2.foldl (fun s b => agreeStep (s, b)) (p.1, true)).2

/-- A code is a self-delimiting unary block, then the assignment, then the mask.
The result is the unary block as zeros, the assignment and the mask. -/
def parse (code : List Bool) : List Bool × (List Bool × List Bool) :=
  (List.replicate (R1CanonicalSplitMachine.split code).1.tail.length false,
    (((R1CanonicalSplitMachine.split code).2 ++
        List.replicate (R1CanonicalSplitMachine.split code).1.tail.length false).take
        (List.replicate (R1CanonicalSplitMachine.split code).1.tail.length false).length,
      (R1CanonicalSplitMachine.split code).2.drop
        (List.replicate (R1CanonicalSplitMachine.split code).1.tail.length false).length))

def evalFn (p : List Bool × List Bool) : Bool :=
  if agree (cube (lits (parse p.1).2.1), (parse p.1).2.2) then
    ((parse p.1).1 ++ true :: (parse p.1).2.2)[StreamingAddresses.index p.2]?.getD false
  else true

def encodeFn (p : (List Bool × List Bool) × List Bool) : List Bool × List Bool :=
  (List.replicate (4 * p.1.1.length ^ 3 + 12) false,
    (List.replicate (p.1.1.length ^ 4) false ++ true :: p.2) ++
      p.1.2.drop (List.replicate (p.1.1.length ^ 4) false ++ true :: p.2).length)

theorem or_time : IsPolyTime (fun q : Bool × Bool => q.1 || q.2) := by
  have t := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    (isPolyTime_const true) isPolyTime_snd
  convert t using 1
  funext q
  rcases q with ⟨a, b⟩
  cases a <;> rfl

theorem lits_time : IsPolyTime lits := by
  have neg : IsPolyTime (fun b : Bool => [!b]) :=
    isPolyTime_comp' isPolyTime_cons
      (isPolyTime_pair StreamingNumbers.time_not (isPolyTime_const ([] : List Bool)))
  have two : IsPolyTime (fun b : Bool => [b, !b]) :=
    isPolyTime_comp' isPolyTime_cons (isPolyTime_pair isPolyTime_id neg)
  have m := OMA.R1ListMapTime.isPolyTime_map (fun b : Bool => [b, !b]) two false
  have h := isPolyTime_comp' OMA.R1OccurrenceTableTime.isPolyTime_flatten m
  exact h

theorem row_time : IsPolyTime row :=
  OMA.R1ListMapWithTime.isPolyTime_mapWith (fun q : Bool × Bool => q.1 || q.2) or_time false

theorem plane_time : IsPolyTime plane := by
  have a : IsPolyTime (fun q : (Bool × List Bool) × Bool => q.1.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_fst
  have L : IsPolyTime (fun q : (Bool × List Bool) × Bool => q.1.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_fst
  have ay : IsPolyTime (fun q : (Bool × List Bool) × Bool => q.1.1 || q.2) :=
    isPolyTime_comp' or_time (isPolyTime_pair a isPolyTime_snd)
  have g : IsPolyTime (fun q : (Bool × List Bool) × Bool => row (q.1.1 || q.2, q.1.2)) :=
    isPolyTime_comp' row_time (isPolyTime_pair ay L)
  have m := OMA.R1ListMapWithTime.isPolyTime_mapWith _ g false
  have arg : IsPolyTime (fun p : Bool × List Bool => (p, p.2)) :=
    isPolyTime_pair isPolyTime_id isPolyTime_snd
  have h := isPolyTime_comp' OMA.R1OccurrenceTableTime.isPolyTime_flatten (isPolyTime_comp' m arg)
  exact h

theorem cube_time : IsPolyTime cube := by
  have g : IsPolyTime (fun q : List Bool × Bool => plane (q.2, q.1)) :=
    isPolyTime_comp' plane_time (isPolyTime_pair isPolyTime_snd isPolyTime_fst)
  have m := OMA.R1ListMapWithTime.isPolyTime_mapWith _ g false
  have arg : IsPolyTime (fun L : List Bool => (L, L)) := isPolyTime_pair isPolyTime_id isPolyTime_id
  have h := isPolyTime_comp' OMA.R1OccurrenceTableTime.isPolyTime_flatten (isPolyTime_comp' m arg)
  exact h

theorem agreeStep_time : IsPolyTime agreeStep := by
  have vs : IsPolyTime (fun q : (List Bool × Bool) × Bool => q.1.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_fst
  have ok : IsPolyTime (fun q : (List Bool × Bool) × Bool => q.1.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_fst
  have ht : IsPolyTime (fun q : (List Bool × Bool) × Bool => headTail true q.1.1) :=
    isPolyTime_comp' (isPolyTime_headTail true) vs
  have hd : IsPolyTime (fun q : (List Bool × Bool) × Bool => (headTail true q.1.1).1) :=
    isPolyTime_comp' isPolyTime_fst ht
  have tl : IsPolyTime (fun q : (List Bool × Bool) × Bool => (headTail true q.1.1).2) :=
    isPolyTime_comp' isPolyTime_snd ht
  have nb : IsPolyTime (fun q : (List Bool × Bool) × Bool => !q.2) :=
    isPolyTime_comp' StreamingNumbers.time_not isPolyTime_snd
  have imp : IsPolyTime (fun q : (List Bool × Bool) × Bool => !q.2 || (headTail true q.1.1).1) :=
    isPolyTime_comp' or_time (isPolyTime_pair nb hd)
  have conj : IsPolyTime (fun q : (List Bool × Bool) × Bool =>
      q.1.2 && (!q.2 || (headTail true q.1.1).1)) :=
    isPolyTime_comp' StreamingNumbers.time_and (isPolyTime_pair ok imp)
  exact isPolyTime_pair tl conj

theorem agree_shape (xs : List Bool) : ∀ (vs : List Bool) (ok : Bool), ∃ (vs' : List Bool) (ok' : Bool),
    xs.foldl (fun s b => agreeStep (s, b)) (vs, ok) = (vs', ok') ∧ vs'.length ≤ vs.length := by
  induction xs with
  | nil => intro vs ok; exact ⟨vs, ok, rfl, le_rfl⟩
  | cons b xs ih =>
    intro vs ok
    obtain ⟨vs', ok', h, hl⟩ := ih (headTail true vs).2 (ok && (!b || (headTail true vs).1))
    refine ⟨vs', ok', h, hl.trans ?_⟩
    cases vs with
    | nil => simp [headTail]
    | cons v vs => simp [headTail]

theorem agree_sizes (p : (List Bool × Bool) × List Bool) (i : ℕ) :
    (bitEncode ((p.2.take i).foldl (fun b a => agreeStep (b, a)) p.1)).length ≤
      (Polynomial.X : Polynomial ℕ).eval (bitEncode p).length := by
  rcases p with ⟨⟨vs, ok⟩, xs⟩
  obtain ⟨vs', ok', h, hl⟩ := agree_shape (xs.take i) vs ok
  rw [Polynomial.eval_X]
  change (bitEncode ((xs.take i).foldl (fun b a => agreeStep (b, a)) (vs, ok))).length ≤ _
  rw [h]
  change (delimit (bitEncode vs') ++ [ok']).length ≤
    (delimit (delimit (bitEncode vs) ++ [ok]) ++ bitEncode xs).length
  simp only [List.length_append, length_delimit, StreamingPayload.bitEncode_length,
    List.length_cons, List.length_nil]
  omega

theorem agree_time : IsPolyTime agree := by
  have fold := foldl_bound_from_prefix agreeStep agreeStep_time false Polynomial.X agree_sizes
  have start : IsPolyTime (fun p : List Bool × List Bool => ((p.1, true), p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const true)) isPolyTime_snd
  have h := isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' fold start)
  exact h

theorem parse_time : IsPolyTime parse := by
  have sp := R1CanonicalSplitMachine.isPolyTime_split
  have pay : IsPolyTime (fun c : List Bool => (R1CanonicalSplitMachine.split c).1.tail) :=
    isPolyTime_comp' CounterMachine.isPolyTime_tail (isPolyTime_comp' isPolyTime_fst sp)
  have rest : IsPolyTime (fun c : List Bool => (R1CanonicalSplitMachine.split c).2) :=
    isPolyTime_comp' isPolyTime_snd sp
  have zeros : IsPolyTime (fun c : List Bool =>
      List.replicate (R1CanonicalSplitMachine.split c).1.tail.length false) :=
    isPolyTime_comp' isPolyTime_unaryLen pay
  have zlen : IsPolyTime (fun c : List Bool =>
      (List.replicate (R1CanonicalSplitMachine.split c).1.tail.length false).length) :=
    isPolyTime_comp' StreamingNumbers.time_length zeros
  have app : IsPolyTime (fun c : List Bool => (R1CanonicalSplitMachine.split c).2 ++
      List.replicate (R1CanonicalSplitMachine.split c).1.tail.length false) :=
    isPolyTime_comp' (isPolyTime_append (α := Bool)) (isPolyTime_pair rest zeros)
  have w := isPolyTime_comp' (OMA.GapListTakeTime.isPolyTime_take (α := Bool) false)
    (isPolyTime_pair zlen app)
  have m := isPolyTime_comp' (OMA.R1ListLookupTime.isPolyTime_drop (α := Bool) false)
    (isPolyTime_pair zlen rest)
  exact isPolyTime_pair zeros (isPolyTime_pair w m)

theorem evalFn_time : IsPolyTime evalFn := by
  have r : IsPolyTime (fun p : List Bool × List Bool => parse p.1) :=
    isPolyTime_comp' parse_time isPolyTime_fst
  have wm : IsPolyTime (fun p : List Bool × List Bool => (parse p.1).2) :=
    isPolyTime_comp' isPolyTime_snd r
  have w : IsPolyTime (fun p : List Bool × List Bool => (parse p.1).2.1) :=
    isPolyTime_comp' isPolyTime_fst wm
  have m : IsPolyTime (fun p : List Bool × List Bool => (parse p.1).2.2) :=
    isPolyTime_comp' isPolyTime_snd wm
  have z : IsPolyTime (fun p : List Bool × List Bool => (parse p.1).1) :=
    isPolyTime_comp' isPolyTime_fst r
  have V : IsPolyTime (fun p : List Bool × List Bool => cube (lits (parse p.1).2.1)) :=
    isPolyTime_comp' cube_time (isPolyTime_comp' lits_time w)
  have c : IsPolyTime (fun p : List Bool × List Bool =>
      agree (cube (lits (parse p.1).2.1), (parse p.1).2.2)) :=
    isPolyTime_comp' agree_time (isPolyTime_pair V m)
  have tm := isPolyTime_comp' (isPolyTime_cons (α := Bool)) (isPolyTime_pair (isPolyTime_const true) m)
  have body : IsPolyTime (fun p : List Bool × List Bool => (parse p.1).1 ++ true :: (parse p.1).2.2) :=
    isPolyTime_comp' (isPolyTime_append (α := Bool)) (isPolyTime_pair z tm)
  have idx : IsPolyTime (fun p : List Bool × List Bool => StreamingAddresses.index p.2) :=
    isPolyTime_comp' AddressMachine.isPolyTime_index isPolyTime_snd
  have look := isPolyTime_comp' (OMA.R1ListLookupTime.isPolyTime_getD (α := Bool) false)
    (isPolyTime_pair idx body)
  exact isPolyTime_ite c look (isPolyTime_const true)

theorem encodeFn_time : IsPolyTime encodeFn := by
  have u : IsPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.1) :=
    isPolyTime_comp' isPolyTime_fst isPolyTime_fst
  have pad : IsPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_fst
  have width : IsPolyTime (fun p : (List Bool × List Bool) × List Bool =>
      List.replicate (4 * p.1.1.length ^ 3 + 12) false) := by
    have h := isPolyTime_comp'
      (isPolyTime_unaryPoly (Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 12)) u
    simpa using h
  have zeros : IsPolyTime (fun p : (List Bool × List Bool) × List Bool =>
      List.replicate (p.1.1.length ^ 4) false) := by
    have h := isPolyTime_comp' (isPolyTime_unaryPoly (Polynomial.X ^ 4)) u
    simpa using h
  have tm := isPolyTime_comp' (isPolyTime_cons (α := Bool))
    (isPolyTime_pair (isPolyTime_const true)
      (isPolyTime_snd : IsPolyTime (Prod.snd : (List Bool × List Bool) × List Bool → List Bool)))
  have body : IsPolyTime (fun p : (List Bool × List Bool) × List Bool =>
      List.replicate (p.1.1.length ^ 4) false ++ true :: p.2) :=
    isPolyTime_comp' (isPolyTime_append (α := Bool)) (isPolyTime_pair zeros tm)
  have blen : IsPolyTime (fun p : (List Bool × List Bool) × List Bool =>
      (List.replicate (p.1.1.length ^ 4) false ++ true :: p.2).length) :=
    isPolyTime_comp' StreamingNumbers.time_length body
  have tail := isPolyTime_comp' (OMA.R1ListLookupTime.isPolyTime_drop (α := Bool) false)
    (isPolyTime_pair blen pad)
  have table := isPolyTime_comp' (isPolyTime_append (α := Bool)) (isPolyTime_pair body tail)
  exact isPolyTime_pair width table

/-! Correctness of the code format. -/

theorem flat_length {α β : Type} (f : α → List β) (d : ℕ) (hd : ∀ a, (f a).length = d) :
    ∀ xs : List α, ((xs.map f).flatten).length = xs.length * d := by
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, hd, ih]
    ring

theorem flat_get {α β : Type} (f : α → List β) (d : ℕ) (hd : ∀ a, (f a).length = d) :
    ∀ (xs : List α) (i r : ℕ), r < d →
      ((xs.map f).flatten)[i * d + r]? = (xs[i]?).bind (fun a => (f a)[r]?) := by
  intro xs
  induction xs with
  | nil => intro i r _; simp
  | cons a xs ih =>
    intro i r hr
    cases i with
    | zero =>
      simp only [List.map_cons, List.flatten_cons, Nat.zero_mul, Nat.zero_add]
      rw [List.getElem?_append_left (by rw [hd]; exact hr)]
      simp
    | succ i =>
      have hge : (f a).length ≤ (i + 1) * d + r := by rw [hd, Nat.add_mul, Nat.one_mul]; omega
      have hsub : (i + 1) * d + r - (f a).length = i * d + r := by
        rw [hd, Nat.add_mul, Nat.one_mul]; omega
      simp only [List.map_cons, List.flatten_cons]
      rw [List.getElem?_append_right hge, hsub, ih i r hr]
      simp

theorem lits_cons (b : Bool) (w : List Bool) : lits (b :: w) = b :: (!b) :: lits w := by
  simp [lits]

theorem lits_length (w : List Bool) : (lits w).length = 2 * w.length := by
  induction w with
  | nil => simp [lits]
  | cons b w ih => rw [lits_cons]; simp only [List.length_cons, ih]; omega

theorem lits_get : ∀ (w : List Bool) (i : ℕ), i < 2 * w.length →
    (lits w)[i]? = some ((w[i / 2]?.getD false) ^^ decide (i % 2 = 1)) := by
  intro w
  induction w with
  | nil => intro i hi; simp at hi
  | cons b w ih =>
    intro i hi
    rw [lits_cons]
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp
    | i + 2, hi =>
      have h2 : (i + 2) / 2 = i / 2 + 1 := by omega
      have h3 : (i + 2) % 2 = i % 2 := by omega
      rw [h2, h3]
      exact ih i (by simp only [List.length_cons] at hi; omega)

theorem row_length (a : Bool) (L : List Bool) : (row (a, L)).length = L.length := by
  simp [row]

theorem plane_length (a : Bool) (L : List Bool) : (plane (a, L)).length = L.length * L.length :=
  flat_length (fun y => row (a || y, L)) L.length (fun y => row_length _ L) L

theorem cube_get (L : List Bool) (i j l : ℕ) (hi : i < L.length) (hj : j < L.length)
    (hl : l < L.length) :
    (cube L)[(i * L.length + j) * L.length + l]? =
      some ((L[i]?.getD false || L[j]?.getD false) || L[l]?.getD false) := by
  have e : (i * L.length + j) * L.length + l =
      i * (L.length * L.length) + (j * L.length + l) := by ring
  have hr : j * L.length + l < L.length * L.length := by
    calc j * L.length + l < j * L.length + L.length := by omega
      _ = (j + 1) * L.length := by ring
      _ ≤ L.length * L.length := Nat.mul_le_mul_right _ hj
  rw [e]
  change (((L.map (fun x => plane (x, L))).flatten)[i * (L.length * L.length) +
    (j * L.length + l)]?) = _
  rw [flat_get (fun x => plane (x, L)) (L.length * L.length) (fun x => plane_length x L) L i _ hr]
  rw [List.getElem?_eq_getElem hi]
  change (((L.map (fun y => row (L[i] || y, L))).flatten)[j * L.length + l]?) = _
  rw [flat_get (fun y => row (L[i] || y, L)) L.length (fun y => row_length _ L) L j l hl]
  rw [List.getElem?_eq_getElem hj]
  simp [row, List.getElem?_eq_getElem hl]

theorem cube_lits_get (wl : List Bool) (i j l : ℕ) (hi : i < 2 * wl.length)
    (hj : j < 2 * wl.length) (hl : l < 2 * wl.length) :
    (cube (lits wl))[(i * (2 * wl.length) + j) * (2 * wl.length) + l]? =
      some ((((wl[i / 2]?.getD false) ^^ decide (i % 2 = 1)) ||
        ((wl[j / 2]?.getD false) ^^ decide (j % 2 = 1))) ||
        ((wl[l / 2]?.getD false) ^^ decide (l % 2 = 1))) := by
  have h := cube_get (lits wl) i j l (by rw [lits_length]; exact hi)
    (by rw [lits_length]; exact hj) (by rw [lits_length]; exact hl)
  rw [lits_length] at h
  rw [h, lits_get wl i hi, lits_get wl j hj, lits_get wl l hl]
  rfl

theorem agree_iff : ∀ (M V : List Bool) (ok : Bool),
    (M.foldl (fun s b => agreeStep (s, b)) (V, ok)).2 = true ↔
      (ok = true ∧ ∀ j : ℕ, (M[j]?).getD false = true → (V[j]?).getD true = true) := by
  intro M
  induction M with
  | nil => intro V ok; simp
  | cons b M ih =>
    intro V ok
    have step : (b :: M).foldl (fun s b => agreeStep (s, b)) (V, ok) =
        M.foldl (fun s b => agreeStep (s, b))
          ((headTail true V).2, ok && (!b || (headTail true V).1)) := rfl
    rw [step, ih]
    cases V with
    | nil => simp [headTail]
    | cons v V =>
      have hsplit : (∀ j : ℕ, ((b :: M)[j]?).getD false = true → ((v :: V)[j]?).getD true = true) ↔
          ((b = true → v = true) ∧ ∀ j : ℕ, (M[j]?).getD false = true → (V[j]?).getD true = true) := by
        constructor
        · intro h
          exact ⟨fun hb => h 0 hb, fun j hj => h (j + 1) hj⟩
        · rintro ⟨h0, h1⟩ j hj
          cases j with
          | zero => exact h0 hj
          | succ j => exact h1 j hj
      rw [hsplit]
      simp only [headTail]
      cases ok <;> cases b <;> cases v <;> simp

theorem decomp (m j : ℕ) (hj : j < m ^ 3) :
    j / m / m < m ∧ j / m % m < m ∧ j % m < m ∧ (j / m / m * m + j / m % m) * m + j % m = j := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hj
    · exact h
  refine ⟨?_, Nat.mod_lt _ hm, Nat.mod_lt _ hm, ?_⟩
  · have h : j < m * (m * m) := by
      calc j < m ^ 3 := hj
        _ = m * (m * m) := by ring
    exact Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul h)
  · rw [Nat.div_add_mod', Nat.div_add_mod']

theorem agree_of_sat (k : ℕ) (mask wl : List Bool) (hwl : wl.length = k)
    (hmask : mask.length = (2 * k) ^ 3)
    (h : ∀ i j l : ℕ, i < 2 * k → j < 2 * k → l < 2 * k →
      (mask[(i * (2 * k) + j) * (2 * k) + l]?).getD false = true →
      ((((wl[i / 2]?.getD false) ^^ decide (i % 2 = 1)) ||
        ((wl[j / 2]?.getD false) ^^ decide (j % 2 = 1))) ||
        ((wl[l / 2]?.getD false) ^^ decide (l % 2 = 1))) = true) :
    agree (cube (lits wl), mask) = true := by
  refine (agree_iff mask (cube (lits wl)) true).2 ⟨rfl, fun j hj => ?_⟩
  have hjlt : j < (2 * k) ^ 3 := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hj
    exact absurd hj (by decide)
  obtain ⟨h1, h2, h3, h4⟩ := decomp (2 * k) j hjlt
  have hc := cube_lits_get wl (j / (2 * k) / (2 * k)) (j / (2 * k) % (2 * k)) (j % (2 * k))
    (by rw [hwl]; exact h1) (by rw [hwl]; exact h2) (by rw [hwl]; exact h3)
  rw [hwl, h4] at hc
  rw [hc]
  exact h _ _ _ h1 h2 h3 (by rw [h4]; exact hj)

theorem parse_code (k : ℕ) (wl mask : List Bool) (hw : wl.length = k) :
    parse (delimit (List.replicate k false) ++ (wl ++ mask)) =
      (List.replicate k false, (wl, mask)) := by
  simp only [parse, R1CanonicalSplitMachine.split_delimit, List.tail_cons, List.length_replicate]
  rw [List.append_assoc, List.take_left' hw, List.drop_left' hw]

theorem parse_wlen (code : List Bool) : (parse code).2.1.length = (parse code).1.length := by
  simp [parse]

theorem evalFn_eq (code addr : List Bool) : evalFn (code, addr) =
    if agree (cube (lits (parse code).2.1), (parse code).2.2) then
      (((parse code).1 ++ true :: (parse code).2.2)[StreamingAddresses.index addr]?).getD false
    else true := rfl

def table (t : ℕ) (mask : List Bool) : List Bool :=
  (List.replicate (t ^ 4) false ++ true :: mask) ++
    (List.replicate (2 ^ (4 * t ^ 3 + 12)) false).drop
      (List.replicate (t ^ 4) false ++ true :: mask).length

theorem table_get (body : List Bool) (N i : ℕ) :
    ((body ++ (List.replicate N false).drop body.length)[i]?).getD false =
      (body[i]?).getD false := by
  by_cases h : i < body.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega : body.length ≤ i),
      List.drop_replicate, List.getElem?_replicate]
    split <;> rfl

theorem table_length (body : List Bool) (N : ℕ) (h : body.length ≤ N) :
    (body ++ (List.replicate N false).drop body.length).length = N := by
  simp only [List.length_append, List.length_drop, List.length_replicate]
  omega

theorem block_at (c : ℕ) (A : List Bool) :
    ((List.replicate c false ++ true :: A)[c]?).getD false = true := by
  have hl : (List.replicate c false).length = c := by simp
  rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]
  rfl

theorem block_lt (c i : ℕ) (A : List Bool) (h : i < c) :
    ((List.replicate c false ++ true :: A)[i]?).getD false = false := by
  have hl : (List.replicate c false).length = c := by simp
  rw [List.getElem?_append_left (by omega), List.getElem?_replicate, if_pos h]
  rfl

theorem block_gt (c j : ℕ) (A : List Bool) :
    ((List.replicate c false ++ true :: A)[c + 1 + j]?).getD false = (A[j]?).getD false := by
  have hl : (List.replicate c false).length = c := by simp
  have e : c + 1 + j - c = j + 1 := by omega
  rw [List.getElem?_append_right (by omega), hl, e, List.getElem?_cons_succ]

theorem first_true (c k N : ℕ) (A B : List Bool) (hk : k < N)
    (h : ∀ i, i < N → ((List.replicate c false ++ true :: A)[i]?).getD false =
      ((List.replicate k false ++ true :: B)[i]?).getD false) : c = k := by
  rcases Nat.lt_trichotomy c k with hlt | heq | hgt
  · have h1 := h c (by omega)
    rw [block_at, block_lt k c B hlt] at h1
    exact absurd h1 (by decide)
  · exact heq
  · have h1 := h k hk
    rw [block_lt c k A hgt, block_at] at h1
    exact absurd h1 (by decide)

theorem size_le (t : ℕ) (ht : 0 < t) : t ^ 4 + 1 + (2 * t ^ 4) ^ 3 ≤ 2 ^ (4 * t ^ 3 + 12) := by
  have hx : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
  have h1 : t ^ 3 < 2 ^ (t ^ 3) := Nat.lt_two_pow_self
  have h2 : (t ^ 3) ^ 4 ≤ (2 ^ (t ^ 3)) ^ 4 := Nat.pow_le_pow_left h1.le 4
  have h3 : (2 ^ (t ^ 3)) ^ 4 = 2 ^ (4 * t ^ 3) := by rw [← pow_mul, Nat.mul_comm]
  have h4 : 2 ^ (4 * t ^ 3 + 12) = 2 ^ (4 * t ^ 3) * 4096 := by rw [pow_add]; norm_num
  have h5 : t ^ 4 ≤ (t ^ 3) ^ 4 := Nat.pow_le_pow_left hx 4
  have h6 : (2 * t ^ 4) ^ 3 = 8 * (t ^ 3) ^ 4 := by ring
  have h7 : 0 < 2 ^ (4 * t ^ 3) := Nat.two_pow_pos _
  rw [h4, h6]
  rw [h3] at h2
  omega

theorem code_le (t : ℕ) (ht : 0 < t) :
    2 * t ^ 4 + 1 + (t ^ 4 + (2 * t ^ 4) ^ 3) ≤ (4 * t ^ 3 + 12 + 1) ^ 4 := by
  have hx : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
  have h5 : t ^ 4 ≤ (t ^ 3) ^ 4 := Nat.pow_le_pow_left hx 4
  have h6 : (2 * t ^ 4) ^ 3 = 8 * (t ^ 3) ^ 4 := by ring
  have h8 : (4 * t ^ 3 + 12 + 1) ^ 4 = 256 * (t ^ 3) ^ 4 +
      (3328 * (t ^ 3) ^ 3 + 16224 * (t ^ 3) ^ 2 + 35152 * t ^ 3 + 28561) := by ring
  rw [h6, h8]
  omega

theorem core (t : ℕ) (ht : 0 < t) (mask : List Bool) (hmask : mask.length = (2 * t ^ 4) ^ 3) :
    (table t mask).length = 2 ^ (4 * t ^ 3 + 12) ∧
      ((∃ w : ℕ → Bool, ∀ i j l : Fin (2 * t ^ 4),
          (mask[(i.val * (2 * t ^ 4) + j.val) * (2 * t ^ 4) + l.val]?).getD false = true →
            ((w (i.val / 2) ^^ decide (i.val % 2 = 1)) ||
              (w (j.val / 2) ^^ decide (j.val % 2 = 1)) ||
              (w (l.val / 2) ^^ decide (l.val % 2 = 1))) = true) ↔
        ∃ code : List Bool, code.length ≤ (4 * t ^ 3 + 12 + 1) ^ 4 ∧
          ∀ addr : List Bool, addr.length = 4 * t ^ 3 + 12 →
            evalFn (code, addr) =
              ((table t mask)[StreamingAddresses.index addr]?).getD false) := by
  have hk : 0 < t ^ 4 := pow_pos ht 4
  have hsize := size_le t ht
  have hbody : (List.replicate (t ^ 4) false ++ true :: mask).length =
      t ^ 4 + 1 + (2 * t ^ 4) ^ 3 := by
    simp only [List.length_append, List.length_replicate, List.length_cons, hmask]
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact table_length _ _ (by rw [hbody]; exact hsize)
  · rintro ⟨w, hw⟩
    have hp := parse_code (t ^ 4) ((List.range (t ^ 4)).map w) mask (by simp)
    have hwl : ∀ v, v < t ^ 4 → (((List.range (t ^ 4)).map w)[v]?).getD false = w v := by
      intro v hv
      simp [List.getElem?_map, List.getElem?_range hv]
    have hag : agree (cube (lits ((List.range (t ^ 4)).map w)), mask) = true := by
      apply agree_of_sat (t ^ 4) mask _ (by simp) hmask
      intro i j l hi hj hl hm
      rw [hwl (i / 2) (by omega), hwl (j / 2) (by omega), hwl (l / 2) (by omega)]
      exact hw ⟨i, hi⟩ ⟨j, hj⟩ ⟨l, hl⟩ hm
    refine ⟨delimit (List.replicate (t ^ 4) false) ++ ((List.range (t ^ 4)).map w ++ mask), ?_, ?_⟩
    · have hlen : (delimit (List.replicate (t ^ 4) false) ++
          ((List.range (t ^ 4)).map w ++ mask)).length =
          2 * t ^ 4 + 1 + (t ^ 4 + (2 * t ^ 4) ^ 3) := by
        simp only [List.length_append, length_delimit, List.length_replicate, List.length_map,
          List.length_range, hmask]
      rw [hlen]
      exact code_le t ht
    · intro addr _
      rw [evalFn_eq, hp]
      dsimp only
      rw [if_pos hag]
      exact (table_get _ _ _).symm
  · rintro ⟨code, -, hcode⟩
    have hev : ∀ i, i < 2 ^ (4 * t ^ 3 + 12) → ∃ addr : List Bool,
        StreamingAddresses.index addr = i ∧ evalFn (code, addr) =
          ((List.replicate (t ^ 4) false ++ true :: mask)[i]?).getD false := by
      intro i hi
      obtain ⟨addr, ⟨hlen, hidx⟩, -⟩ := StreamingAddresses.address_exists_unique _ i hi
      refine ⟨addr, hidx, ?_⟩
      rw [hcode addr hlen, hidx]
      exact table_get _ _ _
    have hag : agree (cube (lits (parse code).2.1), (parse code).2.2) = true := by
      by_contra hne
      obtain ⟨addr, -, h0⟩ := hev 0 (Nat.two_pow_pos _)
      rw [evalFn_eq, if_neg hne, block_lt (t ^ 4) 0 mask hk] at h0
      exact absurd h0 (by decide)
    have heq : ∀ i, i < 2 ^ (4 * t ^ 3 + 12) →
        (((parse code).1 ++ true :: (parse code).2.2)[i]?).getD false =
          ((List.replicate (t ^ 4) false ++ true :: mask)[i]?).getD false := by
      intro i hi
      obtain ⟨addr, hidx, h⟩ := hev i hi
      rw [evalFn_eq, if_pos hag, hidx] at h
      exact h
    obtain ⟨c, hc⟩ : ∃ c, (parse code).1 = List.replicate c false := ⟨_, rfl⟩
    have hck : c = t ^ 4 := by
      apply first_true c (t ^ 4) (2 ^ (4 * t ^ 3 + 12)) (parse code).2.2 mask (by omega)
      intro i hi
      rw [← hc]
      exact heq i hi
    have hwlen : (parse code).2.1.length = t ^ 4 := by
      rw [parse_wlen, hc, List.length_replicate, hck]
    have hM : ∀ j, j < (2 * t ^ 4) ^ 3 →
        ((parse code).2.2[j]?).getD false = (mask[j]?).getD false := by
      intro j hj
      have h1 := heq (t ^ 4 + 1 + j) (by omega)
      rw [hc, hck, block_gt, block_gt] at h1
      exact h1
    have hall := ((agree_iff (parse code).2.2 (cube (lits (parse code).2.1)) true).1 hag).2
    refine ⟨fun v => ((parse code).2.1[v]?).getD false, ?_⟩
    intro i j l hm
    have hidx : (i.val * (2 * t ^ 4) + j.val) * (2 * t ^ 4) + l.val < (2 * t ^ 4) ^ 3 := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hm
      exact absurd hm (by decide)
    have h2 := hall _ (by rw [hM _ hidx]; exact hm)
    have h3 := cube_lits_get (parse code).2.1 i.val j.val l.val (by rw [hwlen]; exact i.isLt)
      (by rw [hwlen]; exact j.isLt) (by rw [hwlen]; exact l.isLt)
    rw [hwlen] at h3
    rw [h3] at h2
    exact h2

end OMA.R3DenseCode

open ComplexityTheory BitstringEncoding OMA.PolyTimeLib OMA.R3DenseCode

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3.H2 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3.H2
  refine ⟨evalFn, encodeFn, evalFn_time, encodeFn_time, ?_⟩
  intro t ht mask hmask
  have e : encodeFn ((List.replicate t false, List.replicate (2 ^ (4 * t ^ 3 + 12)) false), mask) =
      (List.replicate (4 * t ^ 3 + 12) false, table t mask) := by
    simp only [encodeFn, table, List.length_replicate]
  simp only [e, List.length_replicate]
  exact core t ht mask hmask
