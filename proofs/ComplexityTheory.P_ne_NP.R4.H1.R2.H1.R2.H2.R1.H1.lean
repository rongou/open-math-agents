import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1
import Mathlib

-- Credit: @Zauberio
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean (via Left to Solve, Apache-2.0, @NotoriousPyro)

/-!
# Polynomial-Time RSA Trapdoor Decryption (`ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H1`)

We prove `Nonempty (TM2ComputableInPolyTime encDec id rsaDec)` by:
1. Reusing the Apache-2.0 `FinTM2` polynomial-time combinator library (`comp`, `pair`, `ite`,
   `iterate`, `iterate_bounded`, `not`, `append`, `cons`, `reverse`, `tail`) from merged
   `proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean` (credit: `@NotoriousPyro`).
2. Building canonical LSB-first binary arithmetic (`trim`, `leBits`, `addBits`, `subBits`,
   `mulBits`, `divModBits`, modular extended Euclidean algorithm `modGcdA` matching
   `(Nat.gcdA pub φ % φ).toNat`, and repeated-squaring modular exponentiation `modPowBits`)
   purely via `IsPolyTime` combinators and `isPolyTime_iterate_bounded`.
3. Composing `IsPolyTime rsaDec` with linear-time `FinTM2` input/output encoding adapters
   (`encDec → bitEncode` and `bitEncode → id`).
-/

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


end BoundedWitness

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


end WitnessMachinePrimitives

namespace CounterMachine
open ComplexityTheory BitstringEncoding Turing StateTransition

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



namespace RSADecComp
open Turing Turing.TM2.Stmt Computability StateTransition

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

lemma tm2_comp_poly {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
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

end RSADecComp


namespace RSADecAdapters

open ComplexityTheory BitstringEncoding Turing StateTransition

private lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

private lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

private lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

private def stk2 (s0 s1 : List Bool) : Fin 2 → List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1

private lemma stk2_upd0 (s0 s1 s0' : List Bool) :
    Function.update (stk2 s0 s1) 0 s0' = stk2 s0' s1 := by
  funext k; fin_cases k <;> rfl

private lemma stk2_upd1 (s0 s1 s1' : List Bool) :
    Function.update (stk2 s0 s1) 1 s1' = stk2 s0 s1' := by
  funext k; fin_cases k <;> rfl

/- ### 1. `isPolyTime_isEmpty` -/

private abbrev isEmptyTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  m
    | ⟨0, _⟩ =>
      .pop 0 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.push 1 (fun _ => false) (.goto fun _ => 1))
          (.push 1 (fun _ => true) (.load (fun _ => none) .halt)))
    | ⟨1, _⟩ =>
      .pop 0 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.goto fun _ => 1)
          (.load (fun _ => none) .halt))

private lemma isEmpty_drain (xs out : List Bool) (v : Option Bool) :
    ∃ n ≤ xs.length + 1,
      (flip bind isEmptyTM.step)^[n] (some ⟨some 1, v, stk2 xs out⟩) =
        some (haltList isEmptyTM out) := by
  induction xs generalizing v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change isEmptyTM.step ⟨some 1, v, stk2 [] out⟩ = some (haltList isEmptyTM out)
    simp only [FinTM2.step, TM2.step, isEmptyTM, TM2.stepAux, stk2, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, stk2_upd0]
    congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
  | cons x rest ih =>
    have h1 : isEmptyTM.step ⟨some 1, v, stk2 (x :: rest) out⟩ =
        some ⟨some 1, some x, stk2 rest out⟩ := by
      simp only [FinTM2.step, TM2.step, isEmptyTM, TM2.stepAux, stk2, List.head?_cons,
        List.tail_cons, Option.isSome_some, cond_true, stk2_upd0]; rfl
    have h2 := ih (some x)
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

theorem isPolyTime_isEmpty : IsPolyTime (fun l : List Bool => l.isEmpty) := by
  refine ⟨{
    tm := isEmptyTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun := fun l => Classical.choice (by
      change Nonempty (EvalsToInTime isEmptyTM.step
        (initList isEmptyTM (List.map id (bitEncode l)))
        (some (haltList isEmptyTM (List.map id (bitEncode l.isEmpty))))
        ((Polynomial.X + 2).eval (bitEncode l).length))
      simp only [List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
      have hinit : initList isEmptyTM (bitEncode l) = ⟨some 0, none, stk2 (bitEncode l) []⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      rw [hinit]
      cases l with
      | nil =>
        have hstep : isEmptyTM.step ⟨some 0, none, stk2 [] []⟩ =
            some (haltList isEmptyTM [true]) := by
          simp only [FinTM2.step, TM2.step, isEmptyTM, TM2.stepAux, stk2, List.head?_nil,
            List.tail_nil, Option.isSome_none, cond_false, stk2_upd0, stk2_upd1]
          congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
        exact ⟨⟨⟨1, hstep⟩, by simp⟩⟩
      | cons b rest =>
        have hbit : bitEncode (b :: rest) = true :: b :: false :: bitEncode rest := rfl
        rw [hbit]
        have h1 : isEmptyTM.step ⟨some 0, none, stk2 (true :: b :: false :: bitEncode rest) []⟩ =
            some ⟨some 1, some true, stk2 (b :: false :: bitEncode rest) [false]⟩ := by
          simp only [FinTM2.step, TM2.step, isEmptyTM, TM2.stepAux, stk2, List.head?_cons,
            List.tail_cons, Option.isSome_some, cond_true, stk2_upd0, stk2_upd1]; rfl
        have h2 := isEmpty_drain (b :: false :: bitEncode rest) [false] (some true)
        obtain ⟨n, hn, he⟩ := rIn_mono (m' := (true :: b :: false :: bitEncode rest).length + 2)
          (rIn_trans (rIn_single h1) h2) (by simp; omega)
        exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  }⟩

/- ### 2. `isPolyTime_headD` -/

private abbrev headDTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  m
    | ⟨0, _⟩ =>
      .pop 0 (fun _ _ => none)
        (.pop 0 (fun _ o => o)
          (.push 1 (fun o => o.getD false) (.goto fun _ => 1)))
    | ⟨1, _⟩ =>
      .pop 0 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.goto fun _ => 1)
          (.load (fun _ => none) .halt))

private lemma headD_drain (xs out : List Bool) (v : Option Bool) :
    ∃ n ≤ xs.length + 1,
      (flip bind headDTM.step)^[n] (some ⟨some 1, v, stk2 xs out⟩) =
        some (haltList headDTM out) := by
  induction xs generalizing v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change headDTM.step ⟨some 1, v, stk2 [] out⟩ = some (haltList headDTM out)
    simp only [FinTM2.step, TM2.step, headDTM, TM2.stepAux, stk2, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, stk2_upd0]
    congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
  | cons x rest ih =>
    have h1 : headDTM.step ⟨some 1, v, stk2 (x :: rest) out⟩ =
        some ⟨some 1, some x, stk2 rest out⟩ := by
      simp only [FinTM2.step, TM2.step, headDTM, TM2.stepAux, stk2, List.head?_cons,
        List.tail_cons, Option.isSome_some, cond_true, stk2_upd0]; rfl
    have h2 := ih (some x)
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

theorem isPolyTime_headD : IsPolyTime (fun l : List Bool => l.headD false) := by
  refine ⟨{
    tm := headDTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun := fun l => Classical.choice (by
      change Nonempty (EvalsToInTime headDTM.step
        (initList headDTM (List.map id (bitEncode l)))
        (some (haltList headDTM (List.map id (bitEncode (l.headD false)))))
        ((Polynomial.X + 2).eval (bitEncode l).length))
      simp only [List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
      have hinit : initList headDTM (bitEncode l) = ⟨some 0, none, stk2 (bitEncode l) []⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      rw [hinit]
      cases l with
      | nil =>
        have h1 : headDTM.step ⟨some 0, none, stk2 [] []⟩ =
            some ⟨some 1, none, stk2 [] [false]⟩ := by
          simp only [FinTM2.step, TM2.step, headDTM, TM2.stepAux, stk2, List.head?_nil,
            List.tail_nil, Option.getD_none, stk2_upd0, stk2_upd1]; rfl
        have h2 := headD_drain [] [false] none
        obtain ⟨n, hn, he⟩ := rIn_mono (m' := (bitEncode ([] : List Bool)).length + 2)
          (rIn_trans (rIn_single h1) h2) (by simp)
        exact ⟨⟨⟨n, he⟩, hn⟩⟩
      | cons b rest =>
        have hbit : bitEncode (b :: rest) = true :: b :: false :: bitEncode rest := rfl
        rw [hbit]
        have h1 : headDTM.step ⟨some 0, none, stk2 (true :: b :: false :: bitEncode rest) []⟩ =
            some ⟨some 1, some b, stk2 (false :: bitEncode rest) [b]⟩ := by
          simp only [FinTM2.step, TM2.step, headDTM, TM2.stepAux, stk2, List.head?_cons,
            List.tail_cons, Option.getD_some, stk2_upd0, stk2_upd1]; rfl
        have h2 := headD_drain (false :: bitEncode rest) [b] (some b)
        obtain ⟨n, hn, he⟩ := rIn_mono (m' := (true :: b :: false :: bitEncode rest).length + 2)
          (rIn_trans (rIn_single h1) h2) (by simp; omega)
        exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  }⟩

/- ### 3. `bitEncodeToId : TM2ComputableInPolyTime bitEncode id id` -/

private def stk3b (s0 s1 s2 : List Bool) : Fin 3 → List Bool
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2

private lemma stk3b_upd0 (s0 s1 s2 s0' : List Bool) :
    Function.update (stk3b s0 s1 s2) 0 s0' = stk3b s0' s1 s2 := by
  funext k; fin_cases k <;> rfl

private lemma stk3b_upd1 (s0 s1 s2 s1' : List Bool) :
    Function.update (stk3b s0 s1 s2) 1 s1' = stk3b s0 s1' s2 := by
  funext k; fin_cases k <;> rfl

private lemma stk3b_upd2 (s0 s1 s2 s2' : List Bool) :
    Function.update (stk3b s0 s1 s2) 2 s2' = stk3b s0 s1 s2' := by
  funext k; fin_cases k <;> rfl

private abbrev decodeIdTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  m
    | ⟨0, _⟩ =>
      .pop 0 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.pop 0 (fun _ o => o)
            (.pop 0 (fun o _ => o)
              (.push 1 (fun o => o.getD false) (.goto fun _ => 0))))
          (.load (fun _ => none) (.goto fun _ => 1)))
    | ⟨1, _⟩ =>
      .pop 1 (fun _ o => o)
        (.branch (fun o => o.isSome)
          (.push 2 (fun o => o.getD false) (.goto fun _ => 1))
          (.load (fun _ => none) .halt))

private lemma decodeId_phase0 (xs acc : List Bool) (v : Option Bool) :
    ∃ n ≤ xs.length + 1,
      (flip bind decodeIdTM.step)^[n] (some ⟨some 0, v, stk3b (bitEncode xs) acc []⟩) =
        some ⟨some 1, none, stk3b [] (xs.reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change decodeIdTM.step ⟨some 0, v, stk3b [] acc []⟩ = some ⟨some 1, none, stk3b [] acc []⟩
    simp only [FinTM2.step, TM2.step, decodeIdTM, TM2.stepAux, stk3b, List.head?_nil,
      List.tail_nil, Option.isSome_none, cond_false, stk3b_upd0]; rfl
  | cons b rest ih =>
    have hbit : bitEncode (b :: rest) = true :: b :: false :: bitEncode rest := rfl
    rw [hbit]
    have h1 : decodeIdTM.step ⟨some 0, v, stk3b (true :: b :: false :: bitEncode rest) acc []⟩ =
        some ⟨some 0, some b, stk3b (bitEncode rest) (b :: acc) []⟩ := by
      simp only [FinTM2.step, TM2.step, decodeIdTM, TM2.stepAux, stk3b, List.head?_cons,
        List.tail_cons, Option.isSome_some, cond_true, Option.getD_some, stk3b_upd0, stk3b_upd1]; rfl
    have h2 := ih (b :: acc) (some b)
    rw [show rest.reverse ++ b :: acc = (b :: rest).reverse ++ acc by simp] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma decodeId_phase1 (xs acc : List Bool) (v : Option Bool) :
    ∃ n ≤ xs.length + 1,
      (flip bind decodeIdTM.step)^[n] (some ⟨some 1, v, stk3b [] xs acc⟩) =
        some (haltList decodeIdTM (xs.reverse ++ acc)) := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change decodeIdTM.step ⟨some 1, v, stk3b [] [] acc⟩ = some (haltList decodeIdTM acc)
    simp only [FinTM2.step, TM2.step, decodeIdTM, TM2.stepAux, stk3b, List.head?_nil,
      List.tail_nil, Option.isSome_none, cond_false, stk3b_upd1]
    congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
  | cons b rest ih =>
    have h1 : decodeIdTM.step ⟨some 1, v, stk3b [] (b :: rest) acc⟩ =
        some ⟨some 1, some b, stk3b [] rest (b :: acc)⟩ := by
      simp only [FinTM2.step, TM2.step, decodeIdTM, TM2.stepAux, stk3b, List.head?_cons,
        List.tail_cons, Option.isSome_some, cond_true, Option.getD_some, stk3b_upd1, stk3b_upd2]; rfl
    have h2 := ih (b :: acc) (some b)
    rw [show rest.reverse ++ b :: acc = (b :: rest).reverse ++ acc by simp] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma bitEncode_list_len (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
    simp only [List.length_cons, ih]; omega

theorem bitEncodeToId_poly :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool) id id) := by
  refine ⟨{
    tm := decodeIdTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun := fun xs => Classical.choice (by
      change Nonempty (EvalsToInTime decodeIdTM.step
        (initList decodeIdTM (List.map id (bitEncode xs)))
        (some (haltList decodeIdTM (List.map id xs)))
        ((Polynomial.X + 2).eval (bitEncode xs).length))
      simp only [List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
      have hinit : initList decodeIdTM (bitEncode xs) = ⟨some 0, none, stk3b (bitEncode xs) [] []⟩ := by
        unfold initList; congr 1; funext k; fin_cases k <;> rfl
      rw [hinit]
      have h0 := decodeId_phase0 xs [] none
      have h1 := decodeId_phase1 xs.reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h0 h1
      have hle : (xs.length + 1) + (xs.length + 1) ≤ (bitEncode xs).length + 2 := by
        rw [bitEncode_list_len xs]; omega
      obtain ⟨n, hn, he⟩ := rIn_mono (m' := (bitEncode xs).length + 2)
        (rIn_trans h0 h1) hle
      exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  }⟩

/- ### 4. `encDecToBitEncode : TM2ComputableInPolyTime encDec bitEncode id` -/

private def encDec (q : List Bool × List Bool × List Bool × List Bool) : List (Option Bool) :=
  q.1.map some ++ [none] ++ q.2.1.map some ++ [none] ++
    q.2.2.1.map some ++ [none] ++ q.2.2.2.map some

private abbrev encGamma : Fin 3 → Type
  | ⟨0, _⟩ => Option Bool
  | ⟨1, _⟩ => Bool
  | ⟨2, _⟩ => Bool

private def stkEnc (s0 : List (Option Bool)) (s1 s2 : List Bool) : (k : Fin 3) → List (encGamma k)
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2

private lemma stkEnc_upd0 (s0 s0' : List (Option Bool)) (s1 s2 : List Bool) :
    Function.update (stkEnc s0 s1 s2) 0 s0' = stkEnc s0' s1 s2 := by
  funext k; fin_cases k <;> rfl

private lemma stkEnc_upd1 (s0 : List (Option Bool)) (s1 s1' s2 : List Bool) :
    Function.update (stkEnc s0 s1 s2) 1 s1' = stkEnc s0 s1' s2 := by
  funext k; fin_cases k <;> rfl

private lemma stkEnc_upd2 (s0 : List (Option Bool)) (s1 s2 s2' : List Bool) :
    Function.update (stkEnc s0 s1 s2) 2 s2' = stkEnc s0 s1 s2' := by
  funext k; fin_cases k <;> rfl

private def readFieldStmt (cur next : Fin 5) :
    TM2.Stmt encGamma (Fin 5) (Option (Option Bool)) :=
  .pop 0 (fun _ o => o)
    (.branch (fun v => match v with | some (some _) => true | _ => false)
      (.push 1 (fun _ => true)
        (.push 1 (fun _ => true)
          (.push 1 (fun _ => true)
            (.push 1 (fun v => match v with | some (some b) => b | _ => false)
              (.push 1 (fun _ => true)
                (.push 1 (fun _ => false) (.goto fun _ => cur)))))))
      (.push 1 (fun _ => false) (.goto fun _ => next)))

private abbrev encDecTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := encGamma
  Λ := Fin 5
  main := 0
  σ := Option (Option Bool)
  initialState := none
  m
    | ⟨0, _⟩ => readFieldStmt 0 1
    | ⟨1, _⟩ => readFieldStmt 1 2
    | ⟨2, _⟩ => readFieldStmt 2 3
    | ⟨3, _⟩ =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => match v with | some (some _) => true | _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun v => match v with | some (some b) => b | _ => false)
              (.push 1 (fun _ => false) (.goto fun _ => 3))))
          (.load (fun _ => none) (.goto fun _ => 4)))
    | ⟨4, _⟩ =>
      .pop 1 (fun _ o => o.map some)
        (.branch (fun v => v.isSome)
          (.push 2 (fun v => match v with | some (some b) => b | _ => false) (.goto fun _ => 4))
          (.load (fun _ => none) .halt))

private lemma delimit_bitEncode_cons (b : Bool) (xs : List Bool) :
    delimit (bitEncode (b :: xs)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode xs) := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private lemma encDec_readField (cur next : Fin 5) (hcur : encDecTM.m cur = readFieldStmt cur next)
    (xs : List Bool) (rest : List (Option Bool)) (acc : List Bool) (v : Option (Option Bool)) :
    ∃ n ≤ xs.length + 1,
      (flip bind encDecTM.step)^[n]
        (some ⟨some cur, v, stkEnc (xs.map some ++ [none] ++ rest) acc []⟩) =
        some ⟨some next, some none, stkEnc rest ((delimit (bitEncode xs)).reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change encDecTM.step ⟨some cur, v, stkEnc (none :: rest) acc []⟩ =
      some ⟨some next, some none, stkEnc rest (false :: acc) []⟩
    change some (TM2.stepAux (encDecTM.m cur) v (stkEnc (none :: rest) acc [])) = _
    rw [hcur]
    simp only [readFieldStmt, TM2.stepAux, stkEnc,
      List.head?_cons, List.tail_cons, cond_false, stkEnc_upd0, stkEnc_upd1]; rfl
  | cons b t ih =>
    have h1 : encDecTM.step ⟨some cur, v, stkEnc (some b :: (t.map some ++ [none] ++ rest)) acc []⟩ =
        some ⟨some cur, some (some b),
          stkEnc (t.map some ++ [none] ++ rest) (false :: true :: b :: true :: true :: true :: acc) []⟩ := by
      change some (TM2.stepAux (encDecTM.m cur) v (stkEnc (some b :: (t.map some ++ [none] ++ rest)) acc [])) = _
      rw [hcur]
      simp only [readFieldStmt, TM2.stepAux, stkEnc,
        List.head?_cons, List.tail_cons, cond_true, stkEnc_upd0, stkEnc_upd1]; rfl
    have h2 := ih (false :: true :: b :: true :: true :: true :: acc) (some (some b))
    have hcat : (delimit (bitEncode t)).reverse ++ false :: true :: b :: true :: true :: true :: acc =
        (delimit (bitEncode (b :: t))).reverse ++ acc := by
      rw [delimit_bitEncode_cons]
      simp [List.reverse_cons, List.append_assoc]
    rw [hcat] at h2
    have hres := rIn_mono (m' := (b :: t).length + 1) (rIn_trans (rIn_single h1) h2) (by simp; omega)
    exact hres

private lemma encDec_readLast (xs : List Bool) (acc : List Bool) (v : Option (Option Bool)) :
    ∃ n ≤ xs.length + 1,
      (flip bind encDecTM.step)^[n] (some ⟨some 3, v, stkEnc (xs.map some) acc []⟩) =
        some ⟨some 4, none, stkEnc [] ((bitEncode xs).reverse ++ acc) []⟩ := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change encDecTM.step ⟨some 3, v, stkEnc [] acc []⟩ = some ⟨some 4, none, stkEnc [] acc []⟩
    simp only [FinTM2.step, TM2.step, encDecTM, TM2.stepAux, stkEnc, List.head?_nil,
      List.tail_nil, cond_false, stkEnc_upd0]; rfl
  | cons b t ih =>
    have h1 : encDecTM.step ⟨some 3, v, stkEnc (some b :: t.map some) acc []⟩ =
        some ⟨some 3, some (some b), stkEnc (t.map some) (false :: b :: true :: acc) []⟩ := by
      simp only [FinTM2.step, TM2.step, encDecTM, TM2.stepAux, stkEnc, List.head?_cons,
        List.tail_cons, cond_true, stkEnc_upd0, stkEnc_upd1]; rfl
    have h2 := ih (false :: b :: true :: acc) (some (some b))
    have hcat : (bitEncode t).reverse ++ false :: b :: true :: acc =
        (bitEncode (b :: t)).reverse ++ acc := by
      change (bitEncode t).reverse ++ false :: b :: true :: acc =
        (true :: b :: false :: bitEncode t).reverse ++ acc
      simp [List.reverse_cons, List.append_assoc]
    rw [hcat] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

private lemma encDec_revOut (xs acc : List Bool) (v : Option (Option Bool)) :
    ∃ n ≤ xs.length + 1,
      (flip bind encDecTM.step)^[n] (some ⟨some 4, v, stkEnc [] xs acc⟩) =
        some (haltList encDecTM (xs.reverse ++ acc)) := by
  induction xs generalizing acc v with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    change encDecTM.step ⟨some 4, v, stkEnc [] [] acc⟩ = some (haltList encDecTM acc)
    simp only [FinTM2.step, TM2.step, encDecTM, TM2.stepAux, stkEnc, List.head?_nil,
      List.tail_nil, Option.map_none, Option.isSome_none, cond_false, stkEnc_upd1]
    congr 1; unfold haltList; congr 1; funext k; fin_cases k <;> rfl
  | cons b t ih =>
    have h1 : encDecTM.step ⟨some 4, v, stkEnc [] (b :: t) acc⟩ =
        some ⟨some 4, some (some b), stkEnc [] t (b :: acc)⟩ := by
      simp only [FinTM2.step, TM2.step, encDecTM, TM2.stepAux, stkEnc, List.head?_cons,
        List.tail_cons, Option.map_some, Option.isSome_some, cond_true, stkEnc_upd1, stkEnc_upd2]; rfl
    have h2 := ih (b :: acc) (some (some b))
    rw [show t.reverse ++ b :: acc = (b :: t).reverse ++ acc by simp] at h2
    exact rIn_mono (rIn_trans (rIn_single h1) h2) (by simp; omega)

theorem encDecToBitEncode_poly :
    Nonempty (TM2ComputableInPolyTime encDec
      (bitEncode : List Bool × List Bool × List Bool × List Bool → List Bool) id) := by
  refine ⟨{
    tm := encDecTM
    inputAlphabet := Equiv.refl (Option Bool)
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 7 * Polynomial.X + Polynomial.C 8
    outputsFun := fun q => Classical.choice (by
      rcases q with ⟨q1, q2, q3, q4⟩
      change Nonempty (EvalsToInTime encDecTM.step
        (initList encDecTM (List.map id (encDec (q1, q2, q3, q4))))
        (some (haltList encDecTM (List.map id (bitEncode (q1, q2, q3, q4)))))
        ((Polynomial.C 7 * Polynomial.X + Polynomial.C 8).eval (encDec (q1, q2, q3, q4)).length))
      simp only [List.map_id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      have hAssoc : encDec (q1, q2, q3, q4) =
          q1.map some ++ [none] ++ (q2.map some ++ [none] ++ (q3.map some ++ [none] ++ q4.map some)) := by
        simp [encDec, List.append_assoc]
      have hinit : initList encDecTM (encDec (q1, q2, q3, q4)) =
          ⟨some 0, none, stkEnc (q1.map some ++ [none] ++ (q2.map some ++ [none] ++ (q3.map some ++ [none] ++ q4.map some))) [] []⟩ := by
        rw [← hAssoc]; unfold initList; congr 1; funext k; fin_cases k <;> rfl
      rw [hinit]
      have h0 := encDec_readField 0 1 rfl q1 (q2.map some ++ [none] ++ (q3.map some ++ [none] ++ q4.map some)) [] none
      have h1 := encDec_readField 1 2 rfl q2 (q3.map some ++ [none] ++ q4.map some)
        ((delimit (bitEncode q1)).reverse ++ []) (some none)
      have h2 := encDec_readField 2 3 rfl q3 (q4.map some)
        ((delimit (bitEncode q2)).reverse ++ ((delimit (bitEncode q1)).reverse ++ [])) (some none)
      have h3 := encDec_readLast q4
        ((delimit (bitEncode q3)).reverse ++ ((delimit (bitEncode q2)).reverse ++ ((delimit (bitEncode q1)).reverse ++ [])))
        (some none)
      have hBe : bitEncode (q1, q2, q3, q4) =
          delimit (bitEncode q1) ++ delimit (bitEncode q2) ++ delimit (bitEncode q3) ++ bitEncode q4 := by
        change delimit (bitEncode q1) ++ (delimit (bitEncode q2) ++ (delimit (bitEncode q3) ++ bitEncode q4)) = _
        simp [List.append_assoc]
      have hRevEq : (bitEncode q4).reverse ++
          ((delimit (bitEncode q3)).reverse ++ ((delimit (bitEncode q2)).reverse ++ ((delimit (bitEncode q1)).reverse ++ []))) =
          (bitEncode (q1, q2, q3, q4)).reverse := by
        rw [hBe]
        simp [List.reverse_append, List.append_assoc]
      rw [hRevEq] at h3
      have h4 := encDec_revOut (bitEncode (q1, q2, q3, q4)).reverse [] none
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
      have hchain := rIn_trans (rIn_trans (rIn_trans (rIn_trans h0 h1) h2) h3) h4
      have hblen : ∀ xs : List Bool, (bitEncode xs).length = 3 * xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons b t ih =>
          change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
          simp only [List.length_cons, ih]; omega
      have hBeLen : (bitEncode (q1, q2, q3, q4)).length =
          6 * q1.length + 1 + (6 * q2.length + 1) + (6 * q3.length + 1) + 3 * q4.length := by
        rw [hBe]
        simp only [List.length_append, length_delimit, hblen]; omega
      have hEncLen : (encDec (q1, q2, q3, q4)).length =
          q1.length + q2.length + q3.length + q4.length + 3 := by
        simp [encDec]; omega
      obtain ⟨n, hn, he⟩ := rIn_mono (m' := 7 * (encDec (q1, q2, q3, q4)).length + 8)
        hchain (by rw [hBeLen, hEncLen]; omega)
      exact ⟨⟨⟨n, he⟩, hn⟩⟩)
  }⟩

end RSADecAdapters


namespace RSADecArith

open Computability

/- ## Pure LSB-first binary arithmetic on `List Bool` -/

def val : List Bool → ℕ :=
  List.foldr (fun b acc => 2 * acc + cond b 1 0) 0

@[simp] lemma val_nil : val [] = 0 := rfl
@[simp] lemma val_cons (b : Bool) (l : List Bool) :
    val (b :: l) = 2 * val l + cond b 1 0 := rfl

lemma val_append (l₁ l₂ : List Bool) :
    val (l₁ ++ l₂) = val l₁ + 2 ^ l₁.length * val l₂ := by
  induction l₁ with
  | nil => simp
  | cons b t ih =>
    simp only [List.cons_append, val_cons, ih, List.length_cons, pow_succ]
    ring

lemma val_lt_two_pow (l : List Bool) : val l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    cases b <;> simp only [val_cons, cond_false, cond_true, List.length_cons, pow_succ] <;> omega

lemma val_encodePosNum (n : PosNum) : val (encodePosNum n) = (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    change 2 * val (encodePosNum n) + 0 = _
    rw [ih, PosNum.cast_bit0]; omega
  | bit1 n ih =>
    change 2 * val (encodePosNum n) + 1 = _
    rw [ih, PosNum.cast_bit1]; omega

lemma val_encodeNat (n : ℕ) : val (encodeNat n) = n := by
  unfold encodeNat
  have hcast : ((n : Num) : ℕ) = n := by simp
  cases hn : (n : Num) with
  | zero =>
    rw [hn] at hcast
    have h0 : n = 0 := by simpa using hcast.symm
    subst h0; rfl
  | pos p =>
    simp only [encodeNum]
    rw [val_encodePosNum]
    rw [hn] at hcast
    simpa using hcast

/-- Canonical LSB-first representation: either empty or ends with `true`. -/
def Canonical (l : List Bool) : Prop :=
  l = [] ∨ l.getLastD false = true

private lemma getLastD_cons_ne {a : Bool} {l : List Bool} (h : l ≠ []) :
    (a :: l).getLastD false = l.getLastD false := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

lemma canonical_encodePosNum (p : PosNum) : (encodePosNum p).getLastD false = true := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    change (false :: encodePosNum p).getLastD false = true
    have hne : encodePosNum p ≠ [] := by
      cases p <;> simp [encodePosNum]
    rw [getLastD_cons_ne hne]
    exact ih
  | bit1 p ih =>
    change (true :: encodePosNum p).getLastD false = true
    have hne : encodePosNum p ≠ [] := by
      cases p <;> simp [encodePosNum]
    rw [getLastD_cons_ne hne]
    exact ih

lemma canonical_encodeNat (n : ℕ) : Canonical (encodeNat n) := by
  unfold encodeNat
  cases (n : Num) with
  | zero => left; rfl
  | pos p => right; exact canonical_encodePosNum p

lemma canonical_cons_inv {b : Bool} {l : List Bool} (h : Canonical (b :: l)) : Canonical l := by
  rcases h with h | h
  · cases h
  · cases l with
    | nil => left; rfl
    | cons c t =>
      right
      simpa using h

lemma canonical_nil_of_val_zero {l : List Bool} (hc : Canonical l) (hz : val l = 0) : l = [] := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | true => simp [val_cons] at hz
    | false =>
      simp only [val_cons, cond_false, add_zero] at hz
      have ht0 : val t = 0 := by omega
      have ht : t = [] := ih (canonical_cons_inv hc) ht0
      subst ht
      rcases hc with h | h <;> simp at h

lemma canonical_unique {l₁ l₂ : List Bool} (h₁ : Canonical l₁) (h₂ : Canonical l₂)
    (hv : val l₁ = val l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    exact (canonical_nil_of_val_zero h₂ hv.symm).symm
  | cons b₁ t₁ ih =>
    cases l₂ with
    | nil =>
      exact canonical_nil_of_val_zero h₁ hv
    | cons b₂ t₂ =>
      simp only [val_cons] at hv
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp at hv ⊢ <;> omega
      subst hb
      have ht : val t₁ = val t₂ := by
        cases b₁ <;> simp at hv <;> omega
      rw [ih (canonical_cons_inv h₁) (canonical_cons_inv h₂) ht]

lemma eq_encodeNat_of_canonical {l : List Bool} (hc : Canonical l) : l = encodeNat (val l) :=
  canonical_unique hc (canonical_encodeNat _) (val_encodeNat _).symm

lemma two_pow_pred_le_val_of_canonical {l : List Bool} (hc : Canonical l) (hne : l ≠ []) :
    2 ^ (l.length - 1) ≤ val l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons b t ih =>
    cases t with
    | nil =>
      rcases hc with h | h
      · cases h
      · simp at h; subst h; simp
    | cons c r =>
      have htne : c :: r ≠ [] := List.cons_ne_nil _ _
      have ht := ih (canonical_cons_inv hc) htne
      simp only [val_cons, List.length_cons, Nat.add_sub_cancel, pow_succ'] at ht ⊢
      cases b <;> simp <;> omega

lemma encodeNat_length_le {n k : ℕ} (h : n < 2 ^ k) : (encodeNat n).length ≤ k := by
  by_cases hne : encodeNat n = []
  · simp [hne]
  · have hge := two_pow_pred_le_val_of_canonical (canonical_encodeNat n) hne
    rw [val_encodeNat] at hge
    have hlt : 2 ^ ((encodeNat n).length - 1) < 2 ^ k := lt_of_le_of_lt hge h
    have hexp : (encodeNat n).length - 1 < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    have hpos : 0 < (encodeNat n).length := List.length_pos_of_ne_nil hne
    omega

lemma encodeNat_eq_nil_iff (n : ℕ) : encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h; have := val_encodeNat n; rw [h] at this; exact this.symm
  · rintro rfl; rfl

/- ### 1. `trim` -/

def dropFalseStep (l : List Bool) : List Bool :=
  if l.isEmpty then [] else if l.headD false then l else l.tail

def trim (l : List Bool) : List Bool :=
  (dropFalseStep^[l.length] l.reverse).reverse

lemma dropFalseStep_len_le (l : List Bool) : (dropFalseStep l).length ≤ l.length := by
  cases l with
  | nil => simp [dropFalseStep]
  | cons b t => cases b <;> simp [dropFalseStep]

lemma dropFalseStep_iter_len_le (k : ℕ) (l : List Bool) :
    (dropFalseStep^[k] l).length ≤ l.length := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (dropFalseStep_len_le l)

lemma trim_length_le (l : List Bool) : (trim l).length ≤ l.length := by
  unfold trim
  rw [List.length_reverse]
  exact (dropFalseStep_iter_len_le _ _).trans (by simp)

lemma dropFalseStep_val_rev (l : List Bool) : val (dropFalseStep l).reverse = val l.reverse := by
  cases l with
  | nil => simp [dropFalseStep]
  | cons b t =>
    cases b with
    | true => simp [dropFalseStep]
    | false =>
      simp [dropFalseStep, List.reverse_cons, val_append]

lemma dropFalseStep_iter_val_rev (k : ℕ) (l : List Bool) :
    val (dropFalseStep^[k] l).reverse = val l.reverse := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, dropFalseStep_val_rev]

lemma dropFalseStep_iter_head (k : ℕ) (l : List Bool) (hk : l.length ≤ k) :
    dropFalseStep^[k] l = [] ∨ (dropFalseStep^[k] l).headD false = true := by
  induction k generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; left; rfl
  | succ k ih =>
    cases l with
    | nil =>
      rw [Function.iterate_succ_apply]
      have : dropFalseStep [] = [] := rfl
      rw [this]
      exact ih [] (by simp)
    | cons b t =>
      cases b with
      | true =>
        have hfix : ∀ m, dropFalseStep^[m] (true :: t) = true :: t := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [Function.iterate_succ_apply]
            change dropFalseStep^[m] (true :: t) = _
            exact ihm
        right; rw [hfix]; rfl
      | false =>
        rw [Function.iterate_succ_apply]
        change dropFalseStep^[k] t = [] ∨ _
        exact ih t (by simp at hk; omega)

lemma canonical_trim (l : List Bool) : Canonical (trim l) := by
  unfold trim
  have h := dropFalseStep_iter_head l.length l.reverse (by simp)
  rcases h with h | h
  · left; simp [h]
  · right
    cases hEq : dropFalseStep^[l.length] l.reverse with
    | nil => rw [hEq] at h; simp at h
    | cons b t =>
      rw [hEq] at h
      simp only [List.headD_cons] at h
      subst h
      simp [List.reverse_cons]

lemma val_trim (l : List Bool) : val (trim l) = val l := by
  unfold trim
  rw [dropFalseStep_iter_val_rev, List.reverse_reverse]

lemma trim_eq_encodeNat (l : List Bool) : trim l = encodeNat (val l) := by
  rw [← val_trim l]
  exact eq_encodeNat_of_canonical (canonical_trim l)

/- ### 2. `leBits`, `ltBits`, `eqBits` -/

def leStep (s : List Bool × List Bool × Bool) : List Bool × List Bool × Bool :=
  (s.1.tail, s.2.1.tail,
    if s.1.headD false == s.2.1.headD false then s.2.2 else s.2.1.headD false)

def leBits (p : List Bool × List Bool) : Bool :=
  (leStep^[(p.1 ++ p.2).length] (p.1, p.2, true)).2.2

def ltBits (p : List Bool × List Bool) : Bool := !leBits (p.2, p.1)
def eqBits (p : List Bool × List Bool) : Bool := leBits p && leBits (p.2, p.1)

lemma leStep_iter_spec (k : ℕ) (a b : List Bool) (res : Bool)
    (ha : a.length ≤ k) (hb : b.length ≤ k) :
    (leStep^[k] (a, b, res)).2.2 = if val a = val b then res else decide (val a ≤ val b) := by
  induction k generalizing a b res with
  | zero =>
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha0; subst hb0; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    dsimp only [leStep]
    have ha' : a.tail.length ≤ k := by cases a <;> simp at ha ⊢ <;> omega
    have hb' : b.tail.length ≤ k := by cases b <;> simp at hb ⊢ <;> omega
    rw [ih a.tail b.tail _ ha' hb']
    have hvalA : val a = 2 * val a.tail + cond (a.headD false) 1 0 := by
      cases a <;> simp
    have hvalB : val b = 2 * val b.tail + cond (b.headD false) 1 0 := by
      cases b <;> simp
    rw [hvalA, hvalB]
    cases a.headD false <;> cases b.headD false <;> by_cases h : val a.tail = val b.tail
    · simp [h]
    · simp only [cond_false, add_zero, beq_self_eq_true, ↓reduceIte, h]
      have hne : 2 * val a.tail ≠ 2 * val b.tail := by omega
      simp only [hne, ↓reduceIte, decide_eq_decide]; omega
    · simp [h]
    · simp only [cond_false, cond_true, add_zero, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, h]
      have hne : 2 * val a.tail ≠ 2 * val b.tail + 1 := by omega
      simp only [hne, ↓reduceIte, decide_eq_decide]; omega
    · simp [h]
    · simp only [cond_true, cond_false, add_zero, beq_iff_eq, Bool.true_eq_false, ↓reduceIte, h]
      have hne : 2 * val a.tail + 1 ≠ 2 * val b.tail := by omega
      simp only [hne, ↓reduceIte, decide_eq_decide]; omega
    · simp [h]
    · simp only [cond_true, beq_self_eq_true, ↓reduceIte, h]
      have hne : 2 * val a.tail + 1 ≠ 2 * val b.tail + 1 := by omega
      simp only [hne, ↓reduceIte, decide_eq_decide]; omega

lemma leBits_eq (a b : List Bool) : leBits (a, b) = decide (val a ≤ val b) := by
  unfold leBits
  rw [leStep_iter_spec _ a b true (by simp) (by simp)]
  by_cases h : val a = val b <;> simp [h]

lemma ltBits_eq (a b : List Bool) : ltBits (a, b) = decide (val a < val b) := by
  unfold ltBits
  rw [leBits_eq]
  cases h : decide (val b ≤ val a) with
  | true =>
    have hle : val b ≤ val a := of_decide_eq_true h
    simp [show ¬(val a < val b) by omega]
  | false =>
    have hlt : ¬(val b ≤ val a) := of_decide_eq_false h
    simp [show val a < val b by omega]

lemma eqBits_eq (a b : List Bool) : eqBits (a, b) = decide (val a = val b) := by
  unfold eqBits
  rw [leBits_eq, leBits_eq]
  by_cases h : val a = val b
  · simp [h]
  · by_cases h1 : val a ≤ val b
    · have h2 : ¬(val b ≤ val a) := by omega
      simp [h, h1, h2]
    · simp [h, h1]

/- ### 3. `addBits` -/

def addStep (s : List Bool × List Bool × Bool × List Bool) :
    List Bool × List Bool × Bool × List Bool :=
  let ha := s.1.headD false
  let hb := s.2.1.headD false
  let c := s.2.2.1
  let sumBit := xor (xor ha hb) c
  let c' := (ha && hb) || (c && xor ha hb)
  (s.1.tail, s.2.1.tail, c', sumBit :: s.2.2.2)

def addBits (p : List Bool × List Bool) : List Bool :=
  trim (addStep^[(p.1 ++ p.2 ++ [true]).length] (p.1, p.2, false, [])).2.2.2.reverse

lemma fullAdder_eq (ha hb c : Bool) :
    cond ha 1 0 + cond hb 1 0 + cond c 1 0 =
      cond (xor (xor ha hb) c) 1 0 + 2 * cond ((ha && hb) || (c && xor ha hb)) 1 0 := by
  cases ha <;> cases hb <;> cases c <;> decide

lemma addStep_iter_spec (k : ℕ) (a b revAcc : List Bool) (c : Bool) :
    let fin := addStep^[k] (a, b, c, revAcc)
    fin.2.2.2.length = revAcc.length + k ∧
    fin.1 = a.drop k ∧
    fin.2.1 = b.drop k ∧
    (a.length < k ∧ b.length < k → fin.2.2.1 = false) ∧
    val fin.2.2.2.reverse + 2 ^ (revAcc.length + k) * (val fin.1 + val fin.2.1 + cond fin.2.2.1 1 0) =
      val revAcc.reverse + 2 ^ revAcc.length * (val a + val b + cond c 1 0) := by
  induction k generalizing a b revAcc c with
  | zero =>
    simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    dsimp only [addStep]
    set ha := a.headD false
    set hb := b.headD false
    set sb := xor (xor ha hb) c
    set c' := (ha && hb) || (c && xor ha hb)
    have hrec := ih a.tail b.tail (sb :: revAcc) c'
    dsimp only at hrec
    rcases hrec with ⟨hlen, hdropA, hdropB, hcFalse, hval⟩
    refine ⟨by simp [hlen]; omega, ?_, ?_, ?_, ?_⟩
    · rw [hdropA]; cases a <;> simp
    · rw [hdropB]; cases b <;> simp
    · intro ⟨hA, hB⟩
      by_cases hk0 : k = 0
      · subst hk0
        have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst ha0; subst hb0
        simp [ha, hb, c']
      · apply hcFalse
        constructor <;> (cases a <;> cases b <;> simp at hA hB ⊢ <;> omega)
    · have hvalA : val a = 2 * val a.tail + cond ha 1 0 := by cases a <;> simp [ha]
      have hvalB : val b = 2 * val b.tail + cond hb 1 0 := by cases b <;> simp [hb]
      have hfa := fullAdder_eq ha hb c
      have hrev : val (sb :: revAcc).reverse = val revAcc.reverse + 2 ^ revAcc.length * cond sb 1 0 := by
        rw [List.reverse_cons, val_append, List.length_reverse]
        simp [val_cons, mul_comm]
      have hexp : revAcc.length + (k + 1) = (sb :: revAcc).length + k := by simp; omega
      rw [hexp, hval, hrev, hvalA, hvalB]
      simp only [List.length_cons, pow_succ]
      have hfa2 : 2 ^ revAcc.length * (cond ha 1 0 + cond hb 1 0 + cond c 1 0) =
          2 ^ revAcc.length * (cond sb 1 0 + 2 * cond c' 1 0) := congrArg (2 ^ revAcc.length * ·) hfa
      linarith

lemma addBits_eq (a b : List Bool) : addBits (a, b) = encodeNat (val a + val b) := by
  unfold addBits
  rw [trim_eq_encodeNat]
  congr 1
  have hspec := addStep_iter_spec (a ++ b ++ [true]).length a b [] false
  dsimp only at hspec
  rcases hspec with ⟨_, hdropA, hdropB, hcFalse, hval⟩
  have hlenA : a.length < (a ++ b ++ [true]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  have hlenB : b.length < (a ++ b ++ [true]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  have hA0 : a.drop (a ++ b ++ [true]).length = [] := List.drop_eq_nil_of_le (by omega)
  have hB0 : b.drop (a ++ b ++ [true]).length = [] := List.drop_eq_nil_of_le (by omega)
  have hC0 := hcFalse ⟨hlenA, hlenB⟩
  rw [hdropA, hA0, hdropB, hB0, hC0] at hval
  simpa using hval

/- ### 4. `subBits` -/

def subStep (s : List Bool × List Bool × Bool × List Bool) :
    List Bool × List Bool × Bool × List Bool :=
  let ha := s.1.headD false
  let hb := s.2.1.headD false
  let bw := s.2.2.1
  let d := xor (xor ha hb) bw
  let bw' := (!ha && (hb || bw)) || (hb && bw)
  (s.1.tail, s.2.1.tail, bw', d :: s.2.2.2)

def subBits (p : List Bool × List Bool) : List Bool :=
  if leBits p then []
  else trim (subStep^[p.1.length] (p.1, p.2, false, [])).2.2.2.reverse

lemma fullSub_eq (ha hb bw : Bool) :
    cond ha 1 0 + 2 * cond ((!ha && (hb || bw)) || (hb && bw)) 1 0 =
      cond (xor (xor ha hb) bw) 1 0 + cond hb 1 0 + cond bw 1 0 := by
  cases ha <;> cases hb <;> cases bw <;> decide

lemma subStep_iter_spec (k : ℕ) (a b revAcc : List Bool) (bw : Bool) :
    let fin := subStep^[k] (a, b, bw, revAcc)
    fin.2.2.2.length = revAcc.length + k ∧
    fin.1 = a.drop k ∧
    val revAcc.reverse + 2 ^ revAcc.length * val a +
        2 ^ (revAcc.length + k) * (val fin.2.1 + cond fin.2.2.1 1 0) =
      val fin.2.2.2.reverse + 2 ^ (revAcc.length + k) * val fin.1 +
        2 ^ revAcc.length * (val b + cond bw 1 0) := by
  induction k generalizing a b revAcc bw with
  | zero =>
    simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    dsimp only [subStep]
    set ha := a.headD false
    set hb := b.headD false
    set d := xor (xor ha hb) bw
    set bw' := (!ha && (hb || bw)) || (hb && bw)
    have hrec := ih a.tail b.tail (d :: revAcc) bw'
    dsimp only at hrec
    rcases hrec with ⟨hlen, hdropA, hval⟩
    refine ⟨by simp [hlen]; omega, ?_, ?_⟩
    · rw [hdropA]; cases a <;> simp
    · have hvalA : val a = 2 * val a.tail + cond ha 1 0 := by cases a <;> simp [ha]
      have hvalB : val b = 2 * val b.tail + cond hb 1 0 := by cases b <;> simp [hb]
      have hfs := fullSub_eq ha hb bw
      have hrev : val (d :: revAcc).reverse = val revAcc.reverse + 2 ^ revAcc.length * cond d 1 0 := by
        rw [List.reverse_cons, val_append, List.length_reverse]
        simp [val_cons, mul_comm]
      have hexp : revAcc.length + (k + 1) = (d :: revAcc).length + k := by simp; omega
      rw [hexp]
      rw [hrev] at hval
      simp only [List.length_cons, pow_succ] at hval ⊢
      rw [hvalA, hvalB]
      have hfs2 : 2 ^ revAcc.length * (cond ha 1 0 + 2 * cond bw' 1 0) =
          2 ^ revAcc.length * (cond d 1 0 + cond hb 1 0 + cond bw 1 0) :=
        congrArg (2 ^ revAcc.length * ·) hfs
      linarith

lemma subBits_eq (a b : List Bool) : subBits (a, b) = encodeNat (val a - val b) := by
  unfold subBits
  rw [leBits_eq]
  by_cases hle : val a ≤ val b
  · simp only [hle, decide_true, ↓reduceIte, Nat.sub_eq_zero_of_le hle]; rfl
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [trim_eq_encodeNat]
    congr 1
    have hspec := subStep_iter_spec a.length a b [] false
    dsimp only at hspec
    rcases hspec with ⟨hlen, hdropA, hval⟩
    rw [hdropA, List.drop_length] at hval
    simp only [List.length_nil, zero_add, val_nil, List.reverse_nil, pow_zero, one_mul,
      cond_false, add_zero, mul_zero] at hval hlen
    have hlt := val_lt_two_pow (subStep^[a.length] (a, b, false, [])).2.2.2.reverse
    rw [List.length_reverse, hlen] at hlt
    have hrem0 : val (subStep^[a.length] (a, b, false, [])).2.1 +
        cond (subStep^[a.length] (a, b, false, [])).2.2.1 1 0 = 0 := by
      by_contra hne
      have hge1 : 1 ≤ val (subStep^[a.length] (a, b, false, [])).2.1 +
          cond (subStep^[a.length] (a, b, false, [])).2.2.1 1 0 := by omega
      have hmul : 2 ^ a.length ≤ 2 ^ a.length * (val (subStep^[a.length] (a, b, false, [])).2.1 +
          cond (subStep^[a.length] (a, b, false, [])).2.2.1 1 0) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hrem0, mul_zero, add_zero] at hval
    omega

/- ### 5. `mulBits` -/

def mulStep (s : List Bool × List Bool × List Bool) :
    List Bool × List Bool × List Bool :=
  if s.1.isEmpty then s
  else
    let acc' := if s.1.headD false then addBits (s.2.2, s.2.1) else s.2.2
    (s.1.tail, false :: s.2.1, acc')

def mulBits (p : List Bool × List Bool) : List Bool :=
  trim (mulStep^[p.1.length] (p.1, p.2, [])).2.2

lemma mulStep_nil (b acc : List Bool) : mulStep ([], b, acc) = ([], b, acc) := rfl

lemma mulStep_cons (bit : Bool) (t b acc : List Bool) :
    mulStep (bit :: t, b, acc) = (t, false :: b, if bit then addBits (acc, b) else acc) := rfl

lemma mulStep_iter_spec (k : ℕ) (a b acc : List Bool) :
    let fin := mulStep^[k] (a, b, acc)
    (a.length ≤ k → fin.1 = []) ∧
    val fin.2.2 + val fin.1 * val fin.2.1 = val acc + val a * val b := by
  induction k generalizing a b acc with
  | zero =>
    refine ⟨fun h => List.eq_nil_of_length_eq_zero (by simpa using h), by simp⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    cases a with
    | nil =>
      rw [mulStep_nil]
      have hrec := ih [] b acc
      exact ⟨fun _ => hrec.1 (by simp), hrec.2⟩
    | cons bit t =>
      rw [mulStep_cons]
      have hrec := ih t (false :: b) (if bit then addBits (acc, b) else acc)
      refine ⟨fun h => hrec.1 (by simp at h; omega), ?_⟩
      rw [hrec.2]
      cases bit with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, val_cons, cond_false, add_zero]
        ring
      | true =>
        simp only [↓reduceIte, addBits_eq, val_encodeNat, val_cons, cond_true, cond_false, add_zero]
        ring

lemma mulBits_eq (a b : List Bool) : mulBits (a, b) = encodeNat (val a * val b) := by
  unfold mulBits
  rw [trim_eq_encodeNat]
  congr 1
  have hspec := mulStep_iter_spec a.length a b []
  dsimp only at hspec
  rw [hspec.1 le_rfl] at hspec
  simpa using hspec.2

lemma mulStep_lengths (k : ℕ) (a b acc : List Bool) :
    let fin := mulStep^[k] (a, b, acc)
    fin.1.length ≤ a.length ∧
    fin.2.1.length ≤ b.length + k ∧
    fin.2.2.length ≤ max acc.length (b.length + k) + k := by
  induction k generalizing a b acc with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    cases a with
    | nil =>
      rw [mulStep_nil]
      have h := ih [] b acc
      exact ⟨h.1, by omega, by omega⟩
    | cons bit t =>
      rw [mulStep_cons]
      have h := ih t (false :: b) (if bit then addBits (acc, b) else acc)
      have haccLen : (if bit then addBits (acc, b) else acc).length ≤ max acc.length b.length + 1 := by
        cases bit with
        | false => simp; omega
        | true =>
          simp only [↓reduceIte, addBits_eq]
          have hlt : val acc + val b < 2 ^ (max acc.length b.length + 1) := by
            have h1 := val_lt_two_pow acc
            have h2 := val_lt_two_pow b
            have h1' : val acc < 2 ^ max acc.length b.length :=
              lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
            have h2' : val b < 2 ^ max acc.length b.length :=
              lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
            rw [pow_succ]; omega
          exact encodeNat_length_le hlt
      simp only [List.length_cons] at h ⊢
      exact ⟨by omega, by omega, by omega⟩

/- ### 6. `divModBits` -/

def divStep (s : List Bool × List Bool × List Bool × List Bool) :
    List Bool × List Bool × List Bool × List Bool :=
  if s.1.isEmpty then s
  else
    let r1 := trim (s.1.headD false :: s.2.2.2)
    if leBits (s.2.1, r1) then (s.1.tail, s.2.1, true :: s.2.2.1, subBits (r1, s.2.1))
    else (s.1.tail, s.2.1, false :: s.2.2.1, r1)

def divModBits (p : List Bool × List Bool) : List Bool × List Bool :=
  let b' := trim p.2
  if b'.isEmpty then ([], trim p.1)
  else
    let fin := divStep^[p.1.length] (p.1.reverse, b', [], [])
    (trim fin.2.2.1, trim fin.2.2.2)

lemma divStep_nil (b q r : List Bool) : divStep ([], b, q, r) = ([], b, q, r) := rfl

lemma divStep_cons (bit : Bool) (t b q r : List Bool) :
    divStep (bit :: t, b, q, r) =
      let r1 := trim (bit :: r)
      if leBits (b, r1) then (t, b, true :: q, subBits (r1, b))
      else (t, b, false :: q, r1) := rfl

lemma divStep_iter_spec (k : ℕ) (aRev b q r : List Bool) (hb : 0 < val b) (hr : val r < val b) :
    let fin := divStep^[k] (aRev, b, q, r)
    (aRev.length ≤ k → fin.1 = []) ∧
    fin.2.1 = b ∧
    val fin.2.2.2 < val b ∧
    (val fin.2.2.1 * val b + val fin.2.2.2) * 2 ^ fin.1.length + val fin.1.reverse =
      (val q * val b + val r) * 2 ^ aRev.length + val aRev.reverse := by
  induction k generalizing aRev q r with
  | zero =>
    refine ⟨fun h => List.eq_nil_of_length_eq_zero (by simpa using h), by simp, by simpa using hr, by simp⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    cases aRev with
    | nil =>
      rw [divStep_nil]
      have hrec := ih [] q r hr
      exact ⟨fun _ => hrec.1 (by simp), hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
    | cons bit t =>
      rw [divStep_cons]
      dsimp only
      have hrevCons : val (bit :: t).reverse = val t.reverse + 2 ^ t.length * cond bit 1 0 := by
        rw [List.reverse_cons, val_append, List.length_reverse]
        simp [val_cons, mul_comm]
      rw [leBits_eq, trim_eq_encodeNat, val_encodeNat]
      by_cases hge : val b ≤ val (bit :: r)
      · simp only [hge, decide_true, ↓reduceIte]
        have hr' : val (subBits (encodeNat (val (bit :: r)), b)) < val b := by
          rw [subBits_eq, val_encodeNat, val_encodeNat]
          simp only [val_cons] at hge ⊢
          cases bit <;> simp <;> omega
        have hrec := ih t (true :: q) (subBits (encodeNat (val (bit :: r)), b)) hr'
        refine ⟨fun h => hrec.1 (by simp at h; omega), hrec.2.1, hrec.2.2.1, ?_⟩
        rw [hrec.2.2.2, subBits_eq, val_encodeNat, val_encodeNat, hrevCons]
        simp only [val_cons, cond_true, List.length_cons, pow_succ] at hge ⊢
        have hsub : val b + (2 * val r + cond bit 1 0 - val b) = 2 * val r + cond bit 1 0 :=
          Nat.add_sub_of_le (by omega)
        have hstep : (2 * val q + 1) * val b + (2 * val r + cond bit 1 0 - val b) =
            2 * (val q * val b + val r) + cond bit 1 0 := by linarith
        rw [hstep]; ring
      · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hr' : val (encodeNat (val (bit :: r))) < val b := by
          rw [val_encodeNat]; omega
        have hrec := ih t (false :: q) (encodeNat (val (bit :: r))) hr'
        refine ⟨fun h => hrec.1 (by simp at h; omega), hrec.2.1, hrec.2.2.1, ?_⟩
        rw [hrec.2.2.2, val_encodeNat, hrevCons]
        simp only [val_cons, cond_false, add_zero, List.length_cons, pow_succ]
        nlinarith

lemma divModBits_eq (a b : List Bool) :
    divModBits (a, b) = (encodeNat (val a / val b), encodeNat (val a % val b)) := by
  unfold divModBits
  rw [trim_eq_encodeNat]
  by_cases hb0 : val b = 0
  · simp only [hb0, Nat.div_zero, Nat.mod_zero, trim_eq_encodeNat]
    rfl
  · have hne : encodeNat (val b) ≠ [] := by rw [ne_eq, encodeNat_eq_nil_iff]; exact hb0
    have hemp : (encodeNat (val b)).isEmpty = false := by cases h : encodeNat (val b) with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hbpos : 0 < val (encodeNat (val b)) := by rw [val_encodeNat]; omega
    have hspec := divStep_iter_spec a.length a.reverse (encodeNat (val b)) [] [] hbpos (by simpa using hbpos)
    dsimp only at hspec
    rw [hspec.1 (by simp), val_encodeNat] at hspec
    rcases hspec with ⟨_, _, hrLt, heq⟩
    simp only [List.length_nil, pow_zero, mul_one, List.reverse_nil, val_nil, add_zero, zero_mul,
      List.reverse_reverse, zero_add] at heq
    have hq : val (divStep^[a.length] (a.reverse, encodeNat (val b), [], [])).2.2.1 = val a / val b := by
      rw [← heq, mul_comm, Nat.mul_add_div (by omega : 0 < val b), Nat.div_eq_of_lt hrLt, add_zero]
    have hr : val (divStep^[a.length] (a.reverse, encodeNat (val b), [], [])).2.2.2 = val a % val b := by
      rw [← heq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrLt]
    rw [trim_eq_encodeNat, trim_eq_encodeNat, hq, hr]

lemma divStep_lengths (k : ℕ) (aRev b q r : List Bool) :
    let fin := divStep^[k] (aRev, b, q, r)
    fin.1.length ≤ aRev.length ∧
    fin.2.1.length = b.length ∧
    fin.2.2.1.length ≤ q.length + k ∧
    fin.2.2.2.length ≤ r.length + k := by
  induction k generalizing aRev q r with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    cases aRev with
    | nil =>
      rw [divStep_nil]
      have h := ih [] q r
      exact ⟨h.1, h.2.1, by omega, by omega⟩
    | cons bit t =>
      rw [divStep_cons]
      dsimp only
      have hr1 : (trim (bit :: r)).length ≤ r.length + 1 :=
        (trim_length_le _).trans (by simp)
      by_cases hc : leBits (b, trim (bit :: r)) = true
      · simp only [hc, ↓reduceIte]
        have hsub : (subBits (trim (bit :: r), b)).length ≤ r.length + 1 := by
          rw [subBits_eq]
          have hlt : val (trim (bit :: r)) - val b < 2 ^ (r.length + 1) := by
            have := val_lt_two_pow (trim (bit :: r))
            have hpow : 2 ^ (trim (bit :: r)).length ≤ 2 ^ (r.length + 1) :=
              Nat.pow_le_pow_right (by omega) hr1
            omega
          exact encodeNat_length_le hlt
        have h := ih t (true :: q) (subBits (trim (bit :: r), b))
        simp only [List.length_cons] at h ⊢
        exact ⟨by omega, h.2.1, by omega, by omega⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have h := ih t (false :: q) (trim (bit :: r))
        simp only [List.length_cons] at h ⊢
        exact ⟨by omega, h.2.1, by omega, by omega⟩

/- ### 7. `modGcdA` (modular extended Euclidean algorithm matching `Nat.gcdA pub φ % φ`) -/

def xgcdStep (st : List Bool × List Bool × List Bool × List Bool × List Bool) :
    List Bool × List Bool × List Bool × List Bool × List Bool :=
  let r := st.1
  let r' := st.2.1
  let s := st.2.2.1
  let s' := st.2.2.2.1
  let phi := st.2.2.2.2
  if (trim r).isEmpty || (trim phi).isEmpty then st
  else
    let dm := divModBits (r', r)
    let qMod := (divModBits (dm.1, phi)).2
    let qs := (divModBits (mulBits (qMod, s), phi)).2
    let sNew := if leBits (qs, s') then subBits (s', qs)
                else subBits (addBits (s', phi), qs)
    (dm.2, r, sNew, s, phi)

def modGcdA (p : List Bool × List Bool) : List Bool :=
  let pub := trim p.1
  let phi := trim p.2
  let init := (pub, phi, (divModBits ([true], phi)).2, [], phi)
  let fuel := p.1 ++ p.1 ++ p.2 ++ p.2 ++ [true, true, true, true]
  trim (xgcdStep^[fuel.length] init).2.2.2.1

lemma xgcdStep_lengths (k : ℕ) (r r' s s' phi : List Bool) :
    let fin := xgcdStep^[k] (r, r', s, s', phi)
    let M := max (max r.length r'.length) (max (max s.length s'.length) phi.length)
    fin.1.length ≤ M ∧ fin.2.1.length ≤ M ∧
    fin.2.2.1.length ≤ M ∧ fin.2.2.2.1.length ≤ M ∧ fin.2.2.2.2.length = phi.length := by
  induction k generalizing r r' s s' with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    dsimp only [xgcdStep]
    by_cases hstop : ((trim r).isEmpty || (trim phi).isEmpty) = true
    · simp only [hstop, ↓reduceIte]
      exact ih r r' s s'
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      have hneR : val r ≠ 0 := by
        intro hz
        have : (trim r).isEmpty = true := by rw [trim_eq_encodeNat, hz]; rfl
        simp [this] at hstop
      have hneP : val phi ≠ 0 := by
        intro hz
        have : (trim phi).isEmpty = true := by rw [trim_eq_encodeNat, hz]; rfl
        simp [this] at hstop
      have hdm : divModBits (r', r) = (encodeNat (val r' / val r), encodeNat (val r' % val r)) :=
        divModBits_eq r' r
      have hremLen : (divModBits (r', r)).2.length ≤ r.length := by
        rw [hdm]
        exact encodeNat_length_le ((Nat.mod_lt _ (by omega)).trans (val_lt_two_pow r))
      set qs := (divModBits (mulBits ((divModBits ((divModBits (r', r)).1, phi)).2, s), phi)).2
      have hqsLt : val qs < val phi := by
        simp only [qs, divModBits_eq, val_encodeNat]
        exact Nat.mod_lt _ (by omega)
      have hsNewLen : (if leBits (qs, s') then subBits (s', qs)
          else subBits (addBits (s', phi), qs)).length ≤ max s'.length phi.length := by
        rw [leBits_eq]
        by_cases hle : val qs ≤ val s'
        · simp only [hle, decide_true, ↓reduceIte, subBits_eq]
          have hlt : val s' - val qs < 2 ^ max s'.length phi.length :=
            lt_of_le_of_lt (Nat.sub_le _ _)
              (lt_of_lt_of_le (val_lt_two_pow s') (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
          exact encodeNat_length_le hlt
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, subBits_eq, addBits_eq,
            val_encodeNat]
          have hlt : val s' + val phi - val qs < 2 ^ max s'.length phi.length := by
            have h1 : val s' + val phi - val qs < val phi := by omega
            exact lt_of_lt_of_le (h1.trans (val_lt_two_pow phi))
              (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
          exact encodeNat_length_le hlt
      have hrec := ih (divModBits (r', r)).2 r
        (if leBits (qs, s') then subBits (s', qs) else subBits (addBits (s', phi), qs)) s
      dsimp only at hrec
      have hM : max (max (divModBits (r', r)).2.length r.length)
          (max (max (if leBits (qs, s') then subBits (s', qs) else subBits (addBits (s', phi), qs)).length s.length) phi.length) ≤
          max (max r.length r'.length) (max (max s.length s'.length) phi.length) := by
        omega
      exact ⟨hrec.1.trans hM, hrec.2.1.trans hM, hrec.2.2.1.trans hM, hrec.2.2.2.1.trans hM, hrec.2.2.2.2⟩

/-- Pure natural-number Euclidean step for termination counting. -/
def euclidStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then p else (p.2 % p.1, p.1)

lemma euclidStep_two_halves {a b : ℕ} (hle : a ≤ b) (h0 : a ≠ 0) (h1 : b % a ≠ 0) :
    2 * (euclidStep^[2] (a, b)).2 < b := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, euclidStep, h0, h1, ↓reduceIte]
  have hq : 1 ≤ b / a := Nat.div_pos hle (by omega)
  have hdiv := Nat.div_add_mod b a
  have hrem := Nat.mod_lt b (by omega : 0 < a)
  nlinarith

lemma euclidStep_le_after_one (a b : ℕ) :
    (euclidStep (a, b)).1 ≤ (euclidStep (a, b)).2 := by
  unfold euclidStep
  split_ifs with h
  · omega
  · exact le_of_lt (Nat.mod_lt b (by omega))

lemma euclidStep_term_of_le : ∀ (m : ℕ) (a b : ℕ), a ≤ b → b < 2 ^ m →
    (euclidStep^[2 * m] (a, b)).1 = 0 := by
  intro m
  induction m with
  | zero =>
    intro a b hle hlt
    have hb0 : b = 0 := by simp at hlt; omega
    have ha0 : a = 0 := by omega
    subst ha0; subst hb0; rfl
  | succ m ih =>
    intro a b hle hlt
    by_cases ha0 : a = 0
    · subst ha0
      have hfix : ∀ k, euclidStep^[k] (0, b) = (0, b) := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hfix]
    · by_cases hrem0 : b % a = 0
      · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply]
        simp only [euclidStep, ha0, ↓reduceIte, hrem0]
        have hfix : ∀ k, euclidStep^[k] (0, a) = (0, a) := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
        rw [hfix]
      · rw [show 2 * (m + 1) = 2 * m + 2 by omega, Function.iterate_add_apply]
        have hhalf := euclidStep_two_halves hle ha0 hrem0
        have hle2 : (euclidStep^[2] (a, b)).1 ≤ (euclidStep^[2] (a, b)).2 := by
          rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply']
          exact euclidStep_le_after_one _ _
        have hlt2 : (euclidStep^[2] (a, b)).2 < 2 ^ m := by
          rw [pow_succ'] at hlt; omega
        exact ih _ _ hle2 hlt2

lemma euclidStep_term (a b m : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    (euclidStep^[2 * m + 1] (a, b)).1 = 0 := by
  rw [Function.iterate_succ_apply]
  have hle := euclidStep_le_after_one a b
  have hlt : (euclidStep (a, b)).2 < 2 ^ m := by
    unfold euclidStep; split_ifs <;> assumption
  exact euclidStep_term_of_le m _ _ hle hlt

lemma euclidStep_zero_stay (k b : ℕ) : (euclidStep^[k] (0, b)).1 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

lemma xgcdStep_pair_eq (k : ℕ) (r r' s s' phi : List Bool) (hphi : 0 < val phi) :
    let fin := xgcdStep^[k] (r, r', s, s', phi)
    (val fin.1, val fin.2.1) = euclidStep^[k] (val r, val r') := by
  induction k generalizing r r' s s' with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    dsimp only [xgcdStep, euclidStep]
    have hphiNe : (trim phi).isEmpty = false := by
      rw [trim_eq_encodeNat]
      cases h : encodeNat (val phi) with
      | nil => exact absurd ((encodeNat_eq_nil_iff _).mp h) (by omega)
      | cons _ _ => rfl
    by_cases hr0 : val r = 0
    · have hrE : (trim r).isEmpty = true := by rw [trim_eq_encodeNat, hr0]; rfl
      simp only [hrE, Bool.true_or, ↓reduceIte, hr0]
      rw [ih r r' s s', hr0]
    · have hrE : (trim r).isEmpty = false := by
        rw [trim_eq_encodeNat]
        cases h : encodeNat (val r) with
        | nil => exact absurd ((encodeNat_eq_nil_iff _).mp h) hr0
        | cons _ _ => rfl
      simp only [hrE, hphiNe, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hr0]
      rw [ih, divModBits_eq, val_encodeNat]

lemma xgcdStep_mod_spec (k : ℕ) (r r' s s' phi : List Bool) (si ti si' ti' : ℤ)
    (hphi : 0 < val phi)
    (hs : (val s : ℤ) = si % (val phi : ℤ))
    (hs' : (val s' : ℤ) = si' % (val phi : ℤ))
    (hterm : val (xgcdStep^[k] (r, r', s, s', phi)).1 = 0) :
    (val (xgcdStep^[k] (r, r', s, s', phi)).2.2.2.1 : ℤ) =
      (Nat.xgcdAux (val r) si ti (val r') si' ti').2.1 % (val phi : ℤ) := by
  induction k generalizing r r' s s' si ti si' ti' with
  | zero =>
    simp only [Function.iterate_zero_apply] at hterm ⊢
    rw [hterm]
    have h0 : Nat.xgcdAux 0 si ti (val r') si' ti' = (val r', si', ti') := by
      unfold Nat.xgcdAux
      rw [Nat.strongRec]
    rw [h0]
    exact hs'
  | succ k ih =>
    simp only [Function.iterate_succ_apply] at hterm ⊢
    dsimp only [xgcdStep] at hterm ⊢
    have hphiNe : (trim phi).isEmpty = false := by
      rw [trim_eq_encodeNat]
      cases h : encodeNat (val phi) with
      | nil => exact absurd ((encodeNat_eq_nil_iff _).mp h) (by omega)
      | cons _ _ => rfl
    by_cases hr0 : val r = 0
    · have hrE : (trim r).isEmpty = true := by rw [trim_eq_encodeNat, hr0]; rfl
      simp only [hrE, Bool.true_or, ↓reduceIte] at hterm ⊢
      exact ih r r' s s' si ti si' ti' hs hs' hterm
    · have hrE : (trim r).isEmpty = false := by
        rw [trim_eq_encodeNat]
        cases h : encodeNat (val r) with
        | nil => exact absurd ((encodeNat_eq_nil_iff _).mp h) hr0
        | cons _ _ => rfl
      simp only [hrE, hphiNe, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hterm ⊢
      have hstep : Nat.xgcdAux (val r) si ti (val r') si' ti' =
          Nat.xgcdAux (val r' % val r) (si' - (val r' / val r : ℕ) * si)
            (ti' - (val r' / val r : ℕ) * ti) (val r) si ti := by
        rw [Nat.xgcdAux_rec (by omega : 0 < val r), Int.natCast_ediv]
      rw [hstep]
      set dm := divModBits (r', r)
      set qMod := (divModBits (dm.1, phi)).2
      set qs := (divModBits (mulBits (qMod, s), phi)).2
      set sNew := if leBits (qs, s') then subBits (s', qs) else subBits (addBits (s', phi), qs)
      have hdm_eq : dm = (encodeNat (val r' / val r), encodeNat (val r' % val r)) :=
        divModBits_eq r' r
      have hrem_val : val dm.2 = val r' % val r := by rw [hdm_eq, val_encodeNat]
      have hqs_val : (val qs : ℤ) = ((val r' / val r : ℕ) * si) % (val phi : ℤ) := by
        simp only [qs, qMod, hdm_eq, divModBits_eq, mulBits_eq, val_encodeNat]
        rw [Int.natCast_emod, Nat.cast_mul, Int.natCast_emod, hs, ← Int.mul_emod]
      have hsNew_val : (val sNew : ℤ) = (si' - (val r' / val r : ℕ) * si) % (val phi : ℤ) := by
        have hphi_pos_z : (0 : ℤ) < (val phi : ℤ) := by omega
        have hqs_lt : val qs < val phi := by
          simp only [qs, divModBits_eq, val_encodeNat]; exact Nat.mod_lt _ hphi
        have hs'_lt : val s' < val phi := by
          have : (val s' : ℤ) < (val phi : ℤ) := by
            rw [hs']; exact Int.emod_lt_of_pos _ hphi_pos_z
          omega
        dsimp only [sNew]
        rw [leBits_eq]
        have hmod_sub : (si' - (val r' / val r : ℕ) * si) % (val phi : ℤ) =
            ((val s' : ℤ) - (val qs : ℤ)) % (val phi : ℤ) := by
          rw [Int.sub_emod, hs', hqs_val, ← Int.sub_emod]
        rw [hmod_sub]
        by_cases hle : val qs ≤ val s'
        · simp only [hle, decide_true, ↓reduceIte, subBits_eq, val_encodeNat]
          rw [Nat.cast_sub hle]
          exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, subBits_eq, addBits_eq,
            val_encodeNat]
          have hle2 : val qs ≤ val s' + val phi := by omega
          rw [Nat.cast_sub hle2, Nat.cast_add]
          have hadd : ((val s' : ℤ) + (val phi : ℤ) - (val qs : ℤ)) =
              ((val s' : ℤ) - (val qs : ℤ)) + (val phi : ℤ) := by ring
          rw [hadd, ← Int.add_emod_right]
          exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      rw [← hrem_val]
      exact ih dm.2 r sNew s (si' - (val r' / val r : ℕ) * si) (ti' - (val r' / val r : ℕ) * ti)
        si ti hsNew_val hs hterm

lemma modGcdA_eq (pub phi : List Bool) (hphi : 0 < val phi) :
    modGcdA (pub, phi) = encodeNat ((Nat.gcdA (val pub) (val phi) % (val phi : ℤ)).toNat) := by
  unfold modGcdA
  rw [trim_eq_encodeNat]
  congr 1
  set init := (trim pub, trim phi, (divModBits ([true], trim phi)).2, [], trim phi)
  set fuel := pub ++ pub ++ phi ++ phi ++ [true, true, true, true]
  have hphi' : 0 < val (trim phi) := by rw [val_trim]; exact hphi
  have hterm : val (xgcdStep^[fuel.length] init).1 = 0 := by
    have hpair := xgcdStep_pair_eq fuel.length (trim pub) (trim phi)
      (divModBits ([true], trim phi)).2 [] (trim phi) hphi'
    have hfst : val (xgcdStep^[fuel.length] init).1 =
        (euclidStep^[fuel.length] (val pub, val phi)).1 := by
      have := congrArg Prod.fst hpair
      simpa [init, val_trim] using this
    rw [hfst]
    set m := pub.length + phi.length
    have ha : val pub < 2 ^ m :=
      lt_of_lt_of_le (val_lt_two_pow pub) (Nat.pow_le_pow_right (by omega) (by omega))
    have hb : val phi < 2 ^ m :=
      lt_of_lt_of_le (val_lt_two_pow phi) (Nat.pow_le_pow_right (by omega) (by omega))
    have hflen : fuel.length = (2 * m + 1) + 3 := by simp [fuel, m]; omega
    rw [hflen, add_comm, Function.iterate_add_apply]
    have h0 := euclidStep_term (val pub) (val phi) m ha hb
    cases hEq : euclidStep^[2 * m + 1] (val pub, val phi) with
    | mk u v =>
      rw [hEq] at h0; dsimp at h0; subst h0
      exact euclidStep_zero_stay 3 v
  have hs0 : (val (divModBits ([true], trim phi)).2 : ℤ) = (1 : ℤ) % (val (trim phi) : ℤ) := by
    rw [divModBits_eq, val_encodeNat, val_trim]
    have : val [true] = 1 := rfl
    rw [this]
    exact Int.natCast_emod 1 (val phi)
  have hs'0 : (val ([] : List Bool) : ℤ) = (0 : ℤ) % (val (trim phi) : ℤ) := by simp
  have hspec := xgcdStep_mod_spec fuel.length (trim pub) (trim phi)
    (divModBits ([true], trim phi)).2 [] (trim phi) 1 0 0 1 hphi' hs0 hs'0 hterm
  rw [val_trim, val_trim] at hspec
  have hnn : 0 ≤ Nat.gcdA (val pub) (val phi) % (val phi : ℤ) :=
    Int.emod_nonneg _ (by omega)
  have hgcd : Nat.gcdA (val pub) (val phi) = (Nat.xgcdAux (val pub) 1 0 (val phi) 0 1).2.1 := rfl
  rw [← hgcd] at hspec
  exact Int.ofNat.inj (by
    change (val (xgcdStep^[fuel.length] init).2.2.2.1 : ℤ) =
      (((Nat.gcdA (val pub) (val phi) % (val phi : ℤ)).toNat : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg hnn]
    exact hspec)

/- ### 8. `modPowBits` -/

def modPowStep (st : List Bool × List Bool × List Bool × List Bool) :
    List Bool × List Bool × List Bool × List Bool :=
  let eRem := st.1
  let base := st.2.1
  let acc := st.2.2.1
  let modN := st.2.2.2
  if eRem.isEmpty || (trim modN).isEmpty then st
  else
    let acc' := if eRem.headD false then (divModBits (mulBits (acc, base), modN)).2 else acc
    let base' := (divModBits (mulBits (base, base), modN)).2
    (eRem.tail, base', acc', modN)

def modPowBits (p : List Bool × List Bool × List Bool) : List Bool :=
  let y := p.1
  let priv := trim p.2.1
  let modN := trim p.2.2
  let init := (priv, (divModBits (y, modN)).2, (divModBits ([true], modN)).2, modN)
  trim (modPowStep^[priv.length] init).2.2.1

lemma modPowStep_nil (base acc modN : List Bool) :
    modPowStep ([], base, acc, modN) = ([], base, acc, modN) := rfl

lemma modPowStep_cons_ne (bit : Bool) (t base acc modN : List Bool)
    (hN : (trim modN).isEmpty = false) :
    modPowStep (bit :: t, base, acc, modN) =
      (t, (divModBits (mulBits (base, base), modN)).2,
       if bit then (divModBits (mulBits (acc, base), modN)).2 else acc, modN) := by
  cases bit <;> simp [modPowStep, hN]

lemma modPowStep_lengths (k : ℕ) (eRem base acc modN : List Bool) :
    let fin := modPowStep^[k] (eRem, base, acc, modN)
    let M := max (max eRem.length base.length) (max acc.length modN.length)
    fin.1.length ≤ M ∧ fin.2.1.length ≤ M ∧ fin.2.2.1.length ≤ M ∧ fin.2.2.2.length = modN.length := by
  induction k generalizing eRem base acc with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    dsimp only [modPowStep]
    by_cases hstop : (eRem.isEmpty || (trim modN).isEmpty) = true
    · simp only [hstop, ↓reduceIte]
      exact ih eRem base acc
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      have hneN : val modN ≠ 0 := by
        intro hz
        have : (trim modN).isEmpty = true := by rw [trim_eq_encodeNat, hz]; rfl
        simp [this] at hstop
      have hbase' : (divModBits (mulBits (base, base), modN)).2.length ≤ modN.length := by
        rw [divModBits_eq]
        exact encodeNat_length_le ((Nat.mod_lt _ (by omega)).trans (val_lt_two_pow modN))
      have hacc' : (if eRem.headD false then (divModBits (mulBits (acc, base), modN)).2 else acc).length ≤
          max acc.length modN.length := by
        cases eRem.headD false with
        | false => simp
        | true =>
          simp only [↓reduceIte, divModBits_eq]
          exact (encodeNat_length_le ((Nat.mod_lt _ (by omega)).trans (val_lt_two_pow modN))).trans
            (le_max_right _ _)
      have htail : eRem.tail.length ≤ eRem.length := by cases eRem <;> simp
      have hrec := ih eRem.tail (divModBits (mulBits (base, base), modN)).2
        (if eRem.headD false then (divModBits (mulBits (acc, base), modN)).2 else acc)
      dsimp only at hrec
      have hM : max (max eRem.tail.length (divModBits (mulBits (base, base), modN)).2.length)
          (max (if eRem.headD false then (divModBits (mulBits (acc, base), modN)).2 else acc).length modN.length) ≤
          max (max eRem.length base.length) (max acc.length modN.length) := by
        omega
      exact ⟨hrec.1.trans hM, hrec.2.1.trans hM, hrec.2.2.1.trans hM, hrec.2.2.2⟩

lemma modPowStep_iter_spec (k : ℕ) (eRem base acc modN : List Bool)
    (hN : 0 < val modN) (haccLt : val acc < val modN) :
    let fin := modPowStep^[k] (eRem, base, acc, modN)
    (eRem.length ≤ k → fin.1 = []) ∧
    val fin.2.2.1 < val modN ∧
    (val fin.2.2.1 * val fin.2.1 ^ val fin.1) % val modN =
      (val acc * val base ^ val eRem) % val modN := by
  induction k generalizing eRem base acc with
  | zero =>
    refine ⟨fun h => List.eq_nil_of_length_eq_zero (by simpa using h), by simpa using haccLt, by simp⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    have hNne : (trim modN).isEmpty = false := by
      rw [trim_eq_encodeNat]
      cases h : encodeNat (val modN) with
      | nil => exact absurd ((encodeNat_eq_nil_iff _).mp h) (by omega)
      | cons _ _ => rfl
    cases eRem with
    | nil =>
      rw [modPowStep_nil]
      have hrec := ih [] base acc haccLt
      exact ⟨fun _ => hrec.1 (by simp), hrec.2.1, hrec.2.2⟩
    | cons bit t =>
      rw [modPowStep_cons_ne bit t base acc modN hNne]
      set acc' := if bit then (divModBits (mulBits (acc, base), modN)).2 else acc
      set base' := (divModBits (mulBits (base, base), modN)).2
      have hacc'Lt : val acc' < val modN := by
        cases bit with
        | false => exact haccLt
        | true =>
          simp only [acc', ↓reduceIte, divModBits_eq, val_encodeNat]
          exact Nat.mod_lt _ hN
      have hrec := ih t base' acc' hacc'Lt
      refine ⟨fun h => hrec.1 (by simp at h; omega), hrec.2.1, ?_⟩
      rw [hrec.2.2]
      have hbase'_val : val base' = (val base * val base) % val modN := by
        simp only [base', divModBits_eq, mulBits_eq, val_encodeNat]
      have hpow : (val base' ^ val t) % val modN = (val base ^ (2 * val t)) % val modN := by
        rw [hbase'_val, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      cases bit with
      | false =>
        simp only [acc', Bool.false_eq_true, ↓reduceIte, val_cons, cond_false, add_zero]
        rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      | true =>
        have hacc'_val : val acc' = (val acc * val base) % val modN := by
          simp only [acc', ↓reduceIte, divModBits_eq, mulBits_eq, val_encodeNat]
        simp only [val_cons, cond_true]
        rw [Nat.mul_mod, hacc'_val, hpow, ← Nat.mul_mod]
        rw [Nat.mul_mod (val acc * val base % val modN), Nat.mod_mod, ← Nat.mul_mod]
        rw [mul_assoc, ← pow_succ']

lemma modPowBits_eq (y priv N : List Bool) (hN : 0 < val N) :
    modPowBits (y, priv, N) = encodeNat (val y ^ val priv % val N) := by
  unfold modPowBits
  rw [trim_eq_encodeNat]
  congr 1
  have hN' : 0 < val (trim N) := by rw [val_trim]; exact hN
  have hacc0 : val (divModBits ([true], trim N)).2 < val (trim N) := by
    rw [divModBits_eq, val_encodeNat]; exact Nat.mod_lt _ hN'
  have hspec := modPowStep_iter_spec (trim priv).length (trim priv)
    (divModBits (y, trim N)).2 (divModBits ([true], trim N)).2 (trim N) hN' hacc0
  dsimp only at hspec
  rcases hspec with ⟨hempty, hlt, hmod⟩
  rw [hempty le_rfl] at hmod
  simp only [val_nil, pow_zero, mul_one, val_trim] at hlt hmod
  rw [Nat.mod_eq_of_lt hlt] at hmod
  rw [hmod, divModBits_eq, divModBits_eq, val_encodeNat, val_encodeNat, val_trim]
  have h1 : val [true] = 1 := rfl
  rw [h1, Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

end RSADecArith

/- ## Polynomial-time combinator proofs for binary arithmetic and `rsaDec` -/

namespace RSADecPoly

open ComplexityTheory BitstringEncoding Turing StateTransition Computability
open OMA.PolyTimeLib OMA.R1BoundedIteration BoundedWitness PnpBitLists WitnessMachinePrimitives CounterMachine
open RSADecArith RSADecAdapters

private lemma bitEncode_list_bool_len (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
    simp only [List.length_cons, ih]; omega

private lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := by
  cases b <;> rfl

private lemma bitEncode_prod_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp [length_delimit]

/- ### Boolean combinators -/

lemma isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_const false)
  convert h using 1; funext ⟨a, b⟩; cases a <;> rfl

lemma isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    (isPolyTime_const true) isPolyTime_snd
  convert h using 1; funext ⟨a, b⟩; cases a <;> rfl

lemma isPolyTime_xor : IsPolyTime (fun p : Bool × Bool => xor p.1 p.2) := by
  have h := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    (isPolyTime_comp' isPolyTime_not isPolyTime_snd) isPolyTime_snd
  convert h using 1; funext ⟨a, b⟩; cases a <;> cases b <;> rfl

lemma isPolyTime_bool_eq : IsPolyTime (fun p : Bool × Bool => p.1 == p.2) := by
  have h := isPolyTime_ite (isPolyTime_fst : IsPolyTime (Prod.fst : Bool × Bool → Bool))
    isPolyTime_snd (isPolyTime_comp' isPolyTime_not isPolyTime_snd)
  convert h using 1; funext ⟨a, b⟩; cases a <;> cases b <;> rfl

/- ### 1. `trim` -/

lemma isPolyTime_dropFalseStep : IsPolyTime dropFalseStep := by
  unfold dropFalseStep
  exact isPolyTime_ite isPolyTime_isEmpty (isPolyTime_const [])
    (isPolyTime_ite isPolyTime_headD isPolyTime_id isPolyTime_tail)

lemma isPolyTime_trim : IsPolyTime trim := by
  have hiter := isPolyTime_iterate dropFalseStep isPolyTime_dropFalseStep 0 (fun l => by
    rw [bitEncode_list_bool_len, bitEncode_list_bool_len]
    have := dropFalseStep_len_le l; omega)
  have h := isPolyTime_comp' isPolyTime_reverse
    (isPolyTime_comp' hiter (isPolyTime_pair isPolyTime_reverse isPolyTime_id))
  exact h

/- ### 2. `leBits`, `ltBits`, `eqBits` -/

lemma isPolyTime_leStep : IsPolyTime leStep := by
  have h1 : IsPolyTime (fun s : List Bool × List Bool × Bool => s.1.tail) :=
    isPolyTime_comp' isPolyTime_tail isPolyTime_fst
  have h2 : IsPolyTime (fun s : List Bool × List Bool × Bool => s.2.1.tail) :=
    isPolyTime_comp' isPolyTime_tail (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have ha : IsPolyTime (fun s : List Bool × List Bool × Bool => s.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD isPolyTime_fst
  have hb : IsPolyTime (fun s : List Bool × List Bool × Bool => s.2.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have hres : IsPolyTime (fun s : List Bool × List Bool × Bool => s.2.2) :=
    isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have h3 := isPolyTime_ite (isPolyTime_comp' isPolyTime_bool_eq (isPolyTime_pair ha hb)) hres hb
  exact isPolyTime_pair h1 (isPolyTime_pair h2 h3)

lemma isPolyTime_leBits : IsPolyTime leBits := by
  have hiter := isPolyTime_iterate leStep isPolyTime_leStep 0 (fun ⟨a, b, r⟩ => by
    dsimp only [leStep]
    simp only [bitEncode_prod_len, bitEncode_list_bool_len, bitEncode_bool_len]
    have h1 : a.tail.length ≤ a.length := by cases a <;> simp
    have h2 : b.tail.length ≤ b.length := by cases b <;> simp
    omega)
  have hinit : IsPolyTime (fun p : List Bool × List Bool => (p.1, p.2, true)) :=
    isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd (isPolyTime_const true))
  have hrun := isPolyTime_comp' hiter (isPolyTime_pair hinit isPolyTime_append)
  have h := isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd isPolyTime_snd) hrun
  exact h

lemma isPolyTime_ltBits : IsPolyTime ltBits := by
  have h := isPolyTime_comp' isPolyTime_not (isPolyTime_comp' isPolyTime_leBits isPolyTime_swap)
  exact h

lemma isPolyTime_eqBits : IsPolyTime eqBits := by
  have h := isPolyTime_comp' isPolyTime_and
    (isPolyTime_pair isPolyTime_leBits (isPolyTime_comp' isPolyTime_leBits isPolyTime_swap))
  exact h

/- ### 3. `addBits` -/

lemma isPolyTime_addStep : IsPolyTime addStep := by
  let S := List Bool × List Bool × Bool × List Bool
  have ha : IsPolyTime (fun s : S => s.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD isPolyTime_fst
  have hb : IsPolyTime (fun s : S => s.2.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have hc : IsPolyTime (fun s : S => s.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hacc : IsPolyTime (fun s : S => s.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hxab := isPolyTime_comp' isPolyTime_xor (isPolyTime_pair ha hb)
  have hsum := isPolyTime_comp' isPolyTime_xor (isPolyTime_pair hxab hc)
  have hc' := isPolyTime_comp' isPolyTime_or
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_and (isPolyTime_pair ha hb))
      (isPolyTime_comp' isPolyTime_and (isPolyTime_pair hc hxab)))
  have h1 : IsPolyTime (fun s : S => s.1.tail) :=
    isPolyTime_comp' isPolyTime_tail isPolyTime_fst
  have h2 : IsPolyTime (fun s : S => s.2.1.tail) :=
    isPolyTime_comp' isPolyTime_tail (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have h4 := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair hsum hacc)
  exact isPolyTime_pair h1 (isPolyTime_pair h2 (isPolyTime_pair hc' h4))

lemma isPolyTime_addBits : IsPolyTime addBits := by
  have hiter := isPolyTime_iterate addStep isPolyTime_addStep 3 (fun ⟨a, b, c, acc⟩ => by
    dsimp only [addStep]
    simp only [bitEncode_prod_len, bitEncode_list_bool_len, bitEncode_bool_len, List.length_cons]
    have h1 : a.tail.length ≤ a.length := by cases a <;> simp
    have h2 : b.tail.length ≤ b.length := by cases b <;> simp
    omega)
  have hinit : IsPolyTime (fun p : List Bool × List Bool => (p.1, p.2, false, ([] : List Bool))) :=
    isPolyTime_pair isPolyTime_fst
      (isPolyTime_pair isPolyTime_snd (isPolyTime_pair (isPolyTime_const false) (isPolyTime_const [])))
  have hfuel : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2 ++ [true]) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair isPolyTime_append (isPolyTime_const [true]))
  have hrun := isPolyTime_comp' hiter (isPolyTime_pair hinit hfuel)
  have hrev := isPolyTime_comp' isPolyTime_reverse
    (isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)) hrun)
  have h := isPolyTime_comp' isPolyTime_trim hrev
  exact h

/- ### 4. `subBits` -/

lemma isPolyTime_subStep : IsPolyTime subStep := by
  let S := List Bool × List Bool × Bool × List Bool
  have ha : IsPolyTime (fun s : S => s.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD isPolyTime_fst
  have hb : IsPolyTime (fun s : S => s.2.1.headD false) :=
    isPolyTime_comp' isPolyTime_headD (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have hbw : IsPolyTime (fun s : S => s.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hacc : IsPolyTime (fun s : S => s.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hxab := isPolyTime_comp' isPolyTime_xor (isPolyTime_pair ha hb)
  have hd := isPolyTime_comp' isPolyTime_xor (isPolyTime_pair hxab hbw)
  have hbw' := isPolyTime_comp' isPolyTime_or
    (isPolyTime_pair
      (isPolyTime_comp' isPolyTime_and
        (isPolyTime_pair (isPolyTime_comp' isPolyTime_not ha)
          (isPolyTime_comp' isPolyTime_or (isPolyTime_pair hb hbw))))
      (isPolyTime_comp' isPolyTime_and (isPolyTime_pair hb hbw)))
  have h1 : IsPolyTime (fun s : S => s.1.tail) :=
    isPolyTime_comp' isPolyTime_tail isPolyTime_fst
  have h2 : IsPolyTime (fun s : S => s.2.1.tail) :=
    isPolyTime_comp' isPolyTime_tail (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have h4 := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair hd hacc)
  exact isPolyTime_pair h1 (isPolyTime_pair h2 (isPolyTime_pair hbw' h4))

lemma isPolyTime_subBits : IsPolyTime subBits := by
  have hiter := isPolyTime_iterate subStep isPolyTime_subStep 3 (fun ⟨a, b, bw, acc⟩ => by
    dsimp only [subStep]
    simp only [bitEncode_prod_len, bitEncode_list_bool_len, bitEncode_bool_len, List.length_cons]
    have h1 : a.tail.length ≤ a.length := by cases a <;> simp
    have h2 : b.tail.length ≤ b.length := by cases b <;> simp
    omega)
  have hinit : IsPolyTime (fun p : List Bool × List Bool => (p.1, p.2, false, ([] : List Bool))) :=
    isPolyTime_pair isPolyTime_fst
      (isPolyTime_pair isPolyTime_snd (isPolyTime_pair (isPolyTime_const false) (isPolyTime_const [])))
  have hrun := isPolyTime_comp' hiter (isPolyTime_pair hinit isPolyTime_fst)
  have hres := isPolyTime_comp' isPolyTime_trim
    (isPolyTime_comp' isPolyTime_reverse
      (isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)) hrun))
  exact isPolyTime_ite isPolyTime_leBits (isPolyTime_const []) hres

/- ### 5. `mulBits` -/

lemma isPolyTime_mulStep : IsPolyTime mulStep := by
  let S := List Bool × List Bool × List Bool
  have h1 : IsPolyTime (fun s : S => s.1) := isPolyTime_fst
  have h2 : IsPolyTime (fun s : S => s.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have h3 : IsPolyTime (fun s : S => s.2.2) := isPolyTime_comp' isPolyTime_snd isPolyTime_snd
  have hacc' := isPolyTime_ite (isPolyTime_comp' isPolyTime_headD h1)
    (isPolyTime_comp' isPolyTime_addBits (isPolyTime_pair h3 h2)) h3
  have hb' := isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const false) h2)
  have hbody := isPolyTime_pair (isPolyTime_comp' isPolyTime_tail h1) (isPolyTime_pair hb' hacc')
  exact isPolyTime_ite (isPolyTime_comp' isPolyTime_isEmpty h1) isPolyTime_id hbody

lemma isPolyTime_mulBits : IsPolyTime mulBits := by
  have hiter := isPolyTime_iterate_bounded mulStep isPolyTime_mulStep
    (Polynomial.C 4 * Polynomial.X) (fun ⟨⟨a, b, acc⟩, fuel⟩ i hi => by
      have hlen := mulStep_lengths i a b acc
      dsimp only at hlen hi
      rcases hEq : mulStep^[i] (a, b, acc) with ⟨a', b', c'⟩
      rw [hEq] at hlen
      dsimp only at hlen
      simp only [bitEncode_prod_len, bitEncode_list_bool_len, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hinit : IsPolyTime (fun p : List Bool × List Bool => (p.1, p.2, ([] : List Bool))) :=
    isPolyTime_pair isPolyTime_fst (isPolyTime_pair isPolyTime_snd (isPolyTime_const []))
  have hrun := isPolyTime_comp' hiter (isPolyTime_pair hinit isPolyTime_fst)
  have h := isPolyTime_comp' isPolyTime_trim
    (isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd isPolyTime_snd) hrun)
  exact h

/- ### 6. `divModBits` -/

lemma isPolyTime_divStep : IsPolyTime divStep := by
  let S := List Bool × List Bool × List Bool × List Bool
  have h1 : IsPolyTime (fun s : S => s.1) := isPolyTime_fst
  have h2 : IsPolyTime (fun s : S => s.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have h3 : IsPolyTime (fun s : S => s.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have h4 : IsPolyTime (fun s : S => s.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hr1 : IsPolyTime (fun s : S => trim (s.1.headD false :: s.2.2.2)) :=
    isPolyTime_comp' isPolyTime_trim
      (isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_comp' isPolyTime_headD h1) h4))
  have hcond := isPolyTime_comp' isPolyTime_leBits (isPolyTime_pair h2 hr1)
  have hthen := isPolyTime_pair (isPolyTime_comp' isPolyTime_tail h1)
    (isPolyTime_pair h2
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const true) h3))
        (isPolyTime_comp' isPolyTime_subBits (isPolyTime_pair hr1 h2))))
  have helse := isPolyTime_pair (isPolyTime_comp' isPolyTime_tail h1)
    (isPolyTime_pair h2
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_cons (isPolyTime_pair (isPolyTime_const false) h3)) hr1))
  exact isPolyTime_ite (isPolyTime_comp' isPolyTime_isEmpty h1) isPolyTime_id
    (isPolyTime_ite hcond hthen helse)

lemma isPolyTime_divModBits : IsPolyTime divModBits := by
  have hiter := isPolyTime_iterate_bounded divStep isPolyTime_divStep
    (Polynomial.C 3 * Polynomial.X) (fun ⟨⟨aRev, b, q, r⟩, fuel⟩ i hi => by
      have hlen := divStep_lengths i aRev b q r
      dsimp only at hlen hi
      rcases hEq : divStep^[i] (aRev, b, q, r) with ⟨a', b', q', r'⟩
      rw [hEq] at hlen
      dsimp only at hlen
      simp only [bitEncode_prod_len, bitEncode_list_bool_len, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hb' : IsPolyTime (fun p : List Bool × List Bool => trim p.2) :=
    isPolyTime_comp' isPolyTime_trim isPolyTime_snd
  have hinit : IsPolyTime (fun p : List Bool × List Bool =>
      (p.1.reverse, trim p.2, ([] : List Bool), ([] : List Bool))) :=
    isPolyTime_pair (isPolyTime_comp' isPolyTime_reverse isPolyTime_fst)
      (isPolyTime_pair hb' (isPolyTime_pair (isPolyTime_const []) (isPolyTime_const [])))
  have hfin := isPolyTime_comp' hiter (isPolyTime_pair hinit isPolyTime_fst)
  have hq := isPolyTime_comp' isPolyTime_trim
    (isPolyTime_comp' (isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)) hfin)
  have hr := isPolyTime_comp' isPolyTime_trim
    (isPolyTime_comp' (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)) hfin)
  have hzero : IsPolyTime (fun p : List Bool × List Bool => (([] : List Bool), trim p.1)) :=
    isPolyTime_pair (isPolyTime_const []) (isPolyTime_comp' isPolyTime_trim isPolyTime_fst)
  have h := isPolyTime_ite (isPolyTime_comp' isPolyTime_isEmpty hb') hzero (isPolyTime_pair hq hr)
  exact h

/- ### 7. `modGcdA` -/

lemma isPolyTime_xgcdStep : IsPolyTime xgcdStep := by
  let S := List Bool × List Bool × List Bool × List Bool × List Bool
  have hr : IsPolyTime (fun s : S => s.1) := isPolyTime_fst
  have hr' : IsPolyTime (fun s : S => s.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have hs : IsPolyTime (fun s : S => s.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hs' : IsPolyTime (fun s : S => s.2.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst
      (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd))
  have hphi : IsPolyTime (fun s : S => s.2.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd
      (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd))
  have hstop := isPolyTime_comp' isPolyTime_or
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_isEmpty (isPolyTime_comp' isPolyTime_trim hr))
      (isPolyTime_comp' isPolyTime_isEmpty (isPolyTime_comp' isPolyTime_trim hphi)))
  have hdm := isPolyTime_comp' isPolyTime_divModBits (isPolyTime_pair hr' hr)
  have hqMod := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst hdm) hphi))
  have hqs := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_mulBits (isPolyTime_pair hqMod hs)) hphi))
  have hsNew := isPolyTime_ite
    (isPolyTime_comp' isPolyTime_leBits (isPolyTime_pair hqs hs'))
    (isPolyTime_comp' isPolyTime_subBits (isPolyTime_pair hs' hqs))
    (isPolyTime_comp' isPolyTime_subBits
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_addBits (isPolyTime_pair hs' hphi)) hqs))
  have hbody := isPolyTime_pair (isPolyTime_comp' isPolyTime_snd hdm)
    (isPolyTime_pair hr (isPolyTime_pair hsNew (isPolyTime_pair hs hphi)))
  exact isPolyTime_ite hstop isPolyTime_id hbody

lemma isPolyTime_modGcdA : IsPolyTime modGcdA := by
  have hiter := isPolyTime_iterate_bounded xgcdStep isPolyTime_xgcdStep
    (Polynomial.C 5 * Polynomial.X) (fun ⟨⟨r, r', s, s', phi⟩, fuel⟩ i _ => by
      have hlen := xgcdStep_lengths i r r' s s' phi
      dsimp only at hlen
      rcases hEq : xgcdStep^[i] (r, r', s, s', phi) with ⟨r1, r2, s1, s2, p1⟩
      rw [hEq] at hlen
      dsimp only at hlen
      simp only [bitEncode_prod_len, bitEncode_list_bool_len, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hpub : IsPolyTime (fun p : List Bool × List Bool => trim p.1) :=
    isPolyTime_comp' isPolyTime_trim isPolyTime_fst
  have hphi : IsPolyTime (fun p : List Bool × List Bool => trim p.2) :=
    isPolyTime_comp' isPolyTime_trim isPolyTime_snd
  have hs0 := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits (isPolyTime_pair (isPolyTime_const [true]) hphi))
  have hinit := isPolyTime_pair hpub
    (isPolyTime_pair hphi (isPolyTime_pair hs0 (isPolyTime_pair (isPolyTime_const (α := List Bool × List Bool) ([] : List Bool)) hphi)))
  have hp1 : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.1) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair isPolyTime_fst isPolyTime_fst)
  have hp2 : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.1 ++ p.2) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair hp1 isPolyTime_snd)
  have hp3 : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.1 ++ p.2 ++ p.2) :=
    isPolyTime_comp' isPolyTime_append (isPolyTime_pair hp2 isPolyTime_snd)
  have hfuel : IsPolyTime (fun p : List Bool × List Bool => p.1 ++ p.1 ++ p.2 ++ p.2 ++ [true, true, true, true]) :=
    isPolyTime_comp' isPolyTime_append
      (isPolyTime_pair hp3 (isPolyTime_const [true, true, true, true]))
  have hfin := isPolyTime_comp' hiter (isPolyTime_pair hinit hfuel)
  have hs'fin := isPolyTime_comp'
    (isPolyTime_comp' isPolyTime_fst
      (isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd))) hfin
  have h := isPolyTime_comp' isPolyTime_trim hs'fin
  exact h

/- ### 8. `modPowBits` -/

lemma isPolyTime_modPowStep : IsPolyTime modPowStep := by
  let S := List Bool × List Bool × List Bool × List Bool
  have he : IsPolyTime (fun s : S => s.1) := isPolyTime_fst
  have hb : IsPolyTime (fun s : S => s.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have ha : IsPolyTime (fun s : S => s.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hN : IsPolyTime (fun s : S => s.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hstop := isPolyTime_comp' isPolyTime_or
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_isEmpty he)
      (isPolyTime_comp' isPolyTime_isEmpty (isPolyTime_comp' isPolyTime_trim hN)))
  have ha' := isPolyTime_ite (isPolyTime_comp' isPolyTime_headD he)
    (isPolyTime_comp' isPolyTime_snd
      (isPolyTime_comp' isPolyTime_divModBits
        (isPolyTime_pair (isPolyTime_comp' isPolyTime_mulBits (isPolyTime_pair ha hb)) hN)))
    ha
  have hb' := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits
      (isPolyTime_pair (isPolyTime_comp' isPolyTime_mulBits (isPolyTime_pair hb hb)) hN))
  have hbody := isPolyTime_pair (isPolyTime_comp' isPolyTime_tail he)
    (isPolyTime_pair hb' (isPolyTime_pair ha' hN))
  exact isPolyTime_ite hstop isPolyTime_id hbody

lemma isPolyTime_modPowBits : IsPolyTime modPowBits := by
  have hiter := isPolyTime_iterate_bounded modPowStep isPolyTime_modPowStep
    (Polynomial.C 4 * Polynomial.X) (fun ⟨⟨eRem, base, acc, modN⟩, fuel⟩ i _ => by
      have hlen := modPowStep_lengths i eRem base acc modN
      dsimp only at hlen
      rcases hEq : modPowStep^[i] (eRem, base, acc, modN) with ⟨e', b', a', n'⟩
      rw [hEq] at hlen
      dsimp only at hlen
      simp only [bitEncode_prod_len, bitEncode_list_bool_len, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega)
  let P := List Bool × List Bool × List Bool
  have hy : IsPolyTime (fun p : P => p.1) := isPolyTime_fst
  have hpriv : IsPolyTime (fun p : P => trim p.2.1) :=
    isPolyTime_comp' isPolyTime_trim (isPolyTime_comp' isPolyTime_fst isPolyTime_snd)
  have hN : IsPolyTime (fun p : P => trim p.2.2) :=
    isPolyTime_comp' isPolyTime_trim (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hb0 := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits (isPolyTime_pair hy hN))
  have ha0 := isPolyTime_comp' isPolyTime_snd
    (isPolyTime_comp' isPolyTime_divModBits (isPolyTime_pair (isPolyTime_const [true]) hN))
  have hinit := isPolyTime_pair hpriv (isPolyTime_pair hb0 (isPolyTime_pair ha0 hN))
  have hfin := isPolyTime_comp' hiter (isPolyTime_pair hinit hpriv)
  have hafin := isPolyTime_comp'
    (isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)) hfin
  have h := isPolyTime_comp' isPolyTime_trim hafin
  exact h

/- ### 9. `rsaDecBits` -/

def rsaDecBits (q : List Bool × List Bool × List Bool × List Bool) : List Bool :=
  let N := q.1
  let pub := q.2.1
  let y := q.2.2.1
  let d := q.2.2.2
  let dm := divModBits (N, d)
  if ltBits ([true], d) && ltBits (d, N) && dm.2.isEmpty then
    let phi := mulBits (subBits (d, [true]), subBits (dm.1, [true]))
    let priv := modGcdA (pub, phi)
    modPowBits (y, priv, N)
  else []

lemma isPolyTime_rsaDecBits : IsPolyTime rsaDecBits := by
  let Q := List Bool × List Bool × List Bool × List Bool
  have hN : IsPolyTime (fun q : Q => q.1) := isPolyTime_fst
  have hpub : IsPolyTime (fun q : Q => q.2.1) := isPolyTime_comp' isPolyTime_fst isPolyTime_snd
  have hy : IsPolyTime (fun q : Q => q.2.2.1) :=
    isPolyTime_comp' isPolyTime_fst (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hd : IsPolyTime (fun q : Q => q.2.2.2) :=
    isPolyTime_comp' isPolyTime_snd (isPolyTime_comp' isPolyTime_snd isPolyTime_snd)
  have hdm := isPolyTime_comp' isPolyTime_divModBits (isPolyTime_pair hN hd)
  have hc1 := isPolyTime_comp' isPolyTime_ltBits (isPolyTime_pair (isPolyTime_const [true]) hd)
  have hc2 := isPolyTime_comp' isPolyTime_ltBits (isPolyTime_pair hd hN)
  have hc3 := isPolyTime_comp' isPolyTime_isEmpty (isPolyTime_comp' isPolyTime_snd hdm)
  have hcond := isPolyTime_comp' isPolyTime_and
    (isPolyTime_pair (isPolyTime_comp' isPolyTime_and (isPolyTime_pair hc1 hc2)) hc3)
  have hphi := isPolyTime_comp' isPolyTime_mulBits
    (isPolyTime_pair
      (isPolyTime_comp' isPolyTime_subBits (isPolyTime_pair hd (isPolyTime_const [true])))
      (isPolyTime_comp' isPolyTime_subBits
        (isPolyTime_pair (isPolyTime_comp' isPolyTime_fst hdm) (isPolyTime_const [true]))))
  have hpriv := isPolyTime_comp' isPolyTime_modGcdA (isPolyTime_pair hpub hphi)
  have hpow := isPolyTime_comp' isPolyTime_modPowBits
    (isPolyTime_pair hy (isPolyTime_pair hpriv hN))
  exact isPolyTime_ite hcond hpow (isPolyTime_const [])

lemma rsaDecBits_eq (q : List Bool × List Bool × List Bool × List Bool) :
    rsaDecBits q =
      let N := val q.1
      let pub := val q.2.1
      let y := val q.2.2.1
      let d := val q.2.2.2
      if 1 < d ∧ d < N ∧ d ∣ N then
        let φ := (d - 1) * (N / d - 1)
        let priv := (Nat.gcdA pub φ % (φ : ℤ)).toNat
        encodeNat (y ^ priv % N)
      else [] := by
  rcases q with ⟨q1, q2, q3, q4⟩
  unfold rsaDecBits
  simp only [divModBits_eq, ltBits_eq]
  have h1 : val [true] = 1 := rfl
  rw [h1]
  have hemp : (encodeNat (val q1 % val q4)).isEmpty = decide (val q4 ∣ val q1) := by
    by_cases hdvd : val q4 ∣ val q1
    · have h0 : val q1 % val q4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp only [hdvd, decide_true, h0]; rfl
    · have hne : val q1 % val q4 ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      have hne' : encodeNat (val q1 % val q4) ≠ [] := by
        rw [ne_eq, encodeNat_eq_nil_iff]; exact hne
      cases h : encodeNat (val q1 % val q4) with
      | nil => exact absurd h hne'
      | cons _ _ => simp [hdvd]
  rw [hemp]
  by_cases hcond : 1 < val q4 ∧ val q4 < val q1 ∧ val q4 ∣ val q1
  · rcases hcond with ⟨h1d, hdN, hdvd⟩
    simp only [h1d, hdN, hdvd, decide_true, Bool.and_self, ↓reduceIte, and_self]
    have hdiv_ge2 : 2 ≤ val q1 / val q4 := by
      rcases hdvd with ⟨k, hk⟩
      have hk_eq : val q1 / val q4 = k := by rw [hk, Nat.mul_div_cancel_left _ (by omega)]
      rw [hk_eq]
      by_contra hlt
      have : k ≤ 1 := by omega
      have : val q1 ≤ val q4 := by rw [hk]; nlinarith
      omega
    have hphi_pos : 0 < (val q4 - 1) * (val q1 / val q4 - 1) :=
      Nat.mul_pos (by omega) (by omega)
    have hphi_eq : mulBits (subBits (q4, [true]), subBits (encodeNat (val q1 / val q4), [true])) =
        encodeNat ((val q4 - 1) * (val q1 / val q4 - 1)) := by
      rw [mulBits_eq, subBits_eq, subBits_eq, val_encodeNat, val_encodeNat, val_encodeNat, h1]
    rw [hphi_eq]
    have hphi_val : 0 < val (encodeNat ((val q4 - 1) * (val q1 / val q4 - 1))) := by
      rw [val_encodeNat]; exact hphi_pos
    rw [modGcdA_eq _ _ hphi_val, val_encodeNat]
    rw [modPowBits_eq _ _ _ (by omega), val_encodeNat]
  · have hb : (decide (1 < val q4) && decide (val q4 < val q1) && decide (val q4 ∣ val q1)) = false := by
      by_contra ht
      have ht' : (decide (1 < val q4) && decide (val q4 < val q1) && decide (val q4 ∣ val q1)) = true := by
        cases h : (decide (1 < val q4) && decide (val q4 < val q1) && decide (val q4 ∣ val q1)) <;> simp_all
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht'
      exact hcond ⟨ht'.1.1, ht'.1.2, ht'.2⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hcond]

end RSADecPoly


/- Final assembly of OMA.solution -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1.H1 := by
  have hbits : ComplexityTheory.IsPolyTime RSADecPoly.rsaDecBits := RSADecPoly.isPolyTime_rsaDecBits
  have heq : RSADecPoly.rsaDecBits = fun q : List Bool × List Bool × List Bool × List Bool =>
      let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
      let N := val q.1
      let pub := val q.2.1
      let y := val q.2.2.1
      let d := val q.2.2.2
      if 1 < d ∧ d < N ∧ d ∣ N then
        let φ := (d - 1) * (N / d - 1)
        let priv := (Nat.gcdA pub φ % (φ : ℤ)).toNat
        Computability.encodeNat (y ^ priv % N)
      else [] := by
    funext q
    exact RSADecPoly.rsaDecBits_eq q
  rw [heq] at hbits
  obtain ⟨hEnc⟩ := RSADecAdapters.encDecToBitEncode_poly
  obtain ⟨hDec⟩ := hbits
  obtain ⟨hOut⟩ := RSADecAdapters.bitEncodeToId_poly
  obtain ⟨h1⟩ := RSADecComp.tm2_comp_poly hEnc hDec
  obtain ⟨h2⟩ := RSADecComp.tm2_comp_poly h1 hOut
  exact ⟨h2⟩
