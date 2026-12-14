-- Credit: @henry200803
import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Num.Lemmas

namespace Erdos78PolyTimePad

open Computability Turing ComplexityTheory BitstringEncoding

/-! ### Part 1: Binary encoding of `n` and `2 ^ Nat.size n` -/

private lemma length_encodePosNum : ∀ p : PosNum, (encodePosNum p).length = p.natSize
  | .one => rfl
  | .bit0 m => by simp [encodePosNum, PosNum.natSize, length_encodePosNum m]
  | .bit1 m => by simp [encodePosNum, PosNum.natSize, length_encodePosNum m]

private lemma length_encodeNum : ∀ m : Num, (encodeNum m).length = Nat.size (m : ℕ)
  | .zero => rfl
  | .pos p => (length_encodePosNum p).trans (PosNum.natSize_to_nat p)

private lemma length_encodeNat (n : ℕ) : (encodeNat n).length = Nat.size n := by
  unfold encodeNat
  rw [length_encodeNum (n : Num), Num.to_of_nat]

private def powTwoPos : ℕ → PosNum
  | 0 => .one
  | w + 1 => .bit0 (powTwoPos w)

private lemma powTwoPos_to_nat : ∀ w : ℕ, ((powTwoPos w : PosNum) : ℕ) = 2 ^ w
  | 0 => rfl
  | w + 1 => by
    rw [powTwoPos, PosNum.cast_bit0, ← two_mul, powTwoPos_to_nat w, pow_succ']

private lemma encodePosNum_powTwoPos :
    ∀ w : ℕ, encodePosNum (powTwoPos w) = List.replicate w false ++ [true]
  | 0 => rfl
  | w + 1 => by
    simp [powTwoPos, encodePosNum, List.replicate_succ, encodePosNum_powTwoPos w]

private lemma encodeNat_two_pow (w : ℕ) :
    encodeNat (2 ^ w) = List.replicate w false ++ [true] := by
  unfold encodeNat
  have hcast : ((2 ^ w : ℕ) : Num) = Num.pos (powTwoPos w) := by
    rw [← powTwoPos_to_nat w]
    exact PosNum.of_to_nat' (powTwoPos w)
  rw [hcast]
  exact encodePosNum_powTwoPos w

/-! ### Part 2: 2-label FinTM2 preprocessor (`Bool`: `true` = scan, `false` = rebuild) -/

private lemma flip_bind_some {α : Type*} (g : α → Option α) (x : α) :
    flip bind g (some x) = g x :=
  rfl

private lemma cfg_eq {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : c₁.stk = c₂.stk) :
    c₁ = c₂ := by
  cases c₁; cases c₂; cases hl; cases hv; cases hs; rfl

section Machine

variable {f : ℕ × ℕ × ℕ → Bool}
variable (M : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode
  (BitstringEncoding.toEncoding (α := Bool)).encode f)

private abbrev K' (tm : FinTM2) := tm.K ⊕ Unit

private abbrev Γ' (tm : FinTM2) : K' tm → Type
  | Sum.inl k => tm.Γ k
  | Sum.inr _ => Unit

private abbrev Λ' (tm : FinTM2) := Bool ⊕ tm.Λ
private abbrev σ' (tm : FinTM2) := tm.σ × Bool

private def liftStmt (tm : FinTM2) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (Γ' tm) (Λ' tm) (σ' tm)
  | .push k g q => .push (Sum.inl k) (fun v => g v.1) (liftStmt tm q)
  | .peek k g q => .peek (Sum.inl k) (fun v x => (g v.1 x, v.2)) (liftStmt tm q)
  | .pop k g q => .pop (Sum.inl k) (fun v x => (g v.1 x, v.2)) (liftStmt tm q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt tm q)
  | .branch g q₁ q₂ => .branch (fun v => g v.1) (liftStmt tm q₁) (liftStmt tm q₂)
  | .goto l => .goto (fun v => Sum.inr (l v.1))
  | .halt => .halt

private def padStmt :
    Λ' M.tm → TM2.Stmt (Γ' M.tm) (Λ' M.tm) (σ' M.tm)
  | Sum.inr l => liftStmt M.tm (M.tm.m l)
  | Sum.inl true =>
    let sym : Bool → M.tm.Γ M.tm.k₀ := M.inputAlphabet.invFun
    let unSym : M.tm.Γ M.tm.k₀ → Bool := M.inputAlphabet.toFun
    .pop (Sum.inl M.tm.k₀)
      (fun v opt => (v.1, match opt with | some x => unSym x | none => false))
      (.branch (fun v => v.2)
        (.pop (Sum.inl M.tm.k₀) (fun v _ => v)
          (.push (Sum.inr ()) (fun _ => ())
            (.goto (fun _ => Sum.inl true))))
        (.push (Sum.inl M.tm.k₀) (fun _ => sym false)
          (.push (Sum.inl M.tm.k₀) (fun _ => sym true)
            (.push (Sum.inl M.tm.k₀) (fun _ => sym true)
              (.goto (fun _ => Sum.inl false))))))
  | Sum.inl false =>
    let sym : Bool → M.tm.Γ M.tm.k₀ := M.inputAlphabet.invFun
    .pop (Sum.inr ())
      (fun v opt => (v.1, opt.isSome))
      (.branch (fun v => v.2)
        (.push (Sum.inl M.tm.k₀) (fun _ => sym false)
          (.push (Sum.inl M.tm.k₀) (fun _ => sym true)
            (.goto (fun _ => Sum.inl false))))
        (.load (fun _ => (M.tm.initialState, false))
          (.goto (fun _ => Sum.inr M.tm.main))))

private abbrev padTM : FinTM2 where
  K := K' M.tm
  kDecidableEq := @instDecidableEqSum M.tm.K Unit M.tm.kDecidableEq inferInstance
  kFin := @instFintypeSum M.tm.K Unit M.tm.kFin Unit.fintype
  k₀ := Sum.inl M.tm.k₀
  k₁ := Sum.inl M.tm.k₁
  Γ := Γ' M.tm
  Λ := Λ' M.tm
  main := Sum.inl true
  ΛFin := @instFintypeSum Bool M.tm.Λ Bool.fintype M.tm.ΛFin
  σ := σ' M.tm
  initialState := (M.tm.initialState, false)
  σFin := @instFintypeProd M.tm.σ Bool M.tm.σFin Bool.fintype
  Γk₀Fin := M.tm.Γk₀Fin
  m := padStmt M

private def liftStk (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) : ∀ k', List (Γ' tm k')
  | Sum.inl k => S k
  | Sum.inr _ => []

private def liftCfg (c : M.tm.Cfg) : (padTM M).Cfg where
  l := c.l.map Sum.inr
  var := (c.var, false)
  stk := liftStk M.tm c.stk

private lemma update_liftStk (S : ∀ k, List (M.tm.Γ k)) (k : M.tm.K) (val : List (M.tm.Γ k)) :
    @Function.update (K' M.tm) (fun k' => List (Γ' M.tm k'))
      (padTM M).decidableEqK (liftStk M.tm S) (Sum.inl k) val =
      liftStk M.tm (@Function.update M.tm.K (fun j => List (M.tm.Γ j)) M.tm.decidableEqK S k val) := by
  funext x
  cases x with
  | inr u =>
    exact @Function.update_of_ne (K' M.tm) (fun k' => List (Γ' M.tm k'))
      (padTM M).decidableEqK _ _ Sum.inr_ne_inl val (liftStk M.tm S)
  | inl j =>
    rcases @eq_or_ne M.tm.K j k with rfl | h
    · rw [@Function.update_self (K' M.tm) (fun k' => List (Γ' M.tm k'))
        (padTM M).decidableEqK (Sum.inl j) val (liftStk M.tm S)]
      change val = @Function.update M.tm.K (fun i => List (M.tm.Γ i)) M.tm.decidableEqK S j val j
      exact (@Function.update_self M.tm.K (fun i => List (M.tm.Γ i)) M.tm.decidableEqK j val S).symm
    · have h' : (Sum.inl j : K' M.tm) ≠ Sum.inl k := fun heq => h (Sum.inl.inj heq)
      rw [@Function.update_of_ne (K' M.tm) (fun k' => List (Γ' M.tm k'))
        (padTM M).decidableEqK _ _ h' val (liftStk M.tm S)]
      change S j = @Function.update M.tm.K (fun i => List (M.tm.Γ i)) M.tm.decidableEqK S k val j
      exact (@Function.update_of_ne M.tm.K (fun i => List (M.tm.Γ i)) M.tm.decidableEqK _ _ h val S).symm

private lemma stepAux_liftStmt (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) :
    @TM2.stepAux (K' M.tm) (Γ' M.tm) (Λ' M.tm) (σ' M.tm) (padTM M).decidableEqK
      (liftStmt M.tm q) (v, false) (liftStk M.tm S) =
      liftCfg M (@TM2.stepAux M.tm.K M.tm.Γ M.tm.Λ M.tm.σ M.tm.decidableEqK q v S) := by
  induction q generalizing v S with
  | push k g q ih =>
    change @TM2.stepAux (K' M.tm) (Γ' M.tm) (Λ' M.tm) (σ' M.tm) (padTM M).decidableEqK
      (liftStmt M.tm q) (v, false)
      (@Function.update (K' M.tm) (fun k' => List (Γ' M.tm k')) (padTM M).decidableEqK
        (liftStk M.tm S) (Sum.inl k) (g v :: S k)) = _
    rw [update_liftStk]
    exact ih v _
  | peek k g q ih =>
    exact ih (g v (S k).head?) S
  | pop k g q ih =>
    change @TM2.stepAux (K' M.tm) (Γ' M.tm) (Λ' M.tm) (σ' M.tm) (padTM M).decidableEqK
      (liftStmt M.tm q) (g v (S k).head?, false)
      (@Function.update (K' M.tm) (fun k' => List (Γ' M.tm k')) (padTM M).decidableEqK
        (liftStk M.tm S) (Sum.inl k) (S k).tail) = _
    rw [update_liftStk]
    exact ih (g v (S k).head?) _
  | load a q ih =>
    exact ih (a v) S
  | branch g q₁ q₂ ih₁ ih₂ =>
    change cond (g v)
      (@TM2.stepAux _ _ _ _ (padTM M).decidableEqK (liftStmt M.tm q₁) (v, false) (liftStk M.tm S))
      (@TM2.stepAux _ _ _ _ (padTM M).decidableEqK (liftStmt M.tm q₂) (v, false) (liftStk M.tm S)) = _
    cases h : g v
    · simp only [TM2.stepAux, h, cond_false]
      exact ih₂ v S
    · simp only [TM2.stepAux, h, cond_true]
      exact ih₁ v S
  | goto l =>
    rfl
  | halt =>
    rfl

private lemma step_liftCfg (c : M.tm.Cfg) :
    (padTM M).step (liftCfg M c) = (M.tm.step c).map (liftCfg M) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · simp only [FinTM2.step, liftCfg, Option.map_some, TM2.step, padTM, padStmt]
    exact congrArg some (stepAux_liftStmt M (M.tm.m l) v S)

private lemma iterate_step_liftCfg (n : ℕ) (o : Option M.tm.Cfg) :
    (flip bind (padTM M).step)^[n] (o.map (liftCfg M)) =
      ((flip bind M.tm.step)^[n] o).map (liftCfg M) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : flip bind (padTM M).step (o.map (liftCfg M)) =
        (flip bind M.tm.step o).map (liftCfg M) := by
      cases o with
      | none => rfl
      | some c => exact step_liftCfg M c
    rw [h1, ih]

private lemma liftCfg_haltList (s : List (M.tm.Γ M.tm.k₁)) :
    liftCfg M (haltList M.tm s) = haltList (padTM M) s := by
  refine cfg_eq rfl rfl (funext fun x => ?_)
  cases x with
  | inr u =>
    dsimp only [liftCfg, liftStk, haltList, padTM]
    rw [dif_neg Sum.inr_ne_inl]
  | inl k =>
    dsimp only [liftCfg, liftStk, haltList, padTM]
    rcases @eq_or_ne M.tm.K k M.tm.k₁ with h | h
    · cases h
      rw [dif_pos rfl, dif_pos rfl]
    · have h' : (Sum.inl k : K' M.tm) ≠ Sum.inl M.tm.k₁ := fun heq => h (Sum.inl.inj heq)
      rw [dif_neg h, dif_neg h']

private def mkStk (s₀ : List (M.tm.Γ M.tm.k₀)) (sAux : List Unit) :
    ∀ k', List (Γ' M.tm k')
  | Sum.inl k =>
    @dite (List (M.tm.Γ k)) (k = M.tm.k₀) (M.tm.kDecidableEq k M.tm.k₀)
      (fun h => by rw [h]; exact s₀) (fun _ => [])
  | Sum.inr _ => sAux

private def mkCfg (lbl : Option (Λ' M.tm)) (v : σ' M.tm)
    (s₀ : List (M.tm.Γ M.tm.k₀)) (sAux : List Unit) : (padTM M).Cfg where
  l := lbl
  var := v
  stk := mkStk M s₀ sAux

private lemma initList_eq_mkCfg (s₀ : List (M.tm.Γ M.tm.k₀)) :
    initList (padTM M) s₀ = mkCfg M (some (Sum.inl true)) (M.tm.initialState, false) s₀ [] := by
  refine cfg_eq rfl rfl (funext fun x => ?_)
  cases x with
  | inr u =>
    dsimp only [initList, mkCfg, mkStk, padTM]
    rw [dif_neg Sum.inr_ne_inl]
  | inl k =>
    dsimp only [initList, mkCfg, mkStk, padTM]
    rcases @eq_or_ne M.tm.K k M.tm.k₀ with h | h
    · cases h
      rw [dif_pos rfl, dif_pos rfl]
    · have h' : (Sum.inl k : K' M.tm) ≠ Sum.inl M.tm.k₀ := fun heq => h (Sum.inl.inj heq)
      rw [dif_neg h', dif_neg h]

private lemma mkCfg_eq_liftCfg_initList (s₀ : List (M.tm.Γ M.tm.k₀)) :
    mkCfg M (some (Sum.inr M.tm.main)) (M.tm.initialState, false) s₀ [] =
      liftCfg M (initList M.tm s₀) := by
  refine cfg_eq rfl rfl (funext fun x => ?_)
  cases x <;> rfl

private lemma mkStk_k0 (s₀ : List (M.tm.Γ M.tm.k₀)) (sAux : List Unit) :
    mkStk M s₀ sAux (Sum.inl M.tm.k₀) = s₀ := by
  dsimp only [mkStk]
  rw [dif_pos rfl]
  rfl

private lemma mkStk_aux (s₀ : List (M.tm.Γ M.tm.k₀)) (sAux : List Unit) :
    mkStk M s₀ sAux (Sum.inr ()) = sAux :=
  rfl

private lemma update_mkStk_k0 (s₀ s₀' : List (M.tm.Γ M.tm.k₀)) (sAux : List Unit) :
    @Function.update (K' M.tm) (fun k' => List (Γ' M.tm k'))
      (padTM M).decidableEqK (mkStk M s₀ sAux) (Sum.inl M.tm.k₀) s₀' =
      mkStk M s₀' sAux := by
  funext x
  cases x with
  | inr u =>
    exact @Function.update_of_ne (K' M.tm) (fun k' => List (Γ' M.tm k'))
      (padTM M).decidableEqK _ _ Sum.inr_ne_inl s₀' (mkStk M s₀ sAux)
  | inl k =>
    rcases @eq_or_ne M.tm.K k M.tm.k₀ with h | h
    · cases h
      rw [@Function.update_self (K' M.tm) (fun k' => List (Γ' M.tm k'))
        (padTM M).decidableEqK (Sum.inl M.tm.k₀) s₀' (mkStk M s₀ sAux), mkStk_k0]
    · have h' : (Sum.inl k : K' M.tm) ≠ Sum.inl M.tm.k₀ := fun heq => h (Sum.inl.inj heq)
      rw [@Function.update_of_ne (K' M.tm) (fun k' => List (Γ' M.tm k'))
        (padTM M).decidableEqK _ _ h' s₀' (mkStk M s₀ sAux)]
      dsimp only [mkStk]
      rw [dif_neg h, dif_neg h]

private lemma update_mkStk_aux (s₀ : List (M.tm.Γ M.tm.k₀)) (sAux sAux' : List Unit) :
    @Function.update (K' M.tm) (fun k' => List (Γ' M.tm k'))
      (padTM M).decidableEqK (mkStk M s₀ sAux) (Sum.inr ()) sAux' =
      mkStk M s₀ sAux' := by
  funext x
  cases x with
  | inr u =>
    cases u
    rw [@Function.update_self (K' M.tm) (fun k' => List (Γ' M.tm k'))
      (padTM M).decidableEqK (Sum.inr ()) sAux' (mkStk M s₀ sAux)]
    rfl
  | inl k =>
    exact @Function.update_of_ne (K' M.tm) (fun k' => List (Γ' M.tm k'))
      (padTM M).decidableEqK _ _ Sum.inl_ne_inr sAux' (mkStk M s₀ sAux)

private lemma step_scan_cons (v : σ' M.tm) (b : Bool) (t rest : List Bool) (sAux : List Unit) :
    (padTM M).step
      (mkCfg M (some (Sum.inl true)) v
        ((delimit (b :: t)).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun) sAux) =
      some (mkCfg M (some (Sum.inl true)) (v.1, true)
        ((delimit t).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun) (() :: sAux)) := by
  have hinv : M.inputAlphabet.toFun (M.inputAlphabet.invFun true) = true :=
    M.inputAlphabet.right_inv true
  change some (@TM2.stepAux _ _ _ _ (padTM M).decidableEqK (padStmt M (Sum.inl true)) v
    (mkStk M ((delimit (b :: t)).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun)
      sAux)) = _
  simp only [delimit, List.map_cons, List.cons_append, padStmt, TM2.stepAux,
    mkStk_k0, List.head?_cons, List.tail_cons, update_mkStk_k0, mkStk_aux, update_mkStk_aux,
    hinv, cond_true]
  rfl

private lemma step_scan_nil (v : σ' M.tm) (rest : List Bool) (sAux : List Unit) :
    (padTM M).step
      (mkCfg M (some (Sum.inl true)) v
        ((delimit []).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun) sAux) =
      some (mkCfg M (some (Sum.inl false)) (v.1, false)
        ((delimit [true]).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun) sAux) := by
  have hinv : M.inputAlphabet.toFun (M.inputAlphabet.invFun false) = false :=
    M.inputAlphabet.right_inv false
  change some (@TM2.stepAux _ _ _ _ (padTM M).decidableEqK (padStmt M (Sum.inl true)) v
    (mkStk M ((delimit []).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun)
      sAux)) = _
  simp only [delimit, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    padStmt, TM2.stepAux, mkStk_k0, List.head?_cons, List.tail_cons, update_mkStk_k0,
    hinv, cond_false]
  rfl

private lemma step_rebuild_succ (v : σ' M.tm) (acc rest : List Bool) (k : ℕ) :
    (padTM M).step
      (mkCfg M (some (Sum.inl false)) v
        ((delimit acc).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun)
        (List.replicate (k + 1) ())) =
      some (mkCfg M (some (Sum.inl false)) (v.1, true)
        ((delimit (false :: acc)).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun)
        (List.replicate k ())) := by
  change some (@TM2.stepAux _ _ _ _ (padTM M).decidableEqK (padStmt M (Sum.inl false)) v
    (mkStk M ((delimit acc).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun)
      (List.replicate (k + 1) ()))) = _
  simp only [List.replicate_succ, delimit, List.map_cons, List.cons_append,
    padStmt, TM2.stepAux, mkStk_aux, List.head?_cons, List.tail_cons, update_mkStk_aux,
    Option.isSome_some, cond_true, mkStk_k0, update_mkStk_k0]
  rfl

private lemma step_rebuild_zero (v : σ' M.tm) (acc rest : List Bool) :
    (padTM M).step
      (mkCfg M (some (Sum.inl false)) v
        ((delimit acc).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun) []) =
      some (liftCfg M (initList M.tm
        ((delimit acc).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun))) := by
  change some (@TM2.stepAux _ _ _ _ (padTM M).decidableEqK (padStmt M (Sum.inl false)) v
    (mkStk M ((delimit acc).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun) [])) = _
  simp only [padStmt, TM2.stepAux, mkStk_aux, List.head?_nil, List.tail_nil, update_mkStk_aux,
    Option.isSome_none, cond_false]
  exact congrArg some (mkCfg_eq_liftCfg_initList M _)

private lemma iterate_scan :
    ∀ (l : List Bool) (v : σ' M.tm) (rest : List Bool) (sAux : List Unit),
      (flip bind (padTM M).step)^[l.length + 1]
        (some (mkCfg M (some (Sum.inl true)) v
          ((delimit l).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun) sAux)) =
        some (mkCfg M (some (Sum.inl false)) (v.1, false)
          ((delimit [true]).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun)
          (List.replicate l.length () ++ sAux))
  | [], v, rest, sAux => by
    rw [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
    exact step_scan_nil M v rest sAux
  | b :: t, v, rest, sAux => by
    rw [show (b :: t).length + 1 = (t.length + 1) + 1 from rfl,
      Function.iterate_succ_apply, flip_bind_some,
      step_scan_cons M v b t rest sAux, iterate_scan t (v.1, true) rest (() :: sAux)]
    have hrep : List.replicate t.length () ++ (() :: sAux) =
        List.replicate (b :: t).length () ++ sAux := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]
      rfl
    rw [hrep]

private lemma iterate_rebuild :
    ∀ (k : ℕ) (v : σ' M.tm) (acc rest : List Bool),
      (flip bind (padTM M).step)^[k + 1]
        (some (mkCfg M (some (Sum.inl false)) v
          ((delimit acc).map M.inputAlphabet.invFun ++ rest.map M.inputAlphabet.invFun)
          (List.replicate k ()))) =
        some (liftCfg M (initList M.tm
          ((delimit (List.replicate k false ++ acc)).map M.inputAlphabet.invFun ++
            rest.map M.inputAlphabet.invFun)))
  | 0, v, acc, rest => by
    rw [Nat.zero_add, Function.iterate_one, flip_bind_some]
    exact step_rebuild_zero M v acc rest
  | k + 1, v, acc, rest => by
    rw [Function.iterate_succ_apply, flip_bind_some,
      step_rebuild_succ M v acc rest k, iterate_rebuild k (v.1, true) (false :: acc) rest]
    have hrep : List.replicate k false ++ (false :: acc) =
        List.replicate (k + 1) false ++ acc := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [hrep]

private noncomputable def padComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode
      (fun p : ℕ × ℕ × ℕ => f (2 ^ Nat.size p.1, p.2)) where
  tm := padTM M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := Polynomial.X + Polynomial.C 2 + M.time.comp (Polynomial.X + Polynomial.C 2)
  outputsFun p := by
    let l := encodeNat p.1
    let w := l.length
    let rest := bitEncode p.2
    have hw : w = Nat.size p.1 := length_encodeNat p.1
    have henc_in : (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode p =
        delimit l ++ rest := rfl
    have henc_pad : (BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode (2 ^ Nat.size p.1, p.2) =
        delimit (List.replicate w false ++ [true]) ++ rest := by
      change delimit (encodeNat (2 ^ Nat.size p.1)) ++ rest = _
      rw [← hw, encodeNat_two_pow w]
    have hlen_in : ((BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode p).length =
        2 * w + 1 + rest.length := by
      rw [henc_in, List.length_append, length_delimit]
    have hlen_pad : ((BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode
        (2 ^ Nat.size p.1, p.2)).length =
        ((BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode p).length + 2 := by
      rw [henc_pad, hlen_in, List.length_append, length_delimit, List.length_append,
        List.length_replicate, List.length_singleton]
      omega
    let hM : StateTransition.EvalsToInTime M.tm.step _ _ _ := M.outputsFun (2 ^ Nat.size p.1, p.2)
    refine
      { steps := hM.steps + ((w + 1) + (w + 1))
        evals_in_steps := ?_
        steps_le_m := ?_ }
    · rw [Function.iterate_add_apply, Function.iterate_add_apply]
      change (flip bind (padTM M).step)^[hM.steps]
        ((flip bind (padTM M).step)^[w + 1]
          ((flip bind (padTM M).step)^[w + 1]
            (some (initList (padTM M)
              (((BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode p).map
                M.inputAlphabet.invFun))))) = _
      rw [initList_eq_mkCfg, henc_in, List.map_append]
      have hscan := iterate_scan M l (M.tm.initialState, false) rest []
      rw [List.append_nil] at hscan
      rw [hscan, iterate_rebuild M w (M.tm.initialState, false) [true] rest]
      rw [← List.map_append, ← henc_pad]
      change (flip bind (padTM M).step)^[hM.steps]
        ((some (initList M.tm _)).map (liftCfg M)) = _
      rw [iterate_step_liftCfg]
      have hev : (flip bind M.tm.step)^[hM.steps]
          (some (initList M.tm
            (((BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode
              (2 ^ Nat.size p.1, p.2)).map M.inputAlphabet.invFun))) =
          some (haltList M.tm
            (((BitstringEncoding.toEncoding (α := Bool)).encode
              (f (2 ^ Nat.size p.1, p.2))).map M.outputAlphabet.invFun)) :=
        hM.evals_in_steps
      rw [hev, Option.map_some, liftCfg_haltList]
      rfl
    · have hm : hM.steps ≤ M.time.eval
          (((BitstringEncoding.toEncoding (α := ℕ × ℕ × ℕ)).encode p).length + 2) := by
        simpa [hlen_pad] using hM.steps_le_m
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
      omega

end Machine

theorem isPolyTime_two_pow_size :
    ∀ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f →
      IsPolyTime (fun p : ℕ × ℕ × ℕ => f (2 ^ Nat.size p.1, p.2)) := by
  rintro f ⟨M⟩
  exact ⟨padComputable M⟩

end Erdos78PolyTimePad

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1.H2 :=
  Erdos78PolyTimePad.isPolyTime_two_pow_size
