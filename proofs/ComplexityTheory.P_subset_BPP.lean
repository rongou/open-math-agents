import FormalConjectures.Millennium.PvsNP

/-
The deterministic simulation ignores random bits. Original proof by
@ashnewmanjones (#469), with prior refinements by @dmae97, @MMexicann and @taco2815.
Shortening by @science-prince from upstream c78e962c (including its
simplification of the polynomial bound and stack equalities). Show polynomial monotonicity directly by termwise comparison
alongside the run-length bound, and compose the three runs.
-/

open Turing Computability ComplexityTheory
open Function BitstringEncoding TM2 List
open Polynomial hiding update

namespace PS

abbrev LB := List Bool
abbrev OB := Option Bool

def R {σ} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma R.tr {σ} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂}
    (h₁ : R f a (some b) m₁) (h₂ : R f b c m₂) : R f a c (m₁ + m₂) :=
  let ⟨n₁, l₁, e₁⟩ := h₁; let ⟨n₂, l₂, e₂⟩ := h₂
  ⟨n₂ + n₁, by omega, by rw [iterate_add_apply, e₁, e₂]⟩

inductive Ph | p | r | m deriving DecidableEq

instance : Fintype Ph := ⟨{.p, .r, .m}, by rintro (_ | _ | _) <;> simp⟩

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Bool ⊕ M.K → Type := fun k => Sum.casesOn k (fun _ => Bool) M.Γ
abbrev St := ∀ k, List (M.Γ k)

def lS : Stmt M.Γ M.Λ M.σ → Stmt (G M) (M.Λ ⊕ Ph) (M.σ × OB)
  | .push k f q => .push (.inr k) (fun v => f v.1) (lS q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lS q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS q₁) (lS q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .halt

def prg : M.Λ ⊕ Ph → Stmt (G M) (M.Λ ⊕ Ph) (M.σ × OB)
  | .inl l => lS M (M.m l)
  | .inr .p =>
    .pop (.inl false) (fun v o => (v.1, o)) <| .branch (·.2 == some true)
      (.pop (.inl false) (fun v o => (v.1, o)) <|
        .push (.inl true) (·.2.getD false) <| .goto fun _ => .inr .p)
      (.goto fun _ => .inr .r)
  | .inr .r =>
    .pop (.inl false) (fun v o => (v.1, o)) <|
      .branch (·.2.isSome) (.goto fun _ => .inr .r) (.goto fun _ => .inr .m)
  | .inr .m =>
    .pop (.inl true) (fun v o => (v.1, o)) <| .branch (·.2.isSome)
      (.push (.inr M.k₀) (fun v => e.symm (v.2.getD false)) <| .goto fun _ => .inr .m)
      (.goto fun _ => .inl M.main)

def N : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Bool ⊕ M.K, k₀ := .inl false, k₁ := .inr M.k₁, Γ := G M, Λ := M.Λ ⊕ Ph,
    main := .inr .p, σ := M.σ × OB, initialState := (M.initialState, none),
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := prg M e }

def mk (i a : LB) (S : St M) : ∀ k : Bool ⊕ M.K, List (G M k)
  | .inl false => i | .inl true => a | .inr k => S k

variable {M e}

@[simp] lemma u0 (i a : LB) (i' : List (G M (.inl false))) (S : St M) :
    update (mk M i a S) (.inl false) i' = mk M i' a S := by
  funext k; rcases k with (_ | _) | _ <;> simp [update, mk]

@[simp] lemma u1 (i a : LB) (a' : List (G M (.inl true))) (S : St M) :
    update (mk M i a S) (.inl true) a' = mk M i a' S := by
  funext k; rcases k with (_ | _) | _ <;> simp [update, mk]

@[simp] lemma ur (i a : LB) (S : St M) (k : M.K) (v : List (G M (.inr k))) :
    update (mk M i a S) (.inr k) v = mk M i a (update S k v) := by
  funext k'
  rcases k' with (_ | _) | k' <;> simp [update, mk]
  split <;> subst_vars <;> rfl

def lC (c : Cfg M.Γ M.Λ M.σ) : (N M e).Cfg := ⟨c.l.map .inl, (c.var, none), mk M [] [] c.stk⟩
def cf (l : Ph) (o : OB) (i a : LB) (S : St M) : (N M e).Cfg :=
  ⟨some (.inr l), (M.initialState, o), mk M i a S⟩

lemma sA (q : Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : St M) :
    stepAux (lS M q) (v, none) (mk M [] [] S) = lC (e := e) (stepAux q v S) := by
  induction q generalizing v S with
  | push _ _ _ ih | pop _ _ _ ih => simp only [lS, stepAux, ur]; exact ih _ _
  | peek _ _ _ ih | load _ _ ih => simp only [lS, stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [lS, stepAux, ih₁, ih₂]; cases f v <;> rfl
  | goto | halt => rfl

lemma it (n : ℕ) (o : Option (Cfg M.Γ M.Λ M.σ)) :
    (flip bind (N M e).step)^[n] (o.map lC) = ((flip bind M.step)^[n] o).map lC := by
  refine ((Semiconj.iterate_right ?_ n) o).symm
  rintro (_ | ⟨_ | l, v, S⟩) <;> [rfl; rfl; exact congrArg some (sA (M.m l) v S).symm]

lemma st1 (l : Ph) (o : OB) (i a : LB) (S : St M) {d : (N M e).Cfg}
    (h : stepAux (prg M e (.inr l)) (M.initialState, o) (mk M i a S) = d) :
    R (N M e).step (cf l o i a S) (some d) 1 := ⟨1, le_rfl, congrArg some h⟩

lemma rp (s r a : LB) (o : OB) (S : St M) :
    R (N M e).step (cf .p o (delimit s ++ r) a S)
      (some (cf .r (some false) r (s.reverse ++ a) S)) (s.length + 1) := by
  induction s generalizing a o with
  | nil => exact st1 .p o _ a S (by simp [prg, stepAux, mk, cf]; rfl)
  | cons c s ih =>
    simpa [delimit, reverse_cons, append_assoc, Nat.add_comm] using
      (st1 .p o _ a S (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (c :: a) (some c))

lemma rr (t a : LB) (o : OB) (S : St M) :
    R (N M e).step (cf .r o t a S) (some (cf .m none [] a S)) (t.length + 1) := by
  induction t generalizing o with
  | nil => exact st1 .r o [] a S (by simp [prg, stepAux, mk, cf]; rfl)
  | cons b t ih =>
    simpa [Nat.add_comm] using (st1 .r o (b :: t) a S (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (some b))

lemma rm (a : LB) (o : OB) (S : St M) :
    R (N M e).step (cf .m o [] a S)
      (some (lC ⟨some M.main, M.initialState, update S M.k₀ ((a.map e.symm).reverse ++ S M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o S with
  | nil => simpa using st1 .m o [] [] S (by simp [prg, stepAux, mk, lC]; rfl)
  | cons c a ih =>
    have := (st1 .m o [] (c :: a) S (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (some c) _)
    simpa [update_idem, reverse_cons, append_assoc, Nat.add_comm] using this

lemma hl (s : List (M.Γ M.k₁)) : lC (e := e) (haltList M s) = haltList (N M e) s := by
  simp only [lC, haltList]; congr 1; funext k
  rcases k with (_ | _) | k <;> [rfl; rfl; skip]
  simp only [mk]
  split <;> split <;> subst_vars <;> first | rfl | simp_all [N]
  rename_i h e
  exact (h (Sum.inr_injective e)).elim

end PS

open PS in
theorem OMA.solution : type_of% @ComplexityTheory.P_subset_BPP := by
  intro L ⟨M⟩
  refine ⟨0, fun q => L q.1, ⟨{
    tm := N M.tm M.inputAlphabet, inputAlphabet := Equiv.refl Bool,
    outputAlphabet := M.outputAlphabet, time := X + 2 + M.time,
    outputsFun := fun p => ?_ }⟩, by simp; norm_num⟩
  let s := bitEncode p.1
  let t := bitEncode p.2
  let E := (toEncoding (α := LB × LB)).encode p
  have he : E = delimit s ++ t := rfl
  have hi : initList (N M.tm M.inputAlphabet) (delimit s ++ t) =
      cf .p none (delimit s ++ t) [] (fun _ => []) := by
    simp only [initList, cf]; congr 1; funext k; rcases k with (_ | _) | _ <;> rfl
  have hM : update (fun _ => []) M.tm.k₀ (s.map M.inputAlphabet.symm) =
      (initList M.tm (s.map M.inputAlphabet.invFun)).stk := by
    funext k
    simp only [initList]
    split <;> subst_vars <;> simp [update, *]
  have h4 : R (N M.tm M.inputAlphabet).step
      (lC (initList M.tm (s.map M.inputAlphabet.invFun)))
      (some (haltList (N M.tm M.inputAlphabet)
        ((toEncoding (α := Bool)).encode (L p.1) |>.map M.outputAlphabet.invFun)))
      (M.time.eval s.length) := by
    obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun p.1
    refine ⟨k, hkl, ?_⟩
    have := it (M := M.tm) (e := M.inputAlphabet) k (some (initList M.tm (s.map M.inputAlphabet.invFun)))
    change (flip bind (N M.tm M.inputAlphabet).step)^[k] (Option.map lC (some _)) = _
    rw [this]; exact (congrArg (Option.map lC) hk).trans (congrArg some (hl _))
  have h1 := rp (M := M.tm) (e := M.inputAlphabet) s t [] none (fun _ => [])
  have h2 := rr (M := M.tm) (e := M.inputAlphabet) t s.reverse (some false) (fun _ => [])
  have h3 := rm (M := M.tm) (e := M.inputAlphabet) s.reverse none (fun _ => [])
  simp only [append_nil, map_reverse, reverse_reverse, length_reverse] at h1 h2 h3
  rw [hM] at h3
  have hrun := hi ▸ ((h1.tr h2).tr h3).tr h4
  have hn : E.length = 2 * s.length + 1 + t.length := by rw [he]; simp [length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (X + 2 + M.time).eval E.length := by
    rw [hn]; simp only [eval_add, eval_X, eval_ofNat]
    refine Nat.add_le_add (by omega) ?_
    simp_rw [eval_eq_sum_range]
    gcongr <;> omega
  change TM2OutputsInTime (N M.tm M.inputAlphabet) (List.map id E) _ _
  erw [List.map_id, he]
  exact Classical.choice (let ⟨n, hle, h⟩ := hrun; ⟨⟨⟨n, h⟩, hle.trans hb⟩⟩)
