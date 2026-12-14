import OMAStatements.S_mo_314508

-- Credit: @jonradoff

/-!
NEARLY-EQUAL-CYCLE-PAIR is NP-complete. NP-hardness: Cook-Levin to 3-SAT, 3-SAT to directed
Hamiltonian cycle, then the published reduction (cs.SE answer 99616): split every vertex of the
digraph into a path of four vertices (arc u to v becomes an edge from the last vertex of u to the
first vertex of v), which is bipartite with all cycles of length at most 4n, and add a disjoint
cycle of length 4n+1; two cycles whose lengths differ by one exist iff the digraph is Hamiltonian.
Membership in NP: a verifier on the unary-framed input checks two cyclic vertex sequences.

Most of the machine-model library below (polynomial-time TM2 composition and combinators, Karp
reductions, Cook-Levin, 3-SAT, 3-SAT to directed Hamiltonian cycle) is adapted from Google
DeepMind's formal-papers (PaperLib, https://github.com/google-deepmind/formal-papers, commit
e40841e338), licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Changes: unused declarations removed, ported from
Lean 4.36 to Lean 4.33.1 with the platform's Mathlib, comments removed, private declarations made
public, and declared identifiers shortened (names zq...) to fit the 512 KiB limit.
-/


section PLM32

section

namespace Polynomial

theorem zq6k (p : Polynomial ℕ) : Monotone (fun n : ℕ ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    intro a b hab; simp only [Polynomial.eval_add]; exact Nat.add_le_add (hr hab) (hs hab)
  | monomial k c =>
    intro a b hab; simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

end Polynomial

namespace Turing

open Computability StateTransition

lemma zqf {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

lemma zq9r {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma zq4t {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

lemma zq8 {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [zq4t f s hstep, hev]⟩

lemma zqe {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

noncomputable def zq2c {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := zqf hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := zqf hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

namespace TM2.Stmt

def zq30 {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : Stmt Γ Λ σ → ℕ
  | .push _ _ q => q.zq30 + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => q.zq30
  | .branch _ q₁ q₂ => max q₁.zq30 q₂.zq30
  | .goto _ | .halt => 0

@[simp] 
lemma zqge {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) (f : σ → Γ k)
    (q : Stmt Γ Λ σ) : (Stmt.push k f q).zq30 = q.zq30 + 1 := by rfl

@[simp] 
lemma zqgq {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.peek k f q).zq30 = q.zq30 := by rfl

@[simp] 
lemma zqgu {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.pop k f q).zq30 = q.zq30 := by rfl

@[simp] 
lemma zqgf {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (a : σ → σ) (q : Stmt Γ Λ σ) :
    (Stmt.load a q).zq30 = q.zq30 := by rfl

@[simp] 
lemma zqfd {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (c : σ → Bool)
    (q₁ q₂ : Stmt Γ Λ σ) :
    (Stmt.branch c q₁ q₂).zq30 = max q₁.zq30 q₂.zq30 := by rfl

theorem zqdh {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (s : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux s v S).stk k).length ≤ (S k).length + s.zq30 := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, zqge]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => simpa only [TM2.stepAux, zqgq] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, zqgu]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simpa only [Function.update_of_ne hk] using h
  | load a q ih => simpa only [TM2.stepAux, zqgf] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, zqfd]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux]

end TM2.Stmt

namespace FinTM2

def zq7j (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).zq30

theorem zqc9 (tm : FinTM2) (l : tm.Λ) :
    (tm.m l).zq30 ≤ tm.zq7j := by
  let _ := tm.ΛFin; exact Finset.le_sup (f := fun l' ↦ (tm.m l').zq30) (Finset.mem_univ l)

theorem zqef (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + tm.zq7j := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · rw [← Option.some.inj h]
    exact (TM2.Stmt.zqdh (tm.m l) v S k).trans
      (Nat.add_le_add_left (tm.zqc9 l) _)

theorem zqca (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * tm.zq7j := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, zq9r] at h; cases h
    · rw [zq4t tm.step t hstep] at h
      have h₁ := tm.zqef hstep k
      have h₂ := ih h
      rw [Nat.succ_mul]; omega

end FinTM2

lemma zqd7 (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  simp only [initList]; split_ifs with h <;> [ (subst h; exact le_rfl); simp ]

theorem TM2OutputsInTime.length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm L (some L') m) :
    L'.length ≤ L.length + m * tm.zq7j := by
  have hiter := tm.zqca h.steps h.evals_in_steps tm.k₁
  have hk₁ : ((haltList tm L' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₁) = L' := by simp [haltList]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add (zqd7 tm L tm.k₁)
    (Nat.mul_le_mul_right _ h.steps_le_m))

def TM2OutputsInTime.mono {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : TM2OutputsInTime tm L L' m₁) (hm : m₁ ≤ m₂) : TM2OutputsInTime tm L L' m₂ where
  toEvalsTo := h.toEvalsTo
  steps_le_m := h.steps_le_m.trans hm

noncomputable def TM2ComputableInPolyTime.zq5f {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C h.tm.zq7j * h.time

@[simp] 
lemma TM2ComputableInPolyTime.zqdt {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (n : ℕ) :
    h.zq5f.eval n = n + h.tm.zq7j * h.time.eval n := by simp [zq5f]

theorem TM2ComputableInPolyTime.zq8i {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ h.zq5f.eval (ea a).length := by
  have hout := (h.outputsFun a).length_le
  simp only [List.length_map] at hout
  rw [zqdt, mul_comm]; exact hout

end Turing

namespace Computability

open Turing

def zq6 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    List (αΓ ⊕ βΓ) :=
  (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr

lemma zqc2 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    zq6 ea eb p = (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr := by rfl

@[simp] 
lemma zq1v {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (a : α) (b : β) :
    zq6 ea eb (a, b) = (ea a).map Sum.inl ++ (eb b).map Sum.inr := by rfl

@[simp] 
lemma zq69 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (p : α × β) : (zq6 ea eb p).length = (ea p.1).length + (eb p.2).length := by
  simp [zq6]

@[simp] 
lemma zqe5 {α β αΓ βΓ : Type}
    (ea : Encoding α αΓ) (eb : Encoding β βΓ) :
    (encodingProd ea eb).encode = zq6 ea.encode eb.encode := by rfl

def zq0 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

@[simp] 
lemma zqt {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} :
    zq0 ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) := Iff.rfl

theorem zq0.zq57 {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : zq0 ea eb f) :
    ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length :=
  let ⟨h⟩ := hf; ⟨h.zq5f, h.zq8i⟩

end Computability

end

end PLM32

section PLM33

section

namespace Turing

open Computability StateTransition

noncomputable def zq1d (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

lemma zq1l {α : Type} (x : α) : (zq1d α).isSome := by
  classical simp [zq1d, show Nonempty α from ⟨x⟩]

def zq7s {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (zq7s k xs q)

lemma zqcx {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (zq7s k L q) v S =
      TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [zq7s]
  | cons x xs ih =>
    simp only [zq7s, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

abbrev zqei (αΓ βΓ : Type) : Bool → Type | false => αΓ | true => βΓ

def zqc0 (αΓ βΓ : Type) (w₀ : List βΓ) :
    Bool → TM2.Stmt (zqei αΓ βΓ) Bool Bool
  | false =>
    .pop false (fun _ o ↦ o.isSome)
      (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ false))
        (.load (fun _ ↦ false) (.goto fun _ ↦ true)))
  | true => zq7s true (w₀.reverse : List (zqei αΓ βΓ true)) .halt

def zqac (αΓ βΓ : Type) (l : Option Bool) (u : List αΓ) (v : List βΓ) :
    TM2.Cfg (zqei αΓ βΓ) Bool Bool :=
  ⟨l, false, fun | false => u | true => v⟩

noncomputable def zq58 {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    TM2ComputableInPolyTime ea eb (fun _ ↦ b₀) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := zqei αΓ βΓ, Λ := Bool, main := false,
      σ := Bool, initialState := false, m := zqc0 αΓ βΓ (eb b₀) }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.X + Polynomial.C 2
  outputsFun a := by
    let w₀ := eb b₀
    let L := (ea a).map (Equiv.refl αΓ).invFun
    have hclear : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step (zqc0 αΓ βΓ w₀)))^[s]
          (some (zqac αΓ βΓ (some false) u [])) =
          some (zqac αΓ βΓ (some true) [] []) := fun u ↦ by
      induction u with
      | nil =>
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun b ↦ by cases b <;> rfl)
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        refine zq8 ?_ ih
        exact congrArg some (zqf rfl rfl fun b ↦ by cases b <;> rfl)
    have hwrite : ∃ s ≤ 1,
        (flip bind (TM2.step (zqc0 αΓ βΓ w₀)))^[s]
          (some (zqac αΓ βΓ (some true) [] [])) =
          some (zqac αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun)) := by
      refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
      dsimp only [TM2.step, zqc0, zqac]
      rw [zqcx, List.reverse_reverse]
      exact congrArg some (zqf rfl rfl fun b ↦ by cases b <;> simp [Equiv.refl])
    refine TM2OutputsInTime.mono
      (zq2c false true (zqei αΓ βΓ) Bool false Bool false
        (zqc0 αΓ βΓ w₀) L (w₀.map (Equiv.refl βΓ).invFun) ((L.length + 1) + 1)
        (zqac αΓ βΓ (some false) L [])
        (zqac αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun))
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩
        (zqe (hclear L) hwrite)) ?_
    simp only [L, List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

@[simp] 
lemma zqfq {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    (zq58 ea eb b₀).time = Polynomial.X + Polynomial.C 2 := by rfl

def zq3s {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (zq3s injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (zq3s injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (zq3s injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (zq3s injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (zq3s injK injΛ onHalt getσ setσ q₁) (zq3s injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

def zq19 {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

lemma zqfl {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (zq3s injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      zq19 injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [zq3s, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [zq3s, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [zq3s, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [zq3s, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [zq3s, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [zq3s, TM2.stepAux, zq19, hget]
  | halt => cases onHalt <;> rfl

lemma zq73 {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = zq3s injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (zq19 injK injΛ onHalt mkσ mkStk c)) =
      some (zq19 injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [zq9r] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [zq4t _ t hstep₀] at ht
      have hstep : TM2.step M' (zq19 injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (zq19 injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, zqfl injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [zq4t _ t hstep]; exact ih ht

def zq2s {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

lemma zq10 {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = zq2s kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [zq2s, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (zqf rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine zq8 ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [zq2s, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (zqf rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
          Function.update_of_ne hk]; rfl

abbrev zq6r (αΓ βΓ : Type) : Fin 3 → Type | 0 => αΓ | 1 | 2 => βΓ

def zq6i (αΓ βΓ : Type) (bOpt : Option βΓ) (p : αΓ → Option βΓ) :
    Bool → TM2.Stmt (zq6r αΓ βΓ) Bool (Option (Option βΓ))
  | false =>
    match bOpt with
    | none =>
      .pop 0 (fun _ o ↦ o.map fun _ ↦ none)
        (.branch Option.isSome (.load (fun _ ↦ none) (.goto fun _ ↦ false))
          (.load (fun _ ↦ none) .halt))
    | some b₀ =>
      .pop 0 (fun _ o ↦ o.map p)
        (.branch Option.isSome
          (.branch (fun v ↦ (v.getD none).isSome)
            (.push 1 (fun v ↦ (v.getD none).getD b₀) (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
            (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
          (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => zq2s 1 2 id (fun v ↦ v.getD none) (fun o ↦ o.map some) none true none bOpt

def zq2r (αΓ βΓ : Type) (l : Option Bool) (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
    TM2.Cfg (zq6r αΓ βΓ) Bool (Option (Option βΓ)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def zq2i (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (List.filterMap p) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := zq6r αΓ βΓ, Λ := Bool, main := false,
      σ := Option (Option βΓ), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := zq6i αΓ βΓ (zq1d βΓ) p }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun L := by
    let bOpt := zq1d βΓ
    let zqb := zq6i αΓ βΓ bOpt p
    have hev : ∃ s ≤ 2 * L.length + 2,
        (flip bind (TM2.step zqb))^[s] (some (zq2r αΓ βΓ (some false) L [] [])) =
          some (zq2r αΓ βΓ none [] [] (L.filterMap p)) := by
      rcases hb : bOpt with _ | b₀
      · have hp_none : ∀ a, p a = none := fun a ↦ by
          rcases hpa : p a with _ | b; · rfl
          have h := zq1l b; change bOpt.isSome = true at h; rw [hb] at h; cases h
        have hflt : L.filterMap p = [] := by
          induction L with | nil => rfl | cons a _ ih => simp [hp_none a, ih]
        rw [hflt]
        have hclr : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
            (flip bind (TM2.step zqb))^[s] (some (zq2r αΓ βΓ (some false) u [] [])) =
              some (zq2r αΓ βΓ none [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (zqb false) none _) = _
            simp only [zqb, zq6i, hb, TM2.stepAux, zq2r]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            rw [List.length_cons, Nat.add_right_comm]
            refine zq8 ?_ ih
            change some (TM2.stepAux (zqb false) none _) = _
            simp only [zqb, zq6i, hb, TM2.stepAux, zq2r]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases hclr L with ⟨s, hs, h⟩; exact ⟨s, hs.trans (by omega), h⟩
      · have h1 : ∀ (u : List αΓ) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step zqb))^[s] (some (zq2r αΓ βΓ (some false) u acc [])) =
              some (zq2r αΓ βΓ (some true) [] ((u.filterMap p).reverse ++ acc) []) := by
          intro u; induction u with
          | nil =>
            intro acc; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (zqb false) none _) = _
            simp only [zqb, zq6i, hb, TM2.stepAux, zq2r, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons a as ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpa : p a with _ | b
            · simp only [List.filterMap_cons_none hpa]
              refine zq8 ?_ (ih acc)
              change some (TM2.stepAux (zqb false) none _) = _
              dsimp only [zqb, zq6i]
              rw [hb]
              dsimp only [TM2.stepAux, zq2r, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpa, List.reverse_cons, List.append_assoc,
                List.singleton_append]
              refine zq8 ?_ (ih (b :: acc))
              change some (TM2.stepAux (zqb false) none _) = _
              dsimp only [zqb, zq6i]
              rw [hb]
              dsimp only [TM2.stepAux, zq2r, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1L := h1 L []; rw [List.append_nil] at h1L
        let emptyStk : ∀ k : Fin 3, List (zq6r αΓ βΓ k) := fun _ ↦ []
        have hcfg_mid : zq2r αΓ βΓ (some true) [] (L.filterMap p).reverse [] =
            ⟨some true, none,
              Function.update (Function.update emptyStk 1 (L.filterMap p).reverse) 2 []⟩ :=
          zqf rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_mid] at h1L
        have h2 := zq10 zqb 1 2 (by decide) id
          (fun v ↦ v.getD none) (fun o ↦ o.map some) none (fun _ ↦ rfl) rfl
          true none bOpt zq1l rfl emptyStk (L.filterMap p).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        have hcfg_end :
            (⟨none, none, Function.update (Function.update emptyStk 1 []) 2 (L.filterMap p)⟩ :
              TM2.Cfg (zq6r αΓ βΓ) Bool (Option (Option βΓ))) =
            zq2r αΓ βΓ none [] [] (L.filterMap p) :=
          zqf rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_end] at h2
        rcases zqe h1L h2 with ⟨s, hs, htot⟩
        exact ⟨s, hs.trans (by have := List.length_filterMap_le p L; omega), htot⟩
    let instΓ0 : Fintype (zq6r αΓ βΓ 0) := inferInstanceAs (Fintype αΓ)
    have hmapL : List.map (Equiv.refl αΓ).invFun L = L := List.map_id L
    have hmapOut : List.map (Equiv.refl βΓ).invFun (L.filterMap p) = L.filterMap p :=
      List.map_id (L.filterMap p)
    dsimp only [id_eq]
    rw [hmapL, hmapOut]
    refine TM2OutputsInTime.mono
      (@zq2c (Fin 3) _ _ 0 2 (zq6r αΓ βΓ) instΓ0 Bool _ false
        (Option (Option βΓ)) _ none zqb (L : List (zq6r αΓ βΓ 0))
        (L.filterMap p : List (zq6r αΓ βΓ 2)) (2 * L.length + 2)
        (zq2r αΓ βΓ (some false) L [] [])
        (zq2r αΓ βΓ none [] [] (L.filterMap p))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev) ?_
    simp

@[simp] 
lemma zqe2 (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    (zq2i αΓ βΓ p).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def zq9m {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (zq6 ea eb) ea Prod.fst :=
  let M := zq2i (αΓ ⊕ βΓ) αΓ Sum.getLeft?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (zq6 ea eb p).filterMap Sum.getLeft? = ea p.1 := by
        simp [zqc2, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (zq6 ea eb p) }

@[simp] 
lemma zqgn {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (zq9m ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def zq9o {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (zq6 ea eb) eb Prod.snd :=
  let M := zq2i (αΓ ⊕ βΓ) βΓ Sum.getRight?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (zq6 ea eb p).filterMap Sum.getRight? = eb p.2 := by
        simp [zqc2, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (zq6 ea eb p) }

@[simp] 
lemma zqgp {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (zq9o ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

end Turing

namespace Computability

open Turing

theorem zq12 {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    zq0 ea ea id := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨idComputableInPolyTime ea⟩

theorem zq1z {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    zq0 ea eb (fun _ ↦ b₀) := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨zq58 ea eb b₀⟩

theorem zq2p {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    zq0 (zq6 ea eb) ea Prod.fst := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨zq9m ea eb⟩

theorem zq2n {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    zq0 (zq6 ea eb) eb Prod.snd := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨zq9o ea eb⟩

end Computability

end

end PLM33

section PLM34

section

namespace Turing

open Computability StateTransition

abbrev zqit (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit

abbrev zqjf (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

abbrev zqjc {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    zqit K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr () => βΓ

noncomputable def TM2ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f) (h₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ h₂.inputAlphabet
  let K' := zqit h₁.tm.K h₂.tm.K
  let Γ' := zqjc h₁.tm.Γ h₂.tm.Γ βΓ
  let Λ' := zqjf h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let zqb : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl (.inl l) =>
      zq3s injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr false =>
      zq2s (injK₁ h₁.tm.k₁) (.inr ()) h₁.outputAlphabet
        (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none)) v₀
        (.inr false) (some (.inr true)) (zq1d βΓ)
    | .inr true =>
      zq2s (.inr ()) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ s.2.2.2) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o)) v₀
        (.inr true) (some (injΛ₂ h₂.tm.main)) (zq1d (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      zq3s injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
  let B₁ := h₁.zq5f
  let pTime : Polynomial ℕ := h₁.time + Polynomial.C 2 * B₁ + Polynomial.C 2 + h₂.time.comp B₁
  let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
  refine
    { tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ',
              Λ := Λ', main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := zqb }
      inputAlphabet := h₁.inputAlphabet, outputAlphabet := h₂.outputAlphabet, time := pTime
      outputsFun := fun a ↦ ?_ }
  let in₁ := (ea a).map h₁.inputAlphabet.invFun
  let mid := eb (f a)
  let out₁ := mid.map h₁.outputAlphabet.invFun
  let in₂ := mid.map h₂.inputAlphabet.invFun
  let out₂ := (ec (g (f a))).map h₂.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  have hout₁ := h₁.outputsFun a
  have hp₁ : ∃ s ≤ h₁.time.eval (ea a).length,
      (flip bind (TM2.step zqb))^[s]
        (some (zq19 injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (zq19 injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, zq73 injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | ⟨⟩)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]
            simp [mkStk₁, hk]
        · rfl
        · rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) zqb (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_end : zq19 injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :=
    zqf rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [zq19, mkStk₁, halt₁, haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
        by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [injK₁]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) | .inr () => rfl
  rw [hcfg₁_end] at hp₁
  have hp_rev₁ := zq10 zqb (injK₁ h₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
    h₁.outputAlphabet (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none))
    v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (zq1d βΓ) zq1l rfl
    emptyStk (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr ())))
  have hout₁_map : out₁.reverse.map h₁.outputAlphabet ++ [] = mid.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hout₁_map] at hp_rev₁
  have hstk_mid :
      Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) []) (.inr ()) mid.reverse =
      Function.update (Function.update emptyStk (.inr ()) mid.reverse) (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | u)
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₂ h₂.tm.k₀ ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [emptyStk, injK₁]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
          hk (Sum.inl.inj (Sum.inl.inj h)))]
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₁ h₁.tm.k₁ ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [emptyStk, injK₂]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
          hk (Sum.inr.inj (Sum.inl.inj h)))]; rfl
    · cases u
      rw [Function.update_self,
        Function.update_of_ne (a := (Sum.inr () : K')) (a' := injK₂ h₂.tm.k₀)
          (fun h ↦ nomatch h),
        Function.update_self]
  rw [hstk_mid] at hp_rev₁
  have hp_rev₂ := zq10 zqb (.inr ()) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ h₂.tm.main)) (zq1d (h₂.tm.Γ h₂.tm.k₀))
    zq1l rfl emptyStk (mid.reverse : List (Γ' (.inr ())))
    ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hmid_map : mid.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hmid_map] at hp_rev₂
  have hcfg₂_start :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update emptyStk (.inr ()) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      zq19 injK₂ injΛ₂ none (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
    zqf rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [zq19, mkStk₂, init₂, initList, emptyStk]
        by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
          simp [hk]
  rw [hcfg₂_start] at hp_rev₂
  have hout₂ := h₂.outputsFun (f a)
  have hp₂ : ∃ s ≤ h₂.time.eval mid.length,
      (flip bind (TM2.step zqb))^[s]
        (some (zq19 injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (zq19 injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, zq73 injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | ⟨⟩)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
            simp [mkStk₂, hk]
        · rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) zqb (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ pTime.eval (ea a).length,
      (flip bind (TM2.step zqb))^[s]
        (some (zq19 injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (zq19 injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases zqe (zqe (zqe hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ B₁.eval (ea a).length := h₁.zq8i a
    have ht2_le : h₂.time.eval mid.length ≤ (h₂.time.comp B₁).eval (ea a).length := by
      rw [Polynomial.eval_comp]; exact h₂.time.zq6k hmid_le
    have hout₁_len : out₁.length = mid.length := by simp [out₁]
    have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
  refine @zq2c K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ h₁.tm.main) σ' _ v₀ zqb (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (pTime.eval (ea a).length)
    (zq19 injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
    (zq19 injK₂ injΛ₂ none
      (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [zq19, mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [zq19, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((k | _) | ⟨⟩)
    · simp [zq19, mkStk₁, init₁, initList, show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    · rfl
    · rfl
  · rcases j with ((_ | k) | ⟨⟩)
    · rfl
    · simp [zq19, mkStk₂, halt₂, haltList, show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
    · rfl

abbrev zqiw (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6

abbrev zqjd (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7

abbrev zqjg {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (αΓ βΓ γΓ : Type) : zqiw K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ
  | .inr 3 => βΓ
  | .inr 4 => γΓ
  | .inr 5 => βΓ ⊕ γΓ

abbrev zqhm (αΓ Γ₁₀ Γ₂₀ βΓ γΓ : Type) :=
  Option (αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))

noncomputable def TM2ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f₁ : α → β} {f₂ : α → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime ea ec f₂) :
    TM2ComputableInPolyTime ea (zq6 eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ h₁.inputAlphabet
  let K' := zqiw h₁.tm.K h₂.tm.K
  let Γ' := zqjg h₁.tm.Γ h₂.tm.Γ αΓ βΓ γΓ
  let Λ' := zqjd h₁.tm.Λ h₂.tm.Λ
  let Scratch := zqhm αΓ (h₁.tm.Γ h₁.tm.k₀) (h₂.tm.Γ h₂.tm.k₀) βΓ γΓ
  let σ' := h₁.tm.σ × h₂.tm.σ × Scratch
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦ (h₁.tm.initialState, h₂.tm.initialState, x)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let zqb : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inr 0 =>
      match zq1d αΓ with
      | none => .goto (fun _ ↦ .inr 1)
      | some d =>
        .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
          (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
              (.push (.inr 2) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
                (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
    | .inr 1 =>
      zq2s (.inr 1) (injK₁ h₁.tm.k₀) h₁.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
        (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀
        (.inr 1) (some (injΛ₁ h₁.tm.main)) (zq1d (h₁.tm.Γ h₁.tm.k₀))
    | .inl (.inl l) =>
      zq3s injK₁ injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr 2 =>
      zq2s (injK₁ h₁.tm.k₁) (.inr 3) h₁.outputAlphabet
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
        (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀
        (.inr 2) (some (.inr 3)) (zq1d βΓ)
    | .inr 3 =>
      zq2s (.inr 2) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
        (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀
        (.inr 3) (some (injΛ₂ h₂.tm.main)) (zq1d (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      zq3s injK₂ injΛ₂ (some (.inr 4))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
    | .inr 4 =>
      zq2s (injK₂ h₂.tm.k₁) (.inr 4) h₂.outputAlphabet
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
        (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀
        (.inr 4) (some (.inr 5)) (zq1d γΓ)
    | .inr 5 =>
      zq2s (.inr 4) (.inr 5) Sum.inr
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 5) (some (.inr 6)) (zq1d (βΓ ⊕ γΓ))
    | .inr 6 =>
      zq2s (.inr 3) (.inr 5) Sum.inl
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 6) none (zq1d (βΓ ⊕ γΓ))
  let B₁ := h₁.zq5f
  let B₂ := h₂.zq5f
  let pTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 7 + h₁.time + h₂.time +
      Polynomial.C 2 * B₁ + Polynomial.C 2 * B₂
  refine
    { tm := { K := K', k₀ := .inr 0, k₁ := .inr 5, Γ := Γ', Λ := Λ', main := .inr 0,
              σ := σ', initialState := v₀, Γk₀Fin := inferInstanceAs (Fintype αΓ), m := zqb }
      inputAlphabet := Equiv.refl αΓ, outputAlphabet := Equiv.refl (βΓ ⊕ γΓ), time := pTime
      outputsFun := fun a ↦ ?_ }
  let L := ea a
  let y₁ := eb (f₁ a)
  let y₂ := ec (f₂ a)
  let in₁ := L.map h₁.inputAlphabet.invFun
  let out₁ := y₁.map h₁.outputAlphabet.invFun
  let in₂ := L.map h₂.inputAlphabet.invFun
  let out₂ := y₂.map h₂.outputAlphabet.invFun
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  let instΓ0 : Fintype (Γ' (.inr 0)) := inferInstanceAs (Fintype αΓ)
  have hmap_in : List.map (Equiv.refl αΓ).invFun (ea a) = L := List.map_id L
  have hmap_out : List.map (Equiv.refl (βΓ ⊕ γΓ)).invFun (zq6 eb ec (f₁ a, f₂ a)) =
      y₁.map Sum.inl ++ y₂.map Sum.inr := by
    rw [zq1v]; exact List.map_id _
  rw [hmap_in, hmap_out]
  have hp0 : ∃ s ≤ L.length + 1,
      (flip bind (TM2.step zqb))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
        some ⟨some (.inr 1), v₀,
          Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
            (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
    rcases ha : zq1d αΓ with _ | d
    · cases hL : L with
      | nil =>
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (zqb (.inr 0)) v₀ _) = _
        simp only [zqb, ha, TM2.stepAux]
        exact congrArg some (zqf rfl rfl fun j ↦ by
          rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      | cons x _ => have h := zq1l x; rw [ha] at h; cases h
    · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1,
          (flip bind (TM2.step zqb))^[s]
            (some ⟨some (.inr 0), v₀,
              Function.update (Function.update (Function.update emptyStk (.inr 0) u) (.inr 2) r₂)
                (.inr 1) r₁⟩) =
            some ⟨some (.inr 1), v₀,
              Function.update (Function.update emptyStk (.inr 2) (u.reverse ++ r₂))
                (.inr 1) (u.reverse ++ r₁)⟩ := by
        intro u; induction u with
        | nil =>
          intro r₁ r₂; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
          change some (TM2.stepAux (zqb (.inr 0)) v₀ _) = _
          simp only [zqb, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (zqf rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
        | cons x xs ih =>
          intro r₁ r₂
          rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.append_assoc, List.singleton_append]
          refine zq8 ?_ (ih (x :: r₁) (x :: r₂))
          change some (TM2.stepAux (zqb (.inr 0)) v₀ _) = _
          simp only [zqb, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (zqf rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      have h0eq : Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0))) =
          Function.update (Function.update (Function.update emptyStk (.inr 0) L) (.inr 2) [])
            (.inr 1) [] :=
        funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
      rw [h0eq]; simpa only [List.append_nil] using hdup L [] []
  let base₂ := Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2)))
  have hp0_eq : Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
      Function.update (Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))))
        (injK₁ h₁.tm.k₀) [] := by
    funext j; rcases j with ((k | _) | j)
    · by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [base₂, emptyStk, injK₁, *]
    · rfl
    · fin_cases j <;> rfl
  rw [hp0_eq] at hp0
  have hp1 := zq10 zqb (.inr 1) (injK₁ h₁.tm.k₀) (fun h ↦ nomatch h)
    h₁.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
    (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl
    (.inr 1) (some (injΛ₁ h₁.tm.main)) (zq1d (h₁.tm.Γ h₁.tm.k₀)) zq1l rfl
    base₂ (L.reverse : List (Γ' (.inr 1))) ([] : List (Γ' (injK₁ h₁.tm.k₀)))
  have hin₁_eq : L.reverse.reverse.map h₁.inputAlphabet.symm ++ [] = in₁ := by simp [in₁]
  rw [hin₁_eq, List.length_reverse] at hp1
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inl k) => S k
    | .inr 2 => L.reverse
    | .inl (.inr _) | .inr 0 | .inr 1 | .inr 3 | .inr 4 | .inr 5 => []
  have hcfg₁_in :
      (⟨some (injΛ₁ h₁.tm.main), v₀,
        Function.update (Function.update base₂ (.inr 1) []) (injK₁ h₁.tm.k₀) in₁⟩ :
        TM2.Cfg Γ' Λ' σ') =
      zq19 injK₁ injΛ₁ (some (.inr 2)) (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁ := by
    refine zqf rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · dsimp only [zq19, mkStk₁, init₁, initList, base₂, emptyStk, injK₁, Function.comp_apply]
      by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_in] at hp1
  have hout₁ := h₁.outputsFun a
  have hp2 : ∃ s ≤ h₁.time.eval L.length,
      (flip bind (TM2.step zqb))^[s]
        (some (zq19 injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁)) =
        some (zq19 injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, zq73 injK₁ injΛ₁ (some (.inr 2))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | j)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
        · rfl
        · fin_cases j <;> rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) zqb (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_out : zq19 injK₁ injΛ₁ (some (.inr 2))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁ =
      ⟨some (.inr 2), v₀,
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []⟩ := by
    refine zqf rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · change (zq19 injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁).stk (Sum.inl (Sum.inl k)) =
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []
          (Sum.inl (Sum.inl k))
      dsimp only [zq19, mkStk₁, halt₁, haltList, base₂, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 3 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [injK₁]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := injK₁ h₁.tm.k₁)
          (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 2 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_out] at hp2
  have hp3 := zq10 zqb (injK₁ h₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
    h₁.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
    (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 2) (some (.inr 3)) (zq1d βΓ) zq1l rfl
    base₂ (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr 3)))
  have hy₁_eq : out₁.reverse.map h₁.outputAlphabet ++ [] = y₁.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hy₁_eq] at hp3
  let baseOut₁ := Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3)))
  have hstk_34 :
      Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) []) (.inr 3) y₁.reverse =
      Function.update (Function.update baseOut₁ (.inr 2) (L.reverse : List (Γ' (.inr 2))))
        (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | j)
    · by_cases hk : k = h₁.tm.k₁ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_34] at hp3
  have hp4 := zq10 zqb (.inr 2) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
    (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀ (fun _ ↦ rfl) rfl
    (.inr 3) (some (injΛ₂ h₂.tm.main)) (zq1d (h₂.tm.Γ h₂.tm.k₀)) zq1l rfl
    baseOut₁ (L.reverse : List (Γ' (.inr 2))) ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hin₂_eq : L.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hin₂_eq, List.length_reverse] at hp4
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inr k) => S k
    | .inr 3 => y₁.reverse
    | .inl (.inl _) | .inr 0 | .inr 1 | .inr 2 | .inr 4 | .inr 5 => []
  have hcfg₂_in :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update baseOut₁ (.inr 2) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      zq19 injK₂ injΛ₂ (some (.inr 4)) (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂ := by
    refine zqf rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · dsimp only [zq19, mkStk₂, init₂, initList, baseOut₁, emptyStk, injK₂, Function.comp_apply]
      by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · fin_cases j <;> rfl
  rw [hcfg₂_in] at hp4
  have hout₂ := h₂.outputsFun a
  have hp5 : ∃ s ≤ h₂.time.eval L.length,
      (flip bind (TM2.step zqb))^[s]
        (some (zq19 injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂)) =
        some (zq19 injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, zq73 injK₂ injΛ₂ (some (.inr 4))
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | j)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mkStk₂, hk]
        · fin_cases j <;> rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) zqb (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hcfg₂_out : zq19 injK₂ injΛ₂ (some (.inr 4))
      (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂ =
      ⟨some (.inr 4), v₀,
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []⟩ := by
    refine zqf rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · change (zq19 injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂).stk (Sum.inl (Sum.inr k)) =
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []
          (Sum.inl (Sum.inr k))
      dsimp only [zq19, mkStk₂, halt₂, haltList, baseOut₁, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 4 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₁
      · subst hk; simp [injK₂]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := injK₂ h₂.tm.k₁)
          (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 3 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · fin_cases j <;> rfl
  rw [hcfg₂_out] at hp5
  have hp6 := zq10 zqb (injK₂ h₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
    h₂.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
    (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 4) (some (.inr 5)) (zq1d γΓ) zq1l rfl
    baseOut₁ (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) ([] : List (Γ' (.inr 4)))
  have hy₂_eq : out₂.reverse.map h₂.outputAlphabet ++ [] = y₂.reverse := by
    simp [out₂, ← List.map_reverse]
  rw [hy₂_eq] at hp6
  have hstk_67 :
      Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) []) (.inr 4) y₂.reverse =
      Function.update (Function.update baseOut₁ (.inr 4) (y₂.reverse : List (Γ' (.inr 4))))
        (.inr 5) [] := by
    funext j; rcases j with ((_ | k) | j)
    · rfl
    · by_cases hk : k = h₂.tm.k₁ <;> [subst hk; skip] <;> simp [baseOut₁, emptyStk, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_67] at hp6
  have hp7 := zq10 zqb (.inr 4) (.inr 5) (fun h ↦ by cases h) Sum.inr
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 5) (some (.inr 6)) (zq1d (βΓ ⊕ γΓ)) zq1l rfl
    baseOut₁ (y₂.reverse : List (Γ' (.inr 4))) ([] : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp7
  have hstk_78 : Function.update (Function.update baseOut₁ (.inr 4) []) (.inr 5) (y₂.map Sum.inr) =
      Function.update (Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3))))
        (.inr 5) (y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_78] at hp7
  have hp8 := zq10 zqb (.inr 3) (.inr 5) (fun h ↦ by cases h) Sum.inl
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 6) none (zq1d (βΓ ⊕ γΓ)) zq1l rfl
    emptyStk (y₁.reverse : List (Γ' (.inr 3))) (y₂.map Sum.inr : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.length_reverse] at hp8
  have hstk_end : Function.update (Function.update emptyStk (.inr 3) []) (.inr 5)
      (y₁.map Sum.inl ++ y₂.map Sum.inr) =
      Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_end] at hp8
  have hev_final : ∃ s ≤ pTime.eval L.length,
      (flip bind (TM2.step zqb))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩ := by
    rcases zqe
      (zqe
        (zqe
          (zqe
            (zqe
              (zqe
                (zqe (zqe hp0 hp1) hp2) hp3) hp4) hp5) hp6) hp7)
      hp8 with ⟨s, hs, hev⟩
    have hy₁_le : y₁.length ≤ B₁.eval L.length := h₁.zq8i a
    have hy₂_le : y₂.length ≤ B₂.eval L.length := h₂.zq8i a
    have hout₁_len : out₁.length = y₁.length := by simp [out₁]
    have hout₂_len : out₂.length = y₂.length := by simp [out₂]
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]; omega
  refine @zq2c K' _ _ (.inr 0) (.inr 5) Γ' instΓ0 Λ' _ (.inr 0) σ' _ v₀ zqb
    (L : List (Γ' (.inr 0))) (y₁.map Sum.inl ++ y₂.map Sum.inr : List (Γ' (.inr 5)))
    (pTime.eval L.length)
    ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
    ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]

end Turing

namespace Computability

open Turing

theorem zq0.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : zq0 ea eb f) (hg : zq0 eb ec g) :
    zq0 ea ec (g ∘ f) :=
  let ⟨Mf⟩ := hf; let ⟨Mg⟩ := hg; ⟨Mf.comp Mg⟩

theorem zq0.prodMk {α β γ αΓ βΓ γΓ : Type} [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f₁ : α → β} {f₂ : α → γ}
    (hf₁ : zq0 ea eb f₁) (hf₂ : zq0 ea ec f₂) :
    zq0 ea (zq6 eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := Fintype.ofFinite βΓ
  let _ := Fintype.ofFinite γΓ
  let ⟨M₁⟩ := hf₁; let ⟨M₂⟩ := hf₂; exact ⟨M₁.prodMk M₂⟩

end Computability

end

end PLM34

section PLM35

section

namespace Computability

open Turing

def InNP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
    zq0 (zq6 ea id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true

@[simp] 
lemma zqin {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InNP ea L ↔
      ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        zq0 (zq6 ea id) encodeBool V ∧
          ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true :=
  Iff.rfl

def zq1i {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : Set α) (L₂ : Set β) : Prop :=
  ∃ f : α → β, zq0 ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂

@[simp] 
lemma zq85 {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} :
    zq1i ea eb L₁ L₂ ↔
      ∃ f : α → β, zq0 ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂ := Iff.rfl

end Computability

namespace Turing

open Computability StateTransition

noncomputable def zqb2 (op : Bool → Bool) :
    TM2ComputableInPolyTime encodeBool encodeBool op where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun () ↦ .pop false (fun _ o ↦ o)
        (.push true (fun s ↦ op (s.getD false)) (.load (fun _ ↦ none) .halt)) }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b :=
    { steps := 1
      evals_in_steps := congrArg some (zqf rfl rfl fun k ↦ by cases k <;> cases b <;> rfl)
      steps_le_m := by simp }

noncomputable def zqcu :
    TM2ComputableInPolyTime encodeBool encodeBool Bool.not :=
  zqb2 Bool.not

abbrev zqip : Bool → Type | false => Bool ⊕ Bool | true => Bool

noncomputable def zq5j (op : Bool → Bool → Bool) :
    TM2ComputableInPolyTime (zq6 encodeBool encodeBool) encodeBool
      (fun p ↦ op p.1 p.2) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := zqip, Λ := Unit, main := (),
      σ := Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool), initialState := (none, none),
      m := fun () ↦ .pop false (fun _ o₁ ↦ (o₁, none))
        (.pop false (fun s o₂ ↦ (s.1, o₂))
          (.push true (fun s ↦
              op (match s.1 with | some (.inl b) => b | _ => false)
                 (match s.2 with | some (.inr b) => b | _ => false))
            (.load (fun _ ↦ (none, none)) .halt))) }
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun := fun ⟨b₁, b₂⟩ ↦
    { steps := 1
      evals_in_steps := congrArg some
        (zqf rfl rfl fun k ↦ by
          simp only [zq1v, encodeBool]
          cases k <;> cases b₁ <;> cases b₂ <;> rfl)
      steps_le_m := by simp }

noncomputable def zqcy :
    TM2ComputableInPolyTime (zq6 encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 && p.2) :=
  zq5j Bool.and

noncomputable def zqd9 :
    TM2ComputableInPolyTime (zq6 encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 || p.2) :=
  zq5j Bool.or

def zqn (n : ℕ) : List Unit := List.replicate n ()

noncomputable def zq5a {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) :
    TM2ComputableInPolyTime ea zqn (fun a ↦ (ea a).length) := by
  let M := zq2i αΓ Unit (fun _ ↦ some ())
  refine
    { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
      time := M.time, outputsFun := fun a ↦ ?_ }
  have hflt : (ea a).filterMap (fun _ ↦ some ()) = zqn (ea a).length := by
    dsimp only [zqn]
    induction ea a with | nil => rfl | cons _ _ ih => simp [List.replicate_succ, ih]
  simpa only [id_eq, hflt] using M.outputsFun (ea a)

noncomputable def zq8d :
    TM2ComputableInPolyTime (zq6 zqn zqn) zqn
      (fun p ↦ p.1 + p.2) :=
  let M := zq5a (zq6 zqn zqn)
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
    time := M.time, outputsFun := fun ⟨m, n⟩ ↦ by simpa [zqn] using M.outputsFun (m, n) }

abbrev zqfm : Fin 5 → Type | 0 => Unit ⊕ Unit | 1 | 2 | 3 | 4 => Unit

def zq5y : Fin 5 → TM2.Stmt zqfm (Fin 5) (Option (Unit ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)) (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 3 (fun _ ↦ ()) (.push 4 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
  | 3 =>
    .pop 3 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 4 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 4)) (.load (fun _ ↦ none) .halt))

def zq4m (l : Option (Fin 5)) (u₀ : List (Unit ⊕ Unit)) (n₁ n₂ n₃ n₄ : ℕ) :
    TM2.Cfg zqfm (Fin 5) (Option (Unit ⊕ Unit)) :=
  ⟨l, none, fun
    | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ ()
    | 3 => List.replicate n₃ () | 4 => List.replicate n₄ ()⟩

noncomputable def zq8b :
    TM2ComputableInPolyTime (zq6 zqn zqn) zqn
      (fun p ↦ p.1 * p.2) where
  tm :=
    { K := Fin 5, k₀ := 0, k₁ := 4, Γ := zqfm, Λ := Fin 5, main := 0,
      σ := Option (Unit ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := zq5y }
  inputAlphabet := Equiv.refl (Unit ⊕ Unit)
  outputAlphabet := Equiv.refl Unit
  time := (Polynomial.X + Polynomial.C 2) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
  outputsFun := fun ⟨m, n⟩ ↦ by
    let L := zq6 zqn zqn (m, n)
    let instΓ0 : Fintype (zqfm 0) := inferInstanceAs (Fintype (Unit ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Unit ⊕ Unit)).invFun
        (zq6 zqn zqn (m, n)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Unit).invFun (zqn (m * n)) =
        zqn (m * n) := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Unit ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 0) u a b 0 0)) =
          some (zq4m (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) 0 0) := by
      intro u; induction u with
      | nil =>
        intro a b; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with ⟨⟩ | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine zq8 ?_ (ih (a + 1) b)
          exact congrArg some (zqf rfl rfl fun i ↦ by
            fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine zq8 ?_ (ih a (b + 1))
          exact congrArg some (zqf rfl rfl fun i ↦ by
            fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
    have hinner : ∀ (b c out a : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 2) [] a b c out)) =
          some (zq4m (some 3) [] a 0 (c + b) (out + b)) := fun b ↦ by
      induction b with
      | zero =>
        intro c out a; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro c out a; rw [Nat.add_right_comm]
        have heq := ih (c + 1) (out + 1) a
        rw [show c + 1 + b = c + (b + 1) by omega, show out + 1 + b = out + (b + 1) by omega] at heq
        refine zq8 ?_ heq
        exact congrArg some (zqf rfl rfl fun i ↦ by
          fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
    have hrestore : ∀ (c b out a : ℕ), ∃ s ≤ c + 1,
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 3) [] a b c out)) =
          some (zq4m (some 1) [] a (b + c) 0 out) := fun c ↦ by
      induction c with
      | zero =>
        intro b out a; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ c ih =>
        intro b out a; rw [Nat.add_right_comm]
        have heq := ih (b + 1) out a
        rw [show b + 1 + c = b + (c + 1) by omega] at heq
        refine zq8 ?_ heq
        exact congrArg some (zqf rfl rfl fun i ↦ by
          fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
    have houter : ∀ (a b out : ℕ), ∃ s ≤ a * (2 * b + 3) + 1,
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 1) [] a b 0 out)) =
          some (zq4m (some 4) [] 0 b 0 (out + a * b)) := fun a ↦ by
      induction a with
      | zero =>
        intro b out; simp only [Nat.zero_mul, Nat.add_zero]
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b out
        have hstep0 : TM2.step zq5y (zq4m (some 1) [] (a + 1) b 0 out) =
            some (zq4m (some 2) [] a b 0 out) :=
          congrArg some (zqf rfl rfl fun i ↦ by
            fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
        have h1 := hinner b 0 out a; rw [Nat.zero_add] at h1
        have h2 := hrestore b 0 (out + b) a; rw [Nat.zero_add] at h2
        have h3 := ih b (out + b)
        rw [show out + b + a * b = out + (a + 1) * b by rw [Nat.succ_mul]; omega] at h3
        rcases zq8 hstep0 (zqe (zqe h1 h2) h3)
          with ⟨s, hs, hev⟩
        exact ⟨s, hs.trans (by
          have : (a + 1) * (2 * b + 3) = a * (2 * b + 3) + (2 * b + 3) :=
            Nat.add_one_mul a (2 * b + 3)
          omega), hev⟩
    have hclear : ∀ (b out : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 4) [] 0 b 0 out)) =
          some (zq4m none [] 0 0 0 out) := fun b ↦ by
      induction b with
      | zero =>
        intro out; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro out; rw [Nat.add_right_comm]
        refine zq8 ?_ (ih out)
        exact congrArg some (zqf rfl rfl fun i ↦ by
          fin_cases i <;> simp [zq5y, TM2.stepAux, zq4m, List.replicate_succ])
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = m := by
      simp [L, zqn, List.filter_append, List.filter_replicate]
    have hfr : (L.filter Sum.isRight).length = n := by
      simp [L, zqn, List.filter_append, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have ho0 := houter m n 0; rw [Nat.zero_add] at ho0
    have hev_final : ∃ s ≤ (L.length + 2) * (2 * L.length + 4),
        (flip bind (TM2.step zq5y))^[s] (some (zq4m (some 0) L 0 0 0 0)) =
          some (zq4m none [] 0 0 0 (m * n)) := by
      rcases zqe (zqe hs0 ho0) (hclear n (m * n))
        with ⟨s, hs, hev⟩
      have hlen : L.length = m + n := by simp [L, zqn]
      refine ⟨s, hs.trans ?_, hev⟩
      rw [hlen]
      have hmono : m * (2 * n + 3) ≤ (m + n) * (2 * (m + n) + 3) :=
        Nat.mul_le_mul (Nat.le_add_right m n) (by omega)
      have hexp1 : (m + n + 2) * (2 * (m + n) + 4) =
          (m + n + 2) * (2 * (m + n)) + (m + n + 2) * 4 := Nat.mul_add _ _ _
      have hexp2 : (m + n + 2) * (2 * (m + n)) =
          (m + n) * (2 * (m + n)) + 2 * (2 * (m + n)) := Nat.add_mul _ _ _
      have hexp3 : (m + n) * (2 * (m + n) + 3) =
          (m + n) * (2 * (m + n)) + (m + n) * 3 := Nat.mul_add _ _ _
      omega
    refine TM2OutputsInTime.mono
      (@zq2c (Fin 5) _ _ 0 4 zqfm instΓ0 (Fin 5) _ 0
        (Option (Unit ⊕ Unit)) _ none zq5y (L : List (zqfm 0))
        (List.replicate (m * n) () : List (zqfm 4))
        ((L.length + 2) * (2 * L.length + 4))
        (zq4m (some 0) L 0 0 0 0) (zq4m none [] 0 0 0 (m * n))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

noncomputable def zqcg {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (c : ℕ) : ∀ n : ℕ,
      TM2ComputableInPolyTime ea zqn (fun a ↦ c * (ea a).length ^ n)
  | 0 =>
    let h := zq58 ea zqn c
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | n + 1 =>
    let h := zqcg ea c n
    let hmul := (h.prodMk (zq5a ea)).comp zq8b
    { tm := hmul.tm, inputAlphabet := hmul.inputAlphabet, outputAlphabet := hmul.outputAlphabet,
      time := hmul.time,
      outputsFun := fun a ↦ by
        simpa [Function.comp_apply, pow_succ, ← mul_assoc] using hmul.outputsFun a }

noncomputable def zqar {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) : ∀ d : ℕ,
      TM2ComputableInPolyTime ea zqn
        (fun a ↦ ∑ i ∈ Finset.range d, q.coeff i * (ea a).length ^ i)
  | 0 =>
    let h := zq58 ea zqn 0
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | d + 1 =>
    let h₁ := zqar ea q d
    let h₂ := zqcg ea (q.coeff d) d
    let hsum := (h₁.prodMk h₂).comp zq8d
    { tm := hsum.tm, inputAlphabet := hsum.inputAlphabet, outputAlphabet := hsum.outputAlphabet,
      time := hsum.time,
      outputsFun := fun a ↦ by
        simpa [Function.comp_apply, Finset.sum_range_succ] using hsum.outputsFun a }

noncomputable def zqh4 {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) :
    TM2ComputableInPolyTime ea zqn (fun a ↦ q.eval (ea a).length) :=
  let h := zqar ea q (q.natDegree + 1)
  { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
    time := h.time,
    outputsFun := fun a ↦ by
      simpa [Polynomial.eval_eq_sum_range] using h.outputsFun a }

abbrev zqfi : Fin 4 → Type | 0 => Bool ⊕ Unit | 1 | 2 => Unit | 3 => Bool

def zq5w : Fin 4 → TM2.Stmt zqfi (Fin 4) (Option (Bool ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
        (.load (fun _ ↦ none) (.goto fun _ ↦ 1)) (.load (fun _ ↦ none) (.goto fun _ ↦ 3))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2))
      (.push 3 (fun _ ↦ true) (.load (fun _ ↦ none) .halt)))
  | 3 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3))
      (.push 3 (fun _ ↦ false) (.load (fun _ ↦ none) .halt)))

def zq4l (l : Option (Fin 4)) (u₀ : List (Bool ⊕ Unit)) (n₁ n₂ : ℕ) (out : List Bool) :
    TM2.Cfg zqfi (Fin 4) (Option (Bool ⊕ Unit)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ () | 3 => out⟩

noncomputable def zq9w :
    TM2ComputableInPolyTime (zq6 (id : List Bool → List Bool) zqn) encodeBool
      (fun p ↦ decide (p.1.length ≤ p.2)) where
  tm :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := zqfi, Λ := Fin 4, main := 0,
      σ := Option (Bool ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Unit)), m := zq5w }
  inputAlphabet := Equiv.refl (Bool ⊕ Unit)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨w, B⟩ ↦ by
    let L := zq6 (id : List Bool → List Bool) zqn (w, B)
    let instΓ0 : Fintype (zqfi 0) := inferInstanceAs (Fintype (Bool ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Bool ⊕ Unit)).invFun
        (zq6 (id : List Bool → List Bool) zqn (w, B)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodeBool (decide (w.length ≤ B))) =
        [decide (w.length ≤ B)] := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Bool ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step zq5w))^[s] (some (zq4l (some 0) u a b [])) =
          some (zq4l (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) []) := by
      intro u; induction u with
      | nil =>
        intro a b; refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with bit | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine zq8 ?_ (ih (a + 1) b)
          exact congrArg some (zqf rfl rfl fun i ↦ by
            fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine zq8 ?_ (ih a (b + 1))
          exact congrArg some (zqf rfl rfl fun i ↦ by
            fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
    have hclearT : ∀ b : ℕ, ∃ s ≤ b + 1,
        (flip bind (TM2.step zq5w))^[s] (some (zq4l (some 2) [] 0 b [])) =
          some (zq4l none [] 0 0 [true]) := fun b ↦ by
      induction b with
      | zero =>
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        rw [Nat.add_right_comm]
        refine zq8 ?_ ih
        exact congrArg some (zqf rfl rfl fun i ↦ by
          fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
    have hclearF : ∀ a : ℕ, ∃ s ≤ a + 1,
        (flip bind (TM2.step zq5w))^[s] (some (zq4l (some 3) [] a 0 [])) =
          some (zq4l none [] 0 0 [false]) := fun a ↦ by
      induction a with
      | zero =>
        refine zq8 ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        rw [Nat.add_right_comm]
        refine zq8 ?_ ih
        exact congrArg some (zqf rfl rfl fun i ↦ by
          fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
    have hcmp : ∀ (a b : ℕ), ∃ s ≤ a + b + 2,
        (flip bind (TM2.step zq5w))^[s] (some (zq4l (some 1) [] a b [])) =
          some (zq4l none [] 0 0 [decide (a ≤ b)]) := fun a ↦ by
      induction a with
      | zero =>
        intro b; simp only [Nat.zero_le, decide_true, Nat.zero_add]
        refine zq8 ?_ (hclearT b)
        exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b; cases b with
        | zero =>
          rw [show decide (a + 1 ≤ 0) = false by simp, Nat.add_zero]
          have hst : TM2.step zq5w (zq4l (some 1) [] (a + 1) 0 []) =
              some (zq4l (some 3) [] a 0 []) :=
            congrArg some (zqf rfl rfl fun i ↦ by
              fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
          rcases zq8 hst (hclearF a) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
        | succ b =>
          simp only [Nat.succ_le_succ_iff]
          have hst : TM2.step zq5w (zq4l (some 1) [] (a + 1) (b + 1) []) =
              some (zq4l (some 1) [] a b []) :=
            congrArg some (zqf rfl rfl fun i ↦ by
              fin_cases i <;> simp [zq5w, TM2.stepAux, zq4l, List.replicate_succ])
          rcases zq8 hst (ih b) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = w.length := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isLeft = w.map Sum.inl := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, zqn, List.filter_append, h1]
    have hfr : (L.filter Sum.isRight).length = B := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isRight = [] := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, zqn, List.filter_append, h1, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have hev_final : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step zq5w))^[s] (some (zq4l (some 0) L 0 0 [])) =
          some (zq4l none [] 0 0 [decide (w.length ≤ B)]) := by
      rcases zqe hs0 (hcmp w.length B) with ⟨s, hs, hev⟩
      have hlen : L.length = w.length + B := by simp [L, zqn]
      exact ⟨s, hs.trans (by omega), hev⟩
    refine TM2OutputsInTime.mono
      (@zq2c (Fin 4) _ _ 0 3 zqfi instΓ0 (Fin 4) _ 0
        (Option (Bool ⊕ Unit)) _ none zq5w (L : List (zqfi 0))
        ([decide (w.length ≤ B)] : List (zqfi 3))
        (2 * L.length + 3)
        (zq4l (some 0) L 0 0 []) (zq4l none [] 0 0 [decide (w.length ≤ B)])
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

end Turing

namespace Computability

open Turing

theorem zq1i.refl {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α) :
    zq1i ea ea L L :=
  ⟨id, zq12 ea, fun _ ↦ Iff.rfl⟩

theorem zq1i.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {L₁ : Set α} {L₂ : Set β} {L₃ : Set γ}
    (h₁₂ : zq1i ea eb L₁ L₂) (h₂₃ : zq1i eb ec L₂ L₃) :
    zq1i ea ec L₁ L₃ := by
  rcases h₁₂ with ⟨f, hf, hfL⟩; rcases h₂₃ with ⟨g, hg, hgL⟩
  exact ⟨g ∘ f, hf.comp hg, fun x ↦ (hfL x).trans (hgL (f x))⟩

end Computability

end

end PLM35

section PLM36

section

namespace Computability

def zq2 (n : ℕ) : List Unit := List.replicate n ()

@[simp] lemma zq3u (n : ℕ) : (zq2 n).length = n := by simp [zq2]

@[simp] lemma zqgm : zq2 0 = [] := by rfl

@[simp] lemma zqgl (n : ℕ) : zq2 (n + 1) = () :: zq2 n := by rfl

def zq1j {α : Type} (step : (α × ℕ) × List Bool → List Bool) (init : α → List Bool)
    (x : α) : ℕ → List Bool
  | 0 => init x
  | k + 1 => step ((x, k), zq1j step init x k)

@[simp] lemma zqiz {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) : zq1j step init x 0 = init x := by rfl

@[simp] lemma zq70 {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) (k : ℕ) :
    zq1j step init x (k + 1) = step ((x, k), zq1j step init x k) := by rfl

end Computability

namespace Turing

open Computability StateTransition

lemma zq5k {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b : TM2.Cfg Γ Λ σ} (h : TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
  zq8 h ⟨0, Nat.zero_le _, rfl⟩

lemma zq50 {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b c : TM2.Cfg Γ Λ σ} {n : ℕ}
    (ht : ∃ s ≤ n, (flip bind (TM2.step p))^[s] (some b) = some c)
    (h : TM2.step p a = some b) :
    ∃ s ≤ n + 1, (flip bind (TM2.step p))^[s] (some a) = some c :=
  zq8 h ht

abbrev zqbh (βΓ : Type) : Fin 3 → Type | 0 => Bool ⊕ (βΓ ⊕ βΓ) | 1 | 2 => βΓ

def zq8k {βΓ : Type} (b : Bool) : Bool ⊕ (βΓ ⊕ βΓ) → Option βΓ
  | .inr (.inl x) => if b then some x else none
  | .inr (.inr x) => if b then none else some x
  | .inl _ => none

def zq8j (βΓ : Type) (bOpt : Option βΓ) :
    Fin 3 → TM2.Stmt (zqbh βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))
  | 0 => .pop 0 (fun _ o ↦ (match o with | some (.inl b) => b | _ => false, none)) (.goto fun _ ↦ 1)
  | 1 => match bOpt with
    | none => .pop 0 (fun _ o ↦ (false, o)) (.branch (fun s ↦ s.2.isSome)
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 1)) (.load (fun _ ↦ (false, none)) .halt))
    | some d => .pop 0 (fun s o ↦ (s.1, o)) (.branch (fun s ↦ s.2.isSome)
        (.branch (fun s ↦ (s.2.bind (zq8k s.1)).isSome)
          (.push 1 (fun s ↦ (s.2.bind (zq8k s.1)).getD d)
            (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
          (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 2)))
  | 2 => zq2s 1 2 id
      (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
      (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) 2 none bOpt

def zq3k (βΓ : Type) (l : Option (Fin 3)) (flag : Bool)
    (u₀ : List (Bool ⊕ (βΓ ⊕ βΓ))) (u₁ u₂ : List βΓ) :
    TM2.Cfg (zqbh βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) :=
  ⟨l, (flag, none), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def zqb0 (βΓ : Type) [Fintype βΓ] :
    TM2ComputableInPolyTime
      (zq6 encodeBool (zq6 (id : List βΓ → List βΓ) (id : List βΓ → List βΓ)))
      (id : List βΓ → List βΓ) (fun p ↦ if p.1 then p.2.1 else p.2.2) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := zqbh βΓ, Λ := Fin 3, main := 0,
      σ := Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)), initialState := (false, none),
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ))), m := zq8j βΓ (zq1d βΓ) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
    let bOpt := zq1d βΓ; let zqb := zq8j βΓ bOpt
    let rest : List (Bool ⊕ (βΓ ⊕ βΓ)) := (y₁.map Sum.inl ++ y₂.map Sum.inr).map Sum.inr
    let L : List (Bool ⊕ (βΓ ⊕ βΓ)) := Sum.inl b :: rest
    have hL : zq6 encodeBool (zq6 id id) (b, (y₁, y₂)) = L := by
      simp [zq1v, encodeBool, L, rest]
    have hstep0 : TM2.step zqb (zq3k βΓ (some 0) false L [] []) =
        some (zq3k βΓ (some 1) b rest [] []) :=
      congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
    have hpick : rest.filterMap (zq8k b) = if b then y₁ else y₂ := by
      cases b <;> simp [rest, List.map_append, List.filterMap_append, List.filterMap_map,
        zq8k, Function.comp_def]
    have hev : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step zqb))^[s] (some (zq3k βΓ (some 0) false L [] [])) =
          some (zq3k βΓ none false [] [] (if b then y₁ else y₂)) := by
      rcases hb : bOpt with _ | d
      · have hnil : (if b then y₁ else y₂) = [] := by
          cases h : (if b then y₁ else y₂) with
          | nil => rfl
          | cons x _ =>
            have hs := zq1l x
            rw [show zq1d βΓ = none from hb] at hs; cases hs
        rw [hnil]
        have hclr : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (fl : Bool), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step zqb))^[s] (some (zq3k βΓ (some 1) fl u [] [])) =
              some (zq3k βΓ none false [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            intro fl; refine zq5k ?_; change some (TM2.stepAux (zqb 1) (fl, none) _) = _
            simp only [zqb, zq8j, hb, TM2.stepAux, zq3k]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            intro fl; rw [List.length_cons, Nat.add_right_comm]
            refine zq50 (ih false) ?_; change some (TM2.stepAux (zqb 1) (fl, none) _) = _
            simp only [zqb, zq8j, hb, TM2.stepAux, zq3k]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases zq8 hstep0 (hclr rest b) with ⟨s, hs, h⟩
        exact ⟨s, hs.trans (by simp [L]; omega), h⟩
      · have hflt : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step zqb))^[s] (some (zq3k βΓ (some 1) b u acc [])) =
              some (zq3k βΓ (some 2) false []
                ((u.filterMap (zq8k b)).reverse ++ acc) []) := fun u ↦ by
          induction u with
          | nil =>
            intro acc; refine zq5k ?_; change some (TM2.stepAux (zqb 1) (b, none) _) = _
            simp only [zqb, zq8j, hb, TM2.stepAux, zq3k, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons x _ ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpx : zq8k b x with _ | y
            · simp only [List.filterMap_cons_none hpx]; refine zq50 (ih acc) ?_
              change some (TM2.stepAux (zqb 1) (b, none) _) = _
              dsimp only [zqb, zq8j]; rw [hb]
              dsimp only [TM2.stepAux, zq3k, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpx, List.reverse_cons, List.append_assoc,
                List.singleton_append]; refine zq50 (ih (y :: acc)) ?_
              change some (TM2.stepAux (zqb 1) (b, none) _) = _
              dsimp only [zqb, zq8j]; rw [hb]
              dsimp only [TM2.stepAux, zq3k, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (zqf rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1 := hflt rest []; rw [List.append_nil, hpick] at h1
        let emptyStk : ∀ k : Fin 3, List (zqbh βΓ k) := fun _ ↦ []
        rw [show zq3k βΓ (some 2) false [] (if b then y₁ else y₂).reverse [] =
            ⟨some 2, (false, none),
              Function.update (Function.update emptyStk 1 (if b then y₁ else y₂).reverse) 2 []⟩
            from zqf rfl rfl fun i ↦ by fin_cases i <;> rfl] at h1
        have h2 := zq10 zqb 1 2 (by decide) id
          (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
          (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) (fun _ ↦ rfl) rfl
          2 none bOpt zq1l rfl emptyStk (if b then y₁ else y₂).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        rw [show (⟨none, (false, none), Function.update (Function.update emptyStk 1 []) 2
              (if b then y₁ else y₂)⟩ :
              TM2.Cfg (zqbh βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))) =
            zq3k βΓ none false [] [] (if b then y₁ else y₂)
            from zqf rfl rfl fun i ↦ by fin_cases i <;> rfl] at h2
        rcases zq8 hstep0 (zqe h1 h2) with ⟨s, hs, htot⟩
        have hlen : (if b then y₁ else y₂).length ≤ rest.length := by
          rw [← hpick]; exact List.length_filterMap_le (zq8k b) rest
        exact ⟨s, hs.trans (by simp [L]; omega), htot⟩
    let instΓ0 : Fintype (zqbh βΓ 0) := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ)))
    have hmi : List.map (Equiv.refl (Bool ⊕ (βΓ ⊕ βΓ))).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl βΓ).invFun (if b then y₁ else y₂) =
        if b then y₁ else y₂ := List.map_id _
    dsimp only [id_eq]; rw [hL, hmi, hmo]
    exact TM2OutputsInTime.mono (@zq2c (Fin 3) _ _ 0 2 (zqbh βΓ) instΓ0
      (Fin 3) _ 0 (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) _ (false, none) zqb L (if b then y₁ else y₂)
      (2 * L.length + 3) (zq3k βΓ (some 0) false L [] [])
      (zq3k βΓ none false [] [] (if b then y₁ else y₂))
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev)
      (by simp [L, rest])

noncomputable def zqe8 {β : Type} {eb : β → List Bool} {f : List Bool → β}
    {Λ : Type} [Fintype Λ] (main : Λ) (zqb : Λ → TM2.Stmt (fun _ : Bool ↦ Bool) Λ (Option Bool))
    (c : ℕ)
    (h : ∀ L, ∃ s ≤ L.length + c,
      (flip bind (TM2.step zqb))^[s] (some ⟨some main, none, fun | false => L | true => []⟩) =
        some ⟨none, none, fun | false => [] | true => eb (f L)⟩) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) eb f where
  tm := { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Λ, main := main,
          σ := Option Bool, initialState := none, m := zqb }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C c
  outputsFun L := by
    have hmi : List.map (Equiv.refl Bool).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl Bool).invFun (eb (f L)) = eb (f L) := List.map_id _
    dsimp only [id_eq]; rw [hmi, hmo]
    exact TM2OutputsInTime.mono
      (zq2c false true (fun _ ↦ Bool) Λ main (Option Bool) none zqb L (eb (f L))
        (L.length + c) ⟨some main, none, fun | false => L | true => []⟩
        ⟨none, none, fun | false => [] | true => eb (f L)⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩ (h L)) (by simp)

def zqcb : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ o ↦ o)
      (.push true (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => .pop false (fun _ o ↦ o) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ true)) (.load (fun _ ↦ none) .halt))

noncomputable def zqb4 :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  zqe8 false zqcb 2 fun L ↦ by
    let cfg (l : Option Bool) (u v : List Bool) :
        TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Option Bool) := ⟨l, none, fun | false => u | true => v⟩
    have hdrain : ∀ u : List Bool, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step zqcb))^[s] (some (cfg (some true) u [L.headD false])) =
          some (cfg none [] [L.headD false]) := fun u ↦ by
      induction u with
      | nil => exact zq5k (congrArg some (zqf rfl rfl fun k ↦ by cases k <;> rfl))
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        exact zq50 ih (congrArg some (zqf rfl rfl fun k ↦ by cases k <;> rfl))
    have h0 : TM2.step zqcb (cfg (some false) L []) =
        some (cfg (some true) L.tail [L.headD false]) :=
      congrArg some (zqf rfl rfl fun k ↦ by cases L <;> cases k <;> rfl)
    rcases zq8 h0 (hdrain L.tail) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

def zqf0 : Unit → TM2.Stmt (fun _ : Bool ↦ Bool) Unit (Option Bool)
  | () => zq2s false true id id id none () none (some false)

noncomputable def zqaq :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      List.reverse :=
  zqe8 () zqf0 1 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have htr := zq10 zqf0 false true (by decide) id id id none
      (fun _ ↦ rfl) rfl () none (some false) (fun _ ↦ rfl) rfl e L []
    rw [List.map_id, List.append_nil] at htr
    rw [show (Function.update (Function.update e false L) true []) = (fun | false => L | true => [])
      from funext fun | false => rfl | true => rfl,
      show (Function.update (Function.update e false []) true L.reverse) =
        (fun | false => [] | true => L.reverse) from funext fun | false => rfl | true => rfl] at htr
    exact htr

def zqau : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ _ ↦ none) (.goto fun _ ↦ true)
  | true => zq2s false true id id id none true none (some false)

noncomputable def zqap :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) :=
  zqe8 false zqau 2 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have h0 : TM2.step zqau ⟨some false, none, fun | false => L | true => []⟩ =
        some ⟨some true, none, Function.update (Function.update e false L.tail) true []⟩ :=
      congrArg some (zqf rfl rfl fun k ↦ by cases k <;> rfl)
    have h1 := zq10 zqau false true (by decide) id id id none
      (fun _ ↦ rfl) rfl true none (some false) (fun _ ↦ rfl) rfl e L.tail []
    rw [List.map_id, List.append_nil,
      show (Function.update (Function.update e false []) true L.tail.reverse) =
        (fun | false => [] | true => L.tail.reverse)
        from funext fun | false => rfl | true => rfl] at h1
    rcases zq8 h0 h1 with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

abbrev zqfu (K : Type) := K ⊕ Fin 8

abbrev zqbr (Λ : Type) := Λ ⊕ Fin 11

abbrev zqbu {K : Type} (Γ : K → Type) (αΓ : Type) : zqfu K → Type
  | .inl k => Γ k | .inr 0 => (αΓ ⊕ Unit) ⊕ Bool | .inr 1 | .inr 2 => αΓ
  | .inr 3 | .inr 4 | .inr 5 => Unit | .inr 6 | .inr 7 => Bool

abbrev zq8v (αΓ Γ₀ : Type) := Option (((αΓ ⊕ Unit) ⊕ Bool) ⊕ Γ₀)

def zq46 {K : Type} {Γ : K → Type} {αΓ : Type}
    (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xRev xFwd : List αΓ)
    (nRem nIdx nTmp : ℕ) (stRev out : List Bool) : ∀ k' : zqfu K, List (zqbu Γ αΓ k')
  | .inl k => ms k | .inr 0 => u₀ | .inr 1 => xRev | .inr 2 => xFwd
  | .inr 3 => List.replicate nRem () | .inr 4 => List.replicate nIdx ()
  | .inr 5 => List.replicate nTmp () | .inr 6 => stRev | .inr 7 => out

def zq13 {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} (k₀ : K) (v₀ : σ)
    (l : Option (zqbr Λ)) (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool))
    (xRev xFwd : List αΓ) (nRem nIdx nTmp : ℕ) (stRev out : List Bool) :
    TM2.Cfg (zqbu Γ αΓ) (zqbr Λ) (σ × zq8v αΓ (Γ k₀)) :=
  ⟨l, (v₀, none), zq46 ms u₀ xRev xFwd nRem nIdx nTmp stRev out⟩

def zq1q {K : Type} {Γ : K → Type} {Λ σ : Type} (k₀ k₁ : K) (main : Λ) (v₀ : σ)
    (m : Λ → TM2.Stmt Γ Λ σ) (αΓ : Type)
    (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ) :
    zqbr Λ → TM2.Stmt (zqbu Γ αΓ) (zqbr Λ) (σ × zq8v αΓ (Γ k₀))
  | .inl l => zq3s Sum.inl Sum.inl (some (.inr 7)) Prod.fst (fun s v ↦ (v, s.2)) (m l)
  | .inr l =>
    let go (i : Fin 11) := TM2.Stmt.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr i)
    match l with
    | 0 => match aOpt with
      | none => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
            (.push (.inr 3) (fun _ ↦ ()) (go 0))
            (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
              (go 0))) (go 1))
      | some d => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inl _))) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 0))
            (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
              (.push (.inr 3) (fun _ ↦ ()) (go 0))
              (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
                (go 0)))) (go 1))
    | 1 => .pop (.inr 3) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 2) (go 8))
    | 2 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inr (inA.symm (.inr b))))
        (.branch (fun s ↦ match s.2 with | some (.inr _) => true | _ => false)
          (.push (.inl k₀)
            (fun s ↦ match s.2 with | some (.inr z) => z | _ => inA.symm (.inr false)) (go 2))
          (go 3))
    | 3 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 5) (fun _ ↦ ()) (.push (.inl k₀) (fun _ ↦ inA.symm (.inl (.inr ()))) (go 3)))
          (.push (.inr 5) (fun _ ↦ ()) (go 4)))
    | 4 => .pop (.inr 5) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (.push (.inr 4) (fun _ ↦ ()) (go 4)) (go 5))
    | 5 => match aOpt with
      | none => .goto fun _ ↦ .inr 6
      | some d => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 2) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (.push (.inl k₀) (fun s ↦ inA.symm (.inl (.inl
                  (match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)))) (go 5)))
            (go 6))
    | 6 => match aOpt with
      | none => .goto fun _ ↦ .inl main
      | some d => .pop (.inr 2) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 6))
            (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inl main)))
    | 7 => .pop (.inl k₁) (fun _ o ↦ (v₀, o.map fun z ↦ .inl (.inr (outA z))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 7))
          (go 1))
    | 8 => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
        (.branch (fun s ↦ s.2.isSome) (go 8) (go 9))
    | 9 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 9) (go 10))
    | 10 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inl (.inr b)))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 7) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 10))
          (.load (fun _ ↦ (v₀, none)) .halt))

section IterHelpers

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type}
  (k₀ k₁ : K) (main : Λ) (v₀ : σ) (progM : Λ → TM2.Stmt Γ Λ σ)
  (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ)

lemma zqgb (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xr : List αΓ) (nr : ℕ)
    (sr : List Bool) (haOpt : ∀ _ : αΓ, aOpt.isSome) :
    ∃ s ≤ u₀.length + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 0)) (fun _ ↦ []) u₀ xr [] nr 0 0 sr [])) =
        some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ []) []
          ((u₀.filterMap fun | .inl (.inl a) => some a | _ => none).reverse ++ xr) []
          (nr + (u₀.filter fun | .inl (.inr _) => true | _ => false).length) 0 0
          ((u₀.filterMap fun | .inr b => some b | _ => none).reverse ++ sr) []) := by
  let c (l : Option (zqbr Λ)) (u : List ((αΓ ⊕ Unit) ⊕ Bool)) (x : List αΓ) (n : ℕ)
      (s : List Bool) : TM2.Cfg (zqbu Γ αΓ) (zqbr Λ) (σ × zq8v αΓ (Γ k₀)) :=
    zq13 k₀ v₀ l (fun _ ↦ []) u x [] n 0 0 s []
  have hnil : ∀ x n s, TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) [] x n s) = some (c (some (.inr 1)) [] x n s) := fun _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (zqf rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hun : ∀ cs x n s, TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inr ()) :: cs) x n s) =
      some (c (some (.inr 0)) cs x (n + 1) s) := fun _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (zqf rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [c, zq1q, zq13, zq46, TM2.stepAux,
          List.replicate_succ])
  have hbo : ∀ b cs x n s, TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inr b :: cs) x n s) =
      some (c (some (.inr 0)) cs x n (b :: s)) := fun _ _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (zqf rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hal : ∀ a cs x n s, TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inl a) :: cs) x n s) =
      some (c (some (.inr 0)) cs (a :: x) n s) := fun a _ _ _ _ ↦ by
    rcases ha : aOpt with _ | d
    · have := haOpt a; rw [ha] at this; cases this
    · exact congrArg some (zqf rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  induction u₀ generalizing xr nr sr with
  | nil => exact zq5k (hnil xr nr sr)
  | cons ch cs ih =>
    rw [List.length_cons, Nat.add_right_comm]
    rcases ch with (a | ⟨⟩) | b
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact zq8 (hal a cs xr nr sr) (ih (a :: xr) nr sr)
    · simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte, List.length_cons]
      rw [show nr + ((cs.filter fun | .inl (.inr _) => true | _ => false).length + 1) =
        (nr + 1) + (cs.filter fun | .inl (.inr _) => true | _ => false).length by omega]
      exact zq8 (hun cs xr nr sr) (ih xr (nr + 1) sr)
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact zq8 (hbo b cs xr nr sr) (ih xr nr (b :: sr))

lemma zqe4 (xr : List αΓ) (m k : ℕ) (st : List Bool) (acc : List (Γ k₀)) :
    ∃ s ≤ st.length + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k 0 st [])) =
        some (zq13 k₀ v₀ (some (.inr 3))
          (Function.update (fun _ ↦ []) k₀ (st.reverse.map (inA.symm ∘ Sum.inr) ++ acc))
          [] xr [] m k 0 [] []) := by
  induction st generalizing acc with
  | nil => exact zq5k (congrArg some (zqf rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | cons b _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    exact zq50 (ih (inA.symm (.inr b) :: acc)) (congrArg some (zqf rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [zq1q, zq13, zq46, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> rfl))

lemma zqf9 (xr : List αΓ) (m k t : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ k + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 3)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k t [] [])) =
        some (zq13 k₀ v₀ (some (.inr 4))
          (Function.update (fun _ ↦ []) k₀
            (List.replicate k (inA.symm (.inl (.inr ()))) ++ acc))
          [] xr [] m 0 (t + k + 1) [] []) := by
  induction k generalizing t acc with
  | zero => exact zq5k (congrArg some (zqf rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [zq1q, zq13, zq46, TM2.stepAux,
          List.replicate_succ]))
  | succ k ih =>
    rw [Nat.add_right_comm, show t + (k + 1) + 1 = (t + 1) + k + 1 by omega]
    have hrec := ih (t + 1) (inA.symm (.inl (.inr ())) :: acc)
    rw [show List.replicate k (inA.symm (.inl (.inr ()))) ++ inA.symm (.inl (.inr ())) :: acc =
        List.replicate (k + 1) (inA.symm (.inl (.inr ()))) ++ acc by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
        List.replicate_succ]] at hrec
    exact zq50 hrec (congrArg some (zqf rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [zq1q, zq13, zq46, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [zq1q, zq13, zq46, TM2.stepAux,
          List.replicate_succ]))

lemma zqeo (ms : ∀ k : K, List (Γ k)) (xr : List αΓ) (m t i : ℕ) :
    ∃ s ≤ t + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 4)) ms [] xr [] m i t [] [])) =
        some (zq13 k₀ v₀ (some (.inr 5)) ms [] xr [] m (i + t) 0 [] []) := by
  induction t generalizing i with
  | zero => exact zq5k (congrArg some (zqf rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | succ t ih =>
    rw [Nat.add_right_comm, show i + (t + 1) = (i + 1) + t by omega]
    exact zq50 (ih (i + 1)) (congrArg some (zqf rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [zq1q, zq13, zq46, TM2.stepAux,
          List.replicate_succ]))

lemma zqgr (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (xr xf : List αΓ) (m k : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ xr.length + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 5)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr xf m k 0 [] [])) =
        some (zq13 k₀ v₀ (some (.inr 6))
          (Function.update (fun _ ↦ []) k₀
            (xr.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc))
          [] [] (xr.reverse ++ xf) m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xr with
    | nil => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xr generalizing xf acc with
    | nil => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
        List.singleton_append]
      exact zq50 (ih (a :: xf) (inA.symm (.inl (.inl a)) :: acc))
        (congrArg some (zqf rfl rfl fun
          | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
              simp [zq1q, zq13, zq46, TM2.stepAux, *]
          | .inr j => by fin_cases j <;> rfl))

lemma zqg2 (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (ms : ∀ k : K, List (Γ k)) (xr xf : List αΓ) (m k : ℕ) :
    ∃ s ≤ xf.length + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 6)) ms [] xr xf m k 0 [] [])) =
        some (zq13 k₀ v₀ (some (.inl main)) ms [] (xf.reverse ++ xr) [] m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xf with
    | nil => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xf generalizing xr with
    | nil => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact zq50 (ih (a :: xr)) (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))

lemma zqdu (xr : List αΓ) (m k : ℕ) (u : List (Γ k₁)) (acc : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 7)) (Function.update (fun _ ↦ []) k₁ u)
          [] xr [] m k 0 acc [])) =
        some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
          [] xr [] m k 0 (u.reverse.map outA ++ acc) []) := by
  induction u generalizing acc with
  | nil =>
    refine zq5k ?_
    change some (TM2.stepAux (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [zq1q, zq13, zq46, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (zqf rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [zq46, *]
      | .inr j => by fin_cases j <;> rfl)
  | cons z _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    refine zq50 (ih (outA z :: acc)) ?_
    change some (TM2.stepAux (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [zq1q, zq13, zq46, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (zqf rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [zq46, *]
      | .inr j => by fin_cases j <;> rfl)

lemma zqff (xr : List αΓ) (k : ℕ) (st : List Bool) :
    ∃ s ≤ xr.length + k + st.length + 3,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 8)) (fun _ ↦ []) [] xr [] 0 k 0 st [])) =
        some (zq13 k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] st.reverse) := by
  let p := zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt
  let c (l : Option (zqbr Λ)) (x : List αΓ) (n : ℕ) (u o : List Bool) :
      TM2.Cfg (zqbu Γ αΓ) (zqbr Λ) (σ × zq8v αΓ (Γ k₀)) :=
    zq13 k₀ v₀ l (fun _ ↦ []) [] x [] 0 n 0 u o
  have h8 : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 8)) u k st [])) =
        some (c (some (.inr 9)) [] k st []) := fun u ↦ by
    induction u with
    | nil => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons _ _ ih =>
      rw [List.length_cons, Nat.add_right_comm]
      exact zq50 ih (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h9 : ∀ n : ℕ, ∃ s ≤ n + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 9)) [] n st [])) =
        some (c (some (.inr 10)) [] 0 st []) := fun n ↦ by
    induction n with
    | zero => exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ _ ih =>
      rw [Nat.add_right_comm]
      exact zq50 ih (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl
        | .inr j => by fin_cases j <;> simp [p, c, zq1q, zq13, zq46, TM2.stepAux,
            List.replicate_succ]))
  have h10 : ∀ u acc : List Bool, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 10)) [] 0 u acc)) =
        some (c none [] 0 [] (u.reverse ++ acc)) := fun u ↦ by
    induction u with
    | nil => intro _; exact zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons b _ ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact zq50 (ih (b :: acc)) (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h10s := h10 st []; rw [List.append_nil] at h10s
  rcases zqe (zqe (h8 xr) (h9 k)) h10s with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

lemma zqe9 (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (L : List αΓ) (m k : ℕ) (sk : List Bool) :
    let inStep :=
      (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
        sk.map Sum.inr).map inA.symm
    ∃ s ≤ 2 * L.length + 2 * k + sk.length + 7,
      (flip bind (TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0
          sk.reverse [])) =
        some (zq13 k₀ v₀ (some (.inl main)) (Function.update (fun _ ↦ []) k₀ inStep)
          [] L.reverse [] m (k + 1) 0 [] []) := by
  intro inStep
  have hs1 : TM2.step (zq1q k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0 sk.reverse []) =
      some (zq13 k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ [])
        [] L.reverse [] m k 0 sk.reverse []) :=
    congrArg some (zqf rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [zq1q, zq13, zq46, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [zq1q, zq13, zq46, TM2.stepAux,
          List.replicate_succ])
  have hp2 := zqe4 k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k sk.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
  have hp3 := zqf9 k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k 0
    (sk.map (inA.symm ∘ Sum.inr))
  rw [Nat.zero_add] at hp3
  let acc3 := List.replicate k (inA.symm (.inl (.inr ()))) ++ sk.map (inA.symm ∘ Sum.inr)
  have hp4 := zqeo k₀ k₁ main v₀ progM inA outA aOpt
    (Function.update (fun _ ↦ []) k₀ acc3) L.reverse m (k + 1) 0
  rw [Nat.zero_add] at hp4
  have hp5 := zqgr k₀ k₁ main v₀ progM inA outA aOpt haOpt L.reverse [] m (k + 1) acc3
  have hin : L.reverse.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc3 = inStep := by
    simp [inStep, acc3, List.map_append, List.map_map, List.append_assoc, Function.comp_def]
  rw [hin, List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
  have hp6 := zqg2 k₀ k₁ main v₀ progM inA outA aOpt haOpt
    (Function.update (fun _ ↦ []) k₀ inStep) [] L m (k + 1)
  rw [List.append_nil] at hp6
  rcases zq8 hs1 (zqe (zqe (zqe
    (zqe hp2 hp3) hp4) hp5) hp6) with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

end IterHelpers

noncomputable def zqbi {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} (bound : α → ℕ) (init : α → List Bool)
    {step : (α × ℕ) × List Bool → List Bool}
    (Mstep : TM2ComputableInPolyTime
      (zq6 (zq6 ea Computability.zq2) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (zq1j step init x j).length ≤ S.eval (ea x).length) :
    TM2ComputableInPolyTime
      (fun x ↦ zq6 (zq6 ea Computability.zq2)
        (id : List Bool → List Bool) ((x, bound x), init x))
      (id : List Bool → List Bool) (fun x ↦ zq1j step init x (bound x)) := by
  let _ := Mstep.tm.kDecidableEq; let _ := Mstep.tm.kFin
  let _ := Mstep.tm.ΛFin; let _ := Mstep.tm.σFin; let _ := Mstep.tm.Γk₀Fin
  let k₀ := Mstep.tm.k₀; let k₁ := Mstep.tm.k₁; let main := Mstep.tm.main
  let v₀ := Mstep.tm.initialState; let pm := Mstep.tm.m
  let inA := Mstep.inputAlphabet; let outA := Mstep.outputAlphabet
  let zqb := zq1q k₀ k₁ main v₀ pm αΓ inA outA (zq1d αΓ)
  let pIter : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * S + Polynomial.C 9 +
    Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)
  let pTime : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) + Polynomial.X * pIter +
    (Polynomial.C 2 * Polynomial.X + S + Polynomial.C 4)
  refine
    { tm := { K := zqfu Mstep.tm.K, k₀ := .inr 0, k₁ := .inr 7, Γ := zqbu Mstep.tm.Γ αΓ,
              Λ := zqbr Mstep.tm.Λ, main := .inr 0,
              σ := Mstep.tm.σ × zq8v αΓ (Mstep.tm.Γ k₀), initialState := (v₀, none),
              Γk₀Fin := inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool)), m := zqb }
      inputAlphabet := Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool), outputAlphabet := Equiv.refl Bool
      time := pTime, outputsFun := fun x ↦ ?_ }
  let L := ea x; let B := bound x; let s₀ := init x
  let W := zq6 (zq6 ea Computability.zq2)
    (id : List Bool → List Bool) ((x, B), s₀)
  have hN : W.length = L.length + B + s₀.length := by
    simp [W, L, B, s₀, Computability.zq3u]; omega
  have hS_mono : ∀ j ≤ B, (zq1j step init x j).length ≤ S.eval W.length := fun j hj ↦
    (hS x j hj).trans (S.zq6k (by change L.length ≤ W.length; omega))
  have hp0 := zqgb k₀ k₁ main v₀ pm inA outA (zq1d αΓ) W [] 0 [] zq1l
  have hW_x : (W.filterMap fun | .inl (.inl a) => some a | _ => none) = L := by
    simp [W, L, zq1v, Computability.zq2, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hW_b : (W.filter fun | .inl (.inr _) => true | _ => false).length = B := by
    simp [W, zq1v, Computability.zq2, List.map_append, List.map_map,
      List.filter_append, List.filter_map, Function.comp_def]
  have hW_s : (W.filterMap fun | .inr b => some b | _ => none) = s₀ := by
    simp [W, zq1v, Computability.zq2, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [List.append_nil, List.append_nil, Nat.zero_add, hW_x, hW_b, hW_s] at hp0
  have hOneIter : ∀ (k m : ℕ), k + (m + 1) = B →
      ∃ s ≤ pIter.eval W.length,
        (flip bind (TM2.step zqb))^[s]
          (some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] (m + 1) k 0 (zq1j step init x k).reverse [])) =
          some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m (k + 1) 0 (zq1j step init x (k + 1)).reverse []) := by
    intro k m hkm
    let sk := zq1j step init x k; let sk1 := zq1j step init x (k + 1)
    let inStep : List (Mstep.tm.Γ k₀) :=
      (zq6 (zq6 ea Computability.zq2) (id : List Bool → List Bool)
        ((x, k), sk)).map inA.invFun
    let outStep : List (Mstep.tm.Γ k₁) := sk1.map outA.invFun
    have hprep := zqe9 k₀ k₁ main v₀ pm inA outA (zq1d αΓ)
      zq1l L m k sk
    have hin_eq :
        (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
          sk.map Sum.inr).map inA.symm = inStep := by
      simp [inStep, L, zq1v, Computability.zq2, List.map_append,
        List.map_map, Function.comp_def]
    dsimp only at hprep; rw [hin_eq] at hprep
    let mkStk : (∀ j, List (Mstep.tm.Γ j)) → ∀ k', List (zqbu Mstep.tm.Γ αΓ k') :=
      fun S ↦ zq46 S [] L.reverse [] m (k + 1) 0 [] []
    let initM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := initList Mstep.tm inStep
    let haltM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := haltList Mstep.tm outStep
    rw [show zq13 k₀ v₀ (some (.inl main))
          (Function.update (fun _ ↦ []) k₀ inStep) [] L.reverse [] m (k + 1) 0 [] [] =
        zq19 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM from
      zqf rfl rfl fun
        | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
            simp [zq19, mkStk, initM, initList, zq13, zq46, k₀, *]
        | .inr j => by fin_cases j <;> rfl] at hprep
    have hout := Mstep.outputsFun ((x, k), sk)
    have hrun : ∃ s ≤ Mstep.time.eval
        (zq6 (zq6 ea Computability.zq2) (id : List Bool → List Bool)
          ((x, k), sk)).length,
        (flip bind (TM2.step zqb))^[s]
          (some (zq19 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM)) =
          some (zq19 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM) :=
      ⟨hout.steps, hout.steps_le_m, zq73 Sum.inl Sum.inl (some (.inr 7))
        Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        mkStk (fun _ _ ↦ rfl)
        (fun S j u ↦ funext fun
          | .inl j' => by
            by_cases hj : j' = j
            · subst hj; simp [mkStk, zq46]
            · rw [Function.update_of_ne (a := (Sum.inl j' : zqfu Mstep.tm.K))
                (a' := Sum.inl j) (fun h ↦ hj (Sum.inl.inj h))]; simp [mkStk, zq46, hj]
          | .inr j' => by fin_cases j' <;> rfl)
        (pm : Mstep.tm.Λ → TM2.Stmt (fun j ↦ zqbu Mstep.tm.Γ αΓ (.inl j)) Mstep.tm.Λ Mstep.tm.σ)
        zqb (fun _ ↦ rfl) hout.steps (by exact hout.evals_in_steps)⟩
    rw [show zq19 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM =
        zq13 k₀ v₀ (some (.inr 7))
          (Function.update (fun _ ↦ []) k₁ outStep) [] L.reverse [] m (k + 1) 0 [] [] from
      zqf rfl rfl fun
        | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;>
            simp [zq19, mkStk, haltM, haltList, zq13, zq46, k₁, *]
        | .inr j => by fin_cases j <;> rfl] at hrun
    have hp7 := zqdu k₀ k₁ main v₀ pm inA outA (zq1d αΓ)
      L.reverse m (k + 1) outStep []
    rw [show outStep.reverse.map outA ++ [] = sk1.reverse by
      simp [outStep, ← List.map_reverse]] at hp7
    rcases zqe (zqe hprep hrun) hp7 with ⟨s, hs, h⟩
    have hsk_le : sk.length ≤ S.eval W.length := hS_mono k (by omega)
    have hsk1_le : sk1.length ≤ S.eval W.length := hS_mono (k + 1) (by omega)
    have hout_len : outStep.length = sk1.length := by simp [outStep]
    have hMstep_time : Mstep.time.eval (zq6 (zq6 ea Computability.zq2)
          (id : List Bool → List Bool) ((x, k), sk)).length ≤
        (Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)).eval W.length := by
      rw [Polynomial.eval_comp]; refine Mstep.time.zq6k ?_
      simp only [zq69, Computability.zq3u, id_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      change L.length + k + sk.length ≤ 2 * W.length + S.eval W.length; omega
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pIter, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  have hLoop : ∀ (m k : ℕ), k + m = B →
      ∃ s ≤ m * pIter.eval W.length + 1,
        (flip bind (TM2.step zqb))^[s]
          (some (zq13 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m k 0 (zq1j step init x k).reverse [])) =
          some (zq13 k₀ v₀ (some (.inr 8)) (fun _ ↦ [])
            [] L.reverse [] 0 B 0 (zq1j step init x B).reverse []) := by
    intro m; induction m with
    | zero =>
      intro k hkm; obtain rfl : k = B := by omega
      rw [Nat.zero_mul, Nat.zero_add]
      refine zq5k (congrArg some (zqf rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ m ih =>
      intro k hkm
      rcases zqe (hOneIter k m hkm) (ih (k + 1) (by omega)) with ⟨s, hs, h⟩
      exact ⟨s, hs.trans (by rw [Nat.add_one_mul]; omega), h⟩
  have hpClean := zqff k₀ k₁ main v₀ pm inA outA (zq1d αΓ)
    L.reverse B (zq1j step init x B).reverse
  rw [List.reverse_reverse, List.length_reverse, List.length_reverse] at hpClean
  have hev : ∃ s ≤ pTime.eval W.length,
      (flip bind (TM2.step zqb))^[s]
        (some (zq13 k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])) =
        some (zq13 k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (zq1j step init x B)) := by
    rcases zqe (zqe hp0 (hLoop B 0 (by omega))) hpClean
      with ⟨s, hs, h⟩
    have hmul : B * pIter.eval W.length ≤ W.length * pIter.eval W.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hfin : (zq1j step init x B).length ≤ S.eval W.length := hS_mono B le_rfl
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  let instΓ0 : Fintype (zqbu Mstep.tm.Γ αΓ (.inr 0)) :=
    inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool))
  have hmi : List.map (Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool)).invFun W = W := List.map_id W
  have hmo : List.map (Equiv.refl Bool).invFun (zq1j step init x B) =
      zq1j step init x B := List.map_id _
  dsimp only [id_eq]; change TM2OutputsInTime _ (List.map _ W) _ _; rw [hmi, hmo]
  exact @zq2c (zqfu Mstep.tm.K) _ _ (.inr 0) (.inr 7)
    (zqbu Mstep.tm.Γ αΓ) instΓ0 (zqbr Mstep.tm.Λ) _ (.inr 0)
    (Mstep.tm.σ × zq8v αΓ (Mstep.tm.Γ k₀)) _ (v₀, none) zqb
    W (zq1j step init x B) (pTime.eval W.length)
    (zq13 k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])
    (zq13 k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (zq1j step init x B))
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩ hev

end Turing

namespace Computability

lemma zq3n {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    zq0 (zq6 ea eb) ea Prod.fst := zq2p ea eb

lemma zq3m {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    zq0 (zq6 ea eb) eb Prod.snd := zq2n ea eb

lemma zq7y {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    zq0 ea eb (fun _ ↦ b) := zq1z ea eb b

theorem zq0.of_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → β} (hf : zq0 ea eb f) (h : ∀ x, f x = g x) :
    zq0 ea eb g := by have hfg : f = g := funext h; rwa [← hfg]

theorem zq0.zq8m {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : List αΓ → List βΓ}
    (hg : zq0 (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g (ea x)) : zq0 ea eb f := by
  rcases zqt.mp hg with ⟨M⟩
  exact zqt.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (ea a) }⟩

theorem zq7r {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (p : αΓ → Option βΓ) :
    zq0 (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.filterMap p) := by
  let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite βΓ
  exact ⟨Turing.zq2i αΓ βΓ p⟩

theorem zq5e {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] (g : αΓ → βΓ) :
    zq0 (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.map g) :=
  (zq7r (some ∘ g)).of_eq fun L ↦ by
    induction L with | nil => rfl | cons _ _ _ => simp

theorem zq0.not {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : zq0 ea encodeBool f) :
    zq0 ea encodeBool (fun x ↦ !(f x)) := hf.comp ⟨Turing.zqcu⟩

theorem zq0.and {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : zq0 ea encodeBool f) (hg : zq0 ea encodeBool g) :
    zq0 ea encodeBool (fun x ↦ f x && g x) :=
  (hf.prodMk hg).comp ⟨Turing.zqcy⟩

theorem zq0.or {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : zq0 ea encodeBool f) (hg : zq0 ea encodeBool g) :
    zq0 ea encodeBool (fun x ↦ f x || g x) :=
  (hf.prodMk hg).comp ⟨Turing.zqd9⟩

theorem zq0.zqdv {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : zq0 ea encodeBool f) (hg : zq0 ea encodeBool g) :
    zq0 ea encodeBool (fun x ↦ f x == g x) :=
  (hf.prodMk hg).comp ⟨Turing.zq5j (fun a b ↦ a == b)⟩

theorem zq0.ite {α β αΓ βΓ : Type} [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {c : α → Bool} {f g : α → β}
    (hc : zq0 ea encodeBool c) (hf : zq0 ea eb f)
    (hg : zq0 ea eb g) :
    zq0 ea eb (fun x ↦ if c x then f x else g x) := by
  let _ := Fintype.ofFinite βΓ
  rcases zqt.mp (hc.prodMk (hf.prodMk hg)) with ⟨Mp⟩
  let Ms := Turing.zqb0 βΓ
  let Msel : Turing.TM2ComputableInPolyTime (zq6 encodeBool (zq6 eb eb)) eb
      (fun p : Bool × (β × β) ↦ if p.1 then p.2.1 else p.2.2) :=
    { tm := Ms.tm, inputAlphabet := Ms.inputAlphabet, outputAlphabet := Ms.outputAlphabet,
      time := Ms.time,
      outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
        have hout := Ms.outputsFun (b, (eb y₁, eb y₂))
        have heq : (if b then eb y₁ else eb y₂) = eb (if b then y₁ else y₂) := by cases b <;> rfl
        rw [heq] at hout; exact hout }
  exact zqt.mpr ⟨Mp.comp Msel⟩

theorem zq1b {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    zq0 ea zq2 (fun x ↦ (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.zq5a ea⟩

theorem zq33 :
    zq0 (zq6 zq2 zq2) zq2 (fun p ↦ p.1 + p.2) :=
  ⟨Turing.zq8d⟩

theorem zq1u :
    zq0 (zq6 zq2 zq2) zq2 (fun p ↦ p.1 * p.2) :=
  ⟨Turing.zq8b⟩

theorem zq5b : zq0 zq2 zq2 Nat.succ :=
  (((zq12 zq2).prodMk (zq7y 1)).comp
    zq33).of_eq fun _ ↦ rfl

theorem zq66 {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (q : Polynomial ℕ) : zq0 ea zq2 (fun x ↦ q.eval (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.zqh4 ea q⟩

lemma zq92 (b : Bool) :
    zq0 zq2 (id : List Bool → List Bool) (fun n ↦ List.replicate n b) :=
  (zq5e (fun _ : Unit ↦ b)).zq8m fun n ↦ by simp [zq2]

theorem zq21 :
    zq0 (zq6 zq2 zq2) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  (((zq3n.comp (zq92 true)).prodMk zq3m).comp
    ⟨Turing.zq9w⟩).of_eq fun ⟨_, _⟩ ↦ by simp

theorem zq49 :
    zq0 (zq6 zq2 zq2) encodeBool
      (fun p ↦ decide (p.1 < p.2)) :=
  (((zq3n.comp zq5b).prodMk zq3m).comp
    zq21).of_eq fun ⟨_, _⟩ ↦ rfl

theorem zq38 :
    zq0 (zq6 zq2 zq2) encodeBool
      (fun p ↦ decide (p.1 = p.2)) := by
  refine (zq21.and
    ((zq3m.prodMk zq3n).comp zq21)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a = b
  · simp [h]
  · simp only [Function.comp_apply, decide_eq_false h, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]; omega

theorem zq7z :
    zq0 encodeBool (id : List Bool → List Bool) (fun b ↦ [b]) :=
  (zq12 (id : List Bool → List Bool)).zq8m fun _ ↦ rfl

theorem zq2q :
    zq0 (zq6 (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 ++ p.2) :=
  (zq5e (Sum.elim id id : Bool ⊕ Bool → Bool)).zq8m fun ⟨_, _⟩ ↦ by
    simp [zq1v, Function.comp_def]

theorem zq7p :
    zq0 (zq6 encodeBool (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 :: p.2) :=
  (zq5e (Sum.elim id id : Bool ⊕ Bool → Bool)).zq8m fun ⟨_, _⟩ ↦ by
    simp [zq1v, encodeBool, Function.comp_def]

theorem zq59 :
    zq0 (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  ⟨Turing.zqb4⟩

theorem zq6u :
    zq0 (id : List Bool → List Bool) (id : List Bool → List Bool) List.reverse :=
  ⟨Turing.zqaq⟩

theorem zq7q :
    zq0 (id : List Bool → List Bool) (id : List Bool → List Bool) List.tail := by
  have hrt : zq0 (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) := ⟨Turing.zqap⟩
  exact (hrt.comp zq6u).of_eq fun L ↦ by simp

theorem zq6b :
    zq0 (zq6 zq2 encodeBool) (id : List Bool → List Bool)
      (fun p ↦ List.replicate p.1 p.2) :=
  (zq0.ite zq3m (zq3n.comp (zq92 true))
    (zq3n.comp (zq92 false))).of_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl

theorem zq0.zq7h {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
    (hbound : zq0 ea zq2 bound)
    (hinit : zq0 ea (id : List Bool → List Bool) init)
    (hstep : zq0
      (zq6 (zq6 ea zq2) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (zq1j step init x j).length ≤ S.eval (ea x).length) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq1j step init x (bound x)) := by
  rcases zqt.mp hbound with ⟨Mb⟩
  rcases zqt.mp hstep with ⟨Mstep⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let ea' : α → List ((αΓ ⊕ Unit) ⊕ Bool) := fun x ↦
    zq6 (zq6 ea zq2) (id : List Bool → List Bool) ((x, bound x), init x)
  have hprep : zq0 ea ea' id := by
    rcases zqt.mp
      (((zq12 ea).prodMk hbound).prodMk hinit) with ⟨Mp⟩
    exact zqt.mpr ⟨{ Mp with outputsFun := fun a ↦ Mp.outputsFun a }⟩
  exact hprep.comp ⟨Turing.zqbi bound init Mstep S hS⟩

theorem zq0.exists_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : zq0 ea zq2 bound)
    (hP : zq0 (zq6 ea zq2) encodeBool P) :
    zq0 ea encodeBool (fun x ↦ (List.range (bound x)).any (fun i ↦ P (x, i))) := by
  rcases zqt.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ [p.2.headD false || P p.1]
  have hinv : ∀ x k, zq1j step (fun _ ↦ [false]) x k =
      [(List.range k).any (fun i ↦ P (x, i))] := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [zq70, ih]; simp [step, List.range_succ]
  have hiter := hbound.zq7h (zq7y [false]) (step := step)
    (((zq3m.comp zq59).or (zq3n.comp hP)).comp
      zq7z)
    (Polynomial.C 1) fun x j _ ↦ by rw [hinv x j]; simp
  exact (hiter.comp zq59).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x)]; rfl

theorem zq0.forall_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : zq0 ea zq2 bound)
    (hP : zq0 (zq6 ea zq2) encodeBool P) :
    zq0 ea encodeBool (fun x ↦ (List.range (bound x)).all (fun i ↦ P (x, i))) :=
  (hbound.exists_lt hP.not).not.of_eq fun x ↦ by
    induction bound x with | zero => rfl | succ k ih => simp [List.range_succ, ih]

theorem zq0.zqcs {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : zq0 ea zq2 bound)
    (hP : zq0 (zq6 ea zq2) encodeBool P) :
    zq0 ea zq2
      (fun x ↦ ((List.range (bound x)).filter (fun i ↦ P (x, i))).length) := by
  rcases zqt.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ if P p.1 then true :: p.2 else p.2
  have hinv : ∀ x k, (zq1j step (fun _ ↦ []) x k).length =
      ((List.range k).filter (fun i ↦ P (x, i))).length := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [zq70]; cases h : P (x, k) <;> simp [step, h, ih, List.range_succ]
  rcases hbound.zq57 with ⟨B, hB⟩
  have hiter := hbound.zq7h (zq7y []) (step := step)
    (zq0.ite (zq3n.comp hP)
      (((zq7y true).prodMk zq3m).comp zq7p) zq3m) B fun x j hj ↦ by
    rw [hinv x j]; exact (List.length_filter_le _ _).trans (by
      simp only [List.length_range]; exact hj.trans (by simpa [zq3u] using hB x))
  exact (hiter.comp (zq1b (id : List Bool → List Bool))).of_eq
    fun x ↦ hinv x (bound x)

theorem zq0.zqcz {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → Bool}
    (hbound : zq0 ea zq2 bound)
    (hf : zq0 (zq6 ea zq2) encodeBool f) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (bound x)).map (fun i ↦ f (x, i))) := by
  rcases zqt.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ f p.1 :: p.2
  have hinv : ∀ x k, zq1j step (fun _ ↦ []) x k =
      ((List.range k).map (fun i ↦ f (x, i))).reverse := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [zq70, ih]; simp [step, List.range_succ]
  rcases hbound.zq57 with ⟨B, hB⟩
  have hiter := hbound.zq7h (zq7y []) (step := step)
    (((zq3n.comp hf).prodMk zq3m).comp zq7p) B fun x j hj ↦ by
    rw [hinv x j]; simp only [List.length_reverse, List.length_map, List.length_range]
    exact hj.trans (by simpa [zq3u] using hB x)
  exact (hiter.comp zq6u).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x), List.reverse_reverse]

theorem zq0.zq7t {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : zq0 ea zq2 bound)
    (hf : zq0 (zq6 ea zq2) (id : List Bool → List Bool) f) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (bound x)).flatMap (fun i ↦ f (x, i))) := by
  rcases zqt.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ p.2 ++ f p.1
  have hinv : ∀ x k, zq1j step (fun _ ↦ []) x k =
      (List.range k).flatMap (fun i ↦ f (x, i)) := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [zq70, ih]; simp [step, List.range_succ]
  rcases hbound.zq57 with ⟨Bb, hBb⟩
  rcases hf.zq57 with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  have hlen : ∀ x j, j ≤ bound x →
      ((List.range j).flatMap (fun i ↦ f (x, i))).length ≤ j * C.eval (ea x).length := fun x j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append]
      have h1 := ih (by omega)
      have hbf := hBf (x, j); simp only [id_eq, zq69, zq3u] at hbf
      have hbi : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [zq3u] using hBb x)
      have h2 : (f (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.zq6k (by omega))
      rw [Nat.add_one_mul]; omega
  exact (hbound.zq7h (zq7y []) (step := step)
    ((zq3m.prodMk (zq3n.comp hf)).comp zq2q) (Bb * C) fun x j hj ↦ by
      rw [hinv x j, Polynomial.eval_mul]
      exact (hlen x j hj).trans (Nat.mul_le_mul_right _
        (hj.trans (by simpa [zq3u] using hBb x)))).of_eq fun x ↦ hinv x (bound x)

theorem zq31 :
    zq0 (zq6 zq2 zq2) zq2 (fun p ↦ p.1 - p.2) := by
  let enc := zq6 zq2 zq2
  let init : ℕ × ℕ → List Bool := fun p ↦ List.replicate p.1 true
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have hinv : ∀ p k, zq1j step init p k = List.replicate (p.1 - k) true := fun ⟨a, _⟩ k ↦ by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [zq70, ih]; dsimp only [step]
      cases h : a - k with
      | zero => simp [show a - (k + 1) = 0 by omega]
      | succ m => simp [show a - (k + 1) = m by omega, List.replicate_succ]
  have hiter := zq3m.zq7h (ea := enc) (init := init) (step := step)
    (zq3n.comp (zq92 true)) (zq3m.comp zq7q) Polynomial.X
    fun ⟨a, b⟩ j _ ↦ by
      rw [hinv (a, b) j]; simp only [enc, List.length_replicate, Polynomial.eval_X,
        zq69, zq3u]; omega
  exact (hiter.comp (zq1b (id : List Bool → List Bool))).of_eq
    fun ⟨a, b⟩ ↦ by dsimp only [Function.comp_apply]; rw [hinv (a, b) b]; simp

theorem zq5i :
    zq0 (zq6 (id : List Bool → List Bool) zq2) encodeBool
      (fun p ↦ p.1.getD p.2 false) := by
  let enc := zq6 (id : List Bool → List Bool) zq2
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have htail_drop : ∀ (k : ℕ) (L : List Bool), (L.drop k).tail = L.drop (k + 1) := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hinv : ∀ p k, zq1j step Prod.fst p k = p.1.drop k := fun ⟨L, _⟩ k ↦ by
    induction k with | zero => rfl | succ k ih => rw [zq70, ih]; exact htail_drop k L
  have hdrop_head : ∀ (k : ℕ) (L : List Bool), (L.drop k).headD false = L.getD k false := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hiter := zq3m.zq7h (ea := enc) (step := step) zq3n
    (zq3m.comp zq7q) Polynomial.X fun ⟨L, i⟩ j _ ↦ by
      rw [hinv (L, i) j]; simp only [enc, List.length_drop, Polynomial.eval_X,
        zq69, id_eq, zq3u]; omega
  exact (hiter.comp zq59).of_eq fun ⟨L, i⟩ ↦ by
    dsimp only [Function.comp_apply]; rw [hinv (L, i) i]; exact hdrop_head i L

lemma zqch (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]; simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

theorem zq45 :
    zq0 (zq6 zq2 zq2) zq2 (fun p ↦ p.1 / p.2) := by
  let enc := zq6 (zq6 zq2 zq2) zq2
  have ha : zq0 enc zq2 (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := zq3n.comp zq3n
  have hb : zq0 enc zq2 (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := zq3n.comp zq3m
  have hpos : zq0 enc encodeBool (fun q : (ℕ × ℕ) × ℕ ↦ decide (0 < q.1.2)) :=
    ((zq7y 0).prodMk hb).comp zq49
  have hle : zq0 enc encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ decide ((q.2 + 1) * q.1.2 ≤ q.1.1)) :=
    ((((zq3m.comp zq5b).prodMk hb).comp
      zq1u).prodMk ha).comp zq21
  refine (zq3n.zqcs (hpos.and hle)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbp : 0 < b := Nat.pos_of_ne_zero hb0
    have hpred : (fun i ↦ decide (0 < b) && decide ((i + 1) * b ≤ a)) =
        (fun i ↦ decide (i < a / b)) := funext fun i ↦ by
      simp only [hbp, decide_true, Bool.true_and, decide_eq_decide]
      exact ⟨fun h ↦ by have := (Nat.le_div_iff_mul_le hbp).mpr h; omega,
        fun h ↦ (Nat.le_div_iff_mul_le hbp).mp (by omega)⟩
    rw [hpred]; exact zqch a (a / b) (Nat.div_le_self a b)

theorem zq7k :
    zq0 (zq6 zq2 zq2) zq2 (fun p ↦ p.1 % p.2) :=
  ((zq3n.prodMk ((zq3m.prodMk zq45).comp
    zq1u)).comp zq31).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only [Function.comp_apply]; have h := Nat.div_add_mod a b; omega

theorem zq76 : zq0 zq2 zq2 Nat.sqrt := by
  let enc := zq6 zq2 zq2
  have hi1 : zq0 enc zq2 (fun q : ℕ × ℕ ↦ q.2 + 1) :=
    zq3m.comp zq5b
  have hle : zq0 enc encodeBool
      (fun q : ℕ × ℕ ↦ decide ((q.2 + 1) * (q.2 + 1) ≤ q.1)) :=
    (((hi1.prodMk hi1).comp zq1u).prodMk zq3n).comp
      zq21
  refine ((zq12 zq2).zqcs hle).of_eq fun n ↦ ?_
  have hpred : (fun i ↦ decide ((i + 1) * (i + 1) ≤ n)) = (fun i ↦ decide (i < Nat.sqrt n)) :=
    funext fun i ↦ by
      simp only [decide_eq_decide]
      exact ⟨fun h ↦ by have := Nat.le_sqrt.mpr h; omega, fun h ↦ Nat.le_sqrt.mp (by omega)⟩
  dsimp only [id_eq]; rw [hpred]; exact zqch n (Nat.sqrt n) (Nat.sqrt_le_self n)

end Computability

end

end PLM36

section PLM56

section

open Computability

namespace zqcr.Computability

theorem zq8n {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : zq0 ea (id : List Bool → List Bool) f)
    (hg : zq0 ea (id : List Bool → List Bool) g) :
    zq0 ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp zq2q

theorem zqcw {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fb : α → Bool}
    (hfn : zq0 ea zq2 fn)
    (hfb : zq0 ea encodeBool fb) :
    zq0 ea (id : List Bool → List Bool) (fun x ↦ List.replicate (fn x) (fb x)) :=
  (hfn.prodMk hfb).comp zq6b

end zqcr.Computability

end

end PLM56

section PLM0

section

open Finset Function Relation

namespace Digraph

section ConverseAndSymmetry

variable {V : Type*}

def reverse (D : Digraph V) : Digraph V where Adj u v := D.Adj v u

@[simp] theorem reverse_reverse (D : Digraph V) : D.reverse.reverse = D := rfl

end ConverseAndSymmetry

end Digraph

namespace SimpleGraph

section ToDigraph

variable {V : Type*}

end ToDigraph

end SimpleGraph

namespace Digraph

section GaloisAndOrientation

variable {V : Type*}

end GaloisAndOrientation

end Digraph

namespace Digraph

section GraphOrientationBridge

variable {V : Type*}

end GraphOrientationBridge

section NeighborhoodsAndDegrees

variable {V : Type*}

end NeighborhoodsAndDegrees

end Digraph

namespace SimpleGraph

section Hakimi

variable {V : Type*} [Fintype V]

end Hakimi

end SimpleGraph

namespace Digraph

section Morphisms

variable {V W : Type*}

end Morphisms

end Digraph

end

end PLM0

section PLM4

section

open Function

namespace Digraph

section DirectedCliqueNumber

variable {V W : Type*}

end DirectedCliqueNumber

end Digraph

namespace Digraph

section FinDigraphEncoding

abbrev zq1g : Type := Σ n : ℕ, Digraph (Fin n)

noncomputable def zqo (I : zq1g) : List Bool :=
  let _ := Classical.decRel I.2.Adj
  (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)

lemma zqdr (I : zq1g) :
    zqo I =
      (let _ := Classical.decRel I.2.Adj
       (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)) :=
  rfl

@[simp] lemma zq2v (I : zq1g) :
    (zqo I).length = I.1 * I.1 := by
  simp [zqo, List.length_flatMap, List.sum_replicate]

lemma zq8y (I : zq1g) (i j : Fin I.1) :
    i.1 * I.1 + j.1 < (zqo I).length := by
  rw [zq2v]
  exact (Nat.add_lt_add_left j.2 (i.1 * I.1)).trans_le
    ((Nat.succ_mul i.1 I.1).symm ▸ Nat.mul_le_mul_right I.1 i.2)

theorem zq74 (I : zq1g) (i j : Fin I.1) :
    (zqo I)[i.1 * I.1 + j.1]'(zq8y I i j) =
      let _ := Classical.decRel I.2.Adj
      decide (I.2.Adj i j) := by
  let d := Classical.decRel I.2.Adj
  let f : Fin I.1 → List Bool := fun a ↦
    (List.finRange I.1).map fun b ↦ @decide (I.2.Adj a b) (d a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]
          exact (Nat.add_lt_add_left j.2 (k * I.1)).trans_le
            ((Nat.succ_mul k I.1).symm ▸ Nat.mul_le_mul_right I.1 hk)) =
        (f (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen, Nat.add_one_mul]; omega)]
        have hsub : (k + 1) * I.1 + j.1 - (f a).length = k * I.1 + j.1 := by
          rw [hlen, Nat.add_one_mul]
          omega
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  have h := haux (List.finRange I.1) i.1 (by simp)
  simpa [zqo, f, List.getElem_map, List.getElem_finRange] using h

theorem zqdj (I : zq1g) (i j : Fin I.1) :
    (zqo I).getD (i.1 * I.1 + j.1) false =
      let _ := Classical.decRel I.2.Adj
      decide (I.2.Adj i j) := by
  have hlt : i.1 * I.1 + j.1 < (zqo I).length := zq8y I i j
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    zq74]

theorem zq3i (I : zq1g) (i j : Fin I.1) :
    (zqo I).getD (i.1 * I.1 + j.1) false = true ↔ I.2.Adj i j := by
  rw [zqdj]
  let _ := Classical.decRel I.2.Adj
  exact decide_eq_true_iff

theorem zqc7 : Function.Injective zqo := by
  rintro ⟨n, D⟩ ⟨m, E⟩ h
  have hlen : n * n = m * m := by
    simpa [zq2v] using congrArg List.length h
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact absurd hlen (Nat.mul_self_lt_mul_self hlt).ne
    · rfl
    · exact absurd hlen (Nat.mul_self_lt_mul_self hgt).ne'
  subst hnm
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext i j
  rw [← zq3i ⟨n, D⟩ i j,
    ← zq3i ⟨n, E⟩ i j, h]

end FinDigraphEncoding

end Digraph

end

end PLM4

section PLM28

section

open Finset

namespace Digraph

section DirectedPath

variable {V : Type*}

end DirectedPath

section DirectedCycle

variable {V : Type*}

def zq24 (D : Digraph V) (C : List V) : Prop :=
  ∃ h : C ≠ [], C.Nodup ∧ C.IsChain D.Adj ∧ D.Adj (C.getLast h) (C.head h)

@[simp] theorem zqb8 {D : Digraph V} {C : List V} :
    D.zq24 C ↔
      ∃ h : C ≠ [], C.Nodup ∧ C.IsChain D.Adj ∧ D.Adj (C.getLast h) (C.head h) := .rfl

theorem zq24.ne_nil {D : Digraph V} {C : List V} (hC : D.zq24 C) :
    C ≠ [] := hC.1

theorem zq24.nodup {D : Digraph V} {C : List V} (hC : D.zq24 C) :
    C.Nodup := hC.2.1

theorem zq24.isChain {D : Digraph V} {C : List V} (hC : D.zq24 C) :
    C.IsChain D.Adj := hC.2.2.1

theorem zq24.zqad {D : Digraph V} {C : List V} (hC : D.zq24 C) :
    D.Adj (C.getLast hC.ne_nil) (C.head hC.ne_nil) := hC.2.2.2

theorem zq24.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {C : List V}
    (hC : D₁.zq24 C) : D₂.zq24 C :=
  ⟨hC.ne_nil, hC.nodup, hC.isChain.imp fun _ _ hadj ↦ hle hadj, hle hC.zqad⟩

end DirectedCycle

section OneFactor

variable {V : Type*}

end OneFactor

end Digraph

end

end PLM28

section PLM31

section

open Finset Function Relation

namespace Digraph

section Hamiltonian

variable {V : Type*}

def IsHamiltonian (D : Digraph V) : Prop :=
  ∃ C : List V, D.zq24 C ∧ ∀ v : V, v ∈ C

theorem isHamiltonian_iff {D : Digraph V} :
    D.IsHamiltonian ↔ ∃ C : List V, D.zq24 C ∧ ∀ v : V, v ∈ C := .rfl

theorem IsHamiltonian.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₁.IsHamiltonian) :
    D₂.IsHamiltonian :=
  let ⟨C, hC, hmem⟩ := h
  ⟨C, hC.mono hle, hmem⟩

end Hamiltonian

section DirectedCutAndDegreeSums

variable {V : Type*}

end DirectedCutAndDegreeSums

section SemidegreeThresholds

variable {V : Type*}

end SemidegreeThresholds

section RotationalTournamentAndSharpness

section DijoinDegreesAndCuts

variable {V W : Type*}

end DijoinDegreesAndCuts

end RotationalTournamentAndSharpness

end Digraph

end

end PLM31

section PLM37

section

namespace Digraph

section Hamiltonian

variable {V : Type*}

theorem zq44 [Fintype V] {D : Digraph V} (h2 : 2 ≤ Fintype.card V) :
    D.IsHamiltonian ↔
      ∃ e : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          D.Adj (e i)
            (e ⟨(i.1 + 1) % Fintype.card V, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) := by
  classical
  rw [isHamiltonian_iff]
  constructor
  · rintro ⟨C, hC, hmem⟩
    have hcard : C.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hC.nodup, ← Finset.card_univ]
      exact congrArg Finset.card (Finset.ext fun v ↦ by simp [hmem v])
    let f : Fin (Fintype.card V) → V := fun i ↦ C[i.1]'(by omega)
    have hinj : Function.Injective f := by
      intro i j hij
      have hmk := (List.nodup_iff_injective_getElem.mp hC.nodup)
        (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
      exact Fin.ext (Fin.mk.inj hmk)
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, Fintype.card_fin _⟩
    refine ⟨Equiv.ofBijective f hbij, fun i ↦ ?_⟩
    change D.Adj (C[i.1]'(by omega)) (C[(i.1 + 1) % Fintype.card V]'(by
      have := Nat.mod_lt (i.1 + 1) (by omega : 0 < Fintype.card V); omega))
    by_cases hlt : i.1 + 1 < Fintype.card V
    · have hmod : (i.1 + 1) % Fintype.card V = i.1 + 1 := Nat.mod_eq_of_lt hlt
      simpa only [hmod] using List.isChain_iff_getElem.mp hC.isChain i.1 (by omega)
    · have hi_last : i.1 = C.length - 1 := by omega
      have hmod0 : (i.1 + 1) % Fintype.card V = 0 := by
        rw [show i.1 + 1 = Fintype.card V by omega, Nat.mod_self]
      have hL : C[i.1]'(by omega) = C.getLast hC.ne_nil := by
        rw [List.getLast_eq_getElem]; congr 1
      have hH : C[(i.1 + 1) % Fintype.card V]'(by
          have := Nat.mod_lt (i.1 + 1) (by omega : 0 < Fintype.card V); omega) =
          C.head hC.ne_nil := by
        rw [List.head_eq_getElem_zero]; congr 1
      rw [hL, hH]
      exact hC.zqad
  · rintro ⟨e, hadj⟩
    let C : List V := (List.finRange (Fintype.card V)).map e
    have hne : C ≠ [] := by
      rw [← List.length_pos_iff, List.length_map, List.length_finRange]; omega
    have hnd : C.Nodup := (List.nodup_finRange _).map e.injective
    have hchain : C.IsChain D.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      rw [List.length_map, List.length_finRange] at hi
      simp only [C, List.getElem_map, List.getElem_finRange]
      have hlt : i + 1 < Fintype.card V := by omega
      simpa [Nat.mod_eq_of_lt hlt] using hadj ⟨i, by omega⟩
    have hlast : D.Adj (C.getLast hne) (C.head hne) := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      have hlen : C.length = Fintype.card V := by simp [C]
      simp only [C, hlen, List.getElem_map, List.getElem_finRange]
      have hlast' := hadj ⟨Fintype.card V - 1, by omega⟩
      have hmod0 : (Fintype.card V - 1 + 1) % Fintype.card V = 0 := by
        rw [show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self]
      simpa [hmod0] using hlast'
    refine ⟨C, zqb8.mpr ⟨hne, hnd, hchain, hlast⟩, fun v ↦ ?_⟩
    simp only [C, List.mem_map, List.mem_finRange, true_and]
    exact ⟨e.symm v, e.apply_symm_apply v⟩

theorem zqdm : ¬ (⊥ : Digraph V).IsHamiltonian := by
  rintro ⟨C, hC, _⟩
  have h1 : 1 ≤ C.length := List.length_pos_iff.mpr hC.ne_nil
  by_cases h2 : 2 ≤ C.length
  · exact (List.isChain_iff_getElem.mp hC.isChain 0 (by omega) : (⊥ : Digraph V).Adj _ _)
  · exact (hC.zqad : (⊥ : Digraph V).Adj _ _)

end Hamiltonian

end Digraph

namespace Computability

def zq62 : Set Digraph.zq1g :=
  {I | 2 ≤ I.1 ∧ I.2.IsHamiltonian}

@[simp] 
lemma zq4j {I : Digraph.zq1g} :
    I ∈ zq62 ↔ 2 ≤ I.1 ∧ I.2.IsHamiltonian := by rfl

def zq1r : Set Digraph.zq1g :=
  {I | 3 ≤ I.1 ∧ I.2.IsHamiltonian}

@[simp] 
lemma zq39 {I : Digraph.zq1g} :
    I ∈ zq1r ↔ 3 ≤ I.1 ∧ I.2.IsHamiltonian := by rfl

def zq4u : Digraph.zq1g :=
  ⟨3, ⟨fun i j ↦ j.1 = (i.1 + 1) % 3⟩⟩

def zq5g : Digraph.zq1g :=
  ⟨3, ⊥⟩

theorem zq8r :
    zq4u ∈ zq1r :=
  ⟨le_rfl, (Digraph.zq44 (by decide)).mpr
    ⟨Equiv.refl (Fin 3), fun _ ↦ rfl⟩⟩

theorem zqbl :
    zq5g ∉ zq62 :=
  fun h ↦ Digraph.zqdm (V := Fin 3) h.2

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

end LocalCombinators

end Computability

end

end PLM37

section PLM44

section

namespace Computability

def zqa (k : ℕ) : List Bool := List.replicate k true ++ [false]

lemma zq94 (k : ℕ) : zqa k = List.replicate k true ++ [false] := rfl

@[simp] lemma zqdd (k : ℕ) : (zqa k).length = k + 1 := by
  simp [zqa]

end Computability

end

end PLM44

section PLM45

section

namespace Computability

theorem zq0.zqcl {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : zq0 ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : zq0 ea eb f := by
  rcases zqt.mp hg with ⟨M⟩
  exact zqt.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma zqan [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) ea Prod.fst := zq2p ea eb

lemma zqc6 [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) eb Prod.snd := zq2n ea eb

lemma zqf1 [Finite αΓ] (b : β) :
    zq0 ea eb (fun _ ↦ b) := zq1z ea eb b

lemma zqik {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp zq38

lemma zqi3 {f g : α → List Bool} (hf : zq0 ea id f)
    (hg : zq0 ea id g) :
    zq0 ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp zq2q

lemma zqg9 {f : α → List Bool} {g : α → ℕ} (hf : zq0 ea id f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp zq5i

end LocalCombinators

def zq3g (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter (fun q ↦ !(L.getD q false))).length

lemma zqav (L : List Bool) (p : ℕ) :
    zq3g L p = ((List.range p).filter (fun q ↦ !(L.getD q false))).length := rfl

def zq4f (L : List Bool) (r : ℕ) : ℕ :=
  ((List.range L.length).filter (fun p ↦ L.getD p false && decide (zq3g L p = r))).length

lemma zqce (L : List Bool) (r : ℕ) :
    zq4f L r =
      ((List.range L.length).filter
        (fun p ↦ L.getD p false && decide (zq3g L p = r))).length := rfl

lemma zqb6 (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

lemma zq80 (k : ℕ) (rest : List Bool) {q : ℕ} (hq : q < k) :
    (zqa k ++ rest).getD q false = true := by
  rw [zq94, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hq]), List.getElem?_replicate]
  simp [hq]

lemma zq81 (k : ℕ) (rest : List Bool) :
    (zqa k ++ rest).getD k false = false := by
  rw [zq94, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

lemma zq7m (k : ℕ) (rest : List Bool) (q : ℕ) :
    (zqa k ++ rest).getD (k + 1 + q) false = rest.getD q false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp [show k + 1 + q - (k + 1) = q by omega]

lemma zq4a (k : ℕ) (rest : List Bool) {p : ℕ}
    (hp : p ≤ k) : zq3g (zqa k ++ rest) p = 0 := by
  rw [zqav, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  have hqk : q < k := (List.mem_range.mp hq).trans_le hp
  rw [zq80 k rest hqk]
  simp

lemma zq5z (k : ℕ) (rest : List Bool) (q : ℕ) :
    zq3g (zqa k ++ rest) (k + 1 + q) = zq3g rest q + 1 := by
  rw [zqav, zqb6 (k + 1) q, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have h1 : ((List.range k).filter fun i ↦ !((zqa k ++ rest).getD i false)).length =
      0 := zq4a k rest le_rfl
  have h2 : ([k].filter fun i ↦ !((zqa k ++ rest).getD i false)).length = 1 := by
    rw [List.filter_cons, zq81]
    simp
  have h3 : (((List.range q).map (k + 1 + ·)).filter
      fun i ↦ !((zqa k ++ rest).getD i false)).length = zq3g rest q := by
    rw [List.filter_map, List.length_map, zqav]
    congr 1; refine List.filter_congr fun i _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [zq7m]
  omega

theorem zq9e (k : ℕ) (rest : List Bool) (r : ℕ) :
    zq4f (zqa k ++ rest) r =
      match r with | 0 => k | r' + 1 => zq4f rest r' := by
  rw [zqce, List.length_append, zqdd, zqb6 (k + 1),
    List.range_succ, List.filter_append, List.filter_append, List.length_append,
    List.length_append]
  have hmid : ([k].filter fun p ↦ (zqa k ++ rest).getD p false &&
      decide (zq3g (zqa k ++ rest) p = r)).length = 0 := by
    rw [List.filter_cons, zq81]
    simp
  cases r with
  | zero =>
    have hpre : ((List.range k).filter fun p ↦ (zqa k ++ rest).getD p false &&
        decide (zq3g (zqa k ++ rest) p = 0)).length = k := by
      rw [List.filter_eq_self.mpr fun p hp ↦ ?_, List.length_range]
      have hpk : p < k := List.mem_range.mp hp
      rw [zq80 k rest hpk,
        zq4a k rest hpk.le]
      rfl
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (zqa k ++ rest).getD p false &&
          decide (zq3g (zqa k ++ rest) p = 0)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
      simp [zq5z]
    dsimp only; omega
  | succ r' =>
    have hpre : ((List.range k).filter fun p ↦ (zqa k ++ rest).getD p false &&
        decide (zq3g (zqa k ++ rest) p = r' + 1)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      have hpk : p < k := List.mem_range.mp hp
      simp [zq4a k rest hpk.le]
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (zqa k ++ rest).getD p false &&
          decide (zq3g (zqa k ++ rest) p = r' + 1)).length =
        zq4f rest r' := by
      rw [List.filter_map, List.length_map, zqce]
      congr 1; refine List.filter_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [zq7m, zq5z]
      simp
    dsimp only; omega

@[simp] theorem zq9a (ts : List ℕ) (r : ℕ) :
    zq4f (ts.flatMap zqa) r = ts.getD r 0 := by
  induction ts generalizing r with
  | nil => simp [zq4f]
  | cons k ts ih =>
    rw [List.flatMap_cons, zq9e]
    cases r with
    | zero => rfl
    | succ r' => exact ih r'

theorem zqab :
    zq0 (zq6 (id : List Bool → List Bool) zq2) zq2
      (fun p ↦ zq3g p.1 p.2) :=
  zqc6.zqcs (zqg9 (zqan.comp zqan) zqc6).not

theorem zq6l :
    zq0 (zq6 (id : List Bool → List Bool) zq2) zq2
      (fun p ↦ zq4f p.1 p.2) := by
  let enc := zq6 (id : List Bool → List Bool) zq2
  have hbound : zq0 enc zq2 (fun p : List Bool × ℕ ↦ p.1.length) :=
    zqan.comp (zq1b (id : List Bool → List Bool))
  have hL : zq0 (zq6 enc zq2) (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := zqan.comp zqan
  have hr : zq0 (zq6 enc zq2) zq2
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) := zqan.comp zqc6
  have hfb : zq0 (zq6 enc zq2) zq2
      (fun q : (List Bool × ℕ) × ℕ ↦ zq3g q.1.1 q.2) :=
    (hL.prodMk zqc6).comp zqab
  exact hbound.zqcs ((zqg9 hL zqc6).and (zqik hfb hr))

theorem zq68 :
    zq0 zq2 (id : List Bool → List Bool) zqa :=
  zqi3 (((zq12 zq2).prodMk (zqf1 true)).comp
    zq6b) (zqf1 [false])

end Computability

end

end PLM45

section PLM46

section

namespace Computability

abbrev zq8z (n : ℕ) : Type := Fin n × Bool

abbrev zq2l (n : ℕ) : Type := zq8z n × zq8z n × zq8z n

namespace zq2l

def zq5o {n : ℕ} (c : zq2l n) (τ : Fin n → Bool) : Prop :=
  τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2

@[simp] lemma zqa6 {n : ℕ} {c : zq2l n} {τ : Fin n → Bool} :
    c.zq5o τ ↔ τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2 := Iff.rfl

instance zqhp {n : ℕ} (c : zq2l n) (τ : Fin n → Bool) :
    Decidable (c.zq5o τ) :=
  inferInstanceAs (Decidable (τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2))

end zq2l

structure zq5 where
  
  numVars : ℕ
  
  clauses : List (zq2l numVars)
  deriving DecidableEq

theorem zq5.ext {Φ₁ Φ₂ : zq5}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hn hc; subst hn; cases hc; rfl

namespace zq5

def IsSatisfiable (Φ : zq5) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.zq5o τ

@[simp] lemma zq9y {Φ : zq5} :
    Φ.IsSatisfiable ↔ ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.zq5o τ := Iff.rfl

instance zqgx (Φ : zq5) : Decidable Φ.IsSatisfiable :=
  inferInstanceAs (Decidable (∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.zq5o τ))

end zq5

def zq4y : Set zq5 := {Φ | Φ.IsSatisfiable}

@[simp] lemma zq77 {Φ : zq5} :
    Φ ∈ zq4y ↔ Φ.IsSatisfiable := Iff.rfl

def zqi (Φ : zq5) : List Bool :=
  zqa Φ.numVars ++ Φ.clauses.flatMap fun c ↦
    zqa c.1.1.1 ++ zqa (cond c.1.2 1 0) ++
    zqa c.2.1.1.1 ++ zqa (cond c.2.1.2 1 0) ++
    zqa c.2.2.1.1 ++ zqa (cond c.2.2.2 1 0)

lemma zqbx (Φ : zq5) :
    zqi Φ = zqa Φ.numVars ++ Φ.clauses.flatMap fun c ↦
      zqa c.1.1.1 ++ zqa (cond c.1.2 1 0) ++
      zqa c.2.1.1.1 ++ zqa (cond c.2.1.2 1 0) ++
      zqa c.2.2.1.1 ++ zqa (cond c.2.2.2 1 0) := rfl

def zqak {n : ℕ} (c : zq2l n) : List ℕ :=
  [c.1.1.1, cond c.1.2 1 0, c.2.1.1.1, cond c.2.1.2 1 0, c.2.2.1.1, cond c.2.2.2 1 0]

def zq88 (Φ : zq5) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap zqak

lemma zq79 (Φ : zq5) :
    zqi Φ = (zq88 Φ).flatMap zqa := by
  rw [zqbx, zq88, List.flatMap_cons, List.flatMap_assoc]
  congr 1; exact List.flatMap_congr fun _ _ ↦ by simp [zqak, List.append_assoc]

lemma zq82 (ts : List ℕ) :
    (ts.flatMap zqa).filterMap (fun b ↦ if b then none else some ()) =
      zq2 ts.length := by
  induction ts with
  | nil => simp [zqgm]
  | cons k ts ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [List.flatMap_cons, List.filterMap_append, zq94, List.filterMap_append, hrep,
      ih, List.length_cons, zqgl]; rfl

lemma zqb1 (Φ : zq5) :
    (zqi Φ).filterMap (fun b ↦ if b then none else some ()) =
      zq2 (1 + 6 * Φ.clauses.length) := by
  rw [zq79, zq82]
  congr 1; simp [zq88, zqak, List.length_flatMap, List.map_const',
    List.sum_replicate, Nat.add_comm, Nat.mul_comm]

lemma zqf6 {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 6)
    (L : List α) (j r : ℕ) (hr : r < 6) :
    (L.flatMap f).getD (6 * j + r) 0 = (L[j]?.map fun a ↦ (f a).getD r 0).getD 0 := by
  induction L generalizing j with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; omega)]
      simp [List.getD_eq_getElem?_getD]
    | succ j' =>
      rw [List.getElem?_append_right (by rw [hf]; omega),
        show 6 * (j' + 1) + r - (f a).length = 6 * j' + r by rw [hf]; omega,
        ← List.getD_eq_getElem?_getD, ih j']; rfl

lemma zq89 (Φ : zq5) (r : ℕ) :
    zq4f (zqi Φ) r = (zq88 Φ).getD r 0 := by
  rw [zq79, zq9a]

lemma zq8l (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
  cases b <;> rfl

lemma zq9k (Φ : zq5) (j r : ℕ) (hr : r < 6) :
    zq4f (zqi Φ) (6 * j + (r + 1)) =
      (Φ.clauses[j]?.map fun c ↦ (zqak c).getD r 0).getD 0 := by
  rw [show 6 * j + (r + 1) = (6 * j + r) + 1 by omega, zq89,
    zq88, List.getD_cons_succ, zqf6 _ (fun _ ↦ rfl) Φ.clauses j r hr]

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma zqic [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) ea Prod.fst := zq2p ea eb

lemma zqi7 [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) eb Prod.snd := zq2n ea eb

lemma zq61 [Finite αΓ] (b : β) :
    zq0 ea eb (fun _ ↦ b) := zq1z ea eb b

lemma zqgt {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp zq33

lemma zqi8 {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp zq1u

lemma zqi9 {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp zq31

lemma zqi2 {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp zq45

lemma zqir {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp zq38

lemma zqd1 {f g : α → List Bool} (hf : zq0 ea id f)
    (hg : zq0 ea id g) :
    zq0 ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp zq2q

end LocalCombinators

theorem zqbw :
    zq0 zqi (id : List Bool → List Bool) zqi :=
  (zq12 (id : List Bool → List Bool)).zq8m fun _ ↦ rfl

theorem zq2u :
    zq0 zqi zq2 (fun Φ ↦ Φ.numVars) :=
  ((zqbw.prodMk (zq61 0)).comp zq6l).of_eq
    fun Φ ↦ zq89 Φ 0

theorem zq2g :
    zq0 zqi zq2 (fun Φ ↦ Φ.clauses.length) := by
  have htok : zq0 zqi zq2 (fun Φ ↦ 1 + 6 * Φ.clauses.length) :=
    (zq7r (fun b : Bool ↦ if b then none else some ())).zq8m
      fun Φ ↦ (zqb1 Φ).symm
  exact (zqi2 (zqi9 htok (zq61 1)) (zq61 6)).of_eq fun _ ↦ by omega

lemma zq5c (off : ℕ) :
    zq0 (zq6 zqi zq2) zq2
      (fun p ↦ zq4f (zqi p.1) (6 * p.2 + off)) :=
  ((zqic.comp zqbw).prodMk
    (zqgt (zqi8 (zq61 6) zqi7) (zq61 off))).comp zq6l

def zq5r (Φ : zq5) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.1.1.1).getD 0

def zq4x (Φ : zq5) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false

def zq5m (Φ : zq5) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.1.1.1).getD 0

def zq4v (Φ : zq5) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false

def zq5q (Φ : zq5) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.2.1.1).getD 0

def zq4w (Φ : zq5) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false

lemma zqew (Φ : zq5) (j : ℕ) :
    zq4x Φ j = (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false := rfl

lemma zqen (Φ : zq5) (j : ℕ) :
    zq4v Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false := rfl

lemma zqep (Φ : zq5) (j : ℕ) :
    zq4w Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false := rfl

@[simp] lemma zqbb {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq5r Φ j = (Φ.clauses[j]'hj).1.1.val := by
  simp [zq5r, List.getElem?_eq_getElem hj]

@[simp] lemma zqbe {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq4x Φ j = (Φ.clauses[j]'hj).1.2 := by
  simp [zq4x, List.getElem?_eq_getElem hj]

@[simp] lemma zqb7 {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq5m Φ j = (Φ.clauses[j]'hj).2.1.1.val := by
  simp [zq5m, List.getElem?_eq_getElem hj]

@[simp] lemma zqba {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq4v Φ j = (Φ.clauses[j]'hj).2.1.2 := by
  simp [zq4v, List.getElem?_eq_getElem hj]

@[simp] lemma zqb5 {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq5q Φ j = (Φ.clauses[j]'hj).2.2.1.val := by
  simp [zq5q, List.getElem?_eq_getElem hj]

@[simp] lemma zqbc {Φ : zq5} {j : ℕ}
    (hj : j < Φ.clauses.length) : zq4w Φ j = (Φ.clauses[j]'hj).2.2.2 := by
  simp [zq4w, List.getElem?_eq_getElem hj]

lemma zqbk (r : ℕ) (hr : r < 6) (f : zq5 → ℕ → ℕ)
    (hf : ∀ Φ j, f Φ j = (Φ.clauses[j]?.map fun c ↦ (zqak c).getD r 0).getD 0) :
    zq0 (zq6 zqi zq2) zq2
      (fun p ↦ f p.1 p.2) :=
  (zq5c (r + 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    rw [hf, zq9k Φ j r hr]

lemma zqbn (r : ℕ) (hr : r < 6) (f : zq5 → ℕ → Bool)
    (hf : ∀ Φ j, f Φ j = decide ((Φ.clauses[j]?.map fun c ↦ (zqak c).getD r 0).getD 0 = 1)) :
    zq0 (zq6 zqi zq2) encodeBool
      (fun p ↦ f p.1 p.2) :=
  (zqir (zq5c (r + 1)) (zq61 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    dsimp only; rw [hf, zq9k Φ j r hr]

theorem zq9s :
    zq0 (zq6 zqi zq2) zq2
      (fun p ↦ zq5r p.1 p.2) := zqbk 0 (by omega) zq5r fun _ _ ↦ rfl

theorem zq9t :
    zq0 (zq6 zqi zq2) encodeBool
      (fun p ↦ zq4x p.1 p.2) := zqbn 1 (by omega) zq4x fun Φ j ↦ by
  rw [zqew]; cases Φ.clauses[j]? <;> [rfl; exact (zq8l _).symm]

theorem zq9v :
    zq0 (zq6 zqi zq2) zq2
      (fun p ↦ zq5m p.1 p.2) := zqbk 2 (by omega) zq5m fun _ _ ↦ rfl

theorem zq9p :
    zq0 (zq6 zqi zq2) encodeBool
      (fun p ↦ zq4v p.1 p.2) := zqbn 3 (by omega) zq4v fun Φ j ↦ by
  rw [zqen]; cases Φ.clauses[j]? <;> [rfl; exact (zq8l _).symm]

theorem zq9q :
    zq0 (zq6 zqi zq2) zq2
      (fun p ↦ zq5q p.1 p.2) := zqbk 4 (by omega) zq5q fun _ _ ↦ rfl

theorem zq9u :
    zq0 (zq6 zqi zq2) encodeBool
      (fun p ↦ zq4w p.1 p.2) := zqbn 5 (by omega) zq4w fun Φ j ↦ by
  rw [zqep]; cases Φ.clauses[j]? <;> [rfl; exact (zq8l _).symm]

abbrev zq2j (M : ℕ) : Type := (Fin M ⊕ ℕ) × Bool

abbrev zq34 (M : ℕ) : Type := zq2j M × zq2j M × zq2j M

def zqx {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : zq2j M) : Bool :=
  (match l.1 with | .inl i => w i | .inr a => aux a) == l.2

@[simp] lemma zqih {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (i : Fin M) (p : Bool) : zqx w aux (.inl i, p) = (w i == p) := rfl

@[simp] lemma zqii {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (a : ℕ) (p : Bool) : zqx w aux (.inr a, p) = (aux a == p) := rfl

def zq18 {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (ls : List (zq2j M)) : Bool := ls.any (zqx w aux)

def zq1e {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (c : zq34 M) : Bool :=
  zqx w aux c.1 || zqx w aux c.2.1 || zqx w aux c.2.2

def zq36 {M : ℕ} (k : ℕ) (l : zq2j M) : Prop :=
  match l.1 with | .inl _ => True | .inr a => a < k

@[simp] lemma zqj4 {M : ℕ} (k : ℕ) (i : Fin M) (p : Bool) :
    zq36 (M := M) k (.inl i, p) ↔ True := Iff.rfl

@[simp] lemma zqj5 {M : ℕ} (k a : ℕ) (p : Bool) :
    zq36 (M := M) k (.inr a, p) ↔ a < k := Iff.rfl

def zq3x {M : ℕ} (k : ℕ) (c : zq34 M) : Prop :=
  zq36 k c.1 ∧ zq36 k c.2.1 ∧ zq36 k c.2.2

@[simp] lemma zqiv {M : ℕ} {k : ℕ} {c : zq34 M} :
    zq3x k c ↔ zq36 k c.1 ∧ zq36 k c.2.1 ∧ zq36 k c.2.2 := Iff.rfl

lemma zq6h {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {l : zq2j M}
    (hl : zq36 k₁ l) : zq36 k₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [trivial; exact lt_of_lt_of_le (show a < k₁ from hl) h]

lemma zqcm {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {c : zq34 M}
    (hc : zq3x k₁ c) : zq3x k₂ c :=
  ⟨zq6h h hc.1, zq6h h hc.2.1, zq6h h hc.2.2⟩

lemma zq3a {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {l : zq2j M} (hl : zq36 k l) :
    zqx w a₁ l = zqx w a₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [rfl; simp [zqx, h a hl]]

lemma zq7v {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {c : zq34 M} (hc : zq3x k c) :
    zq1e w a₁ c = zq1e w a₂ c := by
  simp only [zq1e, zq3a h hc.1, zq3a h hc.2.1,
    zq3a h hc.2.2]

lemma zq7a {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {ls : List (zq2j M)} (hls : ∀ l ∈ ls, zq36 k l) :
    zq18 w a₁ ls = zq18 w a₂ ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [zq18, List.any_cons, zq3a h (hls l (List.mem_cons_self ..))]
    exact congrArg _ (ih fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'))

def zq2y {M : ℕ} (ls : List (zq2j M)) (nxt : ℕ) : List (zq34 M) × ℕ :=
  match ls with
  | [] => ([((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
            ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))], nxt + 1)
  | [l] => ([(l, l, l)], nxt)
  | [l₁, l₂] => ([(l₁, l₂, l₂)], nxt)
  | [l₁, l₂, l₃] => ([(l₁, l₂, l₃)], nxt)
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let res := zq2y ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1)
    ((l₁, l₂, (.inr nxt, true)) :: res.1, res.2)
termination_by ls.length

lemma zqae {M : ℕ} {ls : List (zq2j M)} {c₀ : zq34 M} {nxt : ℕ}
    (hc₀ : zq3x nxt c₀) (hev : ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      zq1e w aux c₀ = zq18 w aux ls) :
    nxt ≤ nxt ∧ (∀ c ∈ [c₀], zq3x nxt c) ∧
    ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      (∃ aux', (∀ j < nxt, aux' j = aux j) ∧ ∀ c ∈ [c₀], zq1e w aux' c = true) ↔
        zq18 w aux ls = true :=
  ⟨le_rfl, fun _ hc ↦ by rcases List.mem_singleton.mp hc with rfl; exact hc₀,
    fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ by
        have h := hall c₀ (List.mem_cons_self ..); rwa [zq7v hpre hc₀, hev] at h,
      fun h ↦ ⟨aux, fun _ _ ↦ rfl, fun _ hc ↦ by
        rcases List.mem_singleton.mp hc with rfl; rwa [hev]⟩⟩⟩

lemma zqb9 {M : ℕ} :
    ∀ (ls : List (zq2j M)) (nxt : ℕ), (∀ l ∈ ls, zq36 nxt l) →
      nxt ≤ (zq2y ls nxt).2 ∧
      (∀ c ∈ (zq2y ls nxt).1, zq3x (zq2y ls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (zq2y ls nxt).1, zq1e w aux' c = true) ↔
        zq18 w aux ls = true
  | [], nxt, _ => by
    rw [zq2y]; dsimp only; have hs := Nat.lt_succ_self nxt
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ ⟨hs, hs, hs⟩)
      (fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hs, hs, hs⟩),
      fun w aux ↦ ⟨fun ⟨aux', _, h⟩ ↦ ?_, fun h ↦ by simp [zq18] at h⟩⟩
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [zq1e, zqx, Bool.or_self, beq_iff_eq] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)
  | [l], nxt, hl => by
    rw [zq2y]; have h := hl l (by simp)
    exact zqae ⟨h, h, h⟩ fun _ _ ↦ by simp [zq1e, zq18]
  | [l₁, l₂], nxt, hl => by
    rw [zq2y]
    exact zqae ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₂ (by simp)⟩ fun _ _ ↦ by
      simp [zq1e, zq18]
  | [l₁, l₂, l₃], nxt, hl => by
    rw [zq2y]
    exact zqae ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₃ (by simp)⟩ fun _ _ ↦ by
      simp [zq1e, zq18, Bool.or_assoc]
  | l₁ :: l₂ :: l₃ :: l₄ :: rest, nxt, hl => by
    have hlt : ∀ l ∈ (.inr nxt, false) :: l₃ :: l₄ :: rest, zq36 (nxt + 1) l := fun l h ↦
      (List.mem_cons.mp h).elim (· ▸ Nat.lt_succ_self nxt) fun hm ↦
        zq6h (Nat.le_succ nxt) (hl l (by simp [hm]))
    have ⟨hle, hbound, hiff⟩ :=
      zqb9 ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1) hlt
    have h1 := hl l₁ (by simp); have h2 := hl l₂ (by simp)
    have hfirst : zq3x (nxt + 1) (l₁, l₂, (.inr nxt, true)) :=
      ⟨zq6h (Nat.le_succ nxt) h1, zq6h (Nat.le_succ nxt) h2, Nat.lt_succ_self nxt⟩
    have htl_lt : ∀ l ∈ l₃ :: l₄ :: rest, zq36 nxt l := fun l hm ↦ hl l (by simp [hm])
    rw [zq2y]; dsimp only
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ zqcm hle hfirst)
      (hbound c), fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ ?_, fun hev ↦ ?_⟩⟩
    · have hhd := hall _ (List.mem_cons_self ..)
      have htl := (hiff w aux').mp ⟨aux', fun _ _ ↦ rfl,
        fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)⟩
      rw [zq18, List.any_cons] at htl
      rw [zq18, List.any_cons, List.any_cons,
        zq3a (fun j hj ↦ (hpre j hj).symm) h1,
        zq3a (fun j hj ↦ (hpre j hj).symm) h2, ← zq18,
        ← zq7a (w := w) hpre htl_lt]
      change (zqx w aux' l₁ || zqx w aux' l₂ || (aux' nxt == true)) = true
        at hhd
      change ((aux' nxt == false) || zq18 w aux' (l₃ :: l₄ :: rest)) = true at htl
      cases hax : aux' nxt
      · rw [hax] at hhd
        cases h1' : zqx w aux' l₁
        · cases h2' : zqx w aux' l₂
          · rw [h1', h2'] at hhd; exact absurd hhd (by decide)
          · simp
        · simp
      · rw [hax] at htl
        have htl' : zq18 w aux' (l₃ :: l₄ :: rest) = true := htl
        rw [htl', Bool.or_true, Bool.or_true]
    · let y : Bool := !(zqx w aux l₁ || zqx w aux l₂)
      let aux1 : ℕ → Bool := Function.update aux nxt y
      have h1pre : ∀ j < nxt, aux1 j = aux j := fun j hj ↦
        Function.update_of_ne (Nat.ne_of_lt hj) _ _
      have hsub_ev : zq18 w aux1 ((.inr nxt, false) :: l₃ :: l₄ :: rest) = true := by
        rw [zq18, List.any_cons, ← zq18,
          zq7a (w := w) h1pre htl_lt]
        change ((aux1 nxt == false) || zq18 w aux (l₃ :: l₄ :: rest)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]
        rw [zq18, List.any_cons, List.any_cons, ← zq18] at hev; dsimp only [y]
        cases h1v : zqx w aux l₁
        · cases h2v : zqx w aux l₂
          · rw [h1v, h2v] at hev; exact hev
          · rfl
        · cases zqx w aux l₂ <;> rfl
      obtain ⟨aux', hpre', hall'⟩ := (hiff w aux1).mpr hsub_ev
      refine ⟨aux', fun j hj ↦ (hpre' j (by omega)).trans (h1pre j hj), fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [zq7v hpre' hfirst, zq1e,
          zq3a h1pre h1, zq3a h1pre h2]
        change (_ || _ || (aux1 nxt == true)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]; dsimp only [y]
        cases zqx w aux l₁ <;> cases zqx w aux l₂ <;> rfl
      · exact hall' c hc
termination_by ls => ls.length

def zq6t {M : ℕ} : List (List (zq2j M)) → ℕ → List (zq34 M) × ℕ
  | [], nxt => ([], nxt)
  | cl :: cls, nxt =>
    let r1 := zq2y cl nxt; let r2 := zq6t cls r1.2; (r1.1 ++ r2.1, r2.2)

lemma zqf7 {M : ℕ} (cls : List (List (zq2j M))) :
    ∀ nxt, (∀ cl ∈ cls, ∀ l ∈ cl, zq36 nxt l) →
      nxt ≤ (zq6t cls nxt).2 ∧
      (∀ c ∈ (zq6t cls nxt).1, zq3x (zq6t cls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (zq6t cls nxt).1, zq1e w aux' c = true) ↔
        ∀ cl ∈ cls, zq18 w aux cl = true := by
  induction cls with
  | nil =>
    exact fun _ _ ↦ ⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim, fun _ aux ↦
      ⟨fun _ _ h ↦ (List.not_mem_nil h).elim,
       fun _ ↦ ⟨aux, fun _ _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩⟩⟩
  | cons cl cls ih =>
    intro nxt hlt
    have ⟨hle1, hb1, hiff1⟩ := zqb9 cl nxt (hlt cl (List.mem_cons_self ..))
    have ⟨hle2, hb2, hiff2⟩ := ih (zq2y cl nxt).2 fun c hc l hl ↦
      zq6h hle1 (hlt c (List.mem_cons_of_mem _ hc) l hl)
    refine ⟨le_trans hle1 hle2, fun c hc ↦ (List.mem_append.mp hc).elim
      (fun h ↦ zqcm hle2 (hb1 c h)) (hb2 c), fun w aux ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨aux', hpre, hall⟩ c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hiff1 w aux).mp ⟨aux', hpre, fun g hg ↦ hall g (List.mem_append_left _ hg)⟩
      · have hsub := (hiff2 w aux').mp
          ⟨aux', fun _ _ ↦ rfl, fun g hg ↦ hall g (List.mem_append_right _ hg)⟩ c hc
        rwa [zq7a hpre (hlt c (List.mem_cons_of_mem _ hc))] at hsub
    · intro hall
      obtain ⟨aux1, hpre1, hall1⟩ := (hiff1 w aux).mpr (hall cl (List.mem_cons_self ..))
      obtain ⟨aux2, hpre2, hall2⟩ := (hiff2 w aux1).mpr fun c hc ↦ by
        rw [zq7a hpre1 (hlt c (List.mem_cons_of_mem _ hc))]
        exact hall c (List.mem_cons_of_mem _ hc)
      refine ⟨aux2, fun j hj ↦ (hpre2 j (lt_of_lt_of_le hj hle1)).trans (hpre1 j hj), fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · rw [zq7v hpre2 (hb1 c hc)]; exact hall1 c hc
      · exact hall2 c hc

def zq6y : (M : ℕ) → List (Fin M → Bool)
  | 0 => [Fin.elim0]
  | M + 1 => (zq6y M).flatMap fun f ↦ [Fin.cons false f, Fin.cons true f]

lemma zqbv : ∀ {M : ℕ} (w : Fin M → Bool), w ∈ zq6y M
  | 0, w => by simp [zq6y, show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | M + 1, w => by
    rw [zq6y, List.mem_flatMap]
    refine ⟨w ∘ Fin.succ, zqbv (w ∘ Fin.succ), ?_⟩
    have hw : Fin.cons (w 0) (w ∘ Fin.succ) = w := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    cases h0 : w 0 <;> rw [h0] at hw
    · exact List.mem_cons.mpr (Or.inl hw.symm)
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hw.symm)

def zqd {M : ℕ} (R : (Fin M → Bool) → Bool) : List (zq34 M) × ℕ :=
  zq6t ((zq6y M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))) 0

theorem zq5v {M : ℕ} (R : (Fin M → Bool) → Bool) :
    (∀ c ∈ (zqd R).1, zq3x (zqd R).2 c) ∧
    ∀ w : Fin M → Bool, R w = true ↔
      ∃ aux : ℕ → Bool, ∀ c ∈ (zqd R).1, zq1e w aux c = true := by
  let raw : List (List (zq2j M)) := (zq6y M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))
  have hdef : zqd R = zq6t raw 0 := rfl
  have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, zq36 0 l := fun cl hcl l hl ↦ by
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha
    have hcl' := Option.some.inj ha; subst hcl'
    rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; trivial
  have ⟨_, hb, hiff⟩ := zqf7 raw 0 hlt
  rw [hdef]; refine ⟨hb, fun w ↦ ?_⟩
  have h0 := hiff w (fun _ ↦ false)
  rw [show (∃ aux, ∀ c ∈ (zq6t raw 0).1, zq1e w aux c = true) ↔
      ∀ cl ∈ raw, zq18 w (fun _ ↦ false) cl = true from
    ⟨fun ⟨aux, h⟩ ↦ h0.mp ⟨aux, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, h⟩,
      fun h ↦ let ⟨aux, _, hc⟩ := h0.mpr h; ⟨aux, hc⟩⟩]
  constructor
  · intro hRw cl hcl
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha with hRa
    have hcl' := Option.some.inj ha; subst hcl'
    have hne : w ≠ a := fun h ↦ by subst h; exact hRa hRw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ a i := by
      by_contra hall; exact hne (funext fun j ↦ Classical.not_not.mp fun hnj ↦ hall ⟨j, hnj⟩)
    refine List.any_eq_true.mpr
      ⟨(Sum.inl i, !(a i)), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    change (w i == !(a i)) = true
    cases hwi : w i <;> cases hai : a i <;>
      (rw [hwi, hai] at hi; first | exact (hi rfl).elim | rfl)
  · intro hall; by_contra hRw
    have hmem : ((List.finRange M).map fun i ↦ (Sum.inl i, !(w i))) ∈ raw :=
      List.mem_filterMap.mpr ⟨w, zqbv w, by simp [Bool.eq_false_iff.mpr hRw]⟩
    rcases List.any_eq_true.mp (hall _ hmem) with ⟨l, hl, hlt'⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    change (w i == !(w i)) = true at hlt'; cases hwi : w i <;> simp [hwi] at hlt'

def zq1k {M N : ℕ} (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase k : ℕ) (hk : auxBase + k ≤ N) (l : zq2j M) (hl : zq36 k l) :
    zq8z N :=
  match l with
  | (.inl i, p) => (⟨wires i, hw i⟩, p)
  | (.inr a, p) => (⟨auxBase + a, by have : a < k := hl; omega⟩, p)

def zq83 {M N : ℕ} (cs : List (zq34 M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, zq3x k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) : List (zq2l N) :=
  cs.pmap (fun c hc ↦ (zq1k wires hw auxBase k hk c.1 hc.1,
    zq1k wires hw auxBase k hk c.2.1 hc.2.1,
    zq1k wires hw auxBase k hk c.2.2 hc.2.2)) hcs

def zq4q {M : ℕ} (wires : Fin M → ℕ) (auxBase : ℕ) (l : zq2j M) : List Bool :=
  zqa (match l.1 with | .inl i => wires i | .inr a => auxBase + a) ++
    zqa (cond l.2 1 0)

def zq14 {M : ℕ} (cs : List (zq34 M)) (wires : Fin M → ℕ) (auxBase : ℕ) :
    List Bool :=
  cs.flatMap fun c ↦ zq4q wires auxBase c.1 ++
    zq4q wires auxBase c.2.1 ++ zq4q wires auxBase c.2.2

lemma zqcn {M N : ℕ} (cs : List (zq34 M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, zq3x k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) :
    ((zq83 cs k hcs wires hw auxBase hk).flatMap fun c ↦
      zqa c.1.1.1 ++ zqa (cond c.1.2 1 0) ++
      zqa c.2.1.1.1 ++ zqa (cond c.2.1.2 1 0) ++
      zqa c.2.2.1.1 ++ zqa (cond c.2.2.2 1 0)) =
      zq14 cs wires auxBase := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, zq3x k c' := fun c' m ↦ hcs c' (List.mem_cons_of_mem _ m)
    have hlit : ∀ (l : zq2j M) (hl : zq36 k l),
        zqa (zq1k wires hw auxBase k hk l hl).1.1 ++
          zqa (cond (zq1k wires hw auxBase k hk l hl).2 1 0) =
          zq4q wires auxBase l := by rintro ⟨_ | _, _⟩ _ <;> rfl
    change _ ++ ((zq83 cs k hcs' wires hw auxBase hk).flatMap _) =
      (zq4q wires auxBase c.1 ++ zq4q wires auxBase c.2.1 ++
        zq4q wires auxBase c.2.2) ++ zq14 cs wires auxBase
    rw [ih hcs']
    simp only [List.append_assoc, ← hlit c.1 hc.1, ← hlit c.2.1 hc.2.1, ← hlit c.2.2 hc.2.2]

lemma zqao {M N : ℕ} (R : (Fin M → Bool) → Bool)
    (wires : Fin M → ℕ) (hw : ∀ i, wires i < N) (auxBase : ℕ)
    (hk : auxBase + (zqd R).2 ≤ N) (τ : Fin N → Bool) :
    (∀ c ∈ zq83 (zqd R).1 (zqd R).2
        (zq5v R).1 wires hw auxBase hk, c.zq5o τ) →
      R (fun i ↦ τ ⟨wires i, hw i⟩) = true := fun hsat ↦ by
  refine ((zq5v R).2 _).mpr ⟨fun a ↦
    if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false, fun c hc ↦ ?_⟩
  have hlit : ∀ (l : zq2j M) (hl : zq36 (zqd R).2 l),
      τ (zq1k wires hw auxBase (zqd R).2 hk l hl).1 =
        (zq1k wires hw auxBase (zqd R).2 hk l hl).2 →
      zqx (fun i ↦ τ ⟨wires i, hw i⟩)
        (fun a ↦ if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false) l = true := by
    rintro ⟨i | a, p⟩ hl heq
    · simpa [zq1k, zqx] using heq
    · have haN : auxBase + a < N := by have : a < (zqd R).2 := hl; omega
      simpa [zq1k, zqx, haN] using heq
  dsimp only [zq1e]
  rcases zq2l.zqa6.mp (hsat _ (List.mem_pmap.mpr ⟨c, hc, rfl⟩)) with
    h1 | h2 | h3 <;> [simp [hlit c.1 _ h1]; simp [hlit c.2.1 _ h2]; simp [hlit c.2.2 _ h3]]

abbrev zq56 (N₀ : ℕ) : Type := Σ M : ℕ, ((Fin M → Bool) → Bool) × (Fin M → Fin N₀)

lemma zqbm {N₀ B s len k : ℕ} (hk : k ≤ B) (hs : s < len) :
    N₀ + s * B + k ≤ N₀ + len * B := by
  have := le_trans (Nat.add_le_add_left hk (s * B))
    ((Nat.succ_mul s B).symm ▸ Nat.mul_le_mul_right B hs)
  omega

lemma zq75 {α : Type*} {gs : List α} {p : α × ℕ}
    (hm : p ∈ gs.zipIdx) : p.1 ∈ gs ∧ p.2 < gs.length := by
  have hget : gs[p.2]? = some p.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hm
  have hlt : p.2 < gs.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  exact ⟨List.mem_of_getElem? hget, hlt⟩

def zqfj {N₀ : ℕ} (B len : ℕ) (g : zq56 N₀) (s : ℕ)
    (hb : (zqd g.2.1).2 ≤ B) (hs : s < len) : List (zq2l (N₀ + len * B)) :=
  zq83 (zqd g.2.1).1 (zqd g.2.1).2
    (zq5v g.2.1).1 (fun i ↦ (g.2.2 i).1)
    (fun i ↦ lt_of_lt_of_le (g.2.2 i).2 (Nat.le_add_right _ _)) (N₀ + s * B) (zqbm hb hs)

def zq6z {N₀ : ℕ} (B : ℕ) (gs : List (zq56 N₀))
    (hB : ∀ g ∈ gs, (zqd g.2.1).2 ≤ B) : zq5 :=
  ⟨N₀ + gs.length * B, (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
      zqfj B gs.length p.1 p.2 (hB p.1 h.1) h.2)
    (fun _ hm ↦ zq75 hm)).flatten⟩

theorem zqdf {N₀ : ℕ} (B : ℕ) (gs : List (zq56 N₀))
    (hB : ∀ g ∈ gs, (zqd g.2.1).2 ≤ B) :
    zqi (zq6z B gs hB) = zqa (N₀ + gs.length * B) ++
      (gs.zipIdx.flatMap fun p ↦
        zq14 (zqd p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)) := by
  rw [zqbx]; dsimp only [zq6z]; congr 1
  have haux : ∀ (L : List (zq56 N₀ × ℕ)) (hL : ∀ p ∈ L, p.1 ∈ gs ∧ p.2 < gs.length),
      ((L.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
        zqfj B gs.length p.1 p.2 (hB p.1 h.1) h.2) hL).flatten.flatMap fun c ↦
        zqa c.1.1.1 ++ zqa (cond c.1.2 1 0) ++
        zqa c.2.1.1.1 ++ zqa (cond c.2.1.2 1 0) ++
        zqa c.2.2.1.1 ++ zqa (cond c.2.2.2 1 0)) =
      L.flatMap fun p ↦
        zq14 (zqd p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B) := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hL; simp only [List.pmap, List.flatten_cons, List.flatMap_append, List.flatMap_cons]
      rw [zqfj, zqcn, ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))]
  exact haux gs.zipIdx (fun _ hm ↦ zq75 hm)

theorem zqaa {N₀ : ℕ} (B : ℕ)
    (gs : List (zq56 N₀)) (hB : ∀ g ∈ gs, (zqd g.2.1).2 ≤ B) :
    (zq6z B gs hB).IsSatisfiable ↔
      ∃ base : Fin N₀ → Bool, ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true := by
  rw [zq5.zq9y]; dsimp only [zq6z]; constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun u ↦ τ ⟨u.1, lt_of_lt_of_le u.2 (Nat.le_add_right _ _)⟩, fun g hg ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg
    have hzip : (gs[s], s) ∈ gs.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
    exact zqao (gs[s]).2.1 (fun i ↦ ((gs[s]).2.2 i).1)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _)) (N₀ + s * B)
      (zqbm (hB gs[s] (List.getElem_mem hs)) hs) τ
      fun c hc ↦ hτ c (List.mem_flatten.mpr ⟨_, List.mem_pmap.mpr ⟨(gs[s], s), hzip, rfl⟩, hc⟩)
  · rintro ⟨base, hbase⟩; classical
    let chs (s : ℕ) (hs : s < gs.length) :=
      ((zq5v (gs[s]).2.1).2 (base ∘ (gs[s]).2.2)).mp
        (hbase gs[s] (List.getElem_mem hs))
    let slotAux (s : ℕ) : ℕ → Bool := if hs : s < gs.length then Classical.choose (chs s hs)
      else fun _ ↦ false
    let τ : Fin (N₀ + gs.length * B) → Bool := fun v ↦
      if hv : v.1 < N₀ then base ⟨v.1, hv⟩ else slotAux ((v.1 - N₀) / B) ((v.1 - N₀) % B)
    refine ⟨τ, fun c hc ↦ ?_⟩
    rcases List.mem_flatten.mp hc with ⟨sub, hsub, hc⟩
    rcases List.mem_pmap.mp hsub with ⟨⟨g, s⟩, hzip, rfl⟩
    have hs : s < gs.length := (zq75 hzip).2
    have hget : gs[s]? = some g := by simpa using List.mem_zipIdx_iff_getElem?.mp hzip
    have hgs := Option.some.inj ((List.getElem?_eq_getElem hs).symm.trans hget); subst hgs
    rcases List.mem_pmap.mp hc with ⟨gc, hgc, rfl⟩
    have hspec := Classical.choose_spec (chs s hs) gc hgc
    have hbnd := (zq5v (gs[s]).2.1).1 gc hgc
    have hB_s := hB gs[s] (List.getElem_mem hs)
    rw [show Classical.choose (chs s hs) = slotAux s by simp [slotAux, hs]] at hspec
    let litInst := zq1k (fun i ↦ ((gs[s]).2.2 i).1)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _))
      (N₀ + s * B) (zqd (gs[s]).2.1).2 (zqbm hB_s hs)
    have hlit : ∀ (l : zq2j (gs[s]).1) (hl : zq36 (zqd (gs[s]).2.1).2 l),
        zqx (base ∘ (gs[s]).2.2) (slotAux s) l = true →
        τ (litInst l hl).1 = (litInst l hl).2 := by
      rintro ⟨i | a, p⟩ hl hev
      · dsimp only [litInst, zq1k, τ]
        simp only [((gs[s]).2.2 i).2, ↓reduceDIte, Fin.eta]; simpa [zqx] using hev
      · have haB : a < B := lt_of_lt_of_le hl hB_s
        have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le a) haB
        dsimp only [litInst, zq1k, τ]
        simp only [show ¬ (N₀ + s * B + a < N₀) by omega, ↓reduceDIte,
          show N₀ + s * B + a - N₀ = s * B + a by omega,
          show (s * B + a) / B = s by
            rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt haB, Nat.add_zero],
          show (s * B + a) % B = a by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt haB]]
        simpa [zqx] using hev
    rw [zq2l.zqa6]
    dsimp only [zq1e] at hspec; simp only [Bool.or_eq_true] at hspec
    exact hspec.elim (fun h12 ↦ h12.elim (Or.inl ∘ hlit gc.1 hbnd.1)
      (Or.inr ∘ Or.inl ∘ hlit gc.2.1 hbnd.2.1)) (Or.inr ∘ Or.inr ∘ hlit gc.2.2 hbnd.2.2)

lemma zq95 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, zq0 ea zq2 (wires i))
    (ha : zq0 ea zq2 auxBase) (l : zq2j M) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq4q (fun i ↦ wires i x) (auxBase x) l) := by
  have hv : zq0 ea zq2
      (fun x ↦ match l.1 with | .inl i => wires i x | .inr a => auxBase x + a) := by
    rcases l with ⟨i | a, _⟩ <;> [exact hw i; exact zqgt ha (zq61 a)]
  exact zqd1 (hv.comp zq68)
    (zq61 (zqa (cond l.2 1 0)))

theorem zqa3 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (cs : List (zq34 M)) (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, zq0 ea zq2 (wires i))
    (ha : zq0 ea zq2 auxBase) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq14 cs (fun i ↦ wires i x) (auxBase x)) := by
  let pl := zq95 wires auxBase hw ha
  induction cs with
  | nil => exact zq61 []
  | cons c cs ih =>
    exact (zqd1 (zqd1 (zqd1 (pl c.1) (pl c.2.1)) (pl c.2.2)) ih).of_eq fun _ ↦ by
      simp [zq14, List.append_assoc]

end Computability

end

end PLM46

section PLM48

section

namespace Computability

open Turing StateTransition

inductive zq4i (K PC σ Sym : Type) where
  
  | push (k : K) (f : σ → Sym) (next : PC)
  
  | peek (k : K) (f : σ → Option Sym → σ) (next : PC)
  
  | pop (k : K) (f : σ → Option Sym → σ) (next : PC)
  
  | load (a : σ → σ) (next : PC)
  
  | branch (c : σ → Bool) (nextT nextF : PC)
  
  | goto (l : σ → PC)
  
  | halt

abbrev zq3p (K PC σ Sym : Type) : Type := Option PC × σ × (K → List Sym)

def zq25 {K PC σ Sym : Type} (zqb : PC → zq4i K PC σ Sym) :
    Option PC → σ → Option Sym → Option PC × σ
  | none, v, _ => (none, v)
  | some pc, v, hSym =>
    match zqb pc with
    | .push _ _ next => (some next, v)
    | .peek _ f next => (some next, f v hSym)
    | .pop _ f next => (some next, f v hSym)
    | .load a next => (some next, a v)
    | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
    | .goto l => (some (l v), v)
    | .halt => (none, v)

lemma zqcd {K PC σ Sym : Type} (zqb : PC → zq4i K PC σ Sym)
    (opc : Option PC) (v : σ) (hSym : Option Sym) :
    zq25 zqb opc v hSym =
      match opc with
      | none => (none, v)
      | some pc =>
        match zqb pc with
        | .push _ _ next => (some next, v)
        | .peek _ f next => (some next, f v hSym)
        | .pop _ f next => (some next, f v hSym)
        | .load a next => (some next, a v)
        | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
        | .goto l => (some (l v), v)
        | .halt => (none, v) := by cases opc <;> rfl

def zq2e {K PC σ Sym : Type} [DecidableEq K] (zqb : PC → zq4i K PC σ Sym)
    (k : K) : Option PC → σ → List Sym → List Sym
  | none, _, L => L
  | some pc, v, L =>
    match zqb pc with
    | .push k' f _ => if k' = k then f v :: L else L
    | .pop k' _ _ => if k' = k then L.tail else L
    | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L

lemma zqfb {K PC σ Sym : Type} [DecidableEq K] (zqb : PC → zq4i K PC σ Sym)
    (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    zq2e zqb k opc v L =
      match opc with
      | none => L
      | some pc =>
        match zqb pc with
        | .push k' f _ => if k' = k then f v :: L else L
        | .pop k' _ _ => if k' = k then L.tail else L
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L := by cases opc <;> rfl

def zq5l {K PC σ Sym : Type} (zqb : PC → zq4i K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) : Option Sym :=
  match opc with
  | none => none
  | some pc =>
    match zqb pc with
    | .peek k _ _ | .pop k _ _ => (S k).head?
    | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none

lemma zqcf {K PC σ Sym : Type} (zqb : PC → zq4i K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) :
    zq5l zqb opc S =
      match opc with
      | none => none
      | some pc =>
        match zqb pc with
        | .peek k _ _ | .pop k _ _ => (S k).head?
        | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none := rfl

def zqr {K PC σ Sym : Type} [DecidableEq K] (zqb : PC → zq4i K PC σ Sym)
    (cfg : zq3p K PC σ Sym) : zq3p K PC σ Sym :=
  let ctrl := zq25 zqb cfg.1 cfg.2.1 (zq5l zqb cfg.1 cfg.2.2)
  (ctrl.1, ctrl.2, fun k ↦ zq2e zqb k cfg.1 cfg.2.1 (cfg.2.2 k))

lemma zqa7 {K PC σ Sym : Type} [DecidableEq K] (zqb : PC → zq4i K PC σ Sym)
    (cfg : zq3p K PC σ Sym) :
    zqr zqb cfg =
      let ctrl := zq25 zqb cfg.1 cfg.2.1 (zq5l zqb cfg.1 cfg.2.2)
      (ctrl.1, ctrl.2, fun k ↦ zq2e zqb k cfg.1 cfg.2.1 (cfg.2.2 k)) := rfl

@[simp] theorem zqgk {K PC σ Sym : Type} [DecidableEq K]
    (zqb : PC → zq4i K PC σ Sym) (v : σ) (S : K → List Sym) :
    zqr zqb (none, v, S) = (none, v, S) := rfl

@[simp] theorem zqda {K PC σ Sym : Type} [DecidableEq K]
    (zqb : PC → zq4i K PC σ Sym) (v : σ) (S : K → List Sym) (t : ℕ) :
    (zqr zqb)^[t] (none, v, S) = (none, v, S) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, zqgk, ih]

theorem zqdb {K PC σ Sym : Type} [DecidableEq K]
    (zqb : PC → zq4i K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    (zq2e zqb k opc v L).length ≤ L.length + 1 := by
  cases opc with
  | none => simp [zq2e]
  | some pc =>
    dsimp only [zq2e]
    cases hpc : zqb pc with
    | push k' f _ => by_cases h : k' = k <;> simp [h]
    | pop k' _ _ =>
      by_cases h : k' = k
      · simp [h]; have := List.length_tail (l := L); omega
      · simp [h]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp

theorem zq8g {K PC σ Sym : Type} [DecidableEq K]
    (zqb : PC → zq4i K PC σ Sym) (cfg : zq3p K PC σ Sym) (t : ℕ) (k : K) :
    (((zqr zqb)^[t] cfg).2.2 k).length ≤ (cfg.2.2 k).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (zqdb zqb k _ _ _).trans (by omega)

inductive zq1s {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Type
  
  | zq1x (q : TM2.Stmt Γ Λ σ) : zq1s q
  
  | push {k f q} : zq1s q → zq1s (.push k f q)
  
  | peek {k f q} : zq1s q → zq1s (.peek k f q)
  
  | pop {k f q} : zq1s q → zq1s (.pop k f q)
  
  | load {a q} : zq1s q → zq1s (.load a q)
  
  | zq9f {c q₁ q₂} : zq1s q₁ → zq1s (.branch c q₁ q₂)
  
  | zq9d {c q₁ q₂} : zq1s q₂ → zq1s (.branch c q₁ q₂)

noncomputable instance zqig {K : Type} {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : Fintype (zq1s q) := by
  induction q with
  | push k f q ih =>
    let e : zq1s (.push k f q) ≃ Unit ⊕ zq1s q :=
      { toFun := fun | .zq1x _ => .inl () | .push p => .inr p
        invFun := fun | .inl () => .zq1x _ | .inr p => .push p
        left_inv := fun | .zq1x _ => rfl | .push _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | peek k f q ih =>
    let e : zq1s (.peek k f q) ≃ Unit ⊕ zq1s q :=
      { toFun := fun | .zq1x _ => .inl () | .peek p => .inr p
        invFun := fun | .inl () => .zq1x _ | .inr p => .peek p
        left_inv := fun | .zq1x _ => rfl | .peek _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | pop k f q ih =>
    let e : zq1s (.pop k f q) ≃ Unit ⊕ zq1s q :=
      { toFun := fun | .zq1x _ => .inl () | .pop p => .inr p
        invFun := fun | .inl () => .zq1x _ | .inr p => .pop p
        left_inv := fun | .zq1x _ => rfl | .pop _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | load a q ih =>
    let e : zq1s (.load a q) ≃ Unit ⊕ zq1s q :=
      { toFun := fun | .zq1x _ => .inl () | .load p => .inr p
        invFun := fun | .inl () => .zq1x _ | .inr p => .load p
        left_inv := fun | .zq1x _ => rfl | .load _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | branch c q₁ q₂ ih₁ ih₂ =>
    let e : zq1s (.branch c q₁ q₂) ≃ Unit ⊕ (zq1s q₁ ⊕ zq1s q₂) :=
      { toFun := fun
          | .zq1x _ => .inl ()
          | .zq9f p => .inr (.inl p)
          | .zq9d p => .inr (.inr p)
        invFun := fun
          | .inl () => .zq1x _
          | .inr (.inl p) => .zq9f p
          | .inr (.inr p) => .zq9d p
        left_inv := fun | .zq1x _ => rfl | .zq9f _ => rfl | .zq9d _ => rfl
        right_inv := fun | .inl () => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
    exact Fintype.ofEquiv _ e.symm
  | goto l =>
    let e : zq1s (.goto (Γ := Γ) l) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .zq1x _
        left_inv := fun | .zq1x _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm
  | halt =>
    let e : zq1s (TM2.Stmt.halt (Γ := Γ) (Λ := Λ) (σ := σ)) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .zq1x _
        left_inv := fun | .zq1x _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm

def zq2z {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => zq2z q + 1
  | .branch _ q₁ q₂ => max (zq2z q₁) (zq2z q₂) + 1
  | .goto _ | .halt => 1

lemma zqfn {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    1 ≤ zq2z q := by cases q <;> simp [zq2z]

def zq28 {K Λ σ Sym PC : Type} (entry : Λ → PC) :
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) → (zq1s q → PC) → zq1s q → zq4i K PC σ Sym
  | .push k f q, emb, .zq1x _ => .push k f (emb (.push (.zq1x q)))
  | .push _ _ q, emb, .push p => zq28 entry q (emb ∘ .push) p
  | .peek k f q, emb, .zq1x _ => .peek k f (emb (.peek (.zq1x q)))
  | .peek _ _ q, emb, .peek p => zq28 entry q (emb ∘ .peek) p
  | .pop k f q, emb, .zq1x _ => .pop k f (emb (.pop (.zq1x q)))
  | .pop _ _ q, emb, .pop p => zq28 entry q (emb ∘ .pop) p
  | .load a q, emb, .zq1x _ => .load a (emb (.load (.zq1x q)))
  | .load _ q, emb, .load p => zq28 entry q (emb ∘ .load) p
  | .branch c q₁ q₂, emb, .zq1x _ =>
      .branch c (emb (.zq9f (.zq1x q₁))) (emb (.zq9d (.zq1x q₂)))
  | .branch _ q₁ _, emb, .zq9f p => zq28 entry q₁ (emb ∘ .zq9f) p
  | .branch _ _ q₂, emb, .zq9d p => zq28 entry q₂ (emb ∘ .zq9d) p
  | .goto l, _, .zq1x _ => .goto (entry ∘ l)
  | .halt, _, .zq1x _ => .halt

lemma zqdw {K Λ σ Sym PC : Type} [DecidableEq K]
    (entry : Λ → PC) (zqb : PC → zq4i K PC σ Sym)
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) (emb : zq1s q → PC)
    (hprog : ∀ p, zqb (emb p) = zq28 entry q emb p)
    (v : σ) (S : K → List Sym) :
    ∃ d, 1 ≤ d ∧ d ≤ zq2z q ∧
      (zqr zqb)^[d] (some (emb (.zq1x q)), v, S) =
        let res := TM2.stepAux q v S
        (res.l.map entry, res.var, res.stk) := by
  induction q generalizing v S with
  | push k f q ih =>
    have h0 : zqr zqb (some (emb (.zq1x (.push k f q))), v, S) =
        (some (emb (.push (.zq1x q))), v, Function.update S k (f v :: S k)) := by
      simp only [zqr, zq25, hprog (.zq1x _), zq28]
      congr 1; congr 1; funext k'
      simp only [zq2e, hprog (.zq1x _), zq28]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .push) (fun p ↦ hprog (.push p)) v (Function.update S k (f v :: S k))
      with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | peek k f q ih =>
    have h0 : zqr zqb (some (emb (.zq1x (.peek k f q))), v, S) =
        (some (emb (.peek (.zq1x q))), f v (S k).head?, S) := by
      simp [zqr, zq25, zq5l, zq2e, hprog (.zq1x _), zq28]
    rcases ih (emb ∘ .peek) (fun p ↦ hprog (.peek p)) (f v (S k).head?) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | pop k f q ih =>
    have h0 : zqr zqb (some (emb (.zq1x (.pop k f q))), v, S) =
        (some (emb (.pop (.zq1x q))), f v (S k).head?, Function.update S k (S k).tail) := by
      simp only [zqr, zq25, zq5l, hprog (.zq1x _), zq28]
      congr 1; congr 1; funext k'
      simp only [zq2e, hprog (.zq1x _), zq28]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .pop) (fun p ↦ hprog (.pop p)) (f v (S k).head?)
      (Function.update S k (S k).tail) with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | load a q ih =>
    have h0 : zqr zqb (some (emb (.zq1x (.load a q))), v, S) =
        (some (emb (.load (.zq1x q))), a v, S) := by
      simp [zqr, zq25, zq2e, hprog (.zq1x _), zq28]
    rcases ih (emb ∘ .load) (fun p ↦ hprog (.load p)) (a v) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | branch c q₁ q₂ ih₁ ih₂ =>
    cases hcv : c v
    · have h0 : zqr zqb (some (emb (.zq1x (.branch c q₁ q₂))), v, S) =
          (some (emb (.zq9d (.zq1x q₂))), v, S) := by
        simp [zqr, zq25, zq2e, hprog (.zq1x _), zq28, hcv]
      rcases ih₂ (emb ∘ .zq9d) (fun p ↦ hprog (.zq9d p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
    · have h0 : zqr zqb (some (emb (.zq1x (.branch c q₁ q₂))), v, S) =
          (some (emb (.zq9f (.zq1x q₁))), v, S) := by
        simp [zqr, zq25, zq2e, hprog (.zq1x _), zq28, hcv]
      rcases ih₁ (emb ∘ .zq9f) (fun p ↦ hprog (.zq9f p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [zq2z]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
  | goto l =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [zqr, zq25, zq2e, hprog (.zq1x _), zq28, TM2.stepAux]
  | halt =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [zqr, zq25, zq2e, hprog (.zq1x _), zq28, TM2.stepAux]

section UniformNormalization

def zq2d {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => zq2d q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => zq2d q
  | .branch _ q₁ q₂ => zq2d q₁ + zq2d q₂
  | .goto _ | .halt => 0

def zq2w {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) : (q : TM2.Stmt Γ Λ σ) → Fin (zq2d q) → σ → Option (Γ k)
  | .push k' f q, i, s =>
    Fin.lastCases (motive := fun _ ↦ Option (Γ k))
      (if h : k' = k then some (h ▸ f s) else none) (fun j ↦ zq2w k q j s) i
  | .peek _ _ q, i, s | .pop _ _ q, i, s | .load _ q, i, s => zq2w k q i s
  | .branch _ q₁ q₂, i, s =>
    Fin.addCases (motive := fun _ ↦ Option (Γ k))
      (fun j ↦ zq2w k q₁ j s) (fun j ↦ zq2w k q₂ j s) i
  | .goto _, i, _ | .halt, i, _ => Fin.elim0 i

abbrev zq7l (tm : FinTM2) : Type :=
  (tm.Γ tm.k₀) ⊕ (Σ l : tm.Λ, Fin (zq2d (tm.m l)) × tm.σ)

instance zqij (tm : FinTM2) : Fintype (zq7l tm) := by
  let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin; infer_instance

def zq9h (tm : FinTM2) (k : tm.K) : zq7l tm → Option (tm.Γ k)
  | .inl a => let _ := tm.kDecidableEq; if h : tm.k₀ = k then some (h ▸ a) else none
  | .inr ⟨l, idx, s⟩ => let _ := tm.kDecidableEq; zq2w k (tm.m l) idx s

def zq1o {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k)) :
    (q : TM2.Stmt Γ Λ σ) → (Fin (zq2d q) × σ → Fin C) →
      TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)
  | .push k _ q, mkC =>
    .push (eK k) (fun sv ↦ mkC (Fin.last _, eσ.symm sv))
      (zq1o eK eΛ eσ ev q (fun p ↦ mkC (p.1.castSucc, p.2)))
  | .peek k f q, mkC =>
    .peek (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (zq1o eK eΛ eσ ev q mkC)
  | .pop k f q, mkC =>
    .pop (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (zq1o eK eΛ eσ ev q mkC)
  | .load a q, mkC =>
    .load (fun sv ↦ eσ (a (eσ.symm sv))) (zq1o eK eΛ eσ ev q mkC)
  | .branch c q₁ q₂, mkC =>
    .branch (fun sv ↦ c (eσ.symm sv))
      (zq1o eK eΛ eσ ev q₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)))
      (zq1o eK eΛ eσ ev q₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)))
  | .goto l, _ => .goto (fun sv ↦ eΛ (l (eσ.symm sv)))
  | .halt, _ => .halt

def zq32 {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (u : TM2.Cfg (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) : TM2.Cfg Γ Λ σ :=
  ⟨u.l.map eΛ.symm, eσ.symm u.var, fun k ↦ (u.stk (eK k)).filterMap (ev k)⟩

end UniformNormalization

lemma zqd6 {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (q : TM2.Stmt Γ Λ σ) (mkC : Fin (zq2d q) × σ → Fin C)
    (hmk : ∀ (i : Fin (zq2d q)) (s : σ) (k : K),
      ev k (mkC (i, s)) = zq2w k q i s)
    (v : Fin nσ) (S : Fin nK → List (Fin C))
    (hS : ∀ k c, c ∈ S (eK k) → (ev k c).isSome) :
    (∀ k c, c ∈ (TM2.stepAux (zq1o eK eΛ eσ ev q mkC) v S).stk (eK k) →
      (ev k c).isSome) ∧
    zq32 eK eΛ eσ ev (TM2.stepAux (zq1o eK eΛ eσ ev q mkC) v S) =
      TM2.stepAux q (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [zq1o, TM2.stepAux]
    have hev_last : ev k (mkC (Fin.last _, eσ.symm v)) = some (f (eσ.symm v)) := by
      simpa [zq2w] using hmk (Fin.last (zq2d q)) (eσ.symm v) k
    have hS' : ∀ k' c,
        c ∈ Function.update S (eK k) (mkC (Fin.last _, eσ.symm v) :: S (eK k)) (eK k') →
        (ev k' c).isSome := fun k' c hc ↦ by
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc
        rcases List.mem_cons.mp hc with rfl | hc <;> [simp [hev_last]; exact hS _ c hc]
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have hmk' : ∀ (j : Fin (zq2d q)) (s : σ) (k' : K),
        ev k' ((fun p : Fin (zq2d q) × σ ↦ mkC (p.1.castSucc, p.2)) (j, s)) =
          zq2w k' q j s := fun j s k' ↦ by
      simpa [zq2w] using hmk j.castSucc s k'
    have ⟨hinv, hdec⟩ := ih (fun p ↦ mkC (p.1.castSucc, p.2)) hmk' v _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [hev_last]); simp [hk, eK.injective.ne hk] ]
  | peek k f q ih =>
    dsimp only [zq1o, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply, hhead])⟩
  | pop k f q ih =>
    dsimp only [zq1o, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have htail : ((S (eK k)).tail).filterMap (ev k) = ((S (eK k)).filterMap (ev k)).tail := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have hS' : ∀ k' c, c ∈ Function.update S (eK k) (S (eK k)).tail (eK k') → (ev k' c).isSome := by
      intro k' c hc
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have ⟨hinv, hdec⟩ :=
      ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    rw [Equiv.symm_apply_apply, hhead]; congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [htail]); simp [hk, eK.injective.ne hk] ]
  | load a q ih =>
    dsimp only [zq1o, TM2.stepAux]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (a (eσ.symm v))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply])⟩
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [zq1o, TM2.stepAux]
    cases hc : c (eσ.symm v)
    · try dsimp only [Bool.cond_false]
      refine ih₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [zq2w] using hmk (Fin.natAdd (zq2d q₁) j) s k'
    · try dsimp only [Bool.cond_true]
      refine ih₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [zq2w] using hmk (Fin.castAdd (zq2d q₂) j) s k'
  | goto _ | halt => exact ⟨hS, by simp [zq1o, TM2.stepAux, zq32]⟩

structure zqj (tm : FinTM2) where
  
  nK : ℕ
  
  nPC : ℕ
  
  nσ : ℕ
  
  C : ℕ
  
  eK : tm.K ≃ Fin nK
  
  ev : ∀ k : tm.K, Fin C → Option (tm.Γ k)
  
  zq6q : tm.Γ tm.k₀ → Fin C
  
  zqil : ∀ a, ev tm.k₀ (zq6q a) = some a
  
  zqd3 : Function.Injective zq6q
  
  zq96 : Fin nPC
  
  zqaw : Fin nσ
  
  zqb : Fin nPC → zq4i (Fin nK) (Fin nPC) (Fin nσ) (Fin C)
  
  maxDepth : ℕ
  
  zqh7 : 0 < maxDepth
  


  zq9z :
    ∀ {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {T : ℕ},
      TM2OutputsInTime tm L (some L') T →
        let initCfg : zq3p (Fin nK) (Fin nPC) (Fin nσ) (Fin C) :=
          (some zq96, zqaw, fun k ↦ if k = eK tm.k₀ then L.map zq6q else [])
        let res := (zqr zqb)^[maxDepth * T] initCfg
        res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head?

lemma zqer {tm : FinTM2} {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)}
    {T : ℕ} (hout : TM2OutputsInTime tm L (some L') T) :
    let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
    let _ := tm.σFin; let _ := tm.Γk₀Fin
    let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
    let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
    let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
    let eC : zq7l tm ≃ Fin (Fintype.card (zq7l tm)) := Fintype.equivFin (zq7l tm)
    let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
    let nσ := Fintype.card tm.σ; let C := Fintype.card (zq7l tm)
    let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ zq9h tm k (eC.symm c)
    let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
      fun l ↦ zq1o eK eΛ eσ ev (tm.m (eΛ.symm l))
        (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
    let PC := Σ l : Fin nΛ, zq1s (mUni l)
    let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
    let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .zq1x (mUni l)⟩
    let zqb : Fin (Fintype.card PC) → zq4i (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
      fun pc ↦
        let node := ePC.symm pc
        zq28 entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
    let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ zq2z (mUni l))
    let zq6q : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
    let initCfg : zq3p (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
      (some (entry (eΛ tm.main)), eσ tm.initialState,
        fun k ↦ if k = eK tm.k₀ then L.map zq6q else [])
    let res := (zqr zqb)^[maxDepth * T] initCfg
    res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head? := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : zq7l tm ≃ Fin (Fintype.card (zq7l tm)) := Fintype.equivFin (zq7l tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (zq7l tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ zq9h tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ zq1o eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, zq1s (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .zq1x (mUni l)⟩
  let zqb : Fin (Fintype.card PC) → zq4i (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      zq28 entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ zq2z (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, zq2z (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ zq2z (mUni l')) (Finset.mem_univ l)
  let zq6q : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  have hinSym_ev : ∀ a, ev tm.k₀ (zq6q a) = some a := fun a ↦ by simp [ev, zq6q, zq9h]
  have hsim : ∀ (s : ℕ) (ol : Option (Fin nΛ)) (v : Fin nσ) (S : Fin nK → List (Fin C)),
      (∀ k c, c ∈ S (eK k) → (ev k c).isSome) →
      (flip bind tm.step)^[s] (some (zq32 eK eΛ eσ ev ⟨ol, v, S⟩)) =
        some (haltList tm L') →
      ∃ d ≤ maxDepth * s,
        let res := (zqr zqb)^[d] (ol.map entry, v, S)
        res.1 = none ∧ (∀ k c, c ∈ res.2.2 (eK k) → (ev k c).isSome) ∧
          (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁) = L' := by
    intro s; induction s with
    | zero =>
      intro ol v S hS h0
      have hcfg : zq32 eK eΛ eσ ev ⟨ol, v, S⟩ = haltList tm L' := Option.some.inj h0
      cases ol with
      | none =>
        refine ⟨0, Nat.zero_le _, rfl, hS, ?_⟩
        simpa [zq32, haltList] using
          congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.stk tm.k₁) hcfg
      | some l =>
        have hl := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.l) hcfg
        simp [zq32, haltList] at hl
    | succ s ih =>
      intro ol v S hS hst
      cases ol with
      | none =>
        rw [Function.iterate_succ_apply] at hst
        have hs0 : flip bind tm.step (some (zq32 eK eΛ eσ ev ⟨none, v, S⟩)) = none := rfl
        rw [hs0, zq9r] at hst; cases hst
      | some l =>
        have hmk : ∀ (i : Fin (zq2d (tm.m (eΛ.symm l)))) (st : tm.σ) (k : tm.K),
            ev k (eC (.inr ⟨eΛ.symm l, i, st⟩)) = zq2w k (tm.m (eΛ.symm l)) i st :=
          fun _ _ _ ↦ by simp [ev, zq9h]
        have ⟨hinv, hdec⟩ := zqd6 eK eΛ eσ ev (tm.m (eΛ.symm l))
          (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) hmk v S hS
        have hs1 : tm.step (zq32 eK eΛ eσ ev ⟨some l, v, S⟩) =
            some (zq32 eK eΛ eσ ev (TM2.stepAux (mUni l) v S)) := by
          change some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
            (fun k ↦ (S (eK k)).filterMap (ev k))) = _
          exact congrArg some hdec.symm
        rw [zq4t tm.step s hs1] at hst
        have hprog_l : ∀ p : zq1s (mUni l),
            zqb (ePC ⟨l, p⟩) = zq28 entry (mUni l) (fun q ↦ ePC ⟨l, q⟩) p := fun p ↦ by
          dsimp only [zqb]; rw [Equiv.symm_apply_apply]
        obtain ⟨d₁, _, hd₁, hmicro₁⟩ := zqdw entry zqb (mUni l)
          (fun p ↦ ePC ⟨l, p⟩) hprog_l v S
        set nxt := TM2.stepAux (mUni l) v S
        obtain ⟨d₂, hd₂, hres⟩ := ih nxt.l nxt.var nxt.stk hinv hst
        refine ⟨d₁ + d₂, ?_, ?_⟩
        · have hd₁' : d₁ ≤ maxDepth := hd₁.trans (hDepth_ge l)
          rw [Nat.mul_succ]; omega
        · rw [Nat.add_comm d₁ d₂, Function.iterate_add_apply]
          have hmicro₁' :
              (zqr zqb)^[d₁] (Option.map entry (some l), v, S) =
                (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
          dsimp only; rw [hmicro₁']; exact hres
  let initS : Fin nK → List (Fin C) := fun k ↦ if k = eK tm.k₀ then L.map zq6q else []
  have hinit_inv : ∀ k c, c ∈ initS (eK k) → (ev k c).isSome := fun k c hc ↦ by
    dsimp only [initS] at hc
    by_cases hk : k = tm.k₀
    · subst hk; rw [if_pos rfl] at hc
      rcases List.mem_map.mp hc with ⟨a, _, rfl⟩; simp [hinSym_ev]
    · rw [if_neg (eK.injective.ne hk)] at hc; cases hc
  have hinit_dec : zq32 eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩ =
      initList tm L := by
    refine zqf (by simp [zq32, initList]) (by simp [zq32, initList]) fun k ↦ ?_
    dsimp only [zq32, initS]
    by_cases hk : k = tm.k₀
    · subst hk; rw [if_pos rfl, List.filterMap_map]
      have hflt : L.filterMap (ev tm.k₀ ∘ zq6q) = L := by
        have hgo : ∀ xs : List (tm.Γ tm.k₀), xs.filterMap (ev tm.k₀ ∘ zq6q) = xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as ih => rw [List.filterMap_cons_some (by simpa using hinSym_ev a), ih]
        exact hgo L
      rw [hflt]; simp [initList]
    · rw [if_neg (eK.injective.ne hk), List.filterMap_nil]; simp [initList, hk]
  have hout_eq : (flip bind tm.step)^[hout.steps]
      (some (zq32 eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩)) =
      some (haltList tm L') := by
    rw [hinit_dec]; exact hout.evals_in_steps
  obtain ⟨d, hd, hpc_none, hres_inv, hres_flt⟩ :=
    hsim hout.steps (some (eΛ tm.main)) (eσ tm.initialState) initS hinit_inv hout_eq
  change ((zqr zqb)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).1 = none
    at hpc_none
  change ∀ (k : tm.K), ∀ c ∈ ((zqr zqb)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK k), (ev k c).isSome = true
    at hres_inv
  change (((zqr zqb)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁)).filterMap (ev tm.k₁) =
    L' at hres_flt
  have hdT : d ≤ maxDepth * T := hd.trans (Nat.mul_le_mul_left maxDepth hout.steps_le_m)
  obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hdT
  dsimp only
  have hres_eq :
      (zqr zqb)^[maxDepth * T] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) =
        (zqr zqb)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) := by
    rw [hrem, Nat.add_comm d rem, Function.iterate_add_apply]
    rcases hr : (zqr zqb)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)
      with ⟨opc, v, S⟩
    rw [hr] at hpc_none; dsimp only at hpc_none; subst hpc_none
    exact zqda zqb v S rem
  rw [hres_eq]
  refine ⟨hpc_none, ?_⟩
  rw [← hres_flt]
  rcases hSk : ((zqr zqb)^[d]
      (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁) with _ | ⟨c, cs⟩
  · simp
  · have hc : (ev tm.k₁ c).isSome := hres_inv tm.k₁ c (by simp [hSk])
    rcases hev : ev tm.k₁ c with _ | x
    · rw [hev] at hc; cases hc
    · simp only [List.head?_cons, Option.bind_some, List.filterMap_cons_some hev]
      exact hev

noncomputable def zqgv (tm : FinTM2) : zqj tm :=
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : zq7l tm ≃ Fin (Fintype.card (zq7l tm)) := Fintype.equivFin (zq7l tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (zq7l tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ zq9h tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ zq1o eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, zq1s (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .zq1x (mUni l)⟩
  let zqb : Fin (Fintype.card PC) → zq4i (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      zq28 entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ zq2z (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, zq2z (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ zq2z (mUni l')) (Finset.mem_univ l)
  have hDepth_pos : 0 < maxDepth := by
    have h1 := zqfn (mUni (eΛ tm.main))
    have h2 := hDepth_ge (eΛ tm.main); omega
  let zq6q : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  { nK := nK, nPC := Fintype.card PC, nσ := nσ, C := C, eK := eK, ev := ev,
    zq6q := zq6q,
    zqil := fun a ↦ by simp [ev, zq6q, zq9h],
    zqd3 := fun a b h ↦ by have h' := eC.injective h; cases h'; rfl,
    zq96 := entry (eΛ tm.main), zqaw := eσ tm.initialState, zqb := zqb,
    maxDepth := maxDepth, zqh7 := hDepth_pos,
    zq9z := fun hout ↦ by exact zqer hout }

end Computability

end

end PLM48

section PLM49

section

namespace Computability

open Turing

def zq1m : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => Nat.log2 (n + 1) + 1

lemma zqcq (N : ℕ) : 0 < zq1m N := by
  cases N with
  | zero => decide
  | succ n => cases n with | zero => decide | succ _ => simp [zq1m]

theorem zq8w {N x : ℕ} (hx : x < N) : x < 2 ^ zq1m N := by
  cases N with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      obtain rfl : x = 0 := by omega
      decide
    | succ n =>
      dsimp only [zq1m]
      have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
      omega

def zq3d : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * zq3d (f ∘ Fin.succ)

@[simp] lemma zqie (f : Fin 0 → Bool) : zq3d f = 0 := rfl

@[simp] lemma zqeg {w : ℕ} (f : Fin (w + 1) → Bool) :
    zq3d f = (if f 0 then 1 else 0) + 2 * zq3d (f ∘ Fin.succ) := rfl

lemma zq8h {w x : ℕ} (hx : x < 2 ^ w) :
    zq3d (fun i : Fin w ↦ Nat.testBit x i.1) = x := by
  induction w generalizing x with
  | zero =>
    obtain rfl : x = 0 := by omega
    rfl
  | succ w ih =>
    rw [zqeg]
    have htl : ((fun i : Fin (w + 1) ↦ Nat.testBit x i.1) ∘ Fin.succ) =
        (fun i : Fin w ↦ Nat.testBit (x / 2) i.1) := by
      funext i; simp [Function.comp_apply, Nat.testBit_div_two]
    rw [htl, ih (by rw [pow_succ'] at hx; omega)]
    have h0 : Nat.testBit x 0 = (x % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    change (if Nat.testBit x 0 = true then 1 else 0) + 2 * (x / 2) = x
    rw [h0]
    cases hmod : x % 2 with
    | zero => simp; omega
    | succ r =>
      have : r = 0 := by omega
      subst this; simp; omega

def zq35 (N : ℕ) (o : Option (Fin N)) (i : Fin (zq1m (N + 1))) : Bool :=
  Nat.testBit (match o with | none => 0 | some x => x.1 + 1) i.1

def zq9 (N : ℕ) (f : Fin (zq1m (N + 1)) → Bool) : Option (Fin N) :=
  match zq3d f with
  | 0 => none
  | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none

lemma zqas (N : ℕ) (f : Fin (zq1m (N + 1)) → Bool) :
    zq9 N f =
      match zq3d f with
      | 0 => none
      | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none := rfl

@[simp] theorem zqk (N : ℕ) (o : Option (Fin N)) :
    zq9 N (zq35 N o) = o := by
  cases o with
  | none =>
    have hd : zq3d (zq35 N none) = 0 :=
      zq8h (zq8w (Nat.zero_lt_succ N))
    rw [zqas, hd]
  | some x =>
    have hd : zq3d (zq35 N (some x)) = x.1 + 1 :=
      zq8h (zq8w (Nat.succ_lt_succ x.2))
    rw [zqas, hd]; simp [x.2]

def zq53 (nPC nσ : ℕ) (opc : Option (Fin nPC)) (v : Fin nσ)
    (i : Fin (zq1m (nPC + 1) + zq1m nσ)) : Bool :=
  if h : i.1 < zq1m (nPC + 1) then zq35 nPC opc ⟨i.1, h⟩
  else Nat.testBit v.1 (i.1 - zq1m (nPC + 1))

def zqp (nPC nσ : ℕ) (f : Fin (zq1m (nPC + 1) + zq1m nσ) → Bool) :
    Option (Fin nPC) × Option (Fin nσ) :=
  let opc := zq9 nPC (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
  let vn := zq3d (fun i : Fin (zq1m nσ) ↦
    f ⟨zq1m (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩)
  (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none)

lemma zqee (nPC nσ : ℕ) (f : Fin (zq1m (nPC + 1) + zq1m nσ) → Bool) :
    zqp nPC nσ f =
      let opc := zq9 nPC (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
      let vn := zq3d (fun i : Fin (zq1m nσ) ↦
        f ⟨zq1m (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩)
      (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none) := rfl

@[simp] theorem zq2f {nPC nσ : ℕ}
    (opc : Option (Fin nPC)) (v : Fin nσ) :
    zqp nPC nσ (zq53 nPC nσ opc v) = (opc, some v) := by
  have h1 : (fun i : Fin (zq1m (nPC + 1)) ↦
      zq53 nPC nσ opc v ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) =
      zq35 nPC opc := by
    funext i; simp [zq53, i.2]
  have h2 : zq3d (fun i : Fin (zq1m nσ) ↦
      zq53 nPC nσ opc v ⟨zq1m (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩) = v.1 := by
    have hf : (fun i : Fin (zq1m nσ) ↦
        zq53 nPC nσ opc v ⟨zq1m (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩) =
        (fun i : Fin (zq1m nσ) ↦ Nat.testBit v.1 i.1) := by
      funext i
      simp [zq53, show ¬ (zq1m (nPC + 1) + i.1 < zq1m (nPC + 1)) by omega]
    rw [hf]; exact zq8h (zq8w v.2)
  rw [zqee]; dsimp only
  rw [h1, zqk, h2]
  simp [v.2]

abbrev zq3 {tm : FinTM2} (M : zqj tm) : ℕ :=
  zq1m (M.nPC + 1) + zq1m M.nσ

abbrev zq4 {tm : FinTM2} (M : zqj tm) : ℕ :=
  zq1m (M.C + 1)

lemma zqdy {tm : FinTM2} (M : zqj tm) :
    zq4 M = zq1m (M.C + 1) := rfl

def zq3r {tm : FinTM2} (M : zqj tm) :
    (Fin (zq3 M) → Bool) → Bool := fun w ↦
  decide (zqp M.nPC M.nσ w = (some M.zq96, some M.zqaw))

lemma zqat {tm : FinTM2} (M : zqj tm) (w : Fin (zq3 M) → Bool) :
    zq3r M w = decide (zqp M.nPC M.nσ w = (some M.zq96, some M.zqaw)) :=
  rfl

def zq4s {tm : FinTM2} (M : zqj tm) :
    (Fin (2 * zq3 M + zq4 M) → Bool) → Bool := fun w ↦
  let c0 := zqp M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
  let hs := zq9 M.C
    fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
  let c1 := zqp M.nPC M.nσ
    fun i ↦ w ⟨zq3 M + zq4 M + i.1,
      by dsimp only [zq3, zq4] at i ⊢; omega⟩
  match c0.2, c1.2 with
  | some v0, some v1 =>
    let nxt := zq25 M.zqb c0.1 v0 hs
    decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
  | _, _ => false

lemma zqfo {tm : FinTM2} (M : zqj tm)
    (w : Fin (2 * zq3 M + zq4 M) → Bool) :
    zq4s M w =
      let c0 := zqp M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
      let hs := zq9 M.C
        fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
      let c1 := zqp M.nPC M.nσ
        fun i ↦ w ⟨zq3 M + zq4 M + i.1,
          by dsimp only [zq3, zq4] at i ⊢; omega⟩
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := zq25 M.zqb c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := rfl

def zq2o {tm : FinTM2} (M : zqj tm) (k : Fin M.nK) :
    (Fin (zq3 M + 2 * zq4 M) → Bool) → Bool := fun w ↦
  let c0 := zqp M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
  let hs := zq9 M.C
    fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
  let top := zq9 M.C
    fun i ↦ w ⟨zq3 M + zq4 M + i.1,
      by dsimp only [zq3, zq4] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => true
  | some pc, some _ =>
    match M.zqb pc with
    | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
    | _ => true
  | _, _ => false

lemma zqf8 {tm : FinTM2} (M : zqj tm) (k : Fin M.nK)
    (w : Fin (zq3 M + 2 * zq4 M) → Bool) :
    zq2o M k w =
      let c0 := zqp M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
      let hs := zq9 M.C
        fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
      let top := zq9 M.C
        fun i ↦ w ⟨zq3 M + zq4 M + i.1,
          by dsimp only [zq3, zq4] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match M.zqb pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := rfl

def zq22 {tm : FinTM2} (M : zqj tm) (k : Fin M.nK) (isZero isLast : Bool) :
    (Fin (zq3 M + 4 * zq4 M) → Bool) → Bool := fun w ↦
  let c0 := zqp M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
  let left := zq9 M.C
    fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
  let cur := zq9 M.C
    fun i ↦ w ⟨zq3 M + zq4 M + i.1,
      by dsimp only [zq3, zq4] at i ⊢; omega⟩
  let right := zq9 M.C
    fun i ↦ w ⟨zq3 M + 2 * zq4 M + i.1,
      by dsimp only [zq3, zq4] at i ⊢; omega⟩
  let next := zq9 M.C
    fun i ↦ w ⟨zq3 M + 3 * zq4 M + i.1,
      by dsimp only [zq3, zq4] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => decide (next = cur)
  | some pc, some v0 =>
    match M.zqb pc with
    | .push k' f _ =>
      if k' = k then decide (next = if isZero then some (f v0) else left)
      else decide (next = cur)
    | .pop k' _ _ =>
      if k' = k then decide (next = if isLast then none else right)
      else decide (next = cur)
    | _ => decide (next = cur)
  | _, _ => false

lemma zqfg {tm : FinTM2} (M : zqj tm) (k : Fin M.nK) (isZero isLast : Bool)
    (w : Fin (zq3 M + 4 * zq4 M) → Bool) :
    zq22 M k isZero isLast w =
      let c0 := zqp M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
      let left := zq9 M.C
        fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
      let cur := zq9 M.C
        fun i ↦ w ⟨zq3 M + zq4 M + i.1,
          by dsimp only [zq3, zq4] at i ⊢; omega⟩
      let right := zq9 M.C
        fun i ↦ w ⟨zq3 M + 2 * zq4 M + i.1,
          by dsimp only [zq3, zq4] at i ⊢; omega⟩
      let next := zq9 M.C
        fun i ↦ w ⟨zq3 M + 3 * zq4 M + i.1,
          by dsimp only [zq3, zq4] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match M.zqb pc with
        | .push k' f _ =>
          if k' = k then decide (next = if isZero then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if isLast then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := rfl

def zq1h {tm : FinTM2} (M : zqj tm) (o : Option (Fin M.C)) :
    (Fin (zq4 M) → Bool) → Bool := fun w ↦
  decide (zq9 M.C w = o)

lemma zq54 {tm : FinTM2} (M : zqj tm) (o : Option (Fin M.C))
    (w : Fin (zq4 M) → Bool) :
    zq1h M o w = decide (zq9 M.C w = o) := rfl

def zq41 {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C) :
    (Fin (zq4 M) → Bool) → Bool := fun w ↦
  match zq9 M.C w with
  | none => true
  | some c => decide (c = inR false ∨ c = inR true)

lemma zq9n {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (w : Fin (zq4 M) → Bool) :
    zq41 M inR w =
      match zq9 M.C w with
      | none => true
      | some c => decide (c = inR false ∨ c = inR true) := rfl

def zq3t {tm : FinTM2} (M : zqj tm) :
    (Fin (zq4 M + zq4 M) → Bool) → Bool := fun w ↦
  let prev := zq9 M.C
    fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
  let cur := zq9 M.C
    fun i ↦ w ⟨zq4 M + i.1, Nat.add_lt_add_left i.2 _⟩
  match prev with
  | none => decide (cur = none)
  | some _ => true

lemma zqcp {tm : FinTM2} (M : zqj tm)
    (w : Fin (zq4 M + zq4 M) → Bool) :
    zq3t M w =
      let prev := zq9 M.C
        fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
      let cur := zq9 M.C
        fun i ↦ w ⟨zq4 M + i.1, Nat.add_lt_add_left i.2 _⟩
      match prev with
      | none => decide (cur = none)
      | some _ => true := rfl

def zq3y {tm : FinTM2} (M : zqj tm) (zq1 : Fin M.C → Bool) :
    (Fin (zq3 M + zq4 M) → Bool) → Bool := fun w ↦
  let c := zqp M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
  let top := zq9 M.C
    fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
  match c.1, c.2, top with
  | none, some _, some sym => zq1 sym
  | _, _, _ => false

lemma zqec {tm : FinTM2} (M : zqj tm) (zq1 : Fin M.C → Bool)
    (w : Fin (zq3 M + zq4 M) → Bool) :
    zq3y M zq1 w =
      let c := zqp M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [zq3] at i ⊢; omega⟩
      let top := zq9 M.C
        fun i ↦ w ⟨zq3 M + i.1, by dsimp only [zq3, zq4] at i ⊢; omega⟩
      match c.1, c.2, top with
      | none, some _, some sym => zq1 sym
      | _, _, _ => false := rfl

def zq1c {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (zq1 : Fin M.C → Bool) : ℕ :=
  let b1 := max (zqd (zq3r M)).2 (zqd (zq4s M)).2
  let b2 := max (zqd (zq1h M none)).2
    (max (zqd (zq41 M inR)).2
      (max (zqd (zq3t M)).2
        (zqd (zq3y M zq1)).2))
  let b3 := Finset.univ.sup fun k : Fin M.nK ↦ (zqd (zq2o M k)).2
  let b4 := Finset.univ.sup fun c : Fin M.C ↦ (zqd (zq1h M (some c))).2
  let b5 := Finset.univ.sup fun p : Fin M.nK × Bool × Bool ↦
    (zqd (zq22 M p.1 p.2.1 p.2.2)).2
  max 1 (max b1 (max b2 (max b3 (max b4 b5))))

lemma zqe3 {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq3r M)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma zqg4 {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq4s M)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma zqc5 {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq1h M none)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

lemma zqd8 {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq41 M inR)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

lemma zqcv {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq3t M)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma zqeu {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (zqd (zq3y M acc)).2 ≤ zq1c M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma zqfy {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) :
    (zqd (zq2o M k)).2 ≤ zq1c M inR acc :=
  le_trans (Finset.le_sup (f := fun k' ↦ (zqd (zq2o M k')).2)
    (Finset.mem_univ k))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))

lemma zqea {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (c : Fin M.C) :
    (zqd (zq1h M (some c))).2 ≤ zq1c M inR acc :=
  le_trans (Finset.le_sup (f := fun c' ↦ (zqd (zq1h M (some c'))).2)
    (Finset.mem_univ c))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma zqfp {tm : FinTM2} (M : zqj tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) (z l : Bool) :
    (zqd (zq22 M k z l)).2 ≤ zq1c M inR acc :=
  le_trans (Finset.le_sup
    (f := fun p : Fin M.nK × Bool × Bool ↦ (zqd (zq22 M p.1 p.2.1 p.2.2)).2)
    (Finset.mem_univ (k, z, l)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

structure zqc (tm : FinTM2) where
  
  M : zqj tm
  
  inR : Bool → Fin M.C
  
  zqe0 : Function.Injective inR
  
  zq1 : Fin M.C → Bool
  
  zqz : List (Fin M.C)
  
  Q : ℕ
  
  T : ℕ
  
  S : ℕ
  

  hS : zqz.length + Q + T + 1 ≤ S

namespace zqc

variable {tm : FinTM2} (P : zqc tm)

lemma zqa5 : 0 < P.S := by have := P.hS; omega

def zqq : ℕ := zq3 P.M + zq4 P.M + P.M.nK * P.S * zq4 P.M

lemma zq8t : P.zqq = zq3 P.M + zq4 P.M + P.M.nK * P.S * zq4 P.M :=
  rfl

def zqg : ℕ := (P.T + 1) * P.zqq

lemma zqfw : P.zqg = (P.T + 1) * P.zqq := rfl

def zq5x (t b : ℕ) : ℕ := t * P.zqq + b

lemma zq8u (t b : ℕ) : P.zq5x t b = t * P.zqq + b := rfl

def zqam (t b : ℕ) : ℕ := t * P.zqq + zq3 P.M + b

lemma zqez (t b : ℕ) : P.zqam t b = t * P.zqq + zq3 P.M + b := rfl

def zq3e (t k j b : ℕ) : ℕ :=
  t * P.zqq + zq3 P.M + zq4 P.M + (k * P.S + j) * zq4 P.M + b

lemma zqa4 (t k j b : ℕ) :
    P.zq3e t k j b =
      t * P.zqq + zq3 P.M + zq4 P.M + (k * P.S + j) * zq4 P.M + b := rfl

lemma zqhs {t b : ℕ} (ht : t ≤ P.T) (hb : b < zq3 P.M) :
    P.zq5x t b < P.zqg := by
  have h1 : zq3 P.M ≤ P.zqq := by dsimp only [zqq]; omega
  have h2 : t * P.zqq + b < (t + 1) * P.zqq := by rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

lemma zqhr {t b : ℕ} (ht : t ≤ P.T) (hb : b < zq4 P.M) :
    P.zqam t b < P.zqg := by
  have h1 : zq3 P.M + zq4 P.M ≤ P.zqq := by dsimp only [zqq]; omega
  have h2 : t * P.zqq + zq3 P.M + b < (t + 1) * P.zqq := by
    rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

lemma zqfz {t k j b : ℕ} (ht : t ≤ P.T) (hk : k < P.M.nK) (hj : j < P.S)
    (hb : b < zq4 P.M) : P.zq3e t k j b < P.zqg := by
  have hkj : k * P.S + j < P.M.nK * P.S := by
    calc k * P.S + j < k * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ hk
  have hkjb : (k * P.S + j) * zq4 P.M + b < P.M.nK * P.S * zq4 P.M := by
    calc (k * P.S + j) * zq4 P.M + b
        < (k * P.S + j) * zq4 P.M + zq4 P.M := Nat.add_lt_add_left hb _
      _ = (k * P.S + j + 1) * zq4 P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * zq4 P.M := Nat.mul_le_mul_right _ hkj
  have hrow : zq3 P.M + zq4 P.M + ((k * P.S + j) * zq4 P.M + b) <
      P.zqq := by
    dsimp only [zqq]; omega
  have h2 : P.zq3e t k j b < (t + 1) * P.zqq := by
    dsimp only [zq3e]; rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

def zq11 (t : ℕ) (ht : t ≤ P.T) (i : Fin (zq3 P.M)) : Fin P.zqg :=
  ⟨P.zq5x t i.1, P.zqhs ht i.2⟩

@[simp] 
lemma zqgw (t : ℕ) (ht : t ≤ P.T) (i : Fin (zq3 P.M)) :
    (P.zq11 t ht i).1 = P.zq5x t i.1 := rfl

def zq4b (t : ℕ) (ht : t ≤ P.T) (i : Fin (zq4 P.M)) : Fin P.zqg :=
  ⟨P.zqam t i.1, P.zqhr ht i.2⟩

@[simp] 
lemma zqj3 (t : ℕ) (ht : t ≤ P.T) (i : Fin (zq4 P.M)) :
    (P.zq4b t ht i).1 = P.zqam t i.1 := rfl

def zql (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (zq4 P.M)) : Fin P.zqg :=
  ⟨P.zq3e t k.1 j i.1, P.zqfz ht k.2 hj i.2⟩

lemma zqgy (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (zq4 P.M)) :
    P.zql t ht k j hj i = ⟨P.zq3e t k.1 j i.1, P.zqfz ht k.2 hj i.2⟩ := rfl

@[simp] 
lemma zq6j (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (zq4 P.M)) :
    (P.zql t ht k j hj i).1 = P.zq3e t k.1 j i.1 := rfl

def zq27 {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) : Fin N :=
  if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩

lemma zqd5 {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    zq27 u v i = if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩ := rfl

@[simp] 
lemma zqis {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    (zq27 u v i).1 =
      if h : i.1 < m₁ then (u ⟨i.1, h⟩).1 else (v ⟨i.1 - m₁, by omega⟩).1 := by
  dsimp only [zq27]; split_ifs <;> rfl

lemma zqaj {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₁) :
    (base ∘ zq27 u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ = base (u i) := by
  simp [Function.comp_apply, zq27, i.2]

lemma zqa2 {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₂) :
    (base ∘ zq27 u v) ⟨m₁ + i.1, Nat.add_lt_add_left i.2 _⟩ = base (v i) := by
  simp [Function.comp_apply, zq27, show ¬ (m₁ + i.1 < m₁) by omega]

def zq3c (t : ℕ) (ht : t < P.T) :
    Fin (2 * zq3 P.M + zq4 P.M) → Fin P.zqg := fun i ↦
  if h1 : i.1 < zq3 P.M then P.zq11 t (Nat.le_of_lt ht) ⟨i.1, h1⟩
  else if h2 : i.1 < zq3 P.M + zq4 P.M then
    P.zq4b t (Nat.le_of_lt ht) ⟨i.1 - zq3 P.M, by omega⟩
  else P.zq11 (t + 1) ht ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩

lemma zq9x (t : ℕ) (ht : t < P.T) (i : Fin (2 * zq3 P.M + zq4 P.M)) :
    P.zq3c t ht i =
      if h1 : i.1 < zq3 P.M then P.zq11 t (Nat.le_of_lt ht) ⟨i.1, h1⟩
      else if h2 : i.1 < zq3 P.M + zq4 P.M then
        P.zq4b t (Nat.le_of_lt ht) ⟨i.1 - zq3 P.M, by omega⟩
      else P.zq11 (t + 1) ht ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩ := rfl

@[simp] 
lemma zqes (t : ℕ) (ht : t < P.T) (i : Fin (2 * zq3 P.M + zq4 P.M)) :
    (P.zq3c t ht i).1 =
      if i.1 < zq3 P.M then P.zq5x t i.1
      else if i.1 < zq3 P.M + zq4 P.M then P.zqam t (i.1 - zq3 P.M)
      else P.zq5x (t + 1) (i.1 - (zq3 P.M + zq4 P.M)) := by
  dsimp only [zq3c, zq11, zq4b]; split_ifs <;> rfl

def zq2x (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    Fin (zq3 P.M + 2 * zq4 P.M) → Fin P.zqg := fun i ↦
  if h1 : i.1 < zq3 P.M then P.zq11 t ht ⟨i.1, h1⟩
  else if h2 : i.1 < zq3 P.M + zq4 P.M then
    P.zq4b t ht ⟨i.1 - zq3 P.M, by omega⟩
  else P.zql t ht k 0 P.zqa5 ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩

lemma zq99 (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (zq3 P.M + 2 * zq4 P.M)) :
    P.zq2x t ht k i =
      if h1 : i.1 < zq3 P.M then P.zq11 t ht ⟨i.1, h1⟩
      else if h2 : i.1 < zq3 P.M + zq4 P.M then
        P.zq4b t ht ⟨i.1 - zq3 P.M, by omega⟩
      else P.zql t ht k 0 P.zqa5 ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩ := rfl

@[simp] 
lemma zqe7 (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (zq3 P.M + 2 * zq4 P.M)) :
    (P.zq2x t ht k i).1 =
      if i.1 < zq3 P.M then P.zq5x t i.1
      else if i.1 < zq3 P.M + zq4 P.M then P.zqam t (i.1 - zq3 P.M)
      else P.zq3e t k.1 0 (i.1 - (zq3 P.M + zq4 P.M)) := by
  dsimp only [zq2x, zq11, zq4b, zql]; split_ifs <;> rfl

def zq26 (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    Fin (zq3 P.M + 4 * zq4 P.M) → Fin P.zqg := fun i ↦
  let ht0 := Nat.le_of_lt ht
  let jLeft := j - 1
  let jRight := if j + 1 < P.S then j + 1 else j
  have hjL : jLeft < P.S := by omega
  have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
  if h0 : i.1 < zq3 P.M then P.zq11 t ht0 ⟨i.1, h0⟩
  else if h1 : i.1 < zq3 P.M + zq4 P.M then
    P.zql t ht0 k jLeft hjL ⟨i.1 - zq3 P.M, by omega⟩
  else if h2 : i.1 < zq3 P.M + 2 * zq4 P.M then
    P.zql t ht0 k j hj ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩
  else if h3 : i.1 < zq3 P.M + 3 * zq4 P.M then
    P.zql t ht0 k jRight hjR ⟨i.1 - (zq3 P.M + 2 * zq4 P.M), by omega⟩
  else P.zql (t + 1) ht k j hj ⟨i.1 - (zq3 P.M + 3 * zq4 P.M), by omega⟩

lemma zq6m (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (zq3 P.M + 4 * zq4 P.M)) :
    P.zq26 t ht k j hj i =
      let ht0 := Nat.le_of_lt ht
      let jLeft := j - 1
      let jRight := if j + 1 < P.S then j + 1 else j
      have hjL : jLeft < P.S := by omega
      have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
      if h0 : i.1 < zq3 P.M then P.zq11 t ht0 ⟨i.1, h0⟩
      else if h1 : i.1 < zq3 P.M + zq4 P.M then
        P.zql t ht0 k jLeft hjL ⟨i.1 - zq3 P.M, by omega⟩
      else if h2 : i.1 < zq3 P.M + 2 * zq4 P.M then
        P.zql t ht0 k j hj ⟨i.1 - (zq3 P.M + zq4 P.M), by omega⟩
      else if h3 : i.1 < zq3 P.M + 3 * zq4 P.M then
        P.zql t ht0 k jRight hjR ⟨i.1 - (zq3 P.M + 2 * zq4 P.M), by omega⟩
      else P.zql (t + 1) ht k j hj ⟨i.1 - (zq3 P.M + 3 * zq4 P.M), by omega⟩ :=
  rfl

@[simp] 
lemma zqet (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (zq3 P.M + 4 * zq4 P.M)) :
    (P.zq26 t ht k j hj i).1 =
      if i.1 < zq3 P.M then P.zq5x t i.1
      else if i.1 < zq3 P.M + zq4 P.M then
        P.zq3e t k.1 (j - 1) (i.1 - zq3 P.M)
      else if i.1 < zq3 P.M + 2 * zq4 P.M then
        P.zq3e t k.1 j (i.1 - (zq3 P.M + zq4 P.M))
      else if i.1 < zq3 P.M + 3 * zq4 P.M then
        P.zq3e t k.1 (if j + 1 < P.S then j + 1 else j)
          (i.1 - (zq3 P.M + 2 * zq4 P.M))
      else P.zq3e (t + 1) k.1 j (i.1 - (zq3 P.M + 3 * zq4 P.M)) := by
  dsimp only [zq26, zq11, zql]; split_ifs <;> rfl

def zq1p (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) : zq56 P.zqg :=
  let w := P.zql 0 (Nat.zero_le _) k j hj
  if k = P.M.eK tm.k₀ then
    if hj_in : j < P.zqz.length then
      ⟨zq4 P.M, zq1h P.M (some (P.zqz[j]'hj_in)), w⟩
    else if j < P.zqz.length + P.Q then
      ⟨zq4 P.M, zq41 P.M P.inR, w⟩
    else
      ⟨zq4 P.M, zq1h P.M none, w⟩
  else
    ⟨zq4 P.M, zq1h P.M none, w⟩

lemma zq4e (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.zq1p k j hj =
      let w := P.zql 0 (Nat.zero_le _) k j hj
      if k = P.M.eK tm.k₀ then
        if hj_in : j < P.zqz.length then
          ⟨zq4 P.M, zq1h P.M (some (P.zqz[j]'hj_in)), w⟩
        else if j < P.zqz.length + P.Q then
          ⟨zq4 P.M, zq41 P.M P.inR, w⟩
        else
          ⟨zq4 P.M, zq1h P.M none, w⟩
      else
        ⟨zq4 P.M, zq1h P.M none, w⟩ := rfl

def zq4c (r : ℕ) (hr : r + 1 < P.Q) : zq56 P.zqg :=
  have hj0 : P.zqz.length + r < P.S := by have := P.hS; omega
  have hj1 : P.zqz.length + (r + 1) < P.S := by have := P.hS; omega
  ⟨zq4 P.M + zq4 P.M, zq3t P.M,
    zq27 (P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + r) hj0)
      (P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + (r + 1)) hj1)⟩

lemma zq7x (r : ℕ) (hr : r + 1 < P.Q) :
    P.zq4c r hr =
      ⟨zq4 P.M + zq4 P.M, zq3t P.M,
        zq27 (P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + r)
          (by have := P.hS; omega))
          (P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + (r + 1))
            (by have := P.hS; omega))⟩ := rfl

def zq3w (t : ℕ) (ht : t < P.T) : List (zq56 P.zqg) :=
  (⟨2 * zq3 P.M + zq4 P.M, zq4s P.M,
      P.zq3c t ht⟩ : zq56 P.zqg) ::
    ((List.finRange P.M.nK).map fun k ↦
      (⟨zq3 P.M + 2 * zq4 P.M, zq2o P.M k,
        P.zq2x t (Nat.le_of_lt ht) k⟩ : zq56 P.zqg)) ++
    ((List.finRange P.M.nK).flatMap fun k ↦
      (List.finRange P.S).map fun j ↦
        (⟨zq3 P.M + 4 * zq4 P.M, zq22 P.M k (j.1 == 0) (j.1 + 1 == P.S),
          P.zq26 t ht k j.1 j.2⟩ : zq56 P.zqg))

lemma zq4r (t : ℕ) (ht : t < P.T) :
    P.zq3w t ht =
      (⟨2 * zq3 P.M + zq4 P.M, zq4s P.M,
          P.zq3c t ht⟩ : zq56 P.zqg) ::
        ((List.finRange P.M.nK).map fun k ↦
          (⟨zq3 P.M + 2 * zq4 P.M, zq2o P.M k,
            P.zq2x t (Nat.le_of_lt ht) k⟩ : zq56 P.zqg)) ++
        ((List.finRange P.M.nK).flatMap fun k ↦
          (List.finRange P.S).map fun j ↦
            (⟨zq3 P.M + 4 * zq4 P.M, zq22 P.M k (j.1 == 0) (j.1 + 1 == P.S),
              P.zq26 t ht k j.1 j.2⟩ : zq56 P.zqg)) := rfl

def zq4h : List (zq56 P.zqg) :=
  [⟨zq3 P.M, zq3r P.M, P.zq11 0 (Nat.zero_le _)⟩] ++
  ((List.finRange P.M.nK).flatMap fun k ↦
    (List.finRange P.S).map fun j ↦ P.zq1p k j.1 j.2) ++
  ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.zq4c r.1 hr)
    fun r _ ↦ by have := r.2; omega) ++
  ((List.finRange P.T).flatMap fun t ↦ P.zq3w t.1 t.2) ++
  [⟨zq3 P.M + zq4 P.M, zq3y P.M P.zq1,
    zq27 (P.zq11 P.T le_rfl) (P.zql P.T le_rfl (P.M.eK tm.k₁) 0 P.zqa5)⟩]

lemma zq3l :
    P.zq4h =
      [⟨zq3 P.M, zq3r P.M, P.zq11 0 (Nat.zero_le _)⟩] ++
      ((List.finRange P.M.nK).flatMap fun k ↦
        (List.finRange P.S).map fun j ↦ P.zq1p k j.1 j.2) ++
      ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.zq4c r.1 hr)
        fun r _ ↦ by have := r.2; omega) ++
      ((List.finRange P.T).flatMap fun t ↦ P.zq3w t.1 t.2) ++
      [⟨zq3 P.M + zq4 P.M, zq3y P.M P.zq1,
        zq27 (P.zq11 P.T le_rfl)
          (P.zql P.T le_rfl (P.M.eK tm.k₁) 0 P.zqa5)⟩] := rfl

theorem zqal :
    ∀ g ∈ P.zq4h,
      (zqd g.2.1).2 ≤ zq1c P.M P.inR P.zq1 := by
  intro g hg
  simp only [zq4h, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · exact zqe3 P.M P.inR P.zq1
  · dsimp only [zq1p]
    by_cases hk : k = P.M.eK tm.k₀
    · rw [if_pos hk]
      by_cases h1 : j.1 < P.zqz.length
      · rw [dif_pos h1]; exact zqea P.M P.inR P.zq1 _
      · rw [dif_neg h1]
        by_cases h2 : j.1 < P.zqz.length + P.Q
        · rw [if_pos h2]; exact zqd8 P.M P.inR P.zq1
        · rw [if_neg h2]; exact zqc5 P.M P.inR P.zq1
    · rw [if_neg hk]; exact zqc5 P.M P.inR P.zq1
  · exact zqcv P.M P.inR P.zq1
  · simp only [zq3w, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, List.mem_flatMap] at hg
    rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
    · exact zqg4 P.M P.inR P.zq1
    · exact zqfy P.M P.inR P.zq1 k
    · exact zqfp P.M P.inR P.zq1 k _ _
  · exact zqeu P.M P.inR P.zq1

def zq7o : zq5 :=
  zq6z (zq1c P.M P.inR P.zq1) P.zq4h P.zqal

lemma zqbd :
    P.zq7o =
      zq6z (zq1c P.M P.inR P.zq1) P.zq4h
        P.zqal := rfl

end zqc

end Computability

end

end PLM49

section PLM50

section

namespace Computability

open Turing

namespace zqc

variable {tm : FinTM2} (P : zqc tm)

lemma zqai {K PC σ Sym : Type} [DecidableEq K]
    (zqb : PC → zq4i K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym)
    {S : ℕ} (hL : L.length < S) (j : ℕ) (hj : j < S) :
    (zq2e zqb k opc v L)[j]? =
      match opc with
      | none => L[j]?
      | some pc =>
        match zqb pc with
        | .push k' f _ =>
          if k' = k then (if j = 0 then some (f v) else L[j - 1]?) else L[j]?
        | .pop k' _ _ =>
          if k' = k then (if j + 1 = S then none else L[j + 1]?) else L[j]?
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L[j]? := by
  rw [zqfb]
  cases opc with
  | none => rfl
  | some pc =>
    dsimp only
    cases zqb pc with
    | push k' f _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        cases j with | zero => rfl | succ _ => simp
      · simp [hk]
    | pop k' _ _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        have htail : L.tail[j]? = L[j + 1]? := by cases L <;> simp
        rw [htail]
        by_cases hjS : j + 1 = S
        · rw [if_pos hjS]; exact List.getElem?_eq_none (by omega)
        · rw [if_neg hjS]
      · simp [hk]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl

lemma zq60 (base : Fin P.zqg → Bool)
    (u v : Fin (zq4 P.M) → Fin P.zqg) :
    zq3t P.M (base ∘ zq27 u v) =
      match zq9 P.M.C (base ∘ u) with
      | none => decide (zq9 P.M.C (base ∘ v) = none)
      | some _ => true := by
  have h0 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ zq27 u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ zqaj base u v i
  have h1 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ zq27 u v) ⟨zq4 P.M + i.1, Nat.add_lt_add_left i.2 _⟩) = base ∘ v :=
    funext fun i ↦ zqa2 base u v i
  rw [zqcp, h0, h1]; simp only
  cases zq9 P.M.C (base ∘ u) <;> rfl

lemma zq7b (base : Fin P.zqg → Bool)
    (u : Fin (zq3 P.M) → Fin P.zqg)
    (v : Fin (zq4 P.M) → Fin P.zqg) :
    zq3y P.M P.zq1 (base ∘ zq27 u v) =
      match (zqp P.M.nPC P.M.nσ (base ∘ u)).1,
            (zqp P.M.nPC P.M.nσ (base ∘ u)).2,
            zq9 P.M.C (base ∘ v) with
      | none, some _, some sym => P.zq1 sym
      | _, _, _ => false := by
  have h0 : (fun i : Fin (zq3 P.M) ↦
      (base ∘ zq27 u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ zqaj base u v i
  have h1 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ zq27 u v) ⟨zq3 P.M + i.1, Nat.add_lt_add_left i.2 _⟩) = base ∘ v :=
    funext fun i ↦ zqa2 base u v i
  rw [zqec, h0, h1]; simp only
  rcases zqp P.M.nPC P.M.nσ (base ∘ u) with ⟨_ | _, _ | _⟩ <;>
    cases zq9 P.M.C (base ∘ v) <;> rfl

lemma zq7d (base : Fin P.zqg → Bool)
    (t : ℕ) (ht : t < P.T) :
    zq4s P.M (base ∘ P.zq3c t ht) =
      let c0 := zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t (Nat.le_of_lt ht))
      let hs := zq9 P.M.C (base ∘ P.zq4b t (Nat.le_of_lt ht))
      let c1 := zqp P.M.nPC P.M.nσ (base ∘ P.zq11 (t + 1) ht)
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := zq25 P.M.zqb c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := by
  have h0 : (fun i : Fin (zq3 P.M) ↦
      (base ∘ P.zq3c t ht) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.zq11 t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, zq9x]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq3c t ht) ⟨zq3 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zq4b t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, zq9x]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.zq4b t _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (zq3 P.M) ↦
      (base ∘ P.zq3c t ht)
        ⟨zq3 P.M + zq4 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zq11 (t + 1) ht := by
    funext i; simp only [Function.comp_apply, zq9x]
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact congrArg (base ∘ P.zq11 (t + 1) ht) (Fin.ext (by dsimp only; omega))
  rw [zqfo, h0, h1, h2]; simp only
  rcases zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t (Nat.le_of_lt ht)) with ⟨_, _ | _⟩ <;>
    rcases zqp P.M.nPC P.M.nσ (base ∘ P.zq11 (t + 1) ht) with ⟨_, _ | _⟩ <;> rfl

lemma zq78 (base : Fin P.zqg → Bool)
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    zq2o P.M k (base ∘ P.zq2x t ht k) =
      let c0 := zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t ht)
      let hs := zq9 P.M.C (base ∘ P.zq4b t ht)
      let top := zq9 P.M.C (base ∘ P.zql t ht k 0 P.zqa5)
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match P.M.zqb pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := by
  have h0 : (fun i : Fin (zq3 P.M) ↦
      (base ∘ P.zq2x t ht k) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.zq11 t ht := by
    funext i; simp only [Function.comp_apply, zq99]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq2x t ht k) ⟨zq3 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zq4b t ht := by
    funext i; simp only [Function.comp_apply, zq99]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.zq4b t ht) (Fin.ext (by simp))
  have h2 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq2x t ht k)
        ⟨zq3 P.M + zq4 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zql t ht k 0 P.zqa5 := by
    funext i; simp only [Function.comp_apply, zq99]
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact congrArg (base ∘ P.zql t ht k 0 P.zqa5) (Fin.ext (by dsimp only; omega))
  rw [zqf8, h0, h1, h2]; simp only
  rcases zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t ht) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.zqb pc <;> rfl

lemma zq7e (base : Fin P.zqg → Bool)
    (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    zq22 P.M k (j == 0) (j + 1 == P.S) (base ∘ P.zq26 t ht k j hj) =
      let c0 := zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t (Nat.le_of_lt ht))
      let left := zq9 P.M.C
        (base ∘ P.zql t (Nat.le_of_lt ht) k (j - 1) (by omega))
      let cur := zq9 P.M.C (base ∘ P.zql t (Nat.le_of_lt ht) k j hj)
      let right := zq9 P.M.C
        (base ∘ P.zql t (Nat.le_of_lt ht) k
          (if j + 1 < P.S then j + 1 else j) (by split_ifs <;> omega))
      let next := zq9 P.M.C (base ∘ P.zql (t + 1) ht k j hj)
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match P.M.zqb pc with
        | .push k' f _ =>
          if k' = k then decide (next = if j == 0 then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if j + 1 == P.S then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := by
  have h0 : (fun i : Fin (zq3 P.M) ↦
      (base ∘ P.zq26 t ht k j hj) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.zq11 t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, zq6m]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq26 t ht k j hj) ⟨zq3 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zql t (Nat.le_of_lt ht) k (j - 1) (by omega) := by
    funext i; simp only [Function.comp_apply, zq6m]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.zql t _ k (j - 1) _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq26 t ht k j hj)
        ⟨zq3 P.M + zq4 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zql t (Nat.le_of_lt ht) k j hj := by
    funext i; simp only [Function.comp_apply, zq6m]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.zql t _ k j hj) (Fin.ext (by dsimp only; omega))
  have h3 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq26 t ht k j hj)
        ⟨zq3 P.M + 2 * zq4 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zql t (Nat.le_of_lt ht) k (if j + 1 < P.S then j + 1 else j)
        (by split_ifs <;> omega) := by
    funext i; simp only [Function.comp_apply, zq6m]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_pos (by omega)]
    exact congrArg (base ∘ P.zql t _ k _ _) (Fin.ext (by dsimp only; omega))
  have h4 : (fun i : Fin (zq4 P.M) ↦
      (base ∘ P.zq26 t ht k j hj)
        ⟨zq3 P.M + 3 * zq4 P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.zql (t + 1) ht k j hj := by
    funext i; simp only [Function.comp_apply, zq6m]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega)]
    exact congrArg (base ∘ P.zql (t + 1) ht k j hj) (Fin.ext (by simp))
  rw [zqfg, h0, h1, h2, h3, h4]; simp only
  rcases zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t (Nat.le_of_lt ht)) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.zqb pc <;> rfl

lemma zqaf {Q : ℕ} (f : ℕ → Option Bool)
    (hmono : ∀ r, r + 1 < Q → f r = none → f (r + 1) = none) :
    ∀ r < Q, ((List.range Q).filterMap f)[r]? = f r := by
  have hall_none : ∀ a b, a ≤ b → b < Q → f a = none → f b = none := by
    intro a b hab hb ha
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => exact ha
    | succ d ih => exact hmono (a + d) (by omega) (ih (by omega))
  have hflt_len : ∀ m, (∀ i < m, (f i).isSome = true) →
      ((List.range m).filterMap f).length = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m' ihm =>
      intro hm'
      rw [List.range_succ, List.filterMap_append]
      have hs' := hm' m' (Nat.lt_succ_self m')
      rcases hfm' : f m' with _ | bm'
      · rw [hfm'] at hs'; cases hs'
      · simp [hfm', ihm (fun i hi ↦ hm' i (by omega))]
  have hflt_prefix : ∀ m ≤ Q, (∀ i < m, (f i).isSome = true) →
      ∀ r < m, ((List.range m).filterMap f)[r]? = f r := by
    intro m _ hall; induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr; rw [List.range_succ, List.filterMap_append]
      rcases hfm : f m with _ | bm
      · have hs := hall m (Nat.lt_succ_self m); rw [hfm] at hs; cases hs
      · have hlen_m := hflt_len m (fun i hi ↦ hall i (by omega))
        simp only [List.filterMap_cons_some hfm, List.filterMap_nil]
        by_cases hrm : r < m
        · rw [List.getElem?_append_left (by omega)]
          exact ih (by omega) (fun i hi ↦ hall i (by omega)) r hrm
        · obtain rfl : r = m := by omega
          rw [List.getElem?_append_right (by omega), hlen_m, Nat.sub_self, hfm]; rfl
  by_cases hall : ∀ i < Q, (f i).isSome = true
  · exact hflt_prefix Q le_rfl hall
  · push Not at hall
    let p : ℕ → Prop := fun i ↦ i < Q ∧ f i = none
    have hex : ∃ i, p i := by
      rcases hall with ⟨i, hi, hns⟩
      rcases hfi : f i with _ | b
      · exact ⟨i, hi, hfi⟩
      · rw [hfi] at hns; exact (hns rfl).elim
    classical
    let m := Nat.find hex
    have hm_spec : m < Q ∧ f m = none := Nat.find_spec hex
    have hm_min : ∀ i < m, (f i).isSome = true := fun i hi ↦ by
      rcases hfi : f i with _ | _
      · exact (Nat.find_min hex hi ⟨lt_trans hi hm_spec.1, hfi⟩).elim
      · rfl
    have hpost_nil : ((List.range Q).drop m).filterMap f = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      have hlt : x < Q := List.mem_range.mp (List.mem_of_mem_drop hx)
      by_cases hxm : m ≤ x
      · exact hall_none m x hxm hlt hm_spec.2
      · exfalso
        have hdrop : List.drop m (List.range Q) = (List.range (Q - m)).map (m + ·) := by
          have hsplit : List.range Q = List.range m ++ (List.range (Q - m)).map (m + ·) := by
            have h1 : m + (Q - m) = Q := by omega
            conv_lhs => rw [← h1]
            clear h1
            induction (Q - m) with
            | zero => simp
            | succ d ih =>
              rw [Nat.add_succ, List.range_succ, ih, List.range_succ,
                List.map_append, List.map_singleton, List.append_assoc]
          rw [hsplit, List.drop_left' (List.length_range (n := m))]
        rw [hdrop] at hx
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; omega
    have hw_split : (List.range Q).filterMap f = (List.range m).filterMap f := by
      rw [← List.take_append_drop m (List.range Q), List.filterMap_append, hpost_nil,
        List.append_nil, List.take_range, min_eq_left (by omega)]
    intro r hr; rw [hw_split]
    by_cases hrm : r < m
    · exact hflt_prefix m (by omega) hm_min r hrm
    · rw [hall_none m r (by omega) hr hm_spec.2]
      exact List.getElem?_eq_none ((List.length_filterMap_le _ _).trans (by simp; omega))

lemma zqek (base : Fin P.zqg → Bool)
    (t : ℕ) (ht0 : t < P.T)
    (h_step : ∀ g ∈ P.zq3w t ht0, g.2.1 (base ∘ g.2.2) = true)
    (cfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (hlen_t : ∀ k : Fin P.M.nK, (cfg.2.2 k).length < P.S)
    (hctrl_t : zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t (Nat.le_of_lt ht0)) =
      (cfg.1, some cfg.2.1))
    (hcell_t : ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      zq9 P.M.C (base ∘ P.zql t (Nat.le_of_lt ht0) k j hj) =
        (cfg.2.2 k)[j]?) :
    let cfg' := zqr P.M.zqb cfg
    zqp P.M.nPC P.M.nσ (base ∘ P.zq11 (t + 1) ht0) = (cfg'.1, some cfg'.2.1) ∧
    ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      zq9 P.M.C (base ∘ P.zql (t + 1) ht0 k j hj) = (cfg'.2.2 k)[j]? := by
  let hs_t := zq9 P.M.C (base ∘ P.zq4b t (Nat.le_of_lt ht0))
  have hctrl_sat : zq4s P.M (base ∘ P.zq3c t ht0) = true :=
    h_step ⟨2 * zq3 P.M + zq4 P.M, zq4s P.M, P.zq3c t ht0⟩
      (by simp [zq4r])
  rw [P.zq7d base t ht0, hctrl_t] at hctrl_sat
  dsimp only at hctrl_sat
  have hctrl_eq : zq25 P.M.zqb cfg.1 cfg.2.1 hs_t =
      zq25 P.M.zqb cfg.1 cfg.2.1 (zq5l P.M.zqb cfg.1 cfg.2.2) := by
    rcases hcfg1 : cfg.1 with _ | pc
    · rfl
    · have hhead_pc : ∀ k : Fin P.M.nK,
          (match P.M.zqb pc with
           | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs_t = (cfg.2.2 k)[0]?) else true
           | _ => true) = true := fun k ↦ by
        have hhd := h_step
          ⟨zq3 P.M + 2 * zq4 P.M, zq2o P.M k,
            P.zq2x t (Nat.le_of_lt ht0) k⟩
          (by simp only [zq4r, List.cons_append, List.mem_cons, List.mem_append,
                List.mem_map, List.mem_finRange, true_and]; exact Or.inr (Or.inl ⟨k, rfl⟩))
        dsimp only at hhd
        rw [P.zq78 base t (Nat.le_of_lt ht0) k,
          hctrl_t, hcfg1, hcell_t k 0 P.zqa5] at hhd
        exact hhd
      rw [zqcd, zqcd, zqcf]; dsimp only
      rcases hprog : P.M.zqb pc with
        ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rfl
      · have hhd := hhead_pc k; rw [hprog] at hhd; dsimp only at hhd ⊢
        rw [if_pos rfl] at hhd; rw [of_decide_eq_true hhd, List.head?_eq_getElem?]
      · have hhd := hhead_pc k; rw [hprog] at hhd; dsimp only at hhd ⊢
        rw [if_pos rfl] at hhd; rw [of_decide_eq_true hhd, List.head?_eq_getElem?]
      · rfl
      · rfl
      · rfl
      · rfl
  refine ⟨?_, fun k j hj ↦ ?_⟩
  · rcases hc1 : zqp P.M.nPC P.M.nσ (base ∘ P.zq11 (t + 1) ht0) with ⟨opc1, _ | v1⟩
    · rw [hc1] at hctrl_sat; cases hctrl_sat
    · rw [hc1] at hctrl_sat; dsimp only at hctrl_sat
      rcases of_decide_eq_true hctrl_sat with ⟨hopc1, hv1⟩
      rw [hctrl_eq] at hopc1 hv1
      rw [zqa7, hopc1, hv1]
  · have hcs := h_step
      ⟨zq3 P.M + 4 * zq4 P.M, zq22 P.M k (j == 0) (j + 1 == P.S),
        P.zq26 t ht0 k j hj⟩
      (by simp only [zq4r, List.cons_append, List.mem_cons, List.mem_append,
            List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact Or.inr (Or.inr ⟨k, ⟨j, hj⟩, rfl⟩))
    dsimp only at hcs
    rw [P.zq7e base t ht0 k j hj, hctrl_t] at hcs
    dsimp only at hcs
    rw [zqa7]; dsimp only
    rw [zqai P.M.zqb k cfg.1 cfg.2.1 (cfg.2.2 k) (hlen_t k) j hj]
    rcases hcfg1 : cfg.1 with _ | pc
    · rw [hcfg1] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
    · rw [hcfg1] at hcs; dsimp only at hcs ⊢
      rcases hprog : P.M.zqb pc with
        ⟨k', f, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rw [hprog] at hcs; dsimp only at hcs ⊢
        by_cases hk' : k' = k
        · rw [if_pos hk'] at hcs ⊢
          have hnx := of_decide_eq_true hcs
          by_cases hj0 : j = 0
          · simpa [hj0] using hnx
          · have hnx' : zq9 P.M.C (base ∘ P.zql (t + 1) ht0 k j hj) =
                zq9 P.M.C
                  (base ∘ P.zql t (Nat.le_of_lt ht0) k (j - 1) (by omega)) := by
              simpa [hj0] using hnx
            simpa [hj0] using hnx'.trans (hcell_t k (j - 1) (by omega))
        · rw [if_neg hk'] at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢
        by_cases hk' : k' = k
        · rw [if_pos hk'] at hcs ⊢
          have hnx := of_decide_eq_true hcs
          by_cases hjS : j + 1 = P.S
          · simpa [hjS] using hnx
          · have hjlt : j + 1 < P.S := by omega
            have hnx' : zq9 P.M.C (base ∘ P.zql (t + 1) ht0 k j hj) =
                zq9 P.M.C (base ∘ P.zql t (Nat.le_of_lt ht0) k
                  (if j + 1 < P.S then j + 1 else j) (by rw [if_pos hjlt]; exact hjlt)) := by
              simpa [hjS] using hnx
            simpa [hjS] using hnx'.trans ((hcell_t k (if j + 1 < P.S then j + 1 else j)
              (by rw [if_pos hjlt]; exact hjlt)).trans (by simp [hjlt]))
        · rw [if_neg hk'] at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)

lemma zqdi (base : Fin P.zqg → Bool)
    (hg_mem : ∀ g ∈ P.zq4h, g.2.1 (base ∘ g.2.2) = true) :
    ∃ w : List Bool, w.length ≤ P.Q ∧
      let initCfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
        (some P.M.zq96, P.M.zqaw,
          fun k ↦ if k = P.M.eK tm.k₀ then P.zqz ++ w.map P.inR else [])
      let res := (zqr P.M.zqb)^[P.T] initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
        P.zq1 sym = true := by
  have h_initCtrl : zq3r P.M (base ∘ P.zq11 0 (Nat.zero_le _)) = true :=
    hg_mem ⟨zq3 P.M, zq3r P.M, P.zq11 0 (Nat.zero_le _)⟩
      (by simp [zq3l])
  have h_initCell : ∀ (k : Fin P.M.nK) (j : Fin P.S),
      (P.zq1p k j.1 j.2).2.1 (base ∘ (P.zq1p k j.1 j.2).2.2) = true :=
    fun k j ↦ hg_mem _ (by
      simp only [zq3l, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, j, rfl⟩))))
  have h_wblank : ∀ (r : ℕ) (hr : r + 1 < P.Q),
      (P.zq4c r hr).2.1 (base ∘ (P.zq4c r hr).2.2) = true :=
    fun r hr ↦ hg_mem _ (by
      have hrm : (⟨r, by omega⟩ : Fin (P.Q - 1)) ∈ List.finRange (P.Q - 1) := List.mem_finRange _
      simp only [zq3l, List.mem_append, List.mem_pmap]
      exact Or.inl (Or.inl (Or.inr ⟨⟨r, by omega⟩, hrm, rfl⟩)))
  have h_step : ∀ (t : Fin P.T) (g : zq56 P.zqg), g ∈ P.zq3w t.1 t.2 →
      g.2.1 (base ∘ g.2.2) = true := fun t g hg ↦
    hg_mem _ (by
      simp only [zq3l, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨t, hg⟩))
  have h_acc : zq3y P.M P.zq1
      (base ∘ zq27 (P.zq11 P.T le_rfl)
        (P.zql P.T le_rfl (P.M.eK tm.k₁) 0 P.zqa5)) = true :=
    hg_mem ⟨zq3 P.M + zq4 P.M, zq3y P.M P.zq1,
      zq27 (P.zq11 P.T le_rfl) (P.zql P.T le_rfl (P.M.eK tm.k₁) 0 P.zqa5)⟩
      (by simp [zq3l])
  let witOpt (r : ℕ) : Option Bool :=
    if hr : r < P.Q then
      match zq9 P.M.C
          (base ∘ P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + r)
            (by have := P.hS; omega)) with
      | none => none
      | some c => some (decide (c = P.inR true))
    else none
  let w : List Bool := (List.range P.Q).filterMap witOpt
  have hw_len : w.length ≤ P.Q := (List.length_filterMap_le _ _).trans (by simp)
  have hwit_mono : ∀ r, r + 1 < P.Q → witOpt r = none → witOpt (r + 1) = none := by
    intro r hr h0
    have hwb := h_wblank r hr
    rw [zq7x] at hwb; dsimp only at hwb
    rw [P.zq60] at hwb
    dsimp only [witOpt] at h0 ⊢
    rw [dif_pos (by omega : r < P.Q)] at h0
    rw [dif_pos hr]
    rcases hcell0 : zq9 P.M.C
        (base ∘ P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + r)
          (by have := P.hS; omega)) with _ | _
    · rw [hcell0] at hwb
      rw [of_decide_eq_true hwb]
    · rw [hcell0] at h0; cases h0
  have hwit_cell : ∀ (r : ℕ) (hr : r < P.Q) (hj : P.zqz.length + r < P.S),
      (w.map P.inR)[r]? =
        zq9 P.M.C (base ∘ P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀)
          (P.zqz.length + r) hj) := by
    intro r hr hj
    rw [List.getElem?_map, zqaf witOpt hwit_mono r hr]
    have hwc := h_initCell (P.M.eK tm.k₀) ⟨P.zqz.length + r, hj⟩
    rw [zq4e] at hwc; dsimp only at hwc
    rw [if_pos rfl, dif_neg (by omega), if_pos (by omega)] at hwc
    dsimp only at hwc; rw [zq9n] at hwc
    dsimp only [witOpt]; rw [dif_pos hr]
    rcases hcell : zq9 P.M.C
        (base ∘ P.zql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.zqz.length + r) hj) with _ | c
    · rfl
    · rw [hcell] at hwc
      rcases of_decide_eq_true hwc with rfl | rfl
      · simp [P.zqe0.ne Bool.false_ne_true]
      · simp
  let initCfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
    (some P.M.zq96, P.M.zqaw,
      fun k ↦ if k = P.M.eK tm.k₀ then P.zqz ++ w.map P.inR else [])
  have hsim : ∀ (t : ℕ) (ht : t ≤ P.T),
      let cfg := (zqr P.M.zqb)^[t] initCfg
      zqp P.M.nPC P.M.nσ (base ∘ P.zq11 t ht) = (cfg.1, some cfg.2.1) ∧
      ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
        zq9 P.M.C (base ∘ P.zql t ht k j hj) = (cfg.2.2 k)[j]? := by
    intro t; induction t with
    | zero =>
      intro ht0
      rw [zqat] at h_initCtrl
      refine ⟨of_decide_eq_true h_initCtrl, fun k j hj ↦ ?_⟩
      have hic := h_initCell k ⟨j, hj⟩
      rw [zq4e] at hic; dsimp only [initCfg, Function.iterate_zero_apply] at hic ⊢
      by_cases hk : k = P.M.eK tm.k₀
      · subst hk
        rw [if_pos rfl] at hic ⊢
        by_cases h1 : j < P.zqz.length
        · rw [dif_pos h1] at hic; dsimp only at hic; rw [zq54] at hic
          rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
          exact of_decide_eq_true hic
        · rw [dif_neg h1] at hic
          by_cases h2 : j < P.zqz.length + P.Q
          · rw [List.getElem?_append_right (by omega)]
            have hr : j - P.zqz.length < P.Q := by omega
            have hjeq : P.zqz.length + (j - P.zqz.length) = j := by omega
            have hw' := hwit_cell (j - P.zqz.length) hr (by omega)
            have hwires : P.zql 0 (Nat.zero_le P.T) (P.M.eK tm.k₀)
                (P.zqz.length + (j - P.zqz.length)) (by omega) =
                P.zql 0 ht0 (P.M.eK tm.k₀) j hj := by
              funext i; exact Fin.ext (by simp [zqgy, hjeq])
            rw [hwires] at hw'
            exact hw'.symm
          · rw [if_neg h2] at hic; dsimp only at hic; rw [zq54] at hic
            rw [List.getElem?_eq_none (by simp; omega)]
            exact of_decide_eq_true hic
      · rw [if_neg hk] at hic ⊢; dsimp only at hic; rw [zq54] at hic
        simp only [List.getElem?_nil]
        exact of_decide_eq_true hic
    | succ t ih =>
      intro ht
      obtain ⟨hctrl_t, hcell_t⟩ := ih (Nat.le_of_lt ht)
      have hlen_t : ∀ k : Fin P.M.nK, (((zqr P.M.zqb)^[t] initCfg).2.2 k).length < P.S :=
        fun k ↦ by
          have h1 := zq8g P.M.zqb initCfg t k
          have h0 : (initCfg.2.2 k).length ≤ P.zqz.length + P.Q := by
            dsimp only [initCfg]; split_ifs <;> simp; omega
          have := P.hS; omega
      simpa only [Function.iterate_succ_apply'] using
        P.zqek base t ht (h_step ⟨t, ht⟩)
          ((zqr P.M.zqb)^[t] initCfg) hlen_t hctrl_t hcell_t
  obtain ⟨hctrl_T, hcell_T⟩ := hsim P.T le_rfl
  refine ⟨w, hw_len, ?_⟩
  rw [P.zq7b, hctrl_T, hcell_T (P.M.eK tm.k₁) 0 P.zqa5] at h_acc
  dsimp only at h_acc ⊢
  rcases hres1 : ((zqr P.M.zqb)^[P.T] initCfg).1 with _ | _
  · rw [hres1] at h_acc
    rcases hhd : (((zqr P.M.zqb)^[P.T] initCfg).2.2 (P.M.eK tm.k₁))[0]? with _ | sym
    · rw [hhd] at h_acc; cases h_acc
    · rw [hhd] at h_acc
      exact ⟨rfl, sym, by rwa [List.head?_eq_getElem?], h_acc⟩
  · rw [hres1] at h_acc; cases h_acc

def zq4z
    (cfgAt : ℕ → zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : ℕ) : Bool :=
  let t := u / P.zqq
  let r := u % P.zqq
  let cfg := cfgAt t
  if hr1 : r < zq3 P.M then
    zq53 P.M.nPC P.M.nσ cfg.1 cfg.2.1 ⟨r, hr1⟩
  else if hr2 : r < zq3 P.M + zq4 P.M then
    zq35 P.M.C (zq5l P.M.zqb cfg.1 cfg.2.2)
      ⟨r - zq3 P.M, by rw [zqdy] at hr2; omega⟩
  else
    let rem := r - (zq3 P.M + zq4 P.M)
    let kj := rem / zq4 P.M
    let b := rem % zq4 P.M
    let k := kj / P.S
    let j := kj % P.S
    if hk : k < P.M.nK then
      zq35 P.M.C ((cfg.2.2 ⟨k, hk⟩)[j]?) ⟨b, Nat.mod_lt _ (zqcq _)⟩
    else false

def zq8o
    (cfgAt : ℕ → zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : Fin P.zqg) : Bool :=
  P.zq4z cfgAt u.1

lemma zqc8 : 0 < P.zqq := by
  have := zqcq (P.M.C + 1)
  rw [zq8t, zqdy]
  omega

lemma zq3o
    (cfgAt : ℕ → zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.zq8o cfgAt ∘ P.zq11 t ht =
      zq53 P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1 := by
  funext i
  have hi_rs : i.1 < P.zqq := by have := i.2; rw [zq8t]; omega
  change P.zq4z cfgAt (t * P.zqq + i.1) = _
  dsimp only [zq4z]
  have hdiv : (t * P.zqq + i.1) / P.zqq = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.zqc8, Nat.div_eq_of_lt hi_rs, Nat.add_zero]
  have hmod : (t * P.zqq + i.1) % P.zqq = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, i.2, ↓reduceDIte]

lemma zq9l
    (cfgAt : ℕ → zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.zq8o cfgAt ∘ P.zq4b t ht =
      zq35 P.M.C (zq5l P.M.zqb (cfgAt t).1 (cfgAt t).2.2) := by
  funext i
  have hi_rs : zq3 P.M + i.1 < P.zqq := by have := i.2; rw [zq8t]; omega
  change P.zq4z cfgAt (t * P.zqq + zq3 P.M + i.1) = _
  dsimp only [zq4z]
  have hdiv : (t * P.zqq + zq3 P.M + i.1) / P.zqq = t := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div P.zqc8, Nat.div_eq_of_lt hi_rs,
      Nat.add_zero]
  have hmod : (t * P.zqq + zq3 P.M + i.1) % P.zqq = zq3 P.M + i.1 := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, show ¬ (zq3 P.M + i.1 < zq3 P.M) by omega,
    Nat.add_lt_add_left i.2 (zq3 P.M), ↓reduceDIte]
  exact congrArg (zq35 P.M.C _) (Fin.ext (by simp))

lemma zq1a
    (cfgAt : ℕ → zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.zq8o cfgAt ∘ P.zql t ht k j hj =
      zq35 P.M.C (((cfgAt t).2.2 k)[j]?) := by
  funext i
  have hkj : k.1 * P.S + j < P.M.nK * P.S := by
    calc k.1 * P.S + j < k.1 * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k.1 + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ k.2
  have hkjb : (k.1 * P.S + j) * zq4 P.M + i.1 < P.M.nK * P.S * zq4 P.M := by
    calc (k.1 * P.S + j) * zq4 P.M + i.1
        < (k.1 * P.S + j) * zq4 P.M + zq4 P.M := Nat.add_lt_add_left i.2 _
      _ = (k.1 * P.S + j + 1) * zq4 P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * zq4 P.M := Nat.mul_le_mul_right _ hkj
  let off := zq3 P.M + zq4 P.M + ((k.1 * P.S + j) * zq4 P.M + i.1)
  have hoff_rs : off < P.zqq := by dsimp only [off]; rw [zq8t]; omega
  change P.zq4z cfgAt
    (t * P.zqq + zq3 P.M + zq4 P.M + (k.1 * P.S + j) * zq4 P.M + i.1) = _
  have hval : t * P.zqq + zq3 P.M + zq4 P.M +
      (k.1 * P.S + j) * zq4 P.M + i.1 = t * P.zqq + off := by dsimp only [off]; omega
  rw [hval]
  dsimp only [zq4z]
  have hdiv : (t * P.zqq + off) / P.zqq = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.zqc8, Nat.div_eq_of_lt hoff_rs, Nat.add_zero]
  have hmod : (t * P.zqq + off) % P.zqq = off := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_rs]
  have hrem : off - (zq3 P.M + zq4 P.M) = (k.1 * P.S + j) * zq4 P.M + i.1 := by
    dsimp only [off]; omega
  have hbSym_pos : 0 < zq4 P.M := zqcq _
  have hdiv1 : ((k.1 * P.S + j) * zq4 P.M + i.1) / zq4 P.M = k.1 * P.S + j := by
    rw [Nat.mul_comm _ (zq4 P.M), Nat.mul_add_div hbSym_pos, Nat.div_eq_of_lt i.2,
      Nat.add_zero]
  have hmod1 : ((k.1 * P.S + j) * zq4 P.M + i.1) % zq4 P.M = i.1 := by
    rw [Nat.mul_comm _ (zq4 P.M), Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  have hdiv2 : (k.1 * P.S + j) / P.S = k.1 := by
    rw [Nat.mul_comm k.1 P.S, Nat.mul_add_div P.zqa5, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod2 : (k.1 * P.S + j) % P.S = j := by
    rw [Nat.mul_comm k.1 P.S, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hk_eq : (⟨k.1, k.2⟩ : Fin P.M.nK) = k := Fin.ext rfl
  simp only [hdiv, hmod, show ¬ (off < zq3 P.M) by dsimp only [off]; omega,
    show ¬ (off < zq3 P.M + zq4 P.M) by dsimp only [off]; omega, ↓reduceDIte,
    hrem, hdiv1, hmod1, hdiv2, hmod2, k.2, hk_eq]

lemma zqde (w : List Bool) (hw_len : w.length ≤ P.Q)
    (t : Fin P.T) (g : zq56 P.zqg) (hg : g ∈ P.zq3w t.1 t.2) :
    let initCfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
      (some P.M.zq96, P.M.zqaw,
        fun k ↦ if k = P.M.eK tm.k₀ then P.zqz ++ w.map P.inR else [])
    let cfgAt := fun s ↦ (zqr P.M.zqb)^[s] initCfg
    g.2.1 (P.zq8o cfgAt ∘ g.2.2) = true := by
  intro initCfg cfgAt
  simp only [zq4r, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, List.mem_flatMap] at hg
  rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
  · dsimp only
    rw [P.zq7d, P.zq3o, P.zq9l,
      P.zq3o, zq2f, zqk,
      zq2f]
    have hstep : cfgAt (t.1 + 1) = zqr P.M.zqb (cfgAt t.1) :=
      Function.iterate_succ_apply' _ t.1 initCfg
    rw [hstep, zqa7]; simp
  · dsimp only
    rw [P.zq78, P.zq3o, P.zq9l,
      P.zq1a, zq2f, zqk,
      zqk, zqcf]
    rcases hpc : (cfgAt t.1).1 with _ | pc
    · rfl
    · dsimp only
      rcases P.M.zqb pc with ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rfl
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · rfl
      · rfl
      · rfl
      · rfl
  · dsimp only
    rw [P.zq7e, P.zq3o, P.zq1a,
      P.zq1a, P.zq1a, P.zq1a,
      zq2f, zqk,
      zqk, zqk,
      zqk]
    have hlen_t : ((cfgAt t.1).2.2 k).length < P.S := by
      dsimp only [cfgAt]
      have h1 := zq8g P.M.zqb initCfg t.1 k
      have h0 : (initCfg.2.2 k).length ≤ P.zqz.length + P.Q := by
        dsimp only [initCfg]; split_ifs <;> simp; omega
      have := P.hS; have := t.2; omega
    have hstep : (cfgAt (t.1 + 1)).2.2 k =
        zq2e P.M.zqb k (cfgAt t.1).1 (cfgAt t.1).2.1 ((cfgAt t.1).2.2 k) := by
      dsimp only [cfgAt]
      rw [Function.iterate_succ_apply', zqa7]
    rw [hstep, zqai P.M.zqb k (cfgAt t.1).1 (cfgAt t.1).2.1
      ((cfgAt t.1).2.2 k) hlen_t j.1 j.2]
    rcases hpc : (cfgAt t.1).1 with _ | pc
    · simp
    · dsimp only
      rcases P.M.zqb pc with ⟨k', _, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · by_cases hk' : k' = k <;> by_cases hj0 : j.1 = 0 <;> simp [hk', hj0]
      · simp
      · by_cases hk' : k' = k
        · by_cases hjS : j.1 + 1 = P.S
          · simp [hk', hjS]
          · have hjlt : j.1 + 1 < P.S := by omega
            simp [hk', hjS, hjlt]
        · simp [hk']
      · simp
      · simp
      · simp
      · simp

theorem zqa0 :
    P.zq7o.IsSatisfiable ↔
      ∃ w : List Bool, w.length ≤ P.Q ∧
        let initCfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
          (some P.M.zq96, P.M.zqaw,
            fun k ↦ if k = P.M.eK tm.k₀ then P.zqz ++ w.map P.inR else [])
        let res := (zqr P.M.zqb)^[P.T] initCfg
        res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
          P.zq1 sym = true := by
  rw [zqbd, zqaa]
  refine ⟨fun ⟨base, hbase⟩ ↦ P.zqdi base hbase, ?_⟩
  rintro ⟨w, hw_len, hpc_T, sym, hhead_T, hacc_sym⟩
  let initCfg : zq3p (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
    (some P.M.zq96, P.M.zqaw,
      fun k ↦ if k = P.M.eK tm.k₀ then P.zqz ++ w.map P.inR else [])
  let cfgAt (t : ℕ) := (zqr P.M.zqb)^[t] initCfg
  refine ⟨P.zq8o cfgAt, fun g hg ↦ ?_⟩
  simp only [zq3l, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · dsimp only; rw [zqat]
    rw [P.zq3o cfgAt 0 (Nat.zero_le _), zq2f]
    simp [cfgAt, initCfg]
  · rw [zq4e]; dsimp only
    by_cases hk : k = P.M.eK tm.k₀
    · rw [if_pos hk]
      have hstk0 : (cfgAt 0).2.2 k = P.zqz ++ w.map P.inR := by simp [cfgAt, initCfg, hk]
      by_cases hj_in : j.1 < P.zqz.length
      · rw [dif_pos hj_in]; dsimp only; rw [zq54]
        rw [P.zq1a cfgAt 0 (Nat.zero_le _) k j.1 j.2,
          zqk, hstk0,
          List.getElem?_append_left hj_in, List.getElem?_eq_getElem hj_in]
        simp
      · rw [dif_neg hj_in]
        by_cases hj_w : j.1 < P.zqz.length + P.Q
        · rw [if_pos hj_w]; dsimp only; rw [zq9n]
          rw [P.zq1a cfgAt 0 (Nat.zero_le _) k j.1 j.2,
            zqk, hstk0,
            List.getElem?_append_right (by omega), List.getElem?_map]
          rcases w[j.1 - P.zqz.length]? with _ | (_ | _) <;> simp
        · rw [if_neg hj_w]; dsimp only; rw [zq54]
          rw [P.zq1a cfgAt 0 (Nat.zero_le _) k j.1 j.2,
            zqk, hstk0, List.getElem?_eq_none (by simp; omega)]
          simp
    · rw [if_neg hk]; dsimp only; rw [zq54]
      rw [P.zq1a cfgAt 0 (Nat.zero_le _) k j.1 j.2,
        zqk]
      simp [cfgAt, initCfg, hk]
  · rw [zq7x]; dsimp only
    rw [P.zq60, P.zq1a,
      P.zq1a, zqk,
      zqk]
    have hstk0 : (cfgAt 0).2.2 (P.M.eK tm.k₀) = P.zqz ++ w.map P.inR := by
      simp [cfgAt, initCfg]
    rw [hstk0]
    rcases hprev : (P.zqz ++ w.map P.inR)[P.zqz.length + r.1]? with _ | _
    · have hlen_le := List.getElem?_eq_none_iff.mp hprev
      have hnext : (P.zqz ++ w.map P.inR)[P.zqz.length + (r.1 + 1)]? = none :=
        List.getElem?_eq_none (by omega)
      rw [hnext]; rfl
    · rfl
  · exact P.zqde w hw_len t g hg
  · dsimp only
    rw [P.zq7b, P.zq3o, P.zq1a,
      zq2f, zqk]
    rw [List.head?_eq_getElem?] at hhead_T
    dsimp only [cfgAt]
    rw [hpc_T, hhead_T]; exact hacc_sym

end zqc

end Computability

end

end PLM50

section PLM51

section

namespace Computability

open Turing

lemma zq3f {α β : Type*} (L₁ L₂ : List α) (k : ℕ)
    (f : α × ℕ → List β) :
    ((L₁ ++ L₂).zipIdx k).flatMap f =
      (L₁.zipIdx k).flatMap f ++ (L₂.zipIdx (k + L₁.length)).flatMap f := by
  rw [List.zipIdx_append, List.flatMap_append]

lemma zqfc {α : Type*} (g : ℕ → α) (m s k : ℕ) :
    (((List.range m).map (fun i ↦ g (s + i))).zipIdx k) =
      (List.range m).map (fun i ↦ (g (s + i), k + i)) := by
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp

lemma zq91 {α β : Type*} {n : ℕ} (f : (i : ℕ) → i < n → α)
    (hmem : ∀ i ∈ List.range n, i < n) (k : ℕ) (F : α × ℕ → List β)
    (G : ℕ → List β) (hFG : ∀ (i : ℕ) (hi : i < n), F (f i hi, k + i) = G i) :
    (((List.range n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  cases n with
  | zero => rfl
  | succ m =>
    let fTot (i : ℕ) : α :=
      if hi : i < m + 1 then f i hi else f 0 (Nat.zero_lt_succ m)
    have hpmap : (List.range (m + 1)).pmap f hmem =
        (List.range (m + 1)).map (fun i ↦ fTot (0 + i)) := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      have hi : i < m + 1 := by simpa using h1
      simp only [List.getElem_pmap, List.getElem_map, List.getElem_range, Nat.zero_add,
        fTot, dif_pos hi]
    rw [hpmap, zqfc fTot (m + 1) 0 k, List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi' : i < m + 1 := List.mem_range.mp hi
    simp only [Nat.zero_add, fTot, dif_pos hi']
    exact hFG i hi'

lemma zq4p {α β : Type*} {n : ℕ} (f : Fin n → α)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩, k + i) = G i) :
    (((List.finRange n).map f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).map f =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩) (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact zq91 (fun i hi ↦ f ⟨i, hi⟩) _ k F G hFG

lemma zqbf {α β : Type*} {n : ℕ} {P : Fin n → Prop}
    (f : (r : Fin n) → P r → α) (hmem : ∀ r ∈ List.finRange n, P r)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)), k + i) =
      G i) :
    (((List.finRange n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).pmap f hmem =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)))
        (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact zq91 _ _ k F G hFG

lemma zq4k {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F =
      (List.finRange n).flatMap fun t ↦ ((f t).zipIdx (k + t.1 * c)).flatMap F := by
  have hgen : ∀ (L : List (Fin n)) (k₀ : ℕ),
      ((L.flatMap f).zipIdx k₀).flatMap F =
        (L.zipIdx 0).flatMap fun p ↦ ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro k₀
      rw [List.flatMap_cons, zq3f, hlen x, ih (k₀ + c),
        List.zipIdx_cons, List.flatMap_cons, Nat.zero_mul, Nat.add_zero]
      congr 1
      have hshift : ∀ (xs' : List (Fin n)) (m : ℕ),
          ((xs'.zipIdx (m + 1)).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F) =
          ((xs'.zipIdx m).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + c + p.2 * c)).flatMap F) := by
        intro xs'; induction xs' with
        | nil => intro _; rfl
        | cons _ ys ihy =>
          intro m
          simp only [List.zipIdx_cons, List.flatMap_cons, ihy (m + 1)]
          have : k₀ + (m + 1) * c = k₀ + c + m * c := by rw [Nat.add_one_mul]; omega
          rw [this]
      exact (hshift xs 0).symm
  rw [hgen (List.finRange n) k]
  have hfin : (List.finRange n).zipIdx 0 = (List.finRange n).map fun t ↦ (t, t.1) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [hfin, List.flatMap_map]

lemma zqa1 {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hG : ∀ (t : ℕ) (ht : t < n), ((f ⟨t, ht⟩).zipIdx (k + t * c)).flatMap F = G t) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  rw [zq4k f hlen k F, List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun t h1 _ ↦ by
    have ht : t < n := by simpa using h1
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact hG t ht

lemma zq3q {α β : Type*} (L : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ L, (f a).length = c) : (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
      ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul]
    omega

def zq17 {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) : zqc tm where
  M := M
  inR := inR
  zqe0 := hinR
  zq1 := zq1
  zqz := (ea x).map inL
  Q := q.eval (ea x).length
  T := M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length)
  S := (ea x).length + q.eval (ea x).length +
    M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
  hS := by simp only [List.length_map]; exact le_rfl

@[simp] lemma zq5t {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).M = M := rfl

@[simp] lemma zqh5 {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).inR = inR := rfl

@[simp] lemma zqf4 {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).zq1 = zq1 := rfl

@[simp] lemma zq86 {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).zqz = (ea x).map inL := rfl

@[simp] lemma zqhj {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).Q = q.eval (ea x).length := rfl

@[simp] lemma zqhi {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).T =
      M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) := rfl

@[simp] lemma zqhk {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (zq17 ea M inL inR hinR zq1 q pTime x).S =
      (ea x).length + q.eval (ea x).length +
        M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1 := rfl

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma zqfr [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) ea Prod.fst := zq2p ea eb

lemma zqg3 [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) eb Prod.snd := zq2n ea eb

lemma zqh [Finite αΓ] (b : β) :
    zq0 ea eb (fun _ ↦ b) := zq1z ea eb b

lemma zqw {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp zq33

lemma zq1y {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp zq1u

lemma psub' {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp zq31

lemma zqim {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp zq49

lemma zqio {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp zq38

lemma zqd0 {f g : α → List Bool} (hf : zq0 ea id f)
    (hg : zq0 ea id g) :
    zq0 ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp zq2q

noncomputable def zq1f {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    List (zq34 arity) :=
  (zqd R).1

lemma zqed {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    zq1f R = (zqd R).1 := rfl

lemma zq6o [Finite αΓ] {arity : ℕ} (R : (Fin arity → Bool) → Bool)
    (wires : Fin arity → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, zq0 ea zq2 (wires i))
    (ha : zq0 ea zq2 auxBase) :
    zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq14 (zq1f R) (fun i ↦ wires i x) (auxBase x)) :=
  zqa3 (zq1f R) wires auxBase hw ha

lemma zqbs [Finite αΓ] :
    ∀ {m : ℕ} (f : Fin m → α → List Bool),
      (∀ k, zq0 ea (id : List Bool → List Bool) (f k)) →
      zq0 ea (id : List Bool → List Bool)
        (fun x ↦ (List.finRange m).flatMap fun k ↦ f k x)
  | 0, _, _ => zqh []
  | _ + 1, f, hf =>
    (zqd0 (hf 0) (zqbs (fun k ↦ f k.succ) (fun k ↦ hf k.succ))).of_eq fun _ ↦ by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

def zqay {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    (r : ℕ) → r ≤ C → α → List Bool
  | 0, _, _ => []
  | r + 1, hr, x =>
    if pred ⟨r, hr⟩ x then branch ⟨r, hr⟩ x else zqay pred branch r (Nat.le_of_lt hr) x

lemma zqe1 {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    ∀ (r : ℕ) (hr : r ≤ C) (x : α) (c : Fin C),
      c.1 < r → (∀ c' : Fin C, pred c' x = decide (c = c')) →
      zqay pred branch r hr x = branch c x
  | 0, _, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | r + 1, hr, x, c, hc, hpred => by
    dsimp only [zqay]; rw [hpred ⟨r, hr⟩]
    by_cases hcr : c = ⟨r, hr⟩
    · subst hcr; simp
    · have hne : c.1 ≠ r := fun hv ↦ hcr (Fin.ext hv)
      rw [if_neg (by simp [hcr])]
      exact zqe1 pred branch r (Nat.le_of_lt hr) x c (by omega) hpred

lemma zqf3 [Finite αΓ] {C : ℕ} (pred : Fin C → α → Bool)
    (branch : Fin C → α → List Bool)
    (hpred : ∀ c, zq0 ea encodeBool (pred c))
    (hbr : ∀ c, zq0 ea (id : List Bool → List Bool) (branch c)) :
    ∀ (r : ℕ) (hr : r ≤ C),
      zq0 ea (id : List Bool → List Bool) (zqay pred branch r hr)
  | 0, _ => zqh []
  | r + 1, hr =>
    zq0.ite (hpred ⟨r, hr⟩) (hbr ⟨r, hr⟩)
      (zqf3 pred branch hpred hbr r (Nat.le_of_lt hr))

end LocalCombinators

section TableauPolyTime

lemma zqck {tm : FinTM2} (P : zqc tm) :
    P.zq4h.length =
      1 + P.M.nK * P.S + (P.Q - 1) + P.T * (1 + P.M.nK + P.M.nK * P.S) + 1 := by
  have hcell : ∀ k : Fin P.M.nK,
      ((List.finRange P.S).map fun j ↦ P.zq1p k j.1 j.2).length = P.S := by simp
  have hstep : ∀ t : Fin P.T, (P.zq3w t.1 t.2).length = 1 + P.M.nK + P.M.nK * P.S := by
    intro t
    rw [zqc.zq4r, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      zq3q _ _ P.S (fun _ _ ↦ by simp), List.length_finRange]
    omega
  rw [zqc.zq3l, List.length_append, List.length_append,
    List.length_append, List.length_append, List.length_singleton, List.length_singleton,
    zq3q _ _ P.S (fun k _ ↦ hcell k), List.length_finRange,
    List.length_pmap, List.length_finRange,
    zq3q _ _ (1 + P.M.nK + P.M.nK * P.S) (fun t _ ↦ hstep t),
    List.length_finRange]

noncomputable def zq37 {N₀ : ℕ} (B : ℕ) (p : zq56 N₀ × ℕ) : List Bool :=
  zq14 (zq1f p.1.2.1) (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)

variable {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) {tm : FinTM2}
  (M : zqj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
  (hinR : Function.Injective inR) (zq1 : Fin M.C → Bool)
  (q pTime : Polynomial ℕ)

abbrev vP (x : α) : zqc tm :=
  zq17 ea M inL inR hinR zq1 q pTime x

lemma zq8p :
    zq0 ea zq2 (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).Q) :=
  zq66 ea q

lemma zqa8 :
    zq0 ea zq2 (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).T) :=
  (zq1y (zqh M.maxDepth)
    (zq66 ea (pTime.comp (Polynomial.X + q)))).of_eq fun x ↦ by
      simp [vP, Polynomial.eval_comp]

lemma zq8q :
    zq0 ea zq2 (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).S) :=
  zqw (zqw (zqw (zq1b ea)
    (zq8p ea M inL inR hinR zq1 q pTime))
    (zqa8 ea M inL inR hinR zq1 q pTime)) (zqh 1)

lemma zq67 :
    zq0 ea zq2
      (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).zqq) :=
  (zqw (zqh (zq3 M + zq4 M))
    (zq1y (zq1y (zqh M.nK) (zq8q ea M inL inR hinR zq1 q pTime))
      (zqh (zq4 M)))).of_eq fun x ↦ by
        rw [zqc.zq8t]; simp [vP]

lemma zq5s :
    zq0 ea zq2
      (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).zqg) :=
  (zq1y (zqw (zqa8 ea M inL inR hinR zq1 q pTime) (zqh 1))
    (zq67 ea M inL inR hinR zq1 q pTime)).of_eq fun x ↦ by
      rw [zqc.zqfw]

lemma zqds {tm : FinTM2} (P : zqc tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : j < P.zqz.length) :
    P.zq1p k j hj =
      ⟨zq4 P.M, zq1h P.M (some (P.zqz[j]'hj1)),
        P.zql 0 (Nat.zero_le _) k j hj⟩ := by
  rw [zqc.zq4e]; dsimp only
  rw [if_pos hk, dif_pos hj1]

lemma zqdl {tm : FinTM2} (P : zqc tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.zqz.length)
    (hj2 : j < P.zqz.length + P.Q) :
    P.zq1p k j hj =
      ⟨zq4 P.M, zq41 P.M P.inR,
        P.zql 0 (Nat.zero_le _) k j hj⟩ := by
  rw [zqc.zq4e]; dsimp only
  rw [if_pos hk, dif_neg hj1, if_pos hj2]

lemma zqcj {tm : FinTM2} (P : zqc tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.zqz.length)
    (hj2 : ¬ j < P.zqz.length + P.Q) :
    P.zq1p k j hj =
      ⟨zq4 P.M, zq1h P.M none,
        P.zql 0 (Nat.zero_le _) k j hj⟩ := by
  rw [zqc.zq4e]; dsimp only
  rw [if_pos hk, dif_neg hj1, if_neg hj2]

lemma zqci {tm : FinTM2} (P : zqc tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) (hk : k ≠ P.M.eK tm.k₀) :
    P.zq1p k j hj =
      ⟨zq4 P.M, zq1h P.M none,
        P.zql 0 (Nat.zero_le _) k j hj⟩ := by
  rw [zqc.zq4e]; dsimp only
  rw [if_neg hk]

lemma zqfx :
    zq0 ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
          (vP ea M inL inR hinR zq1 q pTime x).zq1p k j.1 j.2).zipIdx 1).flatMap
        (zq37 (zq1c M inR zq1))) := by
  let B := zq1c M inR zq1
  have hn : zq0 ea zq2 (fun x ↦ (ea x).length) :=
    zq1b ea
  have hQ := zq8p ea M inL inR hinR zq1 q pTime
  have hS := zq8q ea M inL inR hinR zq1 q pTime
  have hN0 := zq5s ea M inL inR hinR zq1 q pTime
  refine (zqbs (m := M.nK)
    (fun k x ↦ (((List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
      (vP ea M inL inR hinR zq1 q pTime x).zq1p k j.1 j.2).zipIdx
      (1 + k.1 * (vP ea M inL inR hinR zq1 q pTime x).S)).flatMap (zq37 B))
    fun k ↦ ?_).of_eq fun x ↦
    (zq4k (n := M.nK)
      (c := (vP ea M inL inR hinR zq1 q pTime x).S)
      (fun k : Fin M.nK ↦ (List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR zq1 q pTime x).zq1p k j.1 j.2)
      (fun _ ↦ by rw [List.length_map, List.length_finRange]) 1 (zq37 B)).symm
  let eaJ := zq6 ea zq2
  have hx : zq0 eaJ ea Prod.fst := zqfr
  have hj : zq0 eaJ zq2 Prod.snd := zqg3
  let cellWire (p : α × ℕ) (i : Fin (zq4 M)) : ℕ :=
    (vP ea M inL inR hinR zq1 q pTime p.1).zq3e 0 k.1 p.2 i.1
  have hwCell (i : Fin (zq4 M)) :
      zq0 eaJ zq2 (fun p : α × ℕ ↦ cellWire p i) :=
    (zqw (zqh (zq3 M + zq4 M))
      (zqw (zq1y (zqw (zq1y (zqh k.1) (hx.comp hS)) hj)
        (zqh (zq4 M))) (zqh i.1))).of_eq fun ⟨x, j⟩ ↦ by
          dsimp only [cellWire]
          rw [zqc.zqa4]; simp [vP]; omega
  let auxSlot (p : α × ℕ) : ℕ :=
    (vP ea M inL inR hinR zq1 q pTime p.1).zqg +
      (1 + k.1 * (vP ea M inL inR hinR zq1 q pTime p.1).S + p.2) * B
  have haux : zq0 eaJ zq2 auxSlot :=
    zqw (hx.comp hN0)
      (zq1y (zqw (zqw (zqh 1) (zq1y (zqh k.1) (hx.comp hS))) hj) (zqh B))
  have hNone := zq6o (zq1h M none) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hWit := zq6o (zq41 M inR) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hInputSym : zq0 eaJ (id : List Bool → List Bool)
      (fun p : α × ℕ ↦
        zqay (fun c q0 ↦ ((ea q0.1).map (fun a ↦ decide (inL a = c))).getD q0.2 false)
          (fun c q0 ↦ zq14 (zq1f (zq1h M (some c)))
            (fun i ↦ cellWire q0 i) (auxSlot q0))
          M.C le_rfl p) := by
    refine zqf3 _ _ (fun c ↦ ?_)
      (fun c ↦ zq6o (zq1h M (some c)) (fun i p ↦ cellWire p i) auxSlot hwCell
        haux) M.C le_rfl
    have hmap : zq0 ea (id : List Bool → List Bool)
        (fun x ↦ (ea x).map (fun a ↦ decide (inL a = c))) :=
      ((zq12 (id : List αΓ → List αΓ)).comp
        (zq5e (fun a : αΓ ↦ decide (inL a = c)))).zq8m fun _ ↦ rfl
    exact ((hx.comp hmap).prodMk hj).comp zq5i
  have hBody := zq0.ite (zqh (decide (k = M.eK tm.k₀)))
    (zq0.ite (zqim hj (hx.comp hn)) hInputSym
      (zq0.ite (zqim hj (zqw (hx.comp hn) (hx.comp hQ))) hWit hNone))
    hNone
  refine (hS.zq7t hBody).of_eq fun x ↦ ?_
  symm
  refine zq4p
    (fun j : Fin (vP ea M inL inR hinR zq1 q pTime x).S ↦
      (vP ea M inL inR hinR zq1 q pTime x).zq1p k j.1 j.2)
    (1 + k.1 * (vP ea M inL inR hinR zq1 q pTime x).S) (zq37 B) _ fun j hj_lt ↦ ?_
  let P := vP ea M inL inR hinR zq1 q pTime x
  let kP : Fin P.M.nK := ⟨k.1, k.2⟩
  change zq37 B (P.zq1p kP j hj_lt, _) = _
  by_cases hk : k = M.eK tm.k₀
  · have hk' : kP = P.M.eK tm.k₀ := hk
    by_cases hj1 : j < (ea x).length
    · have hj1' : j < P.zqz.length := by simp [P, vP, hj1]
      rw [zqds P kP j hj_lt hk' hj1']
      dsimp only [zq37, cellWire, auxSlot, Function.comp_apply]
      rw [if_pos (decide_eq_true hk), if_pos (decide_eq_true hj1)]
      symm
      refine (zqe1 _ _ M.C le_rfl (x, j) (inL ((ea x)[j]'hj1)) (inL ((ea x)[j]'hj1)).2
        fun c' ↦ ?_).trans ?_
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, eq_comm]
      · have hsym : P.zqz[j]'hj1' = inL ((ea x)[j]'hj1) := by simp [P, vP]
        rw [hsym]
        exact congrArg (fun w ↦ zq14 _ w _)
          (funext fun i ↦ (zqc.zq6j P 0 (Nat.zero_le _) kP j hj_lt i).symm)
    · have hj1' : ¬ (j < P.zqz.length) := by simp [P, vP, hj1]
      by_cases hj2 : j < (ea x).length + q.eval (ea x).length
      · have hj2' : j < P.zqz.length + P.Q := by simp [P, vP, hj2]
        rw [zqdl P kP j hj_lt hk' hj1' hj2']
        dsimp only [zq37, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hd2 : decide (j < (ea x).length + P.Q) = true := by simp [P, vP, hj2]
        rw [if_pos (decide_eq_true hk), if_neg hnd1, if_pos hd2]
        exact congrArg (fun w ↦ zq14 _ w _)
          (funext fun i ↦ zqc.zq6j P 0 (Nat.zero_le _) kP j hj_lt i)
      · have hj2' : ¬ (j < P.zqz.length + P.Q) := by simp [P, vP, hj2]
        rw [zqcj P kP j hj_lt hk' hj1' hj2']
        dsimp only [zq37, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hnd2 : ¬ (decide (j < (ea x).length + P.Q) = true) := by simp [P, vP, hj2]
        rw [if_pos (decide_eq_true hk), if_neg hnd1, if_neg hnd2]
        exact congrArg (fun w ↦ zq14 _ w _)
          (funext fun i ↦ zqc.zq6j P 0 (Nat.zero_le _) kP j hj_lt i)
  · have hk' : kP ≠ P.M.eK tm.k₀ := hk
    rw [zqci P kP j hj_lt hk']
    dsimp only [zq37, cellWire, auxSlot, Function.comp_apply]
    have hnd : ¬ (decide (k = M.eK tm.k₀) = true) := by simp [hk]
    rw [if_neg hnd]
    exact congrArg (fun w ↦ zq14 _ w _)
      (funext fun i ↦ zqc.zq6j P 0 (Nat.zero_le _) kP j hj_lt i)

def zq23 (x : α) : ℕ :=
  1 + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S +
    ((vP ea M inL inR hinR zq1 q pTime x).Q - 1)

def zq6a (k : Fin M.nK) (q0 : (α × ℕ) × ℕ)
    (i : Fin (zq3 M + 4 * zq4 M)) : ℕ :=
  let P := vP ea M inL inR hinR zq1 q pTime q0.1.1
  let t := q0.1.2; let j := q0.2
  let jRight := if decide (j + 1 < P.S) then j + 1 else j
  if i.1 < zq3 M then P.zq5x t i.1
  else if i.1 < zq3 M + zq4 M then P.zq3e t k.1 (j - 1) (i.1 - zq3 M)
  else if i.1 < zq3 M + 2 * zq4 M then
    P.zq3e t k.1 j (i.1 - (zq3 M + zq4 M))
  else if i.1 < zq3 M + 3 * zq4 M then
    P.zq3e t k.1 jRight (i.1 - (zq3 M + 2 * zq4 M))
  else P.zq3e (t + 1) k.1 j (i.1 - (zq3 M + 3 * zq4 M))

noncomputable def zq93 (k : Fin M.nK) (p : α × ℕ) (j : ℕ) : List Bool :=
  let P := vP ea M inL inR hinR zq1 q pTime p.1
  let aux := P.zqg +
    (zq23 ea M inL inR hinR zq1 q pTime p.1 +
      p.2 * (1 + M.nK + M.nK * P.S) + 1 + M.nK + k.1 * P.S + j) *
      zq1c M inR zq1
  let w := fun i ↦ zq6a ea M inL inR hinR zq1 q pTime k (p, j) i
  if decide (j = 0) then
    if decide (j + 1 = P.S) then
      zq14 (zq1f (zq22 M k true true)) w aux
    else zq14 (zq1f (zq22 M k true false)) w aux
  else
    if decide (j + 1 = P.S) then
      zq14 (zq1f (zq22 M k false true)) w aux
    else zq14 (zq1f (zq22 M k false false)) w aux

lemma zqdg :
    zq0 (zq6 ea zq2) (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        (List.range (vP ea M inL inR hinR zq1 q pTime p.1).S).flatMap fun j ↦
          zq93 ea M inL inR hinR zq1 q pTime k p j) := by
  let B := zq1c M inR zq1
  have hQ := zq8p ea M inL inR hinR zq1 q pTime
  have hS := zq8q ea M inL inR hinR zq1 q pTime
  have hRS := zq67 ea M inL inR hinR zq1 q pTime
  have hN0 := zq5s ea M inL inR hinR zq1 q pTime
  have hs3 : zq0 ea zq2
      (zq23 ea M inL inR hinR zq1 q pTime) :=
    zqw (zqw (zqh 1) (zq1y (zqh M.nK) hS)) (psub' hQ (zqh 1))
  have hStepLen : zq0 ea zq2
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) :=
    zqw (zqh (1 + M.nK)) (zq1y (zqh M.nK) hS)
  let eaT := zq6 ea zq2
  have hxT : zq0 eaT ea Prod.fst := zqfr
  have htT : zq0 eaT zq2 Prod.snd := zqg3
  have hSP : zq0 eaT zq2
      (fun p : α × ℕ ↦ (vP ea M inL inR hinR zq1 q pTime p.1).S) :=
    (hxT.comp hS).of_eq fun _ ↦ rfl
  have hSlotT : zq0 eaT zq2
      (fun p : α × ℕ ↦ zq23 ea M inL inR hinR zq1 q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime p.1).S)) :=
    zqw (hxT.comp hs3) (zq1y htT (hxT.comp hStepLen))
  let eaTJ := zq6 eaT zq2
  refine zqbs _ fun k ↦ ?_
  have hCellBody : zq0 eaTJ (id : List Bool → List Bool)
      (fun q0 : (α × ℕ) × ℕ ↦
        zq93 ea M inL inR hinR zq1 q pTime k q0.1 q0.2) := by
    have hp : zq0 eaTJ eaT Prod.fst := zqfr
    have hj : zq0 eaTJ zq2 Prod.snd := zqg3
    have hx' : zq0 eaTJ ea (fun q0 ↦ q0.1.1) := hp.comp hxT
    have ht' : zq0 eaTJ zq2 (fun q0 ↦ q0.1.2) := hp.comp htT
    have hS' : zq0 eaTJ zq2
        (fun q0 ↦ (vP ea M inL inR hinR zq1 q pTime q0.1.1).S) := hx'.comp hS
    have hRS' : zq0 eaTJ zq2
        (fun q0 ↦ (vP ea M inL inR hinR zq1 q pTime q0.1.1).zqq) := hx'.comp hRS
    have hjR : zq0 eaTJ zq2
        (fun q0 : (α × ℕ) × ℕ ↦
          if decide (q0.2 + 1 < (vP ea M inL inR hinR zq1 q pTime q0.1.1).S) then q0.2 + 1
          else q0.2) :=
      zq0.ite (zqim (zqw hj (zqh 1)) hS') (zqw hj (zqh 1)) hj
    have hw (i : Fin (zq3 M + 4 * zq4 M)) :
        zq0 eaTJ zq2
          (fun q0 ↦ zq6a ea M inL inR hinR zq1 q pTime k q0 i) := by
      dsimp only [zq6a]
      have mkCell (tF jF : (α × ℕ) × ℕ → ℕ)
          (htF : zq0 eaTJ zq2 tF)
          (hjF : zq0 eaTJ zq2 jF) (b : ℕ) :
          zq0 eaTJ zq2
            (fun q0 ↦
              (vP ea M inL inR hinR zq1 q pTime q0.1.1).zq3e (tF q0) k.1 (jF q0) b) :=
        (zqw (zqw (zq1y htF hRS') (zqh (zq3 M + zq4 M)))
          (zqw (zq1y (zqw (zq1y (zqh k.1) hS') hjF) (zqh (zq4 M)))
            (zqh b))).of_eq fun _ ↦ by
              rw [zqc.zqa4]
              dsimp only [vP, zq17]
              omega
      split_ifs
      · exact (zqw (zq1y ht' hRS') (zqh i.1)).of_eq fun _ ↦ by
          rw [zqc.zq8u]
      · exact mkCell _ _ ht' (psub' hj (zqh 1)) _
      · exact mkCell _ _ ht' hj _
      · exact mkCell _ _ ht' hjR _
      · exact mkCell _ _ (zqw ht' (zqh 1)) hj _
    have haux : zq0 eaTJ zq2
        (fun q0 : (α × ℕ) × ℕ ↦
          (vP ea M inL inR hinR zq1 q pTime q0.1.1).zqg +
            (zq23 ea M inL inR hinR zq1 q pTime q0.1.1 +
              q0.1.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime q0.1.1).S) +
              1 + M.nK + k.1 * (vP ea M inL inR hinR zq1 q pTime q0.1.1).S + q0.2) * B) :=
      zqw (hx'.comp hN0)
        (zq1y (zqw (zqw (zqw (zqw (hp.comp hSlotT) (zqh 1)) (zqh M.nK))
          (zq1y (zqh k.1) hS')) hj) (zqh B))
    let encG (z l : Bool) :=
      zq6o (zq22 M k z l)
        (fun i q0 ↦ zq6a ea M inL inR hinR zq1 q pTime k q0 i) _ hw haux
    exact (zq0.ite (zqio hj (zqh 0))
      (zq0.ite (zqio (zqw hj (zqh 1)) hS')
        (encG true true) (encG true false))
      (zq0.ite (zqio (zqw hj (zqh 1)) hS')
        (encG false true) (encG false false))).of_eq fun ⟨p, j⟩ ↦ by
          simp [zq93, B]
  exact hSP.zq7t hCellBody

lemma zqg8 :
    zq0 ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange (vP ea M inL inR hinR zq1 q pTime x).T).flatMap fun t ↦
        (vP ea M inL inR hinR zq1 q pTime x).zq3w t.1 t.2).zipIdx
        (zq23 ea M inL inR hinR zq1 q pTime x)).flatMap
        (zq37 (zq1c M inR zq1))) := by
  let B := zq1c M inR zq1
  have hQ := zq8p ea M inL inR hinR zq1 q pTime
  have hT := zqa8 ea M inL inR hinR zq1 q pTime
  have hS := zq8q ea M inL inR hinR zq1 q pTime
  have hRS := zq67 ea M inL inR hinR zq1 q pTime
  have hN0 := zq5s ea M inL inR hinR zq1 q pTime
  have hs3 : zq0 ea zq2
      (zq23 ea M inL inR hinR zq1 q pTime) :=
    zqw (zqw (zqh 1) (zq1y (zqh M.nK) hS)) (psub' hQ (zqh 1))
  have hStepLen : zq0 ea zq2
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) :=
    zqw (zqh (1 + M.nK)) (zq1y (zqh M.nK) hS)
  let eaT := zq6 ea zq2
  have hxT : zq0 eaT ea Prod.fst := zqfr
  have htT : zq0 eaT zq2 Prod.snd := zqg3
  have hSlotT : zq0 eaT zq2
      (fun p : α × ℕ ↦ zq23 ea M inL inR hinR zq1 q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime p.1).S)) :=
    zqw (hxT.comp hs3) (zq1y htT (hxT.comp hStepLen))
  let wCtrlStepVal (p : α × ℕ) (i : Fin (2 * zq3 M + zq4 M)) : ℕ :=
    let P := vP ea M inL inR hinR zq1 q pTime p.1
    if i.1 < zq3 M then P.zq5x p.2 i.1
    else if i.1 < zq3 M + zq4 M then P.zqam p.2 (i.1 - zq3 M)
    else P.zq5x (p.2 + 1) (i.1 - (zq3 M + zq4 M))
  have hwCtrlStep (i : Fin (2 * zq3 M + zq4 M)) :
      zq0 eaT zq2 (fun p ↦ wCtrlStepVal p i) := by
    dsimp only [wCtrlStepVal]
    split_ifs
    · exact (zqw (zq1y htT (hxT.comp hRS)) (zqh i.1)).of_eq fun _ ↦ by
        rw [zqc.zq8u]; rfl
    · exact (zqw (zqw (zq1y htT (hxT.comp hRS)) (zqh (zq3 M)))
        (zqh (i.1 - zq3 M))).of_eq fun _ ↦ by
        rw [zqc.zqez]; rfl
    · exact (zqw (zq1y (zqw htT (zqh 1)) (hxT.comp hRS))
        (zqh (i.1 - (zq3 M + zq4 M)))).of_eq fun _ ↦ by
        rw [zqc.zq8u]; rfl
  have hCtrlPart := zq6o (zq4s M) (fun i p ↦ wCtrlStepVal p i)
    (fun p ↦ (vP ea M inL inR hinR zq1 q pTime p.1).zqg +
      (zq23 ea M inL inR hinR zq1 q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime p.1).S)) * B)
    hwCtrlStep (zqw (hxT.comp hN0) (zq1y hSlotT (zqh B)))
  let wHeadVal (k : Fin M.nK) (p : α × ℕ) (i : Fin (zq3 M + 2 * zq4 M)) : ℕ :=
    let P := vP ea M inL inR hinR zq1 q pTime p.1
    if i.1 < zq3 M then P.zq5x p.2 i.1
    else if i.1 < zq3 M + zq4 M then P.zqam p.2 (i.1 - zq3 M)
    else P.zq3e p.2 k.1 0 (i.1 - (zq3 M + zq4 M))
  have hHeadPart : zq0 eaT (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        zq14 (zq1f (zq2o M k)) (fun i ↦ wHeadVal k p i)
          ((vP ea M inL inR hinR zq1 q pTime p.1).zqg +
            (zq23 ea M inL inR hinR zq1 q pTime p.1 +
              p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime p.1).S) +
              1 + k.1) * B)) := by
    refine zqbs _ fun k ↦ zq6o (zq2o M k)
      (fun i p ↦ wHeadVal k p i) _ (fun i ↦ ?_)
      (zqw (hxT.comp hN0) (zq1y (zqw (zqw hSlotT (zqh 1)) (zqh k.1)) (zqh B)))
    dsimp only [wHeadVal]
    split_ifs
    · exact (zqw (zq1y htT (hxT.comp hRS)) (zqh i.1)).of_eq fun _ ↦ by
        rw [zqc.zq8u]; rfl
    · exact (zqw (zqw (zq1y htT (hxT.comp hRS)) (zqh (zq3 M)))
        (zqh (i.1 - zq3 M))).of_eq fun _ ↦ by
        rw [zqc.zqez]; rfl
    · exact (zqw (zqw (zq1y htT (hxT.comp hRS))
        (zqh (zq3 M + zq4 M)))
        (zqw (zq1y (zq1y (zqh k.1) (hxT.comp hS)) (zqh (zq4 M)))
          (zqh (i.1 - (zq3 M + zq4 M))))).of_eq fun _ ↦ by
        rw [zqc.zqa4]; simp [vP]; omega
  have hCellPart := zqdg ea M inL inR hinR zq1 q pTime
  refine (hT.zq7t (zqd0 (zqd0 hCtrlPart hHeadPart) hCellPart)).of_eq fun x ↦ ?_
  symm
  have hstep_len : ∀ t : Fin (vP ea M inL inR hinR zq1 q pTime x).T,
      ((vP ea M inL inR hinR zq1 q pTime x).zq3w t.1 t.2).length =
        1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S := by
    intro t
    rw [zqc.zq4r, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      zq3q _ _ (vP ea M inL inR hinR zq1 q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]
    simp only [vP, zq5t]
    omega
  refine zqa1
    (fun t : Fin (vP ea M inL inR hinR zq1 q pTime x).T ↦
      (vP ea M inL inR hinR zq1 q pTime x).zq3w t.1 t.2) hstep_len
    (zq23 ea M inL inR hinR zq1 q pTime x) (zq37 B) _ fun t ht ↦ ?_
  have hsplit : (vP ea M inL inR hinR zq1 q pTime x).zq3w t ht =
      [⟨2 * zq3 M + zq4 M, zq4s M,
        (vP ea M inL inR hinR zq1 q pTime x).zq3c t ht⟩] ++
      ((List.finRange M.nK).map fun k ↦
        (⟨zq3 M + 2 * zq4 M, zq2o M k,
          (vP ea M inL inR hinR zq1 q pTime x).zq2x t (Nat.le_of_lt ht) k⟩ :
            zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg)) ++
      ((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
          (⟨zq3 M + 4 * zq4 M, zq22 M k (j.1 == 0)
            (j.1 + 1 == (vP ea M inL inR hinR zq1 q pTime x).S),
            (vP ea M inL inR hinR zq1 q pTime x).zq26 t ht k j.1 j.2⟩ :
              zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg)) := by
    rw [zqc.zq4r]; rfl
  rw [hsplit, zq3f, zq3f]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_finRange]
  congr 1
  · congr 1
    · simp only [List.zipIdx_singleton, List.flatMap_singleton, zq37]
      congr 2; funext i
      refine (zqc.zqes (vP ea M inL inR hinR zq1 q pTime x)
        t ht i).trans ?_
      dsimp only [wCtrlStepVal, vP, zq17]
      by_cases h1 : i.1 < zq3 M
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i.1 < zq3 M + zq4 M <;> simp only [h2, ↓reduceIte]
    · have hhd := zq4p
        (fun k : Fin M.nK ↦ (⟨zq3 M + 2 * zq4 M, zq2o M k,
          (vP ea M inL inR hinR zq1 q pTime x).zq2x t (Nat.le_of_lt ht) k⟩ :
            zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg))
        (zq23 ea M inL inR hinR zq1 q pTime x +
          t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) + 1) (zq37 B)
        (fun k ↦ if hk : k < M.nK then
          zq14 (zq1f (zq2o M ⟨k, hk⟩))
            (fun i ↦ wHeadVal ⟨k, hk⟩ (x, t) i)
            ((vP ea M inL inR hinR zq1 q pTime x).zqg +
              (zq23 ea M inL inR hinR zq1 q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
                1 + k) * B) else [])
        fun k hk ↦ by
          simp only [hk, ↓reduceDIte, zq37]
          congr 2; funext i
          refine (zqc.zqe7 (vP ea M inL inR hinR zq1 q pTime x)
            t (Nat.le_of_lt ht) ⟨k, hk⟩ i).trans ?_
          dsimp only [wHeadVal, vP, zq17]
          by_cases h1 : i.1 < zq3 M
          · simp only [h1, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : i.1 < zq3 M + zq4 M <;> simp only [h2, ↓reduceIte]
      rw [hhd]
      have hz : (List.finRange M.nK).zipIdx 0 = (List.finRange M.nK).map fun k ↦ (k, k.1) :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      have hfin : (List.finRange M.nK).flatMap (fun k ↦
          zq14 (zq1f (zq2o M k)) (fun i ↦ wHeadVal k (x, t) i)
            ((vP ea M inL inR hinR zq1 q pTime x).zqg +
              (zq23 ea M inL inR hinR zq1 q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
                1 + k.1) * B)) =
          (((List.finRange M.nK).map id).zipIdx 0).flatMap fun q0 ↦
            zq14 (zq1f (zq2o M q0.1)) (fun i ↦ wHeadVal q0.1 (x, t) i)
              ((vP ea M inL inR hinR zq1 q pTime x).zqg +
                (zq23 ea M inL inR hinR zq1 q pTime x +
                  t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
                  1 + q0.1.1) * B) := by
        rw [List.map_id, hz, List.flatMap_map]
      rw [hfin]
      symm
      exact zq4p id 0 _ _ fun k hk ↦ by simp [hk]
  · rw [zq4k (n := M.nK)
      (c := (vP ea M inL inR hinR zq1 q pTime x).S)
      (fun k : Fin M.nK ↦
        (List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
          (⟨zq3 M + 4 * zq4 M, zq22 M k (j.1 == 0)
            (j.1 + 1 == (vP ea M inL inR hinR zq1 q pTime x).S),
            (vP ea M inL inR hinR zq1 q pTime x).zq26 t ht k j.1 j.2⟩ :
              zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg))
      (fun _ ↦ by rw [List.length_map, List.length_finRange])
      (zq23 ea M inL inR hinR zq1 q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) + (1 + M.nK))
      (zq37 B)]
    refine List.flatMap_congr fun k _ ↦ ?_
    refine zq4p
      (fun j : Fin (vP ea M inL inR hinR zq1 q pTime x).S ↦
        (⟨zq3 M + 4 * zq4 M, zq22 M k (j.1 == 0)
          (j.1 + 1 == (vP ea M inL inR hinR zq1 q pTime x).S),
          (vP ea M inL inR hinR zq1 q pTime x).zq26 t ht k j.1 j.2⟩ :
            zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg))
      (zq23 ea M inL inR hinR zq1 q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
        (1 + M.nK) + k.1 * (vP ea M inL inR hinR zq1 q pTime x).S)
      (zq37 B) _ fun j hj ↦ ?_
    dsimp only [zq37, zq93]
    have haux_eq :
        (vP ea M inL inR hinR zq1 q pTime x).zqg +
          (zq23 ea M inL inR hinR zq1 q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
              (1 + M.nK) + k.1 * (vP ea M inL inR hinR zq1 q pTime x).S + j) * B =
        (vP ea M inL inR hinR zq1 q pTime x).zqg +
          (zq23 ea M inL inR hinR zq1 q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) +
              1 + M.nK + k.1 * (vP ea M inL inR hinR zq1 q pTime x).S + j) *
            zq1c M inR zq1 := by
      dsimp only [B]; congr 2; omega
    have hw_eq :
        (fun i ↦ (((vP ea M inL inR hinR zq1 q pTime x).zq26 t ht k j hj) i).1) =
        fun i ↦ zq6a ea M inL inR hinR zq1 q pTime k ((x, t), j) i := by
      funext i
      refine (zqc.zqet (vP ea M inL inR hinR zq1 q pTime x)
        t ht k j hj i).trans ?_
      dsimp only [zq6a, vP, zq17]
      by_cases hjr : j + 1 < (ea x).length + q.eval (ea x).length +
          M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
      · simp only [hjr, ↓reduceIte, decide_true]
      · simp only [hjr, ↓reduceIte, decide_false, Bool.false_eq_true]
    have hc1 : ∀ (z l : Bool) (w1 w2 : Fin (zq3 M + 4 * zq4 M) → ℕ) (a1 a2 : ℕ),
        w1 = w2 → a1 = a2 →
        zq14 (zq1f (zq22 M k z l)) w1 a1 =
        zq14 (zq1f (zq22 M k z l)) w2 a2 := by
      rintro z l w1 w2 a1 a2 rfl rfl; rfl
    by_cases hj0 : j = 0 <;>
      by_cases hjS : j + 1 = (vP ea M inL inR hinR zq1 q pTime x).S
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR zq1 q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      rw [hb0, hbS, if_pos (decide_eq_true hj0), if_pos (decide_eq_true hjS)]
      exact hc1 true true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR zq1 q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd : ¬ (decide (j + 1 = (vP ea M inL inR hinR zq1 q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, if_pos (decide_eq_true hj0), if_neg hnd]
      exact hc1 true false _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR zq1 q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      rw [hb0, hbS, if_neg hnd0, if_pos (decide_eq_true hjS)]
      exact hc1 false true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR zq1 q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      have hndS : ¬ (decide (j + 1 = (vP ea M inL inR hinR zq1 q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, if_neg hnd0, if_neg hndS]
      exact hc1 false false _ _ _ _ hw_eq haux_eq

theorem zq7u :
    zq0 ea zqi
      (fun x ↦
        (zq17 ea M inL inR hinR zq1 q pTime x).zq7o) := by
  let B := zq1c M inR zq1
  have hn : zq0 ea zq2 (fun x ↦ (ea x).length) :=
    zq1b ea
  have hQ := zq8p ea M inL inR hinR zq1 q pTime
  have hT := zqa8 ea M inL inR hinR zq1 q pTime
  have hS := zq8q ea M inL inR hinR zq1 q pTime
  have hRS := zq67 ea M inL inR hinR zq1 q pTime
  have hN0 := zq5s ea M inL inR hinR zq1 q pTime
  have hLenGs : zq0 ea zq2
      (fun x ↦ (vP ea M inL inR hinR zq1 q pTime x).zq4h.length) :=
    (zqw (zqw (zqw (zqw (zqh 1) (zq1y (zqh M.nK) hS))
      (psub' hQ (zqh 1)))
      (zq1y hT (zqw (zqh (1 + M.nK)) (zq1y (zqh M.nK) hS)))) (zqh 1)).of_eq
      fun x ↦ (zqck (vP ea M inL inR hinR zq1 q pTime x)).symm
  have hHeader : zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zqa ((vP ea M inL inR hinR zq1 q pTime x).zqg +
        (vP ea M inL inR hinR zq1 q pTime x).zq4h.length * B)) :=
    (zqw hN0 (zq1y hLenGs (zqh B))).comp zq68
  have hBlk0 : zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq14 (zq1f (zq3r M))
        (fun i ↦ (vP ea M inL inR hinR zq1 q pTime x).zq5x 0 i.1)
        ((vP ea M inL inR hinR zq1 q pTime x).zqg + 0 * B)) :=
    zq6o (zq3r M)
      (fun i x ↦ (vP ea M inL inR hinR zq1 q pTime x).zq5x 0 i.1) _
      (fun i ↦ (zqh i.1).of_eq fun _ ↦ by simp [zqc.zq8u])
      (hN0.of_eq fun _ ↦ by simp)
  have hBlk1 := zqfx ea M inL inR hinR zq1 q pTime
  have hBlk2 : zq0 ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange ((vP ea M inL inR hinR zq1 q pTime x).Q - 1)).pmap
        (fun r hr ↦ (vP ea M inL inR hinR zq1 q pTime x).zq4c r.1 hr)
        fun r _ ↦ by have := r.2; omega).zipIdx
        (1 + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S)).flatMap (zq37 B)) := by
    let eaR := zq6 ea zq2
    have hxR : zq0 eaR ea Prod.fst := zqfr
    have hrR : zq0 eaR zq2 Prod.snd := zqg3
    let wWB (p : α × ℕ) (i : Fin (zq4 M + zq4 M)) : ℕ :=
      let P := vP ea M inL inR hinR zq1 q pTime p.1
      if i.1 < zq4 M then P.zq3e 0 (M.eK tm.k₀).1 ((ea p.1).length + p.2) i.1
      else P.zq3e 0 (M.eK tm.k₀).1 ((ea p.1).length + (p.2 + 1)) (i.1 - zq4 M)
    have hwWB (i : Fin (zq4 M + zq4 M)) :
        zq0 eaR zq2 (fun p ↦ wWB p i) := by
      dsimp only [wWB]
      have mkC (jF : α × ℕ → ℕ) (hjF : zq0 eaR zq2 jF) (b : ℕ) :
          zq0 eaR zq2
            (fun p ↦ (vP ea M inL inR hinR zq1 q pTime p.1).zq3e 0 (M.eK tm.k₀).1
              (jF p) b) :=
        (zqw (zqh (zq3 M + zq4 M))
          (zqw (zq1y (zqw (zq1y (zqh (M.eK tm.k₀).1) (hxR.comp hS)) hjF)
            (zqh (zq4 M))) (zqh b))).of_eq fun _ ↦ by
          rw [zqc.zqa4]; simp [vP]; omega
      split_ifs
      · exact mkC _ (zqw (hxR.comp hn) hrR) i.1
      · exact mkC _ (zqw (hxR.comp hn) (zqw hrR (zqh 1))) (i.1 - zq4 M)
    have hauxWB : zq0 eaR zq2
        (fun p : α × ℕ ↦ (vP ea M inL inR hinR zq1 q pTime p.1).zqg +
          (1 + M.nK * (vP ea M inL inR hinR zq1 q pTime p.1).S + p.2) * B) :=
      zqw (hxR.comp hN0)
        (zq1y (zqw (zqw (zqh 1) (zq1y (zqh M.nK) (hxR.comp hS))) hrR) (zqh B))
    refine ((psub' hQ (zqh 1)).zq7t
      (zq6o (zq3t M) (fun i p ↦ wWB p i) _ hwWB hauxWB)).of_eq fun x ↦ ?_
    symm
    refine zqbf
      (fun r hr ↦ (vP ea M inL inR hinR zq1 q pTime x).zq4c r.1 hr)
      (fun r _ ↦ by have := r.2; omega)
      (1 + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) (zq37 B) _ fun r hr ↦ ?_
    dsimp only [zq37]; rw [zqc.zq7x]; dsimp only
    congr 2; funext i
    rw [zqc.zqd5]
    dsimp only [wWB]
    by_cases hi : i.1 < zq4 M
    · have hi' : i.1 < zq4 (vP ea M inL inR hinR zq1 q pTime x).M := hi
      rw [dif_pos hi', if_pos hi]
      refine (zqc.zq6j (vP ea M inL inR hinR zq1 q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, zq5t, zq86, List.length_map]; rfl
    · have hi' : ¬ (i.1 < zq4 (vP ea M inL inR hinR zq1 q pTime x).M) := hi
      rw [dif_neg hi', if_neg hi]
      refine (zqc.zq6j (vP ea M inL inR hinR zq1 q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, zq5t, zq86, List.length_map]; rfl
  have hBlk3 := zqg8 ea M inL inR hinR zq1 q pTime
  let s4 (x : α) :=
    let P := vP ea M inL inR hinR zq1 q pTime x
    1 + M.nK * P.S + (P.Q - 1) + P.T * (1 + M.nK + M.nK * P.S)
  have hs4 : zq0 ea zq2 s4 :=
    zqw (zqw (zqw (zqh 1) (zq1y (zqh M.nK) hS)) (psub' hQ (zqh 1)))
      (zq1y hT (zqw (zqh (1 + M.nK)) (zq1y (zqh M.nK) hS)))
  let wAcc (x : α) (i : Fin (zq3 M + zq4 M)) : ℕ :=
    let P := vP ea M inL inR hinR zq1 q pTime x
    if i.1 < zq3 M then P.zq5x P.T i.1
    else P.zq3e P.T (M.eK tm.k₁).1 0 (i.1 - zq3 M)
  have hBlk4 : zq0 ea (id : List Bool → List Bool)
      (fun x ↦ zq14 (zq1f (zq3y M zq1))
        (wAcc x) ((vP ea M inL inR hinR zq1 q pTime x).zqg + s4 x * B)) := by
    refine zq6o (zq3y M zq1)
      (fun i x ↦ wAcc x i) _ (fun i ↦ ?_) (zqw hN0 (zq1y hs4 (zqh B)))
    dsimp only [wAcc]
    split_ifs
    · exact (zqw (zq1y hT hRS) (zqh i.1)).of_eq fun _ ↦ by
        rw [zqc.zq8u]
    · exact (zqw (zqw (zq1y hT hRS) (zqh (zq3 M + zq4 M)))
        (zqw (zq1y (zq1y (zqh (M.eK tm.k₁).1) hS) (zqh (zq4 M)))
          (zqh (i.1 - zq3 M)))).of_eq fun _ ↦ by
        rw [zqc.zqa4]; simp [vP]; omega
  have hAll := zqd0 hHeader (zqd0 (zqd0 (zqd0 (zqd0 hBlk0 hBlk1) hBlk2) hBlk3) hBlk4)
  refine hAll.zqcl fun x ↦ ?_
  change zqi (vP ea M inL inR hinR zq1 q pTime x).zq7o = _
  rw [zqc.zqbd, zqdf]
  congr 1
  have hslot_fn : (fun p : zq56 (vP ea M inL inR hinR zq1 q pTime x).zqg × ℕ ↦
      zq14 (zqd p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1)
        ((vP ea M inL inR hinR zq1 q pTime x).zqg +
          p.2 * zq1c (vP ea M inL inR hinR zq1 q pTime x).M
            (vP ea M inL inR hinR zq1 q pTime x).inR
            (vP ea M inL inR hinR zq1 q pTime x).zq1)) = zq37 B := by
    funext p; dsimp only [zq37]; rw [zqed]; rfl
  rw [hslot_fn, zqc.zq3l, zq3f, zq3f,
    zq3f, zq3f]
  have hcell_len : ((List.finRange (vP ea M inL inR hinR zq1 q pTime x).M.nK).flatMap
      fun k ↦ (List.finRange (vP ea M inL inR hinR zq1 q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR zq1 q pTime x).zq1p k j.1 j.2).length =
      M.nK * (vP ea M inL inR hinR zq1 q pTime x).S := by
    rw [zq3q _ _ (vP ea M inL inR hinR zq1 q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]; rfl
  have hstep_len : ((List.finRange (vP ea M inL inR hinR zq1 q pTime x).T).flatMap fun t ↦
      (vP ea M inL inR hinR zq1 q pTime x).zq3w t.1 t.2).length =
      (vP ea M inL inR hinR zq1 q pTime x).T *
        (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) := by
    refine (zq3q _ _
      (1 + M.nK + M.nK * (vP ea M inL inR hinR zq1 q pTime x).S) fun t _ ↦ ?_).trans
      (by rw [List.length_finRange])
    rw [zqc.zq4r, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      zq3q _ _ (vP ea M inL inR hinR zq1 q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]
    simp only [vP, zq5t]
    omega
  simp only [List.length_append, List.length_singleton, hcell_len, List.length_pmap,
    List.length_finRange, hstep_len, Nat.zero_add]
  congr 1
  · congr 1
    · congr 1
      simp only [List.zipIdx_singleton, List.flatMap_singleton, zq37]
      congr 2
  · simp only [List.zipIdx_singleton, List.flatMap_singleton, zq37]
    congr 2
    funext i
    rw [zqc.zqd5]
    dsimp only [wAcc]
    by_cases hi : i.1 < zq3 M
    · have hi' : i.1 < zq3 (vP ea M inL inR hinR zq1 q pTime x).M := hi
      rw [dif_pos hi', if_pos hi]
      exact zqc.zqgw (vP ea M inL inR hinR zq1 q pTime x)
        (vP ea M inL inR hinR zq1 q pTime x).T le_rfl ⟨i.1, hi'⟩
    · have hi' : ¬ (i.1 < zq3 (vP ea M inL inR hinR zq1 q pTime x).M) := hi
      rw [dif_neg hi', if_neg hi]
      exact zqc.zq6j (vP ea M inL inR hinR zq1 q pTime x)
        (vP ea M inL inR hinR zq1 q pTime x).T le_rfl _ 0 _ _

end TableauPolyTime

end Computability

end

end PLM51

section PLM54

section

namespace Computability

open Turing StateTransition

theorem zq8f {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {L : Set α} (hL : InNP ea L) :
    zq1i ea zqi L zq4y := by
  rcases zqin.mp hL with ⟨q, V, hVP, hVL⟩
  rcases zqt.mp hVP with ⟨MV⟩
  let M : zqj MV.tm := zqgv MV.tm
  let inL : αΓ → Fin M.C := fun a ↦ M.zq6q (MV.inputAlphabet.symm (.inl a))
  let inR : Bool → Fin M.C := fun b ↦ M.zq6q (MV.inputAlphabet.symm (.inr b))
  have hinR : Function.Injective inR :=
    M.zqd3.comp (MV.inputAlphabet.symm.injective.comp Sum.inr_injective)
  let zq1 : Fin M.C → Bool := fun c ↦
    match M.ev MV.tm.k₁ c with
    | some s => MV.outputAlphabet s
    | none => false
  let f : α → zq5 := fun x ↦
    (zq17 ea M inL inR hinR zq1 q MV.time x).zq7o
  refine zq85.mpr
    ⟨f, zq7u ea M inL inR hinR zq1 q MV.time, ?_⟩
  have hrun : ∀ (x : α) (w : List Bool), w.length ≤ q.eval (ea x).length →
      let initCfg : zq3p (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
        (some M.zq96, M.zqaw,
          fun k ↦ if k = M.eK MV.tm.k₀ then (ea x).map inL ++ w.map inR else [])
      let res :=
        (zqr M.zqb)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
          initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (M.eK MV.tm.k₁)).head? = some sym ∧
        (zq1 sym = true ↔ V (x, w) = true) := by
    intro x w hw initCfg res
    have hlen_le :
        (zq6 ea id (x, w)).length ≤ (ea x).length + q.eval (ea x).length := by
      simp only [zq1v, id_eq, List.length_append, List.length_map]
      omega
    have hout_t : TM2OutputsInTime MV.tm
        ((zq6 ea id (x, w)).map MV.inputAlphabet.invFun)
        (some ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun))
        (MV.time.eval ((ea x).length + q.eval (ea x).length)) :=
      (MV.outputsFun (x, w)).mono (MV.time.zq6k hlen_le)
    have hmap : ((zq6 ea id (x, w)).map MV.inputAlphabet.invFun).map M.zq6q =
        (ea x).map inL ++ w.map inR := by
      rw [zq1v, id_eq, List.map_append, List.map_append, List.map_map,
        List.map_map, List.map_map, List.map_map]
      simp [inL, inR, Function.comp_def]
    let initCfg0 : zq3p (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
      (some M.zq96, M.zqaw, fun k ↦ if k = M.eK MV.tm.k₀ then
        ((zq6 ea id (x, w)).map MV.inputAlphabet.invFun).map M.zq6q else [])
    let res0 :=
      (zqr M.zqb)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
        initCfg0
    have hsim : res0.1 = none ∧ (res0.2.2 (M.eK MV.tm.k₁)).head?.bind (M.ev MV.tm.k₁) =
        ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? :=
      M.zq9z hout_t
    have hout_head : ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? =
        some (MV.outputAlphabet.invFun (V (x, w))) := by
      simp [encodeBool]
    rw [hout_head] at hsim
    have hres_eq : res0 = res := by
      have hm1 : initCfg0 = initCfg := by
        dsimp only [initCfg0, initCfg]; rw [hmap]
      dsimp only [res0, res]; rw [hm1]
    rw [hres_eq] at hsim
    rcases hhead : (res.2.2 (M.eK MV.tm.k₁)).head? with _ | sym
    · have hs := hsim.2; rw [hhead] at hs; cases hs
    · have hs : M.ev MV.tm.k₁ sym = some (MV.outputAlphabet.invFun (V (x, w))) := by
        have hs0 := hsim.2; rw [hhead] at hs0; exact hs0
      refine ⟨hsim.1, sym, rfl, ?_⟩
      dsimp only [zq1]
      rw [hs]
      simp [Equiv.apply_symm_apply]
  intro x
  rw [hVL x, zq77]
  dsimp only [f]
  rw [zqc.zqa0]
  constructor
  · rintro ⟨w, hw, hV⟩
    obtain ⟨hpc, sym, hhd, hacc⟩ := hrun x w hw
    exact ⟨w, hw, hpc, sym, hhd, hacc.mpr hV⟩
  · rintro ⟨w, hw, hpc, sym, hhd, hacc⟩
    obtain ⟨_, sym', hhd', hacc'⟩ := hrun x w hw
    have hsym : sym = sym' := Option.some.inj (hhd.symm.trans hhd')
    exact ⟨w, hw, hacc'.mp (hsym ▸ hacc)⟩

end Computability

end

end PLM54

section PLM47

section

namespace Computability

def zq1w (Φ : zq5) (j i : ℕ) (pol : Bool) : Bool :=
  (decide (zq5r Φ j = i) && (zq4x Φ j == pol)) ||
  (decide (zq5m Φ j = i) && (zq4v Φ j == pol)) ||
  (decide (zq5q Φ j = i) && (zq4w Φ j == pol))

def zq6g (Φ : zq5) (a b : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
  let rowBase := n + 1; let clBase := rowBase + n * W
  decide (rowBase ≤ a) && decide (a < clBase) &&
    decide ((a - rowBase) % W + 1 < W) && decide (b = a + 1)

def zqax (Φ : zq5) (x y : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
  let rowBase := n + 1; let clBase := rowBase + n * W
  let offX := x - rowBase; let offY := y - rowBase
  let jY := y - clBase; let jX := x - clBase
  (decide (x = n) && decide (y = 0)) ||
  (decide (x < n) &&
    (decide (y = rowBase + x * W) || decide (y = rowBase + x * W + (3 * m + 2)))) ||
  (decide (1 ≤ y) && decide (y ≤ n) &&
    (decide (x = rowBase + (y - 1) * W) ||
      decide (x = rowBase + (y - 1) * W + (3 * m + 2)))) ||
  (zq6g Φ x y || zq6g Φ y x) ||
  (decide (clBase ≤ y) && decide (y < clBase + m) &&
    decide (rowBase ≤ x) && decide (x < clBase) &&
    ((decide (offX % W = 3 * jY + 2) && zq1w Φ jY (offX / W) true) ||
      (decide (offX % W = 3 * jY + 3) && zq1w Φ jY (offX / W) false))) ||
  (decide (clBase ≤ x) && decide (x < clBase + m) &&
    decide (rowBase ≤ y) && decide (y < clBase) &&
    ((decide (offY % W = 3 * jX + 3) && zq1w Φ jX (offY / W) true) ||
      (decide (offY % W = 3 * jX + 2) && zq1w Φ jX (offY / W) false)))

def zq29 (Φ : zq5) : ℕ :=
  (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length

lemma zq7g (Φ : zq5) :
    zq29 Φ = (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length := rfl

def zqv (Φ : zq5) : Digraph (Fin (zq29 Φ)) :=
  ⟨fun x y ↦ zqax Φ x.1 y.1 = true⟩

def zq42 (Φ : zq5) : Digraph.zq1g :=
  ⟨zq29 Φ, zqv Φ⟩

def zq15 (Φ : zq5) : Digraph.zq1g :=
  if Φ.numVars = 0 then
    if Φ.clauses.isEmpty then zq4u else zq5g
  else
    let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
    let rowBase := n + 1; let clBase := rowBase + n * W
    let hasLit (j i : ℕ) (pol : Bool) : Bool :=
      (decide (zq5r Φ j = i) && (zq4x Φ j == pol)) ||
      (decide (zq5m Φ j = i) && (zq4v Φ j == pol)) ||
      (decide (zq5q Φ j = i) && (zq4w Φ j == pol))
    let fwdStep (a b : ℕ) : Bool :=
      decide (rowBase ≤ a) && decide (a < clBase) &&
        decide ((a - rowBase) % W + 1 < W) && decide (b = a + 1)
    let edge (x y : ℕ) : Bool :=
      let offX := x - rowBase; let offY := y - rowBase
      let jY := y - clBase; let jX := x - clBase
      (decide (x = n) && decide (y = 0)) ||
      (decide (x < n) &&
        (decide (y = rowBase + x * W) || decide (y = rowBase + x * W + (3 * m + 2)))) ||
      (decide (1 ≤ y) && decide (y ≤ n) &&
        (decide (x = rowBase + (y - 1) * W) ||
          decide (x = rowBase + (y - 1) * W + (3 * m + 2)))) ||
      (fwdStep x y || fwdStep y x) ||
      (decide (clBase ≤ y) && decide (y < clBase + m) &&
        decide (rowBase ≤ x) && decide (x < clBase) &&
        ((decide (offX % W = 3 * jY + 2) && hasLit jY (offX / W) true) ||
          (decide (offX % W = 3 * jY + 3) && hasLit jY (offX / W) false))) ||
      (decide (clBase ≤ x) && decide (x < clBase + m) &&
        decide (rowBase ≤ y) && decide (y < clBase) &&
        ((decide (offY % W = 3 * jX + 3) && hasLit jX (offY / W) true) ||
          (decide (offY % W = 3 * jX + 2) && hasLit jX (offY / W) false)))
    ⟨clBase + m, ⟨fun x y ↦ edge x.1 y.1 = true⟩⟩

lemma zq3j (Φ : zq5) :
    zq15 Φ =
      (if Φ.numVars = 0 then
        if Φ.clauses.isEmpty then zq4u else zq5g
      else
        let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
        let rowBase := n + 1; let clBase := rowBase + n * W
        let hasLit (j i : ℕ) (pol : Bool) : Bool :=
          (decide (zq5r Φ j = i) && (zq4x Φ j == pol)) ||
          (decide (zq5m Φ j = i) && (zq4v Φ j == pol)) ||
          (decide (zq5q Φ j = i) && (zq4w Φ j == pol))
        let fwdStep (a b : ℕ) : Bool :=
          decide (rowBase ≤ a) && decide (a < clBase) &&
            decide ((a - rowBase) % W + 1 < W) && decide (b = a + 1)
        let edge (x y : ℕ) : Bool :=
          let offX := x - rowBase; let offY := y - rowBase
          let jY := y - clBase; let jX := x - clBase
          (decide (x = n) && decide (y = 0)) ||
          (decide (x < n) &&
            (decide (y = rowBase + x * W) || decide (y = rowBase + x * W + (3 * m + 2)))) ||
          (decide (1 ≤ y) && decide (y ≤ n) &&
            (decide (x = rowBase + (y - 1) * W) ||
              decide (x = rowBase + (y - 1) * W + (3 * m + 2)))) ||
          (fwdStep x y || fwdStep y x) ||
          (decide (clBase ≤ y) && decide (y < clBase + m) &&
            decide (rowBase ≤ x) && decide (x < clBase) &&
            ((decide (offX % W = 3 * jY + 2) && hasLit jY (offX / W) true) ||
              (decide (offX % W = 3 * jY + 3) && hasLit jY (offX / W) false))) ||
          (decide (clBase ≤ x) && decide (x < clBase + m) &&
            decide (rowBase ≤ y) && decide (y < clBase) &&
            ((decide (offY % W = 3 * jX + 3) && hasLit jX (offY / W) true) ||
              (decide (offY % W = 3 * jX + 2) && hasLit jX (offY / W) false)))
        ⟨clBase + m, ⟨fun x y ↦ edge x.1 y.1 = true⟩⟩) := by rfl

lemma zq87 {Φ : zq5} (h : 1 ≤ Φ.numVars) :
    zq15 Φ = zq42 Φ := by
  have hne : Φ.numVars ≠ 0 := by omega
  change (if Φ.numVars = 0 then _ else zq42 Φ) =
    zq42 Φ
  simp [hne]

lemma zqey {Φ : zq5} (hn : 1 ≤ Φ.numVars) : 5 ≤ zq29 Φ := by
  have hmul : 1 * 3 ≤ Φ.numVars * (3 * Φ.clauses.length + 3) :=
    Nat.mul_le_mul hn (by omega)
  rw [zq7g]; omega

def zq1t (Φ : zq5) (i : ℕ) (hi : i ≤ Φ.numVars := by omega) :
    Fin (zq29 Φ) :=
  ⟨i, by rw [zq7g]; omega⟩

def zqm (Φ : zq5) (i k : ℕ) (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3 := by omega) : Fin (zq29 Φ) :=
  ⟨(Φ.numVars + 1) + i * (3 * Φ.clauses.length + 3) + k, by
    have h1 : (i + 1) * (3 * Φ.clauses.length + 3) ≤
        Φ.numVars * (3 * Φ.clauses.length + 3) :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.add_one_mul] at h1
    rw [zq7g]; omega⟩

def zq43 (Φ : zq5) (j : ℕ) (hj : j < Φ.clauses.length) : Fin (zq29 Φ) :=
  ⟨(Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + j, by rw [zq7g]; omega⟩

lemma zq6d (Φ : zq5) {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3) :
    let W := 3 * Φ.clauses.length + 3
    let off := (zqm Φ i k hi hk).1 - (Φ.numVars + 1)
    off / W = i ∧ off % W = k ∧ Φ.numVars + 1 ≤ (zqm Φ i k hi hk).1 ∧
      (zqm Φ i k hi hk).1 < (Φ.numVars + 1) + Φ.numVars * W := by
  intro W off
  have hW : 0 < W := by omega
  have hoff : off = i * W + k := by dsimp [off, zqm, W]; omega
  have h1 : (i + 1) * W ≤ Φ.numVars * W := Nat.mul_le_mul_right W hi
  rw [Nat.add_one_mul] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hoff, Nat.mul_comm i W, Nat.mul_add_div hW, Nat.div_eq_of_lt hk, add_zero]
  · rw [hoff, Nat.mul_comm i W, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  · dsimp [zqm]; omega
  · dsimp [zqm, W] at h1 ⊢; omega

lemma zqif (Φ : zq5) (x : Fin (zq29 Φ)) :
    (∃ (i : ℕ) (hi : i ≤ Φ.numVars), x = zq1t Φ i hi) ∨
    (∃ (i k : ℕ) (hi : i < Φ.numVars) (hk : k < 3 * Φ.clauses.length + 3),
      x = zqm Φ i k hi hk) ∨
    (∃ (j : ℕ) (hj : j < Φ.clauses.length), x = zq43 Φ j hj) := by
  let W := 3 * Φ.clauses.length + 3
  let rowBase := Φ.numVars + 1; let clBase := rowBase + Φ.numVars * W
  by_cases hx1 : x.1 ≤ Φ.numVars
  · exact Or.inl ⟨x.1, hx1, Fin.ext rfl⟩
  · by_cases hx2 : x.1 < clBase
    · right; left
      let off := x.1 - rowBase
      have hi : off / W < Φ.numVars :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [off, clBase, rowBase] at *; omega)
      have hk : off % W < W := Nat.mod_lt _ (by omega)
      refine ⟨off / W, off % W, hi, hk, Fin.ext ?_⟩
      have hdm := Nat.div_add_mod off W
      rw [Nat.mul_comm] at hdm
      dsimp only [zqm, W, off, rowBase] at *; omega
    · right; right
      have hxlt : x.1 < (Φ.numVars + 1) + Φ.numVars * W + Φ.clauses.length := by
        dsimp only [W]; rw [← zq7g]; exact x.2
      exact ⟨x.1 - clBase, by dsimp [clBase, rowBase] at hxlt hx2 ⊢; omega,
        Fin.ext (by dsimp [zq43, clBase, rowBase, W] at hx2 ⊢; omega)⟩

lemma zq63 (Φ : zq5) {j : ℕ}
    (hj : j < Φ.clauses.length) (i : Fin Φ.numVars) (pol : Bool) :
    zq1w Φ j i.1 pol = true ↔
      ((Φ.clauses[j]'hj).1.1 = i ∧ (Φ.clauses[j]'hj).1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.1.1 = i ∧ (Φ.clauses[j]'hj).2.1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.2.1 = i ∧ (Φ.clauses[j]'hj).2.2.2 = pol) := by
  simp only [zq1w, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    zqbb hj, zqbe hj, zqb7 hj,
    zqba hj, zqb5 hj, zqbc hj, Fin.ext_iff, or_assoc]

def zq16 (Φ : zq5) (τ : Fin Φ.numVars → Bool) (j : ℕ) : ℕ :=
  if hj : j < Φ.clauses.length then
    let c := Φ.clauses[j]'hj
    if τ c.1.1 == c.1.2 then c.1.1.1
    else if τ c.2.1.1 == c.2.1.2 then c.2.1.1.1 else c.2.2.1.1
  else 0

lemma zq9j (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.zq5o τ) {j : ℕ} (hj : j < Φ.clauses.length) :
    ∃ (hi : zq16 Φ τ j < Φ.numVars),
      zq1w Φ j (zq16 Φ τ j) (τ ⟨zq16 Φ τ j, hi⟩) = true := by
  have hsat := zq2l.zqa6.mp (hτ (Φ.clauses[j]'hj) (List.getElem_mem hj))
  let c := Φ.clauses[j]'hj
  by_cases h1 : τ c.1.1 = c.1.2
  · have hc : zq16 Φ τ j = c.1.1.1 := by simp [zq16, hj, c, h1]
    have hi : zq16 Φ τ j < Φ.numVars := hc ▸ c.1.1.2
    refine ⟨hi, ?_⟩
    have hfin : (⟨zq16 Φ τ j, hi⟩ : Fin Φ.numVars) = c.1.1 := Fin.ext hc
    rw [hfin, hc]
    exact (zq63 Φ hj c.1.1 (τ c.1.1)).mpr (Or.inl ⟨rfl, h1.symm⟩)
  · by_cases h2 : τ c.2.1.1 = c.2.1.2
    · have hc : zq16 Φ τ j = c.2.1.1.1 := by simp [zq16, hj, c, h1, h2]
      have hi : zq16 Φ τ j < Φ.numVars := hc ▸ c.2.1.1.2
      refine ⟨hi, ?_⟩
      have hfin : (⟨zq16 Φ τ j, hi⟩ : Fin Φ.numVars) = c.2.1.1 := Fin.ext hc
      rw [hfin, hc]
      exact (zq63 Φ hj c.2.1.1 (τ c.2.1.1)).mpr (Or.inr (Or.inl ⟨rfl, h2.symm⟩))
    · have h3 : τ c.2.2.1 = c.2.2.2 := hsat.elim (fun h ↦ (h1 h).elim)
        fun h ↦ h.elim (fun h ↦ (h2 h).elim) id
      have hc : zq16 Φ τ j = c.2.2.1.1 := by simp [zq16, hj, c, h1, h2]
      have hi : zq16 Φ τ j < Φ.numVars := hc ▸ c.2.2.1.2
      refine ⟨hi, ?_⟩
      have hfin : (⟨zq16 Φ τ j, hi⟩ : Fin Φ.numVars) = c.2.2.1 := Fin.ext hc
      rw [hfin, hc]
      exact (zq63 Φ hj c.2.2.1 (τ c.2.2.1)).mpr (Or.inr (Or.inr ⟨rfl, h3.symm⟩))

lemma zq3b (Φ : zq5) (x y : Fin (zq29 Φ)) :
    (zqv Φ).Adj x y ↔ zqax Φ x.1 y.1 = true := Iff.rfl

lemma zq2b (Φ : zq5) (x y : ℕ) :
    zqax Φ x y = true ↔
      let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
      let rowBase := n + 1; let clBase := rowBase + n * W
      (x = n ∧ y = 0) ∨
      (x < n ∧ (y = rowBase + x * W ∨ y = rowBase + x * W + (3 * m + 2))) ∨
      (1 ≤ y ∧ y ≤ n ∧
        (x = rowBase + (y - 1) * W ∨ x = rowBase + (y - 1) * W + (3 * m + 2))) ∨
      (zq6g Φ x y = true ∨ zq6g Φ y x = true) ∨
      (clBase ≤ y ∧ y < clBase + m ∧ rowBase ≤ x ∧ x < clBase ∧
        (((x - rowBase) % W = 3 * (y - clBase) + 2 ∧
            zq1w Φ (y - clBase) ((x - rowBase) / W) true = true) ∨
         ((x - rowBase) % W = 3 * (y - clBase) + 3 ∧
            zq1w Φ (y - clBase) ((x - rowBase) / W) false = true))) ∨
      (clBase ≤ x ∧ x < clBase + m ∧ rowBase ≤ y ∧ y < clBase ∧
        (((y - rowBase) % W = 3 * (x - clBase) + 3 ∧
            zq1w Φ (x - clBase) ((y - rowBase) / W) true = true) ∨
         ((y - rowBase) % W = 3 * (x - clBase) + 2 ∧
            zq1w Φ (x - clBase) ((y - rowBase) / W) false = true))) := by
  simp only [zqax, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc]

lemma zqgz {Φ : zq5} :
    (zqv Φ).Adj (zq1t Φ Φ.numVars) (zq1t Φ 0) := by
  rw [zq3b, zq2b]; left; exact ⟨rfl, rfl⟩

lemma zqhg {Φ : zq5} {i : ℕ} (hi : i < Φ.numVars) :
    (zqv Φ).Adj (zq1t Φ i) (zqm Φ i 0 hi) := by
  rw [zq3b, zq2b]; right; left
  exact ⟨hi, Or.inl (by dsimp [zq1t, zqm])⟩

lemma zqhe {Φ : zq5} {i : ℕ} (hi : i < Φ.numVars) :
    (zqv Φ).Adj (zq1t Φ i) (zqm Φ i (3 * Φ.clauses.length + 2) hi) := by
  rw [zq3b, zq2b]; right; left
  exact ⟨hi, Or.inr (by dsimp [zq1t, zqm])⟩

lemma zqhh {Φ : zq5} {i : ℕ} (hi : i < Φ.numVars) :
    (zqv Φ).Adj (zqm Φ i 0 hi) (zq1t Φ (i + 1)) := by
  rw [zq3b, zq2b]; right; right; left
  exact ⟨by dsimp [zq1t]; omega, by dsimp [zq1t]; omega,
    Or.inl (by dsimp [zq1t, zqm])⟩

lemma zqhd {Φ : zq5} {i : ℕ} (hi : i < Φ.numVars) :
    (zqv Φ).Adj (zqm Φ i (3 * Φ.clauses.length + 2) hi) (zq1t Φ (i + 1)) := by
  rw [zq3b, zq2b]; right; right; left
  exact ⟨by dsimp [zq1t]; omega, by dsimp [zq1t]; omega,
    Or.inr (by dsimp [zq1t, zqm])⟩

lemma zq8e {Φ : zq5} {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k + 1 < 3 * Φ.clauses.length + 3) :
    (zqv Φ).Adj (zqm Φ i k hi) (zqm Φ i (k + 1) hi) := by
  rcases zq6d Φ hi (k := k) (by omega) with ⟨_, hmod, hlo, hhi⟩
  rw [zq3b, zq2b]; right; right; right; left; left
  simp only [zq6g, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hlo, hhi⟩, by simpa [hmod] using hk⟩, by dsimp [zqm]; omega⟩

lemma zq8c {Φ : zq5} {i k : ℕ} (hi : i < Φ.numVars)
    (hk1 : 1 ≤ k) (hk : k < 3 * Φ.clauses.length + 3) :
    (zqv Φ).Adj (zqm Φ i k hi) (zqm Φ i (k - 1) hi) := by
  rcases zq6d Φ hi (k := k - 1) (by omega) with ⟨_, hmod, hlo, hhi⟩
  rw [zq3b, zq2b]; right; right; right; left; right
  simp only [zq6g, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hlo, hhi⟩, by rw [hmod]; omega⟩, by dsimp [zqm]; omega⟩

lemma zqg6 {Φ : zq5} {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) (pol : Bool) (hlit : zq1w Φ j i pol = true) :
    (zqv Φ).Adj
      (zqm Φ i (3 * j + cond pol 2 3) hi (by cases pol <;> simp <;> omega)) (zq43 Φ j hj) := by
  have hk : 3 * j + cond pol 2 3 < 3 * Φ.clauses.length + 3 := by cases pol <;> simp <;> omega
  rcases zq6d Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [zq3b, zq2b]; right; right; right; right; left
  have hjy :
      (zq43 Φ j hj).1 - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3)) = j := by
    dsimp [zq43]; omega
  refine ⟨by dsimp [zq43]; omega, by dsimp [zq43]; omega, hlo, hhi, ?_⟩
  cases pol <;> simp only [Bool.cond_false, Bool.cond_true] at hmod hdiv ⊢
  · right; exact ⟨by rw [hmod, hjy], by rw [hdiv, hjy]; exact hlit⟩
  · left; exact ⟨by rw [hmod, hjy], by rw [hdiv, hjy]; exact hlit⟩

lemma zqg7 {Φ : zq5} {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) (pol : Bool) (hlit : zq1w Φ j i pol = true) :
    (zqv Φ).Adj
      (zq43 Φ j hj) (zqm Φ i (3 * j + cond pol 3 2) hi (by cases pol <;> simp <;> omega)) := by
  have hk : 3 * j + cond pol 3 2 < 3 * Φ.clauses.length + 3 := by cases pol <;> simp <;> omega
  rcases zq6d Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [zq3b, zq2b]; right; right; right; right; right
  have hjx :
      (zq43 Φ j hj).1 - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3)) = j := by
    dsimp [zq43]; omega
  refine ⟨by dsimp [zq43]; omega, by dsimp [zq43]; omega, hlo, hhi, ?_⟩
  cases pol <;> simp only [Bool.cond_false, Bool.cond_true] at hmod hdiv ⊢
  · right; exact ⟨by rw [hmod, hjx], by rw [hdiv, hjx]; exact hlit⟩
  · left; exact ⟨by rw [hmod, hjx], by rw [hdiv, hjx]; exact hlit⟩

lemma zq48 {α : Type*} {r : α → α → Prop} {L₁ L₂ : List α}
    {a b : α} (h₁ : L₁.IsChain r) (h₂ : L₂.IsChain r)
    (ha : L₁.getLast? = some a) (hb : L₂.head? = some b) (hab : r a b) :
    (L₁ ++ L₂).IsChain r := by
  rw [List.isChain_append]
  refine ⟨h₁, h₂, fun x hx y hy ↦ ?_⟩
  have hx' : a = x := Option.some.inj (ha.symm.trans hx)
  have hy' : b = y := Option.some.inj (hb.symm.trans hy)
  rw [← hx', ← hy']; exact hab

def zq72 (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) (j : ℕ) (hj : j < Φ.clauses.length) : List (Fin (zq29 Φ)) :=
  let s := zqm Φ i.1 (3 * j + 1) i.2; let u := zqm Φ i.1 (3 * j + 2) i.2
  let v := zqm Φ i.1 (3 * j + 3) i.2
  if zq16 Φ τ j = i.1 then [s, u, zq43 Φ j hj, v] else [s, u, v]

def zq5n (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : (k : ℕ) → k ≤ Φ.clauses.length → List (Fin (zq29 Φ))
  | 0, _ => [zqm Φ i.1 0 i.2]
  | k + 1, hk => zq5n Φ τ i k (by omega) ++ zq72 Φ τ i k (by omega)

def zqfv (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : List (Fin (zq29 Φ)) :=
  zq5n Φ τ i Φ.clauses.length le_rfl ++
    [zqm Φ i.1 (3 * Φ.clauses.length + 1) i.2, zqm Φ i.1 (3 * Φ.clauses.length + 2) i.2]

def zq6w (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) (j : ℕ) (hj : j < Φ.clauses.length) : List (Fin (zq29 Φ)) :=
  let s := zqm Φ i.1 (3 * j + 1) i.2; let u := zqm Φ i.1 (3 * j + 2) i.2
  let v := zqm Φ i.1 (3 * j + 3) i.2
  if zq16 Φ τ j = i.1 then [v, zq43 Φ j hj, u, s] else [v, u, s]

def zq5p (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : (k : ℕ) → k ≤ Φ.clauses.length → List (Fin (zq29 Φ))
  | 0, _ => [zqm Φ i.1 0 i.2]
  | k + 1, hk => zq6w Φ τ i k (by omega) ++ zq5p Φ τ i k (by omega)

def zqg5 (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : List (Fin (zq29 Φ)) :=
  [zqm Φ i.1 (3 * Φ.clauses.length + 2) i.2, zqm Φ i.1 (3 * Φ.clauses.length + 1) i.2] ++
    zq5p Φ τ i Φ.clauses.length le_rfl

def zqbg (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : List (Fin (zq29 Φ)) :=
  if τ i then zqfv Φ τ i else zqg5 Φ τ i

def zq3v (Φ : zq5) (τ : Fin Φ.numVars → Bool) :
    (r : ℕ) → r ≤ Φ.numVars → List (Fin (zq29 Φ))
  | 0, _ => []
  | r + 1, hr => zq3v Φ τ r (by omega) ++
      (zq1t Φ r (by omega) :: zqbg Φ τ ⟨r, by omega⟩)

lemma zqga (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.zq5o τ) (i : Fin Φ.numVars) (ht : τ i = true) :
    ∀ (k : ℕ) (hk : k ≤ Φ.clauses.length),
      let P := zq5n Φ τ i k hk
      P ≠ [] ∧ P.head? = some (zqm Φ i.1 0 i.2) ∧
      P.getLast? = some (zqm Φ i.1 (3 * k) i.2 (by omega)) ∧
      P.IsChain (zqv Φ).Adj ∧
      P.length = 1 + 3 * k +
        ((List.range k).filter (fun j ↦ decide (zq16 Φ τ j = i.1))).length ∧
      (∀ t (ht' : t ≤ 3 * k), zqm Φ i.1 t i.2 (by omega) ∈ P) ∧
      (∀ j (hj : j < k), zq16 Φ τ j = i.1 → zq43 Φ j (by omega) ∈ P) := by
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨by simp [zq5n], rfl, rfl, List.isChain_singleton _, rfl,
      fun t ht0 ↦ by obtain rfl : t = 0 := by omega
                     simp [zq5n],
      fun _ hj ↦ by omega⟩
  | succ k ih =>
    intro hk; rcases ih (by omega) with ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    have hjk : k < Φ.clauses.length := by omega
    have hsl_ne : zq72 Φ τ i k hjk ≠ [] := by dsimp [zq72]; split_ifs <;> simp
    have hsl_hd : (zq72 Φ τ i k hjk).head? = some (zqm Φ i.1 (3 * k + 1) i.2) := by
      dsimp [zq72]; split_ifs <;> rfl
    have hsl_last : (zq72 Φ τ i k hjk).getLast? = some (zqm Φ i.1 (3 * k + 3) i.2) := by
      dsimp [zq72]; split_ifs <;> rfl
    have hsl_ch : (zq72 Φ τ i k hjk).IsChain (zqv Φ).Adj := by
      dsimp [zq72]; split_ifs with hc
      · obtain ⟨hi', hlit⟩ := zq9j Φ τ hτ hjk
        have hfin : (⟨zq16 Φ τ k, hi'⟩ : Fin Φ.numVars) = i := Fin.ext hc
        rw [hfin, hc, ht] at hlit
        exact List.isChain_cons_cons.mpr ⟨zq8e i.2 (by omega),
          List.isChain_cons_cons.mpr ⟨zqg6 i.2 hjk true hlit,
            List.isChain_cons_cons.mpr ⟨zqg7 i.2 hjk true hlit,
              List.isChain_singleton _⟩⟩⟩
      · exact List.isChain_cons_cons.mpr ⟨zq8e i.2 (by omega),
          List.isChain_cons_cons.mpr ⟨zq8e i.2 (by omega), List.isChain_singleton _⟩⟩
    have hsl_len : (zq72 Φ τ i k hjk).length = 3 + if zq16 Φ τ k = i.1 then 1 else 0 := by
      dsimp [zq72]; split_ifs <;> simp
    refine ⟨by simp [zq5n, hne], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [zq5n, List.head?_append_of_ne_nil _ hne, hhd]
    · rw [zq5n, List.getLast?_append_of_ne_nil _ hsl_ne, hsl_last]
      exact congrArg some (Fin.ext (by dsimp [zqm]; omega))
    · exact zq48 hch hsl_ch hlast hsl_hd (zq8e i.2 (by omega))
    · rw [zq5n, List.length_append, hlen, hsl_len, List.range_succ, List.filter_append,
        List.length_append, List.filter_cons, List.filter_nil]
      by_cases hc : zq16 Φ τ k = i.1 <;> simp [hc] <;> omega
    · intro t ht; rw [zq5n, List.mem_append]
      by_cases ht1 : t ≤ 3 * k
      · exact Or.inl (hmemV t ht1)
      · right; have h3 : t = 3 * k + 1 ∨ t = 3 * k + 2 ∨ t = 3 * k + 3 := by omega
        dsimp [zq72]; rcases h3 with rfl | rfl | rfl <;> split_ifs <;> simp
    · intro j hj hc; rw [zq5n, List.mem_append]
      by_cases hjk' : j < k
      · exact Or.inl (hmemC j hjk' hc)
      · obtain rfl : j = k := by omega
        right; dsimp [zq72]; simp [hc]

lemma zqgj (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.zq5o τ) (i : Fin Φ.numVars) (hf : τ i = false) :
    ∀ (k : ℕ) (hk : k ≤ Φ.clauses.length),
      let P := zq5p Φ τ i k hk
      P ≠ [] ∧ P.head? = some (zqm Φ i.1 (3 * k) i.2 (by omega)) ∧
      P.getLast? = some (zqm Φ i.1 0 i.2) ∧
      P.IsChain (zqv Φ).Adj ∧
      P.length = 1 + 3 * k +
        ((List.range k).filter (fun j ↦ decide (zq16 Φ τ j = i.1))).length ∧
      (∀ t (ht' : t ≤ 3 * k), zqm Φ i.1 t i.2 (by omega) ∈ P) ∧
      (∀ j (hj : j < k), zq16 Φ τ j = i.1 → zq43 Φ j (by omega) ∈ P) := by
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨by simp [zq5p], rfl, rfl, List.isChain_singleton _, rfl,
      fun t ht0 ↦ by obtain rfl : t = 0 := by omega
                     simp [zq5p],
      fun _ hj ↦ by omega⟩
  | succ k ih =>
    intro hk; rcases ih (by omega) with ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    have hjk : k < Φ.clauses.length := by omega
    have hsl_ne : zq6w Φ τ i k hjk ≠ [] := by dsimp [zq6w]; split_ifs <;> simp
    have hsl_hd : (zq6w Φ τ i k hjk).head? = some (zqm Φ i.1 (3 * k + 3) i.2) := by
      dsimp [zq6w]; split_ifs <;> rfl
    have hsl_last : (zq6w Φ τ i k hjk).getLast? = some (zqm Φ i.1 (3 * k + 1) i.2) := by
      dsimp [zq6w]; split_ifs <;> rfl
    have hsl_ch : (zq6w Φ τ i k hjk).IsChain (zqv Φ).Adj := by
      dsimp [zq6w]; split_ifs with hc
      · obtain ⟨hi', hlit⟩ := zq9j Φ τ hτ hjk
        have hfin : (⟨zq16 Φ τ k, hi'⟩ : Fin Φ.numVars) = i := Fin.ext hc
        rw [hfin, hc, hf] at hlit
        exact List.isChain_cons_cons.mpr ⟨zqg6 i.2 hjk false hlit,
          List.isChain_cons_cons.mpr ⟨zqg7 i.2 hjk false hlit,
            List.isChain_cons_cons.mpr ⟨zq8c i.2 (by omega) (by omega),
              List.isChain_singleton _⟩⟩⟩
      · exact List.isChain_cons_cons.mpr ⟨zq8c i.2 (by omega) (by omega),
          List.isChain_cons_cons.mpr ⟨zq8c i.2 (by omega) (by omega),
            List.isChain_singleton _⟩⟩
    have hsl_len : (zq6w Φ τ i k hjk).length = 3 + if zq16 Φ τ k = i.1 then 1 else 0 := by
      dsimp [zq6w]; split_ifs <;> simp
    refine ⟨by simp [zq5p, hsl_ne], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [zq5p, List.head?_append_of_ne_nil _ hsl_ne, hsl_hd]
      exact congrArg some (Fin.ext (by dsimp [zqm]; omega))
    · simp [zq5p, List.getLast?_append_of_ne_nil _ hne, hlast]
    · exact zq48 hsl_ch hch hsl_last hhd (zq8c i.2 (by omega) (by omega))
    · rw [zq5p, List.length_append, hsl_len, hlen, List.range_succ, List.filter_append,
        List.length_append, List.filter_cons, List.filter_nil]
      by_cases hc : zq16 Φ τ k = i.1 <;> simp [hc] <;> omega
    · intro t ht; rw [zq5p, List.mem_append]
      by_cases ht1 : t ≤ 3 * k
      · exact Or.inr (hmemV t ht1)
      · left; have h3 : t = 3 * k + 1 ∨ t = 3 * k + 2 ∨ t = 3 * k + 3 := by omega
        dsimp [zq6w]; rcases h3 with rfl | rfl | rfl <;> split_ifs <;> simp
    · intro j hj hc; rw [zq5p, List.mem_append]
      by_cases hjk' : j < k
      · exact Or.inr (hmemC j hjk' hc)
      · obtain rfl : j = k := by omega
        left; dsimp [zq6w]; simp [hc]

lemma zqhf (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.zq5o τ) (i : Fin Φ.numVars) :
    let P := zqbg Φ τ i
    P ≠ [] ∧
    (∃ u, P.head? = some u ∧ (zqv Φ).Adj (zq1t Φ i.1) u) ∧
    (∃ v, P.getLast? = some v ∧ (zqv Φ).Adj v (zq1t Φ (i.1 + 1))) ∧
    P.IsChain (zqv Φ).Adj ∧
    P.length = (3 * Φ.clauses.length + 3) +
      ((List.range Φ.clauses.length).filter (fun j ↦ decide (zq16 Φ τ j = i.1))).length ∧
    (∀ k (hk : k < 3 * Φ.clauses.length + 3), zqm Φ i.1 k i.2 hk ∈ P) ∧
    (∀ j (hj : j < Φ.clauses.length), zq16 Φ τ j = i.1 → zq43 Φ j hj ∈ P) := by
  cases ht : τ i
  · rcases zqgj Φ τ hτ i ht Φ.clauses.length le_rfl with
      ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    let pref := [zqm Φ i.1 (3 * Φ.clauses.length + 2) i.2,
      zqm Φ i.1 (3 * Φ.clauses.length + 1) i.2]
    have hpch : pref.IsChain (zqv Φ).Adj :=
      List.isChain_cons_cons.mpr
        ⟨zq8c i.2 (by omega) (by omega), List.isChain_singleton _⟩
    have hP : zqbg Φ τ i = pref ++ zq5p Φ τ i Φ.clauses.length le_rfl := by
      simp [zqbg, ht, zqg5, pref]
    rw [hP]
    refine ⟨by simp [pref], ⟨_, rfl, zqhe i.2⟩,
      ⟨_, by simp [List.getLast?_append_of_ne_nil _ hne, hlast], zqhh i.2⟩,
      zq48 hpch hch rfl hhd (zq8c i.2 (by omega) (by omega)),
      by simp [pref, hlen]; omega, fun k hk ↦ ?_, fun j hj hc ↦ ?_⟩
    · rw [List.mem_append]
      by_cases hk1 : k ≤ 3 * Φ.clauses.length
      · exact Or.inr (hmemV k hk1)
      · left; have h2 : k = 3 * Φ.clauses.length + 1 ∨ k = 3 * Φ.clauses.length + 2 := by omega
        rcases h2 with rfl | rfl <;> simp [pref]
    · exact List.mem_append_right _ (hmemC j hj hc)
  · rcases zqga Φ τ hτ i ht Φ.clauses.length le_rfl with
      ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    let tail := [zqm Φ i.1 (3 * Φ.clauses.length + 1) i.2,
      zqm Φ i.1 (3 * Φ.clauses.length + 2) i.2]
    have htch : tail.IsChain (zqv Φ).Adj :=
      List.isChain_cons_cons.mpr ⟨zq8e i.2 (by omega), List.isChain_singleton _⟩
    have hP : zqbg Φ τ i = zq5n Φ τ i Φ.clauses.length le_rfl ++ tail := by
      simp [zqbg, ht, zqfv, tail]
    rw [hP]
    refine ⟨by simp [tail],
      ⟨_, by simp [List.head?_append_of_ne_nil _ hne, hhd], zqhg i.2⟩,
      ⟨_, by simp [tail], zqhd i.2⟩,
      zq48 hch htch hlast rfl (zq8e i.2 (by omega)),
      by simp [tail, hlen]; omega, fun k hk ↦ ?_, fun j hj hc ↦ ?_⟩
    · rw [List.mem_append]
      by_cases hk1 : k ≤ 3 * Φ.clauses.length
      · exact Or.inl (hmemV k hk1)
      · right; have h2 : k = 3 * Φ.clauses.length + 1 ∨ k = 3 * Φ.clauses.length + 2 := by omega
        rcases h2 with rfl | rfl <;> simp [tail]
    · exact List.mem_append_left _ (hmemC j hj hc)

lemma zqdo (f : ℕ → ℕ) (L : List ℕ) (r : ℕ) :
    (L.filter (fun j ↦ decide (f j < r + 1))).length =
      (L.filter (fun j ↦ decide (f j < r))).length +
        (L.filter (fun j ↦ decide (f j = r))).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    split_ifs <;>
    simp_all only [decide_eq_true_eq, List.length_cons] <;>
      omega

lemma zqfk (Φ : zq5) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.zq5o τ) :
    ∀ (r : ℕ) (hr : r ≤ Φ.numVars),
      let P := zq3v Φ τ r hr
      (1 ≤ r → P ≠ [] ∧ P.head? = some (zq1t Φ 0) ∧
        ∃ v, P.getLast? = some v ∧ (zqv Φ).Adj v (zq1t Φ r hr)) ∧
      P.IsChain (zqv Φ).Adj ∧
      P.length = r + r * (3 * Φ.clauses.length + 3) +
        ((List.range Φ.clauses.length).filter (fun j ↦ decide (zq16 Φ τ j < r))).length ∧
      (∀ i (hi : i < r), zq1t Φ i ∈ P) ∧
      (∀ i k (hi : i < r) (hk : k < 3 * Φ.clauses.length + 3),
        zqm Φ i k (lt_of_lt_of_le hi hr) hk ∈ P) ∧
      (∀ j (hj : j < Φ.clauses.length), zq16 Φ τ j < r → zq43 Φ j hj ∈ P) := by
  intro r; induction r with
  | zero =>
    intro hr
    refine ⟨fun h ↦ by omega, List.isChain_nil, by simp [zq3v],
      fun _ hi ↦ by omega, fun _ _ hi ↦ by omega, fun _ _ hj ↦ by omega⟩
  | succ r ih =>
    intro hr; rcases ih (by omega) with ⟨hpos, hch, hlen, hhub, hrow, hcl⟩
    have hrn : r < Φ.numVars := by omega
    rcases zqhf Φ τ hτ ⟨r, hrn⟩ with
      ⟨hr_ne, ⟨u, hu_hd, hu_adj⟩, ⟨v, hv_last, hv_adj⟩, hr_ch, hr_len, hr_memV, hr_memC⟩
    let block := zq1t Φ r :: zqbg Φ τ ⟨r, hrn⟩
    have hb_ch : block.IsChain (zqv Φ).Adj :=
      List.isChain_cons.mpr ⟨fun b hb ↦ (Option.some.inj (hb.symm.trans hu_hd)) ▸ hu_adj, hr_ch⟩
    have hb_last : block.getLast? = some v := by
      dsimp [block]; rw [List.getLast?_cons_of_ne_nil hr_ne]; exact hv_last
    refine ⟨fun _ ↦ ⟨by simp [zq3v], ?_, v, ?_, hv_adj⟩, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hr0 : r = 0
      · subst hr0; simp [zq3v]
      · rcases hpos (by omega) with ⟨hp_ne, hp_hd, _⟩
        simp [zq3v, List.head?_append_of_ne_nil _ hp_ne, hp_hd]
    · rw [zq3v, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hb_last
    · by_cases hr0 : r = 0
      · subst hr0; simpa [zq3v] using hb_ch
      · rcases hpos (by omega) with ⟨_, _, ⟨w, hw_last, hw_adj⟩⟩
        exact zq48 hch hb_ch hw_last rfl hw_adj
    · dsimp only at hr_len
      have hmul : (r + 1) * (3 * Φ.clauses.length + 3) =
          r * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 3) :=
        Nat.add_one_mul _ _
      rw [zq3v, List.length_append, hlen, List.length_cons, hr_len,
        zqdo, hmul]
      omega
    · intro i hi; rw [zq3v, List.mem_append]
      by_cases hir : i < r
      · exact Or.inl (hhub i hir)
      · obtain rfl : i = r := by omega
        right; simp
    · intro i k hi hk; rw [zq3v, List.mem_append]
      by_cases hir : i < r
      · exact Or.inl (hrow i k hir hk)
      · obtain rfl : i = r := by omega
        right; exact List.mem_cons_of_mem _ (hr_memV k hk)
    · intro j hj hc; rw [zq3v, List.mem_append]
      by_cases hcr : zq16 Φ τ j < r
      · exact Or.inl (hcl j hj hcr)
      · have hceq : zq16 Φ τ j = r := by omega
        right; exact List.mem_cons_of_mem _ (hr_memC j hj hceq)

theorem zq71 (Φ : zq5)
    (h : Φ ∈ zq4y) :
    zq15 Φ ∈ zq1r := by
  rw [zq77, zq5.zq9y] at h
  obtain ⟨τ, hτ⟩ := h
  by_cases h0 : Φ.numVars = 0
  · have hnil : Φ.clauses = [] := by
      by_contra hne
      exact absurd (Φ.clauses.head hne).1.1.2 (by omega)
    simpa [zq15, h0, hnil] using zq8r
  · have hn : 1 ≤ Φ.numVars := Nat.pos_of_ne_zero h0
    rw [zq87 hn, zq39]
    refine ⟨by have := zqey hn; change 3 ≤ zq29 Φ; omega, ?_⟩
    rcases zqfk Φ τ hτ Φ.numVars le_rfl with ⟨hpos, hch, hlen, hhub, hrow, hcl⟩
    rcases hpos hn with ⟨hp_ne, hp_hd, ⟨v, hv_last, hv_adj⟩⟩
    let C : List (Fin (zq29 Φ)) := zq3v Φ τ Φ.numVars le_rfl ++ [zq1t Φ Φ.numVars]
    have hC_ne : C ≠ [] := by simp [C]
    have hC_hd : C.head hC_ne = zq1t Φ 0 := by
      have h1 : C.head? = some (zq1t Φ 0) := by
        simp [C, List.head?_append_of_ne_nil _ hp_ne, hp_hd]
      rw [List.head?_eq_some_head hC_ne, Option.some.injEq] at h1; exact h1
    have hC_last : C.getLast hC_ne = zq1t Φ Φ.numVars := by simp [C]
    have hflt_all : (List.range Φ.clauses.length).filter
        (fun j ↦ decide (zq16 Φ τ j < Φ.numVars)) = List.range Φ.clauses.length :=
      List.filter_eq_self.mpr fun j hj ↦ by
        simp only [List.mem_range] at hj; simp [(zq9j Φ τ hτ hj).1]
    have hC_len : C.length = zq29 Φ := by
      dsimp only [C]; rw [List.length_append, hlen, hflt_all, List.length_range,
        List.length_singleton, zq7g]; omega
    have hC_mem : ∀ x : Fin (zq29 Φ), x ∈ C := fun x ↦ by
      rcases zqif Φ x with ⟨i, hi, rfl⟩ | ⟨i, k, hi, hk, rfl⟩ | ⟨j, hj, rfl⟩
      · by_cases hin : i = Φ.numVars
        · subst hin; exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (hhub i (by omega))
      · exact List.mem_append_left _ (hrow i k hi hk)
      · exact List.mem_append_left _ (hcl j hj (zq9j Φ τ hτ hj).1)
    have hC_nd : C.Nodup := by
      let f : Fin (zq29 Φ) → Fin (zq29 Φ) := fun idx ↦ C[idx.1]'(by rw [hC_len]; exact idx.2)
      have hsurj : Function.Surjective f := fun x ↦ by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hC_mem x)
        exact ⟨⟨idx, by rwa [← hC_len]⟩, rfl⟩
      have hinj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩).injective
      refine List.nodup_iff_injective_getElem.mpr fun a₁ a₂ heq ↦ ?_
      have ha := hinj (a₁ := Fin.cast hC_len a₁) (a₂ := Fin.cast hC_len a₂) heq
      exact Fin.ext (by simpa using congrArg Fin.val ha)
    refine ⟨C, Digraph.zqb8.mpr ⟨hC_ne, hC_nd,
      zq48 hch (List.isChain_singleton _) hv_last rfl hv_adj, ?_⟩, hC_mem⟩
    change (zqv Φ).Adj (C.getLast hC_ne) (C.head hC_ne)
    rw [hC_last, hC_hd]; exact zqgz

end Computability

end

end PLM47

section PLM55

section

namespace Computability

def zqs (Φ : zq5) (j i : ℕ) (pol : Bool) : Bool :=
  (decide (zq5r Φ j = i) && (zq4x Φ j == pol)) ||
  (decide (zq5m Φ j = i) && (zq4v Φ j == pol)) ||
  (decide (zq5q Φ j = i) && (zq4w Φ j == pol))

def zq2m (Φ : zq5) (a b : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
  let rowBase := n + 1; let clBase := rowBase + n * W
  decide (rowBase ≤ a) && decide (a < clBase) &&
    decide ((a - rowBase) % W + 1 < W) && decide (b = a + 1)

def zq64 (Φ : zq5) (x y : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
  let rowBase := n + 1; let clBase := rowBase + n * W
  let offX := x - rowBase; let offY := y - rowBase
  let jY := y - clBase; let jX := x - clBase
  (decide (x = n) && decide (y = 0)) ||
  (decide (x < n) &&
    (decide (y = rowBase + x * W) || decide (y = rowBase + x * W + (3 * m + 2)))) ||
  (decide (1 ≤ y) && decide (y ≤ n) &&
    (decide (x = rowBase + (y - 1) * W) ||
      decide (x = rowBase + (y - 1) * W + (3 * m + 2)))) ||
  (zq2m Φ x y || zq2m Φ y x) ||
  (decide (clBase ≤ y) && decide (y < clBase + m) &&
    decide (rowBase ≤ x) && decide (x < clBase) &&
    ((decide (offX % W = 3 * jY + 2) && zqs Φ jY (offX / W) true) ||
      (decide (offX % W = 3 * jY + 3) && zqs Φ jY (offX / W) false))) ||
  (decide (clBase ≤ x) && decide (x < clBase + m) &&
    decide (rowBase ≤ y) && decide (y < clBase) &&
    ((decide (offY % W = 3 * jX + 3) && zqs Φ jX (offY / W) true) ||
      (decide (offY % W = 3 * jX + 2) && zqs Φ jX (offY / W) false)))

def zqu (Φ : zq5) : ℕ :=
  (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length

lemma zq8s (Φ : zq5) :
    zqu Φ = (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length := rfl

def zq1n (Φ : zq5) : Digraph (Fin (zqu Φ)) :=
  ⟨fun x y ↦ zq64 Φ x.1 y.1 = true⟩

def zq2t (Φ : zq5) : Digraph.zq1g :=
  ⟨zqu Φ, zq1n Φ⟩

lemma zq51 {Φ : zq5} (h : 1 ≤ Φ.numVars) :
    zq15 Φ = zq2t Φ := by
  have hne : Φ.numVars ≠ 0 := by omega
  rw [zq3j, ite_eq_right_iff.mpr (fun h0 ↦ (hne h0).elim)]
  rfl

lemma zqeq {Φ : zq5} (hn : 1 ≤ Φ.numVars) : 5 ≤ zqu Φ := by
  have hmul : 1 * 3 ≤ Φ.numVars * (3 * Φ.clauses.length + 3) :=
    Nat.mul_le_mul hn (by omega)
  rw [zq8s]; omega

def zq40 (Φ : zq5) (i : ℕ) (hi : i ≤ Φ.numVars := by omega) :
    Fin (zqu Φ) :=
  ⟨i, by rw [zq8s]; omega⟩

def zq7 (Φ : zq5) (i k : ℕ) (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3 := by omega) : Fin (zqu Φ) :=
  ⟨(Φ.numVars + 1) + i * (3 * Φ.clauses.length + 3) + k, by
    have h1 : (i + 1) * (3 * Φ.clauses.length + 3) ≤
        Φ.numVars * (3 * Φ.clauses.length + 3) :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.add_one_mul] at h1
    rw [zq8s]; omega⟩

def zq2a (Φ : zq5) (j : ℕ) (hj : j < Φ.clauses.length) : Fin (zqu Φ) :=
  ⟨(Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + j, by rw [zq8s]; omega⟩

lemma zq9i {a b c d W : ℕ} (hb : b < W) (hd : d < W)
    (h : a * W + b = c * W + d) : a = c ∧ b = d := by
  have hW : 0 < W := by omega
  have h1 := congrArg (· / W) h
  have h2 := congrArg (· % W) h
  rw [Nat.mul_comm a W, Nat.mul_comm c W, Nat.mul_add_div hW, Nat.mul_add_div hW,
    Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd] at h1
  rw [Nat.mul_comm a W, Nat.mul_comm c W, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at h2
  omega

lemma zq47 (Φ : zq5) {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3) :
    let W := 3 * Φ.clauses.length + 3
    let off := (zq7 Φ i k hi hk).1 - (Φ.numVars + 1)
    off / W = i ∧ off % W = k ∧ Φ.numVars + 1 ≤ (zq7 Φ i k hi hk).1 ∧
      (zq7 Φ i k hi hk).1 < (Φ.numVars + 1) + Φ.numVars * W := by
  intro W off
  have hW : 0 < W := by omega
  have hoff : off = i * W + k := by dsimp [off, zq7, W]; omega
  have h1 : (i + 1) * W ≤ Φ.numVars * W := Nat.mul_le_mul_right W hi
  rw [Nat.add_one_mul] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hoff, Nat.mul_comm i W, Nat.mul_add_div hW, Nat.div_eq_of_lt hk, add_zero]
  · rw [hoff, Nat.mul_comm i W, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  · dsimp [zq7]; omega
  · dsimp [zq7, W] at h1 ⊢; omega

lemma zqby (Φ : zq5) {j : ℕ}
    (hj : j < Φ.clauses.length) (i : Fin Φ.numVars) (pol : Bool) :
    zqs Φ j i.1 pol = true ↔
      ((Φ.clauses[j]'hj).1.1 = i ∧ (Φ.clauses[j]'hj).1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.1.1 = i ∧ (Φ.clauses[j]'hj).2.1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.2.1 = i ∧ (Φ.clauses[j]'hj).2.2.2 = pol) := by
  simp only [zqs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    zqbb hj, zqbe hj, zqb7 hj,
    zqba hj, zqb5 hj, zqbc hj, Fin.ext_iff, or_assoc]

lemma zq90 (Φ : zq5) {j : ℕ}
    (hj : j < Φ.clauses.length) {i : Fin Φ.numVars} {τ : Fin Φ.numVars → Bool}
    (h : zqs Φ j i.1 (τ i) = true) : (Φ.clauses[j]'hj).zq5o τ := by
  rw [zq2l.zqa6]
  rcases (zqby Φ hj i (τ i)).mp h with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · exact Or.inl hp.symm
  · exact Or.inr (Or.inl hp.symm)
  · exact Or.inr (Or.inr hp.symm)

lemma zq84 (Φ : zq5) (x y : Fin (zqu Φ)) :
    (zq1n Φ).Adj x y ↔ zq64 Φ x.1 y.1 = true := Iff.rfl

lemma zq6e (Φ : zq5) (x y : ℕ) :
    zq64 Φ x y = true ↔
      let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
      let rowBase := n + 1; let clBase := rowBase + n * W
      (x = n ∧ y = 0) ∨
      (x < n ∧ (y = rowBase + x * W ∨ y = rowBase + x * W + (3 * m + 2))) ∨
      (1 ≤ y ∧ y ≤ n ∧
        (x = rowBase + (y - 1) * W ∨ x = rowBase + (y - 1) * W + (3 * m + 2))) ∨
      (zq2m Φ x y = true ∨ zq2m Φ y x = true) ∨
      (clBase ≤ y ∧ y < clBase + m ∧ rowBase ≤ x ∧ x < clBase ∧
        (((x - rowBase) % W = 3 * (y - clBase) + 2 ∧
            zqs Φ (y - clBase) ((x - rowBase) / W) true = true) ∨
         ((x - rowBase) % W = 3 * (y - clBase) + 3 ∧
            zqs Φ (y - clBase) ((x - rowBase) / W) false = true))) ∨
      (clBase ≤ x ∧ x < clBase + m ∧ rowBase ≤ y ∧ y < clBase ∧
        (((y - rowBase) % W = 3 * (x - clBase) + 3 ∧
            zqs Φ (x - clBase) ((y - rowBase) / W) true = true) ∨
         ((y - rowBase) % W = 3 * (x - clBase) + 2 ∧
            zqs Φ (x - clBase) ((y - rowBase) / W) false = true))) := by
  simp only [zq64, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc]

lemma zqbq {Φ : zq5} {a b : ℕ}
    (h : zq2m Φ a b = true) :
    Φ.numVars + 1 ≤ a ∧ a < (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) ∧
    Φ.numVars + 1 ≤ b ∧ b < (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) := by
  simp only [zq2m, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha1, ha2⟩, hmod⟩, hb⟩
  let W := 3 * Φ.clauses.length + 3; let off := a - (Φ.numVars + 1)
  have hq : off / W < Φ.numVars :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [off, W]; omega)
  have hdm := Nat.div_add_mod off W
  rw [mul_comm] at hdm
  have hmul : (off / W + 1) * W ≤ Φ.numVars * W := Nat.mul_le_mul_right W hq
  rw [Nat.add_one_mul] at hmul
  dsimp [off, W] at hdm hmul hmod
  exact ⟨ha1, ha2, by omega, by omega⟩

lemma zqaz {Φ : zq5} {i k z : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3)
    (h : zq2m Φ z (zq7 Φ i k hi hk).1 = true) :
    1 ≤ k ∧ z = (zq7 Φ i (k - 1) hi (by omega)).1 := by
  simp only [zq2m, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hzlo, _⟩, hmod⟩, hz1⟩
  have h1 : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst hk'
    have hi0 : 1 ≤ i := Nat.pos_of_ne_zero fun hiz ↦ by
      simp only [zq7, hiz, zero_mul, add_zero] at hz1; omega
    let W := 3 * Φ.clauses.length + 3
    have hmul : i * W = (i - 1) * W + W := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, Nat.add_one_mul]
    have hsub : z - (Φ.numVars + 1) = (i - 1) * W + (W - 1) := by
      dsimp [zq7, W] at hz1 hzlo hmul ⊢; omega
    have hm : (z - (Φ.numVars + 1)) % W = W - 1 := by
      rw [hsub, Nat.mul_comm (i - 1) W, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp [W] at hm hmod; omega
  exact ⟨h1, by dsimp [zq7] at hz1 ⊢; omega⟩

lemma zqh1 (Φ : zq5) {i : ℕ} (hi : i < Φ.numVars)
    {y : Fin (zqu Φ)} (h : (zq1n Φ).Adj (zq40 Φ i) y) :
    y = zq7 Φ i 0 hi ∨ y = zq7 Φ i (3 * Φ.clauses.length + 2) hi := by
  rw [zq84, zq6e] at h
  rcases h with ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨hy1, _, hx⟩ | hfs | ⟨_, _, hxlo, _⟩ | ⟨hxlo, _⟩
  · exfalso; dsimp [zq40] at hx; omega
  · rcases hy with hy | hy
    · left; exact Fin.ext (by dsimp [zq40, zq7] at hy ⊢; omega)
    · right; exact Fin.ext (by dsimp [zq40, zq7] at hy ⊢; exact hy)
  · exfalso; dsimp [zq40] at hx; rcases hx with hx | hx <;> omega
  · exfalso; rcases hfs with hfs | hfs <;>
      obtain ⟨hlo, _, _, _⟩ := zqbq hfs <;> dsimp [zq40] at * <;> omega
  · exfalso; dsimp [zq40] at hxlo; omega
  · exfalso; dsimp [zq40] at hxlo; omega

lemma zqcc (Φ : zq5) {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3) {y : Fin (zqu Φ)}
    (h : (zq1n Φ).Adj (zq7 Φ i k hi hk) y) :
    (y.1 = i + 1 ∧ (k = 0 ∨ k = 3 * Φ.clauses.length + 2)) ∨
    (k + 1 < 3 * Φ.clauses.length + 3 ∧ y.1 = (zq7 Φ i k hi hk).1 + 1) ∨
    (1 ≤ k ∧ y.1 + 1 = (zq7 Φ i k hi hk).1) ∨
    (∃ (j : ℕ) (hj : j < Φ.clauses.length), y = zq2a Φ j hj ∧
      ((k = 3 * j + 2 ∧ zqs Φ j i true = true) ∨
       (k = 3 * j + 3 ∧ zqs Φ j i false = true))) := by
  rcases zq47 Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [zq84, zq6e] at h
  rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hy1, hyn, hx⟩ | (hfs | hfs) |
      ⟨hc1, hc2, _, _, hcl⟩ | ⟨hc1, _⟩
  · exfalso; omega
  · exfalso; omega
  · left; rcases hx with hx | hx
    · rcases zq9i hk (by omega) (by dsimp [zq7] at hx; omega :
          i * (3 * Φ.clauses.length + 3) + k = (y.1 - 1) * (3 * Φ.clauses.length + 3) + 0)
        with ⟨ha, hb⟩; exact ⟨by omega, Or.inl hb⟩
    · rcases zq9i hk (by omega) (by dsimp [zq7] at hx; omega :
          i * (3 * Φ.clauses.length + 3) + k =
            (y.1 - 1) * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 2))
        with ⟨ha, hb⟩; exact ⟨by omega, Or.inr hb⟩
  · simp only [zq2m, Bool.and_eq_true, decide_eq_true_eq] at hfs
    right; left; rw [hmod] at hfs; exact ⟨hfs.1.2, hfs.2⟩
  · have hpr := zqaz hi hk hfs
    right; right; left; exact ⟨hpr.1, by dsimp [zq7] at hpr ⊢; omega⟩
  · right; right; right
    let j := y.1 - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3))
    refine ⟨j, by dsimp [j]; omega, Fin.ext (by dsimp [zq2a, j]; omega), ?_⟩
    rw [hdiv, hmod] at hcl; exact hcl
  · exfalso; omega

lemma zqho (Φ : zq5) {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3) {x : Fin (zqu Φ)}
    (h : (zq1n Φ).Adj x (zq7 Φ i k hi hk)) :
    (x.1 = i ∧ (k = 0 ∨ k = 3 * Φ.clauses.length + 2)) ∨
    (1 ≤ k ∧ x.1 + 1 = (zq7 Φ i k hi hk).1) ∨
    (k + 1 < 3 * Φ.clauses.length + 3 ∧ x.1 = (zq7 Φ i k hi hk).1 + 1) ∨
    (∃ (j : ℕ) (hj : j < Φ.clauses.length), x = zq2a Φ j hj ∧
      ((k = 3 * j + 3 ∧ zqs Φ j i true = true) ∨
       (k = 3 * j + 2 ∧ zqs Φ j i false = true))) := by
  rcases zq47 Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [zq84, zq6e] at h
  rcases h with ⟨_, hy⟩ | ⟨hxn, hy⟩ | ⟨hy1, _⟩ | (hfs | hfs) |
      ⟨hc1, _⟩ | ⟨hc1, hc2, _, _, hcl⟩
  · exfalso; omega
  · left; rcases hy with hy | hy
    · rcases zq9i hk (by omega) (by dsimp [zq7] at hy; omega :
          i * (3 * Φ.clauses.length + 3) + k = x.1 * (3 * Φ.clauses.length + 3) + 0)
        with ⟨ha, hb⟩; exact ⟨ha.symm, Or.inl hb⟩
    · rcases zq9i hk (by omega) (by dsimp [zq7] at hy; omega :
          i * (3 * Φ.clauses.length + 3) + k =
            x.1 * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 2))
        with ⟨ha, hb⟩; exact ⟨ha.symm, Or.inr hb⟩
  · exfalso; omega
  · have hpr := zqaz hi hk hfs
    right; left; exact ⟨hpr.1, by dsimp [zq7] at hpr ⊢; omega⟩
  · simp only [zq2m, Bool.and_eq_true, decide_eq_true_eq] at hfs
    right; right; left; rw [hmod] at hfs; exact ⟨hfs.1.2, hfs.2⟩
  · exfalso; omega
  · right; right; right
    let j := x.1 - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3))
    refine ⟨j, by dsimp [j]; omega, Fin.ext (by dsimp [zq2a, j]; omega), ?_⟩
    rw [hdiv, hmod] at hcl; exact hcl

lemma zqhy (Φ : zq5) {j : ℕ} (hj : j < Φ.clauses.length)
    {x : Fin (zqu Φ)} (h : (zq1n Φ).Adj x (zq2a Φ j hj)) :
    ∃ (i : Fin Φ.numVars),
      (x = zq7 Φ i.1 (3 * j + 2) i.2 ∧ zqs Φ j i.1 true = true) ∨
      (x = zq7 Φ i.1 (3 * j + 3) i.2 ∧ zqs Φ j i.1 false = true) := by
  rw [zq84, zq6e] at h
  rcases h with ⟨_, hy⟩ | ⟨hxn, hy⟩ | ⟨_, hyn, _⟩ | (hfs | hfs) |
      ⟨_, _, hlo, hhi, hcl⟩ | ⟨_, _, _, hyhi, _⟩
  · exfalso; dsimp [zq2a] at hy; omega
  · exfalso
    have hxW : x.1 * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 2) <
        Φ.numVars * (3 * Φ.clauses.length + 3) := by
      have h1 := Nat.mul_le_mul_right (3 * Φ.clauses.length + 3) hxn
      rw [Nat.add_one_mul] at h1; omega
    dsimp [zq2a] at hy; rcases hy with hy | hy <;> omega
  · exfalso; dsimp [zq2a] at hyn; omega
  · exfalso; obtain ⟨_, _, _, hb⟩ := zqbq hfs; dsimp [zq2a] at hb; omega
  · exfalso; obtain ⟨_, hb, _, _⟩ := zqbq hfs; dsimp [zq2a] at hb; omega
  · let W := 3 * Φ.clauses.length + 3; let offX := x.1 - (Φ.numVars + 1)
    have hjy : (zq2a Φ j hj).1 - ((Φ.numVars + 1) + Φ.numVars * W) = j := by
      dsimp [zq2a, W]; omega
    rw [hjy] at hcl
    have hi : offX / W < Φ.numVars :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [offX, W]; omega)
    have hdm : offX / W * W + offX % W = offX := by rw [mul_comm]; exact Nat.div_add_mod offX W
    dsimp only [offX, W] at hdm
    refine ⟨⟨offX / W, hi⟩, ?_⟩
    rcases hcl with ⟨hmod, hlit⟩ | ⟨hmod, hlit⟩
    · left; refine ⟨Fin.ext ?_, hlit⟩
      dsimp [zq7, offX, W]; rw [hmod] at hdm; omega
    · right; refine ⟨Fin.ext ?_, hlit⟩
      dsimp [zq7, offX, W]; rw [hmod] at hdm; omega
  · exfalso; dsimp [zq2a] at hyhi; omega

lemma zqbt (Φ : zq5) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j ≤ Φ.clauses.length) {y : Fin (zqu Φ)}
    (h : (zq1n Φ).Adj (zq7 Φ i (3 * j + 1) hi) y) :
    y = zq7 Φ i (3 * j) hi ∨ y = zq7 Φ i (3 * j + 2) hi := by
  rcases zqcc Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, _, _, ⟨hk, _⟩ | ⟨hk, _⟩⟩ <;> try omega
  · right; exact Fin.ext (by dsimp [zq7] at hy ⊢; omega)
  · left; exact Fin.ext (by dsimp [zq7] at hy ⊢; omega)

lemma zqg1 (Φ : zq5) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j ≤ Φ.clauses.length) {x : Fin (zqu Φ)}
    (h : (zq1n Φ).Adj x (zq7 Φ i (3 * j + 1) hi)) :
    x = zq7 Φ i (3 * j) hi ∨ x = zq7 Φ i (3 * j + 2) hi := by
  rcases zqho Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, _, _, ⟨hk, _⟩ | ⟨hk, _⟩⟩ <;> try omega
  · left; exact Fin.ext (by dsimp [zq7] at hx ⊢; omega)
  · right; exact Fin.ext (by dsimp [zq7] at hx ⊢; omega)

lemma zqe6 (Φ : zq5) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) {y : Fin (zqu Φ)}
    (h : (zq1n Φ).Adj (zq7 Φ i (3 * j + 2) hi) y) :
    y = zq7 Φ i (3 * j + 1) hi ∨ y = zq7 Φ i (3 * j + 3) hi ∨
      (y = zq2a Φ j hj ∧ zqs Φ j i true = true) := by
  rcases zqcc Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨j', hj', rfl, ⟨hk, hl⟩ | ⟨hk, _⟩⟩ <;> try omega
  · right; left; exact Fin.ext (by dsimp [zq7] at hy ⊢; omega)
  · left; exact Fin.ext (by dsimp [zq7] at hy ⊢; omega)
  · obtain rfl : j' = j := by omega
    right; right; exact ⟨Fin.ext (by simp [zq2a]), hl⟩

lemma zqeb (Φ : zq5) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) {y : Fin (zqu Φ)}
    (h : (zq1n Φ).Adj (zq7 Φ i (3 * j + 3) hi) y) :
    y = zq7 Φ i (3 * j + 2) hi ∨ y = zq7 Φ i (3 * j + 4) hi ∨
      (y = zq2a Φ j hj ∧ zqs Φ j i false = true) := by
  rcases zqcc Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨j', hj', rfl, ⟨hk, _⟩ | ⟨hk, hl⟩⟩ <;> try omega
  · right; left; exact Fin.ext (by dsimp [zq7] at hy ⊢; omega)
  · left; exact Fin.ext (by dsimp [zq7] at hy ⊢; omega)
  · obtain rfl : j' = j := by omega
    right; right; exact ⟨Fin.ext (by simp [zq2a]), hl⟩

lemma zqd4 {Φ : zq5} {σ : Equiv.Perm (Fin (zqu Φ))}
    (hadj : ∀ x, (zq1n Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i t : ℕ} (hi : i < Φ.numVars) (ht : t ≤ Φ.clauses.length)
    (h_in : σ.symm (zq7 Φ i (3 * t + 1) hi) ≠ zq7 Φ i (3 * t) hi)
    (h_out : σ (zq7 Φ i (3 * t + 1) hi) ≠ zq7 Φ i (3 * t) hi) : False := by
  have hs_out : σ (zq7 Φ i (3 * t + 1) hi) = zq7 Φ i (3 * t + 2) hi :=
    (zqbt Φ hi ht (hadj _)).resolve_left h_out
  have hs_in : σ.symm (zq7 Φ i (3 * t + 1) hi) = zq7 Φ i (3 * t + 2) hi :=
    (zqg1 Φ hi ht (by simpa using hadj (σ.symm _))).resolve_left h_in
  exact hno2 _ (by rw [hs_out, ← hs_in, σ.apply_symm_apply])

lemma zqco {Φ : zq5} {σ : Equiv.Perm (Fin (zqu Φ))}
    (hadj : ∀ x, (zq1n Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i t : ℕ} (hi : i < Φ.numVars) (ht : t ≤ Φ.clauses.length)
    (h_in : σ.symm (zq7 Φ i (3 * t + 1) hi) ≠ zq7 Φ i (3 * t + 2) hi)
    (h_out : σ (zq7 Φ i (3 * t + 1) hi) ≠ zq7 Φ i (3 * t + 2) hi) : False := by
  have hs_out : σ (zq7 Φ i (3 * t + 1) hi) = zq7 Φ i (3 * t) hi :=
    (zqbt Φ hi ht (hadj _)).resolve_right h_out
  have hs_in : σ.symm (zq7 Φ i (3 * t + 1) hi) = zq7 Φ i (3 * t) hi :=
    (zqg1 Φ hi ht (by simpa using hadj (σ.symm _))).resolve_right h_in
  exact hno2 _ (by rw [hs_out, ← hs_in, σ.apply_symm_apply])

lemma zqib (Φ : zq5) (σ : Equiv.Perm (Fin (zqu Φ)))
    (hadj : ∀ x, (zq1n Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i : ℕ} (hi : i < Φ.numVars)
    (hstart : σ (zq40 Φ i) = zq7 Φ i 0 hi) :
    ∀ (k : ℕ) (hk : k ≤ Φ.clauses.length),
      σ (zq7 Φ i (3 * k) hi (by omega)) = zq7 Φ i (3 * k + 1) hi (by omega) ∧
      ∀ j (hj : j < k),
        σ (zq7 Φ i (3 * j + 3) hi (by omega)) = zq7 Φ i (3 * j + 4) hi (by omega) := by
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨?_, fun j hj ↦ by omega⟩
    have h_out : σ (zq7 Φ i 1 hi) ≠ zq7 Φ i 0 hi := fun he ↦ by
      have := congrArg Fin.val (σ.injective (he.trans hstart.symm))
      dsimp [zq40, zq7] at this; omega
    have h0 : zq7 Φ i (3 * 0) hi (by omega) = zq7 Φ i 0 hi := Fin.ext (by dsimp [zq7])
    have h1 : zq7 Φ i (3 * 0 + 1) hi (by omega) = zq7 Φ i 1 hi := Fin.ext (by dsimp [zq7])
    rw [h0, h1]
    by_contra hne
    refine zqd4 hadj hno2 hi (Nat.zero_le _) (fun he ↦ hne ?_) (fun he ↦ h_out ?_)
    · rw [← he, σ.apply_symm_apply]
    · exact he
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hprev, hlt⟩
    have hjk : k < Φ.clauses.length := by omega
    have hsep : σ (zq7 Φ i (3 * k + 1) hi) = zq7 Φ i (3 * k + 2) hi :=
      (zqbt Φ hi (by omega) (hadj _)).resolve_left fun hp ↦ hno2 _ (by rw [hprev, hp])
    have h3 : zq7 Φ i (3 * (k + 1)) hi (by omega) = zq7 Φ i (3 * k + 3) hi :=
      Fin.ext (by dsimp [zq7]; omega)
    have h4 : zq7 Φ i (3 * (k + 1) + 1) hi (by omega) = zq7 Φ i (3 * k + 4) hi :=
      Fin.ext (by dsimp [zq7]; omega)
    have hv_eq : σ (zq7 Φ i (3 * k + 3) hi) = zq7 Φ i (3 * k + 4) hi := by
      rcases zqe6 Φ hi hjk (hadj _) with hs | hv | ⟨hc, _⟩
      · exact (hno2 _ (by rw [hsep, hs])).elim
      · rcases zqeb Φ hi hjk (hadj _) with hu | hnext | ⟨hcl, _⟩
        · exact (hno2 _ (by rw [hv, hu])).elim
        · exact hnext
        · exfalso
          refine zqd4 hadj hno2 hi (by omega : k + 1 ≤ Φ.clauses.length)
            (fun he ↦ ?_) (fun he ↦ ?_)
          · rw [h4, h3] at he
            have h1 : zq2a Φ k hjk = zq7 Φ i (3 * k + 4) hi := by
              rw [← hcl, ← he, σ.apply_symm_apply]
            have hlt :=
              (zq47 Φ hi (by omega : 3 * k + 4 < 3 * Φ.clauses.length + 3)).2.2.2
            have h2 := congrArg Fin.val h1; dsimp [zq2a] at h2; omega
          · rw [h4, h3] at he
            have h2 := congrArg Fin.val (σ.injective (he.trans hv.symm))
            dsimp [zq7] at h2; omega
      · rcases zqeb Φ hi hjk (hadj _) with hu | hnext | ⟨hcl, _⟩
        · have h2 := congrArg Fin.val (σ.injective (hu.trans hsep.symm))
          dsimp [zq7] at h2; omega
        · exact hnext
        · have h2 := congrArg Fin.val (σ.injective (hcl.trans hc.symm))
          dsimp [zq7] at h2; omega
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [h3, h4]; exact hv_eq
    · by_cases hjk' : j < k
      · exact hlt j hjk'
      · obtain rfl : j = k := by omega
        exact hv_eq

lemma zqi4 (Φ : zq5) (σ : Equiv.Perm (Fin (zqu Φ)))
    (hadj : ∀ x, (zq1n Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i : ℕ} (hi : i < Φ.numVars)
    (hstart : σ (zq40 Φ i) = zq7 Φ i (3 * Φ.clauses.length + 2) hi) :
    ∀ (d : ℕ) (hd : d ≤ Φ.clauses.length),
      σ (zq7 Φ i (3 * (Φ.clauses.length - d) + 2) hi (by omega)) =
        zq7 Φ i (3 * (Φ.clauses.length - d) + 1) hi (by omega) ∧
      ∀ j, Φ.clauses.length - d ≤ j → ∀ (hj2 : j < Φ.clauses.length),
        σ (zq7 Φ i (3 * j + 2) hi (by omega)) = zq7 Φ i (3 * j + 1) hi (by omega) := by
  intro d; induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    refine ⟨?_, fun _ hj1 hj2 ↦ by omega⟩
    have h_out : σ (zq7 Φ i (3 * Φ.clauses.length + 1) hi) ≠
        zq7 Φ i (3 * Φ.clauses.length + 2) hi := fun he ↦ by
      have := congrArg Fin.val (σ.injective (he.trans hstart.symm))
      dsimp [zq40, zq7] at this; omega
    by_contra hne
    refine zqco hadj hno2 hi le_rfl (fun he ↦ hne ?_) (fun he ↦ h_out he)
    rw [← he, σ.apply_symm_apply]
  | succ d ih =>
    intro hd
    rcases ih (by omega) with ⟨hnext, hge⟩
    let k := Φ.clauses.length - (d + 1)
    have hjk : k < Φ.clauses.length := by omega
    have h5d : zq7 Φ i (3 * (Φ.clauses.length - d) + 2) hi (by omega) =
        zq7 Φ i (3 * k + 5) hi (by omega) := Fin.ext (by dsimp [zq7, k]; omega)
    have h4d : zq7 Φ i (3 * (Φ.clauses.length - d) + 1) hi (by omega) =
        zq7 Φ i (3 * k + 4) hi (by omega) := Fin.ext (by dsimp [zq7, k]; omega)
    have hnext_eq : σ (zq7 Φ i (3 * k + 5) hi (by omega)) =
        zq7 Φ i (3 * k + 4) hi (by omega) := by
      rw [← h5d, ← h4d]; exact hnext
    have h4k : zq7 Φ i (3 * (k + 1) + 1) hi (by omega) = zq7 Φ i (3 * k + 4) hi (by omega) :=
      Fin.ext (by dsimp [zq7]; omega)
    have h3k : zq7 Φ i (3 * (k + 1)) hi (by omega) = zq7 Φ i (3 * k + 3) hi (by omega) :=
      Fin.ext (by dsimp [zq7]; omega)
    have h5k : zq7 Φ i (3 * (k + 1) + 2) hi (by omega) = zq7 Φ i (3 * k + 5) hi (by omega) :=
      Fin.ext (by dsimp [zq7]; omega)
    have hsep : σ (zq7 Φ i (3 * k + 4) hi (by omega)) =
        zq7 Φ i (3 * k + 3) hi (by omega) := by
      have had := zqbt Φ hi (by omega : k + 1 ≤ Φ.clauses.length)
        (hadj (zq7 Φ i (3 * (k + 1) + 1) hi (by omega)))
      rw [h4k, h3k, h5k] at had
      exact had.resolve_right fun h5 ↦ hno2 _ (by rw [hnext_eq, h5])
    have hu_eq : σ (zq7 Φ i (3 * k + 2) hi) = zq7 Φ i (3 * k + 1) hi := by
      rcases zqeb Φ hi hjk (hadj _) with hu | hs | ⟨hc, _⟩
      · rcases zqe6 Φ hi hjk (hadj _) with hprev | hv | ⟨hcl, _⟩
        · exact hprev
        · exact (hno2 _ (by rw [hu, hv])).elim
        · exfalso
          refine zqco hadj hno2 hi (by omega : k ≤ Φ.clauses.length)
            (fun he ↦ ?_) (fun he ↦ ?_)
          · have h1 : zq2a Φ k hjk = zq7 Φ i (3 * k + 1) hi := by
              rw [← hcl, ← he, σ.apply_symm_apply]
            have hlt :=
              (zq47 Φ hi (by omega : 3 * k + 1 < 3 * Φ.clauses.length + 3)).2.2.2
            have h2 := congrArg Fin.val h1; dsimp [zq2a] at h2; omega
          · have h2 := congrArg Fin.val (σ.injective (he.trans hu.symm))
            dsimp [zq7] at h2; omega
      · exact (hno2 _ (by rw [hsep, hs])).elim
      · rcases zqe6 Φ hi hjk (hadj _) with hprev | hv | ⟨hcl, _⟩
        · exact hprev
        · have h2 := congrArg Fin.val (σ.injective (hv.trans hsep.symm))
          dsimp [zq7] at h2; omega
        · have h2 := congrArg Fin.val (σ.injective (hcl.trans hc.symm))
          dsimp [zq7] at h2; omega
    refine ⟨hu_eq, fun j hj1 hj2 ↦ ?_⟩
    by_cases hjk' : k + 1 ≤ j
    · exact hge j (by omega) hj2
    · obtain rfl : j = k := by omega
      exact hu_eq

lemma zq9c (Φ : zq5)
    (h : zq15 Φ ∈ zq62) :
    Φ ∈ zq4y := by
  rw [zq4j] at h
  rw [zq77, zq5.zq9y]
  by_cases h0 : Φ.numVars = 0
  · by_cases hem : Φ.clauses.isEmpty
    · refine ⟨fun _ ↦ false, fun c hc ↦ ?_⟩
      have hnil : Φ.clauses = [] := List.isEmpty_iff.mp hem
      rw [hnil] at hc; cases hc
    · have hfalse : zq15 Φ = zq5g := by
        simp [zq3j, h0, hem]
      rw [hfalse] at h
      exact (zqbl (zq4j.mpr h)).elim
  · have hn : 1 ≤ Φ.numVars := Nat.pos_of_ne_zero h0
    rw [zq51 hn] at h
    have hN5 : 5 ≤ zqu Φ := zqeq hn
    have hham : (zq1n Φ).IsHamiltonian := h.2
    rw [Digraph.zq44 (by rw [Fintype.card_fin]; omega)] at hham
    rcases hham with ⟨e0, he0⟩
    let e : Fin (zqu Φ) ≃ Fin (zqu Φ) := (finCongr (Fintype.card_fin (zqu Φ)).symm).trans e0
    have : NeZero (zqu Φ) := ⟨by omega⟩
    let σ : Equiv.Perm (Fin (zqu Φ)) :=
      (e.symm.trans (Equiv.addRight (1 : Fin (zqu Φ)))).trans e
    have hσ_adj : ∀ x : Fin (zqu Φ), (zq1n Φ).Adj x (σ x) := by
      intro x
      have heq : x = e (e.symm x) := (e.apply_symm_apply x).symm
      have hsucc : σ x = e ⟨((e.symm x).1 + 1) % zqu Φ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [σ, Equiv.trans_apply, Equiv.coe_addRight]; congr 1; ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < zqu Φ)]
      rw [hsucc]; nth_rw 1 [heq]
      have hstep := he0 (finCongr (Fintype.card_fin (zqu Φ)).symm (e.symm x))
      have hmod :
          (((finCongr (Fintype.card_fin (zqu Φ)).symm (e.symm x)).1 + 1) %
            Fintype.card (Fin (zqu Φ))) =
          ((e.symm x).1 + 1) % zqu Φ := by
        simp [Fintype.card_fin]
      simpa [e, hmod] using hstep
    have hσ_no2 : ∀ x : Fin (zqu Φ), σ (σ x) ≠ x := fun x h2 ↦ by
      have h1 : e (e.symm x + 1 + 1) = e (e.symm x) := by
        simpa [σ, Equiv.trans_apply, Equiv.coe_addRight, Equiv.symm_apply_apply] using h2
      have hadd := e.injective h1
      have h2z : (1 + 1 : Fin (zqu Φ)) = 0 := by
        calc (1 + 1 : Fin (zqu Φ)) = (e.symm x + 1 + 1) - e.symm x := by
              symm; rw [add_assoc, add_sub_cancel_left]
          _ = e.symm x - e.symm x := by rw [hadd]
          _ = 0 := sub_self _
      have h3 : (1 + 1 : Fin (zqu Φ)).1 = 0 := congrArg Fin.val h2z
      have h2m : (1 + 1 : Fin (zqu Φ)).1 = 2 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < zqu Φ)]
      omega
    let τ : Fin Φ.numVars → Bool := fun i ↦ decide (σ (zq40 Φ i.1) = zq7 Φ i.1 0 i.2)
    refine ⟨τ, fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hcl_in := hσ_adj (σ.symm (zq2a Φ j hj))
    rw [σ.apply_symm_apply] at hcl_in
    rcases zqhy Φ hj hcl_in with ⟨i, ⟨hx, hlit⟩ | ⟨hx, hlit⟩⟩
    · have hσx : σ (zq7 Φ i.1 (3 * j + 2) i.2) = zq2a Φ j hj := by
        rw [← hx, σ.apply_symm_apply]
      have hτi : τ i = true := by
        by_contra htf
        have hfalse : τ i = false := Bool.eq_false_iff.mpr htf
        have hne_L : σ (zq40 Φ i.1) ≠ zq7 Φ i.1 0 i.2 := by simpa [τ] using hfalse
        have hR : σ (zq40 Φ i.1) = zq7 Φ i.1 (3 * Φ.clauses.length + 2) i.2 :=
          (zqh1 Φ i.2 (hσ_adj _)).resolve_left hne_L
        have hu_sep := (zqi4 Φ σ hσ_adj hσ_no2 i.2 hR Φ.clauses.length le_rfl).2 j
          (by omega) hj
        have hlt :=
          (zq47 Φ i.2 (by omega : 3 * j + 1 < 3 * Φ.clauses.length + 3)).2.2.2
        have hbad := congrArg Fin.val (hu_sep.symm.trans hσx)
        dsimp [zq2a] at hbad; omega
      have hlit' : zqs Φ j i.1 (τ i) = true := by simpa [hτi] using hlit
      exact zq90 Φ hj hlit'
    · have hσx : σ (zq7 Φ i.1 (3 * j + 3) i.2) = zq2a Φ j hj := by
        rw [← hx, σ.apply_symm_apply]
      have hτi : τ i = false := by
        cases hti : τ i
        · rfl
        · exfalso
          have hL : σ (zq40 Φ i.1) = zq7 Φ i.1 0 i.2 := by simpa [τ] using hti
          have hv_sep := (zqib Φ σ hσ_adj hσ_no2 i.2 hL Φ.clauses.length le_rfl).2 j hj
          have hlt :=
            (zq47 Φ i.2 (by omega : 3 * j + 4 < 3 * Φ.clauses.length + 3)).2.2.2
          have hbad := congrArg Fin.val (hv_sep.symm.trans hσx)
          dsimp [zq2a] at hbad; omega
      have hlit' : zqs Φ j i.1 (τ i) = true := by simpa [hτi] using hlit
      exact zq90 Φ hj hlit'

theorem zq7f (Φ : zq5) :
    zq15 Φ ∈ zq1r ↔
      Φ ∈ zq4y := by
  refine ⟨fun h ↦ zq9c Φ ?_,
    zq71 Φ⟩
  rw [zq39] at h
  exact zq4j.mpr ⟨by omega, h.2⟩

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma zq98 [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) ea Prod.fst := zq2p ea eb

lemma zq6v [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) eb Prod.snd := zq2n ea eb

lemma zqy [Finite αΓ] (b : β) :
    zq0 ea eb (fun _ ↦ b) := zq1z ea eb b

lemma zq20 {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp zq33

lemma zq3z {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp zq1u

lemma zq97 {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp zq31

lemma zqbz {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp zq45

lemma zqah {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp zq7k

lemma zqa9 {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp zq21

lemma zqag {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp zq49

lemma zq4o {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp zq38

end LocalCombinators

lemma zqb3 (I : Digraph.zq1g) (i j : Fin I.1) :
    (Digraph.zqo I)[i.1 * I.1 + j.1]'(by
        rw [Digraph.zq2v]; nlinarith [i.2, j.2]) =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.2]) =
        (f (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * I.1 + j.1 - (f a).length = k * I.1 + j.1 := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hres := haux (List.finRange I.1) i.1 (by simp)
  have hdef := Digraph.zqdr I
  simp only [hdef]; rw [hres]; simp [f]

lemma zq3h (pol : Bool) :
    zq0 (zq6 zqi (zq6 zq2 zq2))
      encodeBool (fun q : zq5 × ℕ × ℕ ↦ zqs q.1 q.2.1 q.2.2 pol) := by
  let enc := zq6 zqi (zq6 zq2 zq2)
  have hΦ :
      zq0 enc zqi (fun q : zq5 × ℕ × ℕ ↦ q.1) := zq98
  have hj : zq0 enc zq2 (fun q : zq5 × ℕ × ℕ ↦ q.2.1) :=
    zq6v.comp zq98
  have hi : zq0 enc zq2 (fun q : zq5 × ℕ × ℕ ↦ q.2.2) :=
    zq6v.comp zq6v
  have hΦj := hΦ.prodMk hj
  have h1 := (zq4o (hΦj.comp zq9s) hi).and
    ((hΦj.comp zq9t).zqdv (zqy pol))
  have h2 := (zq4o (hΦj.comp zq9v) hi).and
    ((hΦj.comp zq9p).zqdv (zqy pol))
  have h3 := (zq4o (hΦj.comp zq9q) hi).and
    ((hΦj.comp zq9u).zqdv (zqy pol))
  exact ((h1.or h2).or h3).of_eq fun ⟨_, _, _⟩ ↦ rfl

lemma zq7c :
    zq0 (zq6 zqi (zq6 zq2 zq2))
      encodeBool (fun q : zq5 × ℕ × ℕ ↦ zq2m q.1 q.2.1 q.2.2) := by
  let enc := zq6 zqi (zq6 zq2 zq2)
  have hΦ :
      zq0 enc zqi (fun q : zq5 × ℕ × ℕ ↦ q.1) := zq98
  have ha : zq0 enc zq2 (fun q : zq5 × ℕ × ℕ ↦ q.2.1) :=
    zq6v.comp zq98
  have hb : zq0 enc zq2 (fun q : zq5 × ℕ × ℕ ↦ q.2.2) :=
    zq6v.comp zq6v
  have hn := hΦ.comp zq2u
  have hm := hΦ.comp zq2g
  have hW := zq20 (zq3z (zqy 3) hm) (zqy 3)
  have hrowBase := zq20 hn (zqy 1)
  have hclBase := zq20 hrowBase (zq3z hn hW)
  exact ((((zqa9 hrowBase ha).and (zqag ha hclBase)).and
    (zqag (zq20 (zqah (zq97 ha hrowBase) hW) (zqy 1)) hW)).and
    (zq4o hb (zq20 ha (zqy 1)))).of_eq fun ⟨Φ, a, b⟩ ↦ by
      simp only [zq2m, Function.comp_apply]

lemma zqbp :
    zq0 (zq6 zqi (zq6 zq2 zq2))
      encodeBool (fun q : zq5 × ℕ × ℕ ↦ zq64 q.1 q.2.1 q.2.2) := by
  let enc := zq6 zqi (zq6 zq2 zq2)
  have hΦ :
      zq0 enc zqi (fun q : zq5 × ℕ × ℕ ↦ q.1) := zq98
  have hx : zq0 enc zq2 (fun q : zq5 × ℕ × ℕ ↦ q.2.1) :=
    zq6v.comp zq98
  have hy : zq0 enc zq2 (fun q : zq5 × ℕ × ℕ ↦ q.2.2) :=
    zq6v.comp zq6v
  have hn := hΦ.comp zq2u
  have hm := hΦ.comp zq2g
  have hW := zq20 (zq3z (zqy 3) hm) (zqy 3)
  have hrowBase := zq20 hn (zqy 1); have hclBase := zq20 hrowBase (zq3z hn hW)
  have hoffX := zq97 hx hrowBase; have hoffY := zq97 hy hrowBase
  have hjY := zq97 hy hclBase; have hjX := zq97 hx hclBase
  have hhubClose := (zq4o hx hn).and (zq4o hy (zqy 0))
  have h3m2 := zq20 (zq3z (zqy 3) hm) (zqy 2)
  have hhubToRow := (zqag hx hn).and
    ((zq4o hy (zq20 hrowBase (zq3z hx hW))).or (zq4o hy (zq20 (zq20 hrowBase (zq3z hx hW)) h3m2)))
  have hrowToHub := ((zqa9 (zqy 1) hy).and (zqa9 hy hn)).and
    ((zq4o hx (zq20 hrowBase (zq3z (zq97 hy (zqy 1)) hW))).or
      (zq4o hx (zq20 (zq20 hrowBase (zq3z (zq97 hy (zqy 1)) hW)) h3m2)))
  have hrowStep := zq7c.or
    ((hΦ.prodMk (hy.prodMk hx)).comp zq7c)
  have hlitPosY := (hΦ.prodMk (hjY.prodMk (zqbz hoffX hW))).comp
    (zq3h true)
  have hlitNegY := (hΦ.prodMk (hjY.prodMk (zqbz hoffX hW))).comp
    (zq3h false)
  have hrowToCl := ((((zqa9 hclBase hy).and (zqag hy (zq20 hclBase hm))).and
      (zqa9 hrowBase hx)).and (zqag hx hclBase)).and
    (((zq4o (zqah hoffX hW) (zq20 (zq3z (zqy 3) hjY) (zqy 2))).and hlitPosY).or
      ((zq4o (zqah hoffX hW) (zq20 (zq3z (zqy 3) hjY) (zqy 3))).and hlitNegY))
  have hlitPosX := (hΦ.prodMk (hjX.prodMk (zqbz hoffY hW))).comp
    (zq3h true)
  have hlitNegX := (hΦ.prodMk (hjX.prodMk (zqbz hoffY hW))).comp
    (zq3h false)
  have hclToRow := ((((zqa9 hclBase hx).and (zqag hx (zq20 hclBase hm))).and
      (zqa9 hrowBase hy)).and (zqag hy hclBase)).and
    (((zq4o (zqah hoffY hW) (zq20 (zq3z (zqy 3) hjX) (zqy 3))).and hlitPosX).or
      ((zq4o (zqah hoffY hW) (zq20 (zq3z (zqy 3) hjX) (zqy 2))).and hlitNegX))
  exact (((((hhubClose.or hhubToRow).or hrowToHub).or hrowStep).or hrowToCl).or hclToRow).of_eq
    fun ⟨Φ, x, y⟩ ↦ by simp only [zq64, Function.comp_apply]

lemma zq65 :
    zq0 zqi Digraph.zqo
      zq2t := by
  let enc := zq6 zqi zq2
  have hΦ : zq0 enc zqi (fun q : zq5 × ℕ ↦ q.1) := zq98
  have hk : zq0 enc zq2 (fun q : zq5 × ℕ ↦ q.2) := zq6v
  have hm := zq2g
  have hn := zq2u
  have hN0 : zq0 zqi zq2
      (fun Φ ↦ (zq2t Φ).1) :=
    zq20 (zq20 (zq20 hn (zqy 1)) (zq3z hn (zq20 (zq3z (zqy 3) hm) (zqy 3)))) hm
  have hN := hΦ.comp hN0
  have hentry :=
    (hΦ.prodMk ((zqbz hk hN).prodMk (zqah hk hN))).comp zqbp
  refine ((zq3z hN0 hN0).zqcz hentry).zqcl fun Φ ↦ ?_
  let I := zq2t Φ
  have hI1 : I.1 = zqu Φ := rfl
  have hpos : 0 < I.1 := by rw [hI1, zq8s]; omega
  refine List.ext_getElem
      (by simp only [Digraph.zq2v, List.length_map, List.length_range])
      fun k hk1 _ ↦ ?_
  rw [Digraph.zq2v] at hk1
  let u : Fin I.1 := ⟨k / I.1, Nat.div_lt_of_lt_mul hk1⟩
  let v : Fin I.1 := ⟨k % I.1, Nat.mod_lt k hpos⟩
  have hmul : u.1 * I.1 + v.1 = k := by
    dsimp [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k I.1
  have hget := zqb3 I u v
  simp only [hmul] at hget
  rw [hget]
  simp only [List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Function.comp_apply]
  change (zq64 Φ (k / I.1) (k % I.1) = true) ↔ (zq64 Φ (k / I.1) (k % I.1) = true)
  rfl

theorem zq6p :
    zq0 zqi Digraph.zqo
      zq15 := by
  have h0 := zq4o zq2u (zqy 0)
  have hm0 := zq4o zq2g (zqy 0)
  have hbase := zq0.ite hm0
    (zqy (eb := Digraph.zqo) zq4u)
    (zqy (eb := Digraph.zqo) zq5g)
  refine (zq0.ite h0 hbase
    zq65).of_eq fun Φ ↦ ?_
  by_cases hn0 : Φ.numVars = 0
  · by_cases hm : Φ.clauses.length = 0
    · have hem : Φ.clauses.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr hm
      simp [zq3j, hn0, hm, hem]
    · have hem : Φ.clauses.isEmpty = false :=
        Bool.eq_false_iff.mpr (fun h ↦ hm (List.isEmpty_iff_length_eq_zero.mp h))
      simp [zq3j, hn0, hm, hem]
  · have hn1 : 1 ≤ Φ.numVars := Nat.pos_of_ne_zero hn0
    rw [zq51 hn1]
    simp [hn0]

theorem zq5d :
    zq1i zqi Digraph.zqo
      zq4y zq1r :=
  zq85.mpr
    ⟨zq15, zq6p,
      fun Φ ↦ (zq7f Φ).symm⟩

end Computability

end

end PLM55

section PLM900

namespace zqi6

open Turing Computability

section Restrict

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def zq55 : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ zq55 q
  | .peek _ _ q => zq55 q
  | .pop _ _ q => zq55 q
  | .load _ q => zq55 q
  | .branch _ q₁ q₂ => zq55 q₁ ∪ zq55 q₂
  | .goto _ => ∅
  | .halt => ∅

theorem zqgd [Finite σ] (q : TM2.Stmt Γ Λ σ) : (zq55 q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

abbrev RΓ (P : ∀ k, Γ k → Prop) : K → Type := fun k => {x : Γ k // P k x}

def zq5h (P : ∀ k, Γ k → Prop) :
    (q : TM2.Stmt Γ Λ σ) → (∀ s ∈ zq55 q, P s.1 s.2) → TM2.Stmt (RΓ P) Λ σ
  | .push k f q, h => .push k (fun v => ⟨f v, h ⟨k, f v⟩ (Or.inl ⟨v, rfl⟩)⟩)
      (zq5h P q (fun s hs => h s (Or.inr hs)))
  | .peek k f q, h => .peek k (fun v o => f v (o.map Subtype.val)) (zq5h P q h)
  | .pop k f q, h => .pop k (fun v o => f v (o.map Subtype.val)) (zq5h P q h)
  | .load a q, h => .load a (zq5h P q h)
  | .branch c q₁ q₂, h => .branch c (zq5h P q₁ (fun s hs => h s (Or.inl hs)))
      (zq5h P q₂ (fun s hs => h s (Or.inr hs)))
  | .goto l, _ => .goto l
  | .halt, _ => .halt

def zq6c (P : ∀ k, Γ k → Prop) (c : TM2.Cfg (RΓ P) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, fun k => (c.stk k).map Subtype.val⟩

theorem zqem (P : ∀ k, Γ k → Prop) : Function.Injective (zq6c (Λ := Λ) (σ := σ) P) := by
  intro c d h
  rcases c with ⟨l, v, S⟩
  rcases d with ⟨l', v', S'⟩
  simp only [zq6c, TM2.Cfg.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1; subst h2
  have : S = S' := funext fun k =>
    List.map_injective_iff.mpr Subtype.val_injective (congrFun h3 k)
  subst this; rfl

theorem zqi0 [DecidableEq K] (P : ∀ k, Γ k → Prop) (q : TM2.Stmt Γ Λ σ)
    (h : ∀ s ∈ zq55 q, P s.1 s.2) (v : σ) (S : ∀ k, List (RΓ P k)) :
    TM2.stepAux q v (fun k => (S k).map Subtype.val) =
      zq6c P (TM2.stepAux (zq5h P q h) v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, zq5h]
    rw [← ih]
    congr 1
    funext j
    rw [Function.apply_update (fun i (x : List (RΓ P i)) => x.map Subtype.val)]
    rfl
  | peek k f q ih =>
    simp only [TM2.stepAux, zq5h]
    rw [List.head?_map]
    exact ih h _ S
  | pop k f q ih =>
    simp only [TM2.stepAux, zq5h]
    rw [List.head?_map, ← ih h _ (Function.update S k (S k).tail)]
    congr 1
    funext j
    rw [Function.apply_update (fun i (x : List (RΓ P i)) => x.map Subtype.val)]
    simp [List.map_tail]
  | load a q ih =>
    simp only [TM2.stepAux, zq5h]
    exact ih h _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, zq5h]
    cases c v
    · exact ih₂ _ _ _
    · exact ih₁ _ _ _
  | goto l => rfl
  | halt => rfl

theorem zqj1 [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ zq55 (m l), P s.1 s.2) (c : TM2.Cfg (RΓ P) Λ σ) :
    TM2.step m (zq6c P c) = (TM2.step (fun l => zq5h P (m l) (hm l)) c).map (zq6c P) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · simp only [TM2.step, zq6c, Option.map_some]
    exact congrArg some (zqi0 P (m l) (hm l) v S)

theorem zqhu [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ zq55 (m l), P s.1 s.2) (n : ℕ) (c : TM2.Cfg (RΓ P) Λ σ) :
    (flip bind (TM2.step m))^[n] (some (zq6c P c)) =
      ((flip bind (TM2.step (fun l => zq5h P (m l) (hm l))))^[n] (some c)).map (zq6c P) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    change (flip bind (TM2.step m))^[n] (TM2.step m (zq6c P c)) =
      ((flip bind (TM2.step (fun l => zq5h P (m l) (hm l))))^[n]
        (TM2.step (fun l => zq5h P (m l) (hm l)) c)).map (zq6c P)
    rw [zqj1 P m hm c]
    rcases TM2.step (fun l => zq5h P (m l) (hm l)) c with _ | c'
    · simp only [Option.map_none]
      clear ih
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ihn
    · exact ih c'

end Restrict

def zq9g (tm : FinTM2) : ∀ k, tm.Γ k → Prop :=
  fun k x => k = tm.k₀ ∨ k = tm.k₁ ∨ (⟨k, x⟩ : Σ k, tm.Γ k) ∈ ⋃ l, zq55 (tm.m l)

theorem zqdp (tm : FinTM2) (l : tm.Λ) : ∀ s ∈ zq55 (tm.m l), zq9g tm s.1 s.2 :=
  fun s hs => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, hs⟩))

noncomputable abbrev zq2h (tm : FinTM2) : FinTM2 :=
  letI := tm.kDecidableEq
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  letI : Fintype (RΓ (zq9g tm) tm.k₀) := by letI := tm.Γk₀Fin; exact Fintype.ofFinite _
  { K := tm.K, k₀ := tm.k₀, k₁ := tm.k₁, Γ := RΓ (zq9g tm), Λ := tm.Λ, main := tm.main,
    σ := tm.σ, initialState := tm.initialState,
    m := fun l => zq5h (zq9g tm) (tm.m l) (zqdp tm l) }

theorem zqev (tm : FinTM2) [Finite (tm.Γ tm.k₁)] (k : tm.K) :
    Finite ((zq2h tm).Γ k) := by
  letI := tm.σFin
  letI := tm.ΛFin
  change Finite {x : tm.Γ k // zq9g tm k x}
  by_cases h0 : k = tm.k₀
  · subst h0
    letI := tm.Γk₀Fin
    exact Subtype.finite
  by_cases h1 : k = tm.k₁
  · subst h1
    exact Subtype.finite
  have hfin : (⋃ l, zq55 (tm.m l)).Finite := Set.finite_iUnion fun l => zqgd _
  have : Finite (⋃ l, zq55 (tm.m l)) := hfin.to_subtype
  refine Finite.of_injective
    (fun x : {x : tm.Γ k // zq9g tm k x} =>
      (⟨⟨k, x.1⟩, (x.2.resolve_left h0).resolve_left h1⟩ : (⋃ l, zq55 (tm.m l)))) ?_
  intro x y hxy
  have := congrArg (fun z : (⋃ l, zq55 (tm.m l)) => z.1) hxy
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact Subtype.ext this

theorem zqfh (tm : FinTM2) (L : List ((zq2h tm).Γ (zq2h tm).k₀)) :
    zq6c (zq9g tm) (initList (zq2h tm) L) = initList tm (L.map Subtype.val) := by
  letI := tm.kDecidableEq
  change (⟨some tm.main, tm.initialState, fun k => ((initList (zq2h tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨some tm.main, tm.initialState, (initList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change List.map Subtype.val (dite (k = tm.k₀) _ _) = dite (k = tm.k₀) _ _
  by_cases hk : k = tm.k₀
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

theorem zqfe (tm : FinTM2) (L : List ((zq2h tm).Γ (zq2h tm).k₁)) :
    zq6c (zq9g tm) (haltList (zq2h tm) L) = haltList tm (L.map Subtype.val) := by
  letI := tm.kDecidableEq
  change (⟨none, tm.initialState, fun k => ((haltList (zq2h tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨none, tm.initialState, (haltList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change List.map Subtype.val (dite (k = tm.k₁) _ _) = dite (k = tm.k₁) _ _
  by_cases hk : k = tm.k₁
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

theorem zqiq {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) :
    ∃ M' : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M'.tm.Γ k) := by
  let tm := M.tm
  haveI : Finite (tm.Γ tm.k₁) := Finite.of_equiv _ M.outputAlphabet.symm
  let inA : (zq2h tm).Γ (zq2h tm).k₀ ≃ αΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inl rfl)).trans M.inputAlphabet
  let outA : (zq2h tm).Γ (zq2h tm).k₁ ≃ βΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inr (Or.inl rfl))).trans M.outputAlphabet
  refine ⟨⟨⟨zq2h tm, inA, outA⟩, M.time, fun a => ?_⟩, zqev tm⟩
  have hM := M.outputsFun a
  have hin : (List.map inA.invFun (ea a)).map Subtype.val = List.map M.inputAlphabet.invFun (ea a) := by
    simp only [List.map_map]; rfl
  have hout : (List.map outA.invFun (eb (f a))).map Subtype.val =
      List.map M.outputAlphabet.invFun (eb (f a)) := by
    simp only [List.map_map]; rfl
  letI := tm.kDecidableEq
  have hiter := zqhu (zq9g tm) tm.m (zqdp tm) hM.steps (initList (zq2h tm) (List.map inA.invFun (ea a)))
  rw [zqfh, hin] at hiter
  have hev := hM.evals_in_steps
  change (flip bind (TM2.step tm.m))^[hM.steps] (some (initList tm _)) = _ at hev
  rw [hiter] at hev
  refine ⟨⟨hM.steps, ?_⟩, hM.steps_le_m⟩
  change (flip bind (TM2.step (fun l => zq5h (zq9g tm) (tm.m l) (zqdp tm l))))^[hM.steps]
    (some (initList (zq2h tm) (List.map inA.invFun (ea a)))) =
    some (haltList (zq2h tm) (List.map outA.invFun (eb (f a))))
  have hh : Option.map (haltList tm) (some (List.map M.outputAlphabet.invFun (eb (f a)))) =
      Option.map (zq6c (zq9g tm)) (some (haltList (zq2h tm) (List.map outA.invFun (eb (f a))))) := by
    change some (haltList tm _) = some (zq6c (zq9g tm) (haltList (zq2h tm) _))
    rw [zqfe, hout]
    rfl
  exact Option.map_injective (zqem (zq9g tm)) (hev.trans hh)

end zqi6

namespace zqgi

open Turing Computability

theorem zqd2 {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : zq0 ea eb f) : OMA.S_mo_314508.PolyTime ea eb f := by
  obtain ⟨M⟩ := h
  exact zqi6.zqiq M

theorem zqfs {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : OMA.S_mo_314508.PolyTime ea eb f) : zq0 ea eb f :=
  let ⟨M, _⟩ := h; ⟨M⟩

theorem zqgh :
    zq0 (zq6 (id : List Bool → List Bool) (id : List Bool → List Bool))
      OMA.S_mo_314508.encodePair id := by
  have h1 : zq0 (zq6 (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.fst := zq2p _ _
  have h2 : zq0 (zq6 (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.snd := zq2n _ _
  have hlen : zq0 (zq6 (id : List Bool → List Bool) (id : List Bool → List Bool))
      zq2 (fun p : List Bool × List Bool => p.1.length) :=
    h1.comp (zq1b (id : List Bool → List Bool))
  have hrep := zqcr.Computability.zqcw hlen
    (zq1z _ encodeBool true)
  have hf := zqcr.Computability.zq8n
    (zqcr.Computability.zq8n
      (zqcr.Computability.zq8n hrep
        (zq1z _ (id : List Bool → List Bool) [false])) h1) h2
  exact hf.zqcl fun p => rfl

theorem zqeh {P : List Bool → Prop} (h : OMA.S_mo_314508.InNP P) :
    Computability.InNP (id : List Bool → List Bool) {x | P x} := by
  obtain ⟨bound, verify, hV, hiff⟩ := h
  refine ⟨bound, verify, ?_, fun x => hiff x⟩
  have hV' : zq0 OMA.S_mo_314508.encodePair encodeBool verify := zqfs hV
  exact (zqgh.comp hV').of_eq fun p => rfl

theorem zqej {L : List Bool → Prop}
    (h : zq1i zqi (id : List Bool → List Bool) zq4y
      {x | L x}) : OMA.S_mo_314508.NPHard L := by
  intro P hP
  obtain ⟨f, hf, hfL⟩ := (zq8f (zqeh hP)).trans h
  exact ⟨f, zqd2 hf, fun x => hfL x⟩

end zqgi

end PLM900

section PLM901

namespace zq4d

open SimpleGraph

theorem zq4g {L : ℕ} [NeZero L] (hL : 2 ≤ L) : (1 : Fin L).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

theorem zq8a {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (F : Fin L → V) (hF : Function.Injective F) (hadj : ∀ i, G.Adj (F i) (F (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨F, fun {u v} huv => ?_⟩, hF⟩⟩
  rcases (cycleGraph_adj').mp huv with h | h
  · have h1 : u - v = 1 := Fin.ext (h.trans (zq4g hL).symm)
    rw [sub_eq_iff_eq_add.mp h1, add_comm]
    exact (hadj v).symm
  · have h1 : v - u = 1 := Fin.ext (h.trans (zq4g hL).symm)
    rw [sub_eq_iff_eq_add.mp h1, add_comm]
    exact hadj u

theorem zq6f {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (h : cycleGraph L ⊑ G) :
    ∃ F : Fin L → V, Function.Injective F ∧ ∀ i, G.Adj (F i) (F (i + 1)) := by
  obtain ⟨c⟩ := h
  refine ⟨c, c.injective, fun i => c.toHom.map_adj ?_⟩
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left]
  exact zq4g hL

theorem zqgc {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_mo_314508.HasNearlyEqualCyclePair G ↔
      ∃ L, 3 ≤ L ∧ cycleGraph L ⊑ G ∧ cycleGraph (L + 1) ⊑ G := by
  constructor
  · rintro ⟨u, v, c, d, hc, hd, hlen⟩
    have h3 := hc.three_le_length
    exact ⟨c.length, h3, (cycleGraph_isContained_iff (by omega)).mpr ⟨u, c, hc, rfl⟩,
      (cycleGraph_isContained_iff (by omega)).mpr ⟨v, d, hd, hlen⟩⟩
  · rintro ⟨L, hL, h1, h2⟩
    obtain ⟨u, c, hc, hcl⟩ := (cycleGraph_isContained_iff (by omega)).mp h1
    obtain ⟨v, d, hd, hdl⟩ := (cycleGraph_isContained_iff (by omega)).mp h2
    exact ⟨u, v, c, d, hc, hd, by omega⟩

theorem zqf2 {L : ℕ} [NeZero L] (k : ℕ) (hk : k + 1 < L) :
    (⟨k + 1, hk⟩ : Fin L) = (⟨k, by omega⟩ : Fin L) + 1 := by
  ext
  rw [Fin.val_add, zq4g (by omega), Nat.mod_eq_of_lt hk]

theorem zqgs {L : ℕ} [NeZero L] (F : Fin L → ℕ) (P : ℕ → Prop) (R : ℕ → ℕ → Prop)
    (hR : ∀ x y, R x y → P x → P y) (hadj : ∀ i, R (F i) (F (i + 1))) (h0 : P (F 0)) :
    ∀ i, P (F i) := by
  have key : ∀ k (hk : k < L), P (F ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact h0
    | succ k ih =>
      intro hk
      rw [zqf2 k hk]
      exact hR _ _ (hadj _) (ih (by omega))
  intro i
  exact key i.1 i.2

def zq6s (n : ℕ) (A : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  x ≠ y ∧
  ((x < 4 * n ∧ y < 4 * n ∧ x / 4 = y / 4 ∧ (x + 1 = y ∨ y + 1 = x)) ∨
   (x < 4 * n ∧ y < 4 * n ∧ x / 4 ≠ y / 4 ∧
      ((x % 4 = 3 ∧ y % 4 = 0 ∧ A (x / 4) (y / 4)) ∨ (y % 4 = 3 ∧ x % 4 = 0 ∧ A (y / 4) (x / 4)))) ∨
   (4 * n ≤ x ∧ 4 * n ≤ y ∧ x ≤ 8 * n ∧ y ≤ 8 * n ∧
      (x + 1 = y ∨ y + 1 = x ∨ (x = 4 * n ∧ y = 8 * n) ∨ (y = 4 * n ∧ x = 8 * n))))

theorem zqc3 {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : zq6s n A x y) : zq6s n A y x := by
  rcases h with ⟨hne, ⟨h1, h2, h3, h4 | h4⟩ | ⟨h1, h2, h3, ⟨a, b, c⟩ | ⟨a, b, c⟩⟩ | ⟨h1, h2, h3, h4, h5⟩⟩
  · exact ⟨Ne.symm hne, Or.inl ⟨h2, h1, h3.symm, Or.inr h4⟩⟩
  · exact ⟨Ne.symm hne, Or.inl ⟨h2, h1, h3.symm, Or.inl h4⟩⟩
  · exact ⟨Ne.symm hne, Or.inr (Or.inl ⟨h2, h1, Ne.symm h3, Or.inr ⟨a, b, c⟩⟩)⟩
  · exact ⟨Ne.symm hne, Or.inr (Or.inl ⟨h2, h1, Ne.symm h3, Or.inl ⟨a, b, c⟩⟩)⟩
  · refine ⟨Ne.symm hne, Or.inr (Or.inr ⟨h2, h1, h4, h3, ?_⟩)⟩
    rcases h5 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2⟩))

def zqc4 (n : ℕ) (A : ℕ → ℕ → Prop) : SimpleGraph (Fin (8 * n + 1)) where
  Adj x y := zq6s n A x.1 y.1
  symm := ⟨fun _ _ h => zqc3 h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem zqj2 {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : zq6s n A x y) (hx : x < 4 * n) :
    y < 4 * n := by
  rcases h with ⟨_, ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩⟩ <;> omega

theorem zqiy {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : zq6s n A x y) (hx : 4 * n ≤ x) :
    4 * n ≤ y := by
  rcases h with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩⟩ <;> omega

theorem zqf5 {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : zq6s n A x y) (hx : x < 4 * n) :
    (y % 2 = 0 ↔ x % 2 = 1) := by
  rcases h with ⟨_, ⟨_, _, _, h4⟩ | ⟨_, _, _, ⟨a, b, _⟩ | ⟨a, b, _⟩⟩ | ⟨h1, _⟩⟩ <;> omega

theorem zqh8 {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : zq6s n A x y) (hx : 4 * n ≤ x) :
    4 * n ≤ y ∧ y ≤ 8 * n ∧ x ≤ 8 * n ∧
      (x + 1 = y ∨ y + 1 = x ∨ (x = 4 * n ∧ y = 8 * n) ∨ (y = 4 * n ∧ x = 8 * n)) := by
  rcases h with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, h3, h4, h5⟩⟩
  · omega
  · omega
  · exact ⟨h2, h4, h3, h5⟩

theorem zqbo {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : zq6s n A x y) (hx : x < 4 * n)
    (hm : x % 4 = 1 ∨ x % 4 = 2) : y / 4 = x / 4 ∧ (y + 1 = x ∨ x + 1 = y) := by
  rcases h with ⟨_, ⟨_, _, h3, h4 | h4⟩ | ⟨_, _, _, ⟨a, b, _⟩ | ⟨a, b, _⟩⟩ | ⟨h1, _⟩⟩ <;> omega

theorem zqhv {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : zq6s n A x y) (hx : x < 4 * n)
    (h3 : x % 4 = 3) : y + 1 = x ∨ (y / 4 ≠ x / 4 ∧ y % 4 = 0 ∧ A (x / 4) (y / 4)) := by
  rcases h with ⟨_, ⟨_, _, h3', h4 | h4⟩ | ⟨_, _, hne, ⟨a, b, c⟩ | ⟨a, b, c⟩⟩ | ⟨h1, _⟩⟩
  · omega
  · left; omega
  · exact Or.inr ⟨Ne.symm hne, b, c⟩
  · omega
  · omega

theorem zq5u {L : ℕ} [NeZero L] (i : Fin L) : i - 1 + 1 = i := sub_add_cancel i 1

theorem zq7w {L : ℕ} [NeZero L] (hL : 3 ≤ L) (i : Fin L) : i - 1 ≠ i + 1 := by
  intro h
  have h2 : (2 : Fin L) = 0 := by
    have : (i + 1) - (i - 1) = 0 := by rw [h, sub_self]
    have e : (i + 1) - (i - 1) = 1 + 1 := by abel
    rw [e] at this
    have h11 : (1 : Fin L) + 1 = 2 := by
      ext; rw [Fin.val_add, zq4g (by omega)]
      simp [Nat.mod_eq_of_lt (by omega : 2 < L)]
    rw [h11] at this; exact this
  have := congrArg Fin.val h2
  simp [Nat.mod_eq_of_lt (by omega : 2 < L)] at this

theorem zqha {n L : ℕ} [NeZero L] {A : ℕ → ℕ → Prop} (F : Fin L → ℕ)
    (hadj : ∀ i, zq6s n A (F i) (F (i + 1))) (hB : ∀ i, F i < 4 * n) : L % 2 = 0 := by
  have key : ∀ k (hk : k < L), F ⟨k, hk⟩ % 2 = (F 0 + k) % 2 := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := zqf5 (hadj ⟨k, by omega⟩) (hB _)
      rw [← zqf2 k hk] at h2
      omega
  have hL : 0 < L := Nat.pos_of_neZero L
  have hlast : (⟨L - 1, by omega⟩ : Fin L) + 1 = 0 := by
    ext
    rw [Fin.val_add]
    by_cases h1 : L = 1
    · subst h1; simp
    · rw [zq4g (by omega)]; simp [Nat.sub_add_cancel hL]
  have h2 := zqf5 (hadj ⟨L - 1, by omega⟩) (hB _)
  rw [hlast] at h2
  have h3 := key (L - 1) (by omega)
  omega

theorem zqj8 {n L : ℕ} (F : Fin L → ℕ) (hinj : Function.Injective F) (hB : ∀ i, F i < 4 * n) :
    L ≤ 4 * n := by
  have := Fintype.card_le_of_injective (fun i : Fin L => (⟨F i, hB i⟩ : Fin (4 * n)))
    (fun i j h => hinj (congrArg Fin.val h))
  simpa using this

theorem zqh6 {n L : ℕ} [NeZero L] (hL : 3 ≤ L) {A : ℕ → ℕ → Prop} (F : Fin L → ℕ)
    (hinj : Function.Injective F) (hadj : ∀ i, zq6s n A (F i) (F (i + 1)))
    (hC : ∀ i, 4 * n ≤ F i) : L = 4 * n + 1 := by
  have hle : ∀ i, F i ≤ 8 * n := fun i => (zqh8 (hadj i) (hC i)).2.2.1
  have hsucc : ∀ i, ∃ j, F j = (if F i = 8 * n then 4 * n else F i + 1) := by
    intro i
    have ha := zqh8 (zqc3 (by simpa only [zq5u] using hadj (i - 1))) (hC i)
    have hb := zqh8 (hadj i) (hC i)
    have hne : F (i - 1) ≠ F (i + 1) := fun h => zq7w hL i (hinj h)
    by_cases h8 : F i = 8 * n
    · rw [if_pos h8]
      by_cases hA : F (i - 1) = 4 * n
      · exact ⟨i - 1, hA⟩
      · exact ⟨i + 1, by omega⟩
    · rw [if_neg h8]
      by_cases hA : F (i - 1) = F i + 1
      · exact ⟨i - 1, hA⟩
      · exact ⟨i + 1, by omega⟩
  have hreach : ∀ k, ∃ j, F j = 4 * n + (F 0 - 4 * n + k) % (4 * n + 1) := by
    intro k
    induction k with
    | zero => exact ⟨0, by have := hC 0; have := hle 0; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨j', hj'⟩ := hsucc j
      refine ⟨j', ?_⟩
      rw [hj'] 
      have hm : (F 0 - 4 * n + (k + 1)) % (4 * n + 1) =
          ((F 0 - 4 * n + k) % (4 * n + 1) + 1) % (4 * n + 1) := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hm]
      have hr := Nat.mod_lt (F 0 - 4 * n + k) (show 4 * n + 1 > 0 by omega)
      split_ifs with h8
      · rw [hj] at h8
        have : (F 0 - 4 * n + k) % (4 * n + 1) = 4 * n := by omega
        rw [this, show 4 * n + 1 = 4 * n + 1 from rfl, Nat.mod_self]; omega
      · rw [hj] at h8 ⊢
        rw [Nat.mod_eq_of_lt (by omega : (F 0 - 4 * n + k) % (4 * n + 1) + 1 < 4 * n + 1)]
        omega
  have hsurj : Function.Surjective (fun i : Fin L => (⟨F i - 4 * n, by have := hle i; omega⟩ : Fin (4 * n + 1))) := by
    intro y
    obtain ⟨j, hj⟩ := hreach (y.1 + (4 * n + 1) - (F 0 - 4 * n))
    refine ⟨j, Fin.ext ?_⟩
    simp only
    have h0 := hle 0
    have hy := y.2
    have : (F 0 - 4 * n + (y.1 + (4 * n + 1) - (F 0 - 4 * n))) % (4 * n + 1) = y.1 := by
      rw [show F 0 - 4 * n + (y.1 + (4 * n + 1) - (F 0 - 4 * n)) = y.1 + (4 * n + 1) by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    omega
  have hinj' : Function.Injective (fun i : Fin L => (⟨F i - 4 * n, by have := hle i; omega⟩ : Fin (4 * n + 1))) := by
    intro i j h
    have := congrArg Fin.val h
    simp only at this
    exact hinj (by have := hC i; have := hC j; omega)
  have := Fintype.card_congr (Equiv.ofBijective _ ⟨hinj', hsurj⟩)
  simpa using this

end zq4d

end PLM901

section PLM902

namespace zq4d

theorem zq9b {M : ℕ} [NeZero M] (hM : 3 ≤ M) (x : Fin M) : x + 1 + 1 ≠ x := by
  intro h
  have h2 : (1 : Fin M) + 1 = 0 := by
    rw [add_assoc] at h
    exact add_left_cancel (h.trans (add_zero x).symm)
  have := congrArg Fin.val h2
  rw [Fin.val_add, zq4g (by omega)] at this
  simp [Nat.mod_eq_of_lt (by omega : 2 < M)] at this

section Sound

variable {n M : ℕ} [NeZero M] {A : ℕ → ℕ → Prop} (e : Fin M → ℕ)

theorem zqg0 (hM : 3 ≤ M) (hinj : Function.Injective e)
    (hadj : ∀ k, zq6s n A (e k) (e (k + 1))) (hB : ∀ k, e k < 4 * n)
    (hsurj : ∀ x, x < 4 * n → ∃ k, e k = x)
    (k : Fin M) (h1 : e k % 4 = 1) (h2 : e (k + 1) = e k + 1) :
    e (k + 1 + 1 + 1 + 1) % 4 = 1 ∧ e (k + 1 + 1 + 1 + 1 + 1) = e (k + 1 + 1 + 1 + 1) + 1 ∧
      A (e k / 4) (e (k + 1 + 1 + 1 + 1) / 4) := by
  
  have hp2 : e (k + 1) % 4 = 2 := by omega
  have hm2 := zqbo (hadj (k + 1)) (hB _) (Or.inr hp2)
  have hn2 : e (k + 1 + 1) ≠ e k := fun h => zq9b hM k (hinj h)
  have he2 : e (k + 1 + 1) = e k + 2 := by omega
  
  have hp3 : e (k + 1 + 1) % 4 = 3 := by omega
  have hn3 : e (k + 1 + 1 + 1) ≠ e (k + 1) := fun h => zq9b hM (k + 1) (hinj h)
  have h3' := zqhv (hadj (k + 1 + 1)) (hB _) hp3
  rcases h3' with h3' | ⟨hblk, hpos0, harc⟩
  · exact absurd (by omega) hn3
  
  have hlt3 := hB (k + 1 + 1 + 1)
  obtain ⟨j, hj⟩ := hsurj (e (k + 1 + 1 + 1) + 1) (by omega)
  have hpj : e j % 4 = 1 := by omega
  have hjm := zqbo (zqc3 (by simpa only [zq5u] using hadj (j - 1))) (hB j)
    (Or.inl hpj)
  have hjp := zqbo (hadj j) (hB j) (Or.inl hpj)
  have hjne : e (j - 1) ≠ e (j + 1) := fun h => zq7w hM j (hinj h)
  have hj4 : j = k + 1 + 1 + 1 + 1 := by
    have hcases : e (j - 1) = e (k + 1 + 1 + 1) ∨ e (j + 1) = e (k + 1 + 1 + 1) := by omega
    rcases hcases with h | h
    · have := hinj h
      rw [← this, zq5u]
    · exfalso
      have hjk : j + 1 = (k + 1 + 1) + 1 := hinj h
      have hj2 : j = k + 1 + 1 := add_right_cancel hjk
      rw [hj2] at hj
      omega
  rw [hj4] at hj hpj
  
  have hn5 : e (k + 1 + 1 + 1 + 1 + 1) ≠ e (k + 1 + 1 + 1) :=
    fun h => zq9b hM (k + 1 + 1 + 1) (hinj h)
  have h5' := zqbo (hadj (k + 1 + 1 + 1 + 1)) (hB _) (Or.inl hpj)
  refine ⟨hpj, by omega, ?_⟩
  have hq1 : e k / 4 = e (k + 1 + 1) / 4 := by omega
  have hq2 : e (k + 1 + 1 + 1 + 1) / 4 = e (k + 1 + 1 + 1) / 4 := by omega
  rw [hq1, hq2]
  exact harc

end Sound

theorem oriented {n M : ℕ} [NeZero M] (hM : 3 ≤ M) {A : ℕ → ℕ → Prop} (hn : 1 ≤ n) (e : Fin M → ℕ)
    (hinj : Function.Injective e) (hadj : ∀ k, zq6s n A (e k) (e (k + 1))) (hB : ∀ k, e k < 4 * n)
    (hsurj : ∀ x, x < 4 * n → ∃ k, e k = x) :
    ∃ e' : Fin M → ℕ, Function.Injective e' ∧ (∀ k, zq6s n A (e' k) (e' (k + 1))) ∧
      (∀ k, e' k < 4 * n) ∧ (∀ x, x < 4 * n → ∃ k, e' k = x) ∧ e' 0 % 4 = 1 ∧ e' 1 = e' 0 + 1 := by
  obtain ⟨k0, hk0⟩ := hsurj 1 (by omega)
  have hm := zqbo (zqc3 (by simpa only [zq5u] using hadj (k0 - 1))) (hB k0)
    (by omega)
  have hp := zqbo (hadj k0) (hB k0) (by omega)
  have hne : e (k0 - 1) ≠ e (k0 + 1) := fun h => zq7w hM k0 (hinj h)
  by_cases h2 : e (k0 + 1) = 2
  · refine ⟨fun k => e (k0 + k), fun a b h => add_left_cancel (hinj h), fun k => ?_, fun k => hB _,
      fun x hx => ?_, by simp only [add_zero]; omega, by simp only [add_zero]; omega⟩
    · show zq6s n A (e (k0 + k)) (e (k0 + (k + 1)))
      rw [← add_assoc]; exact hadj _
    · obtain ⟨k, hk⟩ := hsurj x hx
      exact ⟨k - k0, by simp only [add_sub_cancel]; exact hk⟩
  · have h2' : e (k0 - 1) = 2 := by omega
    refine ⟨fun k => e (k0 - k), fun a b h => ?_, fun k => ?_, fun k => hB _,
      fun x hx => ?_, by simp only [sub_zero]; omega, by simp only [sub_zero]; omega⟩
    · have := hinj h
      exact (sub_right_inj).mp this
    · have h := hadj (k0 - k - 1)
      rw [zq5u, sub_sub] at h
      exact zqc3 h
    · obtain ⟨k, hk⟩ := hsurj x hx
      exact ⟨k0 - k, by simp only [sub_sub_cancel]; exact hk⟩

theorem zqhl {n : ℕ} (hn : 2 ≤ n) (D : Digraph (Fin n)) (A : ℕ → ℕ → Prop)
    (hA : ∀ u v (hu : u < n) (hv : v < n), A u v → D.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    [NeZero (4 * n)] (e : Fin (4 * n) → ℕ) (hinj : Function.Injective e)
    (hadj : ∀ k, zq6s n A (e k) (e (k + 1))) (hB : ∀ k, e k < 4 * n) : D.IsHamiltonian := by
  have hM : 3 ≤ 4 * n := by omega
  have hsurj : ∀ x, x < 4 * n → ∃ k, e k = x := by
    have hs := (Finite.injective_iff_surjective (f := fun k : Fin (4 * n) => (⟨e k, hB k⟩ : Fin (4 * n)))).mp
      (fun a b h => hinj (congrArg Fin.val h))
    intro x hx
    obtain ⟨k, hk⟩ := hs ⟨x, hx⟩
    exact ⟨k, congrArg Fin.val hk⟩
  obtain ⟨e, hinj, hadj, hB, hsurj, h0, h1⟩ := oriented hM (by omega) e hinj hadj hB hsurj
  let idx : ℕ → Fin (4 * n) := fun m => ⟨(4 * m) % (4 * n), Nat.mod_lt _ (by omega)⟩
  have hidx0 : idx 0 = 0 := Fin.ext (by simp [idx])
  have hidx : ∀ m, idx (m + 1) = idx m + 1 + 1 + 1 + 1 := by
    intro m
    apply Fin.ext
    simp only [idx, Fin.val_add, zq4g (by omega : 2 ≤ 4 * n)]
    simp only [Nat.mod_add_mod, Nat.add_assoc]
    congr 1
  have hind : ∀ m, e (idx m) % 4 = 1 ∧ e (idx m + 1) = e (idx m) + 1 := by
    intro m
    induction m with
    | zero => rw [hidx0]; exact ⟨h0, by simpa using h1⟩
    | succ m ih =>
      have hs := zqg0 e hM hinj hadj hB hsurj (idx m) ih.1 ih.2
      rw [hidx m]
      exact ⟨hs.1, hs.2.1⟩
  have hstep : ∀ m, A (e (idx m) / 4) (e (idx (m + 1)) / 4) := by
    intro m
    have hs := zqg0 e hM hinj hadj hB hsurj (idx m) (hind m).1 (hind m).2
    rw [hidx m]
    exact hs.2.2
  let g : Fin n → Fin n := fun i => ⟨e (idx i.1) / 4, by have := hB (idx i.1); omega⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hq : e (idx i.1) / 4 = e (idx j.1) / 4 := congrArg Fin.val hij
    have hri := (hind i.1).1
    have hrj := (hind j.1).1
    have heq : e (idx i.1) = e (idx j.1) := by omega
    have := congrArg Fin.val (hinj heq)
    simp only [idx] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext (by omega)
  let gE : Fin n ≃ Fin n := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  rw [Digraph.zq44 (by rw [Fintype.card_fin]; omega)]
  refine ⟨(finCongr (Fintype.card_fin n)).trans gE, fun i => ?_⟩
  let i0 : Fin n := finCongr (Fintype.card_fin n) i
  let i1 : Fin n := ⟨(i0.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hnext : idx (i0.1 + 1) = idx i1.1 := by
    apply Fin.ext
    simp only [idx, i1]
    by_cases hlt : i0.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
    · have : i0.1 + 1 = n := by omega
      rw [this]
      simp
  have hA' := hstep i0.1
  rw [hnext] at hA'
  have harg2 : finCongr (Fintype.card_fin n)
      ⟨(i.1 + 1) % Fintype.card (Fin n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ = i1 := by
    ext; simp [i0, i1, Fintype.card_fin]
  change D.Adj (gE i0) (gE (finCongr (Fintype.card_fin n)
    ⟨(i.1 + 1) % Fintype.card (Fin n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))
  rw [harg2]
  exact hA _ _ _ _ hA'

end zq4d

end PLM902

section PLM903

namespace zq4d

open SimpleGraph Computability

abbrev zq7n {N : ℕ} (G : SimpleGraph (Fin N)) : Digraph.zq1g := ⟨N, ⟨G.Adj⟩⟩

theorem zq6x {N : ℕ} (G : SimpleGraph (Fin N)) :
    OMA.S_mo_314508.encodeGraph G = Digraph.zqo (zq7n G) := rfl

theorem zq52 {N : ℕ} (G : SimpleGraph (Fin N)) :
    (OMA.S_mo_314508.encodeGraph G).length = N * N := by
  rw [zq6x, Digraph.zq2v]

theorem zqdc {N : ℕ} (G : SimpleGraph (Fin N)) :
    OMA.S_mo_314508.NearlyEqualCyclePair (OMA.S_mo_314508.encodeGraph G) ↔
      OMA.S_mo_314508.HasNearlyEqualCyclePair G := by
  constructor
  · rintro ⟨m, G', hG', hhas⟩
    rw [zq6x, zq6x] at hG'
    have h := Digraph.zqc7 hG'
    simp only [zq7n, Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have h3 : (⟨G'.Adj⟩ : Digraph (Fin m)) = ⟨G.Adj⟩ := eq_of_heq h2
    have h4 : G' = G := by
      ext a b
      have := congrArg Digraph.Adj h3
      exact iff_of_eq (congrFun (congrFun this a) b)
    subst h4
    exact hhas
  · intro h
    exact ⟨N, G, rfl, h⟩

theorem zqi1 {n : ℕ} (hn : 2 ≤ n) (D : Digraph (Fin n)) (A : ℕ → ℕ → Prop)
    (hA : ∀ u v (hu : u < n) (hv : v < n), D.Adj ⟨u, hu⟩ ⟨v, hv⟩ → A u v)
    (hH : D.IsHamiltonian) : cycleGraph (4 * n) ⊑ zqc4 n A := by
  rw [Digraph.zq44 (by rw [Fintype.card_fin]; omega)] at hH
  obtain ⟨e0, he0⟩ := hH
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans e0
  have he : ∀ i : Fin n, D.Adj (e i) (e ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hstep := he0 (finCongr (Fintype.card_fin n).symm i)
    have hmod : (((finCongr (Fintype.card_fin n).symm i).1 + 1) % Fintype.card (Fin n)) =
        (i.1 + 1) % n := by simp [Fintype.card_fin]
    simpa [e, hmod] using hstep
  haveI : NeZero (4 * n) := ⟨by omega⟩
  let F : Fin (4 * n) → Fin (8 * n + 1) := fun k =>
    ⟨4 * (e ⟨k.1 / 4, by omega⟩).1 + k.1 % 4, by have := (e ⟨k.1 / 4, by omega⟩).2; omega⟩
  refine zq8a (by omega) F ?_ ?_
  · intro a b hab
    have hv := congrArg Fin.val hab
    simp only [F] at hv
    have hr : a.1 % 4 = b.1 % 4 := by omega
    have hq : (e ⟨a.1 / 4, by omega⟩).1 = (e ⟨b.1 / 4, by omega⟩).1 := by omega
    have := congrArg Fin.val (e.injective (Fin.ext hq))
    simp only at this
    exact Fin.ext (by omega)
  · intro k
    have hval : (k + 1).1 = (k.1 + 1) % (4 * n) := by
      rw [Fin.val_add, zq4g (by omega)]
    change zq6s n A (F k).1 (F (k + 1)).1
    simp only [F, hval]
    have heq_lt := (e ⟨k.1 / 4, by omega⟩).2
    by_cases hr : k.1 % 4 = 3
    · 
      have hq1 : (k.1 + 1) % (4 * n) / 4 = (k.1 / 4 + 1) % n := by
        by_cases hlt : k.1 + 1 < 4 * n
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · have : k.1 + 1 = 4 * n := by omega
          rw [this, Nat.mod_self, show k.1 / 4 + 1 = n by omega, Nat.mod_self]
      have hr1 : (k.1 + 1) % (4 * n) % 4 = 0 := by
        by_cases hlt : k.1 + 1 < 4 * n
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : k.1 + 1 = 4 * n := by omega
          rw [this, Nat.mod_self]
      have hfin : (⟨(k.1 + 1) % (4 * n) / 4, by have := Nat.mod_lt (k.1 + 1) (show 4 * n > 0 by omega); omega⟩ : Fin n) =
          ⟨(k.1 / 4 + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hq1
      rw [hfin, hr1]
      have hne : e ⟨k.1 / 4, by omega⟩ ≠ e ⟨(k.1 / 4 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        intro h
        have := congrArg Fin.val (e.injective h)
        simp only at this
        by_cases hlt : k.1 / 4 + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · rw [show k.1 / 4 + 1 = n by omega, Nat.mod_self] at this; omega
      have hadjD := he ⟨k.1 / 4, by omega⟩
      have hne' := Fin.val_ne_of_ne hne
      have hlt2 := (e ⟨(k.1 / 4 + 1) % n, Nat.mod_lt _ (by omega)⟩).2
      refine ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, Or.inl ⟨by omega, by omega, ?_⟩⟩)⟩
      have h1 : (4 * (e ⟨k.1 / 4, by omega⟩).1 + k.1 % 4) / 4 = (e ⟨k.1 / 4, by omega⟩).1 := by omega
      have h2 : (4 * (e ⟨(k.1 / 4 + 1) % n, Nat.mod_lt _ (by omega)⟩).1 + 0) / 4 =
          (e ⟨(k.1 / 4 + 1) % n, Nat.mod_lt _ (by omega)⟩).1 := by omega
      rw [h1, h2]
      exact hA _ _ _ _ hadjD
    · 
      have hlt : k.1 + 1 < 4 * n := by
        have := k.2
        by_contra h
        have : k.1 = 4 * n - 1 := by omega
        omega
      have hq1 : (k.1 + 1) % (4 * n) / 4 = k.1 / 4 := by rw [Nat.mod_eq_of_lt hlt]; omega
      have hfin : (⟨(k.1 + 1) % (4 * n) / 4, by have := Nat.mod_lt (k.1 + 1) (show 4 * n > 0 by omega); omega⟩ : Fin n) =
          ⟨k.1 / 4, by omega⟩ := Fin.ext hq1
      rw [hfin, Nat.mod_eq_of_lt hlt]
      refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, Or.inl (by omega)⟩⟩

theorem zqhw {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℕ → Prop) :
    cycleGraph (4 * n + 1) ⊑ zqc4 n A := by
  let F : Fin (4 * n + 1) → Fin (8 * n + 1) := fun k => ⟨4 * n + k.1, by omega⟩
  refine zq8a (by omega) F (fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp only [F] at this; omega)) fun k => ?_
  change zq6s n A (F k).1 (F (k + 1)).1
  have hval : (k + 1).1 = (k.1 + 1) % (4 * n + 1) := by
    rw [Fin.val_add, zq4g (by omega)]
  simp only [F, hval]
  by_cases hlt : k.1 + 1 < 4 * n + 1
  · rw [Nat.mod_eq_of_lt hlt]
    exact ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩)⟩
  · have : k.1 + 1 = 4 * n + 1 := by omega
    rw [this, Nat.mod_self]
    exact ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)⟩

theorem zqhz {n : ℕ} (hn : 3 ≤ n) (D : Digraph (Fin n)) (A : ℕ → ℕ → Prop)
    (hA : ∀ u v (hu : u < n) (hv : v < n), A u v ↔ D.Adj ⟨u, hu⟩ ⟨v, hv⟩) :
    OMA.S_mo_314508.HasNearlyEqualCyclePair (zqc4 n A) ↔ D.IsHamiltonian := by
  rw [zqgc]
  constructor
  · rintro ⟨L, hL, h1, h2⟩
    haveI : NeZero L := ⟨by omega⟩
    obtain ⟨F₁, hF₁, hadj₁⟩ := zq6f (by omega) h1
    obtain ⟨F₂, hF₂, hadj₂⟩ := zq6f (by omega) h2
    let f₁ : Fin L → ℕ := fun i => (F₁ i).1
    let f₂ : Fin (L + 1) → ℕ := fun i => (F₂ i).1
    have hi₁ : Function.Injective f₁ := fun a b h => hF₁ (Fin.ext h)
    have hi₂ : Function.Injective f₂ := fun a b h => hF₂ (Fin.ext h)
    have ha₁ : ∀ i, zq6s n A (f₁ i) (f₁ (i + 1)) := hadj₁
    have ha₂ : ∀ i, zq6s n A (f₂ i) (f₂ (i + 1)) := hadj₂
    have side : ∀ {M : ℕ} [NeZero M] (f : Fin M → ℕ), (∀ i, zq6s n A (f i) (f (i + 1))) →
        (∀ i, f i < 4 * n) ∨ (∀ i, 4 * n ≤ f i) := by
      intro M _ f hf
      by_cases h0 : f 0 < 4 * n
      · exact Or.inl (zqgs f _ (zq6s n A) (fun x y h hx => zqj2 h hx) hf h0)
      · exact Or.inr (zqgs f _ (zq6s n A) (fun x y h hx => zqiy h hx) hf (by omega))
    rcases side f₁ ha₁ with hB₁ | hC₁ <;> rcases side f₂ ha₂ with hB₂ | hC₂
    · have e1 := zqha f₁ ha₁ hB₁
      have e2 := zqha f₂ ha₂ hB₂
      omega
    · have hL4 : L + 1 = 4 * n + 1 := zqh6 (by omega) f₂ hi₂ ha₂ hC₂
      have hLeq : L = 4 * n := by omega
      subst hLeq
      exact zqhl (by omega) D A (fun u v hu hv h => (hA u v hu hv).mp h) f₁ hi₁ ha₁ hB₁
    · have hL4 : L = 4 * n + 1 := zqh6 hL f₁ hi₁ ha₁ hC₁
      have := zqj8 f₂ hi₂ hB₂
      omega
    · have hL4 : L = 4 * n + 1 := zqh6 hL f₁ hi₁ ha₁ hC₁
      have hL5 : L + 1 = 4 * n + 1 := zqh6 (by omega) f₂ hi₂ ha₂ hC₂
      omega
  · intro hH
    exact ⟨4 * n, by omega, zqi1 (by omega) D A (fun u v hu hv h => (hA u v hu hv).mpr h) hH,
      zqhw (by omega) A⟩

def zqgg (I : Digraph.zq1g) (u v : ℕ) : Prop :=
  (Digraph.zqo I).getD (u * I.1 + v) false = true

noncomputable def zqc1 (I : Digraph.zq1g) : List Bool :=
  if 3 ≤ I.1 then OMA.S_mo_314508.encodeGraph (zqc4 I.1 (zqgg I)) else []

theorem zqex (I : Digraph.zq1g) :
    I ∈ zq1r ↔ OMA.S_mo_314508.NearlyEqualCyclePair (zqc1 I) := by
  rw [zq39, zqc1]
  by_cases h3 : 3 ≤ I.1
  · rw [if_pos h3, zqdc, zqhz h3 I.2 (zqgg I)]
    · exact ⟨fun h => h.2, fun h => ⟨h3, h⟩⟩
    · intro u v hu hv
      exact Digraph.zq3i I ⟨u, hu⟩ ⟨v, hv⟩
  · rw [if_neg h3]
    refine ⟨fun h => absurd h.1 h3, fun h => ?_⟩
    obtain ⟨m, G, hG, u, v, c, d, hc, _⟩ := h
    have hlen := congrArg List.length hG
    rw [zq52] at hlen
    simp only [List.length_nil, Nat.mul_eq_zero, or_self] at hlen
    subst hlen
    exact u.elim0

end zq4d

end PLM903

section PLM904

namespace zq4d

open Computability Turing

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

theorem zq4n [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) ea Prod.fst := zq2p ea eb

theorem zq8x [Finite αΓ] [Finite βΓ] :
    zq0 (zq6 ea eb) eb Prod.snd := zq2n ea eb

theorem zq2k [Finite αΓ] (b : β) :
    zq0 ea eb (fun _ ↦ b) := zq1z ea eb b

theorem zq6n {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp zq33

theorem pmul {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp zq1u

theorem psub {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp zq31

theorem pdiv {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp zq45

theorem zqhx {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea zq2 (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp zq7k

theorem ple {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp zq21

theorem plt {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp zq49

theorem peq {f g : α → ℕ} (hf : zq0 ea zq2 f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp zq38

theorem zqel {f : α → List Bool} {g : α → ℕ} (hf : zq0 ea id f)
    (hg : zq0 ea zq2 g) :
    zq0 ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp zq5i

end LocalCombinators

theorem zqfa : zq0 Digraph.zqo zq2 (fun I ↦ I.1) :=
  ((zq1b Digraph.zqo).comp
    zq76).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [Digraph.zq2v, Nat.sqrt_eq]

noncomputable def zqi5 (I : Digraph.zq1g) (k : ℕ) : Bool :=
  !(decide (k / (8 * I.1 + 1) = k % (8 * I.1 + 1))) &&
  ((decide (k / (8 * I.1 + 1) < 4 * I.1) && decide (k % (8 * I.1 + 1) < 4 * I.1) &&
      decide (k / (8 * I.1 + 1) / 4 = k % (8 * I.1 + 1) / 4) &&
      (decide (k / (8 * I.1 + 1) + 1 = k % (8 * I.1 + 1)) ||
        decide (k % (8 * I.1 + 1) + 1 = k / (8 * I.1 + 1)))) ||
   (decide (k / (8 * I.1 + 1) < 4 * I.1) && decide (k % (8 * I.1 + 1) < 4 * I.1) &&
      !(decide (k / (8 * I.1 + 1) / 4 = k % (8 * I.1 + 1) / 4)) &&
      ((decide (k / (8 * I.1 + 1) % 4 = 3) && decide (k % (8 * I.1 + 1) % 4 = 0) &&
          (Digraph.zqo I).getD
            (k / (8 * I.1 + 1) / 4 * I.1 + k % (8 * I.1 + 1) / 4) false) ||
        (decide (k % (8 * I.1 + 1) % 4 = 3) && decide (k / (8 * I.1 + 1) % 4 = 0) &&
          (Digraph.zqo I).getD
            (k % (8 * I.1 + 1) / 4 * I.1 + k / (8 * I.1 + 1) / 4) false))) ||
   (decide (4 * I.1 ≤ k / (8 * I.1 + 1)) && decide (4 * I.1 ≤ k % (8 * I.1 + 1)) &&
      decide (k / (8 * I.1 + 1) ≤ 8 * I.1) && decide (k % (8 * I.1 + 1) ≤ 8 * I.1) &&
      (decide (k / (8 * I.1 + 1) + 1 = k % (8 * I.1 + 1)) ||
        decide (k % (8 * I.1 + 1) + 1 = k / (8 * I.1 + 1)) ||
        (decide (k / (8 * I.1 + 1) = 4 * I.1) && decide (k % (8 * I.1 + 1) = 8 * I.1)) ||
        (decide (k % (8 * I.1 + 1) = 4 * I.1) && decide (k / (8 * I.1 + 1) = 8 * I.1)))))

theorem zqh2 (I : Digraph.zq1g) :
    OMA.S_mo_314508.encodeGraph (zqc4 I.1 (zqgg I)) =
      (List.range ((8 * I.1 + 1) * (8 * I.1 + 1))).map (zqi5 I) := by
  refine List.ext_getElem (by rw [zq52]; simp) fun k hk1 _ => ?_
  rw [zq52] at hk1
  have hpos : 0 < 8 * I.1 + 1 := by omega
  let x : Fin (8 * I.1 + 1) := ⟨k / (8 * I.1 + 1), Nat.div_lt_of_lt_mul hk1⟩
  let y : Fin (8 * I.1 + 1) := ⟨k % (8 * I.1 + 1), Nat.mod_lt k hpos⟩
  have hmul : x.1 * (8 * I.1 + 1) + y.1 = k := by
    simp only [x, y]; rw [Nat.mul_comm]; exact Nat.div_add_mod k (8 * I.1 + 1)
  have hget := Digraph.zq74 (zq7n (zqc4 I.1 (zqgg I))) x y
  simp only [zq7n, hmul] at hget
  simp only [zq6x, zq7n]
  rw [hget]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  simp only [List.getElem_map, List.getElem_range]
  simp only [zqc4, zq6s, zqgg, zqi5, x, y, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ne_eq]
  simp only [and_assoc, or_assoc]

theorem zqh0 :
    zq0 Digraph.zqo (id : List Bool → List Bool) zqc1 := by
  let enc := zq6 Digraph.zqo zq2
  have hD : zq0 enc (id : List Bool → List Bool)
      (fun q : Digraph.zq1g × ℕ ↦ Digraph.zqo q.1) :=
    zq4n.comp ((zq12 (id : List Bool → List Bool)).zq8m fun _ ↦ rfl)
  have hk : zq0 enc zq2 (fun q : Digraph.zq1g × ℕ ↦ q.2) := zq8x
  have hn : zq0 enc zq2 (fun q : Digraph.zq1g × ℕ ↦ q.1.1) :=
    zq4n.comp zqfa
  have hN := zq6n (pmul (zq2k 8) hn) (zq2k 1)
  have h4n := pmul (zq2k 4) hn
  have h8n := pmul (zq2k 8) hn
  have hx := pdiv hk hN
  have hy := zqhx hk hN
  have hx4 := pdiv hx (zq2k 4)
  have hy4 := pdiv hy (zq2k 4)
  have hxm := zqhx hx (zq2k 4)
  have hym := zqhx hy (zq2k 4)
  have hsame := (((plt hx h4n).and (plt hy h4n)).and (peq hx4 hy4)).and
    ((peq (zq6n hx (zq2k 1)) hy).or (peq (zq6n hy (zq2k 1)) hx))
  have hcross := (((plt hx h4n).and (plt hy h4n)).and (peq hx4 hy4).not).and
    ((((peq hxm (zq2k 3)).and (peq hym (zq2k 0))).and
        (zqel hD (zq6n (pmul hx4 hn) hy4))).or
      (((peq hym (zq2k 3)).and (peq hxm (zq2k 0))).and
        (zqel hD (zq6n (pmul hy4 hn) hx4))))
  have hcyc := ((((ple h4n hx).and (ple h4n hy)).and (ple hx h8n)).and (ple hy h8n)).and
    ((((peq (zq6n hx (zq2k 1)) hy).or (peq (zq6n hy (zq2k 1)) hx)).or
      ((peq hx h4n).and (peq hy h8n))).or ((peq hy h4n).and (peq hx h8n)))
  have hentry := (peq hx hy).not.and ((hsame.or hcross).or hcyc)
  have hN0 : zq0 Digraph.zqo zq2 (fun I ↦ 8 * I.1 + 1) :=
    zq6n (pmul (zq2k 8) zqfa) (zq2k 1)
  have hcore : zq0 Digraph.zqo (id : List Bool → List Bool)
      (fun I ↦ OMA.S_mo_314508.encodeGraph (zqc4 I.1 (zqgg I))) :=
    ((pmul hN0 hN0).zqcz hentry).of_eq fun I ↦ by
      rw [zqh2]; rfl
  refine (zq0.ite (ple (zq2k 3) zqfa) hcore
    (zq2k (eb := (id : List Bool → List Bool)) [])).of_eq fun I ↦ ?_
  by_cases h3 : 3 ≤ I.1 <;> simp [zqc1, h3]

end zq4d

end PLM904

section PLM905

namespace zq4d

open Computability Turing SimpleGraph

theorem zq7i {l₁ l₂ : List Bool} {i : ℕ} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem zqbj {l₁ l₂ : List Bool} {i : ℕ} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

section Pair

variable (x w : List Bool)

theorem zqhb : (OMA.S_mo_314508.encodePair (x, w)).length = 2 * x.length + 1 + w.length := by
  simp only [OMA.S_mo_314508.encodePair, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

theorem zqh9 {i : ℕ} (h : i < x.length) : (OMA.S_mo_314508.encodePair (x, w)).getD i false = true := by
  simp only [OMA.S_mo_314508.encodePair]
  rw [zq7i (by simp; omega), zq7i (by simp; omega), zq7i (by simp; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt h]
  rfl

theorem pair_zero : (OMA.S_mo_314508.encodePair (x, w)).getD x.length false = false := by
  simp only [OMA.S_mo_314508.encodePair]
  rw [zq7i (by simp), zq7i (by simp), zqbj (by simp)]
  simp

theorem zqj7 {j : ℕ} (h : j < x.length) :
    (OMA.S_mo_314508.encodePair (x, w)).getD (x.length + 1 + j) false = x.getD j false := by
  simp only [OMA.S_mo_314508.encodePair]
  rw [zq7i (by simp; omega), zqbj (by simp)]
  simp

theorem zqjb (t : ℕ) :
    (OMA.S_mo_314508.encodePair (x, w)).getD (2 * x.length + 1 + t) false = w.getD t false := by
  simp only [OMA.S_mo_314508.encodePair]
  rw [zqbj (by simp; omega)]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  congr 1
  omega

end Pair

def vm (S : List Bool) : ℕ := (S.length - 1) / 5

def vn (S : List Bool) : ℕ := Nat.sqrt (vm S)

def vX (S : List Bool) (a b : ℕ) : Bool := S.getD (vm S + 1 + a * vn S + b) false

def vW (S : List Bool) (t : ℕ) : Bool := S.getD (2 * vm S + 1 + t) false

def vL (S : List Bool) : ℕ := ((List.range (vn S)).filter (fun t => vW S t)).length

def vY (S : List Bool) (c r v : ℕ) : Bool := vW S (vn S + (c * vn S + r) * vn S + v)

def zqdn (S : List Bool) : Bool :=
  decide (S.length = 5 * vm S + 1) && (List.range (vm S)).all (fun i => S.getD i false) &&
    !(S.getD (vm S) false) && decide (vn S * vn S = vm S)

def zqdk (S : List Bool) : Bool :=
  (List.range (vn S)).all (fun a =>
    (List.range (vn S)).all (fun b => vX S a b == vX S b a) && !(vX S a a))

def zqft (S : List Bool) : Bool := decide (3 ≤ vL S) && decide (vL S + 1 ≤ vn S)

def zqct (S : List Bool) (c : ℕ) : Bool :=
  (List.range (vL S + c)).all (fun r => (List.range (vn S)).any (fun v => vY S c r v))

def zqdq (S : List Bool) (c : ℕ) : Bool :=
  (List.range (vL S + c)).all (fun r => (List.range (vL S + c)).all (fun r' =>
    (List.range (vn S)).all (fun v => !(vY S c r v && vY S c r' v) || decide (r = r'))))

def zqdx (S : List Bool) (c : ℕ) : Bool :=
  (List.range (vL S + c)).all (fun r => (List.range (vn S)).all (fun a =>
    (List.range (vn S)).all (fun b =>
      !(vY S c r a && vY S c ((r + 1) % (vL S + c)) b) || vX S a b)))

def vfy (S : List Bool) : Bool :=
  zqdn S && zqdk S && zqft S && zqct S 0 && zqdq S 0 && zqdx S 0 &&
    zqct S 1 && zqdq S 1 && zqdx S 1

theorem zqh3 {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (G : SimpleGraph (Fin n)) (Y : ℕ → ℕ → Bool)
    (X : ℕ → ℕ → Bool) (hG : ∀ a b : Fin n, X a.1 b.1 = true → G.Adj a b)
    (hrows : ∀ r < ℓ, ∃ v < n, Y r v = true)
    (hinj : ∀ r < ℓ, ∀ r' < ℓ, ∀ v < n, Y r v = true → Y r' v = true → r = r')
    (hadj : ∀ r < ℓ, ∀ a < n, ∀ b < n, Y r a = true → Y ((r + 1) % ℓ) b = true → X a b = true) :
    cycleGraph ℓ ⊑ G := by
  haveI : NeZero ℓ := ⟨by omega⟩
  have hex : ∀ r : Fin ℓ, ∃ v : Fin n, Y r.1 v.1 = true := fun r => by
    obtain ⟨v, hv, h⟩ := hrows r.1 r.2
    exact ⟨⟨v, hv⟩, h⟩
  let f : Fin ℓ → Fin n := fun r => Classical.choose (hex r)
  have hf : ∀ r, Y r.1 (f r).1 = true := fun r => Classical.choose_spec (hex r)
  refine zq8a (by omega) f (fun r r' h => Fin.ext ?_) fun r => ?_
  · exact hinj r.1 r.2 r'.1 r'.2 (f r).1 (f r).2 (hf r) (by rw [h]; exact hf r')
  · apply hG
    have hval : (r + 1).1 = (r.1 + 1) % ℓ := by rw [Fin.val_add, zq4g (by omega)]
    have h2 := hf (r + 1)
    rw [hval] at h2
    exact hadj r.1 r.2 (f r).1 (f r).2 (f (r + 1)).1 (f (r + 1)).2 (hf r) h2

theorem zqgo (L n : ℕ) :
    ((List.range n).filter (fun t => decide (t < L))).length = min L n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < L
    · simp [h]; omega
    · simp [h]; omega

end zq4d

end PLM905

section PLM906

namespace zq4d

open Computability Turing

section Lift

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {S : α → List Bool}

theorem cvm (hS : zq0 ea id S) :
    zq0 ea zq2 (fun x => vm (S x)) :=
  pdiv (psub (hS.comp (zq1b (id : List Bool → List Bool))) (zq2k 1))
    (zq2k 5)

theorem cvn (hS : zq0 ea id S) :
    zq0 ea zq2 (fun x => vn (S x)) :=
  (cvm hS).comp zq76

theorem cvX (hS : zq0 ea id S) {a b : α → ℕ}
    (ha : zq0 ea zq2 a) (hb : zq0 ea zq2 b) :
    zq0 ea encodeBool (fun x => vX (S x) (a x) (b x)) :=
  zqel hS (zq6n (zq6n (zq6n (cvm hS) (zq2k 1)) (pmul ha (cvn hS))) hb)

theorem cvW (hS : zq0 ea id S) {t : α → ℕ}
    (ht : zq0 ea zq2 t) :
    zq0 ea encodeBool (fun x => vW (S x) (t x)) :=
  zqel hS (zq6n (zq6n (pmul (zq2k 2) (cvm hS)) (zq2k 1)) ht)

theorem cvL (hS : zq0 ea id S) :
    zq0 ea zq2 (fun x => vL (S x)) :=
  (cvn hS).zqcs (cvW (zq4n.comp hS) zq8x)

theorem cvY (hS : zq0 ea id S) {c r v : α → ℕ}
    (hc : zq0 ea zq2 c) (hr : zq0 ea zq2 r)
    (hv : zq0 ea zq2 v) :
    zq0 ea encodeBool (fun x => vY (S x) (c x) (r x) (v x)) :=
  cvW hS (zq6n (zq6n (cvn hS) (pmul (zq6n (pmul hc (cvn hS)) hr) (cvn hS))) hv)

end Lift

theorem zqje : zq0 (id : List Bool → List Bool) encodeBool zqdn := by
  have hS : zq0 (id : List Bool → List Bool) id (fun S : List Bool => S) :=
    zq12 _
  have hlen : zq0 (id : List Bool → List Bool) zq2 (fun S : List Bool => S.length) :=
    zq1b _
  have h1 := peq hlen (zq6n (pmul (zq2k 5) (cvm hS)) (zq2k 1))
  have h2 := (cvm hS).forall_lt (zqel (zq4n.comp hS) zq8x)
  have h3 := (zqel hS (cvm hS)).not
  have h4 := peq (pmul (cvn hS) (cvn hS)) (cvm hS)
  exact ((h1.and h2).and h3).and h4

theorem zqj6 : zq0 (id : List Bool → List Bool) encodeBool zqdk := by
  have hS : zq0 (id : List Bool → List Bool) id (fun S : List Bool => S) :=
    zq12 _
  have hS1 : zq0 (zq6 (id : List Bool → List Bool) zq2) id
      (fun q : List Bool × ℕ => q.1) := zq4n
  have hS2 : zq0 (zq6 (zq6 (id : List Bool → List Bool) zq2)
      zq2) id (fun q : (List Bool × ℕ) × ℕ => q.1.1) := zq4n.comp hS1
  have ha2 : zq0 (zq6 (zq6 (id : List Bool → List Bool) zq2)
      zq2) zq2 (fun q : (List Bool × ℕ) × ℕ => q.1.2) := zq4n.comp zq8x
  have hb2 : zq0 (zq6 (zq6 (id : List Bool → List Bool) zq2)
      zq2) zq2 (fun q : (List Bool × ℕ) × ℕ => q.2) := zq8x
  have hinner := (cvn hS1).forall_lt ((cvX hS2 ha2 hb2).zqdv (cvX hS2 hb2 ha2))
  have hdiag := (cvX hS1 zq8x zq8x).not
  exact (cvn hS).forall_lt (hinner.and hdiag)

theorem zqji : zq0 (id : List Bool → List Bool) encodeBool zqft := by
  have hS : zq0 (id : List Bool → List Bool) id (fun S : List Bool => S) :=
    zq12 _
  exact (ple (zq2k 3) (cvL hS)).and (ple (zq6n (cvL hS) (zq2k 1)) (cvn hS))

section Cyc

abbrev e0 := zq6 (id : List Bool → List Bool) zq2

abbrev e1 := zq6 e0 zq2

abbrev e2 := zq6 e1 zq2

abbrev e3 := zq6 e2 zq2

theorem zqiu : zq0 e0 encodeBool (fun q : List Bool × ℕ => zqct q.1 q.2) := by
  have hS : zq0 e0 id (fun q : List Bool × ℕ => q.1) := zq4n
  have hc : zq0 e0 zq2 (fun q : List Bool × ℕ => q.2) := zq8x
  have hS1 : zq0 e1 id (fun q : (List Bool × ℕ) × ℕ => q.1.1) := zq4n.comp hS
  have hc1 : zq0 e1 zq2 (fun q : (List Bool × ℕ) × ℕ => q.1.2) := zq4n.comp hc
  have hS2 : zq0 e2 id (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.1) := zq4n.comp hS1
  have hc2 : zq0 e2 zq2 (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.2) := zq4n.comp hc1
  have hr2 : zq0 e2 zq2 (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.2) :=
    zq4n.comp zq8x
  have hv2 : zq0 e2 zq2 (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.2) := zq8x
  exact (zq6n (cvL hS) hc).forall_lt ((cvn hS1).exists_lt (cvY hS2 hc2 hr2 hv2))

theorem zqja : zq0 e0 encodeBool (fun q : List Bool × ℕ => zqdq q.1 q.2) := by
  have hS : zq0 e0 id (fun q : List Bool × ℕ => q.1) := zq4n
  have hc : zq0 e0 zq2 (fun q : List Bool × ℕ => q.2) := zq8x
  have hS1 : zq0 e1 id (fun q : (List Bool × ℕ) × ℕ => q.1.1) := zq4n.comp hS
  have hc1 : zq0 e1 zq2 (fun q : (List Bool × ℕ) × ℕ => q.1.2) := zq4n.comp hc
  have hS2 : zq0 e2 id (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.1) := zq4n.comp hS1
  have hc2 : zq0 e2 zq2 (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.2) := zq4n.comp hc1
  have hS3 : zq0 e3 id (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) := zq4n.comp hS2
  have hc3 : zq0 e3 zq2 (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) := zq4n.comp hc2
  have hr3 : zq0 e3 zq2
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) := zq4n.comp (zq4n.comp zq8x)
  have hr'3 : zq0 e3 zq2
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) := zq4n.comp zq8x
  have hv3 : zq0 e3 zq2
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.2) := zq8x
  have hbody := ((cvY hS3 hc3 hr3 hv3).and (cvY hS3 hc3 hr'3 hv3)).not.or (peq hr3 hr'3)
  exact (zq6n (cvL hS) hc).forall_lt ((zq6n (cvL hS1) hc1).forall_lt ((cvn hS2).forall_lt hbody))

theorem zqj9 : zq0 e0 encodeBool (fun q : List Bool × ℕ => zqdx q.1 q.2) := by
  have hS : zq0 e0 id (fun q : List Bool × ℕ => q.1) := zq4n
  have hc : zq0 e0 zq2 (fun q : List Bool × ℕ => q.2) := zq8x
  have hS1 : zq0 e1 id (fun q : (List Bool × ℕ) × ℕ => q.1.1) := zq4n.comp hS
  have hc1 : zq0 e1 zq2 (fun q : (List Bool × ℕ) × ℕ => q.1.2) := zq4n.comp hc
  have hS2 : zq0 e2 id (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.1) := zq4n.comp hS1
  have hc2 : zq0 e2 zq2 (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.2) := zq4n.comp hc1
  have hS3 : zq0 e3 id (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) := zq4n.comp hS2
  have hc3 : zq0 e3 zq2 (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) := zq4n.comp hc2
  have hr3 : zq0 e3 zq2
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) := zq4n.comp (zq4n.comp zq8x)
  have ha3 : zq0 e3 zq2
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) := zq4n.comp zq8x
  have hb3 : zq0 e3 zq2
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.2) := zq8x
  have hnext := zqhx (zq6n hr3 (zq2k 1)) (zq6n (cvL hS3) hc3)
  have hbody := ((cvY hS3 hc3 hr3 ha3).and (cvY hS3 hc3 hnext hb3)).not.or (cvX hS3 ha3 hb3)
  exact (zq6n (cvL hS) hc).forall_lt ((cvn hS1).forall_lt ((cvn hS2).forall_lt hbody))

end Cyc

theorem zqjh : zq0 (id : List Bool → List Bool) encodeBool vfy := by
  have hS : zq0 (id : List Bool → List Bool) id (fun S : List Bool => S) :=
    zq12 _
  have at0 : zq0 (id : List Bool → List Bool) e0 (fun S : List Bool => (S, 0)) :=
    hS.prodMk (zq2k 0)
  have at1 : zq0 (id : List Bool → List Bool) e0 (fun S : List Bool => (S, 1)) :=
    hS.prodMk (zq2k 1)
  exact ((((((((zqje.and zqj6).and zqji).and (at0.comp zqiu)).and (at0.comp zqja)).and
    (at0.comp zqj9)).and (at1.comp zqiu)).and (at1.comp zqja)).and (at1.comp zqj9))

end zq4d

end PLM906

section PLM907

namespace zq4d

open Computability Turing SimpleGraph

theorem zqht {x w : List Bool} (h : zqdn (OMA.S_mo_314508.encodePair (x, w)) = true) :
    vm (OMA.S_mo_314508.encodePair (x, w)) = x.length ∧ w.length = 3 * x.length ∧
      vn (OMA.S_mo_314508.encodePair (x, w)) * vn (OMA.S_mo_314508.encodePair (x, w)) = x.length := by
  set S := OMA.S_mo_314508.encodePair (x, w) with hSdef
  simp only [zqdn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hlen, hpre⟩, hz⟩, hsq⟩ := h
  have hm : vm S = x.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := zqh9 x w hlt
      rw [← hSdef] at this
      rw [this] at hz; exact Bool.noConfusion hz
    · have h1 := hpre x.length hgt
      have h2 := pair_zero x w
      rw [← hSdef] at h2
      rw [h1] at h2; exact Bool.noConfusion h2
  have hl := zqhb x w
  rw [← hSdef] at hl
  refine ⟨hm, by omega, by rw [hsq, hm]⟩

theorem zqhq {x w : List Bool} {a b : ℕ}
    (hm : vm (OMA.S_mo_314508.encodePair (x, w)) = x.length)
    (hab : a * vn (OMA.S_mo_314508.encodePair (x, w)) + b < x.length) :
    vX (OMA.S_mo_314508.encodePair (x, w)) a b = x.getD (a * vn (OMA.S_mo_314508.encodePair (x, w)) + b) false := by
  unfold vX
  rw [hm, show x.length + 1 + a * vn (OMA.S_mo_314508.encodePair (x, w)) + b =
    x.length + 1 + (a * vn (OMA.S_mo_314508.encodePair (x, w)) + b) by omega]
  exact zqj7 x w hab

theorem zqj0 {x w : List Bool} (t : ℕ) (hm : vm (OMA.S_mo_314508.encodePair (x, w)) = x.length) :
    vW (OMA.S_mo_314508.encodePair (x, w)) t = w.getD t false := by
  unfold vW
  rw [hm]
  exact zqjb x w t

theorem zqia {x w : List Bool} (h : vfy (OMA.S_mo_314508.encodePair (x, w)) = true) :
    OMA.S_mo_314508.NearlyEqualCyclePair x := by
  set S := OMA.S_mo_314508.encodePair (x, w) with hSdef
  simp only [vfy, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hhead, hgraph⟩, hlen⟩, hr0⟩, hi0⟩, ha0⟩, hr1⟩, hi1⟩, ha1⟩ := h
  obtain ⟨hm, hw, hsq⟩ := zqht hhead
  rw [← hSdef] at hsq
  set n := vn S with hn
  simp only [zqdk, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hgraph
  let G : SimpleGraph (Fin n) :=
    { Adj := fun a b => vX S a.1 b.1 = true
      symm := ⟨fun a b h => by rw [← (hgraph a.1 a.2).1 b.1 b.2]; exact h⟩
      loopless := ⟨fun a h => by
        change vX S a.1 a.1 = true at h
        rw [(hgraph a.1 a.2).2] at h; exact Bool.noConfusion h⟩ }
  have hG : OMA.S_mo_314508.encodeGraph G = x := by
    refine List.ext_getElem (by rw [zq52]; omega) fun k hk1 hk2 => ?_
    rw [zq52] at hk1
    have hpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hk1; omega
      · exact h0
    let a : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul hk1⟩
    let b : Fin n := ⟨k % n, Nat.mod_lt k hpos⟩
    have hmul : a.1 * n + b.1 = k := by
      simp only [a, b]; rw [Nat.mul_comm]; exact Nat.div_add_mod k n
    have hget := Digraph.zq74 (zq7n G) a b
    simp only [zq7n, hmul] at hget
    simp only [zq6x, zq7n]
    rw [hget]
    have hx : x[k] = x.getD k false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl
    rw [hx, ← hmul, ← zqhq hm (by rw [hmul]; omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rfl
  refine ⟨n, G, hG, ?_⟩
  simp only [zqft, Bool.and_eq_true, decide_eq_true_eq] at hlen
  rw [zqgc]
  have cyc : ∀ c : ℕ, zqct S c = true → zqdq S c = true → zqdx S c = true →
      cycleGraph (vL S + c) ⊑ G := by
    intro c hr hi ha
    simp only [zqct, zqdq, zqdx, List.all_eq_true, List.any_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq] at hr hi ha
    refine zqh3 (by omega) G (fun r v => vY S c r v) (fun a b => vX S a b)
      (fun a b h => h) (fun r hr' => hr r hr') ?_ ?_
    · intro r hr' r' hr'' v hv h1 h2
      rcases hi r hr' r' hr'' v hv with (h | h) | h
      · rw [h1] at h; exact Bool.noConfusion h
      · rw [h2] at h; exact Bool.noConfusion h
      · exact h
    · intro r hr' a ha' b hb h1 h2
      rcases ha r hr' a ha' b hb with (h | h) | h
      · rw [h1] at h; exact Bool.noConfusion h
      · rw [h2] at h; exact Bool.noConfusion h
      · exact h
  exact ⟨vL S, hlen.1, by simpa using cyc 0 hr0 hi0 ha0, cyc 1 hr1 hi1 ha1⟩

end zq4d

end PLM907

section PLM908

namespace zq4d

open Computability Turing SimpleGraph

theorem zqix {n c r v : ℕ} (hn : 0 < n) (hr : r < n) (hv : v < n) :
    ((c * n + r) * n + v) / (n * n) = c ∧ ((c * n + r) * n + v) / n % n = r ∧
      ((c * n + r) * n + v) % n = v := by
  have h1 : ((c * n + r) * n + v) / n = c * n + r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.div_div_eq_div_mul, h1, Nat.add_comm, Nat.add_mul_div_right _ _ hn,
      Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem zqdz {S : List Bool} {n ℓ c : ℕ} (G : SimpleGraph (Fin n)) (gc : ℕ → ℕ)
    (hn : vn S = n) (hℓ : vL S + c = ℓ)
    (hX : ∀ a b : Fin n, vX S a.1 b.1 = true ↔ G.Adj a b)
    (hY : ∀ r v, r < n → v < n → (vY S c r v = true ↔ gc r = v)) (hℓn : ℓ ≤ n)
    (hlt : ∀ r, r < ℓ → gc r < n)
    (hinj : ∀ r r', r < ℓ → r' < ℓ → gc r = gc r' → r = r')
    (hadj : ∀ r (hr : r < ℓ), G.Adj ⟨gc r, hlt r hr⟩
      ⟨gc ((r + 1) % ℓ), hlt _ (Nat.mod_lt _ (by omega))⟩) :
    zqct S c = true ∧ zqdq S c = true ∧ zqdx S c = true := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [zqct, List.all_eq_true, List.any_eq_true, List.mem_range, hn, hℓ]
    intro r hr
    exact ⟨gc r, hlt r hr, (hY r (gc r) (by omega) (hlt r hr)).mpr rfl⟩
  · simp only [zqdq, List.all_eq_true, List.mem_range, hn, hℓ]
    intro r hr r' hr' v hv
    cases h1 : vY S c r v
    · simp
    cases h2 : vY S c r' v
    · simp
    have e1 := (hY r v (by omega) hv).mp h1
    have e2 := (hY r' v (by omega) hv).mp h2
    have := hinj r r' hr hr' (e1.trans e2.symm)
    simp [this]
  · simp only [zqdx, List.all_eq_true, List.mem_range, hn, hℓ]
    intro r hr a ha b hb
    cases h1 : vY S c r a
    · simp
    cases h2 : vY S c ((r + 1) % ℓ) b
    · simp
    have e1 := (hY r a (by omega) ha).mp h1
    have e2 := (hY _ b (by have := Nat.mod_lt (r + 1) (show ℓ > 0 by omega); omega) hb).mp h2
    have hA := hadj r hr
    have hx : vX S a b = true := by
      rw [show a = (⟨gc r, hlt r hr⟩ : Fin n).1 from e1.symm,
        show b = (⟨gc ((r + 1) % ℓ), hlt _ (Nat.mod_lt _ (by omega))⟩ : Fin n).1 from e2.symm]
      exact (hX _ _).mpr hA
    simp [hx]

theorem zqhc {x : List Bool} (h : OMA.S_mo_314508.NearlyEqualCyclePair x) :
    ∃ w : List Bool, w.length = 3 * x.length ∧ vfy (OMA.S_mo_314508.encodePair (x, w)) = true := by
  obtain ⟨n, G, hx, hhas⟩ := h
  rw [zqgc] at hhas
  obtain ⟨L, hL, h1, h2⟩ := hhas
  haveI : NeZero L := ⟨by omega⟩
  haveI : NeZero (L + 1) := ⟨by omega⟩
  obtain ⟨F₁, hF₁, hadj₁⟩ := zq6f (by omega) h1
  obtain ⟨F₂, hF₂, hadj₂⟩ := zq6f (by omega) h2
  have hLn : L + 1 ≤ n := by simpa using Fintype.card_le_of_injective F₂ hF₂
  have hpos : 0 < n := by omega
  have hp : x.length = n * n := by rw [← hx, zq52]
  let g : ℕ → ℕ → ℕ := fun c r =>
    if c = 0 then (if h : r < L then (F₁ ⟨r, h⟩).1 else n)
    else (if h : r < L + 1 then (F₂ ⟨r, h⟩).1 else n)
  let wb : ℕ → Bool := fun t =>
    if t < n then decide (t < L) else decide (g ((t - n) / (n * n)) ((t - n) / n % n) = (t - n) % n)
  let w := (List.range (3 * (n * n))).map wb
  have hwlen : w.length = 3 * (n * n) := by simp [w]
  refine ⟨w, by rw [hwlen, hp], ?_⟩
  set S := OMA.S_mo_314508.encodePair (x, w) with hSdef
  have hlenS : S.length = 5 * (n * n) + 1 := by rw [hSdef, zqhb, hwlen, hp]; ring
  have hm : vm S = x.length := by
    unfold vm; rw [hlenS, hp]; omega
  have hn : vn S = n := by unfold vn; rw [hm, hp, Nat.sqrt_eq]
  have hW : ∀ t, t < 3 * (n * n) → vW S t = wb t := fun t ht => by
    rw [zqj0 t hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hwlen]; exact ht)]
    simp [w]
  have hX : ∀ a b : Fin n, vX S a.1 b.1 = true ↔ G.Adj a b := by
    intro a b
    have hab : a.1 * n + b.1 < n * n := by nlinarith [a.2, b.2]
    rw [zqhq hm (by rw [hn, hp]; exact hab), hn, ← hx, zq6x]
    exact Digraph.zq3i (zq7n G) a b
  have hY : ∀ c r v, c ≤ 1 → r < n → v < n → (vY S c r v = true ↔ g c r = v) := by
    intro c r v hc hr hv
    unfold vY
    rw [hn]
    have hidx : n + (c * n + r) * n + v < 3 * (n * n) := by nlinarith
    rw [hW _ hidx]
    obtain ⟨d1, d2, d3⟩ := zqix (c := c) hpos hr hv
    simp only [wb, show ¬ (n + (c * n + r) * n + v < n) by omega, if_false,
      show n + (c * n + r) * n + v - n = (c * n + r) * n + v by omega, d1, d2, d3, decide_eq_true_eq]
  have hL' : vL S = L := by
    unfold vL
    rw [hn]
    have : (List.range n).filter (fun t => vW S t) = (List.range n).filter (fun t => decide (t < L)) := by
      apply List.filter_congr
      intro t ht
      rw [List.mem_range] at ht
      rw [hW t (by nlinarith)]
      simp [wb, ht]
    rw [this, zqgo]
    omega
  have hg0 : ∀ r (hr : r < L), g 0 r = (F₁ ⟨r, hr⟩).1 := fun r hr => by
    show (if (0 : ℕ) = 0 then _ else _) = _
    rw [if_pos rfl, dif_pos hr]
  have hg1 : ∀ r (hr : r < L + 1), g 1 r = (F₂ ⟨r, hr⟩).1 := fun r hr => by
    show (if (1 : ℕ) = 0 then _ else _) = _
    rw [if_neg (by omega), dif_pos hr]
  
  have hhead : zqdn S = true := by
    simp only [zqdn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true']
    refine ⟨⟨⟨by rw [hlenS, hm, hp], fun i hi => ?_⟩, ?_⟩, by rw [hn, hm, hp]⟩
    · rw [hm] at hi; exact zqh9 x w hi
    · rw [hm]; exact pair_zero x w
  have hgraph : zqdk S = true := by
    simp only [zqdk, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true']
    rw [hn]
    intro a ha
    refine ⟨fun b hb => ?_, ?_⟩
    · apply Bool.eq_iff_iff.mpr
      rw [hX ⟨a, ha⟩ ⟨b, hb⟩, hX ⟨b, hb⟩ ⟨a, ha⟩]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · cases hv : vX S a a
      · rfl
      · exact absurd ((hX ⟨a, ha⟩ ⟨a, ha⟩).mp hv) (G.loopless.irrefl _)
  have hlen : zqft S = true := by
    simp only [zqft, Bool.and_eq_true, decide_eq_true_eq, hL', hn]
    exact ⟨hL, hLn⟩
  have hstepF : ∀ {M : ℕ} [NeZero M] (i : ℕ) (hi : i < M),
      ((⟨i, hi⟩ : Fin M) + 1) = ⟨(i + 1) % M, Nat.mod_lt _ (by omega)⟩ := by
    intro M _ i hi
    ext
    rw [Fin.val_add]
    rcases Nat.lt_or_ge 1 M with hM | hM
    · rw [zq4g hM]
    · have : M = 1 := by omega
      subst this; simp
  have c0 := zqdz (S := S) (c := 0) (ℓ := L) G (g 0) hn (by rw [hL', Nat.add_zero]) hX
    (fun r v hr hv => hY 0 r v (by omega) hr hv) (by omega)
    (fun r hr => by rw [hg0 r hr]; exact (F₁ _).2)
    (fun r r' hr hr' h => by
      rw [hg0 r hr, hg0 r' hr'] at h
      have := hF₁ (Fin.ext h)
      exact congrArg Fin.val this)
    (fun r hr => by
      have hA := hadj₁ ⟨r, hr⟩
      rw [hstepF r hr] at hA
      have e1 : (⟨g 0 r, by rw [hg0 r hr]; exact (F₁ _).2⟩ : Fin n) = F₁ ⟨r, hr⟩ := Fin.ext (hg0 r hr)
      have e2 : (⟨g 0 ((r + 1) % L), by rw [hg0 _ (Nat.mod_lt _ (by omega))]; exact (F₁ _).2⟩ : Fin n) =
          F₁ ⟨(r + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (hg0 _ _)
      rw [e1, e2]; exact hA)
  have c1 := zqdz (S := S) (c := 1) (ℓ := L + 1) G (g 1) hn (by rw [hL']) hX
    (fun r v hr hv => hY 1 r v (le_refl 1) hr hv) (by omega)
    (fun r hr => by rw [hg1 r hr]; exact (F₂ _).2)
    (fun r r' hr hr' h => by
      rw [hg1 r hr, hg1 r' hr'] at h
      have := hF₂ (Fin.ext h)
      exact congrArg Fin.val this)
    (fun r hr => by
      have hA := hadj₂ ⟨r, hr⟩
      rw [hstepF r hr] at hA
      have e1 : (⟨g 1 r, by rw [hg1 r hr]; exact (F₂ _).2⟩ : Fin n) = F₂ ⟨r, hr⟩ := Fin.ext (hg1 r hr)
      have e2 : (⟨g 1 ((r + 1) % (L + 1)), by rw [hg1 _ (Nat.mod_lt _ (by omega))]; exact (F₂ _).2⟩ : Fin n) =
          F₂ ⟨(r + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext (hg1 _ _)
      rw [e1, e2]; exact hA)
  simp only [vfy, hhead, hgraph, hlen, c0.1, c0.2.1, c0.2.2, c1.1, c1.2.1, c1.2.2, Bool.and_self]

end zq4d

end PLM908

section PLM909

namespace zq4d

open Computability Turing

theorem zqid : OMA.S_mo_314508.InNP OMA.S_mo_314508.NearlyEqualCyclePair := by
  refine ⟨Polynomial.C 3 * Polynomial.X, fun p => vfy (OMA.S_mo_314508.encodePair p), ?_, fun x => ?_⟩
  · have hE : zq0 OMA.S_mo_314508.encodePair (id : List Bool → List Bool)
        OMA.S_mo_314508.encodePair :=
      (zq12 (id : List Bool → List Bool)).zq8m fun _ => rfl
    exact zqgi.zqd2 (hE.comp zqjh)
  · constructor
    · intro h
      obtain ⟨w, hw, hv⟩ := zqhc h
      exact ⟨w, by simp [hw], hv⟩
    · rintro ⟨w, _, hv⟩
      exact zqia hv

theorem zqhn : OMA.S_mo_314508.NPHard OMA.S_mo_314508.NearlyEqualCyclePair :=
  zqgi.zqej (zq5d.trans
    ⟨zqc1, zqh0, fun I => zqex I⟩)

theorem main' : OMA.S_mo_314508.InNP OMA.S_mo_314508.NearlyEqualCyclePair ∧
    OMA.S_mo_314508.NPHard OMA.S_mo_314508.NearlyEqualCyclePair := ⟨zqid, zqhn⟩

end zq4d

end PLM909

theorem OMA.solution : type_of% @OMA.S_mo_314508.main := zq4d.main'
