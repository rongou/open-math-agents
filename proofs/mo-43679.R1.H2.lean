import OMAReductions.R_mo_43679_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-43679.lean (author @jonradoff)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_mo_43679), followed by this step's proof.
-- Credit: @jonradoff

/-!
EDGE-TRIPLE PARTITION restricted to cubic graphs is NP-complete.

Membership in NP: the verifier reads the framed input, tries every vertex count n up to the input
length, checks that the matrix is the upper triangle of a cubic graph and that the threshold bits are
a binary expansion, and reads from the witness one label per edge; every label class must have 0 or 3
edges, and the classes' incident vertex counts must sum to at most the threshold.

NP-hardness: Cook-Levin to 3-SAT, 3-SAT to monotone not-all-equal 3-SAT, then a gadget graph with one
176-vertex block per clause (a clause path, one ring segment per occurrence linked along each
variable's occurrences, and a copy of K33 with one subdivided edge hung on every marked edge), which is
cubic and triangle-free. In a triangle-free cubic graph on N vertices every triple of edges touches at
least 4 vertices, so a partition of total cost 2N is a partition into claws and paths of three edges;
the gadget has one iff the formula is satisfiable. The construction follows Bulteau, Fertin, Labarre,
Rizzi and Rusu, J. Graph Theory 98(4) (2021), Theorem 5.6 with Lemmas 5.1 and 5.2, and the COCOON 2016
paper of the same group (Theorem 4), with a modified gadget.

Most of the machine-model library below (polynomial-time TM2 composition and combinators, Karp
reductions, Cook-Levin, 3-SAT) is adapted from Google DeepMind's formal-papers (PaperLib,
https://github.com/google-deepmind/formal-papers, commit e40841e338), licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). Changes: unused declarations removed, ported
from Lean 4.36 to Lean 4.33.1 with the platform's Mathlib, comments removed, private declarations made
public, declared identifiers shortened (names q...), blank lines removed and indentation reduced by one
column to fit the 512 KiB limit.
-/

section PLM32
section
namespace Polynomial
theorem q51 (p : Polynomial ℕ) : Monotone (fun n : ℕ ↦ p.eval n) := by
 induction p using Polynomial.induction_on' with
 | add r s hr hs =>
   intro a b hab; simp only [Polynomial.eval_add]; exact Nat.add_le_add (hr hab) (hs hab)
 | monomial k c =>
   intro a b hab; simp only [Polynomial.eval_monomial]
   exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)
end Polynomial
namespace Turing
open Computability StateTransition
lemma qg {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
   {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
   (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
 cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩
lemma q7s {σ : Type*} (f : σ → Option σ) (n : ℕ) :
   (flip bind f)^[n] none = none := by
 induction n with
 | zero => rfl
 | succ n ih => rw [Function.iterate_succ_apply]; exact ih
lemma q3q {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
   (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
 rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]
lemma q8 {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
   {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
   ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
 rcases h with ⟨s, hs, hev⟩
 exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [q3q f s hstep, hev]⟩
lemma qe {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
   {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
   (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
   ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
 rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
 exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩
noncomputable def q1v {K : Type} [DecidableEq K] [Fintype K]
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
 have hinit : initList tm L = c₀ := qg hc₀.1.symm hc₀.2.1.symm fun k ↦ by
   change dite (k = k₀) _ _ = c₀.stk k
   split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
 have hhalt : haltList tm L' = c₁ := qg hc₁.1.symm hc₁.2.1.symm fun k ↦ by
   change dite (k = k₁) _ _ = c₁.stk k
   split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
 refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
 change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
   some (haltList tm L')
 rw [hinit, hhalt]; exact (Classical.choose_spec h).2
namespace TM2.Stmt
def q2b {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : Stmt Γ Λ σ → ℕ
 | .push _ _ q => q.q2b + 1
 | .peek _ _ q | .pop _ _ q | .load _ q => q.q2b
 | .branch _ q₁ q₂ => max q₁.q2b q₂.q2b
 | .goto _ | .halt => 0
@[simp]
lemma qf9 {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) (f : σ → Γ k)
   (q : Stmt Γ Λ σ) : (Stmt.push k f q).q2b = q.q2b + 1 := by rfl
@[simp]
lemma qf2 {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
   (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
   (Stmt.peek k f q).q2b = q.q2b := by rfl
@[simp]
lemma qfm {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
   (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
   (Stmt.pop k f q).q2b = q.q2b := by rfl
@[simp]
lemma qf1 {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (a : σ → σ) (q : Stmt Γ Λ σ) :
   (Stmt.load a q).q2b = q.q2b := by rfl
@[simp]
lemma qdw {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (c : σ → Bool)
   (q₁ q₂ : Stmt Γ Λ σ) :
   (Stmt.branch c q₁ q₂).q2b = max q₁.q2b q₂.q2b := by rfl
theorem qb8 {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
   (s : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
   ((TM2.stepAux s v S).stk k).length ≤ (S k).length + s.q2b := by
 induction s generalizing v S with
 | push k' f q ih =>
   simp only [TM2.stepAux, qf9]
   have h := ih v (Function.update S k' (f v :: S k'))
   by_cases hk : k = k'
   · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
   · simp only [Function.update_of_ne hk] at h; omega
 | peek k' f q ih => simpa only [TM2.stepAux, qf2] using ih (f v (S k').head?) S
 | pop k' f q ih =>
   simp only [TM2.stepAux, qfm]
   have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
   by_cases hk : k = k'
   · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
   · simpa only [Function.update_of_ne hk] using h
 | load a q ih => simpa only [TM2.stepAux, qf1] using ih (a v) S
 | branch c q₁ q₂ ih₁ ih₂ =>
   simp only [TM2.stepAux, qdw]; cases c v
   · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
   · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
 | goto _ | halt => simp [TM2.stepAux]
end TM2.Stmt
namespace FinTM2
def q5l (tm : FinTM2) : ℕ :=
 let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).q2b
theorem qa3 (tm : FinTM2) (l : tm.Λ) :
   (tm.m l).q2b ≤ tm.q5l := by
 let _ := tm.ΛFin; exact Finset.le_sup (f := fun l' ↦ (tm.m l').q2b) (Finset.mem_univ l)
theorem qcf (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
   ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
     ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + tm.q5l := by
 rcases c with ⟨_ | l, v, S⟩
 · simp [FinTM2.step, TM2.step] at h
 · rw [← Option.some.inj h]
   exact (TM2.Stmt.qb8 (tm.m l) v S k).trans
     (Nat.add_le_add_left (tm.qa3 l) _)
theorem q9z (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
   (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
   ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
     ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * tm.q5l := by
 induction t generalizing c with
 | zero => obtain rfl : c = c' := Option.some.inj h; simp
 | succ t ih =>
   rcases hstep : tm.step c with _ | c₁
   · rw [Function.iterate_succ_apply] at h
     change (flip bind tm.step)^[t] (tm.step c) = some c' at h
     rw [hstep, q7s] at h; cases h
   · rw [q3q tm.step t hstep] at h
     have h₁ := tm.qcf hstep k
     have h₂ := ih h
     rw [Nat.succ_mul]; omega
end FinTM2
lemma qb3 (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
   ((initList tm L).stk k).length ≤ L.length := by
 simp only [initList]; split_ifs with h <;> [ (subst h; exact le_rfl); simp ]
theorem TM2OutputsInTime.length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
   {L' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm L (some L') m) :
   L'.length ≤ L.length + m * tm.q5l := by
 have hiter := tm.q9z h.steps h.evals_in_steps tm.k₁
 have hk₁ : ((haltList tm L' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₁) = L' := by simp [haltList]
 rw [hk₁] at hiter
 exact hiter.trans (Nat.add_le_add (qb3 tm L tm.k₁)
   (Nat.mul_le_mul_right _ h.steps_le_m))
def TM2OutputsInTime.mono {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
   {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
   (h : TM2OutputsInTime tm L L' m₁) (hm : m₁ ≤ m₂) : TM2OutputsInTime tm L L' m₂ where
 toEvalsTo := h.toEvalsTo
 steps_le_m := h.steps_le_m.trans hm
noncomputable def TM2ComputableInPolyTime.q45 {α β αΓ βΓ : Type}
   {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
   (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
 Polynomial.X + Polynomial.C h.tm.q5l * h.time
@[simp]
lemma TM2ComputableInPolyTime.qbs {α β αΓ βΓ : Type}
   {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
   (h : TM2ComputableInPolyTime ea eb f) (n : ℕ) :
   h.q45.eval n = n + h.tm.q5l * h.time.eval n := by simp [q45]
theorem TM2ComputableInPolyTime.q6m {α β αΓ βΓ : Type}
   {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
   (h : TM2ComputableInPolyTime ea eb f) (a : α) :
   (eb (f a)).length ≤ h.q45.eval (ea a).length := by
 have hout := (h.outputsFun a).length_le
 simp only [List.length_map] at hout
 rw [qbs, mul_comm]; exact hout
end Turing
namespace Computability
open Turing
def q6 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
   List (αΓ ⊕ βΓ) :=
 (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr
lemma q9q {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
   q6 ea eb p = (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr := by rfl
@[simp]
lemma q1k {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
   (a : α) (b : β) :
   q6 ea eb (a, b) = (ea a).map Sum.inl ++ (eb b).map Sum.inr := by rfl
@[simp]
lemma q4r {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
   (p : α × β) : (q6 ea eb p).length = (ea p.1).length + (eb p.2).length := by
 simp [q6]
@[simp]
lemma qc7 {α β αΓ βΓ : Type}
   (ea : Encoding α αΓ) (eb : Encoding β βΓ) :
   (encodingProd ea eb).encode = q6 ea.encode eb.encode := by rfl
def q1 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
   (f : α → β) : Prop :=
 Nonempty (TM2ComputableInPolyTime ea eb f)
@[simp]
lemma qt {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
   {f : α → β} :
   q1 ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) := Iff.rfl
theorem q1.q36 {α β αΓ βΓ : Type}
   {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : q1 ea eb f) :
   ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length :=
 let ⟨h⟩ := hf; ⟨h.q45, h.q6m⟩
end Computability
end
end PLM32
section PLM33
section
namespace Turing
open Computability StateTransition
noncomputable def q17 (α : Type) : Option α := by
 classical exact if h : Nonempty α then some (Classical.choice h) else none
lemma q1d {α : Type} (x : α) : (q17 α).isSome := by
 classical simp [q17, show Nonempty α from ⟨x⟩]
def q5v {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
   List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
 | [], q => q
 | x :: xs, q => .push k (fun _ ↦ x) (q5v k xs q)
lemma qar {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
   (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
   TM2.stepAux (q5v k L q) v S =
     TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
 induction L generalizing S with
 | nil => simp [q5v]
 | cons x xs ih =>
   simp only [q5v, TM2.stepAux, ih, Function.update_idem, Function.update_self,
     List.reverse_cons, List.append_assoc, List.singleton_append]
abbrev qcp (αΓ βΓ : Type) : Bool → Type | false => αΓ | true => βΓ
def q9t (αΓ βΓ : Type) (w₀ : List βΓ) :
   Bool → TM2.Stmt (qcp αΓ βΓ) Bool Bool
 | false =>
   .pop false (fun _ o ↦ o.isSome)
     (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ false))
       (.load (fun _ ↦ false) (.goto fun _ ↦ true)))
 | true => q5v true (w₀.reverse : List (qcp αΓ βΓ true)) .halt
def q8a (αΓ βΓ : Type) (l : Option Bool) (u : List αΓ) (v : List βΓ) :
   TM2.Cfg (qcp αΓ βΓ) Bool Bool :=
 ⟨l, false, fun | false => u | true => v⟩
noncomputable def q3y {α β αΓ βΓ : Type} [Fintype αΓ]
   (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
   TM2ComputableInPolyTime ea eb (fun _ ↦ b₀) where
 tm :=
   { K := Bool, k₀ := false, k₁ := true, Γ := qcp αΓ βΓ, Λ := Bool, main := false,
     σ := Bool, initialState := false, m := q9t αΓ βΓ (eb b₀) }
 inputAlphabet := Equiv.refl αΓ
 outputAlphabet := Equiv.refl βΓ
 time := Polynomial.X + Polynomial.C 2
 outputsFun a := by
   let w₀ := eb b₀
   let L := (ea a).map (Equiv.refl αΓ).invFun
   have hclear : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
       (flip bind (TM2.step (q9t αΓ βΓ w₀)))^[s]
         (some (q8a αΓ βΓ (some false) u [])) =
         some (q8a αΓ βΓ (some true) [] []) := fun u ↦ by
     induction u with
     | nil =>
       refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
       exact congrArg some (qg rfl rfl fun b ↦ by cases b <;> rfl)
     | cons _ _ ih =>
       rw [List.length_cons, Nat.add_right_comm]
       refine q8 ?_ ih
       exact congrArg some (qg rfl rfl fun b ↦ by cases b <;> rfl)
   have hwrite : ∃ s ≤ 1,
       (flip bind (TM2.step (q9t αΓ βΓ w₀)))^[s]
         (some (q8a αΓ βΓ (some true) [] [])) =
         some (q8a αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun)) := by
     refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
     dsimp only [TM2.step, q9t, q8a]
     rw [qar, List.reverse_reverse]
     exact congrArg some (qg rfl rfl fun b ↦ by cases b <;> simp [Equiv.refl])
   refine TM2OutputsInTime.mono
     (q1v false true (qcp αΓ βΓ) Bool false Bool false
       (q9t αΓ βΓ w₀) L (w₀.map (Equiv.refl βΓ).invFun) ((L.length + 1) + 1)
       (q8a αΓ βΓ (some false) L [])
       (q8a αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun))
       ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
       ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩
       (qe (hclear L) hwrite)) ?_
   simp only [L, List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
   omega
@[simp]
lemma qer {α β αΓ βΓ : Type} [Fintype αΓ]
   (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
   (q3y ea eb b₀).time = Polynomial.X + Polynomial.C 2 := by rfl
def q2u {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
   (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
   (getσ : σ' → σ) (setσ : σ' → σ → σ') :
   TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
 | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (q2u injK injΛ onHalt getσ setσ q)
 | .peek k f q =>
   .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (q2u injK injΛ onHalt getσ setσ q)
 | .pop k f q =>
   .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (q2u injK injΛ onHalt getσ setσ q)
 | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (q2u injK injΛ onHalt getσ setσ q)
 | .branch c q₁ q₂ =>
   .branch (fun s ↦ c (getσ s))
     (q2u injK injΛ onHalt getσ setσ q₁) (q2u injK injΛ onHalt getσ setσ q₂)
 | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
 | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt
def q14 {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
   (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
   (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
   (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
 ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩
lemma qe0 {K K' : Type} [DecidableEq K] [DecidableEq K']
   {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
   (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
   (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
   (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
   (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
   (hgetStk : ∀ S k, mkStk S (injK k) = S k)
   (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
   (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
   TM2.stepAux (q2u injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
     q14 injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
 induction s generalizing v S with
 | push k f q ih => simp only [q2u, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
 | peek k f q ih => simp only [q2u, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
 | pop k f q ih => simp only [q2u, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
 | load a q ih => simp only [q2u, TM2.stepAux, hget, hset]; exact ih _ S
 | branch c q₁ q₂ ih₁ ih₂ =>
   simp only [q2u, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
 | goto l => simp [q2u, TM2.stepAux, q14, hget]
 | halt => cases onHalt <;> rfl
lemma q5d {K K' : Type} [DecidableEq K] [DecidableEq K']
   {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
   (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
   (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
   (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
   (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
   (hgetStk : ∀ S k, mkStk S (injK k) = S k)
   (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
   (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
   (hM : ∀ l, M' (injΛ l) = q2u injK injΛ onHalt getσ setσ (M₀ l))
   (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
   (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
   (flip bind (TM2.step M'))^[t] (some (q14 injK injΛ onHalt mkσ mkStk c)) =
     some (q14 injK injΛ onHalt mkσ mkStk c') := by
 induction t generalizing c with
 | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
 | succ t ih =>
   rcases c with ⟨_ | l, v, S⟩
   · rw [Function.iterate_succ_apply] at ht
     change (flip bind (TM2.step M₀))^[t] none = some c' at ht
     rw [q7s] at ht; cases ht
   · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
     rw [q3q _ t hstep₀] at ht
     have hstep : TM2.step M' (q14 injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
         some (q14 injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
       change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
       rw [hM l, qe0 injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
     rw [q3q _ t hstep]; exact ih ht
def q23 {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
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
lemma qy {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
   {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
   (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
   (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
   (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
   (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
   (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
   (hM : M lLoop = q23 kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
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
       refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
       change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
     | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
   | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
 · induction u generalizing acc with
   | nil =>
     refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
     change some (TM2.stepAux (M lLoop) v₀ _) = _
     rw [hM, hd]; dsimp only [q23, TM2.stepAux]
     rw [Function.update_of_ne hne, Function.update_self]
     simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
       List.reverse_nil, List.map_nil, List.nil_append]
     cases onEmpty <;> exact congrArg some (qg rfl rfl (hstk_eq [] acc))
   | cons x xs ih =>
     rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
       List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
     refine q8 ?_ (ih (tr x :: acc))
     change some (TM2.stepAux (M lLoop) v₀ _) = _
     rw [hM, hd]; dsimp only [q23, TM2.stepAux]
     rw [Function.update_of_ne hne, Function.update_self]
     simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
       Option.getD_some]
     refine congrArg some (qg rfl rfl fun k ↦ ?_)
     dsimp only
     by_cases hk : k = kDst
     · subst hk
       rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
         Function.update_self]
     · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
         Function.update_of_ne hk]; rfl
abbrev q56 (αΓ βΓ : Type) : Fin 3 → Type | 0 => αΓ | 1 | 2 => βΓ
def q4z (αΓ βΓ : Type) (bOpt : Option βΓ) (p : αΓ → Option βΓ) :
   Bool → TM2.Stmt (q56 αΓ βΓ) Bool (Option (Option βΓ))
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
 | true => q23 1 2 id (fun v ↦ v.getD none) (fun o ↦ o.map some) none true none bOpt
def q24 (αΓ βΓ : Type) (l : Option Bool) (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
   TM2.Cfg (q56 αΓ βΓ) Bool (Option (Option βΓ)) :=
 ⟨l, none, fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩
noncomputable def q1z (αΓ βΓ : Type)
   [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
   TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
     (List.filterMap p) where
 tm :=
   { K := Fin 3, k₀ := 0, k₁ := 2, Γ := q56 αΓ βΓ, Λ := Bool, main := false,
     σ := Option (Option βΓ), initialState := none,
     Γk₀Fin := inferInstanceAs (Fintype αΓ), m := q4z αΓ βΓ (q17 βΓ) p }
 inputAlphabet := Equiv.refl αΓ
 outputAlphabet := Equiv.refl βΓ
 time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
 outputsFun L := by
   let bOpt := q17 βΓ
   let qb := q4z αΓ βΓ bOpt p
   have hev : ∃ s ≤ 2 * L.length + 2,
       (flip bind (TM2.step qb))^[s] (some (q24 αΓ βΓ (some false) L [] [])) =
         some (q24 αΓ βΓ none [] [] (L.filterMap p)) := by
     rcases hb : bOpt with _ | b₀
     · have hp_none : ∀ a, p a = none := fun a ↦ by
         rcases hpa : p a with _ | b; · rfl
         have h := q1d b; change bOpt.isSome = true at h; rw [hb] at h; cases h
       have hflt : L.filterMap p = [] := by
         induction L with | nil => rfl | cons a _ ih => simp [hp_none a, ih]
       rw [hflt]
       have hclr : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
           (flip bind (TM2.step qb))^[s] (some (q24 αΓ βΓ (some false) u [] [])) =
             some (q24 αΓ βΓ none [] [] []) := fun u ↦ by
         induction u with
         | nil =>
           refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
           change some (TM2.stepAux (qb false) none _) = _
           simp only [qb, q4z, hb, TM2.stepAux, q24]
           exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
         | cons _ _ ih =>
           rw [List.length_cons, Nat.add_right_comm]
           refine q8 ?_ ih
           change some (TM2.stepAux (qb false) none _) = _
           simp only [qb, q4z, hb, TM2.stepAux, q24]
           exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
       rcases hclr L with ⟨s, hs, h⟩; exact ⟨s, hs.trans (by omega), h⟩
     · have h1 : ∀ (u : List αΓ) (acc : List βΓ), ∃ s ≤ u.length + 1,
           (flip bind (TM2.step qb))^[s] (some (q24 αΓ βΓ (some false) u acc [])) =
             some (q24 αΓ βΓ (some true) [] ((u.filterMap p).reverse ++ acc) []) := by
         intro u; induction u with
         | nil =>
           intro acc; refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
           change some (TM2.stepAux (qb false) none _) = _
           simp only [qb, q4z, hb, TM2.stepAux, q24, List.filterMap_nil,
             List.reverse_nil, List.nil_append]
           exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
         | cons a as ih =>
           intro acc; rw [List.length_cons, Nat.add_right_comm]
           rcases hpa : p a with _ | b
           · simp only [List.filterMap_cons_none hpa]
             refine q8 ?_ (ih acc)
             change some (TM2.stepAux (qb false) none _) = _
             dsimp only [qb, q4z]
             rw [hb]
             dsimp only [TM2.stepAux, q24, List.head?_cons, Option.map_some]
             rw [hpa]
             exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
           · simp only [List.filterMap_cons_some hpa, List.reverse_cons, List.append_assoc,
               List.singleton_append]
             refine q8 ?_ (ih (b :: acc))
             change some (TM2.stepAux (qb false) none _) = _
             dsimp only [qb, q4z]
             rw [hb]
             dsimp only [TM2.stepAux, q24, List.head?_cons, Option.map_some]
             rw [hpa]
             exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
       have h1L := h1 L []; rw [List.append_nil] at h1L
       let emptyStk : ∀ k : Fin 3, List (q56 αΓ βΓ k) := fun _ ↦ []
       have hcfg_mid : q24 αΓ βΓ (some true) [] (L.filterMap p).reverse [] =
           ⟨some true, none,
             Function.update (Function.update emptyStk 1 (L.filterMap p).reverse) 2 []⟩ :=
         qg rfl rfl fun i ↦ by fin_cases i <;> rfl
       rw [hcfg_mid] at h1L
       have h2 := qy qb 1 2 (by decide) id
         (fun v ↦ v.getD none) (fun o ↦ o.map some) none (fun _ ↦ rfl) rfl
         true none bOpt q1d rfl emptyStk (L.filterMap p).reverse []
       rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
       have hcfg_end :
           (⟨none, none, Function.update (Function.update emptyStk 1 []) 2 (L.filterMap p)⟩ :
             TM2.Cfg (q56 αΓ βΓ) Bool (Option (Option βΓ))) =
           q24 αΓ βΓ none [] [] (L.filterMap p) :=
         qg rfl rfl fun i ↦ by fin_cases i <;> rfl
       rw [hcfg_end] at h2
       rcases qe h1L h2 with ⟨s, hs, htot⟩
       exact ⟨s, hs.trans (by have := List.length_filterMap_le p L; omega), htot⟩
   let instΓ0 : Fintype (q56 αΓ βΓ 0) := inferInstanceAs (Fintype αΓ)
   have hmapL : List.map (Equiv.refl αΓ).invFun L = L := List.map_id L
   have hmapOut : List.map (Equiv.refl βΓ).invFun (L.filterMap p) = L.filterMap p :=
     List.map_id (L.filterMap p)
   dsimp only [id_eq]
   rw [hmapL, hmapOut]
   refine TM2OutputsInTime.mono
     (@q1v (Fin 3) _ _ 0 2 (q56 αΓ βΓ) instΓ0 Bool _ false
       (Option (Option βΓ)) _ none qb (L : List (q56 αΓ βΓ 0))
       (L.filterMap p : List (q56 αΓ βΓ 2)) (2 * L.length + 2)
       (q24 αΓ βΓ (some false) L [] [])
       (q24 αΓ βΓ none [] [] (L.filterMap p))
       ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
       ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev) ?_
   simp
@[simp]
lemma qc3 (αΓ βΓ : Type)
   [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
   (q1z αΓ βΓ p).time =
     Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl
noncomputable def q7g {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
   (ea : α → List αΓ) (eb : β → List βΓ) :
   TM2ComputableInPolyTime (q6 ea eb) ea Prod.fst :=
 let M := q1z (αΓ ⊕ βΓ) αΓ Sum.getLeft?
 { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
   outputsFun := fun p ↦ by
     have hflt : (q6 ea eb p).filterMap Sum.getLeft? = ea p.1 := by
       simp [q9q, Function.comp_def]
     simpa only [id_eq, hflt] using M.outputsFun (q6 ea eb p) }
@[simp]
lemma qf8 {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
   (ea : α → List αΓ) (eb : β → List βΓ) :
   (q7g ea eb).time =
     Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl
noncomputable def q7j {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
   (ea : α → List αΓ) (eb : β → List βΓ) :
   TM2ComputableInPolyTime (q6 ea eb) eb Prod.snd :=
 let M := q1z (αΓ ⊕ βΓ) βΓ Sum.getRight?
 { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
   outputsFun := fun p ↦ by
     have hflt : (q6 ea eb p).filterMap Sum.getRight? = eb p.2 := by
       simp [q9q, Function.comp_def]
     simpa only [id_eq, hflt] using M.outputsFun (q6 ea eb p) }
@[simp]
lemma qev {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
   (ea : α → List αΓ) (eb : β → List βΓ) :
   (q7j ea eb).time =
     Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl
end Turing
namespace Computability
open Turing
theorem q1f {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
   q1 ea ea id := by
 let _ := Fintype.ofFinite αΓ
 exact ⟨idComputableInPolyTime ea⟩
theorem q2z {α β αΓ βΓ : Type} [Finite αΓ]
   (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
   q1 ea eb (fun _ ↦ b₀) := by
 let _ := Fintype.ofFinite αΓ
 exact ⟨q3y ea eb b₀⟩
theorem q3f {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
   (ea : α → List αΓ) (eb : β → List βΓ) :
   q1 (q6 ea eb) ea Prod.fst := by
 let _ := Fintype.ofFinite αΓ
 let _ := Fintype.ofFinite βΓ
 exact ⟨q7g ea eb⟩
theorem q3b {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
   (ea : α → List αΓ) (eb : β → List βΓ) :
   q1 (q6 ea eb) eb Prod.snd := by
 let _ := Fintype.ofFinite αΓ
 let _ := Fintype.ofFinite βΓ
 exact ⟨q7j ea eb⟩
end Computability
end
end PLM33
section PLM34
section
namespace Turing
open Computability StateTransition
abbrev qjv (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit
abbrev qme (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool
abbrev qlr {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
   qjv K₁ K₂ → Type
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
 let K' := qjv h₁.tm.K h₂.tm.K
 let Γ' := qlr h₁.tm.Γ h₂.tm.Γ βΓ
 let Λ' := qme h₁.tm.Λ h₂.tm.Λ
 let σ' := h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)
 let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
 let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
 let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
 let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
 let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
 let qb : Λ' → TM2.Stmt Γ' Λ' σ' := fun
   | .inl (.inl l) =>
     q2u injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
   | .inr false =>
     q23 (injK₁ h₁.tm.k₁) (.inr ()) h₁.outputAlphabet
       (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none)) v₀
       (.inr false) (some (.inr true)) (q17 βΓ)
   | .inr true =>
     q23 (.inr ()) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
       (fun s ↦ s.2.2.2) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o)) v₀
       (.inr true) (some (injΛ₂ h₂.tm.main)) (q17 (h₂.tm.Γ h₂.tm.k₀))
   | .inl (.inr l) =>
     q2u injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
 let B₁ := h₁.q45
 let pTime : Polynomial ℕ := h₁.time + Polynomial.C 2 * B₁ + Polynomial.C 2 + h₂.time.comp B₁
 let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
 refine
   { tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ',
             Λ := Λ', main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀,
             Γk₀Fin := instΓk₀, m := qb }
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
     (flip bind (TM2.step qb))^[s]
       (some (q14 injK₁ injΛ₁ (some (.inr false))
         (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
       some (q14 injK₁ injΛ₁ (some (.inr false))
         (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
   ⟨hout₁.steps, hout₁.steps_le_m, q5d injK₁ injΛ₁ (some (.inr false))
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
     (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) qb (fun _ ↦ rfl)
     hout₁.steps
     (by exact hout₁.evals_in_steps)⟩
 have hcfg₁_end : q14 injK₁ injΛ₁ (some (.inr false))
     (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
     ⟨some (.inr false), v₀,
       Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :=
   qg rfl rfl fun
     | .inl (.inl k) => by
       dsimp only [q14, mkStk₁, halt₁, haltList, emptyStk]
       rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
       by_cases hk : k = h₁.tm.k₁
       · subst hk; simp [injK₁]
       · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
           hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
     | .inl (.inr _) | .inr () => rfl
 rw [hcfg₁_end] at hp₁
 have hp_rev₁ := qy qb (injK₁ h₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
   h₁.outputAlphabet (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none))
   v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (q17 βΓ) q1d rfl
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
 have hp_rev₂ := qy qb (.inr ()) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
   h₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
   (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o))
   v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ h₂.tm.main)) (q17 (h₂.tm.Γ h₂.tm.k₀))
   q1d rfl emptyStk (mid.reverse : List (Γ' (.inr ())))
   ([] : List (Γ' (injK₂ h₂.tm.k₀)))
 have hmid_map : mid.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
 rw [hmid_map] at hp_rev₂
 have hcfg₂_start :
     (⟨some (injΛ₂ h₂.tm.main), v₀,
       Function.update (Function.update emptyStk (.inr ()) []) (injK₂ h₂.tm.k₀) in₂⟩ :
       TM2.Cfg Γ' Λ' σ') =
     q14 injK₂ injΛ₂ none (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
   qg rfl rfl fun
     | .inl (.inl _) | .inr () => rfl
     | .inl (.inr k) => by
       dsimp only [q14, mkStk₂, init₂, initList, emptyStk]
       by_cases hk : k = h₂.tm.k₀
       · subst hk; simp [injK₂]
       · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
           hk (Sum.inr.inj (Sum.inl.inj h))),
           Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
         simp [hk]
 rw [hcfg₂_start] at hp_rev₂
 have hout₂ := h₂.outputsFun (f a)
 have hp₂ : ∃ s ≤ h₂.time.eval mid.length,
     (flip bind (TM2.step qb))^[s]
       (some (q14 injK₂ injΛ₂ none
         (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
       some (q14 injK₂ injΛ₂ none
         (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
   ⟨hout₂.steps, hout₂.steps_le_m, q5d injK₂ injΛ₂ none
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
     (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) qb (fun _ ↦ rfl)
     hout₂.steps
     (by exact hout₂.evals_in_steps)⟩
 have hev_final : ∃ s ≤ pTime.eval (ea a).length,
     (flip bind (TM2.step qb))^[s]
       (some (q14 injK₁ injΛ₁ (some (.inr false))
         (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
       some (q14 injK₂ injΛ₂ none
         (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
   rcases qe (qe (qe hp₁ hp_rev₁) hp_rev₂)
     hp₂ with ⟨s, hs, hev⟩
   have hmid_le : mid.length ≤ B₁.eval (ea a).length := h₁.q6m a
   have ht2_le : h₂.time.eval mid.length ≤ (h₂.time.comp B₁).eval (ea a).length := by
     rw [Polynomial.eval_comp]; exact h₂.time.q51 hmid_le
   have hout₁_len : out₁.length = mid.length := by simp [out₁]
   have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
   refine ⟨s, hs.trans ?_, hev⟩
   simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
 refine @q1v K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
   (injΛ₁ h₁.tm.main) σ' _ v₀ qb (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
   (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (pTime.eval (ea a).length)
   (q14 injK₁ injΛ₁ (some (.inr false))
     (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
   (q14 injK₂ injΛ₂ none
     (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
   ⟨rfl, rfl, by simp [q14, mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
   ⟨rfl, rfl, by simp [q14, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev_final
 · rcases j with ((k | _) | ⟨⟩)
   · simp [q14, mkStk₁, init₁, initList, show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
   · rfl
   · rfl
 · rcases j with ((_ | k) | ⟨⟩)
   · rfl
   · simp [q14, mkStk₂, halt₂, haltList, show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
   · rfl
abbrev qjq (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6
abbrev qm7 (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7
abbrev qlo {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
   (αΓ βΓ γΓ : Type) : qjq K₁ K₂ → Type
 | .inl (.inl k) => Γ₁ k
 | .inl (.inr k) => Γ₂ k
 | .inr 0 | .inr 1 | .inr 2 => αΓ
 | .inr 3 => βΓ
 | .inr 4 => γΓ
 | .inr 5 => βΓ ⊕ γΓ
abbrev qgo (αΓ Γ₁₀ Γ₂₀ βΓ γΓ : Type) :=
 Option (αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))
noncomputable def TM2ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type}
   [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
   {f₁ : α → β} {f₂ : α → γ}
   (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime ea ec f₂) :
   TM2ComputableInPolyTime ea (q6 eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
 let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
 let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
 let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
 let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
 let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
 let _ : Fintype αΓ := Fintype.ofEquiv _ h₁.inputAlphabet
 let K' := qjq h₁.tm.K h₂.tm.K
 let Γ' := qlo h₁.tm.Γ h₂.tm.Γ αΓ βΓ γΓ
 let Λ' := qm7 h₁.tm.Λ h₂.tm.Λ
 let Scratch := qgo αΓ (h₁.tm.Γ h₁.tm.k₀) (h₂.tm.Γ h₂.tm.k₀) βΓ γΓ
 let σ' := h₁.tm.σ × h₂.tm.σ × Scratch
 let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
 let mkScr : Scratch → σ' := fun x ↦ (h₁.tm.initialState, h₂.tm.initialState, x)
 let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
 let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
 let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
 let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
 let qb : Λ' → TM2.Stmt Γ' Λ' σ' := fun
   | .inr 0 =>
     match q17 αΓ with
     | none => .goto (fun _ ↦ .inr 1)
     | some d =>
       .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
         (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
           (.push (.inr 1) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
             (.push (.inr 2) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
               (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
           (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
   | .inr 1 =>
     q23 (.inr 1) (injK₁ h₁.tm.k₀) h₁.inputAlphabet.symm
       (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
       (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀
       (.inr 1) (some (injΛ₁ h₁.tm.main)) (q17 (h₁.tm.Γ h₁.tm.k₀))
   | .inl (.inl l) =>
     q2u injK₁ injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
   | .inr 2 =>
     q23 (injK₁ h₁.tm.k₁) (.inr 3) h₁.outputAlphabet
       (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
       (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀
       (.inr 2) (some (.inr 3)) (q17 βΓ)
   | .inr 3 =>
     q23 (.inr 2) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
       (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
       (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀
       (.inr 3) (some (injΛ₂ h₂.tm.main)) (q17 (h₂.tm.Γ h₂.tm.k₀))
   | .inl (.inr l) =>
     q2u injK₂ injΛ₂ (some (.inr 4))
       (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
   | .inr 4 =>
     q23 (injK₂ h₂.tm.k₁) (.inr 4) h₂.outputAlphabet
       (fun s ↦ match s.2.2 with
         | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
       (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀
       (.inr 4) (some (.inr 5)) (q17 γΓ)
   | .inr 5 =>
     q23 (.inr 4) (.inr 5) Sum.inr
       (fun s ↦ match s.2.2 with
         | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
       (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
       (.inr 5) (some (.inr 6)) (q17 (βΓ ⊕ γΓ))
   | .inr 6 =>
     q23 (.inr 3) (.inr 5) Sum.inl
       (fun s ↦ match s.2.2 with
         | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
       (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
       (.inr 6) none (q17 (βΓ ⊕ γΓ))
 let B₁ := h₁.q45
 let B₂ := h₂.q45
 let pTime : Polynomial ℕ :=
   Polynomial.C 3 * Polynomial.X + Polynomial.C 7 + h₁.time + h₂.time +
     Polynomial.C 2 * B₁ + Polynomial.C 2 * B₂
 refine
   { tm := { K := K', k₀ := .inr 0, k₁ := .inr 5, Γ := Γ', Λ := Λ', main := .inr 0,
             σ := σ', initialState := v₀, Γk₀Fin := inferInstanceAs (Fintype αΓ), m := qb }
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
 have hmap_out : List.map (Equiv.refl (βΓ ⊕ γΓ)).invFun (q6 eb ec (f₁ a, f₂ a)) =
     y₁.map Sum.inl ++ y₂.map Sum.inr := by
   rw [q1k]; exact List.map_id _
 rw [hmap_in, hmap_out]
 have hp0 : ∃ s ≤ L.length + 1,
     (flip bind (TM2.step qb))^[s]
       (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
       some ⟨some (.inr 1), v₀,
         Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
           (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
   rcases ha : q17 αΓ with _ | d
   · cases hL : L with
     | nil =>
       refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
       change some (TM2.stepAux (qb (.inr 0)) v₀ _) = _
       simp only [qb, ha, TM2.stepAux]
       exact congrArg some (qg rfl rfl fun j ↦ by
         rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
     | cons x _ => have h := q1d x; rw [ha] at h; cases h
   · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1,
         (flip bind (TM2.step qb))^[s]
           (some ⟨some (.inr 0), v₀,
             Function.update (Function.update (Function.update emptyStk (.inr 0) u) (.inr 2) r₂)
               (.inr 1) r₁⟩) =
           some ⟨some (.inr 1), v₀,
             Function.update (Function.update emptyStk (.inr 2) (u.reverse ++ r₂))
               (.inr 1) (u.reverse ++ r₁)⟩ := by
       intro u; induction u with
       | nil =>
         intro r₁ r₂; refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
         change some (TM2.stepAux (qb (.inr 0)) v₀ _) = _
         simp only [qb, ha, TM2.stepAux, mkScr, v₀]
         exact congrArg some (qg rfl rfl fun j ↦ by
           rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
       | cons x xs ih =>
         intro r₁ r₂
         rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
           List.singleton_append, List.append_assoc, List.singleton_append]
         refine q8 ?_ (ih (x :: r₁) (x :: r₂))
         change some (TM2.stepAux (qb (.inr 0)) v₀ _) = _
         simp only [qb, ha, TM2.stepAux, mkScr, v₀]
         exact congrArg some (qg rfl rfl fun j ↦ by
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
 have hp1 := qy qb (.inr 1) (injK₁ h₁.tm.k₀) (fun h ↦ nomatch h)
   h₁.inputAlphabet.symm
   (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
   (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl
   (.inr 1) (some (injΛ₁ h₁.tm.main)) (q17 (h₁.tm.Γ h₁.tm.k₀)) q1d rfl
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
     q14 injK₁ injΛ₁ (some (.inr 2)) (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁ := by
   refine qg rfl rfl fun j ↦ ?_
   rcases j with ((k | _) | j)
   · dsimp only [q14, mkStk₁, init₁, initList, base₂, emptyStk, injK₁, Function.comp_apply]
     by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [*]
   · rfl
   · fin_cases j <;> rfl
 rw [hcfg₁_in] at hp1
 have hout₁ := h₁.outputsFun a
 have hp2 : ∃ s ≤ h₁.time.eval L.length,
     (flip bind (TM2.step qb))^[s]
       (some (q14 injK₁ injΛ₁ (some (.inr 2))
         (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁)) =
       some (q14 injK₁ injΛ₁ (some (.inr 2))
         (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁) :=
   ⟨hout₁.steps, hout₁.steps_le_m, q5d injK₁ injΛ₁ (some (.inr 2))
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
     (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) qb (fun _ ↦ rfl)
     hout₁.steps
     (by exact hout₁.evals_in_steps)⟩
 have hcfg₁_out : q14 injK₁ injΛ₁ (some (.inr 2))
     (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁ =
     ⟨some (.inr 2), v₀,
       Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []⟩ := by
   refine qg rfl rfl fun j ↦ ?_
   rcases j with ((k | _) | j)
   · change (q14 injK₁ injΛ₁ (some (.inr 2))
         (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁).stk (Sum.inl (Sum.inl k)) =
       Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []
         (Sum.inl (Sum.inl k))
     dsimp only [q14, mkStk₁, halt₁, haltList, base₂, emptyStk]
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
 have hp3 := qy qb (injK₁ h₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
   h₁.outputAlphabet
   (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
   (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀ (fun _ ↦ rfl) rfl
   (.inr 2) (some (.inr 3)) (q17 βΓ) q1d rfl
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
 have hp4 := qy qb (.inr 2) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
   h₂.inputAlphabet.symm
   (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
   (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀ (fun _ ↦ rfl) rfl
   (.inr 3) (some (injΛ₂ h₂.tm.main)) (q17 (h₂.tm.Γ h₂.tm.k₀)) q1d rfl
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
     q14 injK₂ injΛ₂ (some (.inr 4)) (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂ := by
   refine qg rfl rfl fun j ↦ ?_
   rcases j with ((_ | k) | j)
   · rfl
   · dsimp only [q14, mkStk₂, init₂, initList, baseOut₁, emptyStk, injK₂, Function.comp_apply]
     by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [*]
   · fin_cases j <;> rfl
 rw [hcfg₂_in] at hp4
 have hout₂ := h₂.outputsFun a
 have hp5 : ∃ s ≤ h₂.time.eval L.length,
     (flip bind (TM2.step qb))^[s]
       (some (q14 injK₂ injΛ₂ (some (.inr 4))
         (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂)) =
       some (q14 injK₂ injΛ₂ (some (.inr 4))
         (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂) :=
   ⟨hout₂.steps, hout₂.steps_le_m, q5d injK₂ injΛ₂ (some (.inr 4))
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
     (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) qb (fun _ ↦ rfl)
     hout₂.steps
     (by exact hout₂.evals_in_steps)⟩
 have hcfg₂_out : q14 injK₂ injΛ₂ (some (.inr 4))
     (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂ =
     ⟨some (.inr 4), v₀,
       Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []⟩ := by
   refine qg rfl rfl fun j ↦ ?_
   rcases j with ((_ | k) | j)
   · rfl
   · change (q14 injK₂ injΛ₂ (some (.inr 4))
         (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂).stk (Sum.inl (Sum.inr k)) =
       Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []
         (Sum.inl (Sum.inr k))
     dsimp only [q14, mkStk₂, halt₂, haltList, baseOut₁, emptyStk]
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
 have hp6 := qy qb (injK₂ h₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
   h₂.outputAlphabet
   (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
   (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀ (fun _ ↦ rfl) rfl
   (.inr 4) (some (.inr 5)) (q17 γΓ) q1d rfl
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
 have hp7 := qy qb (.inr 4) (.inr 5) (fun h ↦ by cases h) Sum.inr
   (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
   (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
   (.inr 5) (some (.inr 6)) (q17 (βΓ ⊕ γΓ)) q1d rfl
   baseOut₁ (y₂.reverse : List (Γ' (.inr 4))) ([] : List (Γ' (.inr 5)))
 rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp7
 have hstk_78 : Function.update (Function.update baseOut₁ (.inr 4) []) (.inr 5) (y₂.map Sum.inr) =
     Function.update (Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3))))
       (.inr 5) (y₂.map Sum.inr) :=
   funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
 rw [hstk_78] at hp7
 have hp8 := qy qb (.inr 3) (.inr 5) (fun h ↦ by cases h) Sum.inl
   (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
   (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
   (.inr 6) none (q17 (βΓ ⊕ γΓ)) q1d rfl
   emptyStk (y₁.reverse : List (Γ' (.inr 3))) (y₂.map Sum.inr : List (Γ' (.inr 5)))
 rw [List.reverse_reverse, List.length_reverse] at hp8
 have hstk_end : Function.update (Function.update emptyStk (.inr 3) []) (.inr 5)
     (y₁.map Sum.inl ++ y₂.map Sum.inr) =
     Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr) :=
   funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
 rw [hstk_end] at hp8
 have hev_final : ∃ s ≤ pTime.eval L.length,
     (flip bind (TM2.step qb))^[s]
       (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
       some ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩ := by
   rcases qe
     (qe
       (qe
         (qe
           (qe
             (qe
               (qe (qe hp0 hp1) hp2) hp3) hp4) hp5) hp6) hp7)
     hp8 with ⟨s, hs, hev⟩
   have hy₁_le : y₁.length ≤ B₁.eval L.length := h₁.q6m a
   have hy₂_le : y₂.length ≤ B₂.eval L.length := h₂.q6m a
   have hout₁_len : out₁.length = y₁.length := by simp [out₁]
   have hout₂_len : out₂.length = y₂.length := by simp [out₂]
   refine ⟨s, hs.trans ?_, hev⟩
   simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
     Polynomial.eval_C]; omega
 refine @q1v K' _ _ (.inr 0) (.inr 5) Γ' instΓ0 Λ' _ (.inr 0) σ' _ v₀ qb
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
theorem q1.comp {α β γ αΓ βΓ γΓ : Type}
   {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
   (hf : q1 ea eb f) (hg : q1 eb ec g) :
   q1 ea ec (g ∘ f) :=
 let ⟨Mf⟩ := hf; let ⟨Mg⟩ := hg; ⟨Mf.comp Mg⟩
theorem q1.prodMk {α β γ αΓ βΓ γΓ : Type} [Finite βΓ] [Finite γΓ]
   {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f₁ : α → β} {f₂ : α → γ}
   (hf₁ : q1 ea eb f₁) (hf₂ : q1 ea ec f₂) :
   q1 ea (q6 eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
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
   q1 (q6 ea id) encodeBool V ∧
     ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true
@[simp]
lemma qja {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
   InNP ea L ↔
     ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
       q1 (q6 ea id) encodeBool V ∧
         ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true :=
 Iff.rfl
def q1l {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
   (L₁ : Set α) (L₂ : Set β) : Prop :=
 ∃ f : α → β, q1 ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂
@[simp]
lemma q9h {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
   {L₁ : Set α} {L₂ : Set β} :
   q1l ea eb L₁ L₂ ↔
     ∃ f : α → β, q1 ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂ := Iff.rfl
end Computability
namespace Turing
open Computability StateTransition
noncomputable def q97 (op : Bool → Bool) :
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
     evals_in_steps := congrArg some (qg rfl rfl fun k ↦ by cases k <;> cases b <;> rfl)
     steps_le_m := by simp }
noncomputable def qat :
   TM2ComputableInPolyTime encodeBool encodeBool Bool.not :=
 q97 Bool.not
abbrev qjf : Bool → Type | false => Bool ⊕ Bool | true => Bool
noncomputable def q44 (op : Bool → Bool → Bool) :
   TM2ComputableInPolyTime (q6 encodeBool encodeBool) encodeBool
     (fun p ↦ op p.1 p.2) where
 tm :=
   { K := Bool, k₀ := false, k₁ := true, Γ := qjf, Λ := Unit, main := (),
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
       (qg rfl rfl fun k ↦ by
         simp only [q1k, encodeBool]
         cases k <;> cases b₁ <;> cases b₂ <;> rfl)
     steps_le_m := by simp }
noncomputable def qas :
   TM2ComputableInPolyTime (q6 encodeBool encodeBool) encodeBool
     (fun p ↦ p.1 && p.2) :=
 q44 Bool.and
noncomputable def qb1 :
   TM2ComputableInPolyTime (q6 encodeBool encodeBool) encodeBool
     (fun p ↦ p.1 || p.2) :=
 q44 Bool.or
def qm (n : ℕ) : List Unit := List.replicate n ()
noncomputable def q3z {α αΓ : Type} [Fintype αΓ]
   (ea : α → List αΓ) :
   TM2ComputableInPolyTime ea qm (fun a ↦ (ea a).length) := by
 let M := q1z αΓ Unit (fun _ ↦ some ())
 refine
   { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
     time := M.time, outputsFun := fun a ↦ ?_ }
 have hflt : (ea a).filterMap (fun _ ↦ some ()) = qm (ea a).length := by
   dsimp only [qm]
   induction ea a with | nil => rfl | cons _ _ ih => simp [List.replicate_succ, ih]
 simpa only [id_eq, hflt] using M.outputsFun (ea a)
noncomputable def q6a :
   TM2ComputableInPolyTime (q6 qm qm) qm
     (fun p ↦ p.1 + p.2) :=
 let M := q3z (q6 qm qm)
 { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
   time := M.time, outputsFun := fun ⟨m, n⟩ ↦ by simpa [qm] using M.outputsFun (m, n) }
abbrev qdr : Fin 5 → Type | 0 => Unit ⊕ Unit | 1 | 2 | 3 | 4 => Unit
def q4d : Fin 5 → TM2.Stmt qdr (Fin 5) (Option (Unit ⊕ Unit))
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
def q3m (l : Option (Fin 5)) (u₀ : List (Unit ⊕ Unit)) (n₁ n₂ n₃ n₄ : ℕ) :
   TM2.Cfg qdr (Fin 5) (Option (Unit ⊕ Unit)) :=
 ⟨l, none, fun
   | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ ()
   | 3 => List.replicate n₃ () | 4 => List.replicate n₄ ()⟩
noncomputable def q6c :
   TM2ComputableInPolyTime (q6 qm qm) qm
     (fun p ↦ p.1 * p.2) where
 tm :=
   { K := Fin 5, k₀ := 0, k₁ := 4, Γ := qdr, Λ := Fin 5, main := 0,
     σ := Option (Unit ⊕ Unit), initialState := none,
     Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := q4d }
 inputAlphabet := Equiv.refl (Unit ⊕ Unit)
 outputAlphabet := Equiv.refl Unit
 time := (Polynomial.X + Polynomial.C 2) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
 outputsFun := fun ⟨m, n⟩ ↦ by
   let L := q6 qm qm (m, n)
   let instΓ0 : Fintype (qdr 0) := inferInstanceAs (Fintype (Unit ⊕ Unit))
   have hmap_in : List.map (Equiv.refl (Unit ⊕ Unit)).invFun
       (q6 qm qm (m, n)) = L := List.map_id L
   have hmap_out : List.map (Equiv.refl Unit).invFun (qm (m * n)) =
       qm (m * n) := List.map_id _
   dsimp only; rw [hmap_in, hmap_out]
   have hsplit : ∀ (u : List (Unit ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
       (flip bind (TM2.step q4d))^[s] (some (q3m (some 0) u a b 0 0)) =
         some (q3m (some 1) []
           (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) 0 0) := by
     intro u; induction u with
     | nil =>
       intro a b; refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
       exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
     | cons x xs ih =>
       intro a b; rw [List.length_cons, Nat.add_right_comm]
       rcases x with ⟨⟩ | ⟨⟩
       · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
           Sum.isRight_inl, Bool.false_eq_true]
         rw [show a + ((xs.filter Sum.isLeft).length + 1) =
           (a + 1) + (xs.filter Sum.isLeft).length by omega]
         refine q8 ?_ (ih (a + 1) b)
         exact congrArg some (qg rfl rfl fun i ↦ by
           fin_cases i <;> simp [q4d, TM2.stepAux, q3m, List.replicate_succ])
       · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
           Sum.isRight_inr, List.length_cons]
         rw [show b + ((xs.filter Sum.isRight).length + 1) =
           (b + 1) + (xs.filter Sum.isRight).length by omega]
         refine q8 ?_ (ih a (b + 1))
         exact congrArg some (qg rfl rfl fun i ↦ by
           fin_cases i <;> simp [q4d, TM2.stepAux, q3m, List.replicate_succ])
   have hinner : ∀ (b c out a : ℕ), ∃ s ≤ b + 1,
       (flip bind (TM2.step q4d))^[s] (some (q3m (some 2) [] a b c out)) =
         some (q3m (some 3) [] a 0 (c + b) (out + b)) := fun b ↦ by
     induction b with
     | zero =>
       intro c out a; refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
       exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
     | succ b ih =>
       intro c out a; rw [Nat.add_right_comm]
       have heq := ih (c + 1) (out + 1) a
       rw [show c + 1 + b = c + (b + 1) by omega, show out + 1 + b = out + (b + 1) by omega] at heq
       refine q8 ?_ heq
       exact congrArg some (qg rfl rfl fun i ↦ by
         fin_cases i <;> simp [q4d, TM2.stepAux, q3m, List.replicate_succ])
   have hrestore : ∀ (c b out a : ℕ), ∃ s ≤ c + 1,
       (flip bind (TM2.step q4d))^[s] (some (q3m (some 3) [] a b c out)) =
         some (q3m (some 1) [] a (b + c) 0 out) := fun c ↦ by
     induction c with
     | zero =>
       intro b out a; refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
       exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
     | succ c ih =>
       intro b out a; rw [Nat.add_right_comm]
       have heq := ih (b + 1) out a
       rw [show b + 1 + c = b + (c + 1) by omega] at heq
       refine q8 ?_ heq
       exact congrArg some (qg rfl rfl fun i ↦ by
         fin_cases i <;> simp [q4d, TM2.stepAux, q3m, List.replicate_succ])
   have houter : ∀ (a b out : ℕ), ∃ s ≤ a * (2 * b + 3) + 1,
       (flip bind (TM2.step q4d))^[s] (some (q3m (some 1) [] a b 0 out)) =
         some (q3m (some 4) [] 0 b 0 (out + a * b)) := fun a ↦ by
     induction a with
     | zero =>
       intro b out; simp only [Nat.zero_mul, Nat.add_zero]
       refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
       exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
     | succ a ih =>
       intro b out
       have hstep0 : TM2.step q4d (q3m (some 1) [] (a + 1) b 0 out) =
           some (q3m (some 2) [] a b 0 out) :=
         congrArg some (qg rfl rfl fun i ↦ by
           fin_cases i <;> simp [q4d, TM2.stepAux, q3m, List.replicate_succ])
       have h1 := hinner b 0 out a; rw [Nat.zero_add] at h1
       have h2 := hrestore b 0 (out + b) a; rw [Nat.zero_add] at h2
       have h3 := ih b (out + b)
       rw [show out + b + a * b = out + (a + 1) * b by rw [Nat.succ_mul]; omega] at h3
       rcases q8 hstep0 (qe (qe h1 h2) h3)
         with ⟨s, hs, hev⟩
       exact ⟨s, hs.trans (by
         have : (a + 1) * (2 * b + 3) = a * (2 * b + 3) + (2 * b + 3) :=
           Nat.add_one_mul a (2 * b + 3)
         omega), hev⟩
   have hclear : ∀ (b out : ℕ), ∃ s ≤ b + 1,
       (flip bind (TM2.step q4d))^[s] (some (q3m (some 4) [] 0 b 0 out)) =
         some (q3m none [] 0 0 0 out) := fun b ↦ by
     induction b with
     | zero =>
       intro out; refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
       exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
     | succ b ih =>
       intro out; rw [Nat.add_right_comm]
       refine q8 ?_ (ih out)
       exact congrArg some (qg rfl rfl fun i ↦ by
         fin_cases i <;> simp [q4d, TM2.stepAux, q3m, List.replicate_succ])
   have hs0 := hsplit L 0 0
   have hfl : (L.filter Sum.isLeft).length = m := by
     simp [L, qm, List.filter_append, List.filter_replicate]
   have hfr : (L.filter Sum.isRight).length = n := by
     simp [L, qm, List.filter_append, List.filter_replicate]
   rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
   have ho0 := houter m n 0; rw [Nat.zero_add] at ho0
   have hev_final : ∃ s ≤ (L.length + 2) * (2 * L.length + 4),
       (flip bind (TM2.step q4d))^[s] (some (q3m (some 0) L 0 0 0 0)) =
         some (q3m none [] 0 0 0 (m * n)) := by
     rcases qe (qe hs0 ho0) (hclear n (m * n))
       with ⟨s, hs, hev⟩
     have hlen : L.length = m + n := by simp [L, qm]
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
     (@q1v (Fin 5) _ _ 0 4 qdr instΓ0 (Fin 5) _ 0
       (Option (Unit ⊕ Unit)) _ none q4d (L : List (qdr 0))
       (List.replicate (m * n) () : List (qdr 4))
       ((L.length + 2) * (2 * L.length + 4))
       (q3m (some 0) L 0 0 0 0) (q3m none [] 0 0 0 (m * n))
       ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl; rfl]⟩
       ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; rfl; exact (hi rfl).elim]⟩
       hev_final) ?_
   simp [L]
noncomputable def qa6 {α αΓ : Type} [Fintype αΓ]
   (ea : α → List αΓ) (c : ℕ) : ∀ n : ℕ,
     TM2ComputableInPolyTime ea qm (fun a ↦ c * (ea a).length ^ n)
 | 0 =>
   let h := q3y ea qm c
   { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
     time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
 | n + 1 =>
   let h := qa6 ea c n
   let hmul := (h.prodMk (q3z ea)).comp q6c
   { tm := hmul.tm, inputAlphabet := hmul.inputAlphabet, outputAlphabet := hmul.outputAlphabet,
     time := hmul.time,
     outputsFun := fun a ↦ by
       simpa [Function.comp_apply, pow_succ, ← mul_assoc] using hmul.outputsFun a }
noncomputable def q8x {α αΓ : Type} [Fintype αΓ]
   (ea : α → List αΓ) (q : Polynomial ℕ) : ∀ d : ℕ,
     TM2ComputableInPolyTime ea qm
       (fun a ↦ ∑ i ∈ Finset.range d, q.coeff i * (ea a).length ^ i)
 | 0 =>
   let h := q3y ea qm 0
   { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
     time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
 | d + 1 =>
   let h₁ := q8x ea q d
   let h₂ := qa6 ea (q.coeff d) d
   let hsum := (h₁.prodMk h₂).comp q6a
   { tm := hsum.tm, inputAlphabet := hsum.inputAlphabet, outputAlphabet := hsum.outputAlphabet,
     time := hsum.time,
     outputsFun := fun a ↦ by
       simpa [Function.comp_apply, Finset.sum_range_succ] using hsum.outputsFun a }
noncomputable def qfo {α αΓ : Type} [Fintype αΓ]
   (ea : α → List αΓ) (q : Polynomial ℕ) :
   TM2ComputableInPolyTime ea qm (fun a ↦ q.eval (ea a).length) :=
 let h := q8x ea q (q.natDegree + 1)
 { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
   time := h.time,
   outputsFun := fun a ↦ by
     simpa [Polynomial.eval_eq_sum_range] using h.outputsFun a }
abbrev qdm : Fin 4 → Type | 0 => Bool ⊕ Unit | 1 | 2 => Unit | 3 => Bool
def q4g : Fin 4 → TM2.Stmt qdm (Fin 4) (Option (Bool ⊕ Unit))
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
def q3l (l : Option (Fin 4)) (u₀ : List (Bool ⊕ Unit)) (n₁ n₂ : ℕ) (out : List Bool) :
   TM2.Cfg qdm (Fin 4) (Option (Bool ⊕ Unit)) :=
 ⟨l, none, fun | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ () | 3 => out⟩
noncomputable def q7q :
   TM2ComputableInPolyTime (q6 (id : List Bool → List Bool) qm) encodeBool
     (fun p ↦ decide (p.1.length ≤ p.2)) where
 tm :=
   { K := Fin 4, k₀ := 0, k₁ := 3, Γ := qdm, Λ := Fin 4, main := 0,
     σ := Option (Bool ⊕ Unit), initialState := none,
     Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Unit)), m := q4g }
 inputAlphabet := Equiv.refl (Bool ⊕ Unit)
 outputAlphabet := Equiv.refl Bool
 time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
 outputsFun := fun ⟨w, B⟩ ↦ by
   let L := q6 (id : List Bool → List Bool) qm (w, B)
   let instΓ0 : Fintype (qdm 0) := inferInstanceAs (Fintype (Bool ⊕ Unit))
   have hmap_in : List.map (Equiv.refl (Bool ⊕ Unit)).invFun
       (q6 (id : List Bool → List Bool) qm (w, B)) = L := List.map_id L
   have hmap_out : List.map (Equiv.refl Bool).invFun (encodeBool (decide (w.length ≤ B))) =
       [decide (w.length ≤ B)] := List.map_id _
   dsimp only; rw [hmap_in, hmap_out]
   have hsplit : ∀ (u : List (Bool ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
       (flip bind (TM2.step q4g))^[s] (some (q3l (some 0) u a b [])) =
         some (q3l (some 1) []
           (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) []) := by
     intro u; induction u with
     | nil =>
       intro a b; refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
       exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
     | cons x xs ih =>
       intro a b; rw [List.length_cons, Nat.add_right_comm]
       rcases x with bit | ⟨⟩
       · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
           Sum.isRight_inl, Bool.false_eq_true]
         rw [show a + ((xs.filter Sum.isLeft).length + 1) =
           (a + 1) + (xs.filter Sum.isLeft).length by omega]
         refine q8 ?_ (ih (a + 1) b)
         exact congrArg some (qg rfl rfl fun i ↦ by
           fin_cases i <;> simp [q4g, TM2.stepAux, q3l, List.replicate_succ])
       · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
           Sum.isRight_inr, List.length_cons]
         rw [show b + ((xs.filter Sum.isRight).length + 1) =
           (b + 1) + (xs.filter Sum.isRight).length by omega]
         refine q8 ?_ (ih a (b + 1))
         exact congrArg some (qg rfl rfl fun i ↦ by
           fin_cases i <;> simp [q4g, TM2.stepAux, q3l, List.replicate_succ])
   have hclearT : ∀ b : ℕ, ∃ s ≤ b + 1,
       (flip bind (TM2.step q4g))^[s] (some (q3l (some 2) [] 0 b [])) =
         some (q3l none [] 0 0 [true]) := fun b ↦ by
     induction b with
     | zero =>
       refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
       exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
     | succ b ih =>
       rw [Nat.add_right_comm]
       refine q8 ?_ ih
       exact congrArg some (qg rfl rfl fun i ↦ by
         fin_cases i <;> simp [q4g, TM2.stepAux, q3l, List.replicate_succ])
   have hclearF : ∀ a : ℕ, ∃ s ≤ a + 1,
       (flip bind (TM2.step q4g))^[s] (some (q3l (some 3) [] a 0 [])) =
         some (q3l none [] 0 0 [false]) := fun a ↦ by
     induction a with
     | zero =>
       refine q8 ?_ ⟨0, Nat.zero_le _, rfl⟩
       exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
     | succ a ih =>
       rw [Nat.add_right_comm]
       refine q8 ?_ ih
       exact congrArg some (qg rfl rfl fun i ↦ by
         fin_cases i <;> simp [q4g, TM2.stepAux, q3l, List.replicate_succ])
   have hcmp : ∀ (a b : ℕ), ∃ s ≤ a + b + 2,
       (flip bind (TM2.step q4g))^[s] (some (q3l (some 1) [] a b [])) =
         some (q3l none [] 0 0 [decide (a ≤ b)]) := fun a ↦ by
     induction a with
     | zero =>
       intro b; simp only [Nat.zero_le, decide_true, Nat.zero_add]
       refine q8 ?_ (hclearT b)
       exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
     | succ a ih =>
       intro b; cases b with
       | zero =>
         rw [show decide (a + 1 ≤ 0) = false by simp, Nat.add_zero]
         have hst : TM2.step q4g (q3l (some 1) [] (a + 1) 0 []) =
             some (q3l (some 3) [] a 0 []) :=
           congrArg some (qg rfl rfl fun i ↦ by
             fin_cases i <;> simp [q4g, TM2.stepAux, q3l, List.replicate_succ])
         rcases q8 hst (hclearF a) with ⟨s, hs, hev⟩
         exact ⟨s, hs.trans (by omega), hev⟩
       | succ b =>
         simp only [Nat.succ_le_succ_iff]
         have hst : TM2.step q4g (q3l (some 1) [] (a + 1) (b + 1) []) =
             some (q3l (some 1) [] a b []) :=
           congrArg some (qg rfl rfl fun i ↦ by
             fin_cases i <;> simp [q4g, TM2.stepAux, q3l, List.replicate_succ])
         rcases q8 hst (ih b) with ⟨s, hs, hev⟩
         exact ⟨s, hs.trans (by omega), hev⟩
   have hs0 := hsplit L 0 0
   have hfl : (L.filter Sum.isLeft).length = w.length := by
     have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isLeft = w.map Sum.inl := by
       induction w with | nil => rfl | cons _ _ _ => simp_all
     simp [L, qm, List.filter_append, h1]
   have hfr : (L.filter Sum.isRight).length = B := by
     have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isRight = [] := by
       induction w with | nil => rfl | cons _ _ _ => simp_all
     simp [L, qm, List.filter_append, h1, List.filter_replicate]
   rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
   have hev_final : ∃ s ≤ 2 * L.length + 3,
       (flip bind (TM2.step q4g))^[s] (some (q3l (some 0) L 0 0 [])) =
         some (q3l none [] 0 0 [decide (w.length ≤ B)]) := by
     rcases qe hs0 (hcmp w.length B) with ⟨s, hs, hev⟩
     have hlen : L.length = w.length + B := by simp [L, qm]
     exact ⟨s, hs.trans (by omega), hev⟩
   refine TM2OutputsInTime.mono
     (@q1v (Fin 4) _ _ 0 3 qdm instΓ0 (Fin 4) _ 0
       (Option (Bool ⊕ Unit)) _ none q4g (L : List (qdm 0))
       ([decide (w.length ≤ B)] : List (qdm 3))
       (2 * L.length + 3)
       (q3l (some 0) L 0 0 []) (q3l none [] 0 0 [decide (w.length ≤ B)])
       ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl]⟩
       ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; exact (hi rfl).elim]⟩
       hev_final) ?_
   simp [L]
end Turing
namespace Computability
open Turing
theorem q1l.refl {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α) :
   q1l ea ea L L :=
 ⟨id, q1f ea, fun _ ↦ Iff.rfl⟩
theorem q1l.trans {α β γ αΓ βΓ γΓ : Type}
   {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
   {L₁ : Set α} {L₂ : Set β} {L₃ : Set γ}
   (h₁₂ : q1l ea eb L₁ L₂) (h₂₃ : q1l eb ec L₂ L₃) :
   q1l ea ec L₁ L₃ := by
 rcases h₁₂ with ⟨f, hf, hfL⟩; rcases h₂₃ with ⟨g, hg, hgL⟩
 exact ⟨g ∘ f, hf.comp hg, fun x ↦ (hfL x).trans (hgL (f x))⟩
end Computability
end
end PLM35
section PLM36
section
namespace Computability
def q3 (n : ℕ) : List Unit := List.replicate n ()
@[simp] lemma q2d (n : ℕ) : (q3 n).length = n := by simp [q3]
@[simp] lemma qf6 : q3 0 = [] := by rfl
@[simp] lemma qex (n : ℕ) : q3 (n + 1) = () :: q3 n := by rfl
def q19 {α : Type} (step : (α × ℕ) × List Bool → List Bool) (init : α → List Bool)
   (x : α) : ℕ → List Bool
 | 0 => init x
 | k + 1 => step ((x, k), q19 step init x k)
@[simp] lemma qk8 {α : Type} (step : (α × ℕ) × List Bool → List Bool)
   (init : α → List Bool) (x : α) : q19 step init x 0 = init x := by rfl
@[simp] lemma q4h {α : Type} (step : (α × ℕ) × List Bool → List Bool)
   (init : α → List Bool) (x : α) (k : ℕ) :
   q19 step init x (k + 1) = step ((x, k), q19 step init x k) := by rfl
end Computability
namespace Turing
open Computability StateTransition
lemma q47 {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
   {a b : TM2.Cfg Γ Λ σ} (h : TM2.step p a = some b) :
   ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
 q8 h ⟨0, Nat.zero_le _, rfl⟩
lemma q3u {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
   {a b c : TM2.Cfg Γ Λ σ} {n : ℕ}
   (ht : ∃ s ≤ n, (flip bind (TM2.step p))^[s] (some b) = some c)
   (h : TM2.step p a = some b) :
   ∃ s ≤ n + 1, (flip bind (TM2.step p))^[s] (some a) = some c :=
 q8 h ht
abbrev q9k (βΓ : Type) : Fin 3 → Type | 0 => Bool ⊕ (βΓ ⊕ βΓ) | 1 | 2 => βΓ
def q6h {βΓ : Type} (b : Bool) : Bool ⊕ (βΓ ⊕ βΓ) → Option βΓ
 | .inr (.inl x) => if b then some x else none
 | .inr (.inr x) => if b then none else some x
 | .inl _ => none
def q6l (βΓ : Type) (bOpt : Option βΓ) :
   Fin 3 → TM2.Stmt (q9k βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))
 | 0 => .pop 0 (fun _ o ↦ (match o with | some (.inl b) => b | _ => false, none)) (.goto fun _ ↦ 1)
 | 1 => match bOpt with
   | none => .pop 0 (fun _ o ↦ (false, o)) (.branch (fun s ↦ s.2.isSome)
       (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 1)) (.load (fun _ ↦ (false, none)) .halt))
   | some d => .pop 0 (fun s o ↦ (s.1, o)) (.branch (fun s ↦ s.2.isSome)
       (.branch (fun s ↦ (s.2.bind (q6h s.1)).isSome)
         (.push 1 (fun s ↦ (s.2.bind (q6h s.1)).getD d)
           (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
         (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
       (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 2)))
 | 2 => q23 1 2 id
     (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
     (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) 2 none bOpt
def q2r (βΓ : Type) (l : Option (Fin 3)) (flag : Bool)
   (u₀ : List (Bool ⊕ (βΓ ⊕ βΓ))) (u₁ u₂ : List βΓ) :
   TM2.Cfg (q9k βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) :=
 ⟨l, (flag, none), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩
noncomputable def q8u (βΓ : Type) [Fintype βΓ] :
   TM2ComputableInPolyTime
     (q6 encodeBool (q6 (id : List βΓ → List βΓ) (id : List βΓ → List βΓ)))
     (id : List βΓ → List βΓ) (fun p ↦ if p.1 then p.2.1 else p.2.2) where
 tm :=
   { K := Fin 3, k₀ := 0, k₁ := 2, Γ := q9k βΓ, Λ := Fin 3, main := 0,
     σ := Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)), initialState := (false, none),
     Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ))), m := q6l βΓ (q17 βΓ) }
 inputAlphabet := Equiv.refl _
 outputAlphabet := Equiv.refl _
 time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
 outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
   let bOpt := q17 βΓ; let qb := q6l βΓ bOpt
   let rest : List (Bool ⊕ (βΓ ⊕ βΓ)) := (y₁.map Sum.inl ++ y₂.map Sum.inr).map Sum.inr
   let L : List (Bool ⊕ (βΓ ⊕ βΓ)) := Sum.inl b :: rest
   have hL : q6 encodeBool (q6 id id) (b, (y₁, y₂)) = L := by
     simp [q1k, encodeBool, L, rest]
   have hstep0 : TM2.step qb (q2r βΓ (some 0) false L [] []) =
       some (q2r βΓ (some 1) b rest [] []) :=
     congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
   have hpick : rest.filterMap (q6h b) = if b then y₁ else y₂ := by
     cases b <;> simp [rest, List.map_append, List.filterMap_append, List.filterMap_map,
       q6h, Function.comp_def]
   have hev : ∃ s ≤ 2 * L.length + 3,
       (flip bind (TM2.step qb))^[s] (some (q2r βΓ (some 0) false L [] [])) =
         some (q2r βΓ none false [] [] (if b then y₁ else y₂)) := by
     rcases hb : bOpt with _ | d
     · have hnil : (if b then y₁ else y₂) = [] := by
         cases h : (if b then y₁ else y₂) with
         | nil => rfl
         | cons x _ =>
           have hs := q1d x
           rw [show q17 βΓ = none from hb] at hs; cases hs
       rw [hnil]
       have hclr : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (fl : Bool), ∃ s ≤ u.length + 1,
           (flip bind (TM2.step qb))^[s] (some (q2r βΓ (some 1) fl u [] [])) =
             some (q2r βΓ none false [] [] []) := fun u ↦ by
         induction u with
         | nil =>
           intro fl; refine q47 ?_; change some (TM2.stepAux (qb 1) (fl, none) _) = _
           simp only [qb, q6l, hb, TM2.stepAux, q2r]
           exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
         | cons _ _ ih =>
           intro fl; rw [List.length_cons, Nat.add_right_comm]
           refine q3u (ih false) ?_; change some (TM2.stepAux (qb 1) (fl, none) _) = _
           simp only [qb, q6l, hb, TM2.stepAux, q2r]
           exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
       rcases q8 hstep0 (hclr rest b) with ⟨s, hs, h⟩
       exact ⟨s, hs.trans (by simp [L]; omega), h⟩
     · have hflt : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (acc : List βΓ), ∃ s ≤ u.length + 1,
           (flip bind (TM2.step qb))^[s] (some (q2r βΓ (some 1) b u acc [])) =
             some (q2r βΓ (some 2) false []
               ((u.filterMap (q6h b)).reverse ++ acc) []) := fun u ↦ by
         induction u with
         | nil =>
           intro acc; refine q47 ?_; change some (TM2.stepAux (qb 1) (b, none) _) = _
           simp only [qb, q6l, hb, TM2.stepAux, q2r, List.filterMap_nil,
             List.reverse_nil, List.nil_append]
           exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
         | cons x _ ih =>
           intro acc; rw [List.length_cons, Nat.add_right_comm]
           rcases hpx : q6h b x with _ | y
           · simp only [List.filterMap_cons_none hpx]; refine q3u (ih acc) ?_
             change some (TM2.stepAux (qb 1) (b, none) _) = _
             dsimp only [qb, q6l]; rw [hb]
             dsimp only [TM2.stepAux, q2r, List.head?_cons, Option.bind_some]; rw [hpx]
             exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
           · simp only [List.filterMap_cons_some hpx, List.reverse_cons, List.append_assoc,
               List.singleton_append]; refine q3u (ih (y :: acc)) ?_
             change some (TM2.stepAux (qb 1) (b, none) _) = _
             dsimp only [qb, q6l]; rw [hb]
             dsimp only [TM2.stepAux, q2r, List.head?_cons, Option.bind_some]; rw [hpx]
             exact congrArg some (qg rfl rfl fun i ↦ by fin_cases i <;> rfl)
       have h1 := hflt rest []; rw [List.append_nil, hpick] at h1
       let emptyStk : ∀ k : Fin 3, List (q9k βΓ k) := fun _ ↦ []
       rw [show q2r βΓ (some 2) false [] (if b then y₁ else y₂).reverse [] =
           ⟨some 2, (false, none),
             Function.update (Function.update emptyStk 1 (if b then y₁ else y₂).reverse) 2 []⟩
           from qg rfl rfl fun i ↦ by fin_cases i <;> rfl] at h1
       have h2 := qy qb 1 2 (by decide) id
         (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
         (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) (fun _ ↦ rfl) rfl
         2 none bOpt q1d rfl emptyStk (if b then y₁ else y₂).reverse []
       rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
       rw [show (⟨none, (false, none), Function.update (Function.update emptyStk 1 []) 2
             (if b then y₁ else y₂)⟩ :
             TM2.Cfg (q9k βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))) =
           q2r βΓ none false [] [] (if b then y₁ else y₂)
           from qg rfl rfl fun i ↦ by fin_cases i <;> rfl] at h2
       rcases q8 hstep0 (qe h1 h2) with ⟨s, hs, htot⟩
       have hlen : (if b then y₁ else y₂).length ≤ rest.length := by
         rw [← hpick]; exact List.length_filterMap_le (q6h b) rest
       exact ⟨s, hs.trans (by simp [L]; omega), htot⟩
   let instΓ0 : Fintype (q9k βΓ 0) := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ)))
   have hmi : List.map (Equiv.refl (Bool ⊕ (βΓ ⊕ βΓ))).invFun L = L := List.map_id L
   have hmo : List.map (Equiv.refl βΓ).invFun (if b then y₁ else y₂) =
       if b then y₁ else y₂ := List.map_id _
   dsimp only [id_eq]; rw [hL, hmi, hmo]
   exact TM2OutputsInTime.mono (@q1v (Fin 3) _ _ 0 2 (q9k βΓ) instΓ0
     (Fin 3) _ 0 (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) _ (false, none) qb L (if b then y₁ else y₂)
     (2 * L.length + 3) (q2r βΓ (some 0) false L [] [])
     (q2r βΓ none false [] [] (if b then y₁ else y₂))
     ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
     ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev)
     (by simp [L, rest])
noncomputable def qcn {β : Type} {eb : β → List Bool} {f : List Bool → β}
   {Λ : Type} [Fintype Λ] (main : Λ) (qb : Λ → TM2.Stmt (fun _ : Bool ↦ Bool) Λ (Option Bool))
   (c : ℕ)
   (h : ∀ L, ∃ s ≤ L.length + c,
     (flip bind (TM2.step qb))^[s] (some ⟨some main, none, fun | false => L | true => []⟩) =
       some ⟨none, none, fun | false => [] | true => eb (f L)⟩) :
   TM2ComputableInPolyTime (id : List Bool → List Bool) eb f where
 tm := { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Λ, main := main,
         σ := Option Bool, initialState := none, m := qb }
 inputAlphabet := Equiv.refl Bool
 outputAlphabet := Equiv.refl Bool
 time := Polynomial.X + Polynomial.C c
 outputsFun L := by
   have hmi : List.map (Equiv.refl Bool).invFun L = L := List.map_id L
   have hmo : List.map (Equiv.refl Bool).invFun (eb (f L)) = eb (f L) := List.map_id _
   dsimp only [id_eq]; rw [hmi, hmo]
   exact TM2OutputsInTime.mono
     (q1v false true (fun _ ↦ Bool) Λ main (Option Bool) none qb L (eb (f L))
       (L.length + c) ⟨some main, none, fun | false => L | true => []⟩
       ⟨none, none, fun | false => [] | true => eb (f L)⟩
       ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
       ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩ (h L)) (by simp)
def qa1 : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
 | false => .pop false (fun _ o ↦ o)
     (.push true (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
 | true => .pop false (fun _ o ↦ o) (.branch Option.isSome
     (.load (fun _ ↦ none) (.goto fun _ ↦ true)) (.load (fun _ ↦ none) .halt))
noncomputable def q96 :
   TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
 qcn false qa1 2 fun L ↦ by
   let cfg (l : Option Bool) (u v : List Bool) :
       TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Option Bool) := ⟨l, none, fun | false => u | true => v⟩
   have hdrain : ∀ u : List Bool, ∃ s ≤ u.length + 1,
       (flip bind (TM2.step qa1))^[s] (some (cfg (some true) u [L.headD false])) =
         some (cfg none [] [L.headD false]) := fun u ↦ by
     induction u with
     | nil => exact q47 (congrArg some (qg rfl rfl fun k ↦ by cases k <;> rfl))
     | cons _ _ ih =>
       rw [List.length_cons, Nat.add_right_comm]
       exact q3u ih (congrArg some (qg rfl rfl fun k ↦ by cases k <;> rfl))
   have h0 : TM2.step qa1 (cfg (some false) L []) =
       some (cfg (some true) L.tail [L.headD false]) :=
     congrArg some (qg rfl rfl fun k ↦ by cases L <;> cases k <;> rfl)
   rcases q8 h0 (hdrain L.tail) with ⟨s, hs, hev⟩
   exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩
def qd8 : Unit → TM2.Stmt (fun _ : Bool ↦ Bool) Unit (Option Bool)
 | () => q23 false true id id id none () none (some false)
noncomputable def q8r :
   TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
     List.reverse :=
 qcn () qd8 1 fun L ↦ by
   let e : ∀ _ : Bool, List Bool := fun _ ↦ []
   have htr := qy qd8 false true (by decide) id id id none
     (fun _ ↦ rfl) rfl () none (some false) (fun _ ↦ rfl) rfl e L []
   rw [List.map_id, List.append_nil] at htr
   rw [show (Function.update (Function.update e false L) true []) = (fun | false => L | true => [])
     from funext fun | false => rfl | true => rfl,
     show (Function.update (Function.update e false []) true L.reverse) =
       (fun | false => [] | true => L.reverse) from funext fun | false => rfl | true => rfl] at htr
   exact htr
def q8w : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
 | false => .pop false (fun _ _ ↦ none) (.goto fun _ ↦ true)
 | true => q23 false true id id id none true none (some false)
noncomputable def q8t :
   TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
     (fun L ↦ L.tail.reverse) :=
 qcn false q8w 2 fun L ↦ by
   let e : ∀ _ : Bool, List Bool := fun _ ↦ []
   have h0 : TM2.step q8w ⟨some false, none, fun | false => L | true => []⟩ =
       some ⟨some true, none, Function.update (Function.update e false L.tail) true []⟩ :=
     congrArg some (qg rfl rfl fun k ↦ by cases k <;> rfl)
   have h1 := qy q8w false true (by decide) id id id none
     (fun _ ↦ rfl) rfl true none (some false) (fun _ ↦ rfl) rfl e L.tail []
   rw [List.map_id, List.append_nil,
     show (Function.update (Function.update e false []) true L.tail.reverse) =
       (fun | false => [] | true => L.tail.reverse)
       from funext fun | false => rfl | true => rfl] at h1
   rcases q8 h0 h1 with ⟨s, hs, hev⟩
   exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩
abbrev qe7 (K : Type) := K ⊕ Fin 8
abbrev q9l (Λ : Type) := Λ ⊕ Fin 11
abbrev q9o {K : Type} (Γ : K → Type) (αΓ : Type) : qe7 K → Type
 | .inl k => Γ k | .inr 0 => (αΓ ⊕ Unit) ⊕ Bool | .inr 1 | .inr 2 => αΓ
 | .inr 3 | .inr 4 | .inr 5 => Unit | .inr 6 | .inr 7 => Bool
abbrev q6u (αΓ Γ₀ : Type) := Option (((αΓ ⊕ Unit) ⊕ Bool) ⊕ Γ₀)
def q39 {K : Type} {Γ : K → Type} {αΓ : Type}
   (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xRev xFwd : List αΓ)
   (nRem nIdx nTmp : ℕ) (stRev out : List Bool) : ∀ k' : qe7 K, List (q9o Γ αΓ k')
 | .inl k => ms k | .inr 0 => u₀ | .inr 1 => xRev | .inr 2 => xFwd
 | .inr 3 => List.replicate nRem () | .inr 4 => List.replicate nIdx ()
 | .inr 5 => List.replicate nTmp () | .inr 6 => stRev | .inr 7 => out
def q10 {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} (k₀ : K) (v₀ : σ)
   (l : Option (q9l Λ)) (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool))
   (xRev xFwd : List αΓ) (nRem nIdx nTmp : ℕ) (stRev out : List Bool) :
   TM2.Cfg (q9o Γ αΓ) (q9l Λ) (σ × q6u αΓ (Γ k₀)) :=
 ⟨l, (v₀, none), q39 ms u₀ xRev xFwd nRem nIdx nTmp stRev out⟩
def q1i {K : Type} {Γ : K → Type} {Λ σ : Type} (k₀ k₁ : K) (main : Λ) (v₀ : σ)
   (m : Λ → TM2.Stmt Γ Λ σ) (αΓ : Type)
   (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ) :
   q9l Λ → TM2.Stmt (q9o Γ αΓ) (q9l Λ) (σ × q6u αΓ (Γ k₀))
 | .inl l => q2u Sum.inl Sum.inl (some (.inr 7)) Prod.fst (fun s v ↦ (v, s.2)) (m l)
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
lemma qf4 (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xr : List αΓ) (nr : ℕ)
   (sr : List Bool) (haOpt : ∀ _ : αΓ, aOpt.isSome) :
   ∃ s ≤ u₀.length + 1,
     (flip bind (TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
       (some (q10 k₀ v₀ (some (.inr 0)) (fun _ ↦ []) u₀ xr [] nr 0 0 sr [])) =
       some (q10 k₀ v₀ (some (.inr 1)) (fun _ ↦ []) []
         ((u₀.filterMap fun | .inl (.inl a) => some a | _ => none).reverse ++ xr) []
         (nr + (u₀.filter fun | .inl (.inr _) => true | _ => false).length) 0 0
         ((u₀.filterMap fun | .inr b => some b | _ => none).reverse ++ sr) []) := by
 let c (l : Option (q9l Λ)) (u : List ((αΓ ⊕ Unit) ⊕ Bool)) (x : List αΓ) (n : ℕ)
     (s : List Bool) : TM2.Cfg (q9o Γ αΓ) (q9l Λ) (σ × q6u αΓ (Γ k₀)) :=
   q10 k₀ v₀ l (fun _ ↦ []) u x [] n 0 0 s []
 have hnil : ∀ x n s, TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)
     (c (some (.inr 0)) [] x n s) = some (c (some (.inr 1)) [] x n s) := fun _ _ _ ↦ by
   cases aOpt <;> exact congrArg some (qg rfl rfl fun
     | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
 have hun : ∀ cs x n s, TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)
     (c (some (.inr 0)) (.inl (.inr ()) :: cs) x n s) =
     some (c (some (.inr 0)) cs x (n + 1) s) := fun _ _ _ _ ↦ by
   cases aOpt <;> exact congrArg some (qg rfl rfl fun
     | .inl _ => rfl
     | .inr j => by fin_cases j <;> simp [c, q1i, q10, q39, TM2.stepAux,
         List.replicate_succ])
 have hbo : ∀ b cs x n s, TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)
     (c (some (.inr 0)) (.inr b :: cs) x n s) =
     some (c (some (.inr 0)) cs x n (b :: s)) := fun _ _ _ _ _ ↦ by
   cases aOpt <;> exact congrArg some (qg rfl rfl fun
     | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
 have hal : ∀ a cs x n s, TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)
     (c (some (.inr 0)) (.inl (.inl a) :: cs) x n s) =
     some (c (some (.inr 0)) cs (a :: x) n s) := fun a _ _ _ _ ↦ by
   rcases ha : aOpt with _ | d
   · have := haOpt a; rw [ha] at this; cases this
   · exact congrArg some (qg rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
 induction u₀ generalizing xr nr sr with
 | nil => exact q47 (hnil xr nr sr)
 | cons ch cs ih =>
   rw [List.length_cons, Nat.add_right_comm]
   rcases ch with (a | ⟨⟩) | b
   · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
       List.filter_cons, Bool.false_eq_true, ↓reduceIte]
     exact q8 (hal a cs xr nr sr) (ih (a :: xr) nr sr)
   · simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte, List.length_cons]
     rw [show nr + ((cs.filter fun | .inl (.inr _) => true | _ => false).length + 1) =
       (nr + 1) + (cs.filter fun | .inl (.inr _) => true | _ => false).length by omega]
     exact q8 (hun cs xr nr sr) (ih xr (nr + 1) sr)
   · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
       List.filter_cons, Bool.false_eq_true, ↓reduceIte]
     exact q8 (hbo b cs xr nr sr) (ih xr nr (b :: sr))
lemma qby (xr : List αΓ) (m k : ℕ) (st : List Bool) (acc : List (Γ k₀)) :
   ∃ s ≤ st.length + 1,
     (flip bind (TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
       (some (q10 k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ acc)
         [] xr [] m k 0 st [])) =
       some (q10 k₀ v₀ (some (.inr 3))
         (Function.update (fun _ ↦ []) k₀ (st.reverse.map (inA.symm ∘ Sum.inr) ++ acc))
         [] xr [] m k 0 [] []) := by
 induction st generalizing acc with
 | nil => exact q47 (congrArg some (qg rfl rfl fun
     | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
 | cons b _ ih =>
   rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
     List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
   exact q3u (ih (inA.symm (.inr b) :: acc)) (congrArg some (qg rfl rfl fun
     | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
         simp [q1i, q10, q39, TM2.stepAux, List.replicate_succ, *]
     | .inr j => by fin_cases j <;> rfl))
lemma qdz (xr : List αΓ) (m k t : ℕ) (acc : List (Γ k₀)) :
   ∃ s ≤ k + 1,
     (flip bind (TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
       (some (q10 k₀ v₀ (some (.inr 3)) (Function.update (fun _ ↦ []) k₀ acc)
         [] xr [] m k t [] [])) =
       some (q10 k₀ v₀ (some (.inr 4))
         (Function.update (fun _ ↦ []) k₀
           (List.replicate k (inA.symm (.inl (.inr ()))) ++ acc))
         [] xr [] m 0 (t + k + 1) [] []) := by
 induction k generalizing t acc with
 | zero => exact q47 (congrArg some (qg rfl rfl fun
     | .inl _ => rfl
     | .inr j => by fin_cases j <;> simp [q1i, q10, q39, TM2.stepAux,
         List.replicate_succ]))
 | succ k ih =>
   rw [Nat.add_right_comm, show t + (k + 1) + 1 = (t + 1) + k + 1 by omega]
   have hrec := ih (t + 1) (inA.symm (.inl (.inr ())) :: acc)
   rw [show List.replicate k (inA.symm (.inl (.inr ()))) ++ inA.symm (.inl (.inr ())) :: acc =
       List.replicate (k + 1) (inA.symm (.inl (.inr ()))) ++ acc by
     rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
       List.replicate_succ]] at hrec
   exact q3u hrec (congrArg some (qg rfl rfl fun
     | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
         simp [q1i, q10, q39, TM2.stepAux, List.replicate_succ, *]
     | .inr j => by fin_cases j <;> simp [q1i, q10, q39, TM2.stepAux,
         List.replicate_succ]))
lemma qd5 (ms : ∀ k : K, List (Γ k)) (xr : List αΓ) (m t i : ℕ) :
   ∃ s ≤ t + 1,
     (flip bind (TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
       (some (q10 k₀ v₀ (some (.inr 4)) ms [] xr [] m i t [] [])) =
       some (q10 k₀ v₀ (some (.inr 5)) ms [] xr [] m (i + t) 0 [] []) := by
 induction t generalizing i with
 | zero => exact q47 (congrArg some (qg rfl rfl fun
     | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
 | succ t ih =>
   rw [Nat.add_right_comm, show i + (t + 1) = (i + 1) + t by omega]
   exact q3u (ih (i + 1)) (congrArg some (qg rfl rfl fun
     | .inl _ => rfl
     | .inr j => by fin_cases j <;> simp [q1i, q10, q39, TM2.stepAux,
         List.replicate_succ]))
lemma qez (haOpt : ∀ _ : αΓ, aOpt.isSome)
   (xr xf : List αΓ) (m k : ℕ) (acc : List (Γ k₀)) :
   ∃ s ≤ xr.length + 1,
     (flip bind (TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
       (some (q10 k₀ v₀ (some (.inr 5)) (Function.update (fun _ ↦ []) k₀ acc)
         [] xr xf m k 0 [] [])) =
       some (q10 k₀ v₀ (some (.inr 6))
         (Function.update (fun _ ↦ []) k₀
           (xr.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc))
         [] [] (xr.reverse ++ xf) m k 0 [] []) := by
 rcases ha : aOpt with _ | d
 · cases xr with
   | nil => exact q47 (congrArg some (qg rfl rfl fun
       | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
   | cons a _ => have := haOpt a; rw [ha] at this; cases this
 · induction xr generalizing xf acc with
   | nil => exact q47 (congrArg some (qg rfl rfl fun
       | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
   | cons a _ ih =>
     rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
       List.singleton_append, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
       List.singleton_append]
     exact q3u (ih (a :: xf) (inA.symm (.inl (.inl a)) :: acc))
       (congrArg some (qg rfl rfl fun
         | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
             simp [q1i, q10, q39, TM2.stepAux, *]
         | .inr j => by fin_cases j <;> rfl))
lemma qe6 (haOpt : ∀ _ : αΓ, aOpt.isSome)
   (ms : ∀ k : K, List (Γ k)) (xr xf : List αΓ) (m k : ℕ) :
   ∃ s ≤ xf.length + 1,
     (flip bind (TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
       (some (q10 k₀ v₀ (some (.inr 6)) ms [] xr xf m k 0 [] [])) =
       some (q10 k₀ v₀ (some (.inl main)) ms [] (xf.reverse ++ xr) [] m k 0 [] []) := by
 rcases ha : aOpt with _ | d
 · cases xf with
   | nil => exact q47 (congrArg some (qg rfl rfl fun
       | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
   | cons a _ => have := haOpt a; rw [ha] at this; cases this
 · induction xf generalizing xr with
   | nil => exact q47 (congrArg some (qg rfl rfl fun
       | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
   | cons a _ ih =>
     rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
       List.singleton_append]
     exact q3u (ih (a :: xr)) (congrArg some (qg rfl rfl fun
       | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
lemma qbi (xr : List αΓ) (m k : ℕ) (u : List (Γ k₁)) (acc : List Bool) :
   ∃ s ≤ u.length + 1,
     (flip bind (TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
       (some (q10 k₀ v₀ (some (.inr 7)) (Function.update (fun _ ↦ []) k₁ u)
         [] xr [] m k 0 acc [])) =
       some (q10 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
         [] xr [] m k 0 (u.reverse.map outA ++ acc) []) := by
 induction u generalizing acc with
 | nil =>
   refine q47 ?_
   change some (TM2.stepAux (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
   dsimp only [q1i, q10, q39, TM2.stepAux]; rw [Function.update_self]
   exact congrArg some (qg rfl rfl fun
     | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [q39, *]
     | .inr j => by fin_cases j <;> rfl)
 | cons z _ ih =>
   rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
     List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
   refine q3u (ih (outA z :: acc)) ?_
   change some (TM2.stepAux (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
   dsimp only [q1i, q10, q39, TM2.stepAux]; rw [Function.update_self]
   exact congrArg some (qg rfl rfl fun
     | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [q39, *]
     | .inr j => by fin_cases j <;> rfl)
lemma qde (xr : List αΓ) (k : ℕ) (st : List Bool) :
   ∃ s ≤ xr.length + k + st.length + 3,
     (flip bind (TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
       (some (q10 k₀ v₀ (some (.inr 8)) (fun _ ↦ []) [] xr [] 0 k 0 st [])) =
       some (q10 k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] st.reverse) := by
 let p := q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt
 let c (l : Option (q9l Λ)) (x : List αΓ) (n : ℕ) (u o : List Bool) :
     TM2.Cfg (q9o Γ αΓ) (q9l Λ) (σ × q6u αΓ (Γ k₀)) :=
   q10 k₀ v₀ l (fun _ ↦ []) [] x [] 0 n 0 u o
 have h8 : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
     (flip bind (TM2.step p))^[s] (some (c (some (.inr 8)) u k st [])) =
       some (c (some (.inr 9)) [] k st []) := fun u ↦ by
   induction u with
   | nil => exact q47 (congrArg some (qg rfl rfl fun
       | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
   | cons _ _ ih =>
     rw [List.length_cons, Nat.add_right_comm]
     exact q3u ih (congrArg some (qg rfl rfl fun
       | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
 have h9 : ∀ n : ℕ, ∃ s ≤ n + 1,
     (flip bind (TM2.step p))^[s] (some (c (some (.inr 9)) [] n st [])) =
       some (c (some (.inr 10)) [] 0 st []) := fun n ↦ by
   induction n with
   | zero => exact q47 (congrArg some (qg rfl rfl fun
       | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
   | succ _ ih =>
     rw [Nat.add_right_comm]
     exact q3u ih (congrArg some (qg rfl rfl fun
       | .inl _ => rfl
       | .inr j => by fin_cases j <;> simp [p, c, q1i, q10, q39, TM2.stepAux,
           List.replicate_succ]))
 have h10 : ∀ u acc : List Bool, ∃ s ≤ u.length + 1,
     (flip bind (TM2.step p))^[s] (some (c (some (.inr 10)) [] 0 u acc)) =
       some (c none [] 0 [] (u.reverse ++ acc)) := fun u ↦ by
   induction u with
   | nil => intro _; exact q47 (congrArg some (qg rfl rfl fun
       | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
   | cons b _ ih =>
     intro acc; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
       List.singleton_append]
     exact q3u (ih (b :: acc)) (congrArg some (qg rfl rfl fun
       | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
 have h10s := h10 st []; rw [List.append_nil] at h10s
 rcases qe (qe (h8 xr) (h9 k)) h10s with ⟨s, hs, h⟩
 exact ⟨s, hs.trans (by omega), h⟩
lemma qco (haOpt : ∀ _ : αΓ, aOpt.isSome)
   (L : List αΓ) (m k : ℕ) (sk : List Bool) :
   let inStep :=
     (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
       sk.map Sum.inr).map inA.symm
   ∃ s ≤ 2 * L.length + 2 * k + sk.length + 7,
     (flip bind (TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
       (some (q10 k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0
         sk.reverse [])) =
       some (q10 k₀ v₀ (some (.inl main)) (Function.update (fun _ ↦ []) k₀ inStep)
         [] L.reverse [] m (k + 1) 0 [] []) := by
 intro inStep
 have hs1 : TM2.step (q1i k₀ k₁ main v₀ progM αΓ inA outA aOpt)
     (q10 k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0 sk.reverse []) =
     some (q10 k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ [])
       [] L.reverse [] m k 0 sk.reverse []) :=
   congrArg some (qg rfl rfl fun
     | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
         simp [q1i, q10, q39, TM2.stepAux, List.replicate_succ, *]
     | .inr j => by fin_cases j <;> simp [q1i, q10, q39, TM2.stepAux,
         List.replicate_succ])
 have hp2 := qby k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k sk.reverse []
 rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
 have hp3 := qdz k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k 0
   (sk.map (inA.symm ∘ Sum.inr))
 rw [Nat.zero_add] at hp3
 let acc3 := List.replicate k (inA.symm (.inl (.inr ()))) ++ sk.map (inA.symm ∘ Sum.inr)
 have hp4 := qd5 k₀ k₁ main v₀ progM inA outA aOpt
   (Function.update (fun _ ↦ []) k₀ acc3) L.reverse m (k + 1) 0
 rw [Nat.zero_add] at hp4
 have hp5 := qez k₀ k₁ main v₀ progM inA outA aOpt haOpt L.reverse [] m (k + 1) acc3
 have hin : L.reverse.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc3 = inStep := by
   simp [inStep, acc3, List.map_append, List.map_map, List.append_assoc, Function.comp_def]
 rw [hin, List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
 have hp6 := qe6 k₀ k₁ main v₀ progM inA outA aOpt haOpt
   (Function.update (fun _ ↦ []) k₀ inStep) [] L m (k + 1)
 rw [List.append_nil] at hp6
 rcases q8 hs1 (qe (qe (qe
   (qe hp2 hp3) hp4) hp5) hp6) with ⟨s, hs, h⟩
 exact ⟨s, hs.trans (by omega), h⟩
end IterHelpers
noncomputable def q9c {α αΓ : Type} [Fintype αΓ]
   {ea : α → List αΓ} (bound : α → ℕ) (init : α → List Bool)
   {step : (α × ℕ) × List Bool → List Bool}
   (Mstep : TM2ComputableInPolyTime
     (q6 (q6 ea Computability.q3) (id : List Bool → List Bool))
     (id : List Bool → List Bool) step)
   (S : Polynomial ℕ)
   (hS : ∀ x j, j ≤ bound x → (q19 step init x j).length ≤ S.eval (ea x).length) :
   TM2ComputableInPolyTime
     (fun x ↦ q6 (q6 ea Computability.q3)
       (id : List Bool → List Bool) ((x, bound x), init x))
     (id : List Bool → List Bool) (fun x ↦ q19 step init x (bound x)) := by
 let _ := Mstep.tm.kDecidableEq; let _ := Mstep.tm.kFin
 let _ := Mstep.tm.ΛFin; let _ := Mstep.tm.σFin; let _ := Mstep.tm.Γk₀Fin
 let k₀ := Mstep.tm.k₀; let k₁ := Mstep.tm.k₁; let main := Mstep.tm.main
 let v₀ := Mstep.tm.initialState; let pm := Mstep.tm.m
 let inA := Mstep.inputAlphabet; let outA := Mstep.outputAlphabet
 let qb := q1i k₀ k₁ main v₀ pm αΓ inA outA (q17 αΓ)
 let pIter : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * S + Polynomial.C 9 +
   Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)
 let pTime : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) + Polynomial.X * pIter +
   (Polynomial.C 2 * Polynomial.X + S + Polynomial.C 4)
 refine
   { tm := { K := qe7 Mstep.tm.K, k₀ := .inr 0, k₁ := .inr 7, Γ := q9o Mstep.tm.Γ αΓ,
             Λ := q9l Mstep.tm.Λ, main := .inr 0,
             σ := Mstep.tm.σ × q6u αΓ (Mstep.tm.Γ k₀), initialState := (v₀, none),
             Γk₀Fin := inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool)), m := qb }
     inputAlphabet := Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool), outputAlphabet := Equiv.refl Bool
     time := pTime, outputsFun := fun x ↦ ?_ }
 let L := ea x; let B := bound x; let s₀ := init x
 let W := q6 (q6 ea Computability.q3)
   (id : List Bool → List Bool) ((x, B), s₀)
 have hN : W.length = L.length + B + s₀.length := by
   simp [W, L, B, s₀, Computability.q2d]; omega
 have hS_mono : ∀ j ≤ B, (q19 step init x j).length ≤ S.eval W.length := fun j hj ↦
   (hS x j hj).trans (S.q51 (by change L.length ≤ W.length; omega))
 have hp0 := qf4 k₀ k₁ main v₀ pm inA outA (q17 αΓ) W [] 0 [] q1d
 have hW_x : (W.filterMap fun | .inl (.inl a) => some a | _ => none) = L := by
   simp [W, L, q1k, Computability.q3, List.map_append, List.map_map,
     List.filterMap_append, List.filterMap_map, Function.comp_def]
 have hW_b : (W.filter fun | .inl (.inr _) => true | _ => false).length = B := by
   simp [W, q1k, Computability.q3, List.map_append, List.map_map,
     List.filter_append, List.filter_map, Function.comp_def]
 have hW_s : (W.filterMap fun | .inr b => some b | _ => none) = s₀ := by
   simp [W, q1k, Computability.q3, List.map_append, List.map_map,
     List.filterMap_append, List.filterMap_map, Function.comp_def]
 rw [List.append_nil, List.append_nil, Nat.zero_add, hW_x, hW_b, hW_s] at hp0
 have hOneIter : ∀ (k m : ℕ), k + (m + 1) = B →
     ∃ s ≤ pIter.eval W.length,
       (flip bind (TM2.step qb))^[s]
         (some (q10 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
           [] L.reverse [] (m + 1) k 0 (q19 step init x k).reverse [])) =
         some (q10 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
           [] L.reverse [] m (k + 1) 0 (q19 step init x (k + 1)).reverse []) := by
   intro k m hkm
   let sk := q19 step init x k; let sk1 := q19 step init x (k + 1)
   let inStep : List (Mstep.tm.Γ k₀) :=
     (q6 (q6 ea Computability.q3) (id : List Bool → List Bool)
       ((x, k), sk)).map inA.invFun
   let outStep : List (Mstep.tm.Γ k₁) := sk1.map outA.invFun
   have hprep := qco k₀ k₁ main v₀ pm inA outA (q17 αΓ)
     q1d L m k sk
   have hin_eq :
       (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
         sk.map Sum.inr).map inA.symm = inStep := by
     simp [inStep, L, q1k, Computability.q3, List.map_append,
       List.map_map, Function.comp_def]
   dsimp only at hprep; rw [hin_eq] at hprep
   let mkStk : (∀ j, List (Mstep.tm.Γ j)) → ∀ k', List (q9o Mstep.tm.Γ αΓ k') :=
     fun S ↦ q39 S [] L.reverse [] m (k + 1) 0 [] []
   let initM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := initList Mstep.tm inStep
   let haltM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := haltList Mstep.tm outStep
   rw [show q10 k₀ v₀ (some (.inl main))
         (Function.update (fun _ ↦ []) k₀ inStep) [] L.reverse [] m (k + 1) 0 [] [] =
       q14 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM from
     qg rfl rfl fun
       | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
           simp [q14, mkStk, initM, initList, q10, q39, k₀, *]
       | .inr j => by fin_cases j <;> rfl] at hprep
   have hout := Mstep.outputsFun ((x, k), sk)
   have hrun : ∃ s ≤ Mstep.time.eval
       (q6 (q6 ea Computability.q3) (id : List Bool → List Bool)
         ((x, k), sk)).length,
       (flip bind (TM2.step qb))^[s]
         (some (q14 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM)) =
         some (q14 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM) :=
     ⟨hout.steps, hout.steps_le_m, q5d Sum.inl Sum.inl (some (.inr 7))
       Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
       mkStk (fun _ _ ↦ rfl)
       (fun S j u ↦ funext fun
         | .inl j' => by
           by_cases hj : j' = j
           · subst hj; simp [mkStk, q39]
           · rw [Function.update_of_ne (a := (Sum.inl j' : qe7 Mstep.tm.K))
               (a' := Sum.inl j) (fun h ↦ hj (Sum.inl.inj h))]; simp [mkStk, q39, hj]
         | .inr j' => by fin_cases j' <;> rfl)
       (pm : Mstep.tm.Λ → TM2.Stmt (fun j ↦ q9o Mstep.tm.Γ αΓ (.inl j)) Mstep.tm.Λ Mstep.tm.σ)
       qb (fun _ ↦ rfl) hout.steps (by exact hout.evals_in_steps)⟩
   rw [show q14 Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM =
       q10 k₀ v₀ (some (.inr 7))
         (Function.update (fun _ ↦ []) k₁ outStep) [] L.reverse [] m (k + 1) 0 [] [] from
     qg rfl rfl fun
       | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;>
           simp [q14, mkStk, haltM, haltList, q10, q39, k₁, *]
       | .inr j => by fin_cases j <;> rfl] at hrun
   have hp7 := qbi k₀ k₁ main v₀ pm inA outA (q17 αΓ)
     L.reverse m (k + 1) outStep []
   rw [show outStep.reverse.map outA ++ [] = sk1.reverse by
     simp [outStep, ← List.map_reverse]] at hp7
   rcases qe (qe hprep hrun) hp7 with ⟨s, hs, h⟩
   have hsk_le : sk.length ≤ S.eval W.length := hS_mono k (by omega)
   have hsk1_le : sk1.length ≤ S.eval W.length := hS_mono (k + 1) (by omega)
   have hout_len : outStep.length = sk1.length := by simp [outStep]
   have hMstep_time : Mstep.time.eval (q6 (q6 ea Computability.q3)
         (id : List Bool → List Bool) ((x, k), sk)).length ≤
       (Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)).eval W.length := by
     rw [Polynomial.eval_comp]; refine Mstep.time.q51 ?_
     simp only [q4r, Computability.q2d, id_eq, Polynomial.eval_add,
       Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
     change L.length + k + sk.length ≤ 2 * W.length + S.eval W.length; omega
   refine ⟨s, hs.trans ?_, h⟩
   simp only [pIter, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
     Polynomial.eval_X]; omega
 have hLoop : ∀ (m k : ℕ), k + m = B →
     ∃ s ≤ m * pIter.eval W.length + 1,
       (flip bind (TM2.step qb))^[s]
         (some (q10 k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
           [] L.reverse [] m k 0 (q19 step init x k).reverse [])) =
         some (q10 k₀ v₀ (some (.inr 8)) (fun _ ↦ [])
           [] L.reverse [] 0 B 0 (q19 step init x B).reverse []) := by
   intro m; induction m with
   | zero =>
     intro k hkm; obtain rfl : k = B := by omega
     rw [Nat.zero_mul, Nat.zero_add]
     refine q47 (congrArg some (qg rfl rfl fun
       | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
   | succ m ih =>
     intro k hkm
     rcases qe (hOneIter k m hkm) (ih (k + 1) (by omega)) with ⟨s, hs, h⟩
     exact ⟨s, hs.trans (by rw [Nat.add_one_mul]; omega), h⟩
 have hpClean := qde k₀ k₁ main v₀ pm inA outA (q17 αΓ)
   L.reverse B (q19 step init x B).reverse
 rw [List.reverse_reverse, List.length_reverse, List.length_reverse] at hpClean
 have hev : ∃ s ≤ pTime.eval W.length,
     (flip bind (TM2.step qb))^[s]
       (some (q10 k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])) =
       some (q10 k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (q19 step init x B)) := by
   rcases qe (qe hp0 (hLoop B 0 (by omega))) hpClean
     with ⟨s, hs, h⟩
   have hmul : B * pIter.eval W.length ≤ W.length * pIter.eval W.length :=
     Nat.mul_le_mul_right _ (by omega)
   have hfin : (q19 step init x B).length ≤ S.eval W.length := hS_mono B le_rfl
   refine ⟨s, hs.trans ?_, h⟩
   simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
     Polynomial.eval_X]; omega
 let instΓ0 : Fintype (q9o Mstep.tm.Γ αΓ (.inr 0)) :=
   inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool))
 have hmi : List.map (Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool)).invFun W = W := List.map_id W
 have hmo : List.map (Equiv.refl Bool).invFun (q19 step init x B) =
     q19 step init x B := List.map_id _
 dsimp only [id_eq]; change TM2OutputsInTime _ (List.map _ W) _ _; rw [hmi, hmo]
 exact @q1v (qe7 Mstep.tm.K) _ _ (.inr 0) (.inr 7)
   (q9o Mstep.tm.Γ αΓ) instΓ0 (q9l Mstep.tm.Λ) _ (.inr 0)
   (Mstep.tm.σ × q6u αΓ (Mstep.tm.Γ k₀)) _ (v₀, none) qb
   W (q19 step init x B) (pTime.eval W.length)
   (q10 k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])
   (q10 k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (q19 step init x B))
   ⟨rfl, rfl, rfl, fun
     | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
   ⟨rfl, rfl, rfl, fun
     | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩ hev
end Turing
namespace Computability
lemma q34 {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
   {ea : α → List αΓ} {eb : β → List βΓ} :
   q1 (q6 ea eb) ea Prod.fst := q3f ea eb
lemma q33 {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
   {ea : α → List αΓ} {eb : β → List βΓ} :
   q1 (q6 ea eb) eb Prod.snd := q3b ea eb
lemma q62 {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
   q1 ea eb (fun _ ↦ b) := q2z ea eb b
theorem q1.of_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
   {f g : α → β} (hf : q1 ea eb f) (h : ∀ x, f x = g x) :
   q1 ea eb g := by have hfg : f = g := funext h; rwa [← hfg]
theorem q1.q73 {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
   {f : α → β} {g : List αΓ → List βΓ}
   (hg : q1 (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
   (heq : ∀ x, eb (f x) = g (ea x)) : q1 ea eb f := by
 rcases qt.mp hg with ⟨M⟩
 exact qt.mpr
   ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (ea a) }⟩
theorem q5q {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
   (p : αΓ → Option βΓ) :
   q1 (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.filterMap p) := by
 let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite βΓ
 exact ⟨Turing.q1z αΓ βΓ p⟩
theorem q42 {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] (g : αΓ → βΓ) :
   q1 (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.map g) :=
 (q5q (some ∘ g)).of_eq fun L ↦ by
   induction L with | nil => rfl | cons _ _ _ => simp
theorem q1.not {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
   (hf : q1 ea encodeBool f) :
   q1 ea encodeBool (fun x ↦ !(f x)) := hf.comp ⟨Turing.qat⟩
theorem q1.and {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
   (hf : q1 ea encodeBool f) (hg : q1 ea encodeBool g) :
   q1 ea encodeBool (fun x ↦ f x && g x) :=
 (hf.prodMk hg).comp ⟨Turing.qas⟩
theorem q1.or {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
   (hf : q1 ea encodeBool f) (hg : q1 ea encodeBool g) :
   q1 ea encodeBool (fun x ↦ f x || g x) :=
 (hf.prodMk hg).comp ⟨Turing.qb1⟩
theorem q1.qg5 {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
   (hf : q1 ea encodeBool f) (hg : q1 ea encodeBool g) :
   q1 ea encodeBool (fun x ↦ f x == g x) :=
 (hf.prodMk hg).comp ⟨Turing.q44 (fun a b ↦ a == b)⟩
theorem q1.ite {α β αΓ βΓ : Type} [Finite βΓ]
   {ea : α → List αΓ} {eb : β → List βΓ} {c : α → Bool} {f g : α → β}
   (hc : q1 ea encodeBool c) (hf : q1 ea eb f)
   (hg : q1 ea eb g) :
   q1 ea eb (fun x ↦ if c x then f x else g x) := by
 let _ := Fintype.ofFinite βΓ
 rcases qt.mp (hc.prodMk (hf.prodMk hg)) with ⟨Mp⟩
 let Ms := Turing.q8u βΓ
 let Msel : Turing.TM2ComputableInPolyTime (q6 encodeBool (q6 eb eb)) eb
     (fun p : Bool × (β × β) ↦ if p.1 then p.2.1 else p.2.2) :=
   { tm := Ms.tm, inputAlphabet := Ms.inputAlphabet, outputAlphabet := Ms.outputAlphabet,
     time := Ms.time,
     outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
       have hout := Ms.outputsFun (b, (eb y₁, eb y₂))
       have heq : (if b then eb y₁ else eb y₂) = eb (if b then y₁ else y₂) := by cases b <;> rfl
       rw [heq] at hout; exact hout }
 exact qt.mpr ⟨Mp.comp Msel⟩
theorem q1u {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
   q1 ea q3 (fun x ↦ (ea x).length) := by
 let _ := Fintype.ofFinite αΓ; exact ⟨Turing.q3z ea⟩
theorem q38 :
   q1 (q6 q3 q3) q3 (fun p ↦ p.1 + p.2) :=
 ⟨Turing.q6a⟩
theorem q28 :
   q1 (q6 q3 q3) q3 (fun p ↦ p.1 * p.2) :=
 ⟨Turing.q6c⟩
theorem q5h : q1 q3 q3 Nat.succ :=
 (((q1f q3).prodMk (q62 1)).comp
   q38).of_eq fun _ ↦ rfl
theorem q4s {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ)
   (q : Polynomial ℕ) : q1 ea q3 (fun x ↦ q.eval (ea x).length) := by
 let _ := Fintype.ofFinite αΓ; exact ⟨Turing.qfo ea q⟩
lemma q6w (b : Bool) :
   q1 q3 (id : List Bool → List Bool) (fun n ↦ List.replicate n b) :=
 (q42 (fun _ : Unit ↦ b)).q73 fun n ↦ by simp [q3]
theorem q2h :
   q1 (q6 q3 q3) encodeBool
     (fun p ↦ decide (p.1 ≤ p.2)) :=
 (((q34.comp (q6w true)).prodMk q33).comp
   ⟨Turing.q7q⟩).of_eq fun ⟨_, _⟩ ↦ by simp
theorem q49 :
   q1 (q6 q3 q3) encodeBool
     (fun p ↦ decide (p.1 < p.2)) :=
 (((q34.comp q5h).prodMk q33).comp
   q2h).of_eq fun ⟨_, _⟩ ↦ rfl
theorem q3a :
   q1 (q6 q3 q3) encodeBool
     (fun p ↦ decide (p.1 = p.2)) := by
 refine (q2h.and
   ((q33.prodMk q34).comp q2h)).of_eq fun ⟨a, b⟩ ↦ ?_
 by_cases h : a = b
 · simp [h]
 · simp only [Function.comp_apply, decide_eq_false h, Bool.and_eq_false_iff,
     decide_eq_false_iff_not]; omega
theorem q63 :
   q1 encodeBool (id : List Bool → List Bool) (fun b ↦ [b]) :=
 (q1f (id : List Bool → List Bool)).q73 fun _ ↦ rfl
theorem q21 :
   q1 (q6 (id : List Bool → List Bool) (id : List Bool → List Bool))
     (id : List Bool → List Bool) (fun p ↦ p.1 ++ p.2) :=
 (q42 (Sum.elim id id : Bool ⊕ Bool → Bool)).q73 fun ⟨_, _⟩ ↦ by
   simp [q1k, Function.comp_def]
theorem q5y :
   q1 (q6 encodeBool (id : List Bool → List Bool))
     (id : List Bool → List Bool) (fun p ↦ p.1 :: p.2) :=
 (q42 (Sum.elim id id : Bool ⊕ Bool → Bool)).q73 fun ⟨_, _⟩ ↦ by
   simp [q1k, encodeBool, Function.comp_def]
theorem q40 :
   q1 (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
 ⟨Turing.q96⟩
theorem q57 :
   q1 (id : List Bool → List Bool) (id : List Bool → List Bool) List.reverse :=
 ⟨Turing.q8r⟩
theorem q5x :
   q1 (id : List Bool → List Bool) (id : List Bool → List Bool) List.tail := by
 have hrt : q1 (id : List Bool → List Bool) (id : List Bool → List Bool)
     (fun L ↦ L.tail.reverse) := ⟨Turing.q8t⟩
 exact (hrt.comp q57).of_eq fun L ↦ by simp
theorem q4o :
   q1 (q6 q3 encodeBool) (id : List Bool → List Bool)
     (fun p ↦ List.replicate p.1 p.2) :=
 (q1.ite q33 (q34.comp (q6w true))
   (q34.comp (q6w false))).of_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl
theorem q1.q50 {α αΓ : Type} {ea : α → List αΓ}
   {bound : α → ℕ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
   (hbound : q1 ea q3 bound)
   (hinit : q1 ea (id : List Bool → List Bool) init)
   (hstep : q1
     (q6 (q6 ea q3) (id : List Bool → List Bool))
     (id : List Bool → List Bool) step)
   (S : Polynomial ℕ)
   (hS : ∀ x j, j ≤ bound x → (q19 step init x j).length ≤ S.eval (ea x).length) :
   q1 ea (id : List Bool → List Bool)
     (fun x ↦ q19 step init x (bound x)) := by
 rcases qt.mp hbound with ⟨Mb⟩
 rcases qt.mp hstep with ⟨Mstep⟩
 let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
 let ea' : α → List ((αΓ ⊕ Unit) ⊕ Bool) := fun x ↦
   q6 (q6 ea q3) (id : List Bool → List Bool) ((x, bound x), init x)
 have hprep : q1 ea ea' id := by
   rcases qt.mp
     (((q1f ea).prodMk hbound).prodMk hinit) with ⟨Mp⟩
   exact qt.mpr ⟨{ Mp with outputsFun := fun a ↦ Mp.outputsFun a }⟩
 exact hprep.comp ⟨Turing.q9c bound init Mstep S hS⟩
theorem q1.exists_lt {α αΓ : Type} {ea : α → List αΓ}
   {bound : α → ℕ} {P : α × ℕ → Bool}
   (hbound : q1 ea q3 bound)
   (hP : q1 (q6 ea q3) encodeBool P) :
   q1 ea encodeBool (fun x ↦ (List.range (bound x)).any (fun i ↦ P (x, i))) := by
 rcases qt.mp hbound with ⟨Mb⟩
 let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
 let step : (α × ℕ) × List Bool → List Bool := fun p ↦ [p.2.headD false || P p.1]
 have hinv : ∀ x k, q19 step (fun _ ↦ [false]) x k =
     [(List.range k).any (fun i ↦ P (x, i))] := fun x k ↦ by
   induction k with
   | zero => rfl
   | succ k ih => rw [q4h, ih]; simp [step, List.range_succ]
 have hiter := hbound.q50 (q62 [false]) (step := step)
   (((q33.comp q40).or (q34.comp hP)).comp
     q63)
   (Polynomial.C 1) fun x j _ ↦ by rw [hinv x j]; simp
 exact (hiter.comp q40).of_eq fun x ↦ by
   dsimp only [Function.comp_apply]; rw [hinv x (bound x)]; rfl
theorem q1.forall_lt {α αΓ : Type} {ea : α → List αΓ}
   {bound : α → ℕ} {P : α × ℕ → Bool}
   (hbound : q1 ea q3 bound)
   (hP : q1 (q6 ea q3) encodeBool P) :
   q1 ea encodeBool (fun x ↦ (List.range (bound x)).all (fun i ↦ P (x, i))) :=
 (hbound.exists_lt hP.not).not.of_eq fun x ↦ by
   induction bound x with | zero => rfl | succ k ih => simp [List.range_succ, ih]
theorem q1.q6k {α αΓ : Type} {ea : α → List αΓ}
   {bound : α → ℕ} {P : α × ℕ → Bool}
   (hbound : q1 ea q3 bound)
   (hP : q1 (q6 ea q3) encodeBool P) :
   q1 ea q3
     (fun x ↦ ((List.range (bound x)).filter (fun i ↦ P (x, i))).length) := by
 rcases qt.mp hbound with ⟨Mb⟩
 let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
 let step : (α × ℕ) × List Bool → List Bool := fun p ↦ if P p.1 then true :: p.2 else p.2
 have hinv : ∀ x k, (q19 step (fun _ ↦ []) x k).length =
     ((List.range k).filter (fun i ↦ P (x, i))).length := fun x k ↦ by
   induction k with
   | zero => rfl
   | succ k ih =>
     rw [q4h]; cases h : P (x, k) <;> simp [step, h, ih, List.range_succ]
 rcases hbound.q36 with ⟨B, hB⟩
 have hiter := hbound.q50 (q62 []) (step := step)
   (q1.ite (q34.comp hP)
     (((q62 true).prodMk q33).comp q5y) q33) B fun x j hj ↦ by
   rw [hinv x j]; exact (List.length_filter_le _ _).trans (by
     simp only [List.length_range]; exact hj.trans (by simpa [q2d] using hB x))
 exact (hiter.comp (q1u (id : List Bool → List Bool))).of_eq
   fun x ↦ hinv x (bound x)
theorem q1.q8y {α αΓ : Type} {ea : α → List αΓ}
   {bound : α → ℕ} {f : α × ℕ → Bool}
   (hbound : q1 ea q3 bound)
   (hf : q1 (q6 ea q3) encodeBool f) :
   q1 ea (id : List Bool → List Bool)
     (fun x ↦ (List.range (bound x)).map (fun i ↦ f (x, i))) := by
 rcases qt.mp hbound with ⟨Mb⟩
 let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
 let step : (α × ℕ) × List Bool → List Bool := fun p ↦ f p.1 :: p.2
 have hinv : ∀ x k, q19 step (fun _ ↦ []) x k =
     ((List.range k).map (fun i ↦ f (x, i))).reverse := fun x k ↦ by
   induction k with
   | zero => rfl
   | succ k ih => rw [q4h, ih]; simp [step, List.range_succ]
 rcases hbound.q36 with ⟨B, hB⟩
 have hiter := hbound.q50 (q62 []) (step := step)
   (((q34.comp hf).prodMk q33).comp q5y) B fun x j hj ↦ by
   rw [hinv x j]; simp only [List.length_reverse, List.length_map, List.length_range]
   exact hj.trans (by simpa [q2d] using hB x)
 exact (hiter.comp q57).of_eq fun x ↦ by
   dsimp only [Function.comp_apply]; rw [hinv x (bound x), List.reverse_reverse]
theorem q1.q5p {α αΓ : Type} {ea : α → List αΓ}
   {bound : α → ℕ} {f : α × ℕ → List Bool}
   (hbound : q1 ea q3 bound)
   (hf : q1 (q6 ea q3) (id : List Bool → List Bool) f) :
   q1 ea (id : List Bool → List Bool)
     (fun x ↦ (List.range (bound x)).flatMap (fun i ↦ f (x, i))) := by
 rcases qt.mp hbound with ⟨Mb⟩
 let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
 let step : (α × ℕ) × List Bool → List Bool := fun p ↦ p.2 ++ f p.1
 have hinv : ∀ x k, q19 step (fun _ ↦ []) x k =
     (List.range k).flatMap (fun i ↦ f (x, i)) := fun x k ↦ by
   induction k with
   | zero => rfl
   | succ k ih => rw [q4h, ih]; simp [step, List.range_succ]
 rcases hbound.q36 with ⟨Bb, hBb⟩
 rcases hf.q36 with ⟨Bf, hBf⟩
 let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
 have hlen : ∀ x j, j ≤ bound x →
     ((List.range j).flatMap (fun i ↦ f (x, i))).length ≤ j * C.eval (ea x).length := fun x j ↦ by
   induction j with
   | zero => intro _; simp
   | succ j ih =>
     intro hj; simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
       List.flatMap_nil, List.append_nil, List.length_append]
     have h1 := ih (by omega)
     have hbf := hBf (x, j); simp only [id_eq, q4r, q2d] at hbf
     have hbi : j ≤ Bb.eval (ea x).length :=
       (by omega : j ≤ bound x).trans (by simpa [q2d] using hBb x)
     have h2 : (f (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
       simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
       exact Bf.q51 (by omega))
     rw [Nat.add_one_mul]; omega
 exact (hbound.q50 (q62 []) (step := step)
   ((q33.prodMk (q34.comp hf)).comp q21) (Bb * C) fun x j hj ↦ by
     rw [hinv x j, Polynomial.eval_mul]
     exact (hlen x j hj).trans (Nat.mul_le_mul_right _
       (hj.trans (by simpa [q2d] using hBb x)))).of_eq fun x ↦ hinv x (bound x)
theorem q37 :
   q1 (q6 q3 q3) q3 (fun p ↦ p.1 - p.2) := by
 let enc := q6 q3 q3
 let init : ℕ × ℕ → List Bool := fun p ↦ List.replicate p.1 true
 let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
 have hinv : ∀ p k, q19 step init p k = List.replicate (p.1 - k) true := fun ⟨a, _⟩ k ↦ by
   induction k with
   | zero => simp [init]
   | succ k ih =>
     rw [q4h, ih]; dsimp only [step]
     cases h : a - k with
     | zero => simp [show a - (k + 1) = 0 by omega]
     | succ m => simp [show a - (k + 1) = m by omega, List.replicate_succ]
 have hiter := q33.q50 (ea := enc) (init := init) (step := step)
   (q34.comp (q6w true)) (q33.comp q5x) Polynomial.X
   fun ⟨a, b⟩ j _ ↦ by
     rw [hinv (a, b) j]; simp only [enc, List.length_replicate, Polynomial.eval_X,
       q4r, q2d]; omega
 exact (hiter.comp (q1u (id : List Bool → List Bool))).of_eq
   fun ⟨a, b⟩ ↦ by dsimp only [Function.comp_apply]; rw [hinv (a, b) b]; simp
theorem q43 :
   q1 (q6 (id : List Bool → List Bool) q3) encodeBool
     (fun p ↦ p.1.getD p.2 false) := by
 let enc := q6 (id : List Bool → List Bool) q3
 let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
 have htail_drop : ∀ (k : ℕ) (L : List Bool), (L.drop k).tail = L.drop (k + 1) := fun k ↦ by
   induction k with
   | zero => intro L; cases L <;> rfl
   | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
 have hinv : ∀ p k, q19 step Prod.fst p k = p.1.drop k := fun ⟨L, _⟩ k ↦ by
   induction k with | zero => rfl | succ k ih => rw [q4h, ih]; exact htail_drop k L
 have hdrop_head : ∀ (k : ℕ) (L : List Bool), (L.drop k).headD false = L.getD k false := fun k ↦ by
   induction k with
   | zero => intro L; cases L <;> rfl
   | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
 have hiter := q33.q50 (ea := enc) (step := step) q34
   (q33.comp q5x) Polynomial.X fun ⟨L, i⟩ j _ ↦ by
     rw [hinv (L, i) j]; simp only [enc, List.length_drop, Polynomial.eval_X,
       q4r, id_eq, q2d]; omega
 exact (hiter.comp q40).of_eq fun ⟨L, i⟩ ↦ by
   dsimp only [Function.comp_apply]; rw [hinv (L, i) i]; exact hdrop_head i L
lemma qd3 (n k : ℕ) (hkn : k ≤ n) :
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
theorem q46 :
   q1 (q6 q3 q3) q3 (fun p ↦ p.1 / p.2) := by
 let enc := q6 (q6 q3 q3) q3
 have ha : q1 enc q3 (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := q34.comp q34
 have hb : q1 enc q3 (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := q34.comp q33
 have hpos : q1 enc encodeBool (fun q : (ℕ × ℕ) × ℕ ↦ decide (0 < q.1.2)) :=
   ((q62 0).prodMk hb).comp q49
 have hle : q1 enc encodeBool
     (fun q : (ℕ × ℕ) × ℕ ↦ decide ((q.2 + 1) * q.1.2 ≤ q.1.1)) :=
   ((((q33.comp q5h).prodMk hb).comp
     q28).prodMk ha).comp q2h
 refine (q34.q6k (hpos.and hle)).of_eq fun ⟨a, b⟩ ↦ ?_
 by_cases hb0 : b = 0
 · subst hb0; simp
 · have hbp : 0 < b := Nat.pos_of_ne_zero hb0
   have hpred : (fun i ↦ decide (0 < b) && decide ((i + 1) * b ≤ a)) =
       (fun i ↦ decide (i < a / b)) := funext fun i ↦ by
     simp only [hbp, decide_true, Bool.true_and, decide_eq_decide]
     exact ⟨fun h ↦ by have := (Nat.le_div_iff_mul_le hbp).mpr h; omega,
       fun h ↦ (Nat.le_div_iff_mul_le hbp).mp (by omega)⟩
   rw [hpred]; exact qd3 a (a / b) (Nat.div_le_self a b)
theorem q91 :
   q1 (q6 q3 q3) q3 (fun p ↦ p.1 % p.2) :=
 ((q34.prodMk ((q33.prodMk q46).comp
   q28)).comp q37).of_eq fun ⟨a, b⟩ ↦ by
     dsimp only [Function.comp_apply]; have h := Nat.div_add_mod a b; omega
end Computability
end
end PLM36
open Computability
open Finset Function Relation
variable {V : Type*}
variable {V : Type*}
variable {V : Type*}
variable {V : Type*}
variable {V : Type*}
variable {V : Type*} [Fintype V]
variable {V W : Type*}
open Function
variable {V W : Type*}
open Finset
variable {V : Type*}
variable {V : Type*}
variable {V : Type*}
open Finset Function Relation
variable {V : Type*}
variable {V : Type*}
variable {V : Type*}
variable {V W : Type*}
variable {V : Type*}
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
section PLM44
section
namespace Computability
def qa (k : ℕ) : List Bool := List.replicate k true ++ [false]
lemma q7a (k : ℕ) : qa k = List.replicate k true ++ [false] := rfl
@[simp] lemma qbc (k : ℕ) : (qa k).length = k + 1 := by
 simp [qa]
end Computability
end
end PLM44
section PLM45
section
namespace Computability
theorem q1.qck {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
   {f : α → β} {g : α → List βΓ}
   (hg : q1 ea (id : List βΓ → List βΓ) g)
   (heq : ∀ x, eb (f x) = g x) : q1 ea eb f := by
 rcases qt.mp hg with ⟨M⟩
 exact qt.mpr
   ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
      time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩
section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
lemma q8j [Finite αΓ] [Finite βΓ] :
   q1 (q6 ea eb) ea Prod.fst := q3f ea eb
lemma q9u [Finite αΓ] [Finite βΓ] :
   q1 (q6 ea eb) eb Prod.snd := q3b ea eb
lemma qdc [Finite αΓ] (b : β) :
   q1 ea eb (fun _ ↦ b) := q2z ea eb b
lemma qjl {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea encodeBool (fun x ↦ decide (f x = g x)) :=
 (hf.prodMk hg).comp q3a
lemma qiq {f g : α → List Bool} (hf : q1 ea id f)
   (hg : q1 ea id g) :
   q1 ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
 (hf.prodMk hg).comp q21
lemma qed {f : α → List Bool} {g : α → ℕ} (hf : q1 ea id f)
   (hg : q1 ea q3 g) :
   q1 ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
 (hf.prodMk hg).comp q43
end LocalCombinators
def q2p (L : List Bool) (p : ℕ) : ℕ :=
 ((List.range p).filter (fun q ↦ !(L.getD q false))).length
lemma q95 (L : List Bool) (p : ℕ) :
   q2p L p = ((List.range p).filter (fun q ↦ !(L.getD q false))).length := rfl
def q3h (L : List Bool) (r : ℕ) : ℕ :=
 ((List.range L.length).filter (fun p ↦ L.getD p false && decide (q2p L p = r))).length
lemma qab (L : List Bool) (r : ℕ) :
   q3h L r =
     ((List.range L.length).filter
       (fun p ↦ L.getD p false && decide (q2p L p = r))).length := rfl
lemma q98 (a b : ℕ) :
   List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
 induction b with
 | zero => simp
 | succ b ih =>
   rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
     List.map_append, List.map_cons, List.map_nil, List.append_assoc]
lemma q64 (k : ℕ) (rest : List Bool) {q : ℕ} (hq : q < k) :
   (qa k ++ rest).getD q false = true := by
 rw [q7a, List.append_assoc, List.getD_eq_getElem?_getD,
   List.getElem?_append_left (by simp [hq]), List.getElem?_replicate]
 simp [hq]
lemma q65 (k : ℕ) (rest : List Bool) :
   (qa k ++ rest).getD k false = false := by
 rw [q7a, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
   List.getElem?_append_right (by simp)]
 simp
lemma q5w (k : ℕ) (rest : List Bool) (q : ℕ) :
   (qa k ++ rest).getD (k + 1 + q) false = rest.getD q false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
   List.getElem?_append_right (by simp)]
 simp [show k + 1 + q - (k + 1) = q by omega]
lemma q3g (k : ℕ) (rest : List Bool) {p : ℕ}
   (hp : p ≤ k) : q2p (qa k ++ rest) p = 0 := by
 rw [q95, List.length_eq_zero_iff, List.filter_eq_nil_iff]
 intro q hq
 have hqk : q < k := (List.mem_range.mp hq).trans_le hp
 rw [q64 k rest hqk]
 simp
lemma q4j (k : ℕ) (rest : List Bool) (q : ℕ) :
   q2p (qa k ++ rest) (k + 1 + q) = q2p rest q + 1 := by
 rw [q95, q98 (k + 1) q, List.range_succ, List.filter_append,
   List.filter_append, List.length_append, List.length_append]
 have h1 : ((List.range k).filter fun i ↦ !((qa k ++ rest).getD i false)).length =
     0 := q3g k rest le_rfl
 have h2 : ([k].filter fun i ↦ !((qa k ++ rest).getD i false)).length = 1 := by
   rw [List.filter_cons, q65]
   simp
 have h3 : (((List.range q).map (k + 1 + ·)).filter
     fun i ↦ !((qa k ++ rest).getD i false)).length = q2p rest q := by
   rw [List.filter_map, List.length_map, q95]
   congr 1; refine List.filter_congr fun i _ ↦ ?_
   dsimp only [Function.comp_def]
   rw [q5w]
 omega
theorem q7f (k : ℕ) (rest : List Bool) (r : ℕ) :
   q3h (qa k ++ rest) r =
     match r with | 0 => k | r' + 1 => q3h rest r' := by
 rw [qab, List.length_append, qbc, q98 (k + 1),
   List.range_succ, List.filter_append, List.filter_append, List.length_append,
   List.length_append]
 have hmid : ([k].filter fun p ↦ (qa k ++ rest).getD p false &&
     decide (q2p (qa k ++ rest) p = r)).length = 0 := by
   rw [List.filter_cons, q65]
   simp
 cases r with
 | zero =>
   have hpre : ((List.range k).filter fun p ↦ (qa k ++ rest).getD p false &&
       decide (q2p (qa k ++ rest) p = 0)).length = k := by
     rw [List.filter_eq_self.mpr fun p hp ↦ ?_, List.length_range]
     have hpk : p < k := List.mem_range.mp hp
     rw [q64 k rest hpk,
       q3g k rest hpk.le]
     rfl
   have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
       (qa k ++ rest).getD p false &&
         decide (q2p (qa k ++ rest) p = 0)).length = 0 := by
     rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
     intro p hp
     rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
     simp [q4j]
   dsimp only; omega
 | succ r' =>
   have hpre : ((List.range k).filter fun p ↦ (qa k ++ rest).getD p false &&
       decide (q2p (qa k ++ rest) p = r' + 1)).length = 0 := by
     rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
     intro p hp
     have hpk : p < k := List.mem_range.mp hp
     simp [q3g k rest hpk.le]
   have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
       (qa k ++ rest).getD p false &&
         decide (q2p (qa k ++ rest) p = r' + 1)).length =
       q3h rest r' := by
     rw [List.filter_map, List.length_map, qab]
     congr 1; refine List.filter_congr fun q _ ↦ ?_
     dsimp only [Function.comp_def]
     rw [q5w, q4j]
     simp
   dsimp only; omega
@[simp] theorem q74 (ts : List ℕ) (r : ℕ) :
   q3h (ts.flatMap qa) r = ts.getD r 0 := by
 induction ts generalizing r with
 | nil => simp [q3h]
 | cons k ts ih =>
   rw [List.flatMap_cons, q7f]
   cases r with
   | zero => rfl
   | succ r' => exact ih r'
theorem q8d :
   q1 (q6 (id : List Bool → List Bool) q3) q3
     (fun p ↦ q2p p.1 p.2) :=
 q9u.q6k (qed (q8j.comp q8j) q9u).not
theorem q53 :
   q1 (q6 (id : List Bool → List Bool) q3) q3
     (fun p ↦ q3h p.1 p.2) := by
 let enc := q6 (id : List Bool → List Bool) q3
 have hbound : q1 enc q3 (fun p : List Bool × ℕ ↦ p.1.length) :=
   q8j.comp (q1u (id : List Bool → List Bool))
 have hL : q1 (q6 enc q3) (id : List Bool → List Bool)
     (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := q8j.comp q8j
 have hr : q1 (q6 enc q3) q3
     (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) := q8j.comp q9u
 have hfb : q1 (q6 enc q3) q3
     (fun q : (List Bool × ℕ) × ℕ ↦ q2p q.1.1 q.2) :=
   (hL.prodMk q9u).comp q8d
 exact hbound.q6k ((qed hL q9u).and (qjl hfb hr))
theorem q4n :
   q1 q3 (id : List Bool → List Bool) qa :=
 qiq (((q1f q3).prodMk (qdc true)).comp
   q4o) (qdc [false])
end Computability
end
end PLM45
section PLM46
section
namespace Computability
abbrev q6x (n : ℕ) : Type := Fin n × Bool
abbrev q2o (n : ℕ) : Type := q6x n × q6x n × q6x n
namespace q2o
def q8k {n : ℕ} (c : q2o n) (τ : Fin n → Bool) : Prop :=
 τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2
@[simp] lemma qbv {n : ℕ} {c : q2o n} {τ : Fin n → Bool} :
   c.q8k τ ↔ τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2 := Iff.rfl
instance qgq {n : ℕ} (c : q2o n) (τ : Fin n → Bool) :
   Decidable (c.q8k τ) :=
 inferInstanceAs (Decidable (τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2))
end q2o
structure q7 where
 numVars : ℕ
 clauses : List (q2o numVars)
 deriving DecidableEq
theorem q7.ext {Φ₁ Φ₂ : q7}
   (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
 cases Φ₁; cases Φ₂; simp only at hn hc; subst hn; cases hc; rfl
namespace q7
def IsSatisfiable (Φ : q7) : Prop :=
 ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.q8k τ
@[simp] lemma qd0 {Φ : q7} :
   Φ.IsSatisfiable ↔ ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.q8k τ := Iff.rfl
instance qfn (Φ : q7) : Decidable Φ.IsSatisfiable :=
 inferInstanceAs (Decidable (∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.q8k τ))
end q7
def q88 : Set q7 := {Φ | Φ.IsSatisfiable}
@[simp] lemma q77 {Φ : q7} :
   Φ ∈ q88 ↔ Φ.IsSatisfiable := Iff.rfl
def qi (Φ : q7) : List Bool :=
 qa Φ.numVars ++ Φ.clauses.flatMap fun c ↦
   qa c.1.1.1 ++ qa (cond c.1.2 1 0) ++
   qa c.2.1.1.1 ++ qa (cond c.2.1.2 1 0) ++
   qa c.2.2.1.1 ++ qa (cond c.2.2.2 1 0)
lemma q9w (Φ : q7) :
   qi Φ = qa Φ.numVars ++ Φ.clauses.flatMap fun c ↦
     qa c.1.1.1 ++ qa (cond c.1.2 1 0) ++
     qa c.2.1.1.1 ++ qa (cond c.2.1.2 1 0) ++
     qa c.2.2.1.1 ++ qa (cond c.2.2.2 1 0) := rfl
def q8m {n : ℕ} (c : q2o n) : List ℕ :=
 [c.1.1.1, cond c.1.2 1 0, c.2.1.1.1, cond c.2.1.2 1 0, c.2.2.1.1, cond c.2.2.2 1 0]
def q68 (Φ : q7) : List ℕ :=
 Φ.numVars :: Φ.clauses.flatMap q8m
lemma q5c (Φ : q7) :
   qi Φ = (q68 Φ).flatMap qa := by
 rw [q9w, q68, List.flatMap_cons, List.flatMap_assoc]
 congr 1; exact List.flatMap_congr fun _ _ ↦ by simp [q8m, List.append_assoc]
lemma q66 (ts : List ℕ) :
   (ts.flatMap qa).filterMap (fun b ↦ if b then none else some ()) =
     q3 ts.length := by
 induction ts with
 | nil => simp [qf6]
 | cons k ts ih =>
   have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
     induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
   rw [List.flatMap_cons, List.filterMap_append, q7a, List.filterMap_append, hrep,
     ih, List.length_cons, qex]; rfl
lemma q92 (Φ : q7) :
   (qi Φ).filterMap (fun b ↦ if b then none else some ()) =
     q3 (1 + 6 * Φ.clauses.length) := by
 rw [q5c, q66]
 congr 1; simp [q68, q8m, List.length_flatMap, List.map_const',
   List.sum_replicate, Nat.add_comm, Nat.mul_comm]
lemma qdk {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 6)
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
lemma q6b (Φ : q7) (r : ℕ) :
   q3h (qi Φ) r = (q68 Φ).getD r 0 := by
 rw [q5c, q74]
lemma q6g (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
 cases b <;> rfl
lemma q7h (Φ : q7) (j r : ℕ) (hr : r < 6) :
   q3h (qi Φ) (6 * j + (r + 1)) =
     (Φ.clauses[j]?.map fun c ↦ (q8m c).getD r 0).getD 0 := by
 rw [show 6 * j + (r + 1) = (6 * j + r) + 1 by omega, q6b,
   q68, List.getD_cons_succ, qdk _ (fun _ ↦ rfl) Φ.clauses j r hr]
section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
lemma qih [Finite αΓ] [Finite βΓ] :
   q1 (q6 ea eb) ea Prod.fst := q3f ea eb
lemma qin [Finite αΓ] [Finite βΓ] :
   q1 (q6 ea eb) eb Prod.snd := q3b ea eb
lemma q4k [Finite αΓ] (b : β) :
   q1 ea eb (fun _ ↦ b) := q2z ea eb b
lemma qff {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x ↦ f x + g x) :=
 (hf.prodMk hg).comp q38
lemma qi5 {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x ↦ f x * g x) :=
 (hf.prodMk hg).comp q28
lemma qip {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x ↦ f x - g x) :=
 (hf.prodMk hg).comp q37
lemma qis {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x ↦ f x / g x) :=
 (hf.prodMk hg).comp q46
lemma qj6 {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea encodeBool (fun x ↦ decide (f x = g x)) :=
 (hf.prodMk hg).comp q3a
lemma qaz {f g : α → List Bool} (hf : q1 ea id f)
   (hg : q1 ea id g) :
   q1 ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
 (hf.prodMk hg).comp q21
end LocalCombinators
theorem q9v :
   q1 qi (id : List Bool → List Bool) qi :=
 (q1f (id : List Bool → List Bool)).q73 fun _ ↦ rfl
theorem q72 :
   q1 qi q3 (fun Φ ↦ Φ.numVars) :=
 ((q9v.prodMk (q4k 0)).comp q53).of_eq
   fun Φ ↦ q6b Φ 0
theorem q6i :
   q1 qi q3 (fun Φ ↦ Φ.clauses.length) := by
 have htok : q1 qi q3 (fun Φ ↦ 1 + 6 * Φ.clauses.length) :=
   (q5q (fun b : Bool ↦ if b then none else some ())).q73
     fun Φ ↦ (q92 Φ).symm
 exact (qis (qip htok (q4k 1)) (q4k 6)).of_eq fun _ ↦ by omega
lemma q41 (off : ℕ) :
   q1 (q6 qi q3) q3
     (fun p ↦ q3h (qi p.1) (6 * p.2 + off)) :=
 ((qih.comp q9v).prodMk
   (qff (qi5 (q4k 6) qin) (q4k off))).comp q53
def q5m (Φ : q7) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.1.1.1).getD 0
def q4w (Φ : q7) (j : ℕ) : Bool :=
 (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false
def q5n (Φ : q7) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.1.1.1).getD 0
def q4x (Φ : q7) (j : ℕ) : Bool :=
 (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false
def q5o (Φ : q7) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.2.1.1).getD 0
def q4y (Φ : q7) (j : ℕ) : Bool :=
 (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false
lemma qcz (Φ : q7) (j : ℕ) :
   q4w Φ j = (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false := rfl
lemma qd6 (Φ : q7) (j : ℕ) :
   q4x Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false := rfl
lemma qcy (Φ : q7) (j : ℕ) :
   q4y Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false := rfl
@[simp] lemma qc4 {Φ : q7} {j : ℕ}
   (hj : j < Φ.clauses.length) : q5m Φ j = (Φ.clauses[j]'hj).1.1.val := by
 simp [q5m, List.getElem?_eq_getElem hj]
@[simp] lemma qbz {Φ : q7} {j : ℕ}
   (hj : j < Φ.clauses.length) : q4w Φ j = (Φ.clauses[j]'hj).1.2 := by
 simp [q4w, List.getElem?_eq_getElem hj]
@[simp] lemma qc1 {Φ : q7} {j : ℕ}
   (hj : j < Φ.clauses.length) : q5n Φ j = (Φ.clauses[j]'hj).2.1.1.val := by
 simp [q5n, List.getElem?_eq_getElem hj]
@[simp] lemma qc2 {Φ : q7} {j : ℕ}
   (hj : j < Φ.clauses.length) : q4x Φ j = (Φ.clauses[j]'hj).2.1.2 := by
 simp [q4x, List.getElem?_eq_getElem hj]
@[simp] lemma qc6 {Φ : q7} {j : ℕ}
   (hj : j < Φ.clauses.length) : q5o Φ j = (Φ.clauses[j]'hj).2.2.1.val := by
 simp [q5o, List.getElem?_eq_getElem hj]
@[simp] lemma qc0 {Φ : q7} {j : ℕ}
   (hj : j < Φ.clauses.length) : q4y Φ j = (Φ.clauses[j]'hj).2.2.2 := by
 simp [q4y, List.getElem?_eq_getElem hj]
lemma q9g (r : ℕ) (hr : r < 6) (f : q7 → ℕ → ℕ)
   (hf : ∀ Φ j, f Φ j = (Φ.clauses[j]?.map fun c ↦ (q8m c).getD r 0).getD 0) :
   q1 (q6 qi q3) q3
     (fun p ↦ f p.1 p.2) :=
 (q41 (r + 1)).of_eq fun ⟨Φ, j⟩ ↦ by
   rw [hf, q7h Φ j r hr]
lemma q9j (r : ℕ) (hr : r < 6) (f : q7 → ℕ → Bool)
   (hf : ∀ Φ j, f Φ j = decide ((Φ.clauses[j]?.map fun c ↦ (q8m c).getD r 0).getD 0 = 1)) :
   q1 (q6 qi q3) encodeBool
     (fun p ↦ f p.1 p.2) :=
 (qj6 (q41 (r + 1)) (q4k 1)).of_eq fun ⟨Φ, j⟩ ↦ by
   dsimp only; rw [hf, q7h Φ j r hr]
theorem q7r :
   q1 (q6 qi q3) q3
     (fun p ↦ q5m p.1 p.2) := q9g 0 (by omega) q5m fun _ _ ↦ rfl
theorem q7m :
   q1 (q6 qi q3) encodeBool
     (fun p ↦ q4w p.1 p.2) := q9j 1 (by omega) q4w fun Φ j ↦ by
 rw [qcz]; cases Φ.clauses[j]? <;> [rfl; exact (q6g _).symm]
theorem q7t :
   q1 (q6 qi q3) q3
     (fun p ↦ q5n p.1 p.2) := q9g 2 (by omega) q5n fun _ _ ↦ rfl
theorem q7u :
   q1 (q6 qi q3) encodeBool
     (fun p ↦ q4x p.1 p.2) := q9j 3 (by omega) q4x fun Φ j ↦ by
 rw [qd6]; cases Φ.clauses[j]? <;> [rfl; exact (q6g _).symm]
theorem q7o :
   q1 (q6 qi q3) q3
     (fun p ↦ q5o p.1 p.2) := q9g 4 (by omega) q5o fun _ _ ↦ rfl
theorem q7p :
   q1 (q6 qi q3) encodeBool
     (fun p ↦ q4y p.1 p.2) := q9j 5 (by omega) q4y fun Φ j ↦ by
 rw [qcy]; cases Φ.clauses[j]? <;> [rfl; exact (q6g _).symm]
abbrev q20 (M : ℕ) : Type := (Fin M ⊕ ℕ) × Bool
abbrev q2c (M : ℕ) : Type := q20 M × q20 M × q20 M
def qw {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : q20 M) : Bool :=
 (match l.1 with | .inl i => w i | .inr a => aux a) == l.2
@[simp] lemma qiu {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
   (i : Fin M) (p : Bool) : qw w aux (.inl i, p) = (w i == p) := rfl
@[simp] lemma qit {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
   (a : ℕ) (p : Bool) : qw w aux (.inr a, p) = (aux a == p) := rfl
def q13 {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
   (ls : List (q20 M)) : Bool := ls.any (qw w aux)
def q18 {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (c : q2c M) : Bool :=
 qw w aux c.1 || qw w aux c.2.1 || qw w aux c.2.2
def q2f {M : ℕ} (k : ℕ) (l : q20 M) : Prop :=
 match l.1 with | .inl _ => True | .inr a => a < k
@[simp] lemma ql1 {M : ℕ} (k : ℕ) (i : Fin M) (p : Bool) :
   q2f (M := M) k (.inl i, p) ↔ True := Iff.rfl
@[simp] lemma qky {M : ℕ} (k a : ℕ) (p : Bool) :
   q2f (M := M) k (.inr a, p) ↔ a < k := Iff.rfl
def q31 {M : ℕ} (k : ℕ) (c : q2c M) : Prop :=
 q2f k c.1 ∧ q2f k c.2.1 ∧ q2f k c.2.2
@[simp] lemma qjs {M : ℕ} {k : ℕ} {c : q2c M} :
   q31 k c ↔ q2f k c.1 ∧ q2f k c.2.1 ∧ q2f k c.2.2 := Iff.rfl
lemma q4u {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {l : q20 M}
   (hl : q2f k₁ l) : q2f k₂ l := by
 rcases l with ⟨i | a, p⟩ <;> [trivial; exact lt_of_lt_of_le (show a < k₁ from hl) h]
lemma qal {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {c : q2c M}
   (hc : q31 k₁ c) : q31 k₂ c :=
 ⟨q4u h hc.1, q4u h hc.2.1, q4u h hc.2.2⟩
lemma q2i {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
   (h : ∀ j < k, a₁ j = a₂ j) {l : q20 M} (hl : q2f k l) :
   qw w a₁ l = qw w a₂ l := by
 rcases l with ⟨i | a, p⟩ <;> [rfl; simp [qw, h a hl]]
lemma q5z {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
   (h : ∀ j < k, a₁ j = a₂ j) {c : q2c M} (hc : q31 k c) :
   q18 w a₁ c = q18 w a₂ c := by
 simp only [q18, q2i h hc.1, q2i h hc.2.1,
   q2i h hc.2.2]
lemma q5f {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
   (h : ∀ j < k, a₁ j = a₂ j) {ls : List (q20 M)} (hls : ∀ l ∈ ls, q2f k l) :
   q13 w a₁ ls = q13 w a₂ ls := by
 induction ls with
 | nil => rfl
 | cons l ls ih =>
   simp only [q13, List.any_cons, q2i h (hls l (List.mem_cons_self ..))]
   exact congrArg _ (ih fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'))
def q27 {M : ℕ} (ls : List (q20 M)) (nxt : ℕ) : List (q2c M) × ℕ :=
 match ls with
 | [] => ([((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
           ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))], nxt + 1)
 | [l] => ([(l, l, l)], nxt)
 | [l₁, l₂] => ([(l₁, l₂, l₂)], nxt)
 | [l₁, l₂, l₃] => ([(l₁, l₂, l₃)], nxt)
 | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
   let res := q27 ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1)
   ((l₁, l₂, (.inr nxt, true)) :: res.1, res.2)
termination_by ls.length
lemma q8c {M : ℕ} {ls : List (q20 M)} {c₀ : q2c M} {nxt : ℕ}
   (hc₀ : q31 nxt c₀) (hev : ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
     q18 w aux c₀ = q13 w aux ls) :
   nxt ≤ nxt ∧ (∀ c ∈ [c₀], q31 nxt c) ∧
   ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
     (∃ aux', (∀ j < nxt, aux' j = aux j) ∧ ∀ c ∈ [c₀], q18 w aux' c = true) ↔
       q13 w aux ls = true :=
 ⟨le_rfl, fun _ hc ↦ by rcases List.mem_singleton.mp hc with rfl; exact hc₀,
   fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ by
       have h := hall c₀ (List.mem_cons_self ..); rwa [q5z hpre hc₀, hev] at h,
     fun h ↦ ⟨aux, fun _ _ ↦ rfl, fun _ hc ↦ by
       rcases List.mem_singleton.mp hc with rfl; rwa [hev]⟩⟩⟩
lemma q99 {M : ℕ} :
   ∀ (ls : List (q20 M)) (nxt : ℕ), (∀ l ∈ ls, q2f nxt l) →
     nxt ≤ (q27 ls nxt).2 ∧
     (∀ c ∈ (q27 ls nxt).1, q31 (q27 ls nxt).2 c) ∧
     ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
       (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
         ∀ c ∈ (q27 ls nxt).1, q18 w aux' c = true) ↔
       q13 w aux ls = true
 | [], nxt, _ => by
   rw [q27]; dsimp only; have hs := Nat.lt_succ_self nxt
   refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ ⟨hs, hs, hs⟩)
     (fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hs, hs, hs⟩),
     fun w aux ↦ ⟨fun ⟨aux', _, h⟩ ↦ ?_, fun h ↦ by simp [q13] at h⟩⟩
   have h1 := h _ (List.mem_cons_self ..)
   have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
   simp only [q18, qw, Bool.or_self, beq_iff_eq] at h1 h2
   exact Bool.noConfusion (h1.symm.trans h2)
 | [l], nxt, hl => by
   rw [q27]; have h := hl l (by simp)
   exact q8c ⟨h, h, h⟩ fun _ _ ↦ by simp [q18, q13]
 | [l₁, l₂], nxt, hl => by
   rw [q27]
   exact q8c ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₂ (by simp)⟩ fun _ _ ↦ by
     simp [q18, q13]
 | [l₁, l₂, l₃], nxt, hl => by
   rw [q27]
   exact q8c ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₃ (by simp)⟩ fun _ _ ↦ by
     simp [q18, q13, Bool.or_assoc]
 | l₁ :: l₂ :: l₃ :: l₄ :: rest, nxt, hl => by
   have hlt : ∀ l ∈ (.inr nxt, false) :: l₃ :: l₄ :: rest, q2f (nxt + 1) l := fun l h ↦
     (List.mem_cons.mp h).elim (· ▸ Nat.lt_succ_self nxt) fun hm ↦
       q4u (Nat.le_succ nxt) (hl l (by simp [hm]))
   have ⟨hle, hbound, hiff⟩ :=
     q99 ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1) hlt
   have h1 := hl l₁ (by simp); have h2 := hl l₂ (by simp)
   have hfirst : q31 (nxt + 1) (l₁, l₂, (.inr nxt, true)) :=
     ⟨q4u (Nat.le_succ nxt) h1, q4u (Nat.le_succ nxt) h2, Nat.lt_succ_self nxt⟩
   have htl_lt : ∀ l ∈ l₃ :: l₄ :: rest, q2f nxt l := fun l hm ↦ hl l (by simp [hm])
   rw [q27]; dsimp only
   refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ qal hle hfirst)
     (hbound c), fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ ?_, fun hev ↦ ?_⟩⟩
   · have hhd := hall _ (List.mem_cons_self ..)
     have htl := (hiff w aux').mp ⟨aux', fun _ _ ↦ rfl,
       fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)⟩
     rw [q13, List.any_cons] at htl
     rw [q13, List.any_cons, List.any_cons,
       q2i (fun j hj ↦ (hpre j hj).symm) h1,
       q2i (fun j hj ↦ (hpre j hj).symm) h2, ← q13,
       ← q5f (w := w) hpre htl_lt]
     change (qw w aux' l₁ || qw w aux' l₂ || (aux' nxt == true)) = true
       at hhd
     change ((aux' nxt == false) || q13 w aux' (l₃ :: l₄ :: rest)) = true at htl
     cases hax : aux' nxt
     · rw [hax] at hhd
       cases h1' : qw w aux' l₁
       · cases h2' : qw w aux' l₂
         · rw [h1', h2'] at hhd; exact absurd hhd (by decide)
         · simp
       · simp
     · rw [hax] at htl
       have htl' : q13 w aux' (l₃ :: l₄ :: rest) = true := htl
       rw [htl', Bool.or_true, Bool.or_true]
   · let y : Bool := !(qw w aux l₁ || qw w aux l₂)
     let aux1 : ℕ → Bool := Function.update aux nxt y
     have h1pre : ∀ j < nxt, aux1 j = aux j := fun j hj ↦
       Function.update_of_ne (Nat.ne_of_lt hj) _ _
     have hsub_ev : q13 w aux1 ((.inr nxt, false) :: l₃ :: l₄ :: rest) = true := by
       rw [q13, List.any_cons, ← q13,
         q5f (w := w) h1pre htl_lt]
       change ((aux1 nxt == false) || q13 w aux (l₃ :: l₄ :: rest)) = true
       rw [show aux1 nxt = y from Function.update_self nxt y aux]
       rw [q13, List.any_cons, List.any_cons, ← q13] at hev; dsimp only [y]
       cases h1v : qw w aux l₁
       · cases h2v : qw w aux l₂
         · rw [h1v, h2v] at hev; exact hev
         · rfl
       · cases qw w aux l₂ <;> rfl
     obtain ⟨aux', hpre', hall'⟩ := (hiff w aux1).mpr hsub_ev
     refine ⟨aux', fun j hj ↦ (hpre' j (by omega)).trans (h1pre j hj), fun c hc ↦ ?_⟩
     rcases List.mem_cons.mp hc with rfl | hc
     · rw [q5z hpre' hfirst, q18,
         q2i h1pre h1, q2i h1pre h2]
       change (_ || _ || (aux1 nxt == true)) = true
       rw [show aux1 nxt = y from Function.update_self nxt y aux]; dsimp only [y]
       cases qw w aux l₁ <;> cases qw w aux l₂ <;> rfl
     · exact hall' c hc
termination_by ls => ls.length
def q58 {M : ℕ} : List (List (q20 M)) → ℕ → List (q2c M) × ℕ
 | [], nxt => ([], nxt)
 | cl :: cls, nxt =>
   let r1 := q27 cl nxt; let r2 := q58 cls r1.2; (r1.1 ++ r2.1, r2.2)
lemma qdo {M : ℕ} (cls : List (List (q20 M))) :
   ∀ nxt, (∀ cl ∈ cls, ∀ l ∈ cl, q2f nxt l) →
     nxt ≤ (q58 cls nxt).2 ∧
     (∀ c ∈ (q58 cls nxt).1, q31 (q58 cls nxt).2 c) ∧
     ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
       (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
         ∀ c ∈ (q58 cls nxt).1, q18 w aux' c = true) ↔
       ∀ cl ∈ cls, q13 w aux cl = true := by
 induction cls with
 | nil =>
   exact fun _ _ ↦ ⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim, fun _ aux ↦
     ⟨fun _ _ h ↦ (List.not_mem_nil h).elim,
      fun _ ↦ ⟨aux, fun _ _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩⟩⟩
 | cons cl cls ih =>
   intro nxt hlt
   have ⟨hle1, hb1, hiff1⟩ := q99 cl nxt (hlt cl (List.mem_cons_self ..))
   have ⟨hle2, hb2, hiff2⟩ := ih (q27 cl nxt).2 fun c hc l hl ↦
     q4u hle1 (hlt c (List.mem_cons_of_mem _ hc) l hl)
   refine ⟨le_trans hle1 hle2, fun c hc ↦ (List.mem_append.mp hc).elim
     (fun h ↦ qal hle2 (hb1 c h)) (hb2 c), fun w aux ↦ ⟨?_, ?_⟩⟩
   · rintro ⟨aux', hpre, hall⟩ c hc
     rcases List.mem_cons.mp hc with rfl | hc
     · exact (hiff1 w aux).mp ⟨aux', hpre, fun g hg ↦ hall g (List.mem_append_left _ hg)⟩
     · have hsub := (hiff2 w aux').mp
         ⟨aux', fun _ _ ↦ rfl, fun g hg ↦ hall g (List.mem_append_right _ hg)⟩ c hc
       rwa [q5f hpre (hlt c (List.mem_cons_of_mem _ hc))] at hsub
   · intro hall
     obtain ⟨aux1, hpre1, hall1⟩ := (hiff1 w aux).mpr (hall cl (List.mem_cons_self ..))
     obtain ⟨aux2, hpre2, hall2⟩ := (hiff2 w aux1).mpr fun c hc ↦ by
       rw [q5f hpre1 (hlt c (List.mem_cons_of_mem _ hc))]
       exact hall c (List.mem_cons_of_mem _ hc)
     refine ⟨aux2, fun j hj ↦ (hpre2 j (lt_of_lt_of_le hj hle1)).trans (hpre1 j hj), fun c hc ↦ ?_⟩
     rcases List.mem_append.mp hc with hc | hc
     · rw [q5z hpre2 (hb1 c hc)]; exact hall1 c hc
     · exact hall2 c hc
def q5a : (M : ℕ) → List (Fin M → Bool)
 | 0 => [Fin.elim0]
 | M + 1 => (q5a M).flatMap fun f ↦ [Fin.cons false f, Fin.cons true f]
lemma q9p : ∀ {M : ℕ} (w : Fin M → Bool), w ∈ q5a M
 | 0, w => by simp [q5a, show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
 | M + 1, w => by
   rw [q5a, List.mem_flatMap]
   refine ⟨w ∘ Fin.succ, q9p (w ∘ Fin.succ), ?_⟩
   have hw : Fin.cons (w 0) (w ∘ Fin.succ) = w := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
   cases h0 : w 0 <;> rw [h0] at hw
   · exact List.mem_cons.mpr (Or.inl hw.symm)
   · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hw.symm)
def qd {M : ℕ} (R : (Fin M → Bool) → Bool) : List (q2c M) × ℕ :=
 q58 ((q5a M).filterMap fun a ↦
   if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))) 0
theorem q4c {M : ℕ} (R : (Fin M → Bool) → Bool) :
   (∀ c ∈ (qd R).1, q31 (qd R).2 c) ∧
   ∀ w : Fin M → Bool, R w = true ↔
     ∃ aux : ℕ → Bool, ∀ c ∈ (qd R).1, q18 w aux c = true := by
 let raw : List (List (q20 M)) := (q5a M).filterMap fun a ↦
   if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))
 have hdef : qd R = q58 raw 0 := rfl
 have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, q2f 0 l := fun cl hcl l hl ↦ by
   rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha
   have hcl' := Option.some.inj ha; subst hcl'
   rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; trivial
 have ⟨_, hb, hiff⟩ := qdo raw 0 hlt
 rw [hdef]; refine ⟨hb, fun w ↦ ?_⟩
 have h0 := hiff w (fun _ ↦ false)
 rw [show (∃ aux, ∀ c ∈ (q58 raw 0).1, q18 w aux c = true) ↔
     ∀ cl ∈ raw, q13 w (fun _ ↦ false) cl = true from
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
     List.mem_filterMap.mpr ⟨w, q9p w, by simp [Bool.eq_false_iff.mpr hRw]⟩
   rcases List.any_eq_true.mp (hall _ hmem) with ⟨l, hl, hlt'⟩
   rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
   change (w i == !(w i)) = true at hlt'; cases hwi : w i <;> simp [hwi] at hlt'
def q1c {M N : ℕ} (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
   (auxBase k : ℕ) (hk : auxBase + k ≤ N) (l : q20 M) (hl : q2f k l) :
   q6x N :=
 match l with
 | (.inl i, p) => (⟨wires i, hw i⟩, p)
 | (.inr a, p) => (⟨auxBase + a, by have : a < k := hl; omega⟩, p)
def q67 {M N : ℕ} (cs : List (q2c M)) (k : ℕ)
   (hcs : ∀ c ∈ cs, q31 k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
   (auxBase : ℕ) (hk : auxBase + k ≤ N) : List (q2o N) :=
 cs.pmap (fun c hc ↦ (q1c wires hw auxBase k hk c.1 hc.1,
   q1c wires hw auxBase k hk c.2.1 hc.2.1,
   q1c wires hw auxBase k hk c.2.2 hc.2.2)) hcs
def q3n {M : ℕ} (wires : Fin M → ℕ) (auxBase : ℕ) (l : q20 M) : List Bool :=
 qa (match l.1 with | .inl i => wires i | .inr a => auxBase + a) ++
   qa (cond l.2 1 0)
def q11 {M : ℕ} (cs : List (q2c M)) (wires : Fin M → ℕ) (auxBase : ℕ) :
   List Bool :=
 cs.flatMap fun c ↦ q3n wires auxBase c.1 ++
   q3n wires auxBase c.2.1 ++ q3n wires auxBase c.2.2
lemma qao {M N : ℕ} (cs : List (q2c M)) (k : ℕ)
   (hcs : ∀ c ∈ cs, q31 k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
   (auxBase : ℕ) (hk : auxBase + k ≤ N) :
   ((q67 cs k hcs wires hw auxBase hk).flatMap fun c ↦
     qa c.1.1.1 ++ qa (cond c.1.2 1 0) ++
     qa c.2.1.1.1 ++ qa (cond c.2.1.2 1 0) ++
     qa c.2.2.1.1 ++ qa (cond c.2.2.2 1 0)) =
     q11 cs wires auxBase := by
 induction cs with
 | nil => rfl
 | cons c cs ih =>
   have hc := hcs c (List.mem_cons_self ..)
   have hcs' : ∀ c' ∈ cs, q31 k c' := fun c' m ↦ hcs c' (List.mem_cons_of_mem _ m)
   have hlit : ∀ (l : q20 M) (hl : q2f k l),
       qa (q1c wires hw auxBase k hk l hl).1.1 ++
         qa (cond (q1c wires hw auxBase k hk l hl).2 1 0) =
         q3n wires auxBase l := by rintro ⟨_ | _, _⟩ _ <;> rfl
   change _ ++ ((q67 cs k hcs' wires hw auxBase hk).flatMap _) =
     (q3n wires auxBase c.1 ++ q3n wires auxBase c.2.1 ++
       q3n wires auxBase c.2.2) ++ q11 cs wires auxBase
   rw [ih hcs']
   simp only [List.append_assoc, ← hlit c.1 hc.1, ← hlit c.2.1 hc.2.1, ← hlit c.2.2 hc.2.2]
lemma q8s {M N : ℕ} (R : (Fin M → Bool) → Bool)
   (wires : Fin M → ℕ) (hw : ∀ i, wires i < N) (auxBase : ℕ)
   (hk : auxBase + (qd R).2 ≤ N) (τ : Fin N → Bool) :
   (∀ c ∈ q67 (qd R).1 (qd R).2
       (q4c R).1 wires hw auxBase hk, c.q8k τ) →
     R (fun i ↦ τ ⟨wires i, hw i⟩) = true := fun hsat ↦ by
 refine ((q4c R).2 _).mpr ⟨fun a ↦
   if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false, fun c hc ↦ ?_⟩
 have hlit : ∀ (l : q20 M) (hl : q2f (qd R).2 l),
     τ (q1c wires hw auxBase (qd R).2 hk l hl).1 =
       (q1c wires hw auxBase (qd R).2 hk l hl).2 →
     qw (fun i ↦ τ ⟨wires i, hw i⟩)
       (fun a ↦ if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false) l = true := by
   rintro ⟨i | a, p⟩ hl heq
   · simpa [q1c, qw] using heq
   · have haN : auxBase + a < N := by have : a < (qd R).2 := hl; omega
     simpa [q1c, qw, haN] using heq
 dsimp only [q18]
 rcases q2o.qbv.mp (hsat _ (List.mem_pmap.mpr ⟨c, hc, rfl⟩)) with
   h1 | h2 | h3 <;> [simp [hlit c.1 _ h1]; simp [hlit c.2.1 _ h2]; simp [hlit c.2.2 _ h3]]
abbrev q3x (N₀ : ℕ) : Type := Σ M : ℕ, ((Fin M → Bool) → Bool) × (Fin M → Fin N₀)
lemma q9b {N₀ B s len k : ℕ} (hk : k ≤ B) (hs : s < len) :
   N₀ + s * B + k ≤ N₀ + len * B := by
 have := le_trans (Nat.add_le_add_left hk (s * B))
   ((Nat.succ_mul s B).symm ▸ Nat.mul_le_mul_right B hs)
 omega
lemma q5b {α : Type*} {gs : List α} {p : α × ℕ}
   (hm : p ∈ gs.zipIdx) : p.1 ∈ gs ∧ p.2 < gs.length := by
 have hget : gs[p.2]? = some p.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hm
 have hlt : p.2 < gs.length := by
   by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
 exact ⟨List.mem_of_getElem? hget, hlt⟩
def qds {N₀ : ℕ} (B len : ℕ) (g : q3x N₀) (s : ℕ)
   (hb : (qd g.2.1).2 ≤ B) (hs : s < len) : List (q2o (N₀ + len * B)) :=
 q67 (qd g.2.1).1 (qd g.2.1).2
   (q4c g.2.1).1 (fun i ↦ (g.2.2 i).1)
   (fun i ↦ lt_of_lt_of_le (g.2.2 i).2 (Nat.le_add_right _ _)) (N₀ + s * B) (q9b hb hs)
def q59 {N₀ : ℕ} (B : ℕ) (gs : List (q3x N₀))
   (hB : ∀ g ∈ gs, (qd g.2.1).2 ≤ B) : q7 :=
 ⟨N₀ + gs.length * B, (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
     qds B gs.length p.1 p.2 (hB p.1 h.1) h.2)
   (fun _ hm ↦ q5b hm)).flatten⟩
theorem qb9 {N₀ : ℕ} (B : ℕ) (gs : List (q3x N₀))
   (hB : ∀ g ∈ gs, (qd g.2.1).2 ≤ B) :
   qi (q59 B gs hB) = qa (N₀ + gs.length * B) ++
     (gs.zipIdx.flatMap fun p ↦
       q11 (qd p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)) := by
 rw [q9w]; dsimp only [q59]; congr 1
 have haux : ∀ (L : List (q3x N₀ × ℕ)) (hL : ∀ p ∈ L, p.1 ∈ gs ∧ p.2 < gs.length),
     ((L.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
       qds B gs.length p.1 p.2 (hB p.1 h.1) h.2) hL).flatten.flatMap fun c ↦
       qa c.1.1.1 ++ qa (cond c.1.2 1 0) ++
       qa c.2.1.1.1 ++ qa (cond c.2.1.2 1 0) ++
       qa c.2.2.1.1 ++ qa (cond c.2.2.2 1 0)) =
     L.flatMap fun p ↦
       q11 (qd p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B) := by
   intro L; induction L with
   | nil => intro _; rfl
   | cons p ps ih =>
     intro hL; simp only [List.pmap, List.flatten_cons, List.flatMap_append, List.flatMap_cons]
     rw [qds, qao, ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))]
 exact haux gs.zipIdx (fun _ hm ↦ q5b hm)
theorem q8e {N₀ : ℕ} (B : ℕ)
   (gs : List (q3x N₀)) (hB : ∀ g ∈ gs, (qd g.2.1).2 ≤ B) :
   (q59 B gs hB).IsSatisfiable ↔
     ∃ base : Fin N₀ → Bool, ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true := by
 rw [q7.qd0]; dsimp only [q59]; constructor
 · rintro ⟨τ, hτ⟩
   refine ⟨fun u ↦ τ ⟨u.1, lt_of_lt_of_le u.2 (Nat.le_add_right _ _)⟩, fun g hg ↦ ?_⟩
   obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg
   have hzip : (gs[s], s) ∈ gs.zipIdx :=
     List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
   exact q8s (gs[s]).2.1 (fun i ↦ ((gs[s]).2.2 i).1)
     (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _)) (N₀ + s * B)
     (q9b (hB gs[s] (List.getElem_mem hs)) hs) τ
     fun c hc ↦ hτ c (List.mem_flatten.mpr ⟨_, List.mem_pmap.mpr ⟨(gs[s], s), hzip, rfl⟩, hc⟩)
 · rintro ⟨base, hbase⟩; classical
   let chs (s : ℕ) (hs : s < gs.length) :=
     ((q4c (gs[s]).2.1).2 (base ∘ (gs[s]).2.2)).mp
       (hbase gs[s] (List.getElem_mem hs))
   let slotAux (s : ℕ) : ℕ → Bool := if hs : s < gs.length then Classical.choose (chs s hs)
     else fun _ ↦ false
   let τ : Fin (N₀ + gs.length * B) → Bool := fun v ↦
     if hv : v.1 < N₀ then base ⟨v.1, hv⟩ else slotAux ((v.1 - N₀) / B) ((v.1 - N₀) % B)
   refine ⟨τ, fun c hc ↦ ?_⟩
   rcases List.mem_flatten.mp hc with ⟨sub, hsub, hc⟩
   rcases List.mem_pmap.mp hsub with ⟨⟨g, s⟩, hzip, rfl⟩
   have hs : s < gs.length := (q5b hzip).2
   have hget : gs[s]? = some g := by simpa using List.mem_zipIdx_iff_getElem?.mp hzip
   have hgs := Option.some.inj ((List.getElem?_eq_getElem hs).symm.trans hget); subst hgs
   rcases List.mem_pmap.mp hc with ⟨gc, hgc, rfl⟩
   have hspec := Classical.choose_spec (chs s hs) gc hgc
   have hbnd := (q4c (gs[s]).2.1).1 gc hgc
   have hB_s := hB gs[s] (List.getElem_mem hs)
   rw [show Classical.choose (chs s hs) = slotAux s by simp [slotAux, hs]] at hspec
   let litInst := q1c (fun i ↦ ((gs[s]).2.2 i).1)
     (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _))
     (N₀ + s * B) (qd (gs[s]).2.1).2 (q9b hB_s hs)
   have hlit : ∀ (l : q20 (gs[s]).1) (hl : q2f (qd (gs[s]).2.1).2 l),
       qw (base ∘ (gs[s]).2.2) (slotAux s) l = true →
       τ (litInst l hl).1 = (litInst l hl).2 := by
     rintro ⟨i | a, p⟩ hl hev
     · dsimp only [litInst, q1c, τ]
       simp only [((gs[s]).2.2 i).2, ↓reduceDIte, Fin.eta]; simpa [qw] using hev
     · have haB : a < B := lt_of_lt_of_le hl hB_s
       have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le a) haB
       dsimp only [litInst, q1c, τ]
       simp only [show ¬ (N₀ + s * B + a < N₀) by omega, ↓reduceDIte,
         show N₀ + s * B + a - N₀ = s * B + a by omega,
         show (s * B + a) / B = s by
           rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt haB, Nat.add_zero],
         show (s * B + a) % B = a by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt haB]]
       simpa [qw] using hev
   rw [q2o.qbv]
   dsimp only [q18] at hspec; simp only [Bool.or_eq_true] at hspec
   exact hspec.elim (fun h12 ↦ h12.elim (Or.inl ∘ hlit gc.1 hbnd.1)
     (Or.inr ∘ Or.inl ∘ hlit gc.2.1 hbnd.2.1)) (Or.inr ∘ Or.inr ∘ hlit gc.2.2 hbnd.2.2)
lemma q78 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
   {M : ℕ} (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
   (hw : ∀ i, q1 ea q3 (wires i))
   (ha : q1 ea q3 auxBase) (l : q20 M) :
   q1 ea (id : List Bool → List Bool)
     (fun x ↦ q3n (fun i ↦ wires i x) (auxBase x) l) := by
 have hv : q1 ea q3
     (fun x ↦ match l.1 with | .inl i => wires i x | .inr a => auxBase x + a) := by
   rcases l with ⟨i | a, _⟩ <;> [exact hw i; exact qff ha (q4k a)]
 exact qaz (hv.comp q4n)
   (q4k (qa (cond l.2 1 0)))
theorem q80 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
   {M : ℕ} (cs : List (q2c M)) (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
   (hw : ∀ i, q1 ea q3 (wires i))
   (ha : q1 ea q3 auxBase) :
   q1 ea (id : List Bool → List Bool)
     (fun x ↦ q11 cs (fun i ↦ wires i x) (auxBase x)) := by
 let pl := q78 wires auxBase hw ha
 induction cs with
 | nil => exact q4k []
 | cons c cs ih =>
   exact (qaz (qaz (qaz (pl c.1) (pl c.2.1)) (pl c.2.2)) ih).of_eq fun _ ↦ by
     simp [q11, List.append_assoc]
end Computability
end
end PLM46
section PLM48
section
namespace Computability
open Turing StateTransition
inductive q3i (K PC σ Sym : Type) where
 | push (k : K) (f : σ → Sym) (next : PC)
 | peek (k : K) (f : σ → Option Sym → σ) (next : PC)
 | pop (k : K) (f : σ → Option Sym → σ) (next : PC)
 | load (a : σ → σ) (next : PC)
 | branch (c : σ → Bool) (nextT nextF : PC)
 | goto (l : σ → PC)
 | halt
abbrev q2v (K PC σ Sym : Type) : Type := Option PC × σ × (K → List Sym)
def q1q {K PC σ Sym : Type} (qb : PC → q3i K PC σ Sym) :
   Option PC → σ → Option Sym → Option PC × σ
 | none, v, _ => (none, v)
 | some pc, v, hSym =>
   match qb pc with
   | .push _ _ next => (some next, v)
   | .peek _ f next => (some next, f v hSym)
   | .pop _ f next => (some next, f v hSym)
   | .load a next => (some next, a v)
   | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
   | .goto l => (some (l v), v)
   | .halt => (none, v)
lemma qa9 {K PC σ Sym : Type} (qb : PC → q3i K PC σ Sym)
   (opc : Option PC) (v : σ) (hSym : Option Sym) :
   q1q qb opc v hSym =
     match opc with
     | none => (none, v)
     | some pc =>
       match qb pc with
       | .push _ _ next => (some next, v)
       | .peek _ f next => (some next, f v hSym)
       | .pop _ f next => (some next, f v hSym)
       | .load a next => (some next, a v)
       | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
       | .goto l => (some (l v), v)
       | .halt => (none, v) := by cases opc <;> rfl
def q1x {K PC σ Sym : Type} [DecidableEq K] (qb : PC → q3i K PC σ Sym)
   (k : K) : Option PC → σ → List Sym → List Sym
 | none, _, L => L
 | some pc, v, L =>
   match qb pc with
   | .push k' f _ => if k' = k then f v :: L else L
   | .pop k' _ _ => if k' = k then L.tail else L
   | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L
lemma qdy {K PC σ Sym : Type} [DecidableEq K] (qb : PC → q3i K PC σ Sym)
   (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
   q1x qb k opc v L =
     match opc with
     | none => L
     | some pc =>
       match qb pc with
       | .push k' f _ => if k' = k then f v :: L else L
       | .pop k' _ _ => if k' = k then L.tail else L
       | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L := by cases opc <;> rfl
def q48 {K PC σ Sym : Type} (qb : PC → q3i K PC σ Sym)
   (opc : Option PC) (S : K → List Sym) : Option Sym :=
 match opc with
 | none => none
 | some pc =>
   match qb pc with
   | .peek k _ _ | .pop k _ _ => (S k).head?
   | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none
lemma qa7 {K PC σ Sym : Type} (qb : PC → q3i K PC σ Sym)
   (opc : Option PC) (S : K → List Sym) :
   q48 qb opc S =
     match opc with
     | none => none
     | some pc =>
       match qb pc with
       | .peek k _ _ | .pop k _ _ => (S k).head?
       | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none := rfl
def qs {K PC σ Sym : Type} [DecidableEq K] (qb : PC → q3i K PC σ Sym)
   (cfg : q2v K PC σ Sym) : q2v K PC σ Sym :=
 let ctrl := q1q qb cfg.1 cfg.2.1 (q48 qb cfg.1 cfg.2.2)
 (ctrl.1, ctrl.2, fun k ↦ q1x qb k cfg.1 cfg.2.1 (cfg.2.2 k))
lemma q82 {K PC σ Sym : Type} [DecidableEq K] (qb : PC → q3i K PC σ Sym)
   (cfg : q2v K PC σ Sym) :
   qs qb cfg =
     let ctrl := q1q qb cfg.1 cfg.2.1 (q48 qb cfg.1 cfg.2.2)
     (ctrl.1, ctrl.2, fun k ↦ q1x qb k cfg.1 cfg.2.1 (cfg.2.2 k)) := rfl
@[simp] theorem qf0 {K PC σ Sym : Type} [DecidableEq K]
   (qb : PC → q3i K PC σ Sym) (v : σ) (S : K → List Sym) :
   qs qb (none, v, S) = (none, v, S) := rfl
@[simp] theorem qb5 {K PC σ Sym : Type} [DecidableEq K]
   (qb : PC → q3i K PC σ Sym) (v : σ) (S : K → List Sym) (t : ℕ) :
   (qs qb)^[t] (none, v, S) = (none, v, S) := by
 induction t with
 | zero => rfl
 | succ t ih => rw [Function.iterate_succ_apply, qf0, ih]
theorem qb6 {K PC σ Sym : Type} [DecidableEq K]
   (qb : PC → q3i K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
   (q1x qb k opc v L).length ≤ L.length + 1 := by
 cases opc with
 | none => simp [q1x]
 | some pc =>
   dsimp only [q1x]
   cases hpc : qb pc with
   | push k' f _ => by_cases h : k' = k <;> simp [h]
   | pop k' _ _ =>
     by_cases h : k' = k
     · simp [h]; have := List.length_tail (l := L); omega
     · simp [h]
   | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp
theorem q6e {K PC σ Sym : Type} [DecidableEq K]
   (qb : PC → q3i K PC σ Sym) (cfg : q2v K PC σ Sym) (t : ℕ) (k : K) :
   (((qs qb)^[t] cfg).2.2 k).length ≤ (cfg.2.2 k).length + t := by
 induction t with
 | zero => simp
 | succ t ih =>
   rw [Function.iterate_succ_apply']
   exact (qb6 qb k _ _ _).trans (by omega)
inductive q1j {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Type
 | q1m (q : TM2.Stmt Γ Λ σ) : q1j q
 | push {k f q} : q1j q → q1j (.push k f q)
 | peek {k f q} : q1j q → q1j (.peek k f q)
 | pop {k f q} : q1j q → q1j (.pop k f q)
 | load {a q} : q1j q → q1j (.load a q)
 | q7e {c q₁ q₂} : q1j q₁ → q1j (.branch c q₁ q₂)
 | q7c {c q₁ q₂} : q1j q₂ → q1j (.branch c q₁ q₂)
noncomputable instance qia {K : Type} {Γ : K → Type} {Λ σ : Type}
   (q : TM2.Stmt Γ Λ σ) : Fintype (q1j q) := by
 induction q with
 | push k f q ih =>
   let e : q1j (.push k f q) ≃ Unit ⊕ q1j q :=
     { toFun := fun | .q1m _ => .inl () | .push p => .inr p
       invFun := fun | .inl () => .q1m _ | .inr p => .push p
       left_inv := fun | .q1m _ => rfl | .push _ => rfl
       right_inv := fun | .inl () => rfl | .inr _ => rfl }
   exact Fintype.ofEquiv _ e.symm
 | peek k f q ih =>
   let e : q1j (.peek k f q) ≃ Unit ⊕ q1j q :=
     { toFun := fun | .q1m _ => .inl () | .peek p => .inr p
       invFun := fun | .inl () => .q1m _ | .inr p => .peek p
       left_inv := fun | .q1m _ => rfl | .peek _ => rfl
       right_inv := fun | .inl () => rfl | .inr _ => rfl }
   exact Fintype.ofEquiv _ e.symm
 | pop k f q ih =>
   let e : q1j (.pop k f q) ≃ Unit ⊕ q1j q :=
     { toFun := fun | .q1m _ => .inl () | .pop p => .inr p
       invFun := fun | .inl () => .q1m _ | .inr p => .pop p
       left_inv := fun | .q1m _ => rfl | .pop _ => rfl
       right_inv := fun | .inl () => rfl | .inr _ => rfl }
   exact Fintype.ofEquiv _ e.symm
 | load a q ih =>
   let e : q1j (.load a q) ≃ Unit ⊕ q1j q :=
     { toFun := fun | .q1m _ => .inl () | .load p => .inr p
       invFun := fun | .inl () => .q1m _ | .inr p => .load p
       left_inv := fun | .q1m _ => rfl | .load _ => rfl
       right_inv := fun | .inl () => rfl | .inr _ => rfl }
   exact Fintype.ofEquiv _ e.symm
 | branch c q₁ q₂ ih₁ ih₂ =>
   let e : q1j (.branch c q₁ q₂) ≃ Unit ⊕ (q1j q₁ ⊕ q1j q₂) :=
     { toFun := fun
         | .q1m _ => .inl ()
         | .q7e p => .inr (.inl p)
         | .q7c p => .inr (.inr p)
       invFun := fun
         | .inl () => .q1m _
         | .inr (.inl p) => .q7e p
         | .inr (.inr p) => .q7c p
       left_inv := fun | .q1m _ => rfl | .q7e _ => rfl | .q7c _ => rfl
       right_inv := fun | .inl () => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
   exact Fintype.ofEquiv _ e.symm
 | goto l =>
   let e : q1j (.goto (Γ := Γ) l) ≃ Unit :=
     { toFun := fun _ ↦ ()
       invFun := fun _ ↦ .q1m _
       left_inv := fun | .q1m _ => rfl
       right_inv := fun () ↦ rfl }
   exact Fintype.ofEquiv _ e.symm
 | halt =>
   let e : q1j (TM2.Stmt.halt (Γ := Γ) (Λ := Λ) (σ := σ)) ≃ Unit :=
     { toFun := fun _ ↦ ()
       invFun := fun _ ↦ .q1m _
       left_inv := fun | .q1m _ => rfl
       right_inv := fun () ↦ rfl }
   exact Fintype.ofEquiv _ e.symm
def q2a {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
 | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => q2a q + 1
 | .branch _ q₁ q₂ => max (q2a q₁) (q2a q₂) + 1
 | .goto _ | .halt => 1
lemma qdp {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
   1 ≤ q2a q := by cases q <;> simp [q2a]
def q1s {K Λ σ Sym PC : Type} (entry : Λ → PC) :
   (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) → (q1j q → PC) → q1j q → q3i K PC σ Sym
 | .push k f q, emb, .q1m _ => .push k f (emb (.push (.q1m q)))
 | .push _ _ q, emb, .push p => q1s entry q (emb ∘ .push) p
 | .peek k f q, emb, .q1m _ => .peek k f (emb (.peek (.q1m q)))
 | .peek _ _ q, emb, .peek p => q1s entry q (emb ∘ .peek) p
 | .pop k f q, emb, .q1m _ => .pop k f (emb (.pop (.q1m q)))
 | .pop _ _ q, emb, .pop p => q1s entry q (emb ∘ .pop) p
 | .load a q, emb, .q1m _ => .load a (emb (.load (.q1m q)))
 | .load _ q, emb, .load p => q1s entry q (emb ∘ .load) p
 | .branch c q₁ q₂, emb, .q1m _ =>
     .branch c (emb (.q7e (.q1m q₁))) (emb (.q7c (.q1m q₂)))
 | .branch _ q₁ _, emb, .q7e p => q1s entry q₁ (emb ∘ .q7e) p
 | .branch _ _ q₂, emb, .q7c p => q1s entry q₂ (emb ∘ .q7c) p
 | .goto l, _, .q1m _ => .goto (entry ∘ l)
 | .halt, _, .q1m _ => .halt
lemma qbk {K Λ σ Sym PC : Type} [DecidableEq K]
   (entry : Λ → PC) (qb : PC → q3i K PC σ Sym)
   (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) (emb : q1j q → PC)
   (hprog : ∀ p, qb (emb p) = q1s entry q emb p)
   (v : σ) (S : K → List Sym) :
   ∃ d, 1 ≤ d ∧ d ≤ q2a q ∧
     (qs qb)^[d] (some (emb (.q1m q)), v, S) =
       let res := TM2.stepAux q v S
       (res.l.map entry, res.var, res.stk) := by
 induction q generalizing v S with
 | push k f q ih =>
   have h0 : qs qb (some (emb (.q1m (.push k f q))), v, S) =
       (some (emb (.push (.q1m q))), v, Function.update S k (f v :: S k)) := by
     simp only [qs, q1q, hprog (.q1m _), q1s]
     congr 1; congr 1; funext k'
     simp only [q1x, hprog (.q1m _), q1s]
     by_cases hk : k = k'
     · subst hk; simp
     · simp [hk, Ne.symm hk]
   rcases ih (emb ∘ .push) (fun p ↦ hprog (.push p)) v (Function.update S k (f v :: S k))
     with ⟨d, hd1, hdd, hrun⟩
   refine ⟨d + 1, by omega, by simp [q2a]; omega, ?_⟩
   rw [Function.iterate_succ_apply, h0]; exact hrun
 | peek k f q ih =>
   have h0 : qs qb (some (emb (.q1m (.peek k f q))), v, S) =
       (some (emb (.peek (.q1m q))), f v (S k).head?, S) := by
     simp [qs, q1q, q48, q1x, hprog (.q1m _), q1s]
   rcases ih (emb ∘ .peek) (fun p ↦ hprog (.peek p)) (f v (S k).head?) S with ⟨d, hd1, hdd, hrun⟩
   refine ⟨d + 1, by omega, by simp [q2a]; omega, ?_⟩
   rw [Function.iterate_succ_apply, h0]; exact hrun
 | pop k f q ih =>
   have h0 : qs qb (some (emb (.q1m (.pop k f q))), v, S) =
       (some (emb (.pop (.q1m q))), f v (S k).head?, Function.update S k (S k).tail) := by
     simp only [qs, q1q, q48, hprog (.q1m _), q1s]
     congr 1; congr 1; funext k'
     simp only [q1x, hprog (.q1m _), q1s]
     by_cases hk : k = k'
     · subst hk; simp
     · simp [hk, Ne.symm hk]
   rcases ih (emb ∘ .pop) (fun p ↦ hprog (.pop p)) (f v (S k).head?)
     (Function.update S k (S k).tail) with ⟨d, hd1, hdd, hrun⟩
   refine ⟨d + 1, by omega, by simp [q2a]; omega, ?_⟩
   rw [Function.iterate_succ_apply, h0]; exact hrun
 | load a q ih =>
   have h0 : qs qb (some (emb (.q1m (.load a q))), v, S) =
       (some (emb (.load (.q1m q))), a v, S) := by
     simp [qs, q1q, q1x, hprog (.q1m _), q1s]
   rcases ih (emb ∘ .load) (fun p ↦ hprog (.load p)) (a v) S with ⟨d, hd1, hdd, hrun⟩
   refine ⟨d + 1, by omega, by simp [q2a]; omega, ?_⟩
   rw [Function.iterate_succ_apply, h0]; exact hrun
 | branch c q₁ q₂ ih₁ ih₂ =>
   cases hcv : c v
   · have h0 : qs qb (some (emb (.q1m (.branch c q₁ q₂))), v, S) =
         (some (emb (.q7c (.q1m q₂))), v, S) := by
       simp [qs, q1q, q1x, hprog (.q1m _), q1s, hcv]
     rcases ih₂ (emb ∘ .q7c) (fun p ↦ hprog (.q7c p)) v S with ⟨d, hd1, hdd, hrun⟩
     refine ⟨d + 1, by omega, by simp [q2a]; omega, ?_⟩
     rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
   · have h0 : qs qb (some (emb (.q1m (.branch c q₁ q₂))), v, S) =
         (some (emb (.q7e (.q1m q₁))), v, S) := by
       simp [qs, q1q, q1x, hprog (.q1m _), q1s, hcv]
     rcases ih₁ (emb ∘ .q7e) (fun p ↦ hprog (.q7e p)) v S with ⟨d, hd1, hdd, hrun⟩
     refine ⟨d + 1, by omega, by simp [q2a]; omega, ?_⟩
     rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
 | goto l =>
   refine ⟨1, le_rfl, le_rfl, ?_⟩
   simp [qs, q1q, q1x, hprog (.q1m _), q1s, TM2.stepAux]
 | halt =>
   refine ⟨1, le_rfl, le_rfl, ?_⟩
   simp [qs, q1q, q1x, hprog (.q1m _), q1s, TM2.stepAux]
section UniformNormalization
def q1w {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
 | .push _ _ q => q1w q + 1
 | .peek _ _ q | .pop _ _ q | .load _ q => q1w q
 | .branch _ q₁ q₂ => q1w q₁ + q1w q₂
 | .goto _ | .halt => 0
def q25 {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
   (k : K) : (q : TM2.Stmt Γ Λ σ) → Fin (q1w q) → σ → Option (Γ k)
 | .push k' f q, i, s =>
   Fin.lastCases (motive := fun _ ↦ Option (Γ k))
     (if h : k' = k then some (h ▸ f s) else none) (fun j ↦ q25 k q j s) i
 | .peek _ _ q, i, s | .pop _ _ q, i, s | .load _ q, i, s => q25 k q i s
 | .branch _ q₁ q₂, i, s =>
   Fin.addCases (motive := fun _ ↦ Option (Γ k))
     (fun j ↦ q25 k q₁ j s) (fun j ↦ q25 k q₂ j s) i
 | .goto _, i, _ | .halt, i, _ => Fin.elim0 i
abbrev q5u (tm : FinTM2) : Type :=
 (tm.Γ tm.k₀) ⊕ (Σ l : tm.Λ, Fin (q1w (tm.m l)) × tm.σ)
instance qiv (tm : FinTM2) : Fintype (q5u tm) := by
 let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin; infer_instance
def q7b (tm : FinTM2) (k : tm.K) : q5u tm → Option (tm.Γ k)
 | .inl a => let _ := tm.kDecidableEq; if h : tm.k₀ = k then some (h ▸ a) else none
 | .inr ⟨l, idx, s⟩ => let _ := tm.kDecidableEq; q25 k (tm.m l) idx s
def q1h {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
   {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
   (ev : ∀ k, Fin C → Option (Γ k)) :
   (q : TM2.Stmt Γ Λ σ) → (Fin (q1w q) × σ → Fin C) →
     TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)
 | .push k _ q, mkC =>
   .push (eK k) (fun sv ↦ mkC (Fin.last _, eσ.symm sv))
     (q1h eK eΛ eσ ev q (fun p ↦ mkC (p.1.castSucc, p.2)))
 | .peek k f q, mkC =>
   .peek (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
     (q1h eK eΛ eσ ev q mkC)
 | .pop k f q, mkC =>
   .pop (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
     (q1h eK eΛ eσ ev q mkC)
 | .load a q, mkC =>
   .load (fun sv ↦ eσ (a (eσ.symm sv))) (q1h eK eΛ eσ ev q mkC)
 | .branch c q₁ q₂, mkC =>
   .branch (fun sv ↦ c (eσ.symm sv))
     (q1h eK eΛ eσ ev q₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)))
     (q1h eK eΛ eσ ev q₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)))
 | .goto l, _ => .goto (fun sv ↦ eΛ (l (eσ.symm sv)))
 | .halt, _ => .halt
def q29 {K : Type} {Γ : K → Type} {Λ σ : Type}
   {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
   (ev : ∀ k, Fin C → Option (Γ k))
   (u : TM2.Cfg (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) : TM2.Cfg Γ Λ σ :=
 ⟨u.l.map eΛ.symm, eσ.symm u.var, fun k ↦ (u.stk (eK k)).filterMap (ev k)⟩
end UniformNormalization
lemma qb2 {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
   {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
   (ev : ∀ k, Fin C → Option (Γ k))
   (q : TM2.Stmt Γ Λ σ) (mkC : Fin (q1w q) × σ → Fin C)
   (hmk : ∀ (i : Fin (q1w q)) (s : σ) (k : K),
     ev k (mkC (i, s)) = q25 k q i s)
   (v : Fin nσ) (S : Fin nK → List (Fin C))
   (hS : ∀ k c, c ∈ S (eK k) → (ev k c).isSome) :
   (∀ k c, c ∈ (TM2.stepAux (q1h eK eΛ eσ ev q mkC) v S).stk (eK k) →
     (ev k c).isSome) ∧
   q29 eK eΛ eσ ev (TM2.stepAux (q1h eK eΛ eσ ev q mkC) v S) =
     TM2.stepAux q (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
 induction q generalizing v S with
 | push k f q ih =>
   dsimp only [q1h, TM2.stepAux]
   have hev_last : ev k (mkC (Fin.last _, eσ.symm v)) = some (f (eσ.symm v)) := by
     simpa [q25] using hmk (Fin.last (q1w q)) (eσ.symm v) k
   have hS' : ∀ k' c,
       c ∈ Function.update S (eK k) (mkC (Fin.last _, eσ.symm v) :: S (eK k)) (eK k') →
       (ev k' c).isSome := fun k' c hc ↦ by
     by_cases hk : k' = k
     · subst hk; rw [Function.update_self] at hc
       rcases List.mem_cons.mp hc with rfl | hc <;> [simp [hev_last]; exact hS _ c hc]
     · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
   have hmk' : ∀ (j : Fin (q1w q)) (s : σ) (k' : K),
       ev k' ((fun p : Fin (q1w q) × σ ↦ mkC (p.1.castSucc, p.2)) (j, s)) =
         q25 k' q j s := fun j s k' ↦ by
     simpa [q25] using hmk j.castSucc s k'
   have ⟨hinv, hdec⟩ := ih (fun p ↦ mkC (p.1.castSucc, p.2)) hmk' v _ hS'
   refine ⟨hinv, hdec.trans ?_⟩
   congr 1; funext k'
   by_cases hk : k' = k <;> [ (subst hk; simp [hev_last]); simp [hk, eK.injective.ne hk] ]
 | peek k f q ih =>
   dsimp only [q1h, TM2.stepAux]
   have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
     rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
     have hc : (ev k c).isSome := hS k c (by simp [hSk])
     rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
   have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
   exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply, hhead])⟩
 | pop k f q ih =>
   dsimp only [q1h, TM2.stepAux]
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
   dsimp only [q1h, TM2.stepAux]
   have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (a (eσ.symm v))) S hS
   exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply])⟩
 | branch c q₁ q₂ ih₁ ih₂ =>
   dsimp only [q1h, TM2.stepAux]
   cases hc : c (eσ.symm v)
   · try dsimp only [Bool.cond_false]
     refine ih₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
     simpa [q25] using hmk (Fin.natAdd (q1w q₁) j) s k'
   · try dsimp only [Bool.cond_true]
     refine ih₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
     simpa [q25] using hmk (Fin.castAdd (q1w q₂) j) s k'
 | goto _ | halt => exact ⟨hS, by simp [q1h, TM2.stepAux, q29]⟩
structure qj (tm : FinTM2) where
 nK : ℕ
 nPC : ℕ
 nσ : ℕ
 C : ℕ
 eK : tm.K ≃ Fin nK
 ev : ∀ k : tm.K, Fin C → Option (tm.Γ k)
 q54 : tm.Γ tm.k₀ → Fin C
 qiz : ∀ a, ev tm.k₀ (q54 a) = some a
 qav : Function.Injective q54
 q76 : Fin nPC
 q8z : Fin nσ
 qb : Fin nPC → q3i (Fin nK) (Fin nPC) (Fin nσ) (Fin C)
 maxDepth : ℕ
 qg4 : 0 < maxDepth
 q7x :
   ∀ {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {T : ℕ},
     TM2OutputsInTime tm L (some L') T →
       let initCfg : q2v (Fin nK) (Fin nPC) (Fin nσ) (Fin C) :=
         (some q76, q8z, fun k ↦ if k = eK tm.k₀ then L.map q54 else [])
       let res := (qs qb)^[maxDepth * T] initCfg
       res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head?
lemma qd2 {tm : FinTM2} {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)}
   {T : ℕ} (hout : TM2OutputsInTime tm L (some L') T) :
   let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
   let _ := tm.σFin; let _ := tm.Γk₀Fin
   let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
   let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
   let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
   let eC : q5u tm ≃ Fin (Fintype.card (q5u tm)) := Fintype.equivFin (q5u tm)
   let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
   let nσ := Fintype.card tm.σ; let C := Fintype.card (q5u tm)
   let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ q7b tm k (eC.symm c)
   let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
     fun l ↦ q1h eK eΛ eσ ev (tm.m (eΛ.symm l))
       (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
   let PC := Σ l : Fin nΛ, q1j (mUni l)
   let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
   let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .q1m (mUni l)⟩
   let qb : Fin (Fintype.card PC) → q3i (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
     fun pc ↦
       let node := ePC.symm pc
       q1s entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
   let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ q2a (mUni l))
   let q54 : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
   let initCfg : q2v (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
     (some (entry (eΛ tm.main)), eσ tm.initialState,
       fun k ↦ if k = eK tm.k₀ then L.map q54 else [])
   let res := (qs qb)^[maxDepth * T] initCfg
   res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head? := by
 let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
 let _ := tm.σFin; let _ := tm.Γk₀Fin
 let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
 let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
 let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
 let eC : q5u tm ≃ Fin (Fintype.card (q5u tm)) := Fintype.equivFin (q5u tm)
 let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
 let nσ := Fintype.card tm.σ; let C := Fintype.card (q5u tm)
 let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ q7b tm k (eC.symm c)
 let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
   fun l ↦ q1h eK eΛ eσ ev (tm.m (eΛ.symm l))
     (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
 let PC := Σ l : Fin nΛ, q1j (mUni l)
 let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
 let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .q1m (mUni l)⟩
 let qb : Fin (Fintype.card PC) → q3i (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
   fun pc ↦
     let node := ePC.symm pc
     q1s entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
 let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ q2a (mUni l))
 have hDepth_ge : ∀ l : Fin nΛ, q2a (mUni l) ≤ maxDepth := fun l ↦
   Finset.le_sup (f := fun l' : Fin nΛ ↦ q2a (mUni l')) (Finset.mem_univ l)
 let q54 : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
 have hinSym_ev : ∀ a, ev tm.k₀ (q54 a) = some a := fun a ↦ by simp [ev, q54, q7b]
 have hsim : ∀ (s : ℕ) (ol : Option (Fin nΛ)) (v : Fin nσ) (S : Fin nK → List (Fin C)),
     (∀ k c, c ∈ S (eK k) → (ev k c).isSome) →
     (flip bind tm.step)^[s] (some (q29 eK eΛ eσ ev ⟨ol, v, S⟩)) =
       some (haltList tm L') →
     ∃ d ≤ maxDepth * s,
       let res := (qs qb)^[d] (ol.map entry, v, S)
       res.1 = none ∧ (∀ k c, c ∈ res.2.2 (eK k) → (ev k c).isSome) ∧
         (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁) = L' := by
   intro s; induction s with
   | zero =>
     intro ol v S hS h0
     have hcfg : q29 eK eΛ eσ ev ⟨ol, v, S⟩ = haltList tm L' := Option.some.inj h0
     cases ol with
     | none =>
       refine ⟨0, Nat.zero_le _, rfl, hS, ?_⟩
       simpa [q29, haltList] using
         congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.stk tm.k₁) hcfg
     | some l =>
       have hl := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.l) hcfg
       simp [q29, haltList] at hl
   | succ s ih =>
     intro ol v S hS hst
     cases ol with
     | none =>
       rw [Function.iterate_succ_apply] at hst
       have hs0 : flip bind tm.step (some (q29 eK eΛ eσ ev ⟨none, v, S⟩)) = none := rfl
       rw [hs0, q7s] at hst; cases hst
     | some l =>
       have hmk : ∀ (i : Fin (q1w (tm.m (eΛ.symm l)))) (st : tm.σ) (k : tm.K),
           ev k (eC (.inr ⟨eΛ.symm l, i, st⟩)) = q25 k (tm.m (eΛ.symm l)) i st :=
         fun _ _ _ ↦ by simp [ev, q7b]
       have ⟨hinv, hdec⟩ := qb2 eK eΛ eσ ev (tm.m (eΛ.symm l))
         (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) hmk v S hS
       have hs1 : tm.step (q29 eK eΛ eσ ev ⟨some l, v, S⟩) =
           some (q29 eK eΛ eσ ev (TM2.stepAux (mUni l) v S)) := by
         change some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
           (fun k ↦ (S (eK k)).filterMap (ev k))) = _
         exact congrArg some hdec.symm
       rw [q3q tm.step s hs1] at hst
       have hprog_l : ∀ p : q1j (mUni l),
           qb (ePC ⟨l, p⟩) = q1s entry (mUni l) (fun q ↦ ePC ⟨l, q⟩) p := fun p ↦ by
         dsimp only [qb]; rw [Equiv.symm_apply_apply]
       obtain ⟨d₁, _, hd₁, hmicro₁⟩ := qbk entry qb (mUni l)
         (fun p ↦ ePC ⟨l, p⟩) hprog_l v S
       set nxt := TM2.stepAux (mUni l) v S
       obtain ⟨d₂, hd₂, hres⟩ := ih nxt.l nxt.var nxt.stk hinv hst
       refine ⟨d₁ + d₂, ?_, ?_⟩
       · have hd₁' : d₁ ≤ maxDepth := hd₁.trans (hDepth_ge l)
         rw [Nat.mul_succ]; omega
       · rw [Nat.add_comm d₁ d₂, Function.iterate_add_apply]
         have hmicro₁' :
             (qs qb)^[d₁] (Option.map entry (some l), v, S) =
               (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
         dsimp only; rw [hmicro₁']; exact hres
 let initS : Fin nK → List (Fin C) := fun k ↦ if k = eK tm.k₀ then L.map q54 else []
 have hinit_inv : ∀ k c, c ∈ initS (eK k) → (ev k c).isSome := fun k c hc ↦ by
   dsimp only [initS] at hc
   by_cases hk : k = tm.k₀
   · subst hk; rw [if_pos rfl] at hc
     rcases List.mem_map.mp hc with ⟨a, _, rfl⟩; simp [hinSym_ev]
   · rw [if_neg (eK.injective.ne hk)] at hc; cases hc
 have hinit_dec : q29 eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩ =
     initList tm L := by
   refine qg (by simp [q29, initList]) (by simp [q29, initList]) fun k ↦ ?_
   dsimp only [q29, initS]
   by_cases hk : k = tm.k₀
   · subst hk; rw [if_pos rfl, List.filterMap_map]
     have hflt : L.filterMap (ev tm.k₀ ∘ q54) = L := by
       have hgo : ∀ xs : List (tm.Γ tm.k₀), xs.filterMap (ev tm.k₀ ∘ q54) = xs := by
         intro xs; induction xs with
         | nil => rfl
         | cons a as ih => rw [List.filterMap_cons_some (by simpa using hinSym_ev a), ih]
       exact hgo L
     rw [hflt]; simp [initList]
   · rw [if_neg (eK.injective.ne hk), List.filterMap_nil]; simp [initList, hk]
 have hout_eq : (flip bind tm.step)^[hout.steps]
     (some (q29 eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩)) =
     some (haltList tm L') := by
   rw [hinit_dec]; exact hout.evals_in_steps
 obtain ⟨d, hd, hpc_none, hres_inv, hres_flt⟩ :=
   hsim hout.steps (some (eΛ tm.main)) (eσ tm.initialState) initS hinit_inv hout_eq
 change ((qs qb)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).1 = none
   at hpc_none
 change ∀ (k : tm.K), ∀ c ∈ ((qs qb)^[d]
   (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK k), (ev k c).isSome = true
   at hres_inv
 change (((qs qb)^[d]
   (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁)).filterMap (ev tm.k₁) =
   L' at hres_flt
 have hdT : d ≤ maxDepth * T := hd.trans (Nat.mul_le_mul_left maxDepth hout.steps_le_m)
 obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hdT
 dsimp only
 have hres_eq :
     (qs qb)^[maxDepth * T] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) =
       (qs qb)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) := by
   rw [hrem, Nat.add_comm d rem, Function.iterate_add_apply]
   rcases hr : (qs qb)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)
     with ⟨opc, v, S⟩
   rw [hr] at hpc_none; dsimp only at hpc_none; subst hpc_none
   exact qb5 qb v S rem
 rw [hres_eq]
 refine ⟨hpc_none, ?_⟩
 rw [← hres_flt]
 rcases hSk : ((qs qb)^[d]
     (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁) with _ | ⟨c, cs⟩
 · simp
 · have hc : (ev tm.k₁ c).isSome := hres_inv tm.k₁ c (by simp [hSk])
   rcases hev : ev tm.k₁ c with _ | x
   · rw [hev] at hc; cases hc
   · simp only [List.head?_cons, Option.bind_some, List.filterMap_cons_some hev]
     exact hev
noncomputable def qfk (tm : FinTM2) : qj tm :=
 let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
 let _ := tm.σFin; let _ := tm.Γk₀Fin
 let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
 let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
 let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
 let eC : q5u tm ≃ Fin (Fintype.card (q5u tm)) := Fintype.equivFin (q5u tm)
 let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
 let nσ := Fintype.card tm.σ; let C := Fintype.card (q5u tm)
 let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ q7b tm k (eC.symm c)
 let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
   fun l ↦ q1h eK eΛ eσ ev (tm.m (eΛ.symm l))
     (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
 let PC := Σ l : Fin nΛ, q1j (mUni l)
 let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
 let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .q1m (mUni l)⟩
 let qb : Fin (Fintype.card PC) → q3i (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
   fun pc ↦
     let node := ePC.symm pc
     q1s entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
 let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ q2a (mUni l))
 have hDepth_ge : ∀ l : Fin nΛ, q2a (mUni l) ≤ maxDepth := fun l ↦
   Finset.le_sup (f := fun l' : Fin nΛ ↦ q2a (mUni l')) (Finset.mem_univ l)
 have hDepth_pos : 0 < maxDepth := by
   have h1 := qdp (mUni (eΛ tm.main))
   have h2 := hDepth_ge (eΛ tm.main); omega
 let q54 : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
 { nK := nK, nPC := Fintype.card PC, nσ := nσ, C := C, eK := eK, ev := ev,
   q54 := q54,
   qiz := fun a ↦ by simp [ev, q54, q7b],
   qav := fun a b h ↦ by have h' := eC.injective h; cases h'; rfl,
   q76 := entry (eΛ tm.main), q8z := eσ tm.initialState, qb := qb,
   maxDepth := maxDepth, qg4 := hDepth_pos,
   q7x := fun hout ↦ by exact qd2 hout }
end Computability
end
end PLM48
section PLM49
section
namespace Computability
open Turing
def q1e : ℕ → ℕ
 | 0 => 1
 | 1 => 1
 | n + 2 => Nat.log2 (n + 1) + 1
lemma qaj (N : ℕ) : 0 < q1e N := by
 cases N with
 | zero => decide
 | succ n => cases n with | zero => decide | succ _ => simp [q1e]
theorem q6v {N x : ℕ} (hx : x < N) : x < 2 ^ q1e N := by
 cases N with
 | zero => omega
 | succ n =>
   cases n with
   | zero =>
     obtain rfl : x = 0 := by omega
     decide
   | succ n =>
     dsimp only [q1e]
     have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
     omega
def q2l : {w : ℕ} → (Fin w → Bool) → ℕ
 | 0, _ => 0
 | _ + 1, f => (if f 0 then 1 else 0) + 2 * q2l (f ∘ Fin.succ)
@[simp] lemma qir (f : Fin 0 → Bool) : q2l f = 0 := rfl
@[simp] lemma qcl {w : ℕ} (f : Fin (w + 1) → Bool) :
   q2l f = (if f 0 then 1 else 0) + 2 * q2l (f ∘ Fin.succ) := rfl
lemma q6f {w x : ℕ} (hx : x < 2 ^ w) :
   q2l (fun i : Fin w ↦ Nat.testBit x i.1) = x := by
 induction w generalizing x with
 | zero =>
   obtain rfl : x = 0 := by omega
   rfl
 | succ w ih =>
   rw [qcl]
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
def q2e (N : ℕ) (o : Option (Fin N)) (i : Fin (q1e (N + 1))) : Bool :=
 Nat.testBit (match o with | none => 0 | some x => x.1 + 1) i.1
def q9 (N : ℕ) (f : Fin (q1e (N + 1)) → Bool) : Option (Fin N) :=
 match q2l f with
 | 0 => none
 | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none
lemma q94 (N : ℕ) (f : Fin (q1e (N + 1)) → Bool) :
   q9 N f =
     match q2l f with
     | 0 => none
     | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none := rfl
@[simp] theorem qk (N : ℕ) (o : Option (Fin N)) :
   q9 N (q2e N o) = o := by
 cases o with
 | none =>
   have hd : q2l (q2e N none) = 0 :=
     q6f (q6v (Nat.zero_lt_succ N))
   rw [q94, hd]
 | some x =>
   have hd : q2l (q2e N (some x)) = x.1 + 1 :=
     q6f (q6v (Nat.succ_lt_succ x.2))
   rw [q94, hd]; simp [x.2]
def q3w (nPC nσ : ℕ) (opc : Option (Fin nPC)) (v : Fin nσ)
   (i : Fin (q1e (nPC + 1) + q1e nσ)) : Bool :=
 if h : i.1 < q1e (nPC + 1) then q2e nPC opc ⟨i.1, h⟩
 else Nat.testBit v.1 (i.1 - q1e (nPC + 1))
def qn (nPC nσ : ℕ) (f : Fin (q1e (nPC + 1) + q1e nσ) → Bool) :
   Option (Fin nPC) × Option (Fin nσ) :=
 let opc := q9 nPC (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
 let vn := q2l (fun i : Fin (q1e nσ) ↦
   f ⟨q1e (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩)
 (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none)
lemma qcj (nPC nσ : ℕ) (f : Fin (q1e (nPC + 1) + q1e nσ) → Bool) :
   qn nPC nσ f =
     let opc := q9 nPC (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
     let vn := q2l (fun i : Fin (q1e nσ) ↦
       f ⟨q1e (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩)
     (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none) := rfl
@[simp] theorem q1y {nPC nσ : ℕ}
   (opc : Option (Fin nPC)) (v : Fin nσ) :
   qn nPC nσ (q3w nPC nσ opc v) = (opc, some v) := by
 have h1 : (fun i : Fin (q1e (nPC + 1)) ↦
     q3w nPC nσ opc v ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) =
     q2e nPC opc := by
   funext i; simp [q3w, i.2]
 have h2 : q2l (fun i : Fin (q1e nσ) ↦
     q3w nPC nσ opc v ⟨q1e (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩) = v.1 := by
   have hf : (fun i : Fin (q1e nσ) ↦
       q3w nPC nσ opc v ⟨q1e (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩) =
       (fun i : Fin (q1e nσ) ↦ Nat.testBit v.1 i.1) := by
     funext i
     simp [q3w, show ¬ (q1e (nPC + 1) + i.1 < q1e (nPC + 1)) by omega]
   rw [hf]; exact q6f (q6v v.2)
 rw [qcj]; dsimp only
 rw [h1, qk, h2]
 simp [v.2]
abbrev q4 {tm : FinTM2} (M : qj tm) : ℕ :=
 q1e (M.nPC + 1) + q1e M.nσ
abbrev q5 {tm : FinTM2} (M : qj tm) : ℕ :=
 q1e (M.C + 1)
lemma qbx {tm : FinTM2} (M : qj tm) :
   q5 M = q1e (M.C + 1) := rfl
def q2y {tm : FinTM2} (M : qj tm) :
   (Fin (q4 M) → Bool) → Bool := fun w ↦
 decide (qn M.nPC M.nσ w = (some M.q76, some M.q8z))
lemma q93 {tm : FinTM2} (M : qj tm) (w : Fin (q4 M) → Bool) :
   q2y M w = decide (qn M.nPC M.nσ w = (some M.q76, some M.q8z)) :=
 rfl
def q3s {tm : FinTM2} (M : qj tm) :
   (Fin (2 * q4 M + q5 M) → Bool) → Bool := fun w ↦
 let c0 := qn M.nPC M.nσ
   fun i ↦ w ⟨i.1, by dsimp only [q4] at i ⊢; omega⟩
 let hs := q9 M.C
   fun i ↦ w ⟨q4 M + i.1, by dsimp only [q4, q5] at i ⊢; omega⟩
 let c1 := qn M.nPC M.nσ
   fun i ↦ w ⟨q4 M + q5 M + i.1,
     by dsimp only [q4, q5] at i ⊢; omega⟩
 match c0.2, c1.2 with
 | some v0, some v1 =>
   let nxt := q1q M.qb c0.1 v0 hs
   decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
 | _, _ => false
lemma qdf {tm : FinTM2} (M : qj tm)
   (w : Fin (2 * q4 M + q5 M) → Bool) :
   q3s M w =
     let c0 := qn M.nPC M.nσ
       fun i ↦ w ⟨i.1, by dsimp only [q4] at i ⊢; omega⟩
     let hs := q9 M.C
       fun i ↦ w ⟨q4 M + i.1, by dsimp only [q4, q5] at i ⊢; omega⟩
     let c1 := qn M.nPC M.nσ
       fun i ↦ w ⟨q4 M + q5 M + i.1,
         by dsimp only [q4, q5] at i ⊢; omega⟩
     match c0.2, c1.2 with
     | some v0, some v1 =>
       let nxt := q1q M.qb c0.1 v0 hs
       decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
     | _, _ => false := rfl
def q22 {tm : FinTM2} (M : qj tm) (k : Fin M.nK) :
   (Fin (q4 M + 2 * q5 M) → Bool) → Bool := fun w ↦
 let c0 := qn M.nPC M.nσ
   fun i ↦ w ⟨i.1, by dsimp only [q4] at i ⊢; omega⟩
 let hs := q9 M.C
   fun i ↦ w ⟨q4 M + i.1, by dsimp only [q4, q5] at i ⊢; omega⟩
 let top := q9 M.C
   fun i ↦ w ⟨q4 M + q5 M + i.1,
     by dsimp only [q4, q5] at i ⊢; omega⟩
 match c0.1, c0.2 with
 | none, some _ => true
 | some pc, some _ =>
   match M.qb pc with
   | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
   | _ => true
 | _, _ => false
lemma qe2 {tm : FinTM2} (M : qj tm) (k : Fin M.nK)
   (w : Fin (q4 M + 2 * q5 M) → Bool) :
   q22 M k w =
     let c0 := qn M.nPC M.nσ
       fun i ↦ w ⟨i.1, by dsimp only [q4] at i ⊢; omega⟩
     let hs := q9 M.C
       fun i ↦ w ⟨q4 M + i.1, by dsimp only [q4, q5] at i ⊢; omega⟩
     let top := q9 M.C
       fun i ↦ w ⟨q4 M + q5 M + i.1,
         by dsimp only [q4, q5] at i ⊢; omega⟩
     match c0.1, c0.2 with
     | none, some _ => true
     | some pc, some _ =>
       match M.qb pc with
       | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
       | _ => true
     | _, _ => false := rfl
def q1o {tm : FinTM2} (M : qj tm) (k : Fin M.nK) (isZero isLast : Bool) :
   (Fin (q4 M + 4 * q5 M) → Bool) → Bool := fun w ↦
 let c0 := qn M.nPC M.nσ
   fun i ↦ w ⟨i.1, by dsimp only [q4] at i ⊢; omega⟩
 let left := q9 M.C
   fun i ↦ w ⟨q4 M + i.1, by dsimp only [q4, q5] at i ⊢; omega⟩
 let cur := q9 M.C
   fun i ↦ w ⟨q4 M + q5 M + i.1,
     by dsimp only [q4, q5] at i ⊢; omega⟩
 let right := q9 M.C
   fun i ↦ w ⟨q4 M + 2 * q5 M + i.1,
     by dsimp only [q4, q5] at i ⊢; omega⟩
 let next := q9 M.C
   fun i ↦ w ⟨q4 M + 3 * q5 M + i.1,
     by dsimp only [q4, q5] at i ⊢; omega⟩
 match c0.1, c0.2 with
 | none, some _ => decide (next = cur)
 | some pc, some v0 =>
   match M.qb pc with
   | .push k' f _ =>
     if k' = k then decide (next = if isZero then some (f v0) else left)
     else decide (next = cur)
   | .pop k' _ _ =>
     if k' = k then decide (next = if isLast then none else right)
     else decide (next = cur)
   | _ => decide (next = cur)
 | _, _ => false
lemma qdq {tm : FinTM2} (M : qj tm) (k : Fin M.nK) (isZero isLast : Bool)
   (w : Fin (q4 M + 4 * q5 M) → Bool) :
   q1o M k isZero isLast w =
     let c0 := qn M.nPC M.nσ
       fun i ↦ w ⟨i.1, by dsimp only [q4] at i ⊢; omega⟩
     let left := q9 M.C
       fun i ↦ w ⟨q4 M + i.1, by dsimp only [q4, q5] at i ⊢; omega⟩
     let cur := q9 M.C
       fun i ↦ w ⟨q4 M + q5 M + i.1,
         by dsimp only [q4, q5] at i ⊢; omega⟩
     let right := q9 M.C
       fun i ↦ w ⟨q4 M + 2 * q5 M + i.1,
         by dsimp only [q4, q5] at i ⊢; omega⟩
     let next := q9 M.C
       fun i ↦ w ⟨q4 M + 3 * q5 M + i.1,
         by dsimp only [q4, q5] at i ⊢; omega⟩
     match c0.1, c0.2 with
     | none, some _ => decide (next = cur)
     | some pc, some v0 =>
       match M.qb pc with
       | .push k' f _ =>
         if k' = k then decide (next = if isZero then some (f v0) else left)
         else decide (next = cur)
       | .pop k' _ _ =>
         if k' = k then decide (next = if isLast then none else right)
         else decide (next = cur)
       | _ => decide (next = cur)
     | _, _ => false := rfl
def q1b {tm : FinTM2} (M : qj tm) (o : Option (Fin M.C)) :
   (Fin (q5 M) → Bool) → Bool := fun w ↦
 decide (q9 M.C w = o)
lemma q3v {tm : FinTM2} (M : qj tm) (o : Option (Fin M.C))
   (w : Fin (q5 M) → Bool) :
   q1b M o w = decide (q9 M.C w = o) := rfl
def q35 {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C) :
   (Fin (q5 M) → Bool) → Bool := fun w ↦
 match q9 M.C w with
 | none => true
 | some c => decide (c = inR false ∨ c = inR true)
lemma q7i {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C)
   (w : Fin (q5 M) → Bool) :
   q35 M inR w =
     match q9 M.C w with
     | none => true
     | some c => decide (c = inR false ∨ c = inR true) := rfl
def q2x {tm : FinTM2} (M : qj tm) :
   (Fin (q5 M + q5 M) → Bool) → Bool := fun w ↦
 let prev := q9 M.C
   fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
 let cur := q9 M.C
   fun i ↦ w ⟨q5 M + i.1, Nat.add_lt_add_left i.2 _⟩
 match prev with
 | none => decide (cur = none)
 | some _ => true
lemma qak {tm : FinTM2} (M : qj tm)
   (w : Fin (q5 M + q5 M) → Bool) :
   q2x M w =
     let prev := q9 M.C
       fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
     let cur := q9 M.C
       fun i ↦ w ⟨q5 M + i.1, Nat.add_lt_add_left i.2 _⟩
     match prev with
     | none => decide (cur = none)
     | some _ => true := rfl
def q30 {tm : FinTM2} (M : qj tm) (q2 : Fin M.C → Bool) :
   (Fin (q4 M + q5 M) → Bool) → Bool := fun w ↦
 let c := qn M.nPC M.nσ
   fun i ↦ w ⟨i.1, by dsimp only [q4] at i ⊢; omega⟩
 let top := q9 M.C
   fun i ↦ w ⟨q4 M + i.1, by dsimp only [q4, q5] at i ⊢; omega⟩
 match c.1, c.2, top with
 | none, some _, some sym => q2 sym
 | _, _, _ => false
lemma qci {tm : FinTM2} (M : qj tm) (q2 : Fin M.C → Bool)
   (w : Fin (q4 M + q5 M) → Bool) :
   q30 M q2 w =
     let c := qn M.nPC M.nσ
       fun i ↦ w ⟨i.1, by dsimp only [q4] at i ⊢; omega⟩
     let top := q9 M.C
       fun i ↦ w ⟨q4 M + i.1, by dsimp only [q4, q5] at i ⊢; omega⟩
     match c.1, c.2, top with
     | none, some _, some sym => q2 sym
     | _, _, _ => false := rfl
def q16 {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C)
   (q2 : Fin M.C → Bool) : ℕ :=
 let b1 := max (qd (q2y M)).2 (qd (q3s M)).2
 let b2 := max (qd (q1b M none)).2
   (max (qd (q35 M inR)).2
     (max (qd (q2x M)).2
       (qd (q30 M q2)).2))
 let b3 := Finset.univ.sup fun k : Fin M.nK ↦ (qd (q22 M k)).2
 let b4 := Finset.univ.sup fun c : Fin M.C ↦ (qd (q1b M (some c))).2
 let b5 := Finset.univ.sup fun p : Fin M.nK × Bool × Bool ↦
   (qd (q1o M p.1 p.2.1 p.2.2)).2
 max 1 (max b1 (max b2 (max b3 (max b4 b5))))
lemma qc5 {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C)
   (acc : Fin M.C → Bool) :
   (qd (q2y M)).2 ≤ q16 M inR acc :=
 le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
lemma qel {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C)
   (acc : Fin M.C → Bool) :
   (qd (q3s M)).2 ≤ q16 M inR acc :=
 le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
lemma q9r {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C)
   (acc : Fin M.C → Bool) :
   (qd (q1b M none)).2 ≤ q16 M inR acc :=
 le_trans (le_max_left _ _)
   (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
lemma qb4 {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C)
   (acc : Fin M.C → Bool) :
   (qd (q35 M inR)).2 ≤ q16 M inR acc :=
 le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
   (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
lemma qaq {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C)
   (acc : Fin M.C → Bool) :
   (qd (q2x M)).2 ≤ q16 M inR acc :=
 le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
   (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
lemma qcx {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C)
   (acc : Fin M.C → Bool) :
   (qd (q30 M acc)).2 ≤ q16 M inR acc :=
 le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
   (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
lemma qes {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C)
   (acc : Fin M.C → Bool) (k : Fin M.nK) :
   (qd (q22 M k)).2 ≤ q16 M inR acc :=
 le_trans (Finset.le_sup (f := fun k' ↦ (qd (q22 M k')).2)
   (Finset.mem_univ k))
   (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
     (le_trans (le_max_right _ _) (le_max_right _ _))))
lemma qch {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C)
   (acc : Fin M.C → Bool) (c : Fin M.C) :
   (qd (q1b M (some c))).2 ≤ q16 M inR acc :=
 le_trans (Finset.le_sup (f := fun c' ↦ (qd (q1b M (some c'))).2)
   (Finset.mem_univ c))
   (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
     (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
lemma qeo {tm : FinTM2} (M : qj tm) (inR : Bool → Fin M.C)
   (acc : Fin M.C → Bool) (k : Fin M.nK) (z l : Bool) :
   (qd (q1o M k z l)).2 ≤ q16 M inR acc :=
 le_trans (Finset.le_sup
   (f := fun p : Fin M.nK × Bool × Bool ↦ (qd (q1o M p.1 p.2.1 p.2.2)).2)
   (Finset.mem_univ (k, z, l)))
   (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
     (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
structure qc (tm : FinTM2) where
 M : qj tm
 inR : Bool → Fin M.C
 qbu : Function.Injective inR
 q2 : Fin M.C → Bool
 qx : List (Fin M.C)
 Q : ℕ
 T : ℕ
 S : ℕ
 hS : qx.length + Q + T + 1 ≤ S
namespace qc
variable {tm : FinTM2} (P : qc tm)
lemma q83 : 0 < P.S := by have := P.hS; omega
def qo : ℕ := q4 P.M + q5 P.M + P.M.nK * P.S * q5 P.M
lemma q6o : P.qo = q4 P.M + q5 P.M + P.M.nK * P.S * q5 P.M :=
 rfl
def qf : ℕ := (P.T + 1) * P.qo
lemma qe4 : P.qf = (P.T + 1) * P.qo := rfl
def q4e (t b : ℕ) : ℕ := t * P.qo + b
lemma q6s (t b : ℕ) : P.q4e t b = t * P.qo + b := rfl
def q8g (t b : ℕ) : ℕ := t * P.qo + q4 P.M + b
lemma qda (t b : ℕ) : P.q8g t b = t * P.qo + q4 P.M + b := rfl
def q2m (t k j b : ℕ) : ℕ :=
 t * P.qo + q4 P.M + q5 P.M + (k * P.S + j) * q5 P.M + b
lemma q7w (t k j b : ℕ) :
   P.q2m t k j b =
     t * P.qo + q4 P.M + q5 P.M + (k * P.S + j) * q5 P.M + b := rfl
lemma qhs {t b : ℕ} (ht : t ≤ P.T) (hb : b < q4 P.M) :
   P.q4e t b < P.qf := by
 have h1 : q4 P.M ≤ P.qo := by dsimp only [qo]; omega
 have h2 : t * P.qo + b < (t + 1) * P.qo := by rw [Nat.add_one_mul]; omega
 exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))
lemma qhh {t b : ℕ} (ht : t ≤ P.T) (hb : b < q5 P.M) :
   P.q8g t b < P.qf := by
 have h1 : q4 P.M + q5 P.M ≤ P.qo := by dsimp only [qo]; omega
 have h2 : t * P.qo + q4 P.M + b < (t + 1) * P.qo := by
   rw [Nat.add_one_mul]; omega
 exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))
lemma qeh {t k j b : ℕ} (ht : t ≤ P.T) (hk : k < P.M.nK) (hj : j < P.S)
   (hb : b < q5 P.M) : P.q2m t k j b < P.qf := by
 have hkj : k * P.S + j < P.M.nK * P.S := by
   calc k * P.S + j < k * P.S + P.S := Nat.add_lt_add_left hj _
     _ = (k + 1) * P.S := by rw [Nat.succ_mul]
     _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ hk
 have hkjb : (k * P.S + j) * q5 P.M + b < P.M.nK * P.S * q5 P.M := by
   calc (k * P.S + j) * q5 P.M + b
       < (k * P.S + j) * q5 P.M + q5 P.M := Nat.add_lt_add_left hb _
     _ = (k * P.S + j + 1) * q5 P.M := by rw [Nat.succ_mul]
     _ ≤ P.M.nK * P.S * q5 P.M := Nat.mul_le_mul_right _ hkj
 have hrow : q4 P.M + q5 P.M + ((k * P.S + j) * q5 P.M + b) <
     P.qo := by
   dsimp only [qo]; omega
 have h2 : P.q2m t k j b < (t + 1) * P.qo := by
   dsimp only [q2m]; rw [Nat.add_one_mul]; omega
 exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))
def qz (t : ℕ) (ht : t ≤ P.T) (i : Fin (q4 P.M)) : Fin P.qf :=
 ⟨P.q4e t i.1, P.qhs ht i.2⟩
@[simp]
lemma qfl (t : ℕ) (ht : t ≤ P.T) (i : Fin (q4 P.M)) :
   (P.qz t ht i).1 = P.q4e t i.1 := rfl
def q3d (t : ℕ) (ht : t ≤ P.T) (i : Fin (q5 P.M)) : Fin P.qf :=
 ⟨P.q8g t i.1, P.qhh ht i.2⟩
@[simp]
lemma qko (t : ℕ) (ht : t ≤ P.T) (i : Fin (q5 P.M)) :
   (P.q3d t ht i).1 = P.q8g t i.1 := rfl
def ql (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
   (i : Fin (q5 P.M)) : Fin P.qf :=
 ⟨P.q2m t k.1 j i.1, P.qeh ht k.2 hj i.2⟩
lemma qfi (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
   (i : Fin (q5 P.M)) :
   P.ql t ht k j hj i = ⟨P.q2m t k.1 j i.1, P.qeh ht k.2 hj i.2⟩ := rfl
@[simp]
lemma q4v (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
   (i : Fin (q5 P.M)) :
   (P.ql t ht k j hj i).1 = P.q2m t k.1 j i.1 := rfl
def q1t {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
   (i : Fin (m₁ + m₂)) : Fin N :=
 if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩
lemma qau {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
   (i : Fin (m₁ + m₂)) :
   q1t u v i = if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩ := rfl
@[simp]
lemma qjp {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
   (i : Fin (m₁ + m₂)) :
   (q1t u v i).1 =
     if h : i.1 < m₁ then (u ⟨i.1, h⟩).1 else (v ⟨i.1 - m₁, by omega⟩).1 := by
 dsimp only [q1t]; split_ifs <;> rfl
lemma q8h {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
   (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₁) :
   (base ∘ q1t u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ = base (u i) := by
 simp [Function.comp_apply, q1t, i.2]
lemma q7z {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
   (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₂) :
   (base ∘ q1t u v) ⟨m₁ + i.1, Nat.add_lt_add_left i.2 _⟩ = base (v i) := by
 simp [Function.comp_apply, q1t, show ¬ (m₁ + i.1 < m₁) by omega]
def q2k (t : ℕ) (ht : t < P.T) :
   Fin (2 * q4 P.M + q5 P.M) → Fin P.qf := fun i ↦
 if h1 : i.1 < q4 P.M then P.qz t (Nat.le_of_lt ht) ⟨i.1, h1⟩
 else if h2 : i.1 < q4 P.M + q5 P.M then
   P.q3d t (Nat.le_of_lt ht) ⟨i.1 - q4 P.M, by omega⟩
 else P.qz (t + 1) ht ⟨i.1 - (q4 P.M + q5 P.M), by omega⟩
lemma q7v (t : ℕ) (ht : t < P.T) (i : Fin (2 * q4 P.M + q5 P.M)) :
   P.q2k t ht i =
     if h1 : i.1 < q4 P.M then P.qz t (Nat.le_of_lt ht) ⟨i.1, h1⟩
     else if h2 : i.1 < q4 P.M + q5 P.M then
       P.q3d t (Nat.le_of_lt ht) ⟨i.1 - q4 P.M, by omega⟩
     else P.qz (t + 1) ht ⟨i.1 - (q4 P.M + q5 P.M), by omega⟩ := rfl
@[simp]
lemma qd4 (t : ℕ) (ht : t < P.T) (i : Fin (2 * q4 P.M + q5 P.M)) :
   (P.q2k t ht i).1 =
     if i.1 < q4 P.M then P.q4e t i.1
     else if i.1 < q4 P.M + q5 P.M then P.q8g t (i.1 - q4 P.M)
     else P.q4e (t + 1) (i.1 - (q4 P.M + q5 P.M)) := by
 dsimp only [q2k, qz, q3d]; split_ifs <;> rfl
def q26 (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
   Fin (q4 P.M + 2 * q5 P.M) → Fin P.qf := fun i ↦
 if h1 : i.1 < q4 P.M then P.qz t ht ⟨i.1, h1⟩
 else if h2 : i.1 < q4 P.M + q5 P.M then
   P.q3d t ht ⟨i.1 - q4 P.M, by omega⟩
 else P.ql t ht k 0 P.q83 ⟨i.1 - (q4 P.M + q5 P.M), by omega⟩
lemma q75 (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
   (i : Fin (q4 P.M + 2 * q5 P.M)) :
   P.q26 t ht k i =
     if h1 : i.1 < q4 P.M then P.qz t ht ⟨i.1, h1⟩
     else if h2 : i.1 < q4 P.M + q5 P.M then
       P.q3d t ht ⟨i.1 - q4 P.M, by omega⟩
     else P.ql t ht k 0 P.q83 ⟨i.1 - (q4 P.M + q5 P.M), by omega⟩ := rfl
@[simp]
lemma qcb (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
   (i : Fin (q4 P.M + 2 * q5 P.M)) :
   (P.q26 t ht k i).1 =
     if i.1 < q4 P.M then P.q4e t i.1
     else if i.1 < q4 P.M + q5 P.M then P.q8g t (i.1 - q4 P.M)
     else P.q2m t k.1 0 (i.1 - (q4 P.M + q5 P.M)) := by
 dsimp only [q26, qz, q3d, ql]; split_ifs <;> rfl
def q1r (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
   Fin (q4 P.M + 4 * q5 P.M) → Fin P.qf := fun i ↦
 let ht0 := Nat.le_of_lt ht
 let jLeft := j - 1
 let jRight := if j + 1 < P.S then j + 1 else j
 have hjL : jLeft < P.S := by omega
 have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
 if h0 : i.1 < q4 P.M then P.qz t ht0 ⟨i.1, h0⟩
 else if h1 : i.1 < q4 P.M + q5 P.M then
   P.ql t ht0 k jLeft hjL ⟨i.1 - q4 P.M, by omega⟩
 else if h2 : i.1 < q4 P.M + 2 * q5 P.M then
   P.ql t ht0 k j hj ⟨i.1 - (q4 P.M + q5 P.M), by omega⟩
 else if h3 : i.1 < q4 P.M + 3 * q5 P.M then
   P.ql t ht0 k jRight hjR ⟨i.1 - (q4 P.M + 2 * q5 P.M), by omega⟩
 else P.ql (t + 1) ht k j hj ⟨i.1 - (q4 P.M + 3 * q5 P.M), by omega⟩
lemma q52 (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
   (i : Fin (q4 P.M + 4 * q5 P.M)) :
   P.q1r t ht k j hj i =
     let ht0 := Nat.le_of_lt ht
     let jLeft := j - 1
     let jRight := if j + 1 < P.S then j + 1 else j
     have hjL : jLeft < P.S := by omega
     have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
     if h0 : i.1 < q4 P.M then P.qz t ht0 ⟨i.1, h0⟩
     else if h1 : i.1 < q4 P.M + q5 P.M then
       P.ql t ht0 k jLeft hjL ⟨i.1 - q4 P.M, by omega⟩
     else if h2 : i.1 < q4 P.M + 2 * q5 P.M then
       P.ql t ht0 k j hj ⟨i.1 - (q4 P.M + q5 P.M), by omega⟩
     else if h3 : i.1 < q4 P.M + 3 * q5 P.M then
       P.ql t ht0 k jRight hjR ⟨i.1 - (q4 P.M + 2 * q5 P.M), by omega⟩
     else P.ql (t + 1) ht k j hj ⟨i.1 - (q4 P.M + 3 * q5 P.M), by omega⟩ :=
 rfl
@[simp]
lemma qd1 (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
   (i : Fin (q4 P.M + 4 * q5 P.M)) :
   (P.q1r t ht k j hj i).1 =
     if i.1 < q4 P.M then P.q4e t i.1
     else if i.1 < q4 P.M + q5 P.M then
       P.q2m t k.1 (j - 1) (i.1 - q4 P.M)
     else if i.1 < q4 P.M + 2 * q5 P.M then
       P.q2m t k.1 j (i.1 - (q4 P.M + q5 P.M))
     else if i.1 < q4 P.M + 3 * q5 P.M then
       P.q2m t k.1 (if j + 1 < P.S then j + 1 else j)
         (i.1 - (q4 P.M + 2 * q5 P.M))
     else P.q2m (t + 1) k.1 j (i.1 - (q4 P.M + 3 * q5 P.M)) := by
 dsimp only [q1r, qz, ql]; split_ifs <;> rfl
def q1g (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) : q3x P.qf :=
 let w := P.ql 0 (Nat.zero_le _) k j hj
 if k = P.M.eK tm.k₀ then
   if hj_in : j < P.qx.length then
     ⟨q5 P.M, q1b P.M (some (P.qx[j]'hj_in)), w⟩
   else if j < P.qx.length + P.Q then
     ⟨q5 P.M, q35 P.M P.inR, w⟩
   else
     ⟨q5 P.M, q1b P.M none, w⟩
 else
   ⟨q5 P.M, q1b P.M none, w⟩
lemma q3e (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
   P.q1g k j hj =
     let w := P.ql 0 (Nat.zero_le _) k j hj
     if k = P.M.eK tm.k₀ then
       if hj_in : j < P.qx.length then
         ⟨q5 P.M, q1b P.M (some (P.qx[j]'hj_in)), w⟩
       else if j < P.qx.length + P.Q then
         ⟨q5 P.M, q35 P.M P.inR, w⟩
       else
         ⟨q5 P.M, q1b P.M none, w⟩
     else
       ⟨q5 P.M, q1b P.M none, w⟩ := rfl
def q3c (r : ℕ) (hr : r + 1 < P.Q) : q3x P.qf :=
 have hj0 : P.qx.length + r < P.S := by have := P.hS; omega
 have hj1 : P.qx.length + (r + 1) < P.S := by have := P.hS; omega
 ⟨q5 P.M + q5 P.M, q2x P.M,
   q1t (P.ql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.qx.length + r) hj0)
     (P.ql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.qx.length + (r + 1)) hj1)⟩
lemma q60 (r : ℕ) (hr : r + 1 < P.Q) :
   P.q3c r hr =
     ⟨q5 P.M + q5 P.M, q2x P.M,
       q1t (P.ql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.qx.length + r)
         (by have := P.hS; omega))
         (P.ql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.qx.length + (r + 1))
           (by have := P.hS; omega))⟩ := rfl
def q32 (t : ℕ) (ht : t < P.T) : List (q3x P.qf) :=
 (⟨2 * q4 P.M + q5 P.M, q3s P.M,
     P.q2k t ht⟩ : q3x P.qf) ::
   ((List.finRange P.M.nK).map fun k ↦
     (⟨q4 P.M + 2 * q5 P.M, q22 P.M k,
       P.q26 t (Nat.le_of_lt ht) k⟩ : q3x P.qf)) ++
   ((List.finRange P.M.nK).flatMap fun k ↦
     (List.finRange P.S).map fun j ↦
       (⟨q4 P.M + 4 * q5 P.M, q1o P.M k (j.1 == 0) (j.1 + 1 == P.S),
         P.q1r t ht k j.1 j.2⟩ : q3x P.qf))
lemma q3p (t : ℕ) (ht : t < P.T) :
   P.q32 t ht =
     (⟨2 * q4 P.M + q5 P.M, q3s P.M,
         P.q2k t ht⟩ : q3x P.qf) ::
       ((List.finRange P.M.nK).map fun k ↦
         (⟨q4 P.M + 2 * q5 P.M, q22 P.M k,
           P.q26 t (Nat.le_of_lt ht) k⟩ : q3x P.qf)) ++
       ((List.finRange P.M.nK).flatMap fun k ↦
         (List.finRange P.S).map fun j ↦
           (⟨q4 P.M + 4 * q5 P.M, q1o P.M k (j.1 == 0) (j.1 + 1 == P.S),
             P.q1r t ht k j.1 j.2⟩ : q3x P.qf)) := rfl
def q3k : List (q3x P.qf) :=
 [⟨q4 P.M, q2y P.M, P.qz 0 (Nat.zero_le _)⟩] ++
 ((List.finRange P.M.nK).flatMap fun k ↦
   (List.finRange P.S).map fun j ↦ P.q1g k j.1 j.2) ++
 ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.q3c r.1 hr)
   fun r _ ↦ by have := r.2; omega) ++
 ((List.finRange P.T).flatMap fun t ↦ P.q32 t.1 t.2) ++
 [⟨q4 P.M + q5 P.M, q30 P.M P.q2,
   q1t (P.qz P.T le_rfl) (P.ql P.T le_rfl (P.M.eK tm.k₁) 0 P.q83)⟩]
lemma q2q :
   P.q3k =
     [⟨q4 P.M, q2y P.M, P.qz 0 (Nat.zero_le _)⟩] ++
     ((List.finRange P.M.nK).flatMap fun k ↦
       (List.finRange P.S).map fun j ↦ P.q1g k j.1 j.2) ++
     ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.q3c r.1 hr)
       fun r _ ↦ by have := r.2; omega) ++
     ((List.finRange P.T).flatMap fun t ↦ P.q32 t.1 t.2) ++
     [⟨q4 P.M + q5 P.M, q30 P.M P.q2,
       q1t (P.qz P.T le_rfl)
         (P.ql P.T le_rfl (P.M.eK tm.k₁) 0 P.q83)⟩] := rfl
theorem q8n :
   ∀ g ∈ P.q3k,
     (qd g.2.1).2 ≤ q16 P.M P.inR P.q2 := by
 intro g hg
 simp only [q3k, List.mem_append, List.mem_singleton, List.mem_flatMap,
   List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
 rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
 · exact qc5 P.M P.inR P.q2
 · dsimp only [q1g]
   by_cases hk : k = P.M.eK tm.k₀
   · rw [if_pos hk]
     by_cases h1 : j.1 < P.qx.length
     · rw [dif_pos h1]; exact qch P.M P.inR P.q2 _
     · rw [dif_neg h1]
       by_cases h2 : j.1 < P.qx.length + P.Q
       · rw [if_pos h2]; exact qb4 P.M P.inR P.q2
       · rw [if_neg h2]; exact q9r P.M P.inR P.q2
   · rw [if_neg hk]; exact q9r P.M P.inR P.q2
 · exact qaq P.M P.inR P.q2
 · simp only [q32, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
     List.mem_finRange, true_and, List.mem_flatMap] at hg
   rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
   · exact qel P.M P.inR P.q2
   · exact qes P.M P.inR P.q2 k
   · exact qeo P.M P.inR P.q2 k _ _
 · exact qcx P.M P.inR P.q2
def q5s : q7 :=
 q59 (q16 P.M P.inR P.q2) P.q3k P.q8n
lemma q9a :
   P.q5s =
     q59 (q16 P.M P.inR P.q2) P.q3k
       P.q8n := rfl
end qc
end Computability
end
end PLM49
section PLM50
section
namespace Computability
open Turing
namespace qc
variable {tm : FinTM2} (P : qc tm)
lemma q8q {K PC σ Sym : Type} [DecidableEq K]
   (qb : PC → q3i K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym)
   {S : ℕ} (hL : L.length < S) (j : ℕ) (hj : j < S) :
   (q1x qb k opc v L)[j]? =
     match opc with
     | none => L[j]?
     | some pc =>
       match qb pc with
       | .push k' f _ =>
         if k' = k then (if j = 0 then some (f v) else L[j - 1]?) else L[j]?
       | .pop k' _ _ =>
         if k' = k then (if j + 1 = S then none else L[j + 1]?) else L[j]?
       | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L[j]? := by
 rw [qdy]
 cases opc with
 | none => rfl
 | some pc =>
   dsimp only
   cases qb pc with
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
lemma q4i (base : Fin P.qf → Bool)
   (u v : Fin (q5 P.M) → Fin P.qf) :
   q2x P.M (base ∘ q1t u v) =
     match q9 P.M.C (base ∘ u) with
     | none => decide (q9 P.M.C (base ∘ v) = none)
     | some _ => true := by
 have h0 : (fun i : Fin (q5 P.M) ↦
     (base ∘ q1t u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = base ∘ u :=
   funext fun i ↦ q8h base u v i
 have h1 : (fun i : Fin (q5 P.M) ↦
     (base ∘ q1t u v) ⟨q5 P.M + i.1, Nat.add_lt_add_left i.2 _⟩) = base ∘ v :=
   funext fun i ↦ q7z base u v i
 rw [qak, h0, h1]; simp only
 cases q9 P.M.C (base ∘ u) <;> rfl
lemma q5g (base : Fin P.qf → Bool)
   (u : Fin (q4 P.M) → Fin P.qf)
   (v : Fin (q5 P.M) → Fin P.qf) :
   q30 P.M P.q2 (base ∘ q1t u v) =
     match (qn P.M.nPC P.M.nσ (base ∘ u)).1,
           (qn P.M.nPC P.M.nσ (base ∘ u)).2,
           q9 P.M.C (base ∘ v) with
     | none, some _, some sym => P.q2 sym
     | _, _, _ => false := by
 have h0 : (fun i : Fin (q4 P.M) ↦
     (base ∘ q1t u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = base ∘ u :=
   funext fun i ↦ q8h base u v i
 have h1 : (fun i : Fin (q5 P.M) ↦
     (base ∘ q1t u v) ⟨q4 P.M + i.1, Nat.add_lt_add_left i.2 _⟩) = base ∘ v :=
   funext fun i ↦ q7z base u v i
 rw [qci, h0, h1]; simp only
 rcases qn P.M.nPC P.M.nσ (base ∘ u) with ⟨_ | _, _ | _⟩ <;>
   cases q9 P.M.C (base ∘ v) <;> rfl
lemma q5i (base : Fin P.qf → Bool)
   (t : ℕ) (ht : t < P.T) :
   q3s P.M (base ∘ P.q2k t ht) =
     let c0 := qn P.M.nPC P.M.nσ (base ∘ P.qz t (Nat.le_of_lt ht))
     let hs := q9 P.M.C (base ∘ P.q3d t (Nat.le_of_lt ht))
     let c1 := qn P.M.nPC P.M.nσ (base ∘ P.qz (t + 1) ht)
     match c0.2, c1.2 with
     | some v0, some v1 =>
       let nxt := q1q P.M.qb c0.1 v0 hs
       decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
     | _, _ => false := by
 have h0 : (fun i : Fin (q4 P.M) ↦
     (base ∘ P.q2k t ht) ⟨i.1, by have := i.2; omega⟩) =
     base ∘ P.qz t (Nat.le_of_lt ht) := by
   funext i; simp only [Function.comp_apply, q7v]; rw [dif_pos i.2]
 have h1 : (fun i : Fin (q5 P.M) ↦
     (base ∘ P.q2k t ht) ⟨q4 P.M + i.1, by have := i.2; omega⟩) =
     base ∘ P.q3d t (Nat.le_of_lt ht) := by
   funext i; simp only [Function.comp_apply, q7v]
   rw [dif_neg (by omega), dif_pos (by omega)]
   exact congrArg (base ∘ P.q3d t _) (Fin.ext (by simp))
 have h2 : (fun i : Fin (q4 P.M) ↦
     (base ∘ P.q2k t ht)
       ⟨q4 P.M + q5 P.M + i.1, by have := i.2; omega⟩) =
     base ∘ P.qz (t + 1) ht := by
   funext i; simp only [Function.comp_apply, q7v]
   rw [dif_neg (by omega), dif_neg (by omega)]
   exact congrArg (base ∘ P.qz (t + 1) ht) (Fin.ext (by dsimp only; omega))
 rw [qdf, h0, h1, h2]; simp only
 rcases qn P.M.nPC P.M.nσ (base ∘ P.qz t (Nat.le_of_lt ht)) with ⟨_, _ | _⟩ <;>
   rcases qn P.M.nPC P.M.nσ (base ∘ P.qz (t + 1) ht) with ⟨_, _ | _⟩ <;> rfl
lemma q5e (base : Fin P.qf → Bool)
   (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
   q22 P.M k (base ∘ P.q26 t ht k) =
     let c0 := qn P.M.nPC P.M.nσ (base ∘ P.qz t ht)
     let hs := q9 P.M.C (base ∘ P.q3d t ht)
     let top := q9 P.M.C (base ∘ P.ql t ht k 0 P.q83)
     match c0.1, c0.2 with
     | none, some _ => true
     | some pc, some _ =>
       match P.M.qb pc with
       | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
       | _ => true
     | _, _ => false := by
 have h0 : (fun i : Fin (q4 P.M) ↦
     (base ∘ P.q26 t ht k) ⟨i.1, by have := i.2; omega⟩) =
     base ∘ P.qz t ht := by
   funext i; simp only [Function.comp_apply, q75]; rw [dif_pos i.2]
 have h1 : (fun i : Fin (q5 P.M) ↦
     (base ∘ P.q26 t ht k) ⟨q4 P.M + i.1, by have := i.2; omega⟩) =
     base ∘ P.q3d t ht := by
   funext i; simp only [Function.comp_apply, q75]
   rw [dif_neg (by omega), dif_pos (by omega)]
   exact congrArg (base ∘ P.q3d t ht) (Fin.ext (by simp))
 have h2 : (fun i : Fin (q5 P.M) ↦
     (base ∘ P.q26 t ht k)
       ⟨q4 P.M + q5 P.M + i.1, by have := i.2; omega⟩) =
     base ∘ P.ql t ht k 0 P.q83 := by
   funext i; simp only [Function.comp_apply, q75]
   rw [dif_neg (by omega), dif_neg (by omega)]
   exact congrArg (base ∘ P.ql t ht k 0 P.q83) (Fin.ext (by dsimp only; omega))
 rw [qe2, h0, h1, h2]; simp only
 rcases qn P.M.nPC P.M.nσ (base ∘ P.qz t ht) with ⟨_ | pc, _ | _⟩
 · rfl
 · rfl
 · rfl
 · dsimp only; cases P.M.qb pc <;> rfl
lemma q5j (base : Fin P.qf → Bool)
   (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
   q1o P.M k (j == 0) (j + 1 == P.S) (base ∘ P.q1r t ht k j hj) =
     let c0 := qn P.M.nPC P.M.nσ (base ∘ P.qz t (Nat.le_of_lt ht))
     let left := q9 P.M.C
       (base ∘ P.ql t (Nat.le_of_lt ht) k (j - 1) (by omega))
     let cur := q9 P.M.C (base ∘ P.ql t (Nat.le_of_lt ht) k j hj)
     let right := q9 P.M.C
       (base ∘ P.ql t (Nat.le_of_lt ht) k
         (if j + 1 < P.S then j + 1 else j) (by split_ifs <;> omega))
     let next := q9 P.M.C (base ∘ P.ql (t + 1) ht k j hj)
     match c0.1, c0.2 with
     | none, some _ => decide (next = cur)
     | some pc, some v0 =>
       match P.M.qb pc with
       | .push k' f _ =>
         if k' = k then decide (next = if j == 0 then some (f v0) else left)
         else decide (next = cur)
       | .pop k' _ _ =>
         if k' = k then decide (next = if j + 1 == P.S then none else right)
         else decide (next = cur)
       | _ => decide (next = cur)
     | _, _ => false := by
 have h0 : (fun i : Fin (q4 P.M) ↦
     (base ∘ P.q1r t ht k j hj) ⟨i.1, by have := i.2; omega⟩) =
     base ∘ P.qz t (Nat.le_of_lt ht) := by
   funext i; simp only [Function.comp_apply, q52]; rw [dif_pos i.2]
 have h1 : (fun i : Fin (q5 P.M) ↦
     (base ∘ P.q1r t ht k j hj) ⟨q4 P.M + i.1, by have := i.2; omega⟩) =
     base ∘ P.ql t (Nat.le_of_lt ht) k (j - 1) (by omega) := by
   funext i; simp only [Function.comp_apply, q52]
   rw [dif_neg (by omega), dif_pos (by omega)]
   exact congrArg (base ∘ P.ql t _ k (j - 1) _) (Fin.ext (by simp))
 have h2 : (fun i : Fin (q5 P.M) ↦
     (base ∘ P.q1r t ht k j hj)
       ⟨q4 P.M + q5 P.M + i.1, by have := i.2; omega⟩) =
     base ∘ P.ql t (Nat.le_of_lt ht) k j hj := by
   funext i; simp only [Function.comp_apply, q52]
   rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
   exact congrArg (base ∘ P.ql t _ k j hj) (Fin.ext (by dsimp only; omega))
 have h3 : (fun i : Fin (q5 P.M) ↦
     (base ∘ P.q1r t ht k j hj)
       ⟨q4 P.M + 2 * q5 P.M + i.1, by have := i.2; omega⟩) =
     base ∘ P.ql t (Nat.le_of_lt ht) k (if j + 1 < P.S then j + 1 else j)
       (by split_ifs <;> omega) := by
   funext i; simp only [Function.comp_apply, q52]
   rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
     dif_pos (by omega)]
   exact congrArg (base ∘ P.ql t _ k _ _) (Fin.ext (by dsimp only; omega))
 have h4 : (fun i : Fin (q5 P.M) ↦
     (base ∘ P.q1r t ht k j hj)
       ⟨q4 P.M + 3 * q5 P.M + i.1, by have := i.2; omega⟩) =
     base ∘ P.ql (t + 1) ht k j hj := by
   funext i; simp only [Function.comp_apply, q52]
   rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
     dif_neg (by omega)]
   exact congrArg (base ∘ P.ql (t + 1) ht k j hj) (Fin.ext (by simp))
 rw [qdq, h0, h1, h2, h3, h4]; simp only
 rcases qn P.M.nPC P.M.nσ (base ∘ P.qz t (Nat.le_of_lt ht)) with ⟨_ | pc, _ | _⟩
 · rfl
 · rfl
 · rfl
 · dsimp only; cases P.M.qb pc <;> rfl
lemma q8b {Q : ℕ} (f : ℕ → Option Bool)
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
lemma qcd (base : Fin P.qf → Bool)
   (t : ℕ) (ht0 : t < P.T)
   (h_step : ∀ g ∈ P.q32 t ht0, g.2.1 (base ∘ g.2.2) = true)
   (cfg : q2v (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
   (hlen_t : ∀ k : Fin P.M.nK, (cfg.2.2 k).length < P.S)
   (hctrl_t : qn P.M.nPC P.M.nσ (base ∘ P.qz t (Nat.le_of_lt ht0)) =
     (cfg.1, some cfg.2.1))
   (hcell_t : ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
     q9 P.M.C (base ∘ P.ql t (Nat.le_of_lt ht0) k j hj) =
       (cfg.2.2 k)[j]?) :
   let cfg' := qs P.M.qb cfg
   qn P.M.nPC P.M.nσ (base ∘ P.qz (t + 1) ht0) = (cfg'.1, some cfg'.2.1) ∧
   ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
     q9 P.M.C (base ∘ P.ql (t + 1) ht0 k j hj) = (cfg'.2.2 k)[j]? := by
 let hs_t := q9 P.M.C (base ∘ P.q3d t (Nat.le_of_lt ht0))
 have hctrl_sat : q3s P.M (base ∘ P.q2k t ht0) = true :=
   h_step ⟨2 * q4 P.M + q5 P.M, q3s P.M, P.q2k t ht0⟩
     (by simp [q3p])
 rw [P.q5i base t ht0, hctrl_t] at hctrl_sat
 dsimp only at hctrl_sat
 have hctrl_eq : q1q P.M.qb cfg.1 cfg.2.1 hs_t =
     q1q P.M.qb cfg.1 cfg.2.1 (q48 P.M.qb cfg.1 cfg.2.2) := by
   rcases hcfg1 : cfg.1 with _ | pc
   · rfl
   · have hhead_pc : ∀ k : Fin P.M.nK,
         (match P.M.qb pc with
          | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs_t = (cfg.2.2 k)[0]?) else true
          | _ => true) = true := fun k ↦ by
       have hhd := h_step
         ⟨q4 P.M + 2 * q5 P.M, q22 P.M k,
           P.q26 t (Nat.le_of_lt ht0) k⟩
         (by simp only [q3p, List.cons_append, List.mem_cons, List.mem_append,
               List.mem_map, List.mem_finRange, true_and]; exact Or.inr (Or.inl ⟨k, rfl⟩))
       dsimp only at hhd
       rw [P.q5e base t (Nat.le_of_lt ht0) k,
         hctrl_t, hcfg1, hcell_t k 0 P.q83] at hhd
       exact hhd
     rw [qa9, qa9, qa7]; dsimp only
     rcases hprog : P.M.qb pc with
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
 · rcases hc1 : qn P.M.nPC P.M.nσ (base ∘ P.qz (t + 1) ht0) with ⟨opc1, _ | v1⟩
   · rw [hc1] at hctrl_sat; cases hctrl_sat
   · rw [hc1] at hctrl_sat; dsimp only at hctrl_sat
     rcases of_decide_eq_true hctrl_sat with ⟨hopc1, hv1⟩
     rw [hctrl_eq] at hopc1 hv1
     rw [q82, hopc1, hv1]
 · have hcs := h_step
     ⟨q4 P.M + 4 * q5 P.M, q1o P.M k (j == 0) (j + 1 == P.S),
       P.q1r t ht0 k j hj⟩
     (by simp only [q3p, List.cons_append, List.mem_cons, List.mem_append,
           List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
         exact Or.inr (Or.inr ⟨k, ⟨j, hj⟩, rfl⟩))
   dsimp only at hcs
   rw [P.q5j base t ht0 k j hj, hctrl_t] at hcs
   dsimp only at hcs
   rw [q82]; dsimp only
   rw [q8q P.M.qb k cfg.1 cfg.2.1 (cfg.2.2 k) (hlen_t k) j hj]
   rcases hcfg1 : cfg.1 with _ | pc
   · rw [hcfg1] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
   · rw [hcfg1] at hcs; dsimp only at hcs ⊢
     rcases hprog : P.M.qb pc with
       ⟨k', f, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
     · rw [hprog] at hcs; dsimp only at hcs ⊢
       by_cases hk' : k' = k
       · rw [if_pos hk'] at hcs ⊢
         have hnx := of_decide_eq_true hcs
         by_cases hj0 : j = 0
         · simpa [hj0] using hnx
         · have hnx' : q9 P.M.C (base ∘ P.ql (t + 1) ht0 k j hj) =
               q9 P.M.C
                 (base ∘ P.ql t (Nat.le_of_lt ht0) k (j - 1) (by omega)) := by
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
           have hnx' : q9 P.M.C (base ∘ P.ql (t + 1) ht0 k j hj) =
               q9 P.M.C (base ∘ P.ql t (Nat.le_of_lt ht0) k
                 (if j + 1 < P.S then j + 1 else j) (by rw [if_pos hjlt]; exact hjlt)) := by
             simpa [hjS] using hnx
           simpa [hjS] using hnx'.trans ((hcell_t k (if j + 1 < P.S then j + 1 else j)
             (by rw [if_pos hjlt]; exact hjlt)).trans (by simp [hjlt]))
       · rw [if_neg hk'] at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
     · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
     · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
     · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
     · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
lemma qba (base : Fin P.qf → Bool)
   (hg_mem : ∀ g ∈ P.q3k, g.2.1 (base ∘ g.2.2) = true) :
   ∃ w : List Bool, w.length ≤ P.Q ∧
     let initCfg : q2v (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
       (some P.M.q76, P.M.q8z,
         fun k ↦ if k = P.M.eK tm.k₀ then P.qx ++ w.map P.inR else [])
     let res := (qs P.M.qb)^[P.T] initCfg
     res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
       P.q2 sym = true := by
 have h_initCtrl : q2y P.M (base ∘ P.qz 0 (Nat.zero_le _)) = true :=
   hg_mem ⟨q4 P.M, q2y P.M, P.qz 0 (Nat.zero_le _)⟩
     (by simp [q2q])
 have h_initCell : ∀ (k : Fin P.M.nK) (j : Fin P.S),
     (P.q1g k j.1 j.2).2.1 (base ∘ (P.q1g k j.1 j.2).2.2) = true :=
   fun k j ↦ hg_mem _ (by
     simp only [q2q, List.mem_append, List.mem_flatMap, List.mem_finRange,
       true_and, List.mem_map]
     exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, j, rfl⟩))))
 have h_wblank : ∀ (r : ℕ) (hr : r + 1 < P.Q),
     (P.q3c r hr).2.1 (base ∘ (P.q3c r hr).2.2) = true :=
   fun r hr ↦ hg_mem _ (by
     have hrm : (⟨r, by omega⟩ : Fin (P.Q - 1)) ∈ List.finRange (P.Q - 1) := List.mem_finRange _
     simp only [q2q, List.mem_append, List.mem_pmap]
     exact Or.inl (Or.inl (Or.inr ⟨⟨r, by omega⟩, hrm, rfl⟩)))
 have h_step : ∀ (t : Fin P.T) (g : q3x P.qf), g ∈ P.q32 t.1 t.2 →
     g.2.1 (base ∘ g.2.2) = true := fun t g hg ↦
   hg_mem _ (by
     simp only [q2q, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
     exact Or.inl (Or.inr ⟨t, hg⟩))
 have h_acc : q30 P.M P.q2
     (base ∘ q1t (P.qz P.T le_rfl)
       (P.ql P.T le_rfl (P.M.eK tm.k₁) 0 P.q83)) = true :=
   hg_mem ⟨q4 P.M + q5 P.M, q30 P.M P.q2,
     q1t (P.qz P.T le_rfl) (P.ql P.T le_rfl (P.M.eK tm.k₁) 0 P.q83)⟩
     (by simp [q2q])
 let witOpt (r : ℕ) : Option Bool :=
   if hr : r < P.Q then
     match q9 P.M.C
         (base ∘ P.ql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.qx.length + r)
           (by have := P.hS; omega)) with
     | none => none
     | some c => some (decide (c = P.inR true))
   else none
 let w : List Bool := (List.range P.Q).filterMap witOpt
 have hw_len : w.length ≤ P.Q := (List.length_filterMap_le _ _).trans (by simp)
 have hwit_mono : ∀ r, r + 1 < P.Q → witOpt r = none → witOpt (r + 1) = none := by
   intro r hr h0
   have hwb := h_wblank r hr
   rw [q60] at hwb; dsimp only at hwb
   rw [P.q4i] at hwb
   dsimp only [witOpt] at h0 ⊢
   rw [dif_pos (by omega : r < P.Q)] at h0
   rw [dif_pos hr]
   rcases hcell0 : q9 P.M.C
       (base ∘ P.ql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.qx.length + r)
         (by have := P.hS; omega)) with _ | _
   · rw [hcell0] at hwb
     rw [of_decide_eq_true hwb]
   · rw [hcell0] at h0; cases h0
 have hwit_cell : ∀ (r : ℕ) (hr : r < P.Q) (hj : P.qx.length + r < P.S),
     (w.map P.inR)[r]? =
       q9 P.M.C (base ∘ P.ql 0 (Nat.zero_le _) (P.M.eK tm.k₀)
         (P.qx.length + r) hj) := by
   intro r hr hj
   rw [List.getElem?_map, q8b witOpt hwit_mono r hr]
   have hwc := h_initCell (P.M.eK tm.k₀) ⟨P.qx.length + r, hj⟩
   rw [q3e] at hwc; dsimp only at hwc
   rw [if_pos rfl, dif_neg (by omega), if_pos (by omega)] at hwc
   dsimp only at hwc; rw [q7i] at hwc
   dsimp only [witOpt]; rw [dif_pos hr]
   rcases hcell : q9 P.M.C
       (base ∘ P.ql 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.qx.length + r) hj) with _ | c
   · rfl
   · rw [hcell] at hwc
     rcases of_decide_eq_true hwc with rfl | rfl
     · simp [P.qbu.ne Bool.false_ne_true]
     · simp
 let initCfg : q2v (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
   (some P.M.q76, P.M.q8z,
     fun k ↦ if k = P.M.eK tm.k₀ then P.qx ++ w.map P.inR else [])
 have hsim : ∀ (t : ℕ) (ht : t ≤ P.T),
     let cfg := (qs P.M.qb)^[t] initCfg
     qn P.M.nPC P.M.nσ (base ∘ P.qz t ht) = (cfg.1, some cfg.2.1) ∧
     ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
       q9 P.M.C (base ∘ P.ql t ht k j hj) = (cfg.2.2 k)[j]? := by
   intro t; induction t with
   | zero =>
     intro ht0
     rw [q93] at h_initCtrl
     refine ⟨of_decide_eq_true h_initCtrl, fun k j hj ↦ ?_⟩
     have hic := h_initCell k ⟨j, hj⟩
     rw [q3e] at hic; dsimp only [initCfg, Function.iterate_zero_apply] at hic ⊢
     by_cases hk : k = P.M.eK tm.k₀
     · subst hk
       rw [if_pos rfl] at hic ⊢
       by_cases h1 : j < P.qx.length
       · rw [dif_pos h1] at hic; dsimp only at hic; rw [q3v] at hic
         rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
         exact of_decide_eq_true hic
       · rw [dif_neg h1] at hic
         by_cases h2 : j < P.qx.length + P.Q
         · rw [List.getElem?_append_right (by omega)]
           have hr : j - P.qx.length < P.Q := by omega
           have hjeq : P.qx.length + (j - P.qx.length) = j := by omega
           have hw' := hwit_cell (j - P.qx.length) hr (by omega)
           have hwires : P.ql 0 (Nat.zero_le P.T) (P.M.eK tm.k₀)
               (P.qx.length + (j - P.qx.length)) (by omega) =
               P.ql 0 ht0 (P.M.eK tm.k₀) j hj := by
             funext i; exact Fin.ext (by simp [qfi, hjeq])
           rw [hwires] at hw'
           exact hw'.symm
         · rw [if_neg h2] at hic; dsimp only at hic; rw [q3v] at hic
           rw [List.getElem?_eq_none (by simp; omega)]
           exact of_decide_eq_true hic
     · rw [if_neg hk] at hic ⊢; dsimp only at hic; rw [q3v] at hic
       simp only [List.getElem?_nil]
       exact of_decide_eq_true hic
   | succ t ih =>
     intro ht
     obtain ⟨hctrl_t, hcell_t⟩ := ih (Nat.le_of_lt ht)
     have hlen_t : ∀ k : Fin P.M.nK, (((qs P.M.qb)^[t] initCfg).2.2 k).length < P.S :=
       fun k ↦ by
         have h1 := q6e P.M.qb initCfg t k
         have h0 : (initCfg.2.2 k).length ≤ P.qx.length + P.Q := by
           dsimp only [initCfg]; split_ifs <;> simp; omega
         have := P.hS; omega
     simpa only [Function.iterate_succ_apply'] using
       P.qcd base t ht (h_step ⟨t, ht⟩)
         ((qs P.M.qb)^[t] initCfg) hlen_t hctrl_t hcell_t
 obtain ⟨hctrl_T, hcell_T⟩ := hsim P.T le_rfl
 refine ⟨w, hw_len, ?_⟩
 rw [P.q5g, hctrl_T, hcell_T (P.M.eK tm.k₁) 0 P.q83] at h_acc
 dsimp only at h_acc ⊢
 rcases hres1 : ((qs P.M.qb)^[P.T] initCfg).1 with _ | _
 · rw [hres1] at h_acc
   rcases hhd : (((qs P.M.qb)^[P.T] initCfg).2.2 (P.M.eK tm.k₁))[0]? with _ | sym
   · rw [hhd] at h_acc; cases h_acc
   · rw [hhd] at h_acc
     exact ⟨rfl, sym, by rwa [List.head?_eq_getElem?], h_acc⟩
 · rw [hres1] at h_acc; cases h_acc
def q3t
   (cfgAt : ℕ → q2v (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
   (u : ℕ) : Bool :=
 let t := u / P.qo
 let r := u % P.qo
 let cfg := cfgAt t
 if hr1 : r < q4 P.M then
   q3w P.M.nPC P.M.nσ cfg.1 cfg.2.1 ⟨r, hr1⟩
 else if hr2 : r < q4 P.M + q5 P.M then
   q2e P.M.C (q48 P.M.qb cfg.1 cfg.2.2)
     ⟨r - q4 P.M, by rw [qbx] at hr2; omega⟩
 else
   let rem := r - (q4 P.M + q5 P.M)
   let kj := rem / q5 P.M
   let b := rem % q5 P.M
   let k := kj / P.S
   let j := kj % P.S
   if hk : k < P.M.nK then
     q2e P.M.C ((cfg.2.2 ⟨k, hk⟩)[j]?) ⟨b, Nat.mod_lt _ (qaj _)⟩
   else false
def q6r
   (cfgAt : ℕ → q2v (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
   (u : Fin P.qf) : Bool :=
 P.q3t cfgAt u.1
lemma qa0 : 0 < P.qo := by
 have := qaj (P.M.C + 1)
 rw [q6o, qbx]
 omega
lemma q2s
   (cfgAt : ℕ → q2v (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
   (t : ℕ) (ht : t ≤ P.T) :
   P.q6r cfgAt ∘ P.qz t ht =
     q3w P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1 := by
 funext i
 have hi_rs : i.1 < P.qo := by have := i.2; rw [q6o]; omega
 change P.q3t cfgAt (t * P.qo + i.1) = _
 dsimp only [q3t]
 have hdiv : (t * P.qo + i.1) / P.qo = t := by
   rw [Nat.mul_comm, Nat.mul_add_div P.qa0, Nat.div_eq_of_lt hi_rs, Nat.add_zero]
 have hmod : (t * P.qo + i.1) % P.qo = i.1 := by
   rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
 simp only [hdiv, hmod, i.2, ↓reduceDIte]
lemma q7k
   (cfgAt : ℕ → q2v (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
   (t : ℕ) (ht : t ≤ P.T) :
   P.q6r cfgAt ∘ P.q3d t ht =
     q2e P.M.C (q48 P.M.qb (cfgAt t).1 (cfgAt t).2.2) := by
 funext i
 have hi_rs : q4 P.M + i.1 < P.qo := by have := i.2; rw [q6o]; omega
 change P.q3t cfgAt (t * P.qo + q4 P.M + i.1) = _
 dsimp only [q3t]
 have hdiv : (t * P.qo + q4 P.M + i.1) / P.qo = t := by
   rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div P.qa0, Nat.div_eq_of_lt hi_rs,
     Nat.add_zero]
 have hmod : (t * P.qo + q4 P.M + i.1) % P.qo = q4 P.M + i.1 := by
   rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
 simp only [hdiv, hmod, show ¬ (q4 P.M + i.1 < q4 P.M) by omega,
   Nat.add_lt_add_left i.2 (q4 P.M), ↓reduceDIte]
 exact congrArg (q2e P.M.C _) (Fin.ext (by simp))
lemma q15
   (cfgAt : ℕ → q2v (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
   (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
   P.q6r cfgAt ∘ P.ql t ht k j hj =
     q2e P.M.C (((cfgAt t).2.2 k)[j]?) := by
 funext i
 have hkj : k.1 * P.S + j < P.M.nK * P.S := by
   calc k.1 * P.S + j < k.1 * P.S + P.S := Nat.add_lt_add_left hj _
     _ = (k.1 + 1) * P.S := by rw [Nat.succ_mul]
     _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ k.2
 have hkjb : (k.1 * P.S + j) * q5 P.M + i.1 < P.M.nK * P.S * q5 P.M := by
   calc (k.1 * P.S + j) * q5 P.M + i.1
       < (k.1 * P.S + j) * q5 P.M + q5 P.M := Nat.add_lt_add_left i.2 _
     _ = (k.1 * P.S + j + 1) * q5 P.M := by rw [Nat.succ_mul]
     _ ≤ P.M.nK * P.S * q5 P.M := Nat.mul_le_mul_right _ hkj
 let off := q4 P.M + q5 P.M + ((k.1 * P.S + j) * q5 P.M + i.1)
 have hoff_rs : off < P.qo := by dsimp only [off]; rw [q6o]; omega
 change P.q3t cfgAt
   (t * P.qo + q4 P.M + q5 P.M + (k.1 * P.S + j) * q5 P.M + i.1) = _
 have hval : t * P.qo + q4 P.M + q5 P.M +
     (k.1 * P.S + j) * q5 P.M + i.1 = t * P.qo + off := by dsimp only [off]; omega
 rw [hval]
 dsimp only [q3t]
 have hdiv : (t * P.qo + off) / P.qo = t := by
   rw [Nat.mul_comm, Nat.mul_add_div P.qa0, Nat.div_eq_of_lt hoff_rs, Nat.add_zero]
 have hmod : (t * P.qo + off) % P.qo = off := by
   rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_rs]
 have hrem : off - (q4 P.M + q5 P.M) = (k.1 * P.S + j) * q5 P.M + i.1 := by
   dsimp only [off]; omega
 have hbSym_pos : 0 < q5 P.M := qaj _
 have hdiv1 : ((k.1 * P.S + j) * q5 P.M + i.1) / q5 P.M = k.1 * P.S + j := by
   rw [Nat.mul_comm _ (q5 P.M), Nat.mul_add_div hbSym_pos, Nat.div_eq_of_lt i.2,
     Nat.add_zero]
 have hmod1 : ((k.1 * P.S + j) * q5 P.M + i.1) % q5 P.M = i.1 := by
   rw [Nat.mul_comm _ (q5 P.M), Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
 have hdiv2 : (k.1 * P.S + j) / P.S = k.1 := by
   rw [Nat.mul_comm k.1 P.S, Nat.mul_add_div P.q83, Nat.div_eq_of_lt hj, Nat.add_zero]
 have hmod2 : (k.1 * P.S + j) % P.S = j := by
   rw [Nat.mul_comm k.1 P.S, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
 have hk_eq : (⟨k.1, k.2⟩ : Fin P.M.nK) = k := Fin.ext rfl
 simp only [hdiv, hmod, show ¬ (off < q4 P.M) by dsimp only [off]; omega,
   show ¬ (off < q4 P.M + q5 P.M) by dsimp only [off]; omega, ↓reduceDIte,
   hrem, hdiv1, hmod1, hdiv2, hmod2, k.2, hk_eq]
lemma qbe (w : List Bool) (hw_len : w.length ≤ P.Q)
   (t : Fin P.T) (g : q3x P.qf) (hg : g ∈ P.q32 t.1 t.2) :
   let initCfg : q2v (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
     (some P.M.q76, P.M.q8z,
       fun k ↦ if k = P.M.eK tm.k₀ then P.qx ++ w.map P.inR else [])
   let cfgAt := fun s ↦ (qs P.M.qb)^[s] initCfg
   g.2.1 (P.q6r cfgAt ∘ g.2.2) = true := by
 intro initCfg cfgAt
 simp only [q3p, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
   List.mem_finRange, true_and, List.mem_flatMap] at hg
 rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
 · dsimp only
   rw [P.q5i, P.q2s, P.q7k,
     P.q2s, q1y, qk,
     q1y]
   have hstep : cfgAt (t.1 + 1) = qs P.M.qb (cfgAt t.1) :=
     Function.iterate_succ_apply' _ t.1 initCfg
   rw [hstep, q82]; simp
 · dsimp only
   rw [P.q5e, P.q2s, P.q7k,
     P.q15, q1y, qk,
     qk, qa7]
   rcases hpc : (cfgAt t.1).1 with _ | pc
   · rfl
   · dsimp only
     rcases P.M.qb pc with ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
     · rfl
     · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
     · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
     · rfl
     · rfl
     · rfl
     · rfl
 · dsimp only
   rw [P.q5j, P.q2s, P.q15,
     P.q15, P.q15, P.q15,
     q1y, qk,
     qk, qk,
     qk]
   have hlen_t : ((cfgAt t.1).2.2 k).length < P.S := by
     dsimp only [cfgAt]
     have h1 := q6e P.M.qb initCfg t.1 k
     have h0 : (initCfg.2.2 k).length ≤ P.qx.length + P.Q := by
       dsimp only [initCfg]; split_ifs <;> simp; omega
     have := P.hS; have := t.2; omega
   have hstep : (cfgAt (t.1 + 1)).2.2 k =
       q1x P.M.qb k (cfgAt t.1).1 (cfgAt t.1).2.1 ((cfgAt t.1).2.2 k) := by
     dsimp only [cfgAt]
     rw [Function.iterate_succ_apply', q82]
   rw [hstep, q8q P.M.qb k (cfgAt t.1).1 (cfgAt t.1).2.1
     ((cfgAt t.1).2.2 k) hlen_t j.1 j.2]
   rcases hpc : (cfgAt t.1).1 with _ | pc
   · simp
   · dsimp only
     rcases P.M.qb pc with ⟨k', _, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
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
theorem q7y :
   P.q5s.IsSatisfiable ↔
     ∃ w : List Bool, w.length ≤ P.Q ∧
       let initCfg : q2v (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
         (some P.M.q76, P.M.q8z,
           fun k ↦ if k = P.M.eK tm.k₀ then P.qx ++ w.map P.inR else [])
       let res := (qs P.M.qb)^[P.T] initCfg
       res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
         P.q2 sym = true := by
 rw [q9a, q8e]
 refine ⟨fun ⟨base, hbase⟩ ↦ P.qba base hbase, ?_⟩
 rintro ⟨w, hw_len, hpc_T, sym, hhead_T, hacc_sym⟩
 let initCfg : q2v (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
   (some P.M.q76, P.M.q8z,
     fun k ↦ if k = P.M.eK tm.k₀ then P.qx ++ w.map P.inR else [])
 let cfgAt (t : ℕ) := (qs P.M.qb)^[t] initCfg
 refine ⟨P.q6r cfgAt, fun g hg ↦ ?_⟩
 simp only [q2q, List.mem_append, List.mem_singleton, List.mem_flatMap,
   List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
 rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
 · dsimp only; rw [q93]
   rw [P.q2s cfgAt 0 (Nat.zero_le _), q1y]
   simp [cfgAt, initCfg]
 · rw [q3e]; dsimp only
   by_cases hk : k = P.M.eK tm.k₀
   · rw [if_pos hk]
     have hstk0 : (cfgAt 0).2.2 k = P.qx ++ w.map P.inR := by simp [cfgAt, initCfg, hk]
     by_cases hj_in : j.1 < P.qx.length
     · rw [dif_pos hj_in]; dsimp only; rw [q3v]
       rw [P.q15 cfgAt 0 (Nat.zero_le _) k j.1 j.2,
         qk, hstk0,
         List.getElem?_append_left hj_in, List.getElem?_eq_getElem hj_in]
       simp
     · rw [dif_neg hj_in]
       by_cases hj_w : j.1 < P.qx.length + P.Q
       · rw [if_pos hj_w]; dsimp only; rw [q7i]
         rw [P.q15 cfgAt 0 (Nat.zero_le _) k j.1 j.2,
           qk, hstk0,
           List.getElem?_append_right (by omega), List.getElem?_map]
         rcases w[j.1 - P.qx.length]? with _ | (_ | _) <;> simp
       · rw [if_neg hj_w]; dsimp only; rw [q3v]
         rw [P.q15 cfgAt 0 (Nat.zero_le _) k j.1 j.2,
           qk, hstk0, List.getElem?_eq_none (by simp; omega)]
         simp
   · rw [if_neg hk]; dsimp only; rw [q3v]
     rw [P.q15 cfgAt 0 (Nat.zero_le _) k j.1 j.2,
       qk]
     simp [cfgAt, initCfg, hk]
 · rw [q60]; dsimp only
   rw [P.q4i, P.q15,
     P.q15, qk,
     qk]
   have hstk0 : (cfgAt 0).2.2 (P.M.eK tm.k₀) = P.qx ++ w.map P.inR := by
     simp [cfgAt, initCfg]
   rw [hstk0]
   rcases hprev : (P.qx ++ w.map P.inR)[P.qx.length + r.1]? with _ | _
   · have hlen_le := List.getElem?_eq_none_iff.mp hprev
     have hnext : (P.qx ++ w.map P.inR)[P.qx.length + (r.1 + 1)]? = none :=
       List.getElem?_eq_none (by omega)
     rw [hnext]; rfl
   · rfl
 · exact P.qbe w hw_len t g hg
 · dsimp only
   rw [P.q5g, P.q2s, P.q15,
     q1y, qk]
   rw [List.head?_eq_getElem?] at hhead_T
   dsimp only [cfgAt]
   rw [hpc_T, hhead_T]; exact hacc_sym
end qc
end Computability
end
end PLM50
section PLM51
section
namespace Computability
open Turing
lemma q2n {α β : Type*} (L₁ L₂ : List α) (k : ℕ)
   (f : α × ℕ → List β) :
   ((L₁ ++ L₂).zipIdx k).flatMap f =
     (L₁.zipIdx k).flatMap f ++ (L₂.zipIdx (k + L₁.length)).flatMap f := by
 rw [List.zipIdx_append, List.flatMap_append]
lemma qdx {α : Type*} (g : ℕ → α) (m s k : ℕ) :
   (((List.range m).map (fun i ↦ g (s + i))).zipIdx k) =
     (List.range m).map (fun i ↦ (g (s + i), k + i)) := by
 refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
 simp
lemma q71 {α β : Type*} {n : ℕ} (f : (i : ℕ) → i < n → α)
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
   rw [hpmap, qdx fTot (m + 1) 0 k, List.flatMap_map]
   refine List.flatMap_congr fun i hi ↦ ?_
   have hi' : i < m + 1 := List.mem_range.mp hi
   simp only [Nat.zero_add, fTot, dif_pos hi']
   exact hFG i hi'
lemma q3o {α β : Type*} {n : ℕ} (f : Fin n → α)
   (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
   (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩, k + i) = G i) :
   (((List.finRange n).map f).zipIdx k).flatMap F = (List.range n).flatMap G := by
 have heq : (List.finRange n).map f =
     (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩) (fun _ h ↦ List.mem_range.mp h) :=
   List.ext_getElem (by simp) fun i _ _ ↦ by simp
 rw [heq]
 exact q71 (fun i hi ↦ f ⟨i, hi⟩) _ k F G hFG
lemma q9e {α β : Type*} {n : ℕ} {P : Fin n → Prop}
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
 exact q71 _ _ k F G hFG
lemma q3j {α β : Type*} {n c : ℕ}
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
     rw [List.flatMap_cons, q2n, hlen x, ih (k₀ + c),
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
lemma q81 {α β : Type*} {n c : ℕ}
   (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
   (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
   (hG : ∀ (t : ℕ) (ht : t < n), ((f ⟨t, ht⟩).zipIdx (k + t * c)).flatMap F = G t) :
   (((List.finRange n).flatMap f).zipIdx k).flatMap F = (List.range n).flatMap G := by
 rw [q3j f hlen k F, List.flatMap_def, List.flatMap_def]
 congr 1
 exact List.ext_getElem (by simp) fun t h1 _ ↦ by
   have ht : t < n := by simpa using h1
   simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
   exact hG t ht
lemma q2t {α β : Type*} (L : List α) (f : α → List β) (c : ℕ)
   (hf : ∀ a ∈ L, (f a).length = c) : (L.flatMap f).length = L.length * c := by
 induction L with
 | nil => simp
 | cons a as ih =>
   rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
     ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul]
   omega
def q12 {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
   (M : qj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
   (hinR : Function.Injective inR) (q2 : Fin M.C → Bool)
   (q pTime : Polynomial ℕ) (x : α) : qc tm where
 M := M
 inR := inR
 qbu := hinR
 q2 := q2
 qx := (ea x).map inL
 Q := q.eval (ea x).length
 T := M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length)
 S := (ea x).length + q.eval (ea x).length +
   M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
 hS := by simp only [List.length_map]; exact le_rfl
@[simp] lemma q4b {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
   (M : qj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
   (hinR : Function.Injective inR) (q2 : Fin M.C → Bool)
   (q pTime : Polynomial ℕ) (x : α) :
   (q12 ea M inL inR hinR q2 q pTime x).M = M := rfl
@[simp] lemma qfr {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
   (M : qj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
   (hinR : Function.Injective inR) (q2 : Fin M.C → Bool)
   (q pTime : Polynomial ℕ) (x : α) :
   (q12 ea M inL inR hinR q2 q pTime x).inR = inR := rfl
@[simp] lemma qd9 {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
   (M : qj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
   (hinR : Function.Injective inR) (q2 : Fin M.C → Bool)
   (q pTime : Polynomial ℕ) (x : α) :
   (q12 ea M inL inR hinR q2 q pTime x).q2 = q2 := rfl
@[simp] lemma q69 {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
   (M : qj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
   (hinR : Function.Injective inR) (q2 : Fin M.C → Bool)
   (q pTime : Polynomial ℕ) (x : α) :
   (q12 ea M inL inR hinR q2 q pTime x).qx = (ea x).map inL := rfl
@[simp] lemma qgk {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
   (M : qj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
   (hinR : Function.Injective inR) (q2 : Fin M.C → Bool)
   (q pTime : Polynomial ℕ) (x : α) :
   (q12 ea M inL inR hinR q2 q pTime x).Q = q.eval (ea x).length := rfl
@[simp] lemma qgl {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
   (M : qj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
   (hinR : Function.Injective inR) (q2 : Fin M.C → Bool)
   (q pTime : Polynomial ℕ) (x : α) :
   (q12 ea M inL inR hinR q2 q pTime x).T =
     M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) := rfl
@[simp] lemma qgj {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
   (M : qj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
   (hinR : Function.Injective inR) (q2 : Fin M.C → Bool)
   (q pTime : Polynomial ℕ) (x : α) :
   (q12 ea M inL inR hinR q2 q pTime x).S =
     (ea x).length + q.eval (ea x).length +
       M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1 := rfl
section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
lemma qeb [Finite αΓ] [Finite βΓ] :
   q1 (q6 ea eb) ea Prod.fst := q3f ea eb
lemma qea [Finite αΓ] [Finite βΓ] :
   q1 (q6 ea eb) eb Prod.snd := q3b ea eb
lemma qh [Finite αΓ] (b : β) :
   q1 ea eb (fun _ ↦ b) := q2z ea eb b
lemma qv {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x ↦ f x + g x) :=
 (hf.prodMk hg).comp q38
lemma q1n {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x ↦ f x * g x) :=
 (hf.prodMk hg).comp q28
lemma psub' {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x ↦ f x - g x) :=
 (hf.prodMk hg).comp q37
lemma qjk {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea encodeBool (fun x ↦ decide (f x < g x)) :=
 (hf.prodMk hg).comp q49
lemma qji {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea encodeBool (fun x ↦ decide (f x = g x)) :=
 (hf.prodMk hg).comp q3a
lemma qaw {f g : α → List Bool} (hf : q1 ea id f)
   (hg : q1 ea id g) :
   q1 ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
 (hf.prodMk hg).comp q21
noncomputable def q1a {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
   List (q2c arity) :=
 (qd R).1
lemma qcc {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
   q1a R = (qd R).1 := rfl
lemma q55 [Finite αΓ] {arity : ℕ} (R : (Fin arity → Bool) → Bool)
   (wires : Fin arity → α → ℕ) (auxBase : α → ℕ)
   (hw : ∀ i, q1 ea q3 (wires i))
   (ha : q1 ea q3 auxBase) :
   q1 ea (id : List Bool → List Bool)
     (fun x ↦ q11 (q1a R) (fun i ↦ wires i x) (auxBase x)) :=
 q80 (q1a R) wires auxBase hw ha
lemma q9m [Finite αΓ] :
   ∀ {m : ℕ} (f : Fin m → α → List Bool),
     (∀ k, q1 ea (id : List Bool → List Bool) (f k)) →
     q1 ea (id : List Bool → List Bool)
       (fun x ↦ (List.finRange m).flatMap fun k ↦ f k x)
 | 0, _, _ => qh []
 | _ + 1, f, hf =>
   (qaw (hf 0) (q9m (fun k ↦ f k.succ) (fun k ↦ hf k.succ))).of_eq fun _ ↦ by
     rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
def q90 {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
   (r : ℕ) → r ≤ C → α → List Bool
 | 0, _, _ => []
 | r + 1, hr, x =>
   if pred ⟨r, hr⟩ x then branch ⟨r, hr⟩ x else q90 pred branch r (Nat.le_of_lt hr) x
lemma qbw {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
   ∀ (r : ℕ) (hr : r ≤ C) (x : α) (c : Fin C),
     c.1 < r → (∀ c' : Fin C, pred c' x = decide (c = c')) →
     q90 pred branch r hr x = branch c x
 | 0, _, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
 | r + 1, hr, x, c, hc, hpred => by
   dsimp only [q90]; rw [hpred ⟨r, hr⟩]
   by_cases hcr : c = ⟨r, hr⟩
   · subst hcr; simp
   · have hne : c.1 ≠ r := fun hv ↦ hcr (Fin.ext hv)
     rw [if_neg (by simp [hcr])]
     exact qbw pred branch r (Nat.le_of_lt hr) x c (by omega) hpred
lemma qdb [Finite αΓ] {C : ℕ} (pred : Fin C → α → Bool)
   (branch : Fin C → α → List Bool)
   (hpred : ∀ c, q1 ea encodeBool (pred c))
   (hbr : ∀ c, q1 ea (id : List Bool → List Bool) (branch c)) :
   ∀ (r : ℕ) (hr : r ≤ C),
     q1 ea (id : List Bool → List Bool) (q90 pred branch r hr)
 | 0, _ => qh []
 | r + 1, hr =>
   q1.ite (hpred ⟨r, hr⟩) (hbr ⟨r, hr⟩)
     (qdb pred branch hpred hbr r (Nat.le_of_lt hr))
end LocalCombinators
section TableauPolyTime
lemma qap {tm : FinTM2} (P : qc tm) :
   P.q3k.length =
     1 + P.M.nK * P.S + (P.Q - 1) + P.T * (1 + P.M.nK + P.M.nK * P.S) + 1 := by
 have hcell : ∀ k : Fin P.M.nK,
     ((List.finRange P.S).map fun j ↦ P.q1g k j.1 j.2).length = P.S := by simp
 have hstep : ∀ t : Fin P.T, (P.q32 t.1 t.2).length = 1 + P.M.nK + P.M.nK * P.S := by
   intro t
   rw [qc.q3p, List.cons_append, List.length_cons, List.length_append,
     List.length_map, List.length_finRange,
     q2t _ _ P.S (fun _ _ ↦ by simp), List.length_finRange]
   omega
 rw [qc.q2q, List.length_append, List.length_append,
   List.length_append, List.length_append, List.length_singleton, List.length_singleton,
   q2t _ _ P.S (fun k _ ↦ hcell k), List.length_finRange,
   List.length_pmap, List.length_finRange,
   q2t _ _ (1 + P.M.nK + P.M.nK * P.S) (fun t _ ↦ hstep t),
   List.length_finRange]
noncomputable def q2g {N₀ : ℕ} (B : ℕ) (p : q3x N₀ × ℕ) : List Bool :=
 q11 (q1a p.1.2.1) (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)
variable {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) {tm : FinTM2}
 (M : qj tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
 (hinR : Function.Injective inR) (q2 : Fin M.C → Bool)
 (q pTime : Polynomial ℕ)
abbrev vP (x : α) : qc tm :=
 q12 ea M inL inR hinR q2 q pTime x
lemma q6n :
   q1 ea q3 (fun x ↦ (vP ea M inL inR hinR q2 q pTime x).Q) :=
 q4s ea q
lemma q85 :
   q1 ea q3 (fun x ↦ (vP ea M inL inR hinR q2 q pTime x).T) :=
 (q1n (qh M.maxDepth)
   (q4s ea (pTime.comp (Polynomial.X + q)))).of_eq fun x ↦ by
     simp [vP, Polynomial.eval_comp]
lemma q6q :
   q1 ea q3 (fun x ↦ (vP ea M inL inR hinR q2 q pTime x).S) :=
 qv (qv (qv (q1u ea)
   (q6n ea M inL inR hinR q2 q pTime))
   (q85 ea M inL inR hinR q2 q pTime)) (qh 1)
lemma q4p :
   q1 ea q3
     (fun x ↦ (vP ea M inL inR hinR q2 q pTime x).qo) :=
 (qv (qh (q4 M + q5 M))
   (q1n (q1n (qh M.nK) (q6q ea M inL inR hinR q2 q pTime))
     (qh (q5 M)))).of_eq fun x ↦ by
       rw [qc.q6o]; simp [vP]
lemma q4a :
   q1 ea q3
     (fun x ↦ (vP ea M inL inR hinR q2 q pTime x).qf) :=
 (q1n (qv (q85 ea M inL inR hinR q2 q pTime) (qh 1))
   (q4p ea M inL inR hinR q2 q pTime)).of_eq fun x ↦ by
     rw [qc.qe4]
lemma qbj {tm : FinTM2} (P : qc tm)
   (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
   (hk : k = P.M.eK tm.k₀) (hj1 : j < P.qx.length) :
   P.q1g k j hj =
     ⟨q5 P.M, q1b P.M (some (P.qx[j]'hj1)),
       P.ql 0 (Nat.zero_le _) k j hj⟩ := by
 rw [qc.q3e]; dsimp only
 rw [if_pos hk, dif_pos hj1]
lemma qbf {tm : FinTM2} (P : qc tm)
   (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
   (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.qx.length)
   (hj2 : j < P.qx.length + P.Q) :
   P.q1g k j hj =
     ⟨q5 P.M, q35 P.M P.inR,
       P.ql 0 (Nat.zero_le _) k j hj⟩ := by
 rw [qc.q3e]; dsimp only
 rw [if_pos hk, dif_neg hj1, if_pos hj2]
lemma qae {tm : FinTM2} (P : qc tm)
   (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
   (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.qx.length)
   (hj2 : ¬ j < P.qx.length + P.Q) :
   P.q1g k j hj =
     ⟨q5 P.M, q1b P.M none,
       P.ql 0 (Nat.zero_le _) k j hj⟩ := by
 rw [qc.q3e]; dsimp only
 rw [if_pos hk, dif_neg hj1, if_neg hj2]
lemma qac {tm : FinTM2} (P : qc tm)
   (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) (hk : k ≠ P.M.eK tm.k₀) :
   P.q1g k j hj =
     ⟨q5 P.M, q1b P.M none,
       P.ql 0 (Nat.zero_le _) k j hj⟩ := by
 rw [qc.q3e]; dsimp only
 rw [if_neg hk]
lemma qet :
   q1 ea (id : List Bool → List Bool) fun x ↦
     ((((List.finRange M.nK).flatMap fun k ↦
       (List.finRange (vP ea M inL inR hinR q2 q pTime x).S).map fun j ↦
         (vP ea M inL inR hinR q2 q pTime x).q1g k j.1 j.2).zipIdx 1).flatMap
       (q2g (q16 M inR q2))) := by
 let B := q16 M inR q2
 have hn : q1 ea q3 (fun x ↦ (ea x).length) :=
   q1u ea
 have hQ := q6n ea M inL inR hinR q2 q pTime
 have hS := q6q ea M inL inR hinR q2 q pTime
 have hN0 := q4a ea M inL inR hinR q2 q pTime
 refine (q9m (m := M.nK)
   (fun k x ↦ (((List.finRange (vP ea M inL inR hinR q2 q pTime x).S).map fun j ↦
     (vP ea M inL inR hinR q2 q pTime x).q1g k j.1 j.2).zipIdx
     (1 + k.1 * (vP ea M inL inR hinR q2 q pTime x).S)).flatMap (q2g B))
   fun k ↦ ?_).of_eq fun x ↦
   (q3j (n := M.nK)
     (c := (vP ea M inL inR hinR q2 q pTime x).S)
     (fun k : Fin M.nK ↦ (List.finRange (vP ea M inL inR hinR q2 q pTime x).S).map fun j ↦
       (vP ea M inL inR hinR q2 q pTime x).q1g k j.1 j.2)
     (fun _ ↦ by rw [List.length_map, List.length_finRange]) 1 (q2g B)).symm
 let eaJ := q6 ea q3
 have hx : q1 eaJ ea Prod.fst := qeb
 have hj : q1 eaJ q3 Prod.snd := qea
 let cellWire (p : α × ℕ) (i : Fin (q5 M)) : ℕ :=
   (vP ea M inL inR hinR q2 q pTime p.1).q2m 0 k.1 p.2 i.1
 have hwCell (i : Fin (q5 M)) :
     q1 eaJ q3 (fun p : α × ℕ ↦ cellWire p i) :=
   (qv (qh (q4 M + q5 M))
     (qv (q1n (qv (q1n (qh k.1) (hx.comp hS)) hj)
       (qh (q5 M))) (qh i.1))).of_eq fun ⟨x, j⟩ ↦ by
         dsimp only [cellWire]
         rw [qc.q7w]; simp [vP]; omega
 let auxSlot (p : α × ℕ) : ℕ :=
   (vP ea M inL inR hinR q2 q pTime p.1).qf +
     (1 + k.1 * (vP ea M inL inR hinR q2 q pTime p.1).S + p.2) * B
 have haux : q1 eaJ q3 auxSlot :=
   qv (hx.comp hN0)
     (q1n (qv (qv (qh 1) (q1n (qh k.1) (hx.comp hS))) hj) (qh B))
 have hNone := q55 (q1b M none) (fun i p ↦ cellWire p i) auxSlot hwCell haux
 have hWit := q55 (q35 M inR) (fun i p ↦ cellWire p i) auxSlot hwCell haux
 have hInputSym : q1 eaJ (id : List Bool → List Bool)
     (fun p : α × ℕ ↦
       q90 (fun c q0 ↦ ((ea q0.1).map (fun a ↦ decide (inL a = c))).getD q0.2 false)
         (fun c q0 ↦ q11 (q1a (q1b M (some c)))
           (fun i ↦ cellWire q0 i) (auxSlot q0))
         M.C le_rfl p) := by
   refine qdb _ _ (fun c ↦ ?_)
     (fun c ↦ q55 (q1b M (some c)) (fun i p ↦ cellWire p i) auxSlot hwCell
       haux) M.C le_rfl
   have hmap : q1 ea (id : List Bool → List Bool)
       (fun x ↦ (ea x).map (fun a ↦ decide (inL a = c))) :=
     ((q1f (id : List αΓ → List αΓ)).comp
       (q42 (fun a : αΓ ↦ decide (inL a = c)))).q73 fun _ ↦ rfl
   exact ((hx.comp hmap).prodMk hj).comp q43
 have hBody := q1.ite (qh (decide (k = M.eK tm.k₀)))
   (q1.ite (qjk hj (hx.comp hn)) hInputSym
     (q1.ite (qjk hj (qv (hx.comp hn) (hx.comp hQ))) hWit hNone))
   hNone
 refine (hS.q5p hBody).of_eq fun x ↦ ?_
 symm
 refine q3o
   (fun j : Fin (vP ea M inL inR hinR q2 q pTime x).S ↦
     (vP ea M inL inR hinR q2 q pTime x).q1g k j.1 j.2)
   (1 + k.1 * (vP ea M inL inR hinR q2 q pTime x).S) (q2g B) _ fun j hj_lt ↦ ?_
 let P := vP ea M inL inR hinR q2 q pTime x
 let kP : Fin P.M.nK := ⟨k.1, k.2⟩
 change q2g B (P.q1g kP j hj_lt, _) = _
 by_cases hk : k = M.eK tm.k₀
 · have hk' : kP = P.M.eK tm.k₀ := hk
   by_cases hj1 : j < (ea x).length
   · have hj1' : j < P.qx.length := by simp [P, vP, hj1]
     rw [qbj P kP j hj_lt hk' hj1']
     dsimp only [q2g, cellWire, auxSlot, Function.comp_apply]
     rw [if_pos (decide_eq_true hk), if_pos (decide_eq_true hj1)]
     symm
     refine (qbw _ _ M.C le_rfl (x, j) (inL ((ea x)[j]'hj1)) (inL ((ea x)[j]'hj1)).2
       fun c' ↦ ?_).trans ?_
     · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, eq_comm]
     · have hsym : P.qx[j]'hj1' = inL ((ea x)[j]'hj1) := by simp [P, vP]
       rw [hsym]
       exact congrArg (fun w ↦ q11 _ w _)
         (funext fun i ↦ (qc.q4v P 0 (Nat.zero_le _) kP j hj_lt i).symm)
   · have hj1' : ¬ (j < P.qx.length) := by simp [P, vP, hj1]
     by_cases hj2 : j < (ea x).length + q.eval (ea x).length
     · have hj2' : j < P.qx.length + P.Q := by simp [P, vP, hj2]
       rw [qbf P kP j hj_lt hk' hj1' hj2']
       dsimp only [q2g, cellWire, auxSlot, Function.comp_apply]
       have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
       have hd2 : decide (j < (ea x).length + P.Q) = true := by simp [P, vP, hj2]
       rw [if_pos (decide_eq_true hk), if_neg hnd1, if_pos hd2]
       exact congrArg (fun w ↦ q11 _ w _)
         (funext fun i ↦ qc.q4v P 0 (Nat.zero_le _) kP j hj_lt i)
     · have hj2' : ¬ (j < P.qx.length + P.Q) := by simp [P, vP, hj2]
       rw [qae P kP j hj_lt hk' hj1' hj2']
       dsimp only [q2g, cellWire, auxSlot, Function.comp_apply]
       have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
       have hnd2 : ¬ (decide (j < (ea x).length + P.Q) = true) := by simp [P, vP, hj2]
       rw [if_pos (decide_eq_true hk), if_neg hnd1, if_neg hnd2]
       exact congrArg (fun w ↦ q11 _ w _)
         (funext fun i ↦ qc.q4v P 0 (Nat.zero_le _) kP j hj_lt i)
 · have hk' : kP ≠ P.M.eK tm.k₀ := hk
   rw [qac P kP j hj_lt hk']
   dsimp only [q2g, cellWire, auxSlot, Function.comp_apply]
   have hnd : ¬ (decide (k = M.eK tm.k₀) = true) := by simp [hk]
   rw [if_neg hnd]
   exact congrArg (fun w ↦ q11 _ w _)
     (funext fun i ↦ qc.q4v P 0 (Nat.zero_le _) kP j hj_lt i)
def q1p (x : α) : ℕ :=
 1 + M.nK * (vP ea M inL inR hinR q2 q pTime x).S +
   ((vP ea M inL inR hinR q2 q pTime x).Q - 1)
def q4q (k : Fin M.nK) (q0 : (α × ℕ) × ℕ)
   (i : Fin (q4 M + 4 * q5 M)) : ℕ :=
 let P := vP ea M inL inR hinR q2 q pTime q0.1.1
 let t := q0.1.2; let j := q0.2
 let jRight := if decide (j + 1 < P.S) then j + 1 else j
 if i.1 < q4 M then P.q4e t i.1
 else if i.1 < q4 M + q5 M then P.q2m t k.1 (j - 1) (i.1 - q4 M)
 else if i.1 < q4 M + 2 * q5 M then
   P.q2m t k.1 j (i.1 - (q4 M + q5 M))
 else if i.1 < q4 M + 3 * q5 M then
   P.q2m t k.1 jRight (i.1 - (q4 M + 2 * q5 M))
 else P.q2m (t + 1) k.1 j (i.1 - (q4 M + 3 * q5 M))
noncomputable def q6y (k : Fin M.nK) (p : α × ℕ) (j : ℕ) : List Bool :=
 let P := vP ea M inL inR hinR q2 q pTime p.1
 let aux := P.qf +
   (q1p ea M inL inR hinR q2 q pTime p.1 +
     p.2 * (1 + M.nK + M.nK * P.S) + 1 + M.nK + k.1 * P.S + j) *
     q16 M inR q2
 let w := fun i ↦ q4q ea M inL inR hinR q2 q pTime k (p, j) i
 if decide (j = 0) then
   if decide (j + 1 = P.S) then
     q11 (q1a (q1o M k true true)) w aux
   else q11 (q1a (q1o M k true false)) w aux
 else
   if decide (j + 1 = P.S) then
     q11 (q1a (q1o M k false true)) w aux
   else q11 (q1a (q1o M k false false)) w aux
lemma qbb :
   q1 (q6 ea q3) (id : List Bool → List Bool)
     (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
       (List.range (vP ea M inL inR hinR q2 q pTime p.1).S).flatMap fun j ↦
         q6y ea M inL inR hinR q2 q pTime k p j) := by
 let B := q16 M inR q2
 have hQ := q6n ea M inL inR hinR q2 q pTime
 have hS := q6q ea M inL inR hinR q2 q pTime
 have hRS := q4p ea M inL inR hinR q2 q pTime
 have hN0 := q4a ea M inL inR hinR q2 q pTime
 have hs3 : q1 ea q3
     (q1p ea M inL inR hinR q2 q pTime) :=
   qv (qv (qh 1) (q1n (qh M.nK) hS)) (psub' hQ (qh 1))
 have hStepLen : q1 ea q3
     (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) :=
   qv (qh (1 + M.nK)) (q1n (qh M.nK) hS)
 let eaT := q6 ea q3
 have hxT : q1 eaT ea Prod.fst := qeb
 have htT : q1 eaT q3 Prod.snd := qea
 have hSP : q1 eaT q3
     (fun p : α × ℕ ↦ (vP ea M inL inR hinR q2 q pTime p.1).S) :=
   (hxT.comp hS).of_eq fun _ ↦ rfl
 have hSlotT : q1 eaT q3
     (fun p : α × ℕ ↦ q1p ea M inL inR hinR q2 q pTime p.1 +
       p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime p.1).S)) :=
   qv (hxT.comp hs3) (q1n htT (hxT.comp hStepLen))
 let eaTJ := q6 eaT q3
 refine q9m _ fun k ↦ ?_
 have hCellBody : q1 eaTJ (id : List Bool → List Bool)
     (fun q0 : (α × ℕ) × ℕ ↦
       q6y ea M inL inR hinR q2 q pTime k q0.1 q0.2) := by
   have hp : q1 eaTJ eaT Prod.fst := qeb
   have hj : q1 eaTJ q3 Prod.snd := qea
   have hx' : q1 eaTJ ea (fun q0 ↦ q0.1.1) := hp.comp hxT
   have ht' : q1 eaTJ q3 (fun q0 ↦ q0.1.2) := hp.comp htT
   have hS' : q1 eaTJ q3
       (fun q0 ↦ (vP ea M inL inR hinR q2 q pTime q0.1.1).S) := hx'.comp hS
   have hRS' : q1 eaTJ q3
       (fun q0 ↦ (vP ea M inL inR hinR q2 q pTime q0.1.1).qo) := hx'.comp hRS
   have hjR : q1 eaTJ q3
       (fun q0 : (α × ℕ) × ℕ ↦
         if decide (q0.2 + 1 < (vP ea M inL inR hinR q2 q pTime q0.1.1).S) then q0.2 + 1
         else q0.2) :=
     q1.ite (qjk (qv hj (qh 1)) hS') (qv hj (qh 1)) hj
   have hw (i : Fin (q4 M + 4 * q5 M)) :
       q1 eaTJ q3
         (fun q0 ↦ q4q ea M inL inR hinR q2 q pTime k q0 i) := by
     dsimp only [q4q]
     have mkCell (tF jF : (α × ℕ) × ℕ → ℕ)
         (htF : q1 eaTJ q3 tF)
         (hjF : q1 eaTJ q3 jF) (b : ℕ) :
         q1 eaTJ q3
           (fun q0 ↦
             (vP ea M inL inR hinR q2 q pTime q0.1.1).q2m (tF q0) k.1 (jF q0) b) :=
       (qv (qv (q1n htF hRS') (qh (q4 M + q5 M)))
         (qv (q1n (qv (q1n (qh k.1) hS') hjF) (qh (q5 M)))
           (qh b))).of_eq fun _ ↦ by
             rw [qc.q7w]
             dsimp only [vP, q12]
             omega
     split_ifs
     · exact (qv (q1n ht' hRS') (qh i.1)).of_eq fun _ ↦ by
         rw [qc.q6s]
     · exact mkCell _ _ ht' (psub' hj (qh 1)) _
     · exact mkCell _ _ ht' hj _
     · exact mkCell _ _ ht' hjR _
     · exact mkCell _ _ (qv ht' (qh 1)) hj _
   have haux : q1 eaTJ q3
       (fun q0 : (α × ℕ) × ℕ ↦
         (vP ea M inL inR hinR q2 q pTime q0.1.1).qf +
           (q1p ea M inL inR hinR q2 q pTime q0.1.1 +
             q0.1.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime q0.1.1).S) +
             1 + M.nK + k.1 * (vP ea M inL inR hinR q2 q pTime q0.1.1).S + q0.2) * B) :=
     qv (hx'.comp hN0)
       (q1n (qv (qv (qv (qv (hp.comp hSlotT) (qh 1)) (qh M.nK))
         (q1n (qh k.1) hS')) hj) (qh B))
   let encG (z l : Bool) :=
     q55 (q1o M k z l)
       (fun i q0 ↦ q4q ea M inL inR hinR q2 q pTime k q0 i) _ hw haux
   exact (q1.ite (qji hj (qh 0))
     (q1.ite (qji (qv hj (qh 1)) hS')
       (encG true true) (encG true false))
     (q1.ite (qji (qv hj (qh 1)) hS')
       (encG false true) (encG false false))).of_eq fun ⟨p, j⟩ ↦ by
         simp [q6y, B]
 exact hSP.q5p hCellBody
lemma qej :
   q1 ea (id : List Bool → List Bool) fun x ↦
     ((((List.finRange (vP ea M inL inR hinR q2 q pTime x).T).flatMap fun t ↦
       (vP ea M inL inR hinR q2 q pTime x).q32 t.1 t.2).zipIdx
       (q1p ea M inL inR hinR q2 q pTime x)).flatMap
       (q2g (q16 M inR q2))) := by
 let B := q16 M inR q2
 have hQ := q6n ea M inL inR hinR q2 q pTime
 have hT := q85 ea M inL inR hinR q2 q pTime
 have hS := q6q ea M inL inR hinR q2 q pTime
 have hRS := q4p ea M inL inR hinR q2 q pTime
 have hN0 := q4a ea M inL inR hinR q2 q pTime
 have hs3 : q1 ea q3
     (q1p ea M inL inR hinR q2 q pTime) :=
   qv (qv (qh 1) (q1n (qh M.nK) hS)) (psub' hQ (qh 1))
 have hStepLen : q1 ea q3
     (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) :=
   qv (qh (1 + M.nK)) (q1n (qh M.nK) hS)
 let eaT := q6 ea q3
 have hxT : q1 eaT ea Prod.fst := qeb
 have htT : q1 eaT q3 Prod.snd := qea
 have hSlotT : q1 eaT q3
     (fun p : α × ℕ ↦ q1p ea M inL inR hinR q2 q pTime p.1 +
       p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime p.1).S)) :=
   qv (hxT.comp hs3) (q1n htT (hxT.comp hStepLen))
 let wCtrlStepVal (p : α × ℕ) (i : Fin (2 * q4 M + q5 M)) : ℕ :=
   let P := vP ea M inL inR hinR q2 q pTime p.1
   if i.1 < q4 M then P.q4e p.2 i.1
   else if i.1 < q4 M + q5 M then P.q8g p.2 (i.1 - q4 M)
   else P.q4e (p.2 + 1) (i.1 - (q4 M + q5 M))
 have hwCtrlStep (i : Fin (2 * q4 M + q5 M)) :
     q1 eaT q3 (fun p ↦ wCtrlStepVal p i) := by
   dsimp only [wCtrlStepVal]
   split_ifs
   · exact (qv (q1n htT (hxT.comp hRS)) (qh i.1)).of_eq fun _ ↦ by
       rw [qc.q6s]; rfl
   · exact (qv (qv (q1n htT (hxT.comp hRS)) (qh (q4 M)))
       (qh (i.1 - q4 M))).of_eq fun _ ↦ by
       rw [qc.qda]; rfl
   · exact (qv (q1n (qv htT (qh 1)) (hxT.comp hRS))
       (qh (i.1 - (q4 M + q5 M)))).of_eq fun _ ↦ by
       rw [qc.q6s]; rfl
 have hCtrlPart := q55 (q3s M) (fun i p ↦ wCtrlStepVal p i)
   (fun p ↦ (vP ea M inL inR hinR q2 q pTime p.1).qf +
     (q1p ea M inL inR hinR q2 q pTime p.1 +
       p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime p.1).S)) * B)
   hwCtrlStep (qv (hxT.comp hN0) (q1n hSlotT (qh B)))
 let wHeadVal (k : Fin M.nK) (p : α × ℕ) (i : Fin (q4 M + 2 * q5 M)) : ℕ :=
   let P := vP ea M inL inR hinR q2 q pTime p.1
   if i.1 < q4 M then P.q4e p.2 i.1
   else if i.1 < q4 M + q5 M then P.q8g p.2 (i.1 - q4 M)
   else P.q2m p.2 k.1 0 (i.1 - (q4 M + q5 M))
 have hHeadPart : q1 eaT (id : List Bool → List Bool)
     (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
       q11 (q1a (q22 M k)) (fun i ↦ wHeadVal k p i)
         ((vP ea M inL inR hinR q2 q pTime p.1).qf +
           (q1p ea M inL inR hinR q2 q pTime p.1 +
             p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime p.1).S) +
             1 + k.1) * B)) := by
   refine q9m _ fun k ↦ q55 (q22 M k)
     (fun i p ↦ wHeadVal k p i) _ (fun i ↦ ?_)
     (qv (hxT.comp hN0) (q1n (qv (qv hSlotT (qh 1)) (qh k.1)) (qh B)))
   dsimp only [wHeadVal]
   split_ifs
   · exact (qv (q1n htT (hxT.comp hRS)) (qh i.1)).of_eq fun _ ↦ by
       rw [qc.q6s]; rfl
   · exact (qv (qv (q1n htT (hxT.comp hRS)) (qh (q4 M)))
       (qh (i.1 - q4 M))).of_eq fun _ ↦ by
       rw [qc.qda]; rfl
   · exact (qv (qv (q1n htT (hxT.comp hRS))
       (qh (q4 M + q5 M)))
       (qv (q1n (q1n (qh k.1) (hxT.comp hS)) (qh (q5 M)))
         (qh (i.1 - (q4 M + q5 M))))).of_eq fun _ ↦ by
       rw [qc.q7w]; simp [vP]; omega
 have hCellPart := qbb ea M inL inR hinR q2 q pTime
 refine (hT.q5p (qaw (qaw hCtrlPart hHeadPart) hCellPart)).of_eq fun x ↦ ?_
 symm
 have hstep_len : ∀ t : Fin (vP ea M inL inR hinR q2 q pTime x).T,
     ((vP ea M inL inR hinR q2 q pTime x).q32 t.1 t.2).length =
       1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S := by
   intro t
   rw [qc.q3p, List.cons_append, List.length_cons, List.length_append,
     List.length_map, List.length_finRange,
     q2t _ _ (vP ea M inL inR hinR q2 q pTime x).S (fun _ _ ↦ by simp),
     List.length_finRange]
   simp only [vP, q4b]
   omega
 refine q81
   (fun t : Fin (vP ea M inL inR hinR q2 q pTime x).T ↦
     (vP ea M inL inR hinR q2 q pTime x).q32 t.1 t.2) hstep_len
   (q1p ea M inL inR hinR q2 q pTime x) (q2g B) _ fun t ht ↦ ?_
 have hsplit : (vP ea M inL inR hinR q2 q pTime x).q32 t ht =
     [⟨2 * q4 M + q5 M, q3s M,
       (vP ea M inL inR hinR q2 q pTime x).q2k t ht⟩] ++
     ((List.finRange M.nK).map fun k ↦
       (⟨q4 M + 2 * q5 M, q22 M k,
         (vP ea M inL inR hinR q2 q pTime x).q26 t (Nat.le_of_lt ht) k⟩ :
           q3x (vP ea M inL inR hinR q2 q pTime x).qf)) ++
     ((List.finRange M.nK).flatMap fun k ↦
       (List.finRange (vP ea M inL inR hinR q2 q pTime x).S).map fun j ↦
         (⟨q4 M + 4 * q5 M, q1o M k (j.1 == 0)
           (j.1 + 1 == (vP ea M inL inR hinR q2 q pTime x).S),
           (vP ea M inL inR hinR q2 q pTime x).q1r t ht k j.1 j.2⟩ :
             q3x (vP ea M inL inR hinR q2 q pTime x).qf)) := by
   rw [qc.q3p]; rfl
 rw [hsplit, q2n, q2n]
 simp only [List.length_append, List.length_singleton, List.length_map, List.length_finRange]
 congr 1
 · congr 1
   · simp only [List.zipIdx_singleton, List.flatMap_singleton, q2g]
     congr 2; funext i
     refine (qc.qd4 (vP ea M inL inR hinR q2 q pTime x)
       t ht i).trans ?_
     dsimp only [wCtrlStepVal, vP, q12]
     by_cases h1 : i.1 < q4 M
     · simp only [h1, ↓reduceIte]
     · simp only [h1, ↓reduceIte]
       by_cases h2 : i.1 < q4 M + q5 M <;> simp only [h2, ↓reduceIte]
   · have hhd := q3o
       (fun k : Fin M.nK ↦ (⟨q4 M + 2 * q5 M, q22 M k,
         (vP ea M inL inR hinR q2 q pTime x).q26 t (Nat.le_of_lt ht) k⟩ :
           q3x (vP ea M inL inR hinR q2 q pTime x).qf))
       (q1p ea M inL inR hinR q2 q pTime x +
         t * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) + 1) (q2g B)
       (fun k ↦ if hk : k < M.nK then
         q11 (q1a (q22 M ⟨k, hk⟩))
           (fun i ↦ wHeadVal ⟨k, hk⟩ (x, t) i)
           ((vP ea M inL inR hinR q2 q pTime x).qf +
             (q1p ea M inL inR hinR q2 q pTime x +
               t * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) +
               1 + k) * B) else [])
       fun k hk ↦ by
         simp only [hk, ↓reduceDIte, q2g]
         congr 2; funext i
         refine (qc.qcb (vP ea M inL inR hinR q2 q pTime x)
           t (Nat.le_of_lt ht) ⟨k, hk⟩ i).trans ?_
         dsimp only [wHeadVal, vP, q12]
         by_cases h1 : i.1 < q4 M
         · simp only [h1, ↓reduceIte]
         · simp only [h1, ↓reduceIte]
           by_cases h2 : i.1 < q4 M + q5 M <;> simp only [h2, ↓reduceIte]
     rw [hhd]
     have hz : (List.finRange M.nK).zipIdx 0 = (List.finRange M.nK).map fun k ↦ (k, k.1) :=
       List.ext_getElem (by simp) fun i _ _ ↦ by simp
     have hfin : (List.finRange M.nK).flatMap (fun k ↦
         q11 (q1a (q22 M k)) (fun i ↦ wHeadVal k (x, t) i)
           ((vP ea M inL inR hinR q2 q pTime x).qf +
             (q1p ea M inL inR hinR q2 q pTime x +
               t * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) +
               1 + k.1) * B)) =
         (((List.finRange M.nK).map id).zipIdx 0).flatMap fun q0 ↦
           q11 (q1a (q22 M q0.1)) (fun i ↦ wHeadVal q0.1 (x, t) i)
             ((vP ea M inL inR hinR q2 q pTime x).qf +
               (q1p ea M inL inR hinR q2 q pTime x +
                 t * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) +
                 1 + q0.1.1) * B) := by
       rw [List.map_id, hz, List.flatMap_map]
     rw [hfin]
     symm
     exact q3o id 0 _ _ fun k hk ↦ by simp [hk]
 · rw [q3j (n := M.nK)
     (c := (vP ea M inL inR hinR q2 q pTime x).S)
     (fun k : Fin M.nK ↦
       (List.finRange (vP ea M inL inR hinR q2 q pTime x).S).map fun j ↦
         (⟨q4 M + 4 * q5 M, q1o M k (j.1 == 0)
           (j.1 + 1 == (vP ea M inL inR hinR q2 q pTime x).S),
           (vP ea M inL inR hinR q2 q pTime x).q1r t ht k j.1 j.2⟩ :
             q3x (vP ea M inL inR hinR q2 q pTime x).qf))
     (fun _ ↦ by rw [List.length_map, List.length_finRange])
     (q1p ea M inL inR hinR q2 q pTime x +
       t * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) + (1 + M.nK))
     (q2g B)]
   refine List.flatMap_congr fun k _ ↦ ?_
   refine q3o
     (fun j : Fin (vP ea M inL inR hinR q2 q pTime x).S ↦
       (⟨q4 M + 4 * q5 M, q1o M k (j.1 == 0)
         (j.1 + 1 == (vP ea M inL inR hinR q2 q pTime x).S),
         (vP ea M inL inR hinR q2 q pTime x).q1r t ht k j.1 j.2⟩ :
           q3x (vP ea M inL inR hinR q2 q pTime x).qf))
     (q1p ea M inL inR hinR q2 q pTime x +
       t * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) +
       (1 + M.nK) + k.1 * (vP ea M inL inR hinR q2 q pTime x).S)
     (q2g B) _ fun j hj ↦ ?_
   dsimp only [q2g, q6y]
   have haux_eq :
       (vP ea M inL inR hinR q2 q pTime x).qf +
         (q1p ea M inL inR hinR q2 q pTime x +
             t * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) +
             (1 + M.nK) + k.1 * (vP ea M inL inR hinR q2 q pTime x).S + j) * B =
       (vP ea M inL inR hinR q2 q pTime x).qf +
         (q1p ea M inL inR hinR q2 q pTime x +
             t * (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) +
             1 + M.nK + k.1 * (vP ea M inL inR hinR q2 q pTime x).S + j) *
           q16 M inR q2 := by
     dsimp only [B]; congr 2; omega
   have hw_eq :
       (fun i ↦ (((vP ea M inL inR hinR q2 q pTime x).q1r t ht k j hj) i).1) =
       fun i ↦ q4q ea M inL inR hinR q2 q pTime k ((x, t), j) i := by
     funext i
     refine (qc.qd1 (vP ea M inL inR hinR q2 q pTime x)
       t ht k j hj i).trans ?_
     dsimp only [q4q, vP, q12]
     by_cases hjr : j + 1 < (ea x).length + q.eval (ea x).length +
         M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
     · simp only [hjr, ↓reduceIte, decide_true]
     · simp only [hjr, ↓reduceIte, decide_false, Bool.false_eq_true]
   have hc1 : ∀ (z l : Bool) (w1 w2 : Fin (q4 M + 4 * q5 M) → ℕ) (a1 a2 : ℕ),
       w1 = w2 → a1 = a2 →
       q11 (q1a (q1o M k z l)) w1 a1 =
       q11 (q1a (q1o M k z l)) w2 a2 := by
     rintro z l w1 w2 a1 a2 rfl rfl; rfl
   by_cases hj0 : j = 0 <;>
     by_cases hjS : j + 1 = (vP ea M inL inR hinR q2 q pTime x).S
   · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
     have hbS : (j + 1 == (vP ea M inL inR hinR q2 q pTime x).S) = true :=
       beq_iff_eq.mpr hjS
     rw [hb0, hbS, if_pos (decide_eq_true hj0), if_pos (decide_eq_true hjS)]
     exact hc1 true true _ _ _ _ hw_eq haux_eq
   · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
     have hbS : (j + 1 == (vP ea M inL inR hinR q2 q pTime x).S) = false :=
       beq_false_of_ne hjS
     have hnd : ¬ (decide (j + 1 = (vP ea M inL inR hinR q2 q pTime x).S) = true) :=
       fun h ↦ hjS (of_decide_eq_true h)
     rw [hb0, hbS, if_pos (decide_eq_true hj0), if_neg hnd]
     exact hc1 true false _ _ _ _ hw_eq haux_eq
   · have hb0 : (j == 0) = false := beq_false_of_ne hj0
     have hbS : (j + 1 == (vP ea M inL inR hinR q2 q pTime x).S) = true :=
       beq_iff_eq.mpr hjS
     have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
     rw [hb0, hbS, if_neg hnd0, if_pos (decide_eq_true hjS)]
     exact hc1 false true _ _ _ _ hw_eq haux_eq
   · have hb0 : (j == 0) = false := beq_false_of_ne hj0
     have hbS : (j + 1 == (vP ea M inL inR hinR q2 q pTime x).S) = false :=
       beq_false_of_ne hjS
     have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
     have hndS : ¬ (decide (j + 1 = (vP ea M inL inR hinR q2 q pTime x).S) = true) :=
       fun h ↦ hjS (of_decide_eq_true h)
     rw [hb0, hbS, if_neg hnd0, if_neg hndS]
     exact hc1 false false _ _ _ _ hw_eq haux_eq
theorem q61 :
   q1 ea qi
     (fun x ↦
       (q12 ea M inL inR hinR q2 q pTime x).q5s) := by
 let B := q16 M inR q2
 have hn : q1 ea q3 (fun x ↦ (ea x).length) :=
   q1u ea
 have hQ := q6n ea M inL inR hinR q2 q pTime
 have hT := q85 ea M inL inR hinR q2 q pTime
 have hS := q6q ea M inL inR hinR q2 q pTime
 have hRS := q4p ea M inL inR hinR q2 q pTime
 have hN0 := q4a ea M inL inR hinR q2 q pTime
 have hLenGs : q1 ea q3
     (fun x ↦ (vP ea M inL inR hinR q2 q pTime x).q3k.length) :=
   (qv (qv (qv (qv (qh 1) (q1n (qh M.nK) hS))
     (psub' hQ (qh 1)))
     (q1n hT (qv (qh (1 + M.nK)) (q1n (qh M.nK) hS)))) (qh 1)).of_eq
     fun x ↦ (qap (vP ea M inL inR hinR q2 q pTime x)).symm
 have hHeader : q1 ea (id : List Bool → List Bool)
     (fun x ↦ qa ((vP ea M inL inR hinR q2 q pTime x).qf +
       (vP ea M inL inR hinR q2 q pTime x).q3k.length * B)) :=
   (qv hN0 (q1n hLenGs (qh B))).comp q4n
 have hBlk0 : q1 ea (id : List Bool → List Bool)
     (fun x ↦ q11 (q1a (q2y M))
       (fun i ↦ (vP ea M inL inR hinR q2 q pTime x).q4e 0 i.1)
       ((vP ea M inL inR hinR q2 q pTime x).qf + 0 * B)) :=
   q55 (q2y M)
     (fun i x ↦ (vP ea M inL inR hinR q2 q pTime x).q4e 0 i.1) _
     (fun i ↦ (qh i.1).of_eq fun _ ↦ by simp [qc.q6s])
     (hN0.of_eq fun _ ↦ by simp)
 have hBlk1 := qet ea M inL inR hinR q2 q pTime
 have hBlk2 : q1 ea (id : List Bool → List Bool) fun x ↦
     ((((List.finRange ((vP ea M inL inR hinR q2 q pTime x).Q - 1)).pmap
       (fun r hr ↦ (vP ea M inL inR hinR q2 q pTime x).q3c r.1 hr)
       fun r _ ↦ by have := r.2; omega).zipIdx
       (1 + M.nK * (vP ea M inL inR hinR q2 q pTime x).S)).flatMap (q2g B)) := by
   let eaR := q6 ea q3
   have hxR : q1 eaR ea Prod.fst := qeb
   have hrR : q1 eaR q3 Prod.snd := qea
   let wWB (p : α × ℕ) (i : Fin (q5 M + q5 M)) : ℕ :=
     let P := vP ea M inL inR hinR q2 q pTime p.1
     if i.1 < q5 M then P.q2m 0 (M.eK tm.k₀).1 ((ea p.1).length + p.2) i.1
     else P.q2m 0 (M.eK tm.k₀).1 ((ea p.1).length + (p.2 + 1)) (i.1 - q5 M)
   have hwWB (i : Fin (q5 M + q5 M)) :
       q1 eaR q3 (fun p ↦ wWB p i) := by
     dsimp only [wWB]
     have mkC (jF : α × ℕ → ℕ) (hjF : q1 eaR q3 jF) (b : ℕ) :
         q1 eaR q3
           (fun p ↦ (vP ea M inL inR hinR q2 q pTime p.1).q2m 0 (M.eK tm.k₀).1
             (jF p) b) :=
       (qv (qh (q4 M + q5 M))
         (qv (q1n (qv (q1n (qh (M.eK tm.k₀).1) (hxR.comp hS)) hjF)
           (qh (q5 M))) (qh b))).of_eq fun _ ↦ by
         rw [qc.q7w]; simp [vP]; omega
     split_ifs
     · exact mkC _ (qv (hxR.comp hn) hrR) i.1
     · exact mkC _ (qv (hxR.comp hn) (qv hrR (qh 1))) (i.1 - q5 M)
   have hauxWB : q1 eaR q3
       (fun p : α × ℕ ↦ (vP ea M inL inR hinR q2 q pTime p.1).qf +
         (1 + M.nK * (vP ea M inL inR hinR q2 q pTime p.1).S + p.2) * B) :=
     qv (hxR.comp hN0)
       (q1n (qv (qv (qh 1) (q1n (qh M.nK) (hxR.comp hS))) hrR) (qh B))
   refine ((psub' hQ (qh 1)).q5p
     (q55 (q2x M) (fun i p ↦ wWB p i) _ hwWB hauxWB)).of_eq fun x ↦ ?_
   symm
   refine q9e
     (fun r hr ↦ (vP ea M inL inR hinR q2 q pTime x).q3c r.1 hr)
     (fun r _ ↦ by have := r.2; omega)
     (1 + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) (q2g B) _ fun r hr ↦ ?_
   dsimp only [q2g]; rw [qc.q60]; dsimp only
   congr 2; funext i
   rw [qc.qau]
   dsimp only [wWB]
   by_cases hi : i.1 < q5 M
   · have hi' : i.1 < q5 (vP ea M inL inR hinR q2 q pTime x).M := hi
     rw [dif_pos hi', if_pos hi]
     refine (qc.q4v (vP ea M inL inR hinR q2 q pTime x)
       0 (Nat.zero_le _) _ _ _ _).trans ?_
     simp only [vP, q4b, q69, List.length_map]; rfl
   · have hi' : ¬ (i.1 < q5 (vP ea M inL inR hinR q2 q pTime x).M) := hi
     rw [dif_neg hi', if_neg hi]
     refine (qc.q4v (vP ea M inL inR hinR q2 q pTime x)
       0 (Nat.zero_le _) _ _ _ _).trans ?_
     simp only [vP, q4b, q69, List.length_map]; rfl
 have hBlk3 := qej ea M inL inR hinR q2 q pTime
 let s4 (x : α) :=
   let P := vP ea M inL inR hinR q2 q pTime x
   1 + M.nK * P.S + (P.Q - 1) + P.T * (1 + M.nK + M.nK * P.S)
 have hs4 : q1 ea q3 s4 :=
   qv (qv (qv (qh 1) (q1n (qh M.nK) hS)) (psub' hQ (qh 1)))
     (q1n hT (qv (qh (1 + M.nK)) (q1n (qh M.nK) hS)))
 let wAcc (x : α) (i : Fin (q4 M + q5 M)) : ℕ :=
   let P := vP ea M inL inR hinR q2 q pTime x
   if i.1 < q4 M then P.q4e P.T i.1
   else P.q2m P.T (M.eK tm.k₁).1 0 (i.1 - q4 M)
 have hBlk4 : q1 ea (id : List Bool → List Bool)
     (fun x ↦ q11 (q1a (q30 M q2))
       (wAcc x) ((vP ea M inL inR hinR q2 q pTime x).qf + s4 x * B)) := by
   refine q55 (q30 M q2)
     (fun i x ↦ wAcc x i) _ (fun i ↦ ?_) (qv hN0 (q1n hs4 (qh B)))
   dsimp only [wAcc]
   split_ifs
   · exact (qv (q1n hT hRS) (qh i.1)).of_eq fun _ ↦ by
       rw [qc.q6s]
   · exact (qv (qv (q1n hT hRS) (qh (q4 M + q5 M)))
       (qv (q1n (q1n (qh (M.eK tm.k₁).1) hS) (qh (q5 M)))
         (qh (i.1 - q4 M)))).of_eq fun _ ↦ by
       rw [qc.q7w]; simp [vP]; omega
 have hAll := qaw hHeader (qaw (qaw (qaw (qaw hBlk0 hBlk1) hBlk2) hBlk3) hBlk4)
 refine hAll.qck fun x ↦ ?_
 change qi (vP ea M inL inR hinR q2 q pTime x).q5s = _
 rw [qc.q9a, qb9]
 congr 1
 have hslot_fn : (fun p : q3x (vP ea M inL inR hinR q2 q pTime x).qf × ℕ ↦
     q11 (qd p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1)
       ((vP ea M inL inR hinR q2 q pTime x).qf +
         p.2 * q16 (vP ea M inL inR hinR q2 q pTime x).M
           (vP ea M inL inR hinR q2 q pTime x).inR
           (vP ea M inL inR hinR q2 q pTime x).q2)) = q2g B := by
   funext p; dsimp only [q2g]; rw [qcc]; rfl
 rw [hslot_fn, qc.q2q, q2n, q2n,
   q2n, q2n]
 have hcell_len : ((List.finRange (vP ea M inL inR hinR q2 q pTime x).M.nK).flatMap
     fun k ↦ (List.finRange (vP ea M inL inR hinR q2 q pTime x).S).map fun j ↦
       (vP ea M inL inR hinR q2 q pTime x).q1g k j.1 j.2).length =
     M.nK * (vP ea M inL inR hinR q2 q pTime x).S := by
   rw [q2t _ _ (vP ea M inL inR hinR q2 q pTime x).S (fun _ _ ↦ by simp),
     List.length_finRange]; rfl
 have hstep_len : ((List.finRange (vP ea M inL inR hinR q2 q pTime x).T).flatMap fun t ↦
     (vP ea M inL inR hinR q2 q pTime x).q32 t.1 t.2).length =
     (vP ea M inL inR hinR q2 q pTime x).T *
       (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) := by
   refine (q2t _ _
     (1 + M.nK + M.nK * (vP ea M inL inR hinR q2 q pTime x).S) fun t _ ↦ ?_).trans
     (by rw [List.length_finRange])
   rw [qc.q3p, List.cons_append, List.length_cons, List.length_append,
     List.length_map, List.length_finRange,
     q2t _ _ (vP ea M inL inR hinR q2 q pTime x).S (fun _ _ ↦ by simp),
     List.length_finRange]
   simp only [vP, q4b]
   omega
 simp only [List.length_append, List.length_singleton, hcell_len, List.length_pmap,
   List.length_finRange, hstep_len, Nat.zero_add]
 congr 1
 · congr 1
   · congr 1
     simp only [List.zipIdx_singleton, List.flatMap_singleton, q2g]
     congr 2
 · simp only [List.zipIdx_singleton, List.flatMap_singleton, q2g]
   congr 2
   funext i
   rw [qc.qau]
   dsimp only [wAcc]
   by_cases hi : i.1 < q4 M
   · have hi' : i.1 < q4 (vP ea M inL inR hinR q2 q pTime x).M := hi
     rw [dif_pos hi', if_pos hi]
     exact qc.qfl (vP ea M inL inR hinR q2 q pTime x)
       (vP ea M inL inR hinR q2 q pTime x).T le_rfl ⟨i.1, hi'⟩
   · have hi' : ¬ (i.1 < q4 (vP ea M inL inR hinR q2 q pTime x).M) := hi
     rw [dif_neg hi', if_neg hi]
     exact qc.q4v (vP ea M inL inR hinR q2 q pTime x)
       (vP ea M inL inR hinR q2 q pTime x).T le_rfl _ 0 _ _
end TableauPolyTime
end Computability
end
end PLM51
section PLM54
section
namespace Computability
open Turing StateTransition
theorem q6d {α αΓ : Type} [Finite αΓ]
   {ea : α → List αΓ} {L : Set α} (hL : InNP ea L) :
   q1l ea qi L q88 := by
 rcases qja.mp hL with ⟨q, V, hVP, hVL⟩
 rcases qt.mp hVP with ⟨MV⟩
 let M : qj MV.tm := qfk MV.tm
 let inL : αΓ → Fin M.C := fun a ↦ M.q54 (MV.inputAlphabet.symm (.inl a))
 let inR : Bool → Fin M.C := fun b ↦ M.q54 (MV.inputAlphabet.symm (.inr b))
 have hinR : Function.Injective inR :=
   M.qav.comp (MV.inputAlphabet.symm.injective.comp Sum.inr_injective)
 let q2 : Fin M.C → Bool := fun c ↦
   match M.ev MV.tm.k₁ c with
   | some s => MV.outputAlphabet s
   | none => false
 let f : α → q7 := fun x ↦
   (q12 ea M inL inR hinR q2 q MV.time x).q5s
 refine q9h.mpr
   ⟨f, q61 ea M inL inR hinR q2 q MV.time, ?_⟩
 have hrun : ∀ (x : α) (w : List Bool), w.length ≤ q.eval (ea x).length →
     let initCfg : q2v (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
       (some M.q76, M.q8z,
         fun k ↦ if k = M.eK MV.tm.k₀ then (ea x).map inL ++ w.map inR else [])
     let res :=
       (qs M.qb)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
         initCfg
     res.1 = none ∧ ∃ sym, (res.2.2 (M.eK MV.tm.k₁)).head? = some sym ∧
       (q2 sym = true ↔ V (x, w) = true) := by
   intro x w hw initCfg res
   have hlen_le :
       (q6 ea id (x, w)).length ≤ (ea x).length + q.eval (ea x).length := by
     simp only [q1k, id_eq, List.length_append, List.length_map]
     omega
   have hout_t : TM2OutputsInTime MV.tm
       ((q6 ea id (x, w)).map MV.inputAlphabet.invFun)
       (some ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun))
       (MV.time.eval ((ea x).length + q.eval (ea x).length)) :=
     (MV.outputsFun (x, w)).mono (MV.time.q51 hlen_le)
   have hmap : ((q6 ea id (x, w)).map MV.inputAlphabet.invFun).map M.q54 =
       (ea x).map inL ++ w.map inR := by
     rw [q1k, id_eq, List.map_append, List.map_append, List.map_map,
       List.map_map, List.map_map, List.map_map]
     simp [inL, inR, Function.comp_def]
   let initCfg0 : q2v (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
     (some M.q76, M.q8z, fun k ↦ if k = M.eK MV.tm.k₀ then
       ((q6 ea id (x, w)).map MV.inputAlphabet.invFun).map M.q54 else [])
   let res0 :=
     (qs M.qb)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
       initCfg0
   have hsim : res0.1 = none ∧ (res0.2.2 (M.eK MV.tm.k₁)).head?.bind (M.ev MV.tm.k₁) =
       ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? :=
     M.q7x hout_t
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
     dsimp only [q2]
     rw [hs]
     simp [Equiv.apply_symm_apply]
 intro x
 rw [hVL x, q77]
 dsimp only [f]
 rw [qc.q7y]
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
namespace G43
open OMA.S_mo_43679
inductive Lab | O | I | M
 deriving DecidableEq, Repr
instance : Fintype Lab := ⟨{.O, .I, .M}, by intro x; cases x <;> simp⟩
def Lab.flip : Lab → Lab
 | .O => .I
 | .I => .O
 | .M => .M
@[simp] theorem Lab.flip_flip (a : Lab) : a.flip.flip = a := by cases a <;> rfl
def cnt (x a b c : Lab) : ℕ := (if a = x then 1 else 0) + (if b = x then 1 else 0) + (if c = x then 1 else 0)
def okv (a b c : Lab) : Prop :=
 cnt .O a b c = 3 ∨ cnt .I a b c = 3 ∨ (cnt .O a b c = 1 ∧ cnt .I a b c = 1 ∧ cnt .M a b c = 1)
instance (a b c : Lab) : Decidable (okv a b c) := by unfold okv; infer_instance
structure PG (V : Type) where
 nb : V → Fin 3 → V
 rp : V → Fin 3 → Fin 3
 q84 : ∀ v k, nb (nb v k) (rp v k) = v
 inj : ∀ v, Function.Injective (nb v)
 irr : ∀ v k, nb v k ≠ v
 tf : ∀ v k k1 k2, nb (nb v k) k1 ≠ nb v k2
variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ}
namespace PG
def qfv (G : PG V) (l : V → Fin 3 → Lab) : Prop :=
 (∀ v k, l (G.nb v k) (G.rp v k) = (l v k).flip) ∧ ∀ v, okv (l v 0) (l v 1) (l v 2)
def edges (G : PG V) (e : V ≃ Fin N) : Finset (Edge N) :=
 Finset.univ.filter (fun x => x.1 < x.2 ∧ ∃ k, e (G.nb (e.symm x.1) k) = x.2)
theorem qma (G : PG V) (v : V) (k : Fin 3) : G.rp (G.nb v k) (G.rp v k) = k := by
 apply G.inj v
 have h := G.q84 (G.nb v k) (G.rp v k)
 rw [G.q84 v k] at h
 exact h
def he (G : PG V) (e : V ≃ Fin N) (v : V) (k : Fin 3) : Edge N :=
 if e v < e (G.nb v k) then (e v, e (G.nb v k)) else (e (G.nb v k), e v)
theorem q8v (G : PG V) (e : V ≃ Fin N) (v : V) (k : Fin 3) : G.he e v k ∈ G.edges e := by
 have hne : e v ≠ e (G.nb v k) := fun h => G.irr v k (e.injective h).symm
 unfold he edges
 split_ifs with h
 · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
   exact ⟨h, k, rfl⟩
 · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
   refine ⟨lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne), G.rp v k, by rw [G.q84]⟩
theorem q6t (G : PG V) (e : V ≃ Fin N) (v : V) (k : Fin 3) :
   G.he e (G.nb v k) (G.rp v k) = G.he e v k := by
 have hne : e v ≠ e (G.nb v k) := fun h => G.irr v k (e.injective h).symm
 unfold he
 rw [G.q84]
 split_ifs with h1 h2 h2
 · exact absurd (lt_trans h1 h2) (lt_irrefl _)
 · rfl
 · rfl
 · exact absurd (le_antisymm (not_lt.mp h1) (not_lt.mp h2)) hne
theorem mem_edges (G : PG V) (e : V ≃ Fin N) (x : Edge N) :
   x ∈ G.edges e ↔ ∃ v k, G.he e v k = x ∧ e v < e (G.nb v k) := by
 constructor
 · intro hx
   simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hx
   obtain ⟨hlt, k, hk⟩ := hx
   refine ⟨e.symm x.1, k, ?_, ?_⟩
   · unfold he
     simp only [Equiv.apply_symm_apply, hk, hlt, if_true]
   · simp only [Equiv.apply_symm_apply, hk, hlt]
 · rintro ⟨v, k, rfl, -⟩
   exact G.q8v e v k
theorem q8o (G : PG V) (e : V ≃ Fin N) (v : V) (k : Fin 3) (a : Fin N) :
   ((G.he e v k).1 = a ∨ (G.he e v k).2 = a) ↔ (e v = a ∨ e (G.nb v k) = a) := by
 unfold he
 split_ifs <;> simp only [] <;> tauto
theorem q8i (G : PG V) (e : V ≃ Fin N) (v w : V) (k j : Fin 3) :
   G.he e v k = G.he e w j ↔ (w = v ∧ j = k) ∨ (w = G.nb v k ∧ j = G.rp v k) := by
 constructor
 · intro h
   have key : (e v = e w ∧ e (G.nb v k) = e (G.nb w j)) ∨ (e v = e (G.nb w j) ∧ e (G.nb v k) = e w) := by
     unfold he at h
     split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h <;> tauto
   rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · have hv := e.injective h1
     subst hv
     exact Or.inl ⟨rfl, (G.inj v (e.injective h2)).symm⟩
   · have hw : w = G.nb v k := (e.injective h2).symm
     subst hw
     refine Or.inr ⟨rfl, ?_⟩
     apply G.inj (G.nb v k)
     rw [G.q84]
     exact (e.injective h1).symm
 · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
   · rfl
   · exact (G.q6t e v k).symm
theorem qhc {α : Type} [DecidableEq α] (f : Fin 3 → α) (j : Fin 3) : f j ∈ ({f 0, f 1, f 2} : Finset α) := by
 fin_cases j <;> simp
theorem qft (G : PG V) (e : V ≃ Fin N) (v : V) :
   (G.edges e).filter (fun x => x.1 = e v ∨ x.2 = e v) =
     {G.he e v 0, G.he e v 1, G.he e v 2} := by
 ext x
 simp only [Finset.mem_filter]
 constructor
 · rintro ⟨hx, hv⟩
   obtain ⟨w, j, rfl, -⟩ := (G.mem_edges e x).mp hx
   rcases (G.q8o e w j (e v)).mp hv with h | h
   · rw [e.injective h]
     exact qhc (G.he e v) j
   · rw [← G.q6t e w j, e.injective h]
     exact qhc (G.he e v) _
 · intro hx
   have : ∃ i, x = G.he e v i := by
     simp only [Finset.mem_insert, Finset.mem_singleton] at hx
     rcases hx with h | h | h <;> exact ⟨_, h⟩
   obtain ⟨i, rfl⟩ := this
   exact ⟨G.q8v e v i, (G.q8o e v i (e v)).mpr (Or.inl rfl)⟩
theorem q6p (G : PG V) (e : V ≃ Fin N) (v : V) : Function.Injective (G.he e v) := by
 intro k j h
 rcases (G.q8i e v v k j).mp h with ⟨-, h1⟩ | ⟨h1, -⟩
 · exact h1.symm
 · exact absurd h1.symm (G.irr v k)
theorem qgu (G : PG V) (e : V ≃ Fin N) : cubic (G.edges e) := by
 refine ⟨fun x hx => ?_, fun a => ?_⟩
 · simp only [edges, Finset.mem_filter] at hx
   exact hx.2.1
 · have := G.qft e (e.symm a)
   simp only [Equiv.apply_symm_apply] at this
   rw [this]
   have h01 : G.he e (e.symm a) 0 ≠ G.he e (e.symm a) 1 := fun h => by
     have := G.q6p e _ h; exact absurd this (by decide)
   have h02 : G.he e (e.symm a) 0 ≠ G.he e (e.symm a) 2 := fun h => by
     have := G.q6p e _ h; exact absurd this (by decide)
   have h12 : G.he e (e.symm a) 1 ≠ G.he e (e.symm a) 2 := fun h => by
     have := G.q6p e _ h; exact absurd this (by decide)
   rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
theorem qbd (G : PG V) (e : V ≃ Fin N) : 2 * (G.edges e).card = 3 * N := by
 have hV : Fintype.card V = N := by simpa using Fintype.card_congr e
 have h1 : (Finset.univ : Finset (V × Fin 3)).card = 3 * N := by
   simp [Finset.card_univ, Fintype.card_prod, hV, mul_comm]
 have hmap : ((Finset.univ : Finset (V × Fin 3)) : Set (V × Fin 3)).MapsTo (fun p => G.he e p.1 p.2)
     (G.edges e) := fun p _ => G.q8v e p.1 p.2
 rw [Finset.card_eq_sum_card_fiberwise hmap] at h1
 have hfib : ∀ x ∈ G.edges e,
     (Finset.univ.filter (fun p : V × Fin 3 => G.he e p.1 p.2 = x)).card = 2 := by
   intro x hx
   obtain ⟨v, k, rfl, -⟩ := (G.mem_edges e x).mp hx
   have : Finset.univ.filter (fun p : V × Fin 3 => G.he e p.1 p.2 = G.he e v k) =
       {(v, k), (G.nb v k, G.rp v k)} := by
     ext ⟨w, j⟩
     simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
       Prod.mk.injEq]
     rw [eq_comm, G.q8i]
   rw [this, Finset.card_pair]
   intro h
   simp only [Prod.mk.injEq] at h
   exact G.irr v k h.1.symm
 rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at h1
 linarith
def oP (a b c : Lab) : Fin 3 := if a = .O then 0 else if b = .O then 1 else 2
def mP (a b c : Lab) : Fin 3 := if a = .M then 0 else if b = .M then 1 else 2
def tri (a b c : Lab) : Fin 3 → Lab := ![a, b, c]
theorem vfM : ∀ a b c : Lab, okv a b c → ∀ k : Fin 3, tri a b c k = .M →
   oP a b c ≠ k ∧ tri a b c (oP a b c) = .O ∧ mP a b c = k := by decide
theorem vfO : ∀ a b c : Lab, okv a b c → ∀ k : Fin 3, tri a b c k = .O → ¬ (a = .O ∧ b = .O ∧ c = .O) →
   mP a b c ≠ k ∧ tri a b c (mP a b c) = .M ∧ oP a b c = k := by decide
theorem qe8 (f : Fin 3 → Lab) (k : Fin 3) : tri (f 0) (f 1) (f 2) k = f k := by fin_cases k <;> rfl
theorem qb7 (p : Finset (Edge N)) (a : Fin N) : a ∈ incidentVertices p ↔ ∃ x ∈ p, x.1 = a ∨ x.2 = a := by
 simp only [incidentVertices, Finset.mem_union, Finset.mem_image]
 constructor
 · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
   · exact ⟨x, hx, Or.inl rfl⟩
   · exact ⟨x, hx, Or.inr rfl⟩
 · rintro ⟨x, hx, h | h⟩
   · exact Or.inl ⟨x, hx, h⟩
   · exact Or.inr ⟨x, hx, h⟩
theorem qfp {α : Type} [DecidableEq α] {a b c d : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c)
   (h5 : b ≠ d) (h6 : c ≠ d) : ({a, b, c, d} : Finset α).card = 4 := by
 rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]), Finset.card_insert_of_notMem (by simp [h4, h5]),
   Finset.card_pair h6]
theorem qcv {α : Type} [DecidableEq α] {a b c : α} (h1 : a ≠ b) (h2 : a ≠ c) (h4 : b ≠ c) :
   ({a, b, c} : Finset α).card = 3 := by
 rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h4]
section Part
variable (G : PG V) (e : V ≃ Fin N) (l : V → Fin 3 → Lab)
def qa4 (v : V) : Fin 3 := oP (l v 0) (l v 1) (l v 2)
def qcr (v : V) : Fin 3 := mP (l v 0) (l v 1) (l v 2)
def qag (v : V) : Prop := l v 0 = .O ∧ l v 1 = .O ∧ l v 2 = .O
instance (v : V) : Decidable (qag l v) := by unfold qag; infer_instance
def star (v : V) : Finset (Edge N) := {G.he e v 0, G.he e v 1, G.he e v 2}
def p4 (v : V) (k : Fin 3) : Finset (Edge N) :=
 {G.he e v k, G.he e v (qa4 l v), G.he e (G.nb v k) (qa4 l (G.nb v k))}
def part (v : V) (k : Fin 3) : Finset (Edge N) :=
 match l v k with
 | .M => p4 G e l v k
 | .O => if qag l v then star G e v else p4 G e l v (qcr l v)
 | .I => if qag l (G.nb v k) then star G e (G.nb v k) else p4 G e l (G.nb v k) (qcr l (G.nb v k))
variable {G e l}
theorem qg3 {v : V} {k : Fin 3} (h : l v k = .M) : part G e l v k = p4 G e l v k := by
 simp only [part, h]
theorem qe9 {v : V} {k : Fin 3} (h : l v k = .O) :
   part G e l v k = if qag l v then star G e v else p4 G e l v (qcr l v) := by
 simp only [part, h]
theorem qhi {u : V} :
   star G e u ⊆ G.edges e ∧ (star G e u).card = 3 ∧ (incidentVertices (star G e u)).card = 4 := by
 refine ⟨?_, ?_, ?_⟩
 · intro x hx
   simp only [star, Finset.mem_insert, Finset.mem_singleton] at hx
   rcases hx with rfl | rfl | rfl <;> exact G.q8v e _ _
 · unfold star
   exact qcv (fun h => absurd (G.q6p e u h) (by decide)) (fun h => absurd (G.q6p e u h) (by decide))
     (fun h => absurd (G.q6p e u h) (by decide))
 · have hiv : incidentVertices (star G e u) = {e u, e (G.nb u 0), e (G.nb u 1), e (G.nb u 2)} := by
     ext a
     rw [qb7]
     simp only [star, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, G.q8o]
     constructor
     · rintro ((h | h) | (h | h) | (h | h)) <;> simp [← h]
     · rintro (h | h | h | h) <;> simp [h]
   rw [hiv]
   have i01 : G.nb u 0 ≠ G.nb u 1 := fun h => absurd (G.inj u h) (by decide)
   have i02 : G.nb u 0 ≠ G.nb u 2 := fun h => absurd (G.inj u h) (by decide)
   have i12 : G.nb u 1 ≠ G.nb u 2 := fun h => absurd (G.inj u h) (by decide)
   exact qfp (fun h => G.irr u 0 (e.injective h).symm) (fun h => G.irr u 1 (e.injective h).symm)
     (fun h => G.irr u 2 (e.injective h).symm) (fun h => i01 (e.injective h)) (fun h => i02 (e.injective h))
     (fun h => i12 (e.injective h))
variable (hl : G.qfv l)
include hl
theorem atM {v : V} {k : Fin 3} (h : l v k = .M) :
   qa4 l v ≠ k ∧ l v (qa4 l v) = .O ∧ qcr l v = k := by
 have := vfM _ _ _ (hl.2 v) k (by rw [qe8]; exact h)
 rw [qe8] at this
 exact this
theorem atO {v : V} {k : Fin 3} (h : l v k = .O) (hs : ¬ qag l v) :
   qcr l v ≠ k ∧ l v (qcr l v) = .M ∧ qa4 l v = k := by
 have := vfO _ _ _ (hl.2 v) k (by rw [qe8]; exact h) hs
 rw [qe8] at this
 exact this
theorem qhb {v : V} (hs : qag l v) (k : Fin 3) : l v k = .O := by
 obtain ⟨h0, h1, h2⟩ := hs
 fin_cases k <;> assumption
theorem qc8 {v : V} {k : Fin 3} (h : l v k = .M) : ¬ qag l v := fun hs => by
 rw [qhb hl hs k] at h; exact absurd h (by decide)
theorem qe3 (v : V) (k : Fin 3) :
   ∃ u, (qag l u ∧ part G e l v k = star G e u) ∨ (∃ m, l u m = .M ∧ part G e l v k = p4 G e l u m) := by
 unfold part
 split
 · next h => exact ⟨v, Or.inr ⟨k, h, rfl⟩⟩
 · next h =>
   split_ifs with hs
   · exact ⟨v, Or.inl ⟨hs, rfl⟩⟩
   · exact ⟨v, Or.inr ⟨qcr l v, (atO hl h hs).2.1, rfl⟩⟩
 · next h =>
   split_ifs with hs
   · exact ⟨G.nb v k, Or.inl ⟨hs, rfl⟩⟩
   · have hO : l (G.nb v k) (G.rp v k) = .O := by rw [hl.1 v k, h]; rfl
     exact ⟨G.nb v k, Or.inr ⟨qcr l (G.nb v k), (atO hl hO hs).2.1, rfl⟩⟩
theorem qh9 {u : V} {m : Fin 3} (h : l u m = .M) :
   p4 G e l (G.nb u m) (G.rp u m) = p4 G e l u m := by
 unfold p4
 rw [G.q6t, G.q84]
 ext x
 simp only [Finset.mem_insert, Finset.mem_singleton]
 tauto
theorem part_mem (v : V) (k : Fin 3) : G.he e v k ∈ part G e l v k := by
 unfold part
 split
 · next h => simp [p4]
 · next h =>
   split_ifs with hs
   · exact qhc (G.he e v) k
   · simp only [p4, (atO hl h hs).2.2, Finset.mem_insert, Finset.mem_singleton]
     tauto
 · next h =>
   have hO : l (G.nb v k) (G.rp v k) = .O := by rw [hl.1 v k, h]; rfl
   split_ifs with hs
   · rw [← G.q6t e v k]
     exact qhc (G.he e (G.nb v k)) (G.rp v k)
   · rw [← G.q6t e v k]
     simp only [p4, (atO hl hO hs).2.2, Finset.mem_insert, Finset.mem_singleton]
     tauto
theorem qjj {u : V} {m : Fin 3} (h : l u m = .M) :
   p4 G e l u m ⊆ G.edges e ∧ (p4 G e l u m).card = 3 ∧ (incidentVertices (p4 G e l u m)).card = 4 := by
 obtain ⟨hu1, hu2, -⟩ := atM hl h
 have hw : l (G.nb u m) (G.rp u m) = .M := by rw [hl.1 u m, h]; rfl
 obtain ⟨hw1, hw2, -⟩ := atM hl hw
 set w := G.nb u m with hwdef
 set y := G.nb u (qa4 l u) with hydef
 set z := G.nb w (qa4 l w) with hzdef
 have uw : u ≠ w := fun h' => G.irr u m h'.symm
 have uy : u ≠ y := fun h' => G.irr u _ h'.symm
 have wy : w ≠ y := fun h' => hu1 (G.inj u h').symm
 have wz : w ≠ z := fun h' => G.irr w _ h'.symm
 have uz : u ≠ z := by
   intro h'
   apply hw1
   apply G.inj w
   rw [← hzdef, ← h', hwdef, G.q84]
 have yz : y ≠ z := fun h' => G.tf u m (qa4 l w) (qa4 l u) (by rw [← hwdef, ← hzdef, ← hydef, h'])
 refine ⟨?_, ?_, ?_⟩
 · intro x hx
   simp only [p4, Finset.mem_insert, Finset.mem_singleton] at hx
   rcases hx with rfl | rfl | rfl <;> exact G.q8v e _ _
 · unfold p4
   refine qcv ?_ ?_ ?_
   · intro h'; exact hu1 (G.q6p e u h').symm
   · intro h'
     rcases (G.q8i e u w m (qa4 l w)).mp h' with ⟨h1, -⟩ | ⟨-, h2⟩
     · exact uw h1.symm
     · exact hw1 h2
   · intro h'
     rcases (G.q8i e u w (qa4 l u) (qa4 l w)).mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
     · exact uw h1.symm
     · exact wy h1
 · have hiv : incidentVertices (p4 G e l u m) = {e u, e w, e y, e z} := by
     ext a
     rw [qb7]
     simp only [p4, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, G.q8o,
       ← hwdef, ← hydef, ← hzdef]
     constructor
     · rintro ((h | h) | (h | h) | (h | h)) <;> simp [← h]
     · rintro (h | h | h | h) <;> simp [h]
   rw [hiv]
   exact qfp (fun h => uw (e.injective h)) (fun h => uy (e.injective h)) (fun h => uz (e.injective h))
     (fun h => wy (e.injective h)) (fun h => wz (e.injective h)) (fun h => yz (e.injective h))
theorem qbm (v : V) (k : Fin 3) :
   part G e l v k ⊆ G.edges e ∧ (part G e l v k).card = 3 ∧ (incidentVertices (part G e l v k)).card = 4 := by
 obtain ⟨u, ⟨-, hp⟩ | ⟨m, hm, hp⟩⟩ := qe3 hl v k
 · rw [hp]; exact qhi
 · rw [hp]; exact qjj hl hm
theorem qik {v : V} {k : Fin 3} (h : l v k = .I) : part G e l v k = part G e l (G.nb v k) (G.rp v k) := by
 have hO : l (G.nb v k) (G.rp v k) = .O := by rw [hl.1 v k, h]; rfl
 rw [qe9 hO]
 simp only [part, h]
theorem qhw (x : V) (i : Fin 3) : part G e l (G.nb x i) (G.rp x i) = part G e l x i := by
 cases hx : l x i with
 | O =>
   have hI : l (G.nb x i) (G.rp x i) = .I := by rw [hl.1 x i, hx]; rfl
   rw [qik hl hI, G.q84, G.qma]
 | I => exact (qik hl hx).symm
 | M =>
   have hM : l (G.nb x i) (G.rp x i) = .M := by rw [hl.1 x i, hx]; rfl
   rw [qg3 hM, qg3 hx, qh9 hl hx]
theorem qcw {x w : V} {i j : Fin 3} (h : G.he e w j = G.he e x i) : part G e l w j = part G e l x i := by
 rcases (G.q8i e x w i j).mp h.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
 · rfl
 · exact qhw hl x i
theorem qfg (v : V) (k : Fin 3) (w : V) (j : Fin 3) (hw : G.he e w j ∈ part G e l v k) :
   part G e l w j = part G e l v k := by
 obtain ⟨u, ⟨hs, hp⟩ | ⟨m, hm, hp⟩⟩ := qe3 hl v k
 · rw [hp] at hw ⊢
   have hsu : ∀ i, part G e l u i = star G e u := fun i => by rw [qe9 (qhb hl hs i), if_pos hs]
   simp only [star, Finset.mem_insert, Finset.mem_singleton] at hw
   rcases hw with h | h | h <;> rw [qcw hl h, hsu]
 · rw [hp] at hw ⊢
   obtain ⟨hu1, hu2, hu3⟩ := atM hl hm
   have hw' : l (G.nb u m) (G.rp u m) = .M := by rw [hl.1 u m, hm]; rfl
   obtain ⟨hw1, hw2, hw3⟩ := atM hl hw'
   simp only [p4, Finset.mem_insert, Finset.mem_singleton] at hw
   rcases hw with h | h | h
   · rw [qcw hl h, qg3 hm]
   · rw [qcw hl h, qe9 hu2, if_neg (qc8 hl hm), hu3]
   · rw [qcw hl h, qe9 hw2, if_neg (qc8 hl hw'), hw3, qh9 hl hm]
end Part
theorem qg0 (G : PG V) (e : V ≃ Fin N) (l : V → Fin 3 → Lab) (hl : G.qfv l) :
   admitsPartition (G.edges e) (2 * N) := by
 classical
 set parts := Finset.univ.image (fun p : V × Fin 3 => part G e l p.1 p.2) with hpdef
 have props : ∀ P ∈ parts, P ⊆ G.edges e ∧ P.card = 3 ∧ (incidentVertices P).card = 4 := by
   intro P hP
   obtain ⟨⟨v, k⟩, -, rfl⟩ := Finset.mem_image.mp hP
   exact qbm hl v k
 have hdisj : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q := by
   intro P hP Q hQ hne
   obtain ⟨⟨v, k⟩, -, rfl⟩ := Finset.mem_image.mp hP
   obtain ⟨⟨w, j⟩, -, rfl⟩ := Finset.mem_image.mp hQ
   rw [Finset.disjoint_left]
   intro x hx hx'
   obtain ⟨y, i, rfl, -⟩ := (G.mem_edges e x).mp ((qbm hl v k).1 hx)
   exact hne ((qfg hl v k y i hx).symm.trans (qfg hl w j y i hx'))
 have hU : parts.biUnion id = G.edges e := by
   ext x
   simp only [hpdef, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id]
   constructor
   · rintro ⟨P, ⟨⟨v, k⟩, rfl⟩, hx⟩
     exact (qbm hl v k).1 hx
   · intro hx
     obtain ⟨y, i, rfl, -⟩ := (G.mem_edges e x).mp hx
     exact ⟨_, ⟨⟨y, i⟩, rfl⟩, part_mem hl y i⟩
 refine ⟨parts, fun P hP => (props P hP).2.1, hdisj, hU, ?_⟩
 have hsum : ∑ P ∈ parts, (incidentVertices P).card = 4 * parts.card := by
   rw [Finset.sum_congr rfl (fun P hP => (props P hP).2.2), Finset.sum_const, smul_eq_mul, mul_comm]
 have hcard : (G.edges e).card = 3 * parts.card := by
   rw [← hU, Finset.card_biUnion (s := parts) (t := id) (fun P hP Q hQ hne => hdisj P hP Q hQ hne)]
   simp only [id]
   rw [Finset.sum_congr rfl (fun P hP => (props P hP).2.1), Finset.sum_const, smul_eq_mul, mul_comm]
 have h2 := G.qbd e
 omega
def deg (p : Finset (Edge N)) (a : Fin N) : ℕ := (p.filter (fun x => x.1 = a ∨ x.2 = a)).card
section Ext
variable (G : PG V) (e : V ≃ Fin N)
theorem q8l {x : Edge N} (hx : x ∈ G.edges e) : x.1 < x.2 := by
 simp only [edges, Finset.mem_filter] at hx
 exact hx.2.1
theorem qe5 {v : V} {x : Edge N} (hx : x ∈ G.edges e) (hv : x.1 = e v ∨ x.2 = e v) : ∃ k, x = G.he e v k := by
 have : x ∈ (G.edges e).filter (fun x => x.1 = e v ∨ x.2 = e v) := Finset.mem_filter.mpr ⟨hx, hv⟩
 rw [G.qft e v] at this
 simp only [Finset.mem_insert, Finset.mem_singleton] at this
 rcases this with h | h | h <;> exact ⟨_, h⟩
theorem qce {p : Finset (Edge N)} (hp : p ⊆ G.edges e) (v : V) :
   deg p (e v) = (Finset.univ.filter (fun k : Fin 3 => G.he e v k ∈ p)).card := by
 have : p.filter (fun x => x.1 = e v ∨ x.2 = e v) =
     (Finset.univ.filter (fun k => G.he e v k ∈ p)).image (G.he e v) := by
   ext x
   simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
   constructor
   · rintro ⟨hx, hi⟩
     obtain ⟨k, rfl⟩ := G.qe5 e (hp hx) hi
     exact ⟨k, hx, rfl⟩
   · rintro ⟨k, hk, rfl⟩
     exact ⟨hk, (G.q8o e v k (e v)).mpr (Or.inl rfl)⟩
 rw [deg, this, Finset.card_image_of_injective _ (G.q6p e v)]
structure GP (p : Finset (Edge N)) : Prop where
 sub : p ⊆ G.edges e
 c3 : p.card = 3
 iv4 : (incidentVertices p).card = 4
theorem qgb {p : Finset (Edge N)} (hp : G.GP e p) (a : Fin N) : deg p a ≤ 3 := by
 rw [← hp.c3]; exact Finset.card_filter_le _ _
theorem deg_pos {p : Finset (Edge N)} {v : V} {k : Fin 3} (hk : G.he e v k ∈ p) :
   1 ≤ deg p (e v) := by
 apply Finset.card_pos.mpr
 exact ⟨_, Finset.mem_filter.mpr ⟨hk, (G.q8o e v k (e v)).mpr (Or.inl rfl)⟩⟩
theorem qgi {p : Finset (Edge N)} {v : V} {k : Fin 3} (hk : G.he e v k ∈ p) :
   1 ≤ deg p (e (G.nb v k)) := by
 apply Finset.card_pos.mpr
 exact ⟨_, Finset.mem_filter.mpr ⟨hk, (G.q8o e v k _).mpr (Or.inr rfl)⟩⟩
theorem qfa {y z : Edge N} (hy : y ∈ G.edges e) (hz : z ∈ G.edges e) (h1 : y.1 = z.1 ∨ y.1 = z.2)
   (h2 : y.2 = z.1 ∨ y.2 = z.2) : y = z := by
 have ly := G.q8l e hy
 have lz := G.q8l e hz
 rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
 · rw [h1, h2] at ly; exact absurd ly (lt_irrefl _)
 · exact Prod.ext h1 h2
 · rw [h1, h2] at ly; exact absurd (lt_trans ly lz) (lt_irrefl _)
 · rw [h1, h2] at ly; exact absurd ly (lt_irrefl _)
theorem qie {u1 u2 u3 : V} (h12 : ∃ j, G.nb u1 j = u2) (h13 : ∃ j, G.nb u1 j = u3)
   (h23 : ∃ j, G.nb u2 j = u3) : False := by
 obtain ⟨j1, rfl⟩ := h12
 obtain ⟨j2, rfl⟩ := h13
 obtain ⟨j3, h⟩ := h23
 exact G.tf u1 j1 j3 j2 h
theorem adj_edge {y : Edge N} (hy : y ∈ G.edges e) : ∃ u j, e u = y.1 ∧ e (G.nb u j) = y.2 := by
 obtain ⟨v, k, rfl, hlt⟩ := (G.mem_edges e y).mp hy
 refine ⟨v, k, ?_, ?_⟩ <;> simp [he, hlt]
theorem qgw {y : Edge N} (hy : y ∈ G.edges e) {u w : V} (hu : e u = y.1 ∨ e u = y.2)
   (hw : e w = y.1 ∨ e w = y.2) (huw : u ≠ w) : ∃ j, G.nb u j = w := by
 obtain ⟨a, j, ha, hb⟩ := G.adj_edge e hy
 have hab : ∀ x : V, (e x = y.1 ∨ e x = y.2) → x = a ∨ x = G.nb a j := by
   intro x hx
   rcases hx with hx | hx
   · left; exact e.injective (hx.trans ha.symm)
   · right; exact e.injective (hx.trans hb.symm)
 rcases hab u hu with h1 | h1 <;> rcases hab w hw with h2 | h2
 · exact absurd (h1.trans h2.symm) huw
 · exact ⟨j, by rw [h1, h2]⟩
 · exact ⟨G.rp a j, by rw [h1, h2, G.q84]⟩
 · exact absurd (h1.trans h2.symm) huw
def cont (y : Edge N) (a : Fin N) : Prop := y.1 = a ∨ y.2 = a
instance (y : Edge N) (a : Fin N) : Decidable (cont y a) := by unfold cont; infer_instance
theorem qii {y z : Edge N} (hy : y ∈ G.edges e) (hz : z ∈ G.edges e) {a b : Fin N} (hab : a ≠ b)
   (ya : cont y a) (yb : cont y b) (za : cont z a) (zb : cont z b) : y = z := by
 have ly := G.q8l e hy
 have lz := G.q8l e hz
 unfold cont at ya yb za zb
 rw [Fin.lt_def] at ly lz
 have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
 simp only [Fin.ext_iff] at ya yb za zb
 apply Prod.ext <;> apply Fin.ext <;> omega
theorem qfb {y : Edge N} (hy : y ∈ G.edges e) {c : Fin N} (hc : cont y c) : ∃ t, cont y t ∧ t ≠ c := by
 have ly := G.q8l e hy
 by_cases h : y.1 = c
 · exact ⟨y.2, Or.inr rfl, fun h' => by rw [h', ← h] at ly; exact lt_irrefl _ ly⟩
 · exact ⟨y.1, Or.inl rfl, h⟩
theorem qh0 {x y : Edge N} (hx : x ∈ G.edges e) (hy : y ∈ G.edges e) (hxy : x ≠ y) :
   ∃ c, cont y c ∧ ¬ cont x c := by
 by_contra h
 push Not at h
 have h1 := h y.1 (Or.inl rfl)
 have h2 := h y.2 (Or.inr rfl)
 unfold cont at h1 h2
 exact hxy (G.qfa e hy hx (by rcases h1 with h1 | h1 <;> simp [h1]) (by rcases h2 with h2 | h2 <;> simp [h2])).symm
theorem qcu {x y z : Edge N} {t : Fin N} (h : cont x t ∨ cont y t ∨ cont z t) :
   t ∈ incidentVertices ({x, y, z} : Finset (Edge N)) := by
 rw [qb7]
 rcases h with h | h | h
 · exact ⟨x, by simp, h⟩
 · exact ⟨y, by simp, h⟩
 · exact ⟨z, by simp, h⟩
theorem qdi {q : Edge N} (hq : q ∈ G.edges e) {c s : Fin N} (hqc : cont q c) (hqs : cont q s)
   (hsc : s ≠ c) : ∃ j, G.nb (e.symm c) j = e.symm s :=
 G.qgw e hq (by simp only [Equiv.apply_symm_apply]; exact hqc.imp Eq.symm Eq.symm)
   (by simp only [Equiv.apply_symm_apply]; exact hqs.imp Eq.symm Eq.symm) (fun h => hsc (e.symm.injective h).symm)
theorem qlg {p : Finset (Edge N)} (hp : p ⊆ G.edges e) (hc : p.card = 3) : 4 ≤ (incidentVertices p).card := by
 by_contra hlt
 push Not at hlt
 obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc
 have hx : x ∈ G.edges e := hp (by simp)
 have hy : y ∈ G.edges e := hp (by simp)
 have hz : z ∈ G.edges e := hp (by simp)
 have lx := G.q8l e hx
 obtain ⟨c, hcy, hcx⟩ := G.qh0 e hx hy hxy
 have c1 : c ≠ x.1 := fun h => hcx (Or.inl h.symm)
 have c2 : c ≠ x.2 := fun h => hcx (Or.inr h.symm)
 have hS : ({x.1, x.2, c} : Finset (Fin N)) = incidentVertices {x, y, z} := by
   apply Finset.eq_of_subset_of_card_le
   · intro t ht
     simp only [Finset.mem_insert, Finset.mem_singleton] at ht
     rcases ht with rfl | rfl | rfl
     · exact qcu (Or.inl (Or.inl rfl))
     · exact qcu (Or.inl (Or.inr rfl))
     · exact qcu (Or.inr (Or.inl hcy))
   · rw [qcv (ne_of_lt lx) (Ne.symm c1) (Ne.symm c2)]
     omega
 have inS : ∀ t, (cont y t ∨ cont z t) → t = x.1 ∨ t = x.2 ∨ t = c := by
   intro t ht
   have := qcu (x := x) (Or.inr ht)
   rw [← hS] at this
   simpa using this
 obtain ⟨c', hcz, hcx'⟩ := G.qh0 e hx hz hxz
 have hc' : c' = c := by
   rcases inS c' (Or.inr hcz) with h | h | h
   · exact absurd (Or.inl h.symm) hcx'
   · exact absurd (Or.inr h.symm) hcx'
   · exact h
 rw [hc'] at hcz
 obtain ⟨t, hty, htc⟩ := G.qfb e hy hcy
 obtain ⟨t', htz, htc'⟩ := G.qfb e hz hcz
 have ht : t = x.1 ∨ t = x.2 := by
   rcases inS t (Or.inl hty) with h | h | h
   · exact Or.inl h
   · exact Or.inr h
   · exact absurd h htc
 have ht' : t' = x.1 ∨ t' = x.2 := by
   rcases inS t' (Or.inr htz) with h | h | h
   · exact Or.inl h
   · exact Or.inr h
   · exact absurd h htc'
 by_cases htt : t = t'
 · rw [← htt] at htz
   exact hyz (G.qii e hy hz (Ne.symm htc) hcy hty hcz htz)
 ·
   have a12 : e.symm x.1 ≠ e.symm x.2 := fun h => (ne_of_lt lx) (e.symm.injective h)
   have a31 : e.symm c ≠ e.symm x.1 := fun h => c1 (e.symm.injective h)
   have a32 : e.symm c ≠ e.symm x.2 := fun h => c2 (e.symm.injective h)
   have adj12 := G.qdi e hx (c := x.1) (s := x.2) (Or.inl rfl) (Or.inr rfl) (ne_of_lt lx).symm
   have e1 := G.qdi e hy hcy hty htc
   have e2 := G.qdi e hz hcz htz htc'
   rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
   · exact htt rfl
   · exact G.qie e1 e2 adj12
   · exact G.qie e2 e1 adj12
   · exact htt rfl
theorem q7d (v : V) (k : Fin 3) (t : Fin N) : cont (G.he e v k) t ↔ (e v = t ∨ e (G.nb v k) = t) :=
 G.q8o e v k t
theorem qem {p : Finset (Edge N)} (hp : G.GP e p) {v : V} {k : Fin 3} (hk : G.he e v k ∈ p)
   (h1 : deg p (e v) = 1) : ∀ i, G.he e v i ∈ p → i = k := by
 rw [G.qce e hp.sub] at h1
 obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
 have hk' : k ∈ Finset.univ.filter (fun i => G.he e v i ∈ p) := by simp [hk]
 rw [ha, Finset.mem_singleton] at hk'
 intro i hi
 have : i ∈ Finset.univ.filter (fun i => G.he e v i ∈ p) := by simp [hi]
 rw [ha, Finset.mem_singleton] at this
 rw [this, hk']
theorem f3 {p : Finset (Edge N)} (hp : G.GP e p) {v : V} (h : deg p (e v) = 3) (k : Fin 3) :
   deg p (e (G.nb v k)) = 1 := by
 rw [G.qce e hp.sub] at h
 have hall : ∀ i, G.he e v i ∈ p := by
   have := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h)
   intro i
   have hi : i ∈ Finset.univ.filter (fun i => G.he e v i ∈ p) := by rw [this]; simp
   simpa using hi
 have hpe : p = {G.he e v 0, G.he e v 1, G.he e v 2} := by
   symm
   apply Finset.eq_of_subset_of_card_le
   · intro x hx
     simp only [Finset.mem_insert, Finset.mem_singleton] at hx
     rcases hx with rfl | rfl | rfl <;> exact hall _
   · rw [hp.c3]
     exact le_of_eq (qcv (fun h => absurd (G.q6p e v h) (by decide))
       (fun h => absurd (G.q6p e v h) (by decide)) (fun h => absurd (G.q6p e v h) (by decide))).symm
 rw [G.qce e hp.sub]
 have : Finset.univ.filter (fun j => G.he e (G.nb v k) j ∈ p) = {G.rp v k} := by
   ext j
   simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
   constructor
   · intro hj
     rw [hpe] at hj
     have : ∃ i, G.he e (G.nb v k) j = G.he e v i := by
       simp only [Finset.mem_insert, Finset.mem_singleton] at hj
       rcases hj with h | h | h <;> exact ⟨_, h⟩
     obtain ⟨i, hi⟩ := this
     rcases (G.q8i e v (G.nb v k) i j).mp hi.symm with ⟨h1, -⟩ | ⟨h1, h2⟩
     · exact absurd h1 (G.irr v k)
     · rw [h2, G.inj v h1]
   · rintro rfl
     rw [G.q6t]
     exact hall k
 rw [this, Finset.card_singleton]
theorem fi {p : Finset (Edge N)} (hp : G.GP e p) {v : V} {k : Fin 3} (hk : G.he e v k ∈ p)
   (h1 : deg p (e v) = 1) (h2 : deg p (e (G.nb v k)) = 1) : False := by
 have ov := G.qem e hp hk h1
 have hk' : G.he e (G.nb v k) (G.rp v k) ∈ p := by rw [G.q6t]; exact hk
 have ow := G.qem e hp hk' h2
 have hq : (p.erase (G.he e v k)).card = 2 := by rw [Finset.card_erase_of_mem hk, hp.c3]
 obtain ⟨y, z, hyz, hq'⟩ := Finset.card_eq_two.mp hq
 have hyp : y ∈ p.erase (G.he e v k) := by rw [hq']; simp
 have hzp : z ∈ p.erase (G.he e v k) := by rw [hq']; simp
 have noc : ∀ t ∈ p.erase (G.he e v k), ¬ cont t (e v) ∧ ¬ cont t (e (G.nb v k)) := by
   intro t ht
   obtain ⟨htne, htp⟩ := Finset.mem_erase.mp ht
   constructor
   · intro hc
     obtain ⟨i, rfl⟩ := G.qe5 e (hp.sub htp) hc
     exact htne (by rw [ov i htp])
   · intro hc
     obtain ⟨j, rfl⟩ := G.qe5 e (hp.sub htp) hc
     exact htne (by rw [ow j htp, G.q6t])
 have hy := hp.sub (Finset.mem_of_mem_erase hyp)
 have hz := hp.sub (Finset.mem_of_mem_erase hzp)
 have ly := G.q8l e hy
 obtain ⟨y1, y2⟩ := noc y hyp
 obtain ⟨z1, z2⟩ := noc z hzp
 have hvw : e v ≠ e (G.nb v k) := fun h => G.irr v k (e.injective h).symm
 have mem : ∀ t, (cont (G.he e v k) t ∨ cont y t ∨ cont z t) → t ∈ incidentVertices p := by
   intro t ht
   rw [qb7]
   rcases ht with ht | ht | ht
   · exact ⟨_, hk, ht⟩
   · exact ⟨y, Finset.mem_of_mem_erase hyp, ht⟩
   · exact ⟨z, Finset.mem_of_mem_erase hzp, ht⟩
 have hS : ({e v, e (G.nb v k), y.1, y.2} : Finset (Fin N)) = incidentVertices p := by
   apply Finset.eq_of_subset_of_card_le
   · intro t ht
     simp only [Finset.mem_insert, Finset.mem_singleton] at ht
     rcases ht with rfl | rfl | rfl | rfl
     · exact mem _ (Or.inl ((G.q7d e v k _).mpr (Or.inl rfl)))
     · exact mem _ (Or.inl ((G.q7d e v k _).mpr (Or.inr rfl)))
     · exact mem _ (Or.inr (Or.inl (Or.inl rfl)))
     · exact mem _ (Or.inr (Or.inl (Or.inr rfl)))
   · rw [hp.iv4, qfp hvw (fun h => y1 (Or.inl h.symm)) (fun h => y1 (Or.inr h.symm))
       (fun h => y2 (Or.inl h.symm)) (fun h => y2 (Or.inr h.symm)) (ne_of_lt ly)]
 have inS : ∀ t, cont z t → t = y.1 ∨ t = y.2 := by
   intro t ht
   have := mem t (Or.inr (Or.inr ht))
   rw [← hS] at this
   simp only [Finset.mem_insert, Finset.mem_singleton] at this
   rcases this with h | h | h | h
   · exact absurd (h ▸ ht) z1
   · exact absurd (h ▸ ht) z2
   · exact Or.inl h
   · exact Or.inr h
 apply hyz
 symm
 apply G.qfa e hz hy
 · rcases inS z.1 (Or.inl rfl) with h | h
   · exact Or.inl h
   · exact Or.inr h
 · rcases inS z.2 (Or.inr rfl) with h | h
   · exact Or.inl h
   · exact Or.inr h
theorem qlb {x y z : Edge N} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (t : Fin N) :
   deg {x, y, z} t = (if cont x t then 1 else 0) + (if cont y t then 1 else 0) + (if cont z t then 1 else 0) := by
 unfold deg
 rw [Finset.card_filter, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
 simp only [cont]
 ring
theorem f2 {p : Finset (Edge N)} (hp : G.GP e p) {v : V} (h : deg p (e v) = 2) {i j : Fin 3} (hij : i ≠ j)
   (hi : G.he e v i ∈ p) (hj : G.he e v j ∈ p) :
   (deg p (e (G.nb v i)) = 1 ∧ deg p (e (G.nb v j)) = 2) ∨
   (deg p (e (G.nb v i)) = 2 ∧ deg p (e (G.nb v j)) = 1) := by
 have only : ∀ t, G.he e v t ∈ p → t = i ∨ t = j := by
   intro t ht
   by_contra hc
   push Not at hc
   rw [G.qce e hp.sub] at h
   have hsub : ({i, j, t} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun k => G.he e v k ∈ p) := by
     intro k hk
     simp only [Finset.mem_insert, Finset.mem_singleton] at hk
     rcases hk with rfl | rfl | rfl <;> simp [hi, hj, ht]
   have := Finset.card_le_card hsub
   rw [qcv hij (Ne.symm hc.1) (Ne.symm hc.2), h] at this
   omega
 set x := G.he e v i with hxdef
 set y := G.he e v j with hydef
 have hxy : x ≠ y := fun h' => hij (G.q6p e v h')
 have hq : ((p.erase x).erase y).card = 1 := by
   rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hj⟩), Finset.card_erase_of_mem hi, hp.c3]
 obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hq
 have hgm : g ∈ (p.erase x).erase y := by rw [hg]; simp
 obtain ⟨hgy, hgm'⟩ := Finset.mem_erase.mp hgm
 obtain ⟨hgx, hgp⟩ := Finset.mem_erase.mp hgm'
 have hpe : p = {x, y, g} := by
   symm
   apply Finset.eq_of_subset_of_card_le
   · intro w hw
     simp only [Finset.mem_insert, Finset.mem_singleton] at hw
     rcases hw with rfl | rfl | rfl
     · exact hi
     · exact hj
     · exact hgp
   · rw [hp.c3, qcv hxy (Ne.symm hgx) (Ne.symm hgy)]
 have hg_e : g ∈ G.edges e := hp.sub hgp
 have gv : ¬ cont g (e v) := by
   intro hc
   obtain ⟨t, ht⟩ := G.qe5 e hg_e hc
   rcases only t (ht ▸ hgp) with rfl | rfl
   · exact hgx ht
   · exact hgy ht
 set a := e (G.nb v i) with hadef
 set b := e (G.nb v j) with hbdef
 have hab : a ≠ b := fun h' => hij (G.inj v (e.injective h'))
 have hva : e v ≠ a := fun h' => G.irr v i (e.injective h').symm
 have hvb : e v ≠ b := fun h' => G.irr v j (e.injective h').symm
 have xa : cont x a := (G.q7d e v i a).mpr (Or.inr rfl)
 have yb : cont y b := (G.q7d e v j b).mpr (Or.inr rfl)
 have ya : ¬ cont y a := fun hc => by
   rcases (G.q7d e v j a).mp hc with h' | h'
   · exact hva h'
   · exact hab h'.symm
 have xb : ¬ cont x b := fun hc => by
   rcases (G.q7d e v i b).mp hc with h' | h'
   · exact hvb h'
   · exact hab h'
 have da : deg p a = 1 + (if cont g a then 1 else 0) := by
   rw [hpe, qlb hxy (Ne.symm hgx) (Ne.symm hgy), if_pos xa, if_neg ya]
 have db : deg p b = 1 + (if cont g b then 1 else 0) := by
   rw [hpe, qlb hxy (Ne.symm hgx) (Ne.symm hgy), if_neg xb, if_pos yb]
 have lg := G.q8l e hg_e
 by_cases ga : cont g a <;> by_cases gb : cont g b
 ·
   exfalso
   have hsub : incidentVertices p ⊆ {e v, a, b} := by
     intro t ht
     rw [qb7] at ht
     obtain ⟨w, hw, hwt⟩ := ht
     rw [hpe] at hw
     simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
     rcases hw with rfl | rfl | rfl
     · rcases (G.q7d e v i t).mp hwt with h' | h' <;> simp [← h', hadef]
     · rcases (G.q7d e v j t).mp hwt with h' | h' <;> simp [← h', hbdef]
     · simp only [cont] at ga gb
       rcases hwt with h' | h' <;> rcases ga with h1 | h1 <;> rcases gb with h2 | h2
       · exact absurd (h1.symm.trans h2) hab
       · exact Or.inr (Or.inl (h'.symm.trans h1))
       · exact Or.inr (Or.inr (h'.symm.trans h2))
       · exact absurd (h1.symm.trans h2) hab
       · exact absurd (h1.symm.trans h2) hab
       · exact Or.inr (Or.inr (h'.symm.trans h2))
       · exact Or.inr (Or.inl (h'.symm.trans h1))
       · exact absurd (h1.symm.trans h2) hab
   have := Finset.card_le_card hsub
   rw [hp.iv4] at this
   have := (Finset.card_le_three : ({e v, a, b} : Finset (Fin N)).card ≤ 3)
   omega
 · right; rw [da, db, if_pos ga, if_neg gb]; norm_num
 · left; rw [da, db, if_neg ga, if_pos gb]; norm_num
 ·
   exfalso
   have h1 : g.1 ≠ g.2 := ne_of_lt lg
   have hsub : ({e v, a, b, g.1, g.2} : Finset (Fin N)) ⊆ incidentVertices p := by
     intro t ht
     rw [qb7]
     simp only [Finset.mem_insert, Finset.mem_singleton] at ht
     rcases ht with rfl | rfl | rfl | rfl | rfl
     · exact ⟨x, hi, (G.q7d e v i _).mpr (Or.inl rfl)⟩
     · exact ⟨x, hi, xa⟩
     · exact ⟨y, hj, yb⟩
     · exact ⟨g, hgp, Or.inl rfl⟩
     · exact ⟨g, hgp, Or.inr rfl⟩
   have := Finset.card_le_card hsub
   rw [hp.iv4] at this
   have g1v : g.1 ≠ e v := fun h' => gv (Or.inl h')
   have g2v : g.2 ≠ e v := fun h' => gv (Or.inr h')
   have g1a : g.1 ≠ a := fun h' => ga (Or.inl h')
   have g2a : g.2 ≠ a := fun h' => ga (Or.inr h')
   have g1b : g.1 ≠ b := fun h' => gb (Or.inl h')
   have g2b : g.2 ≠ b := fun h' => gb (Or.inr h')
   rw [Finset.card_insert_of_notMem (by simp [hva, hvb, Ne.symm g1v, Ne.symm g2v]),
     qfp hab (Ne.symm g1a) (Ne.symm g2a) (Ne.symm g1b) (Ne.symm g2b) h1] at this
   omega
theorem fne {p : Finset (Edge N)} (hp : G.GP e p) {v : V} {k : Fin 3} (hk : G.he e v k ∈ p) :
   deg p (e v) ≠ deg p (e (G.nb v k)) ∨ (deg p (e v) = 2 ∧ deg p (e (G.nb v k)) = 2) := by
 have a1 := G.deg_pos e hk
 have b1 := G.qgi e hk
 have a3 := G.qgb e hp (e v)
 have b3 := G.qgb e hp (e (G.nb v k))
 by_cases ha : deg p (e v) = 3
 · left; rw [ha, G.f3 e hp ha k]; omega
 by_cases hb : deg p (e (G.nb v k)) = 3
 · left
   have hk' : G.he e (G.nb v k) (G.rp v k) ∈ p := by rw [G.q6t]; exact hk
   have := G.f3 e hp hb (G.rp v k)
   rw [G.q84] at this
   rw [this, hb]; omega
 by_cases h1 : deg p (e v) = 1 ∧ deg p (e (G.nb v k)) = 1
 · exact absurd (G.fi e hp hk h1.1 h1.2) id
 omega
end Ext
def q5k (a b : ℕ) : Lab := if a = 2 ∧ b = 2 then .M else if b < a then .O else .I
theorem qhz {a b : ℕ} (h : a ≠ b ∨ (a = 2 ∧ b = 2)) : q5k b a = (q5k a b).flip := by
 unfold q5k
 split_ifs <;> first | rfl | omega
theorem ok3 : okv (q5k 3 1) (q5k 3 1) (q5k 3 1) := by decide
theorem qm6 {b0 b1 b2 : ℕ} (h0 : 2 ≤ b0) (h0' : b0 ≤ 3) (h1 : 2 ≤ b1) (h1' : b1 ≤ 3) (h2 : 2 ≤ b2)
   (h2' : b2 ≤ 3) : okv (q5k 1 b0) (q5k 1 b1) (q5k 1 b2) := by
 interval_cases b0 <;> interval_cases b1 <;> interval_cases b2 <;> decide
theorem qln {b0 b1 b2 : ℕ} (h01 : (b0 = 1 ∧ b1 = 2) ∨ (b0 = 2 ∧ b1 = 1)) (h2 : 2 ≤ b2) (h2' : b2 ≤ 3) :
   okv (q5k 2 b0) (q5k 2 b1) (q5k 1 b2) := by
 rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases b2 <;> decide
theorem qmf {b0 b1 b2 : ℕ} (h12 : (b1 = 1 ∧ b2 = 2) ∨ (b1 = 2 ∧ b2 = 1)) (h0 : 2 ≤ b0) (h0' : b0 ≤ 3) :
   okv (q5k 1 b0) (q5k 2 b1) (q5k 2 b2) := by
 rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases b0 <;> decide
theorem qlq {b0 b1 b2 : ℕ} (h02 : (b0 = 1 ∧ b2 = 2) ∨ (b0 = 2 ∧ b2 = 1)) (h1 : 2 ≤ b1) (h1' : b1 ≤ 3) :
   okv (q5k 2 b0) (q5k 1 b1) (q5k 2 b2) := by
 rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases b1 <;> decide
theorem qmy {α : Type} [DecidableEq α] (P : Fin 3 → α) (k : Fin 3) :
   (Finset.univ.filter (fun i => P i = P k)).card =
     (if P 0 = P k then 1 else 0) + (if P 1 = P k then 1 else 0) + (if P 2 = P k then 1 else 0) := by
 rw [Finset.card_filter, Fin.sum_univ_three]
theorem qgh (G : PG V) (e : V ≃ Fin N) (h : admitsPartition (G.edges e) (2 * N)) :
   ∃ l, G.qfv l := by
 classical
 obtain ⟨parts, hc3, hdisj, hU, hsum⟩ := h
 have hsub : ∀ p ∈ parts, p ⊆ G.edges e := fun p hp x hx => by
   rw [← hU]; exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
 have hcard : (G.edges e).card = 3 * parts.card := by
   rw [← hU, Finset.card_biUnion (s := parts) (t := id) (fun P hP Q hQ hne => hdisj P hP Q hQ hne)]
   simp only [id]
   rw [Finset.sum_congr rfl (fun P hP => hc3 P hP), Finset.sum_const, smul_eq_mul, mul_comm]
 have h2 := G.qbd e
 have hge : ∀ p ∈ parts, 4 ≤ (incidentVertices p).card := fun p hp => G.qlg e (hsub p hp) (hc3 p hp)
 have h4 : ∀ p ∈ parts, (incidentVertices p).card = 4 := by
   have hle : ∑ p ∈ parts, (4 : ℕ) ≤ ∑ p ∈ parts, (incidentVertices p).card := Finset.sum_le_sum hge
   have heq : ∑ p ∈ parts, (4 : ℕ) = ∑ p ∈ parts, (incidentVertices p).card := by
     apply le_antisymm hle
     rw [Finset.sum_const, smul_eq_mul]
     omega
   intro p hp
   exact ((Finset.sum_eq_sum_iff_of_le hge).mp heq p hp).symm
 have hgp : ∀ p ∈ parts, G.GP e p := fun p hp => ⟨hsub p hp, hc3 p hp, h4 p hp⟩
 have hex : ∀ x ∈ G.edges e, ∃ p ∈ parts, x ∈ p := fun x hx => by
   rw [← hU] at hx
   obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
   exact ⟨p, hp, hx⟩
 let pof : Edge N → Finset (Edge N) := fun x => if hx : ∃ p ∈ parts, x ∈ p then hx.choose else ∅
 have pof_spec : ∀ x ∈ G.edges e, pof x ∈ parts ∧ x ∈ pof x := by
   intro x hx
   have hx' := hex x hx
   simp only [pof, hx', dif_pos]
   exact hx'.choose_spec
 have pof_uniq : ∀ x ∈ G.edges e, ∀ p ∈ parts, x ∈ p → pof x = p := by
   intro x hx p hp hxp
   obtain ⟨h1, h2⟩ := pof_spec x hx
   by_contra hne
   exact Finset.disjoint_left.mp (hdisj _ h1 _ hp hne) h2 hxp
 let l : V → Fin 3 → Lab := fun v k =>
   q5k (deg (pof (G.he e v k)) (e v)) (deg (pof (G.he e v k)) (e (G.nb v k)))
 refine ⟨l, ?_, ?_⟩
 · intro v k
   simp only [l, G.q6t, G.q84]
   obtain ⟨hP, hx⟩ := pof_spec _ (G.q8v e v k)
   exact qhz (G.fne e (hgp _ hP) hx)
 · intro v
   set P : Fin 3 → Finset (Edge N) := fun k => pof (G.he e v k) with hPdef
   have hPp : ∀ k, P k ∈ parts := fun k => (pof_spec _ (G.q8v e v k)).1
   have hPm : ∀ k, G.he e v k ∈ P k := fun k => (pof_spec _ (G.q8v e v k)).2
   have hmemP : ∀ i k, G.he e v i ∈ P k ↔ P i = P k := by
     intro i k
     constructor
     · intro h; exact pof_uniq _ (G.q8v e v i) _ (hPp k) h
     · intro h; rw [← h]; exact hPm i
   have hd : ∀ k, deg (P k) (e v) =
       (if P 0 = P k then 1 else 0) + (if P 1 = P k then 1 else 0) + (if P 2 = P k then 1 else 0) := by
     intro k
     rw [G.qce e (hsub _ (hPp k)) v, ← qmy P k]
     congr 1
     ext i
     simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmemP]
   have hb3 : ∀ k, deg (P k) (e (G.nb v k)) ≤ 3 := fun k => G.qgb e (hgp _ (hPp k)) _
   have hb1 : ∀ k, 1 ≤ deg (P k) (e (G.nb v k)) := fun k => G.qgi e (hPm k)
   have hfi : ∀ k, deg (P k) (e v) = 1 → 2 ≤ deg (P k) (e (G.nb v k)) := by
     intro k hk
     have := hb1 k
     by_contra hc
     exact G.fi e (hgp _ (hPp k)) (hPm k) hk (by omega)
   show okv (q5k (deg (P 0) (e v)) (deg (P 0) (e (G.nb v 0)))) (q5k (deg (P 1) (e v)) (deg (P 1) (e (G.nb v 1))))
     (q5k (deg (P 2) (e v)) (deg (P 2) (e (G.nb v 2))))
   by_cases h01 : P 0 = P 1 <;> by_cases h12 : P 1 = P 2 <;> by_cases h02 : P 0 = P 2
   · have d0 : deg (P 0) (e v) = 3 := by rw [hd]; simp [h01, h12]
     have d1 : deg (P 1) (e v) = 3 := by rw [hd]; simp [h01, h12]
     have d2 : deg (P 2) (e v) = 3 := by rw [hd]; simp [h01, h12]
     rw [d0, d1, d2, G.f3 e (hgp _ (hPp 0)) d0, G.f3 e (hgp _ (hPp 1)) d1, G.f3 e (hgp _ (hPp 2)) d2]
     exact ok3
   · exact absurd (h01.trans h12) h02
   · exact absurd (h01.symm.trans h02) h12
   · have d0 : deg (P 0) (e v) = 2 := by rw [hd]; simp [h01, h12, Ne.symm h12]
     have d1 : deg (P 1) (e v) = 2 := by rw [hd]; simp [h01, h12, Ne.symm h12]
     have d2 : deg (P 2) (e v) = 1 := by rw [hd]; simp [h01, h12, Ne.symm h12]
     have hf := G.f2 e (hgp _ (hPp 0)) d0 (i := 0) (j := 1) (by decide) (hPm 0) ((hmemP 1 0).mpr h01.symm)
     have b2 := hfi 2 d2
     rw [d0, d1, d2, ← h01]
     exact qln hf b2 (hb3 2)
   · exact absurd (h02.trans h12.symm) h01
   · have d0 : deg (P 0) (e v) = 1 := by rw [hd]; simp [h12, h01, Ne.symm h01, h02, Ne.symm h02]
     have d1 : deg (P 1) (e v) = 2 := by rw [hd]; simp [h12, h01, Ne.symm h01, h02, Ne.symm h02]
     have d2 : deg (P 2) (e v) = 2 := by rw [hd]; simp [h12, h01, Ne.symm h01, h02, Ne.symm h02]
     have hf := G.f2 e (hgp _ (hPp 1)) d1 (i := 1) (j := 2) (by decide) (hPm 1) ((hmemP 2 1).mpr h12.symm)
     have b0 := hfi 0 d0
     rw [d0, d1, d2, ← h12]
     exact qmf hf b0 (hb3 0)
   · have d0 : deg (P 0) (e v) = 2 := by rw [hd]; simp [h02, h01, Ne.symm h01, h12, Ne.symm h12]
     have d1 : deg (P 1) (e v) = 1 := by rw [hd]; simp [h02, h01, Ne.symm h01, h12, Ne.symm h12]
     have d2 : deg (P 2) (e v) = 2 := by rw [hd]; simp [h02, h01, Ne.symm h01, h12, Ne.symm h12]
     have hf := G.f2 e (hgp _ (hPp 0)) d0 (i := 0) (j := 2) (by decide) (hPm 0) ((hmemP 2 0).mpr h02.symm)
     have b1 := hfi 1 d1
     rw [d0, d1, d2, ← h02]
     exact qlq hf b1 (hb3 1)
   · have d0 : deg (P 0) (e v) = 1 := by
       rw [hd]; simp [h01, Ne.symm h01, h12, Ne.symm h12, h02, Ne.symm h02]
     have d1 : deg (P 1) (e v) = 1 := by
       rw [hd]; simp [h01, Ne.symm h01, h12, Ne.symm h12, h02, Ne.symm h02]
     have d2 : deg (P 2) (e v) = 1 := by
       rw [hd]; simp [h01, Ne.symm h01, h12, Ne.symm h12, h02, Ne.symm h02]
     have b0 := hfi 0 d0
     have b1 := hfi 1 d1
     have b2 := hfi 2 d2
     rw [d0, d1, d2]
     exact qm6 b0 (hb3 0) b1 (hb3 1) b2 (hb3 2)
end PG
end G43
namespace G43
open OMA.S_mo_43679
structure q9x where
 numVars : ℕ
 clauses : List (Fin numVars × Fin numVars × Fin numVars)
def q9x.q9f (Φ : q9x) : Prop :=
 ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, ¬ (τ c.1 = τ c.2.1 ∧ τ c.2.1 = τ c.2.2)
def att : ℕ → ℕ → ℕ
 | 0, 0 => 0 | 0, 1 => 2 | 0, _ => 6
 | 1, 0 => 0 | 1, 1 => 4 | 1, _ => 6
 | _, 0 => 1 | _, 1 => 3 | _, _ => 5
def U (μ : ℕ) : ℕ := 16 + 8 * μ
def mp (μ : ℕ) : ℕ × ℕ :=
 if μ = 0 then (1, 2) else if μ = 1 then (4, 5) else
 match (μ - 2) % 6 with
 | 0 => (8 + 3 * ((μ - 2) / 6), 7 + 3 * ((μ - 2) / 6))
 | 1 => (7 + 3 * ((μ - 2) / 6), 176)
 | 2 => (7 + 3 * ((μ - 2) / 6), 9 + 3 * ((μ - 2) / 6))
 | 3 => (8 + 3 * ((μ - 2) / 6), att ((μ - 2) / 6) 0)
 | 4 => (9 + 3 * ((μ - 2) / 6), att ((μ - 2) / 6) 1)
 | _ => (9 + 3 * ((μ - 2) / 6), att ((μ - 2) / 6) 2)
def cv : ℕ → ℕ → ℕ
 | 0, 0 => 1 | 0, 1 => U 5 | 0, _ => U 11
 | 1, 0 => 0 | 1, 1 => U 0 | 1, _ => U 17
 | 2, 0 => U 0 | 2, 1 => 3 | 2, _ => U 6
 | 3, 0 => 2 | 3, 1 => 4 | 3, _ => U 18
 | 4, 0 => 3 | 4, 1 => U 1 | 4, _ => U 12
 | 5, 0 => U 1 | 5, 1 => 6 | 5, _ => U 19
 | _, 0 => 5 | _, 1 => U 7 | _, _ => U 13
def tv : ℕ → ℕ → ℕ → ℕ
 | 0, r, 0 => U (2 + 6 * r) | 0, r, 1 => U (3 + 6 * r) | 0, r, _ => U (4 + 6 * r)
 | 1, r, 0 => U (2 + 6 * r) | 1, r, 1 => U (5 + 6 * r) | 1, _, _ => 176
 | _, r, 0 => U (4 + 6 * r) | _, r, 1 => U (6 + 6 * r) | _, r, _ => U (7 + 6 * r)
def bv : ℕ → ℕ → ℕ → ℕ
 | 0, μ, 0 => U μ + 1 | 0, μ, 1 => (mp μ).1 | 0, μ, _ => (mp μ).2
 | 1, μ, 0 => U μ | 1, μ, 1 => U μ + 2 | 1, μ, _ => U μ + 5
 | 2, μ, 0 => U μ + 1 | 2, μ, 1 => U μ + 6 | 2, μ, _ => U μ + 7
 | 3, μ, 0 => U μ + 5 | 3, μ, 1 => U μ + 6 | 3, μ, _ => U μ + 7
 | 4, μ, 0 => U μ + 5 | 4, μ, 1 => U μ + 6 | 4, μ, _ => U μ + 7
 | 5, μ, 0 => U μ + 1 | 5, μ, 1 => U μ + 3 | 5, μ, _ => U μ + 4
 | 6, μ, 0 => U μ + 2 | 6, μ, 1 => U μ + 3 | 6, μ, _ => U μ + 4
 | _, μ, 0 => U μ + 2 | _, μ, 1 => U μ + 3 | _, μ, _ => U μ + 4
def tn (i k : ℕ) : ℕ :=
 if i < 7 then cv i k
 else if i < 16 then tv ((i - 7) % 3) ((i - 7) / 3) k
 else bv ((i - 16) % 8) ((i - 16) / 8) k
def lrp (i k : ℕ) : ℕ :=
 if tn (tn i k) 0 = i then 0 else if tn (tn i k) 1 = i then 1 else 2
def dng (i : ℕ) : Bool := (i == 8 || i == 11 || i == 14 || i == U 3 || i == U 9 || i == U 15)
def qan (p : ℕ → ℕ → Bool) : Bool := (List.range 176).all fun i => (List.range 3).all fun k => p i k
theorem q5r {p : ℕ → ℕ → Bool} (h : qan p = true) : ∀ i < 176, ∀ k < 3, p i k = true := by
 intro i hi k hk
 simp only [qan, List.all_eq_true, List.mem_range] at h
 exact h i hi k hk
def c3 (p : ℕ → Bool) : Bool := p 0 && p 1 && p 2
theorem qah {p : ℕ → Bool} (h : c3 p = true) : ∀ k < 3, p k = true := by
 intro k hk
 simp only [c3, Bool.and_eq_true] at h
 interval_cases k <;> simp_all
def qj5 : Bool := qan fun i k => decide (tn i k ≤ 176)
def qld : Bool := qan fun i k => (tn i k == 176) == (dng i && k == 2)
def qll : Bool := qan fun i k => decide (176 ≤ tn i k) || (decide (lrp i k < 3) && tn (tn i k) (lrp i k) == i)
def qla : Bool := qan fun i k => c3 fun j => tn i k != tn i j || k == j
def ql9 : Bool := qan fun i k => tn i k != i
def qmd : Bool := qan fun i k => decide (176 ≤ tn i k) ||
 c3 (fun k1 => c3 fun k2 => tn (tn i k) k1 != tn i k2 || tn i k2 == 176)
def qly : Bool := qan fun i k => decide (176 ≤ tn i k) || !(dng i && dng (tn i k))
theorem qgm : qj5 = true := by decide +kernel
theorem qi4 : qld = true := by decide +kernel
theorem qjm : qll = true := by decide +kernel
theorem qif : qla = true := by decide +kernel
theorem qi8 : ql9 = true := by decide +kernel
theorem qj8 : qmd = true := by decide +kernel
theorem qjd : qly = true := by decide +kernel
def qdn (t : ℕ) : Bool := t == 40 || t == 88 || t == 136
def qdt (t : ℕ) : Bool := t == 8 || t == 11 || t == 14
def qbl (i t : ℕ) : Bool := if i < 16 then !qdn t else !qdt t
def qic : Bool := (List.range 176).all fun i => !dng i ||
 (if i < 16 then (i - 8) / 3 < 3 && i == 8 + 3 * ((i - 8) / 3)
  else (i - 40) / 48 < 3 && i == 40 + 48 * ((i - 40) / 48))
def qm3 : Bool := (List.range 176).all fun i => !dng i || (qbl i (tn i 0) && qbl i (tn i 1))
def ql8 : Bool := qan fun i k => decide (176 ≤ tn i k) || !dng (tn i k) ||
 c3 (fun k2 => tn i k2 == 176 || qbl (tn i k) (tn i k2))
def ql6 : Bool := (List.range 176).all fun i => !dng i ||
 ((List.range 176).all fun X => !(if i < 16 then qdn X else qdt X) ||
   (c3 fun k1 => c3 fun k2 => k1 == 2 || k2 == 2 || tn X k1 != tn i k2))
theorem qfw : qic = true := by decide +kernel
theorem qix : qm3 = true := by decide +kernel
theorem qi3 : ql8 = true := by decide +kernel
theorem qim : ql6 = true := by decide +kernel
end G43
namespace G43
open OMA.S_mo_43679
section Ring
variable (Φ : q9x)
abbrev nc : ℕ := Φ.clauses.length
def var (o : Fin (nc Φ * 3)) : Fin Φ.numVars :=
 let p := finProdFinEquiv.symm o
 let c := Φ.clauses.get p.1
 ![c.1, c.2.1, c.2.2] p.2
def aft (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Finset (Fin (nc Φ * 3)) :=
 Finset.univ.filter (fun o' => o < o' ∧ var Φ o' = x)
def bef (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Finset (Fin (nc Φ * 3)) :=
 Finset.univ.filter (fun o' => o' < o ∧ var Φ o' = x)
def occ (x : Fin Φ.numVars) : Finset (Fin (nc Φ * 3)) := Finset.univ.filter (fun o' => var Φ o' = x)
def q70 (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) :=
 if h : (aft Φ x o).Nonempty then (aft Φ x o).min' h
 else if h' : (occ Φ x).Nonempty then (occ Φ x).min' h' else o
def q6z (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) :=
 if h : (bef Φ x o).Nonempty then (bef Φ x o).max' h
 else if h' : (occ Φ x).Nonempty then (occ Φ x).max' h' else o
def succ (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) := q70 Φ (var Φ o) o
def pred (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) := q6z Φ (var Φ o) o
theorem qeu (o : Fin (nc Φ * 3)) : o ∈ occ Φ (var Φ o) := by simp [occ]
theorem qib (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : var Φ (q70 Φ x o) = x := by
 unfold q70
 split_ifs with h h'
 · exact (Finset.mem_filter.mp (Finset.min'_mem (aft Φ x o) h)).2.2
 · exact (Finset.mem_filter.mp (Finset.min'_mem (occ Φ x) h')).2
 · exact hx
theorem qij (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : var Φ (q6z Φ x o) = x := by
 unfold q6z
 split_ifs with h h'
 · exact (Finset.mem_filter.mp (Finset.max'_mem (bef Φ x o) h)).2.2
 · exact (Finset.mem_filter.mp (Finset.max'_mem (occ Φ x) h')).2
 · exact hx
theorem qfy (o : Fin (nc Φ * 3)) : var Φ (succ Φ o) = var Φ o := qib Φ _ o rfl
theorem qdj (o : Fin (nc Φ * 3)) : var Φ (pred Φ o) = var Φ o := qij Φ _ o rfl
theorem qgp (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : q6z Φ x (q70 Φ x o) = o := by
 have ho : o ∈ occ Φ x := by simp [occ, hx]
 have hne : (occ Φ x).Nonempty := ⟨o, ho⟩
 by_cases h1 : (aft Φ x o).Nonempty
 · have hs : q70 Φ x o = (aft Φ x o).min' h1 := by simp [q70, h1]
   have hm := Finset.mem_filter.mp ((Finset.min'_mem (aft Φ x o) h1))
   have hb : (bef Φ x (q70 Φ x o)).Nonempty := ⟨o, by
     simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩⟩
   simp only [q6z, hb, dif_pos]
   apply le_antisymm
   · apply Finset.max'_le
     intro y hy
     simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and] at hy
     by_contra hc
     push Not at hc
     have := Finset.min'_le (aft Φ x o) y (by simp [aft, hc, hy.2])
     rw [← hs] at this
     exact absurd (lt_of_lt_of_le hy.1 this) (lt_irrefl _)
   · apply Finset.le_max'
     simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩
 · have hs : q70 Φ x o = (occ Φ x).min' hne := by simp [q70, h1, hne]
   have hb : ¬ (bef Φ x (q70 Φ x o)).Nonempty := by
     rintro ⟨y, hy⟩
     simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and] at hy
     have := Finset.min'_le (occ Φ x) y (by simp [occ, hy.2])
     rw [← hs] at this
     exact absurd (lt_of_lt_of_le hy.1 this) (lt_irrefl _)
   simp only [q6z, hb, hne, dif_neg, dif_pos, not_false_eq_true]
   apply le_antisymm
   · apply Finset.max'_le
     intro y hy
     by_contra hc
     push Not at hc
     exact h1 ⟨y, by simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hc, by simpa [occ] using hy⟩⟩
   · exact Finset.le_max' _ _ ho
theorem qgn (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : q70 Φ x (q6z Φ x o) = o := by
 have ho : o ∈ occ Φ x := by simp [occ, hx]
 have hne : (occ Φ x).Nonempty := ⟨o, ho⟩
 by_cases h1 : (bef Φ x o).Nonempty
 · have hs : q6z Φ x o = (bef Φ x o).max' h1 := by simp [q6z, h1]
   have hm := Finset.mem_filter.mp ((Finset.max'_mem (bef Φ x o) h1))
   have hb : (aft Φ x (q6z Φ x o)).Nonempty := ⟨o, by
     simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩⟩
   simp only [q70, hb, dif_pos]
   apply le_antisymm
   · apply Finset.min'_le
     simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩
   · apply Finset.le_min'
     intro y hy
     simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and] at hy
     by_contra hc
     push Not at hc
     have := Finset.le_max' (bef Φ x o) y (by simp [bef, hc, hy.2])
     rw [← hs] at this
     exact absurd (lt_of_le_of_lt this hy.1) (lt_irrefl _)
 · have hs : q6z Φ x o = (occ Φ x).max' hne := by simp [q6z, h1, hne]
   have hb : ¬ (aft Φ x (q6z Φ x o)).Nonempty := by
     rintro ⟨y, hy⟩
     simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and] at hy
     have := Finset.le_max' (occ Φ x) y (by simp [occ, hy.2])
     rw [← hs] at this
     exact absurd (lt_of_le_of_lt this hy.1) (lt_irrefl _)
   simp only [q70, hb, hne, dif_neg, dif_pos, not_false_eq_true]
   apply le_antisymm
   · exact Finset.min'_le _ _ ho
   · apply Finset.le_min'
     intro y hy
     by_contra hc
     push Not at hc
     exact h1 ⟨y, by simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hc, by simpa [occ] using hy⟩⟩
theorem pred_succ (o : Fin (nc Φ * 3)) : pred Φ (succ Φ o) = o := by
 unfold pred
 rw [qfy]
 exact qgp Φ _ o rfl
theorem succ_pred (o : Fin (nc Φ * 3)) : succ Φ (pred Φ o) = o := by
 unfold succ
 rw [qdj]
 exact qgn Φ _ o rfl
theorem pred_lt (o : Fin (nc Φ * 3)) (h : ∃ o', o' < o ∧ var Φ o' = var Φ o) : pred Φ o < o := by
 have hn : (bef Φ (var Φ o) o).Nonempty := by
   obtain ⟨y, hy⟩ := h
   exact ⟨y, by simp [bef, hy]⟩
 simp only [pred, q6z, hn, dif_pos]
 exact (Finset.mem_filter.mp (Finset.max'_mem _ hn)).2.1
end Ring
end G43
namespace G43
open OMA.S_mo_43679
theorem qai {i k : ℕ} (hi : i < 176) (hk : k < 3) : tn i k ≤ 176 := by
 have h := q5r qgm i hi k hk
 simpa using h
theorem qay {i k : ℕ} (hi : i < 176) (hk : k < 3) : tn i k = 176 ↔ (dng i = true ∧ k = 2) := by
 have h := q5r qi4 i hi k hk
 simp only [beq_iff_eq, Bool.and_eq_true] at h
 revert h
 cases dng i <;> by_cases h1 : tn i k = 176 <;> by_cases h2 : k = 2 <;> simp [h1, h2]
theorem qhd {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) :
   lrp i k < 3 ∧ tn (tn i k) (lrp i k) = i := by
 have h := q5r qjm i hi k hk
 simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
 rcases h with h | h
 · omega
 · exact h
theorem qlm {i k j : ℕ} (hi : i < 176) (hk : k < 3) (hj : j < 3) (h : tn i k = tn i j) : k = j := by
 have h1 := qah (q5r qif i hi k hk) j hj
 simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
 tauto
theorem qjw {i k : ℕ} (hi : i < 176) (hk : k < 3) : tn i k ≠ i := by
 have h := q5r qi8 i hi k hk
 simpa using h
theorem qmq {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) {k1 k2 : ℕ} (h1 : k1 < 3) (h2 : k2 < 3) :
   tn (tn i k) k1 ≠ tn i k2 ∨ tn i k2 = 176 := by
 have h := q5r qj8 i hi k hk
 simp only [Bool.or_eq_true, decide_eq_true_eq] at h
 rcases h with h | h
 · omega
 · have := qah (qah h k1 h1) k2 h2
   simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
   tauto
theorem qmm {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) :
   ¬ (dng i = true ∧ dng (tn i k) = true) := by
 have h := q5r qjd i hi k hk
 simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at h
 rcases h with h | h
 · omega
 · simp only [not_and]
   rcases h with h | h <;> simp [h]
theorem qee {p : ℕ → Bool} (h : ((List.range 176).all p) = true) : ∀ i < 176, p i = true := by
 intro i hi
 simp only [List.all_eq_true, List.mem_range] at h
 exact h i hi
theorem qbo {i : ℕ} (hi : i < 176) (hd : dng i = true) :
   (i < 16 → (i - 8) / 3 < 3 ∧ i = 8 + 3 * ((i - 8) / 3)) ∧
   (¬ i < 16 → (i - 40) / 48 < 3 ∧ i = 40 + 48 * ((i - 40) / 48)) := by
 have h := qee qfw i hi
 simp only [hd, Bool.not_true, Bool.false_or] at h
 split_ifs at h with h16
 · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
   exact ⟨fun _ => h, fun h' => absurd h16 h'⟩
 · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
   exact ⟨fun h' => absurd h' h16, fun _ => h⟩
theorem qlj {i k : ℕ} (hi : i < 176) (hd : dng i = true) (hk : k < 2) : qbl i (tn i k) = true := by
 have h := qee qix i hi
 simp only [hd, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
 interval_cases k
 · exact h.1
 · exact h.2
theorem qjr {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) (hd : dng (tn i k) = true)
   {k2 : ℕ} (h2 : k2 < 3) : tn i k2 = 176 ∨ qbl (tn i k) (tn i k2) = true := by
 have h := q5r qi3 i hi k hk
 simp only [Bool.or_eq_true, decide_eq_true_eq, hd, Bool.not_true] at h
 rcases h with (h | h) | h
 · omega
 · exact absurd h (by decide)
 · have := qah h k2 h2
   simp only [Bool.or_eq_true, beq_iff_eq] at this
   exact this
theorem qlw {i X k1 k2 : ℕ} (hi : i < 176) (hd : dng i = true) (hX : X < 176)
   (hXt : (if i < 16 then qdn X else qdt X) = true) (h1 : k1 < 2) (h2 : k2 < 2) : tn X k1 ≠ tn i k2 := by
 have h := qee qim i hi
 simp only [hd, Bool.not_true, Bool.false_or] at h
 have h' := qee h X hX
 simp only [hXt, Bool.not_true, Bool.false_or] at h'
 have := qah (qah h' k1 (by omega)) k2 (by omega)
 simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
 omega
section Glob
variable (Φ : q9x)
abbrev Vx := Fin (nc Φ) × Fin 176
def f3 (x : ℕ) : Fin 3 := ⟨x % 3, Nat.mod_lt _ (by norm_num)⟩
def lin (j : Fin (nc Φ)) (r : Fin 3) : Fin (nc Φ * 3) := finProdFinEquiv (j, r)
def unl (o : Fin (nc Φ * 3)) : Fin (nc Φ) × Fin 3 := finProdFinEquiv.symm o
theorem qbg (o : Fin (nc Φ * 3)) : lin Φ (unl Φ o).1 (unl Φ o).2 = o := by
 simp only [lin, unl, Prod.mk.eta, Equiv.apply_symm_apply]
theorem qey (j : Fin (nc Φ)) (r : Fin 3) : unl Φ (lin Φ j r) = (j, r) := by
 simp [lin, unl]
def ULv (r : Fin 3) : Fin 176 := ⟨40 + 48 * r.val, by omega⟩
def Bv (r : Fin 3) : Fin 176 := ⟨8 + 3 * r.val, by omega⟩
def gnb (v : Vx Φ) (k : Fin 3) : Vx Φ :=
 if h : tn v.2.val k.val < 176 then (v.1, ⟨tn v.2.val k.val, h⟩)
 else if v.2.val < 16 then
   ((unl Φ (pred Φ (lin Φ v.1 (f3 ((v.2.val - 8) / 3))))).1,
     ULv (unl Φ (pred Φ (lin Φ v.1 (f3 ((v.2.val - 8) / 3))))).2)
 else
   ((unl Φ (succ Φ (lin Φ v.1 (f3 ((v.2.val - 40) / 48))))).1,
     Bv (unl Φ (succ Φ (lin Φ v.1 (f3 ((v.2.val - 40) / 48))))).2)
def grp (v : Vx Φ) (k : Fin 3) : Fin 3 := if tn v.2.val k.val < 176 then f3 (lrp v.2.val k.val) else 2
theorem qkg (r : Fin 3) : dng (ULv r).val = true := by fin_cases r <;> decide
theorem qkw (r : Fin 3) : dng (Bv r).val = true := by fin_cases r <;> decide
theorem qgf (r : Fin 3) : tn (ULv r).val 2 = 176 := by fin_cases r <;> decide
theorem qhn (r : Fin 3) : tn (Bv r).val 2 = 176 := by fin_cases r <;> decide
theorem qlk (r : Fin 3) : f3 (((ULv r).val - 40) / 48) = r := by
 fin_cases r <;> decide
theorem qlu (r : Fin 3) : f3 (((Bv r).val - 8) / 3) = r := by
 fin_cases r <;> decide
theorem qj9 (r : Fin 3) : qdn (ULv r).val = true := by fin_cases r <;> decide
theorem qk4 (r : Fin 3) : qdt (Bv r).val = true := by fin_cases r <;> decide
theorem qh2 {k : ℕ} (hk : k < 3) : (f3 k).val = k := by simp [f3, Nat.mod_eq_of_lt hk]
theorem q4t {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : tn i.val k.val < 176) :
   gnb Φ (j, i) k = (j, ⟨tn i.val k.val, ht⟩) := by simp only [gnb, ht, dif_pos]
theorem qk2 {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : tn i.val k.val < 176) :
   grp Φ (j, i) k = f3 (lrp i.val k.val) := by simp only [grp, ht, if_pos]
theorem qh6 {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : ¬ tn i.val k.val < 176) :
   grp Φ (j, i) k = 2 := by simp only [grp, ht, if_neg, not_false_eq_true]
theorem q5t {i : Fin 176} {k : Fin 3} (ht : ¬ tn i.val k.val < 176) : dng i.val = true ∧ k = 2 := by
 have hd := (qay i.isLt k.isLt).mp (by have := qai i.isLt k.isLt; omega)
 exact ⟨hd.1, Fin.ext hd.2⟩
theorem qhj {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : ¬ tn i.val k.val < 176) (h16 : i.val < 16) :
   ∃ r : Fin 3, i = Bv r ∧
     gnb Φ (j, i) k = ((unl Φ (pred Φ (lin Φ j r))).1, ULv (unl Φ (pred Φ (lin Φ j r))).2) := by
 obtain ⟨hs1, hs2⟩ := (qbo i.isLt (q5t ht).1).1 h16
 refine ⟨⟨(i.val - 8) / 3, hs1⟩, Fin.ext (by simp only [Bv]; omega), ?_⟩
 have hf : f3 ((i.val - 8) / 3) = ⟨(i.val - 8) / 3, hs1⟩ := by
   ext; simp [f3, Nat.mod_eq_of_lt hs1]
 simp only [gnb, dif_neg ht, if_pos h16, hf]
theorem qfu {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : ¬ tn i.val k.val < 176) (h16 : ¬ i.val < 16) :
   ∃ r : Fin 3, i = ULv r ∧
     gnb Φ (j, i) k = ((unl Φ (succ Φ (lin Φ j r))).1, Bv (unl Φ (succ Φ (lin Φ j r))).2) := by
 obtain ⟨hs1, hs2⟩ := (qbo i.isLt (q5t ht).1).2 h16
 refine ⟨⟨(i.val - 40) / 48, hs1⟩, Fin.ext (by simp only [ULv]; omega), ?_⟩
 have hf : f3 ((i.val - 40) / 48) = ⟨(i.val - 40) / 48, hs1⟩ := by
   ext; simp [f3, Nat.mod_eq_of_lt hs1]
 simp only [gnb, dif_neg ht, if_neg h16, hf]
theorem qki (r : Fin 3) : ¬ tn (ULv r).val (2 : Fin 3).val < 176 := by
 have := qgf r; simp only [Fin.val_two]; omega
theorem ql2 (r : Fin 3) : ¬ tn (Bv r).val (2 : Fin 3).val < 176 := by
 have := qhn r; simp only [Fin.val_two]; omega
theorem qkz (r : Fin 3) : ¬ (ULv r).val < 16 := by simp only [ULv]; omega
theorem qmb (r : Fin 3) : (Bv r).val < 16 := by simp only [Bv]; omega
theorem qfd (v : Vx Φ) (k : Fin 3) : gnb Φ (gnb Φ v k) (grp Φ v k) = v := by
 obtain ⟨j, i⟩ := v
 by_cases ht : tn i.val k.val < 176
 · rw [q4t Φ ht, qk2 Φ ht]
   obtain ⟨h1, h2⟩ := qhd i.isLt k.isLt ht
   have h3 : tn (tn i.val k.val) (f3 (lrp i.val k.val)).val < 176 := by rw [qh2 h1, h2]; exact i.isLt
   rw [q4t Φ h3]
   simp only [qh2 h1, h2, Prod.mk.injEq, true_and]
 · rw [qh6 Φ ht]
   by_cases h16 : i.val < 16
   · obtain ⟨r, rfl, hg⟩ := qhj Φ (j := j) ht h16
     rw [hg]
     obtain ⟨r', hr', hg'⟩ := qfu Φ (j := (unl Φ (pred Φ (lin Φ j r))).1) (qki _) (qkz _)
     rw [hg']
     have : r' = (unl Φ (pred Φ (lin Φ j r))).2 := by
       have := congrArg Fin.val hr'; simp only [ULv] at this; exact Fin.ext (by omega)
     subst this
     rw [qbg, succ_pred, qey]
   · obtain ⟨r, rfl, hg⟩ := qfu Φ (j := j) ht h16
     rw [hg]
     obtain ⟨r', hr', hg'⟩ := qhj Φ (j := (unl Φ (succ Φ (lin Φ j r))).1) (ql2 _) (qmb _)
     rw [hg']
     have : r' = (unl Φ (succ Φ (lin Φ j r))).2 := by
       have := congrArg Fin.val hr'; simp only [Bv] at this; exact Fin.ext (by omega)
     subst this
     rw [qbg, pred_succ, qey]
theorem q8p {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : ¬ tn i.val k.val < 176) :
   (if i.val < 16 then qdn (gnb Φ (j, i) k).2.val else qdt (gnb Φ (j, i) k).2.val) = true ∧
   dng (gnb Φ (j, i) k).2.val = true := by
 by_cases h16 : i.val < 16
 · obtain ⟨r, -, hg⟩ := qhj Φ (j := j) ht h16
   rw [hg, if_pos h16]
   exact ⟨qj9 _, qkg _⟩
 · obtain ⟨r, -, hg⟩ := qfu Φ (j := j) ht h16
   rw [hg, if_neg h16]
   exact ⟨qk4 _, qkw _⟩
theorem qb0 {i t : ℕ} (h : (if i < 16 then qdn t else qdt t) = true) : qbl i t = false := by
 unfold qbl; split_ifs at h ⊢ <;> simp [h]
theorem qbq {i : Fin 176} {k : Fin 3} (hd : dng i.val = true) (ht : tn i.val k.val < 176) : k.val < 2 := by
 have := (qay i.isLt k.isLt).not.mp (by omega)
 have hk := k.isLt
 by_contra hc
 exact this ⟨hd, by omega⟩
theorem qkn (v : Vx Φ) : Function.Injective (gnb Φ v) := by
 obtain ⟨j, i⟩ := v
 intro k k' h
 by_cases ht : tn i.val k.val < 176 <;> by_cases ht' : tn i.val k'.val < 176
 · rw [q4t Φ ht, q4t Φ ht'] at h
   simp only [Prod.mk.injEq, Fin.mk.injEq, true_and] at h
   exact Fin.ext (qlm i.isLt k.isLt k'.isLt h)
 · exfalso
   have hd := q5t ht'
   have h2 := q8p Φ (j := j) ht'
   rw [← h, q4t Φ ht] at h2
   have := qlj i.isLt hd.1 (qbq hd.1 ht)
   rw [qb0 h2.1] at this
   exact absurd this (by decide)
 · exfalso
   have hd := q5t ht
   have h2 := q8p Φ (j := j) ht
   rw [h, q4t Φ ht'] at h2
   have := qlj i.isLt hd.1 (qbq hd.1 ht')
   rw [qb0 h2.1] at this
   exact absurd this (by decide)
 · rw [(q5t ht).2, (q5t ht').2]
theorem qh4 (v : Vx Φ) (k : Fin 3) : gnb Φ v k ≠ v := by
 obtain ⟨j, i⟩ := v
 intro h
 by_cases ht : tn i.val k.val < 176
 · rw [q4t Φ ht] at h
   simp only [Prod.mk.injEq, true_and] at h
   exact qjw i.isLt k.isLt (congrArg Fin.val h)
 · have h2 := (q8p Φ (j := j) ht).1
   rw [h] at h2
   have hd := (q5t ht).1
   simp only at h2
   split_ifs at h2 with h16 <;> simp [qdn, qdt, dng] at h2 hd <;> omega
theorem qks (v : Vx Φ) (k k1 k2 : Fin 3) : gnb Φ (gnb Φ v k) k1 ≠ gnb Φ v k2 := by
 obtain ⟨j, i⟩ := v
 by_cases ht : tn i.val k.val < 176
 · rw [q4t Φ ht]
   set t : Fin 176 := ⟨tn i.val k.val, ht⟩ with htdef
   by_cases ht1 : tn t.val k1.val < 176 <;> by_cases ht2 : tn i.val k2.val < 176
   · rw [q4t Φ ht1, q4t Φ ht2]
     intro h
     simp only [Prod.mk.injEq, Fin.mk.injEq, true_and] at h
     rcases qmq i.isLt k.isLt ht k1.isLt k2.isLt with h' | h'
     · exact h' h
     · omega
   · rw [q4t Φ ht1]
     intro h
     have h2 := (q8p Φ (j := j) ht2).1
     rw [← h] at h2
     have hd := (q5t ht2).1
     obtain ⟨hl3, hl2⟩ := qhd i.isLt k.isLt ht
     rcases qjr (i := tn i.val k.val) (k := lrp i.val k.val) t.isLt hl3 (by rw [hl2]; exact i.isLt)
       (by rw [hl2]; exact hd) k1.isLt with h' | h'
     · exact absurd h' (ne_of_lt ht1)
     · rw [hl2] at h'
       rw [qb0 h2] at h'
       exact absurd h' (by decide)
   · rw [q4t Φ ht2]
     intro h
     have h2 := (q8p Φ (j := j) ht1).1
     rw [h] at h2
     have hd := (q5t ht1).1
     rcases qjr i.isLt k.isLt ht hd k2.isLt with h' | h'
     · omega
     · rw [qb0 h2] at h'
       exact absurd h' (by decide)
   · exact absurd ⟨(q5t ht2).1, (q5t ht1).1⟩ (qmm i.isLt k.isLt ht)
 · have hd := q5t ht
   have hk := hd.2
   by_cases hk1 : k1 = 2
   · subst hk1
     have := qfd Φ (j, i) k
     rw [qh6 Φ ht] at this
     rw [this]
     exact fun h => qh4 Φ (j, i) k2 h.symm
   · have hX := q8p Φ (j := j) ht
     set w := gnb Φ (j, i) k with hw
     have hwl : tn w.2.val k1.val < 176 := by
       by_contra hc
       exact hk1 (q5t hc).2
     rw [q4t Φ hwl]
     by_cases hk2 : k2 = k
     · subst hk2
       intro h
       have := congrArg Prod.snd h
       simp only at this
       exact qjw w.2.isLt k1.isLt (congrArg Fin.val this)
     · have ht2 : tn i.val k2.val < 176 := by
         by_contra hc
         exact hk2 (by rw [(q5t hc).2, hk])
       rw [q4t Φ ht2]
       intro h
       have := congrArg (fun p => p.2.val) h
       simp only at this
       exact qlw i.isLt hd.1 w.2.isLt hX.1 (qbq hX.2 hwl) (qbq hd.1 ht2) this
def graph : PG (Vx Φ) where
 nb := gnb Φ
 rp := grp Φ
 q84 := qfd Φ
 inj := qkn Φ
 irr := qh4 Φ
 tf := qks Φ
def eqv : Vx Φ ≃ Fin (nc Φ * 176) := finProdFinEquiv
def q9s : Finset (Edge (nc Φ * 176)) := (graph Φ).edges (eqv Φ)
end Glob
end G43
namespace G43
open OMA.S_mo_43679
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def bd (b : Bool) : Lab := if b then .I else .O
def src (b : Bool) : Lab := if b then .O else .I
def sr (s0 s1 s2 : Bool) (r : ℕ) : Bool := if r = 0 then s0 else if r = 1 then s1 else s2
def e12 (s0 s1 s2 : Bool) : Lab := if s0 == s1 then bd s0 else .M
def e34 (s0 s1 s2 : Bool) : Lab := if s0 == maj s0 s1 s2 then bd (maj s0 s1 s2) else .M
def e45 (s0 s1 s2 : Bool) : Lab := if s1 == maj s0 s1 s2 then src (maj s0 s1 s2) else .M
def e67 (s0 s1 s2 : Bool) : Lab := if s0 == s1 then src s0 else .M
def qmt (s0 s1 s2 : Bool) : ℕ → ℕ → Lab
 | 0, 0 => e12 s0 s1 s2 | 0, 1 => bd s0 | 0, _ => bd s1
 | 1, 0 => (e12 s0 s1 s2).flip | 1, 1 => src (maj s0 s1 s2) | 1, _ => bd s2
 | 2, 0 => bd (maj s0 s1 s2) | 2, 1 => e34 s0 s1 s2 | 2, _ => bd s0
 | 3, 0 => (e34 s0 s1 s2).flip | 3, 1 => e45 s0 s1 s2 | 3, _ => bd s2
 | 4, 0 => (e45 s0 s1 s2).flip | 4, 1 => bd (maj s0 s1 s2) | 4, _ => bd s1
 | 5, 0 => src (maj s0 s1 s2) | 5, 1 => e67 s0 s1 s2 | 5, _ => bd s2
 | _, 0 => (e67 s0 s1 s2).flip | _, 1 => bd s0 | _, _ => bd s1
def dir (s0 s1 s2 : Bool) (μ : ℕ) : Bool :=
 if μ = 0 then maj s0 s1 s2 else if μ = 1 then !maj s0 s1 s2 else
 if (μ - 2) % 6 = 1 ∨ (μ - 2) % 6 = 2 then !sr s0 s1 s2 ((μ - 2) / 6) else sr s0 s1 s2 ((μ - 2) / 6)
def lab (s0 s1 s2 : Bool) (i k : ℕ) : Lab :=
 if i < 7 then qmt s0 s1 s2 i k
 else if i < 16 then
   (if (i - 7) % 3 = 0 then bd (sr s0 s1 s2 ((i - 7) / 3)) else src (sr s0 s1 s2 ((i - 7) / 3)))
 else match (i - 16) % 8, k with
   | 0, 0 => .M
   | 0, 1 => if dir s0 s1 s2 ((i - 16) / 8) then .I else .O
   | 0, _ => if dir s0 s1 s2 ((i - 16) / 8) then .O else .I
   | 1, 0 => .M | 1, 1 => .O | 1, _ => .I
   | 2, _ => .I | 3, _ => .I | 4, _ => .I
   | _, _ => .O
def qhf : List (Bool × Bool × Bool) :=
 [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
  (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
def qga : Bool := qhf.all fun s => qan fun i k => decide (176 ≤ tn i k) ||
 decide (lab s.1 s.2.1 s.2.2 (tn i k) (lrp i k) = (lab s.1 s.2.1 s.2.2 i k).flip)
def qi2 : Bool := qhf.all fun s => (s.1 == s.2.1 && s.2.1 == s.2.2) ||
 (List.range 176).all fun i => decide (okv (lab s.1 s.2.1 s.2.2 i 0) (lab s.1 s.2.1 s.2.2 i 1) (lab s.1 s.2.1 s.2.2 i 2))
def qh3 : Bool := qhf.all fun s => (List.range 3).all fun r =>
 decide (lab s.1 s.2.1 s.2.2 (8 + 3 * r) 2 = src (sr s.1 s.2.1 s.2.2 r)) &&
 decide (lab s.1 s.2.1 s.2.2 (40 + 48 * r) 2 = bd (sr s.1 s.2.1 s.2.2 r))
theorem qgr : qga = true := by decide +kernel
theorem qhy : qi2 = true := by decide +kernel
theorem qho : qh3 = true := by decide +kernel
end G43
namespace G43
open OMA.S_mo_43679
def sg : Lab → ℤ
 | .O => 1
 | .I => -1
 | .M => 0
theorem qkd (a : Lab) : sg a.flip = - sg a := by cases a <;> rfl
theorem q9d {a b c : Lab} (h : okv a b c) : (sg a + sg b + sg c) % 3 = 0 := by
 revert h; cases a <;> cases b <;> cases c <;> decide
theorem qhv {a : Lab} (h : sg a = 0) : a = .M := by cases a <;> simp_all [sg]
theorem qmn {x0 x1 x2 a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22 : Lab}
   (c1 : a00 = x1.flip) (c2 : b00 = x2.flip) (c3 : b10 = a01.flip) (c4 : b20 = a02.flip)
   (c5 : b01 = a10.flip) (c6 : b11 = a11.flip) (c7 : b21 = a12.flip)
   (c8 : b02 = a20.flip) (c9 : b12 = a21.flip) (c10 : b22 = a22.flip)
   (hx : okv x0 x1 x2) (ha0 : okv a00 a01 a02) (ha1 : okv a10 a11 a12) (ha2 : okv a20 a21 a22)
   (hb0 : okv b00 b01 b02) (hb1 : okv b10 b11 b12) (hb2 : okv b20 b21 b22) : x0 = .M := by
 apply qhv
 have e1 := q9d hx
 have e2 := q9d ha0
 have e3 := q9d ha1
 have e4 := q9d ha2
 have e5 := q9d hb0
 have e6 := q9d hb1
 have e7 := q9d hb2
 subst c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
 simp only [qkd] at e2 e5 e6 e7
 have h0 : sg x0 = 1 ∨ sg x0 = -1 ∨ sg x0 = 0 := by cases x0 <;> simp [sg]
 omega
theorem qlv {a b : Lab} (h : okv .M a b) : a ≠ .M ∧ b = a.flip := by
 revert h; cases a <;> cases b <;> decide
theorem qkj {a b c : Lab} (h : okv a b c) (ha : a ≠ .M) (hb : b ≠ .M) (hc : c ≠ .M) :
   (a = .O ∧ b = .O ∧ c = .O) ∨ (a = .I ∧ b = .I ∧ c = .I) := by
 revert h ha hb hc; cases a <;> cases b <;> cases c <;> decide
theorem qfc {a : Lab} (h : a ≠ .M) : a.flip ≠ .M := by cases a <;> simp_all [Lab.flip]
theorem qfj (a b c0 c1 c2 : Lab) (h : (c0 == .O) = (c1 == .O) ∧ (c1 == .O) = (c2 == .O))
   (hc0 : c0 ≠ .M) (hc1 : c1 ≠ .M) (hc2 : c2 ≠ .M) (h1 : okv a c0.flip c1.flip) (h2 : okv a.flip b c2.flip)
   (hb : b ≠ .M) : False := by
 revert h hc0 hc1 hc2 h1 h2 hb; cases a <;> cases b <;> cases c0 <;> cases c1 <;> cases c2 <;> decide
def bE : List (ℕ × ℕ × ℕ × ℕ) :=
 [(1, 1, 2, 0), (1, 2, 5, 0), (2, 1, 6, 0), (2, 2, 7, 0), (3, 0, 5, 1), (3, 1, 6, 1), (3, 2, 7, 1),
  (4, 0, 5, 2), (4, 1, 6, 2), (4, 2, 7, 2), (1, 0, 0, 0)]
def qjo : Bool := (List.range 20).all fun μ => bE.all fun e =>
 tn (U μ + e.1) e.2.1 == U μ + e.2.2.1 && lrp (U μ + e.1) e.2.1 == e.2.2.2
def qh7 : Bool := (List.range 9).all fun d => (List.range 3).all fun k =>
 tn (7 + d) k == 176 || (decide (16 ≤ tn (7 + d) k) && (tn (7 + d) k - 16) % 8 == 0 &&
   decide (tn (7 + d) k < 176) && lrp (7 + d) k != 0)
theorem qiw : qjo = true := by decide +kernel
theorem qhp : qh7 = true := by decide +kernel
theorem qmo {μ : ℕ} (hμ : μ < 20) {a k b k' : ℕ} (he : (a, k, b, k') ∈ bE) :
   tn (U μ + a) k = U μ + b ∧ lrp (U μ + a) k = k' := by
 have h := qiw
 simp only [qjo, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
 exact h μ hμ _ he
theorem ql7 {d k : ℕ} (hd : d < 9) (hk : k < 3) : tn (7 + d) k = 176 ∨
   (16 ≤ tn (7 + d) k ∧ (tn (7 + d) k - 16) % 8 = 0 ∧ tn (7 + d) k < 176 ∧ lrp (7 + d) k ≠ 0) := by
 have h := qhp
 simp only [qh7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
   decide_eq_true_eq, bne_iff_ne, ne_eq] at h
 rcases h d hd k hk with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
 · exact Or.inl h
 · exact Or.inr ⟨h1, h2, h3, h4⟩
theorem qg6 {k : ℕ} (hk : k < 3) : (f3 k).val = k := by simp [f3, Nat.mod_eq_of_lt hk]
theorem qlp : ∀ e ∈ bE, e.1 < 8 ∧ e.2.1 < 3 ∧ e.2.2.1 < 8 := by decide
theorem qhx (r : Fin 3) : (ULv r).val = U (3 + 6 * r.val) := by simp only [ULv, U]; omega
theorem qge : f3 2 = 2 := rfl
theorem qkr (r : ℕ) (hr : r < 3) :
   tn (U (3 + 6 * r)) 1 = 7 + 3 * r ∧ lrp (U (3 + 6 * r)) 1 = 1 ∧
   tn (U (2 + 6 * r)) 1 = 8 + 3 * r ∧ lrp (U (2 + 6 * r)) 1 = 0 ∧
   tn (U (2 + 6 * r)) 2 = 7 + 3 * r ∧ lrp (U (2 + 6 * r)) 2 = 0 := by
 interval_cases r <;> decide
theorem ql0 :
   tn (U 5) 2 = 0 ∧ lrp (U 5) 2 = 1 ∧ tn (U 5) 1 = 8 ∧ lrp (U 5) 1 = 1 ∧
   tn (U 11) 2 = 0 ∧ lrp (U 11) 2 = 2 ∧ tn (U 11) 1 = 11 ∧ lrp (U 11) 1 = 1 ∧
   tn (U 17) 2 = 1 ∧ lrp (U 17) 2 = 2 ∧ tn (U 17) 1 = 14 ∧ lrp (U 17) 1 = 1 ∧
   tn 0 0 = 1 ∧ lrp 0 0 = 0 ∧ tn 1 1 = U 0 ∧ lrp 1 1 = 1 := by decide
section Back
variable (Φ : q9x)
def ll (l : Vx Φ → Fin 3 → Lab) (j : Fin (nc Φ)) (i k : ℕ) : Lab :=
 if h : i < 176 then l (j, ⟨i, h⟩) (f3 k) else .M
variable {Φ} {l : Vx Φ → Fin 3 → Lab}
theorem qm4 (j : Fin (nc Φ)) (r : Fin 3) : ll Φ l j (8 + 3 * r.val) 2 = l (j, Bv r) 2 := by
 have h : 8 + 3 * r.val < 176 := by omega
 simp only [ll, h, dif_pos, qge]
 rfl
theorem ql4 (j : Fin (nc Φ)) (r : Fin 3) : ll Φ l j (U (3 + 6 * r.val)) 2 = l (j, ULv r) 2 := by
 rw [← qhx]
 simp only [ll, dif_pos (ULv _).isLt, Fin.eta, qge]
theorem qgz (j : Fin (nc Φ)) :
   var Φ (lin Φ j 0) = (Φ.clauses.get j).1 ∧ var Φ (lin Φ j 1) = (Φ.clauses.get j).2.1 ∧
   var Φ (lin Φ j 2) = (Φ.clauses.get j).2.2 := by
 simp only [var, lin, Equiv.symm_apply_apply]
 exact ⟨rfl, rfl, rfl⟩
variable (hl : (graph Φ).qfv l)
include hl
theorem q89 (j : Fin (nc Φ)) {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) :
   ll Φ l j (tn i k) (lrp i k) = (ll Φ l j i k).flip := by
 have h := hl.1 (j, ⟨i, hi⟩) (f3 k)
 change l (gnb Φ _ _) (grp Φ _ _) = _ at h
 have hg : gnb Φ (j, ⟨i, hi⟩) (f3 k) = (j, ⟨tn i k, ht⟩) := by
   simp only [gnb, qg6 hk, ht, dif_pos]
 have hr : grp Φ (j, ⟨i, hi⟩) (f3 k) = f3 (lrp i k) := by
   simp only [grp, qg6 hk, ht, if_pos]
 rw [hg, hr] at h
 simp only [ll, hi, ht, dif_pos]
 exact h
theorem q79 (j : Fin (nc Φ)) {i : ℕ} (hi : i < 176) : okv (ll Φ l j i 0) (ll Φ l j i 1) (ll Φ l j i 2) := by
 have h := hl.2 (j, ⟨i, hi⟩)
 simp only [ll, hi, dif_pos]
 exact h
theorem ql3 (j : Fin (nc Φ)) {μ : ℕ} (hμ : μ < 20) : ll Φ l j (U μ) 0 = .M := by
 have hU : ∀ a, a < 8 → U μ + a < 176 := by intro a ha; unfold U; omega
 have C : ∀ a k b k', (a, k, b, k') ∈ bE → ll Φ l j (U μ + b) k' = (ll Φ l j (U μ + a) k).flip := by
   intro a k b k' he
   obtain ⟨h1, h2⟩ := qmo hμ he
   obtain ⟨ha, hk, hb⟩ := qlp (a, k, b, k') he
   have := q89 hl j (hU a ha) hk (by rw [h1]; exact hU b hb)
   rw [h1, h2] at this
   exact this
 have hx := qmn (C 1 1 2 0 (by decide)) (C 1 2 5 0 (by decide)) (C 2 1 6 0 (by decide))
   (C 2 2 7 0 (by decide)) (C 3 0 5 1 (by decide)) (C 3 1 6 1 (by decide)) (C 3 2 7 1 (by decide))
   (C 4 0 5 2 (by decide)) (C 4 1 6 2 (by decide)) (C 4 2 7 2 (by decide))
   (q79 hl j (hU 1 (by norm_num))) (q79 hl j (hU 2 (by norm_num))) (q79 hl j (hU 3 (by norm_num)))
   (q79 hl j (hU 4 (by norm_num))) (q79 hl j (hU 5 (by norm_num))) (q79 hl j (hU 6 (by norm_num)))
   (q79 hl j (hU 7 (by norm_num)))
 have := C 1 0 0 0 (by decide)
 rw [hx] at this
 simpa [Lab.flip] using this
theorem qc9 (j : Fin (nc Φ)) {μ : ℕ} (hμ : μ < 20) :
   ll Φ l j (U μ) 1 ≠ .M ∧ ll Φ l j (U μ) 2 = (ll Φ l j (U μ) 1).flip :=
 qlv (by have := q79 hl j (i := U μ) (by unfold U; omega); rwa [ql3 hl j hμ] at this)
theorem qhe (j : Fin (nc Φ)) {μ : ℕ} (hμ : μ < 20) (hq : tn (U μ) 2 < 176) :
   ll Φ l j (tn (U μ) 2) (lrp (U μ) 2) = (ll Φ l j (tn (U μ) 1) (lrp (U μ) 1)).flip := by
 have hUi : U μ < 176 := by unfold U; omega
 have h1 : tn (U μ) 1 < 176 := by
   have := qai hUi (k := 1) (by norm_num)
   have hd := qay hUi (k := 1) (by norm_num)
   have : tn (U μ) 1 ≠ 176 := fun h => by have := (hd.mp h).2; omega
   omega
 have c1 := q89 hl j hUi (k := 1) (by norm_num) h1
 have c2 := q89 hl j hUi (k := 2) (by norm_num) hq
 have hu := qc9 hl j hμ
 rw [c2, hu.2, c1]
theorem qjg (j : Fin (nc Φ)) (r : Fin 3) :
   l (gnb Φ (j, Bv r) 2) 2 = (l (j, Bv r) 2).flip ∧
   gnb Φ (j, Bv r) 2 = ((unl Φ (pred Φ (lin Φ j r))).1, ULv (unl Φ (pred Φ (lin Φ j r))).2) := by
 have h := hl.1 (j, Bv r) 2
 change l (gnb Φ _ _) (grp Φ _ _) = _ at h
 have hr : grp Φ (j, Bv r) 2 = 2 := by simp only [grp]; rw [if_neg (by have := qhn r; simp_all)]
 rw [hr] at h
 refine ⟨h, ?_⟩
 have h16 : (Bv r).val < 16 := by simp only [Bv]; omega
 simp only [gnb, dif_neg (show ¬ tn (Bv r).val (2 : Fin 3).val < 176 by have := qhn r; simp_all),
   if_pos h16, qlu]
theorem qio (j : Fin (nc Φ)) (r : Fin 3) :
   l (gnb Φ (j, ULv r) 2) 2 = (l (j, ULv r) 2).flip ∧
   gnb Φ (j, ULv r) 2 = ((unl Φ (succ Φ (lin Φ j r))).1, Bv (unl Φ (succ Φ (lin Φ j r))).2) := by
 have h := hl.1 (j, ULv r) 2
 change l (gnb Φ _ _) (grp Φ _ _) = _ at h
 have hr : grp Φ (j, ULv r) 2 = 2 := by simp only [grp]; rw [if_neg (by have := qgf r; simp_all)]
 rw [hr] at h
 refine ⟨h, ?_⟩
 have h16 : ¬ (ULv r).val < 16 := by simp only [ULv]; omega
 simp only [gnb, dif_neg (show ¬ tn (ULv r).val (2 : Fin 3).val < 176 by have := qgf r; simp_all),
   if_neg h16, qlk]
theorem tree (j : Fin (nc Φ)) {i : ℕ} (h7 : 7 ≤ i) (h16 : i < 16) :
   (ll Φ l j i 0 = .O ∧ ll Φ l j i 1 = .O ∧ ll Φ l j i 2 = .O) ∨
   (ll Φ l j i 0 = .I ∧ ll Φ l j i 1 = .I ∧ ll Φ l j i 2 = .I) := by
 have hi : i < 176 := by omega
 have hnm : ∀ k < 3, ll Φ l j i k ≠ .M := by
   intro k hk
   obtain ⟨d, rfl⟩ : ∃ d, i = 7 + d := ⟨i - 7, by omega⟩
   rcases ql7 (d := d) (by omega) hk with h | ⟨h1, h2, h3, h4⟩
   · obtain ⟨hd, rfl⟩ := (qay hi hk).mp h
     have hs := (qbo hi hd).1 h16
     set r : Fin 3 := ⟨(7 + d - 8) / 3, hs.1⟩ with hr
     have hB : (⟨7 + d, hi⟩ : Fin 176) = Bv r := by ext; simp only [Bv, hr]; omega
     obtain ⟨hlab, hg⟩ := qjg hl j r
     rw [hg] at hlab
     have hu := qc9 hl (unl Φ (pred Φ (lin Φ j r))).1 (μ := 3 + 6 * (unl Φ (pred Φ (lin Φ j r))).2.val)
       (by omega)
     have h2 : ll Φ l (unl Φ (pred Φ (lin Φ j r))).1 (U (3 + 6 * (unl Φ (pred Φ (lin Φ j r))).2.val)) 2
         = l ((unl Φ (pred Φ (lin Φ j r))).1, ULv (unl Φ (pred Φ (lin Φ j r))).2) 2 := by
       rw [← qhx]
       simp only [ll, dif_pos (ULv _).isLt, Fin.eta, qge]
     intro hM
     have hM' : l (j, Bv r) 2 = .M := by
       simp only [ll, hi, dif_pos] at hM
       rw [← hB]; exact hM
     rw [hM'] at hlab
     rw [h2.symm, hu.2] at hlab
     exact qfc hu.1 hlab
   · have c := q89 hl j hi hk h3
     have hμ : tn (7 + d) k = U ((tn (7 + d) k - 16) / 8) := by unfold U; omega
     have hμ20 : (tn (7 + d) k - 16) / 8 < 20 := by omega
     have hu := qc9 hl j hμ20
     have hrp := (qhd hi hk h3).1
     intro hM
     rw [hM, hμ] at c
     rcases (show lrp (7 + d) k = 1 ∨ lrp (7 + d) k = 2 by omega) with e | e
     · rw [e] at c; exact hu.1 c
     · rw [e, hu.2] at c; exact qfc hu.1 c
 exact qkj (q79 hl j hi) (hnm 0 (by norm_num)) (hnm 1 (by norm_num)) (hnm 2 (by norm_num))
def st (o : Fin (nc Φ * 3)) : Bool := ll Φ l (unl Φ o).1 (8 + 3 * (unl Φ o).2.val) 0 == .O
theorem qbh (j : Fin (nc Φ)) {i : ℕ} (h7 : 7 ≤ i) (h16 : i < 16) :
   ll Φ l j i 1 = ll Φ l j i 0 ∧ ll Φ l j i 2 = ll Φ l j i 0 := by
 rcases tree hl j h7 h16 with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]
theorem qkm (o : Fin (nc Φ * 3)) : st (l := l) (succ Φ o) = st (l := l) o := by
 have hlin : lin Φ (unl Φ o).1 (unl Φ o).2 = o := qbg Φ o
 obtain ⟨hlk, hg⟩ := qio hl (unl Φ o).1 (unl Φ o).2
 rw [hg, hlin] at hlk
 have hr3 := (unl Φ o).2.isLt
 have hr3' := (unl Φ (succ Φ o)).2.isLt
 obtain ⟨t1, t2, t3, t4, t5, t6⟩ := qkr (unl Φ o).2.val hr3
 have a := qbh hl (unl Φ (succ Φ o)).1 (i := 8 + 3 * (unl Φ (succ Φ o)).2.val) (by omega) (by omega)
 have c := (qc9 hl (unl Φ o).1 (μ := 3 + 6 * (unl Φ o).2.val) (by omega)).2
 have d := q89 hl (unl Φ o).1 (i := U (3 + 6 * (unl Φ o).2.val)) (k := 1) (by unfold U; omega)
   (by norm_num) (by rw [t1]; omega)
 rw [t1, t2] at d
 have e := qbh hl (unl Φ o).1 (i := 7 + 3 * (unl Φ o).2.val) (by omega) (by omega)
 have f := qhe hl (unl Φ o).1 (μ := 2 + 6 * (unl Φ o).2.val) (by omega) (by rw [t5]; omega)
 rw [t5, t6, t3, t4] at f
 have key : ll Φ l (unl Φ (succ Φ o)).1 (8 + 3 * (unl Φ (succ Φ o)).2.val) 0 =
     ll Φ l (unl Φ o).1 (8 + 3 * (unl Φ o).2.val) 0 := by
   calc _ = ll Φ l (unl Φ (succ Φ o)).1 (8 + 3 * (unl Φ (succ Φ o)).2.val) 2 := a.2.symm
     _ = (l ((unl Φ o).1, ULv (unl Φ o).2) 2).flip := by rw [qm4]; exact hlk
     _ = (ll Φ l (unl Φ o).1 (U (3 + 6 * (unl Φ o).2.val)) 2).flip := by rw [ql4]
     _ = (ll Φ l (unl Φ o).1 (7 + 3 * (unl Φ o).2.val) 1).flip.flip.flip := by
       rw [c, d]; simp only [Lab.flip_flip]
     _ = (ll Φ l (unl Φ o).1 (7 + 3 * (unl Φ o).2.val) 0).flip := by rw [e.1, Lab.flip_flip]
     _ = _ := by rw [f, Lab.flip_flip]
 unfold st
 rw [key]
def tau (x : Fin Φ.numVars) : Bool :=
 if h : (occ Φ x).Nonempty then st (l := l) ((occ Φ x).min' h) else false
theorem qgc (o : Fin (nc Φ * 3)) : st (l := l) o = tau (l := l) (var Φ o) := by
 induction' h : o.val using Nat.strong_induction_on with n ih generalizing o
 by_cases hb : ∃ o', o' < o ∧ var Φ o' = var Φ o
 · have hp := pred_lt Φ o hb
   have := ih (pred Φ o).val (by rw [← h]; exact hp) (pred Φ o) rfl
   rw [qdj] at this
   rw [← this, ← qkm hl (pred Φ o), succ_pred]
 · have hne : (occ Φ (var Φ o)).Nonempty := ⟨o, qeu Φ o⟩
   have hmin : (occ Φ (var Φ o)).min' hne = o := by
     apply le_antisymm (Finset.min'_le _ _ (qeu Φ o))
     apply Finset.le_min'
     intro y hy
     by_contra hc
     push Not at hc
     exact hb ⟨y, hc, by simpa [occ] using hy⟩
   simp only [tau, hne, dif_pos, hmin]
theorem qhk (j : Fin (nc Φ)) :
   ¬ (st (l := l) (lin Φ j 0) = st (l := l) (lin Φ j 1) ∧ st (l := l) (lin Φ j 1) = st (l := l) (lin Φ j 2)) := by
 have hs : ∀ r : Fin 3, st (l := l) (lin Φ j r) = (ll Φ l j (8 + 3 * r.val) 0 == .O) := by
   intro r; simp only [st, qey]
 rw [hs 0, hs 1, hs 2]
 obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := ql0
 have x5 := qhe hl j (μ := 5) (by norm_num) (by rw [e1]; norm_num)
 rw [e1, e2, e3, e4] at x5
 have x11 := qhe hl j (μ := 11) (by norm_num) (by rw [e5]; norm_num)
 rw [e5, e6, e7, e8] at x11
 have x17 := qhe hl j (μ := 17) (by norm_num) (by rw [e9]; norm_num)
 rw [e9, e10, e11, e12] at x17
 have p12 := q89 hl j (i := 0) (k := 0) (by norm_num) (by norm_num) (by rw [e13]; norm_num)
 rw [e13, e14] at p12
 have c11 := q89 hl j (i := 1) (k := 1) (by norm_num) (by norm_num) (by rw [e15]; decide)
 rw [e15, e16] at c11
 have hb1 : ll Φ l j 1 1 ≠ .M := by
   intro hM; rw [hM] at c11; exact (qc9 hl j (μ := 0) (by norm_num)).1 c11
 have ok0 := q79 hl j (i := 0) (by norm_num)
 have ok1 := q79 hl j (i := 1) (by norm_num)
 have nm : ∀ i, 7 ≤ i → i < 16 → ll Φ l j i 0 ≠ .M := by
   intro i h7 h16
   rcases tree hl j h7 h16 with ⟨a, -, -⟩ | ⟨a, -, -⟩ <;> rw [a] <;> decide
 rw [x5, x11, (qbh hl j (i := 8) (by norm_num) (by norm_num)).1,
   (qbh hl j (i := 11) (by norm_num) (by norm_num)).1] at ok0
 rw [p12, x17, (qbh hl j (i := 14) (by norm_num) (by norm_num)).1] at ok1
 intro h
 exact qfj _ _ _ _ _ h (nm 8 (by norm_num) (by norm_num)) (nm 11 (by norm_num) (by norm_num))
   (nm 14 (by norm_num) (by norm_num)) ok0 ok1 hb1
theorem backward : Φ.q9f := by
 refine ⟨tau (l := l), fun c hc => ?_⟩
 obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
 obtain ⟨v0, v1, v2⟩ := qgz (Φ := Φ) j
 have := qhk hl j
 rw [qgc hl, qgc hl, qgc hl, v0, v1, v2] at this
 exact this
end Back
end G43
namespace G43
open OMA.S_mo_43679
theorem qe1 (s0 s1 s2 : Bool) : (s0, s1, s2) ∈ qhf := by
 cases s0 <;> cases s1 <;> cases s2 <;> decide
theorem qk1 (s0 s1 s2 : Bool) {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) :
   lab s0 s1 s2 (tn i k) (lrp i k) = (lab s0 s1 s2 i k).flip := by
 have h := qgr
 simp only [qga, List.all_eq_true] at h
 have h' := q5r (h _ (qe1 s0 s1 s2)) i hi k hk
 simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
 rcases h' with h' | h'
 · omega
 · exact h'
theorem qm5 (s0 s1 s2 : Bool) (hn : ¬ (s0 = s1 ∧ s1 = s2)) {i : ℕ} (hi : i < 176) :
   okv (lab s0 s1 s2 i 0) (lab s0 s1 s2 i 1) (lab s0 s1 s2 i 2) := by
 have h := qhy
 simp only [qi2, List.all_eq_true] at h
 have h' := h _ (qe1 s0 s1 s2)
 simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
   decide_eq_true_eq] at h'
 rcases h' with h' | h'
 · exact absurd h' hn
 · exact h' i hi
theorem qeg (s0 s1 s2 : Bool) (r : ℕ) (hr : r < 3) :
   lab s0 s1 s2 (8 + 3 * r) 2 = src (sr s0 s1 s2 r) ∧ lab s0 s1 s2 (40 + 48 * r) 2 = bd (sr s0 s1 s2 r) := by
 have h := qho
 simp only [qh3, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
 exact h _ (qe1 s0 s1 s2) r hr
theorem qje (b : Bool) : (src b).flip = bd b := by cases b <;> rfl
theorem qkl (b : Bool) : (bd b).flip = src b := by cases b <;> rfl
section Fwd
variable (Φ : q9x)
def gl (τ : Fin Φ.numVars → Bool) (v : Vx Φ) (k : Fin 3) : Lab :=
 lab (τ (var Φ (lin Φ v.1 0))) (τ (var Φ (lin Φ v.1 1))) (τ (var Φ (lin Φ v.1 2))) v.2.val k.val
theorem qef (τ : Fin Φ.numVars → Bool) (j : Fin (nc Φ)) (r : Fin 3) :
   sr (τ (var Φ (lin Φ j 0))) (τ (var Φ (lin Φ j 1))) (τ (var Φ (lin Φ j 2))) r.val = τ (var Φ (lin Φ j r)) := by
 fin_cases r <;> rfl
theorem forward (τ : Fin Φ.numVars → Bool) (hτ : ∀ c ∈ Φ.clauses, ¬ (τ c.1 = τ c.2.1 ∧ τ c.2.1 = τ c.2.2)) :
   (graph Φ).qfv (gl Φ τ) := by
 constructor
 · rintro ⟨j, i⟩ k
   change gl Φ τ (gnb Φ (j, i) k) (grp Φ (j, i) k) = (gl Φ τ (j, i) k).flip
   by_cases ht : tn i.val k.val < 176
   · have hg : gnb Φ (j, i) k = (j, ⟨tn i.val k.val, ht⟩) := by simp only [gnb, ht, dif_pos]
     have hr : grp Φ (j, i) k = f3 (lrp i.val k.val) := by simp only [grp, ht, if_pos]
     rw [hg, hr]
     simp only [gl]
     rw [qg6 (qhd i.isLt k.isLt ht).1]
     exact qk1 _ _ _ i.isLt k.isLt ht
   · have hd := (qay i.isLt k.isLt).mp (by have := qai i.isLt k.isLt; omega)
     have hk2 : k = 2 := Fin.ext hd.2
     subst hk2
     have hr : grp Φ (j, i) 2 = 2 := by simp only [grp, ht, if_neg, not_false_eq_true]
     rw [hr]
     have hs := qbo i.isLt hd.1
     by_cases h16 : i.val < 16
     · obtain ⟨hs1, hs2⟩ := hs.1 h16
       set r : Fin 3 := ⟨(i.val - 8) / 3, hs1⟩ with hrdef
       have hf : f3 ((i.val - 8) / 3) = r := by ext; simp [f3, hrdef, Nat.mod_eq_of_lt hs1]
       have hg : gnb Φ (j, i) 2 = ((unl Φ (pred Φ (lin Φ j r))).1, ULv (unl Φ (pred Φ (lin Φ j r))).2) := by
         simp only [gnb, dif_neg ht, if_pos h16, hf]
       rw [hg]
       simp only [gl, Fin.val_two]
       have e1 := (qeg (τ (var Φ (lin Φ (unl Φ (pred Φ (lin Φ j r))).1 0)))
         (τ (var Φ (lin Φ (unl Φ (pred Φ (lin Φ j r))).1 1)))
         (τ (var Φ (lin Φ (unl Φ (pred Φ (lin Φ j r))).1 2))) _ (unl Φ (pred Φ (lin Φ j r))).2.isLt).2
       have e2 := (qeg (τ (var Φ (lin Φ j 0))) (τ (var Φ (lin Φ j 1))) (τ (var Φ (lin Φ j 2))) _ hs1).1
       rw [show (ULv (unl Φ (pred Φ (lin Φ j r))).2).val = 40 + 48 * (unl Φ (pred Φ (lin Φ j r))).2.val from rfl,
         e1, qef, qbg, qdj]
       rw [← hs2] at e2
       rw [e2, qje]
       congr 1
       exact (qef Φ τ j r).symm
     · obtain ⟨hs1, hs2⟩ := hs.2 h16
       set r : Fin 3 := ⟨(i.val - 40) / 48, hs1⟩ with hrdef
       have hf : f3 ((i.val - 40) / 48) = r := by ext; simp [f3, hrdef, Nat.mod_eq_of_lt hs1]
       have hg : gnb Φ (j, i) 2 = ((unl Φ (succ Φ (lin Φ j r))).1, Bv (unl Φ (succ Φ (lin Φ j r))).2) := by
         simp only [gnb, dif_neg ht, if_neg h16, hf]
       rw [hg]
       simp only [gl, Fin.val_two]
       have e1 := (qeg (τ (var Φ (lin Φ (unl Φ (succ Φ (lin Φ j r))).1 0)))
         (τ (var Φ (lin Φ (unl Φ (succ Φ (lin Φ j r))).1 1)))
         (τ (var Φ (lin Φ (unl Φ (succ Φ (lin Φ j r))).1 2))) _ (unl Φ (succ Φ (lin Φ j r))).2.isLt).1
       have e2 := (qeg (τ (var Φ (lin Φ j 0))) (τ (var Φ (lin Φ j 1))) (τ (var Φ (lin Φ j 2))) _ hs1).2
       rw [show (Bv (unl Φ (succ Φ (lin Φ j r))).2).val = 8 + 3 * (unl Φ (succ Φ (lin Φ j r))).2.val from rfl,
         e1, qef, qbg, qfy]
       rw [← hs2] at e2
       rw [e2, qkl]
       congr 1
       exact (qef Φ τ j r).symm
 · rintro ⟨j, i⟩
   obtain ⟨v0, v1, v2⟩ := qgz (Φ := Φ) j
   have hn := hτ _ (List.get_mem Φ.clauses j)
   rw [← v0, ← v1, ← v2] at hn
   exact qm5 _ _ _ hn i.isLt
end Fwd
theorem q7n (Φ : q9x) :
   cubic (q9s Φ) ∧ (admitsPartition (q9s Φ) (2 * (nc Φ * 176)) ↔ Φ.q9f) := by
 refine ⟨PG.qgu _ _, fun h => ?_, fun h => ?_⟩
 · obtain ⟨l, hl⟩ := PG.qgh _ _ h
   exact backward hl
 · obtain ⟨τ, hτ⟩ := h
   exact PG.qg0 _ _ _ (forward Φ τ hτ)
end G43
namespace G43
open OMA.S_mo_43679
theorem qdv {a b : ℕ} (h : a.bits = b.bits) : a = b :=
 Nat.eq_of_testBit_eq (fun i => by rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h])
theorem qh5 : ∀ (k l : ℕ) (u v : Bits),
   List.replicate k true ++ false :: u = List.replicate l true ++ false :: v → k = l ∧ u = v
 | 0, 0, u, v, h => by simpa using h
 | 0, l + 1, u, v, h => by simp [List.replicate_succ] at h
 | k + 1, 0, u, v, h => by simp [List.replicate_succ] at h
 | k + 1, l + 1, u, v, h => by
   simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
   obtain ⟨h1, h2⟩ := qh5 k l u v h
   exact ⟨by omega, h2⟩
theorem qfe {a b x y : Bits} (h : frame a ++ x = frame b ++ y) : a = b ∧ x = y := by
 simp only [frame, List.append_assoc, List.singleton_append] at h
 obtain ⟨hl, h'⟩ := qh5 _ _ _ _ h
 exact List.append_inj h' hl
theorem q9i {n : ℕ} (f : Fin n → Fin n → Bool) :
   (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.length = n * n := by
 simp [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]
theorem qha : ∀ {k n : ℕ} (R R' : Fin k → List Bool), (∀ i, (R i).length = n) → (∀ i, (R' i).length = n) →
   (List.ofFn R).flatten = (List.ofFn R').flatten → R = R'
 | 0, _, R, R', _, _, _ => funext (fun i => i.elim0)
 | k + 1, n, R, R', hR, hR', h => by
   rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at h
   obtain ⟨h0, h1⟩ := List.append_inj h (by rw [hR, hR'])
   have := qha (fun i => R i.succ) (fun i => R' i.succ) (fun i => hR _) (fun i => hR' _) h1
   funext i
   refine Fin.cases h0 (fun j => ?_) i
   exact congrFun this j
theorem qj7 {n n' : ℕ} {E : Finset (Edge n)} {E' : Finset (Edge n')} {t t' : ℕ}
   (h : encode n E t = encode n' E' t') : n = n' := by
 simp only [encode, List.append_assoc] at h
 exact qdv (qfe h).1
theorem qgt {n : ℕ} {E E' : Finset (Edge n)} {t t' : ℕ} (h : encode n E t = encode n E' t') :
   E = E' ∧ t = t' := by
 simp only [encode, List.append_assoc] at h
 have h2 := (qfe h).2
 obtain ⟨hm, ht⟩ := List.append_inj h2 (by rw [q9i, q9i])
 have hrows := qha (n := n) _ _ (fun i => by simp) (fun i => by simp) hm
 refine ⟨?_, qdv ht⟩
 ext ⟨i, j⟩
 have hij := congrArg (fun l => l.getD j.val false) (congrFun hrows i)
 simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hij
 simpa using hij
theorem qk9 (Φ : q9x) :
   encode (nc Φ * 176) (q9s Φ) (2 * (nc Φ * 176)) ∈ yesInstances ↔ Φ.q9f := by
 constructor
 · rintro ⟨n, E, t, hx, -, hp⟩
   have hn := qj7 hx
   subst hn
   obtain ⟨hE, ht⟩ := qgt hx
   rw [← hE, ← ht] at hp
   exact (q7n Φ).2.mp hp
 · intro hf
   exact ⟨_, _, _, rfl, (q7n Φ).1, (q7n Φ).2.mpr hf⟩
end G43
namespace G43
open OMA.S_mo_43679
structure S3 where
 numVars : ℕ
 clauses : List ((Fin numVars × Bool) × (Fin numVars × Bool) × (Fin numVars × Bool))
def S3.Sat (F : S3) : Prop :=
 ∃ τ : Fin F.numVars → Bool, ∀ c ∈ F.clauses, τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2
section
variable (F : S3)
abbrev nv : ℕ := 2 * F.numVars + 2 * F.clauses.length + 1
def vP (x : Fin F.numVars) : Fin (nv F) := ⟨x.val, by unfold nv; omega⟩
def vN (x : Fin F.numVars) : Fin (nv F) := ⟨F.numVars + x.val, by unfold nv; omega⟩
def vY (j : Fin F.clauses.length) : Fin (nv F) := ⟨2 * F.numVars + j.val, by unfold nv; omega⟩
def vY' (j : Fin F.clauses.length) : Fin (nv F) := ⟨2 * F.numVars + F.clauses.length + j.val, by unfold nv; omega⟩
def vZ : Fin (nv F) := ⟨2 * F.numVars + 2 * F.clauses.length, by unfold nv; omega⟩
def vL (l : Fin F.numVars × Bool) : Fin (nv F) := if l.2 then vP F l.1 else vN F l.1
def cl3 (j : Fin F.clauses.length) : List (Fin (nv F) × Fin (nv F) × Fin (nv F)) :=
 [(vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j),
  (vY' F j, vL F (F.clauses.get j).2.2, vZ F), (vY F j, vY' F j, vY' F j)]
def toM : q9x where
 numVars := nv F
 clauses := (List.finRange F.numVars).map (fun x => (vP F x, vN F x, vN F x)) ++
   (List.finRange F.clauses.length).flatMap (cl3 F)
end
theorem qk5 {a b c : Bool} : ¬ ((!a) = (!b) ∧ (!b) = (!c)) ↔ ¬ (a = b ∧ b = c) := by
 cases a <;> cases b <;> cases c <;> decide
theorem qf5 (F : S3) (j : Fin F.clauses.length) {c} (hc : c ∈ cl3 F j) : c ∈ (toM F).clauses :=
 List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hc⟩)
theorem mem_cons (F : S3) (x : Fin F.numVars) : (vP F x, vN F x, vN F x) ∈ (toM F).clauses :=
 List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)
theorem qil (F : S3) (h : (toM F).q9f) : F.Sat := by
 obtain ⟨σ0, hσ0⟩ := h
 obtain ⟨σ, hσ, hz⟩ : ∃ σ : Fin (nv F) → Bool,
     (∀ c ∈ (toM F).clauses, ¬ (σ c.1 = σ c.2.1 ∧ σ c.2.1 = σ c.2.2)) ∧ σ (vZ F) = false := by
   by_cases hz : σ0 (vZ F) = false
   · exact ⟨σ0, hσ0, hz⟩
   · exact ⟨fun v => !σ0 v, fun c hc => qk5.mpr (hσ0 c hc), by simpa using hz⟩
 have hN : ∀ x, σ (vN F x) = !σ (vP F x) := by
   intro x
   have := hσ _ (mem_cons F x)
   revert this; cases σ (vP F x) <;> cases σ (vN F x) <;> simp
 have hL : ∀ l : Fin F.numVars × Bool, σ (vL F l) = (σ (vP F l.1) == l.2) := by
   rintro ⟨x, s⟩
   cases s <;> simp [vL, hN]
 refine ⟨fun x => σ (vP F x), fun c hc => ?_⟩
 obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
 have h1 := hσ _ (qf5 F j
   (c := (vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j)) (by simp [cl3]))
 have h2 := hσ _ (qf5 F j (c := (vY' F j, vL F (F.clauses.get j).2.2, vZ F)) (by simp [cl3]))
 have h3 := hσ _ (qf5 F j (c := (vY F j, vY' F j, vY' F j)) (by simp [cl3]))
 simp only [hL, hz] at h1 h2 h3
 show σ (vP F _) = _ ∨ σ (vP F _) = _ ∨ σ (vP F _) = _
 revert h1 h2 h3
 cases σ (vP F (F.clauses.get j).1.1) <;> cases (F.clauses.get j).1.2 <;>
   cases σ (vP F (F.clauses.get j).2.1.1) <;> cases (F.clauses.get j).2.1.2 <;>
   cases σ (vP F (F.clauses.get j).2.2.1) <;> cases (F.clauses.get j).2.2.2 <;>
   cases σ (vY F j) <;> cases σ (vY' F j) <;> simp
def qam (F : S3) (τ : Fin F.numVars → Bool) (v : ℕ) : Bool :=
 if h : v < F.numVars then τ ⟨v, h⟩
 else if h2 : v < 2 * F.numVars then !τ ⟨v - F.numVars, by omega⟩
 else if h3 : v < 2 * F.numVars + F.clauses.length then
   !((τ (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).1.1 == (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).1.2) ||
     (τ (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).2.1.1 == (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).2.1.2))
 else if h4 : v < 2 * F.numVars + 2 * F.clauses.length then
   ((τ (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).1.1 ==
       (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).1.2) ||
     (τ (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).2.1.1 ==
       (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).2.1.2))
 else false
def sig (F : S3) (τ : Fin F.numVars → Bool) (v : Fin (nv F)) : Bool := qam F τ v.val
theorem qgd (F : S3) (h : F.Sat) : (toM F).q9f := by
 obtain ⟨τ, hτ⟩ := h
 have sP : ∀ x, sig F τ (vP F x) = τ x := by
   intro x
   show qam F τ x.val = _
   rw [qam, dif_pos x.isLt]
 have sN : ∀ x, sig F τ (vN F x) = !τ x := by
   intro x
   have hx := x.isLt
   show qam F τ (F.numVars + x.val) = _
   rw [qam, dif_neg (by omega), dif_pos (by omega)]
   congr 2
   ext; simp
 have sL : ∀ l : Fin F.numVars × Bool, sig F τ (vL F l) = (τ l.1 == l.2) := by
   rintro ⟨x, b⟩
   cases b <;> simp [vL, sP, sN]
 have sY : ∀ j : Fin F.clauses.length, sig F τ (vY F j) =
     !((τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) || (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2)) := by
   intro j
   have hj := j.isLt
   show qam F τ (2 * F.numVars + j.val) = _
   rw [qam, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
   have : (⟨2 * F.numVars + j.val - 2 * F.numVars, by omega⟩ : Fin F.clauses.length) = j := by ext; simp
   rw [this]
 have sY' : ∀ j : Fin F.clauses.length, sig F τ (vY' F j) =
     ((τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) || (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2)) := by
   intro j
   have hj := j.isLt
   show qam F τ (2 * F.numVars + F.clauses.length + j.val) = _
   rw [qam, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
   have : (⟨2 * F.numVars + F.clauses.length + j.val - 2 * F.numVars - F.clauses.length, by omega⟩ :
       Fin F.clauses.length) = j := by ext; simp only; omega
   rw [this]
 have sZ : sig F τ (vZ F) = false := by
   show qam F τ (2 * F.numVars + 2 * F.clauses.length) = _
   rw [qam, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
 refine ⟨sig F τ, fun c hc => ?_⟩
 rcases List.mem_append.mp hc with hc | hc
 · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
   show ¬ (sig F τ (vP F x) = sig F τ (vN F x) ∧ sig F τ (vN F x) = sig F τ (vN F x))
   rw [sP, sN]
   cases τ x <;> simp
 · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hc
   have hsat := hτ _ (List.get_mem F.clauses j)
   have hj' : c = (vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j) ∨
       c = (vY' F j, vL F (F.clauses.get j).2.2, vZ F) ∨ c = (vY F j, vY' F j, vY' F j) := by
     unfold cl3 at hj
     rcases List.mem_cons.mp hj with h | hj
     · exact Or.inl h
     rcases List.mem_cons.mp hj with h | hj
     · exact Or.inr (Or.inl h)
     exact Or.inr (Or.inr (List.mem_singleton.mp hj))
   rcases hj' with rfl | rfl | rfl
   · show ¬ (sig F τ (vL F _) = sig F τ (vL F _) ∧ sig F τ (vL F _) = sig F τ (vY F j))
     rw [sL, sL, sY]
     cases τ (F.clauses.get j).1.1 <;> cases (F.clauses.get j).1.2 <;>
       cases τ (F.clauses.get j).2.1.1 <;> cases (F.clauses.get j).2.1.2 <;> simp
   · show ¬ (sig F τ (vY' F j) = sig F τ (vL F _) ∧ sig F τ (vL F _) = sig F τ (vZ F))
     rw [sL, sY', sZ]
     revert hsat
     cases τ (F.clauses.get j).1.1 <;> cases (F.clauses.get j).1.2 <;>
       cases τ (F.clauses.get j).2.1.1 <;> cases (F.clauses.get j).2.1.2 <;>
       cases τ (F.clauses.get j).2.2.1 <;> cases (F.clauses.get j).2.2.2 <;> simp
   · show ¬ (sig F τ (vY F j) = sig F τ (vY' F j) ∧ sig F τ (vY' F j) = sig F τ (vY' F j))
     rw [sY, sY']
     cases (τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) <;>
       cases (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2) <;> simp
theorem qjz (F : S3) : (toM F).q9f ↔ F.Sat := ⟨qil F, qgd F⟩
end G43
namespace G43
open OMA.S_mo_43679
theorem qgv (F : S3) :
   encode (nc (toM F) * 176) (q9s (toM F)) (2 * (nc (toM F) * 176)) ∈ yesInstances ↔ F.Sat :=
 (qk9 (toM F)).trans (qjz F)
end G43
namespace G43
open Computability Turing
section Comb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
theorem q2w [Finite αΓ] [Finite βΓ] :
   q1 (q6 ea eb) ea Prod.fst := q3f ea eb
theorem q4m [Finite αΓ] [Finite βΓ] :
   q1 (q6 ea eb) eb Prod.snd := q3b ea eb
theorem qr [Finite αΓ] (b : β) :
   q1 ea eb (fun _ => b) := q2z ea eb b
theorem q3r {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x => f x + g x) :=
 (hf.prodMk hg).comp q38
theorem q4l {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x => f x * g x) :=
 (hf.prodMk hg).comp q28
theorem qdg {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x => f x - g x) :=
 (hf.prodMk hg).comp q37
theorem q7l {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x => f x / g x) :=
 (hf.prodMk hg).comp q46
theorem qa2 {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x => f x % g x) :=
 (hf.prodMk hg).comp q91
theorem qle {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea encodeBool (fun x => decide (f x ≤ g x)) :=
 (hf.prodMk hg).comp q2h
theorem qlt {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea encodeBool (fun x => decide (f x < g x)) :=
 (hf.prodMk hg).comp q49
theorem qeq {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea encodeBool (fun x => decide (f x = g x)) :=
 (hf.prodMk hg).comp q3a
theorem qaf {f : α → List Bool} {g : α → ℕ} (hf : q1 ea id f)
   (hg : q1 ea q3 g) :
   q1 ea encodeBool (fun x => (f x).getD (g x) false) :=
 (hf.prodMk hg).comp q43
theorem qbp {f : α → List Bool} (hf : q1 ea id f) :
   q1 ea q3 (fun x => (f x).length) :=
 hf.comp (q1u (id : List Bool → List Bool))
theorem qdh {f g : α → List Bool} (hf : q1 ea id f)
   (hg : q1 ea id g) :
   q1 ea id (fun x => f x ++ g x) :=
 (hf.prodMk hg).comp q21
theorem qhg [Finite αΓ] {f : α → ℕ} (hf : q1 ea q3 f) (b : Bool) :
   q1 ea id (fun x => List.replicate (f x) b) :=
 (hf.prodMk (qr (eb := encodeBool) b)).comp q4o
theorem qlf [Finite αΓ] {f g : α → ℕ} (hf : q1 ea q3 f)
   (hg : q1 ea q3 g) :
   q1 ea q3 (fun x => f x / 2 ^ g x) := by
 let step : (α × ℕ) × List Bool → List Bool := fun p => List.replicate (p.2.length / 2) true
 have hinv : ∀ x j, q19 step (fun x => List.replicate (f x) true) x j =
     List.replicate (f x / 2 ^ j) true := by
   intro x j
   induction j with
   | zero => simp
   | succ j ih =>
     rw [q4h, ih]
     simp only [step, List.length_replicate, pow_succ, Nat.div_div_eq_div_mul]
 obtain ⟨B, hB⟩ := hf.q36
 have hstep : q1 (q6 (q6 ea q3) (id : List Bool → List Bool))
     (id : List Bool → List Bool) step :=
   qhg (q7l (qbp q4m) (qr 2)) true
 have hiter := hg.q50 (qhg hf true) hstep B (fun x j _ => by
   rw [hinv]
   simp only [List.length_replicate]
   exact (Nat.div_le_self _ _).trans (by simpa [q2d] using hB x))
 exact (qbp hiter).of_eq fun x => by simp only [hinv, List.length_replicate]
end Comb
theorem qgs (N : ℕ) : N.bits = (List.range N.size).map (fun i => N.testBit i) := by
 apply List.ext_getElem
 · simp [Nat.size_eq_bits_len]
 · intro i h1 _
   simp only [List.getElem_map, List.getElem_range, Nat.testBit_eq_inth]
   rw [List.getI_eq_getElem _ h1]
theorem q9n {s : ℕ} : ∀ {B : ℕ}, s ≤ B →
   ((List.range B).filter (fun i => decide (i < s))).length = s
 | 0, h => by simp; omega
 | B + 1, h => by
   rw [List.range_succ, List.filter_append, List.length_append]
   rcases Nat.lt_or_ge B s with hB | hB
   · have hs : s = B + 1 := by omega
     subst hs
     rw [List.filter_eq_self.mpr (fun a ha => by simp at ha; simp; omega)]
     simp
   · rw [q9n hB]
     simp; omega
theorem qhu (N : ℕ) : ((List.range N).filter (fun i => decide (0 < N / 2 ^ i))).length = N.size := by
 have h : ∀ i, decide (0 < N / 2 ^ i) = decide (i < N.size) := by
   intro i
   refine decide_eq_decide.mpr ?_
   rw [Nat.lt_size, Nat.div_pos_iff]
   exact ⟨fun h => h.2, fun h => ⟨Nat.two_pow_pos i, h⟩⟩
 simp only [h]
 exact q9n (Nat.size_le.mpr Nat.lt_two_pow_self)
section Bits
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
theorem qec {f : α → ℕ} (hf : q1 ea q3 f) :
   q1 ea id (fun x => (f x).bits) := by
 have hf1 : q1 (q6 ea q3) q3 (fun p : α × ℕ => f p.1) :=
   q2w.comp hf
 have hsz : q1 ea q3 (fun x => (f x).size) :=
   (hf.q6k (qlt (qr 0) (qlf hf1 q4m))).of_eq fun x => qhu (f x)
 have hbit : q1 (q6 ea q3) encodeBool
     (fun p : α × ℕ => (f p.1).testBit p.2) :=
   (qeq (qa2 (qlf hf1 q4m) (qr 2)) (qr 1)).of_eq fun p => Nat.testBit_eq_decide_div_mod_eq.symm
 exact (hsz.q8y hbit).of_eq fun x => (qgs (f x)).symm
end Bits
def leq (a b : List Bool) : Bool :=
 decide (a.length = b.length) && (List.range a.length).all (fun i => a.getD i false == b.getD i false)
theorem qgy (a b : List Bool) : leq a b = true ↔ a = b := by
 constructor
 · intro h
   simp only [leq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
   apply List.ext_getElem h.1
   intro i h1 h2
   have := h.2 i h1
   rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
 · rintro rfl
   simp [leq]
section Leq
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
theorem qmg {f g : α → List Bool} (hf : q1 ea id f) (hg : q1 ea id g) :
   q1 ea encodeBool (fun x => leq (f x) (g x)) :=
 (qeq (qbp hf) (qbp hg)).and ((qbp hf).forall_lt
   ((qaf (q2w.comp hf) q4m).qg5 (qaf (q2w.comp hg) q4m)))
end Leq
end G43
namespace G43
open OMA.S_mo_43679 Computability Turing
def qu (F : q7) : S3 := ⟨F.numVars, F.clauses⟩
def lv (F : q7) (p : Bool) (v : ℕ) : ℕ := if p then v else F.numVars + v
def q87 (F : q7) (o : ℕ) : ℕ :=
 if decide (o / 3 < F.numVars) then
   (if decide (o % 3 = 0) then o / 3 else F.numVars + o / 3)
 else if decide ((o / 3 - F.numVars) % 3 = 0) then
   (if decide (o % 3 = 0) then
     lv F (q4w F ((o / 3 - F.numVars) / 3)) (q5m F ((o / 3 - F.numVars) / 3))
    else if decide (o % 3 = 1) then
     lv F (q4x F ((o / 3 - F.numVars) / 3)) (q5n F ((o / 3 - F.numVars) / 3))
    else 2 * F.numVars + (o / 3 - F.numVars) / 3)
 else if decide ((o / 3 - F.numVars) % 3 = 1) then
   (if decide (o % 3 = 0) then 2 * F.numVars + F.clauses.length + (o / 3 - F.numVars) / 3
    else if decide (o % 3 = 1) then
     lv F (q4y F ((o / 3 - F.numVars) / 3)) (q5o F ((o / 3 - F.numVars) / 3))
    else 2 * F.numVars + 2 * F.clauses.length)
 else
   (if decide (o % 3 = 0) then 2 * F.numVars + (o / 3 - F.numVars) / 3
    else 2 * F.numVars + F.clauses.length + (o / 3 - F.numVars) / 3)
def nO (F : q7) : ℕ := 3 * (F.numVars + 3 * F.clauses.length)
def qcg (F : q7) (o s : ℕ) : Bool :=
 decide (q87 F s = q87 F o) &&
 ((decide (o < s) && (List.range (nO F)).all (fun p =>
     !(decide (o < p) && decide (p < s) && decide (q87 F p = q87 F o)))) ||
  (decide (s ≤ o) && (List.range (nO F)).all (fun p =>
     !((decide (o < p) || decide (p < s)) && decide (q87 F p = q87 F o)))))
def tab (k : ℕ) : List Bool := (List.range (176 * 176)).map (fun q => decide (tn (q / 176) k = q % 176))
def ulq (i : ℕ) : Bool := decide (i = 40) || decide (i = 88) || decide (i = 136)
def bvq (i : ℕ) : Bool := decide (i = 8) || decide (i = 11) || decide (i = 14)
def NN (F : q7) : ℕ := 176 * (F.numVars + 3 * F.clauses.length)
def entry (F : q7) (a b : ℕ) : Bool :=
 decide (a < b) &&
 ((decide (a / 176 = b / 176) && ((tab 0).getD (176 * (a % 176) + b % 176) false ||
     (tab 1).getD (176 * (a % 176) + b % 176) false || (tab 2).getD (176 * (a % 176) + b % 176) false)) ||
  (ulq (a % 176) && bvq (b % 176) &&
     qcg F (3 * (a / 176) + (a % 176 - 40) / 48) (3 * (b / 176) + (b % 176 - 8) / 3)) ||
  (bvq (a % 176) && ulq (b % 176) &&
     qcg F (3 * (b / 176) + (b % 176 - 40) / 48) (3 * (a / 176) + (a % 176 - 8) / 3)))
def qhr (F : q7) : List Bool :=
 frame (NN F).bits ++ (List.range (NN F * NN F)).map (fun k => entry F (k / NN F) (k % NN F)) ++
   (2 * NN F).bits
end G43
namespace G43
open OMA.S_mo_43679 Computability Turing
section M
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {F : α → q7}
theorem cnv (hF : q1 ea qi F) :
   q1 ea q3 (fun x => (F x).numVars) :=
 hF.comp q72
theorem cnm (hF : q1 ea qi F) :
   q1 ea q3 (fun x => (F x).clauses.length) :=
 hF.comp q6i
theorem clv {p : α → Bool} {v : α → ℕ} (hF : q1 ea qi F)
   (hp : q1 ea encodeBool p) (hv : q1 ea q3 v) :
   q1 ea q3 (fun x => lv (F x) (p x) (v x)) :=
 (q1.ite hp hv (q3r (cnv hF) hv)).of_eq fun _ => rfl
section Lits
variable {j : α → ℕ} (hF : q1 ea qi F) (hj : q1 ea q3 j)
include hF hj
theorem c1v : q1 ea q3 (fun x => q5m (F x) (j x)) :=
 (hF.prodMk hj).comp q7r
theorem c2v : q1 ea q3 (fun x => q5n (F x) (j x)) :=
 (hF.prodMk hj).comp q7t
theorem c3v : q1 ea q3 (fun x => q5o (F x) (j x)) :=
 (hF.prodMk hj).comp q7o
theorem c1p : q1 ea encodeBool (fun x => q4w (F x) (j x)) :=
 (hF.prodMk hj).comp q7m
theorem c2p : q1 ea encodeBool (fun x => q4x (F x) (j x)) :=
 (hF.prodMk hj).comp q7u
theorem c3p : q1 ea encodeBool (fun x => q4y (F x) (j x)) :=
 (hF.prodMk hj).comp q7p
end Lits
theorem qfq {o : α → ℕ} (hF : q1 ea qi F)
   (ho : q1 ea q3 o) :
   q1 ea q3 (fun x => q87 (F x) (o x)) := by
 have hn := cnv hF
 have hm := cnm hF
 have hc := q7l ho (qr 3)
 have hr := qa2 ho (qr 3)
 have hd := qdg hc hn
 have hj := q7l hd (qr 3)
 have hs := qa2 hd (qr 3)
 have h2n := q4l (qr 2) hn
 exact (q1.ite (qlt hc hn) (q1.ite (qeq hr (qr 0)) hc (q3r hn hc))
   (q1.ite (qeq hs (qr 0))
     (q1.ite (qeq hr (qr 0)) (clv hF (c1p hF hj) (c1v hF hj))
       (q1.ite (qeq hr (qr 1)) (clv hF (c2p hF hj) (c2v hF hj)) (q3r h2n hj)))
     (q1.ite (qeq hs (qr 1))
       (q1.ite (qeq hr (qr 0)) (q3r (q3r h2n hm) hj)
         (q1.ite (qeq hr (qr 1)) (clv hF (c3p hF hj) (c3v hF hj))
           (q3r h2n (q4l (qr 2) hm))))
       (q1.ite (qeq hr (qr 0)) (q3r h2n hj) (q3r (q3r h2n hm) hj))))).of_eq
   fun _ => rfl
theorem cnO (hF : q1 ea qi F) :
   q1 ea q3 (fun x => nO (F x)) :=
 q4l (qr 3) (q3r (cnv hF) (q4l (qr 3) (cnm hF)))
theorem qjx {o s : α → ℕ} (hF : q1 ea qi F)
   (ho : q1 ea q3 o) (hs : q1 ea q3 s) :
   q1 ea encodeBool (fun x => qcg (F x) (o x) (s x)) := by
 have hF1 : q1 (q6 ea q3) qi (fun q : α × ℕ => F q.1) :=
   q2w.comp hF
 have ho1 : q1 (q6 ea q3) q3 (fun q : α × ℕ => o q.1) :=
   q2w.comp ho
 have hs1 : q1 (q6 ea q3) q3 (fun q : α × ℕ => s q.1) :=
   q2w.comp hs
 have hp : q1 (q6 ea q3) q3 (fun q : α × ℕ => q.2) := q4m
 have hvo1 := qfq hF1 ho1
 have hvp := qfq hF1 hp
 have b1 := (((qlt ho1 hp).and (qlt hp hs1)).and (qeq hvp hvo1)).not
 have b2 := (((qlt ho1 hp).or (qlt hp hs1)).and (qeq hvp hvo1)).not
 exact ((qeq (qfq hF hs) (qfq hF ho)).and (((qlt ho hs).and ((cnO hF).forall_lt b1)).or
   ((qle hs ho).and ((cnO hF).forall_lt b2)))).of_eq fun _ => rfl
theorem cul {i : α → ℕ} (hi : q1 ea q3 i) :
   q1 ea encodeBool (fun x => ulq (i x)) :=
 (((qeq hi (qr 40)).or (qeq hi (qr 88))).or (qeq hi (qr 136))).of_eq fun _ => rfl
theorem cbv {i : α → ℕ} (hi : q1 ea q3 i) :
   q1 ea encodeBool (fun x => bvq (i x)) :=
 (((qeq hi (qr 8)).or (qeq hi (qr 11))).or (qeq hi (qr 14))).of_eq fun _ => rfl
theorem qkv {a b : α → ℕ} (hF : q1 ea qi F)
   (ha : q1 ea q3 a) (hb : q1 ea q3 b) :
   q1 ea encodeBool (fun x => entry (F x) (a x) (b x)) := by
 have hia := qa2 ha (qr 176)
 have hib := qa2 hb (qr 176)
 have hja := q7l ha (qr 176)
 have hjb := q7l hb (qr 176)
 have hidx := q3r (q4l (qr 176) hia) hib
 have hloc := (qeq hja hjb).and (((qaf (qr (tab 0)) hidx).or (qaf (qr (tab 1)) hidx)).or
   (qaf (qr (tab 2)) hidx))
 have hc1 := ((cul hia).and (cbv hib)).and (qjx hF
   (q3r (q4l (qr 3) hja) (q7l (qdg hia (qr 40)) (qr 48)))
   (q3r (q4l (qr 3) hjb) (q7l (qdg hib (qr 8)) (qr 3))))
 have hc2 := ((cbv hia).and (cul hib)).and (qjx hF
   (q3r (q4l (qr 3) hjb) (q7l (qdg hib (qr 40)) (qr 48)))
   (q3r (q4l (qr 3) hja) (q7l (qdg hia (qr 8)) (qr 3))))
 exact ((qlt ha hb).and ((hloc.or hc1).or hc2)).of_eq fun _ => rfl
theorem cNN (hF : q1 ea qi F) :
   q1 ea q3 (fun x => NN (F x)) :=
 q4l (qr 176) (q3r (cnv hF) (q4l (qr 3) (cnm hF)))
end M
theorem qml : q1 qi (id : List Bool → List Bool) qhr := by
 have hF : q1 qi qi (fun F : q7 => F) :=
   q1f _
 have hN := cNN hF
 have hbits := qec hN
 have hframe := qdh (qdh (qhg (qbp hbits) true) (qr [false])) hbits
 have hF1 : q1 (q6 qi q3) qi
     (fun q : q7 × ℕ => q.1) := q2w
 have hN1 := cNN hF1
 have hk : q1 (q6 qi q3) q3
     (fun q : q7 × ℕ => q.2) := q4m
 have hent := qkv hF1 (q7l hk hN1) (qa2 hk hN1)
 have hmat := (q4l hN hN).q8y hent
 have h2 := qec (q4l (qr 2) hN)
 exact (qdh (qdh hframe hmat) h2).of_eq fun _ => rfl
end G43
namespace G43
open OMA.S_mo_43679 Computability Turing
theorem qjb (F : q7) : F.IsSatisfiable ↔ (qu F).Sat := Iff.rfl
theorem qg7 (G : S3) : nc (toM G) = G.numVars + 3 * G.clauses.length := by
 have h3 : ∀ j, (cl3 G j).length = 3 := fun j => rfl
 simp only [nc, toM, List.length_append, List.length_map, List.length_finRange, List.length_flatMap, h3,
   List.map_const', List.sum_replicate, smul_eq_mul]
 ring
theorem qa8 {β γ : Type} (f : β → List γ) (hf : ∀ b, (f b).length = 3) :
   ∀ (L : List β) (d : ℕ), (L.flatMap f)[d]? = (L[d / 3]?).bind (fun b => (f b)[d % 3]?)
 | [], d => by simp
 | b :: L, d => by
   rw [List.flatMap_cons]
   by_cases hd : d < 3
   · rw [List.getElem?_append_left (by rw [hf]; exact hd)]
     have h1 : d / 3 = 0 := by omega
     have h2 : d % 3 = d := by omega
     simp [h1, h2]
   · rw [List.getElem?_append_right (by rw [hf]; omega), hf, qa8 f hf L (d - 3)]
     have h1 : d / 3 = (d - 3) / 3 + 1 := by omega
     have h2 : d % 3 = (d - 3) % 3 := by omega
     rw [h1, h2, List.getElem?_cons_succ]
section V
variable (F : q7)
theorem qi1 (l : Fin (qu F).numVars × Bool) : (vL (qu F) l).val = lv F l.2 l.1.val := by
 unfold vL lv; split <;> rfl
theorem qh1 (G : S3) (c : ℕ) : (toM G).clauses[c]? =
   ((List.finRange G.numVars).map (fun x => (vP G x, vN G x, vN G x)) ++
     (List.finRange G.clauses.length).flatMap (cl3 G))[c]? := rfl
theorem qk6 (c : ℕ) (hc : c < (toM (qu F)).clauses.length) :
   ((toM (qu F)).clauses[c].1.val = q87 F (3 * c) ∧ (toM (qu F)).clauses[c].2.1.val = q87 F (3 * c + 1) ∧
     (toM (qu F)).clauses[c].2.2.val = q87 F (3 * c + 2)) := by
 have e0 : 3 * c / 3 = c := by omega
 have e1 : (3 * c + 1) / 3 = c := by omega
 have e2 : (3 * c + 2) / 3 = c := by omega
 have f0 : 3 * c % 3 = 0 := by omega
 have f1 : (3 * c + 1) % 3 = 1 := by omega
 have f2 : (3 * c + 2) % 3 = 2 := by omega
 simp only [q87, e0, e1, e2, f0, f1, f2]
 have hlen : (toM (qu F)).clauses.length = F.numVars + 3 * F.clauses.length := qg7 (qu F)
 by_cases hcn : c < F.numVars
 · have hT : (toM (qu F)).clauses[c]? =
       some (vP (qu F) ⟨c, hcn⟩, vN (qu F) ⟨c, hcn⟩, vN (qu F) ⟨c, hcn⟩) := by
     rw [qh1, List.getElem?_append_left]
     · rw [List.getElem?_eq_getElem (by simpa [qu] using hcn)]
       simp [qu] <;> rfl
     · simpa [qu] using hcn
   obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp hT
   simp only [hT']
   simp [vP, vN, hcn, qu]
 · have hj : (c - F.numVars) / 3 < F.clauses.length := by omega
   have hB : (toM (qu F)).clauses[c]? =
       (cl3 (qu F) ⟨(c - F.numVars) / 3, hj⟩)[(c - F.numVars) % 3]? := by
     rw [qh1, List.getElem?_append_right]
     · simp only [List.length_map, List.length_finRange]
       rw [qa8 _ (fun _ => rfl), List.getElem?_eq_getElem (by simpa [qu] using hj)]
       simp [qu] <;> rfl
     · simp [qu]; omega
   have g1 := qc4 (Φ := F) hj
   have g2 := qc1 (Φ := F) hj
   have g3 := qc6 (Φ := F) hj
   have p1 := qbz (Φ := F) hj
   have p2 := qc2 (Φ := F) hj
   have p3 := qc0 (Φ := F) hj
   let jj : Fin (qu F).clauses.length := ⟨(c - F.numVars) / 3, hj⟩
   rcases (by omega : (c - F.numVars) % 3 = 0 ∨ (c - F.numVars) % 3 = 1 ∨ (c - F.numVars) % 3 = 2)
     with hs | hs | hs
   · rw [hs] at hB
     have hc3 : (cl3 (qu F) jj)[0]? = some (vL (qu F) ((qu F).clauses.get jj).1,
         vL (qu F) ((qu F).clauses.get jj).2.1, vY (qu F) jj) := by simp [cl3]
     obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp (hB.trans hc3)
     simp only [hT', qi1]
     simp [vY, hcn, hs, g1, g2, p1, p2, qu, jj]
   · rw [hs] at hB
     have hc3 : (cl3 (qu F) jj)[1]? = some (vY' (qu F) jj,
         vL (qu F) ((qu F).clauses.get jj).2.2, vZ (qu F)) := by simp [cl3]
     obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp (hB.trans hc3)
     simp only [hT', qi1]
     simp [vY', vZ, hcn, hs, g3, p3, qu, jj]
   · rw [hs] at hB
     have hc3 : (cl3 (qu F) jj)[2]? = some (vY (qu F) jj, vY' (qu F) jj, vY' (qu F) jj) := by
       simp [cl3]
     obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp (hB.trans hc3)
     simp only [hT']
     simp [vY, vY', hcn, hs, qu, jj]
theorem qkf (o : ℕ) (ho : o < nc (toM (qu F)) * 3) :
   (var (toM (qu F)) ⟨o, ho⟩).val = q87 F o := by
 obtain ⟨c, r, hr, rfl⟩ : ∃ c r, r < 3 ∧ o = 3 * c + r := ⟨o / 3, o % 3, Nat.mod_lt _ (by norm_num), by omega⟩
 have hc : c < (toM (qu F)).clauses.length := by unfold nc at ho; omega
 obtain ⟨h0, h1, h2⟩ := qk6 F c hc
 have hd : (3 * c + r) / 3 = c := by omega
 have hm : (3 * c + r) % 3 = r := by omega
 unfold var
 simp only [finProdFinEquiv_symm_apply, List.get_eq_getElem, Fin.coe_divNat, hd]
 have hmod : (Fin.modNat (⟨3 * c + r, ho⟩ : Fin (nc (toM (qu F)) * 3))) = ⟨r, hr⟩ := by
   ext; simp only [Fin.coe_modNat]; omega
 rw [hmod]
 interval_cases r
 · simpa using h0
 · simpa using h1
 · simpa using h2
end V
theorem qi9 (Φ : q9x) (o s : Fin (nc Φ * 3)) :
   succ Φ o = s ↔ (var Φ s = var Φ o ∧
     ((o < s ∧ ∀ p, o < p → p < s → var Φ p ≠ var Φ o) ∨
      (s ≤ o ∧ (∀ p, o < p → var Φ p ≠ var Φ o) ∧ ∀ p, p < s → var Φ p ≠ var Φ o))) := by
 have hocc : o ∈ occ Φ (var Φ o) := qeu Φ o
 have hne : (occ Φ (var Φ o)).Nonempty := ⟨o, hocc⟩
 unfold succ q70
 by_cases h : (aft Φ (var Φ o) o).Nonempty
 · rw [dif_pos h]
   have hm := Finset.mem_filter.mp (Finset.min'_mem (aft Φ (var Φ o) o) h)
   constructor
   · rintro rfl
     refine ⟨hm.2.2, Or.inl ⟨hm.2.1, fun p hp1 hp2 hp3 => ?_⟩⟩
     have := Finset.min'_le (aft Φ (var Φ o) o) p (by simp [aft, hp1, hp3])
     exact absurd (lt_of_lt_of_le hp2 this) (lt_irrefl _)
   · rintro ⟨hv, ⟨hos, hmin⟩ | ⟨-, hno, -⟩⟩
     · apply le_antisymm
       · exact Finset.min'_le _ _ (by simp [aft, hos, hv])
       · by_contra hlt
         push Not at hlt
         exact hmin _ hm.2.1 hlt hm.2.2
     · obtain ⟨p, hp⟩ := h
       simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and] at hp
       exact absurd hp.2 (hno p hp.1)
 · rw [dif_neg h, dif_pos hne]
   have hm := Finset.mem_filter.mp (Finset.min'_mem (occ Φ (var Φ o)) hne)
   have hno : ∀ p, o < p → var Φ p ≠ var Φ o := fun p hp hv => h ⟨p, by simp [aft, hp, hv]⟩
   constructor
   · rintro rfl
     refine ⟨hm.2, Or.inr ⟨Finset.min'_le _ _ hocc, hno, fun p hp hv => ?_⟩⟩
     have := Finset.min'_le (occ Φ (var Φ o)) p (by simp [occ, hv])
     exact absurd (lt_of_lt_of_le hp this) (lt_irrefl _)
   · rintro ⟨hv, ⟨hos, -⟩ | ⟨-, -, hbef⟩⟩
     · exact absurd hv (hno s hos)
     · apply le_antisymm
       · exact Finset.min'_le _ _ (by simp [occ, hv])
       · by_contra hlt
         push Not at hlt
         exact hbef _ hlt hm.2
theorem nb3 (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
   (!(decide a && decide b && decide c)) = true ↔ ¬ (a ∧ b ∧ c) := by
 by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]
theorem qmj (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
   (!((decide a || decide b) && decide c)) = true ↔ ¬ ((a ∨ b) ∧ c) := by
 by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]
theorem qm8 (F : q7) : nO F = nc (toM (qu F)) * 3 := by
 rw [qg7]; unfold nO; simp only [qu]; ring
theorem qdu (F : q7) (o s : ℕ) (ho : o < nc (toM (qu F)) * 3)
   (hs : s < nc (toM (qu F)) * 3) :
   qcg F o s = true ↔ (succ (toM (qu F)) ⟨o, ho⟩).val = s := by
 have hv : ∀ p (hp : p < nc (toM (qu F)) * 3), (var (toM (qu F)) ⟨p, hp⟩).val = q87 F p := qkf F
 have key : (succ (toM (qu F)) ⟨o, ho⟩).val = s ↔ succ (toM (qu F)) ⟨o, ho⟩ = ⟨s, hs⟩ := by
   rw [Fin.ext_iff]
 rw [key, qi9]
 simp only [qcg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
   nb3, qmj, qm8]
 have hvv : ∀ (p : Fin (nc (toM (qu F)) * 3)), (var (toM (qu F)) p = var (toM (qu F)) ⟨o, ho⟩ ↔
     q87 F p.val = q87 F o) := by
   intro p
   rw [Fin.ext_iff, hv p.val p.isLt, hv o ho]
 rw [hvv ⟨s, hs⟩]
 simp only [Fin.mk_lt_mk, Fin.mk_le_mk]
 constructor
 · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
   · refine ⟨h1, Or.inl ⟨h2, fun p hp1 hp2 hp3 => ?_⟩⟩
     exact h3 p.val p.isLt ⟨hp1, hp2, (hvv p).mp hp3⟩
   · refine ⟨h1, Or.inr ⟨h2, fun p hp1 hp3 => ?_, fun p hp1 hp3 => ?_⟩⟩
     · exact h3 p.val p.isLt ⟨Or.inl hp1, (hvv p).mp hp3⟩
     · exact h3 p.val p.isLt ⟨Or.inr hp1, (hvv p).mp hp3⟩
 · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3, h4⟩⟩
   · refine ⟨h1, Or.inl ⟨h2, fun p hp ⟨hp1, hp2, hp3⟩ => ?_⟩⟩
     exact h3 ⟨p, hp⟩ hp1 hp2 ((hvv ⟨p, hp⟩).mpr hp3)
   · refine ⟨h1, Or.inr ⟨h2, fun p hp ⟨hp1, hp3⟩ => ?_⟩⟩
     rcases hp1 with hp1 | hp1
     · exact h3 ⟨p, hp⟩ hp1 ((hvv ⟨p, hp⟩).mpr hp3)
     · exact h4 ⟨p, hp⟩ hp1 ((hvv ⟨p, hp⟩).mpr hp3)
end G43
namespace G43
open OMA.S_mo_43679 Computability Turing
theorem qf7 (k i i' : ℕ) (hi : i < 176) (hi' : i' < 176) :
   (tab k).getD (176 * i + i') false = decide (tn i k = i') := by
 unfold tab
 rw [List.getD_eq_getElem _ _ (by simp; omega)]
 have h1 : (176 * i + i') / 176 = i := by omega
 have h2 : (176 * i + i') % 176 = i' := by omega
 simp [h1, h2]
theorem qku (i : ℕ) : (dng i = true ∧ i < 16) ↔ bvq i = true := by
 simp only [dng, bvq, U, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
theorem qkq (i : ℕ) : (dng i = true ∧ ¬ i < 16) ↔ ulq i = true := by
 simp only [dng, ulq, U, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
theorem qbn {i : ℕ} (h : bvq i = true) : (i - 8) / 3 < 3 ∧ i = 8 + 3 * ((i - 8) / 3) := by
 simp only [bvq, Bool.or_eq_true, decide_eq_true_eq] at h; omega
theorem qbr {i : ℕ} (h : ulq i = true) : (i - 40) / 48 < 3 ∧ i = 40 + 48 * ((i - 40) / 48) := by
 simp only [ulq, Bool.or_eq_true, decide_eq_true_eq] at h; omega
theorem arB (b P : ℕ) : b = 40 + 48 * (P % 3) + 176 * (P / 3) ↔
   (ulq (b % 176) = true ∧ P = 3 * (b / 176) + (b % 176 - 40) / 48) := by
 have hP := Nat.div_add_mod P 3
 have hr := Nat.mod_lt P (show 3 > 0 by norm_num)
 have hb := Nat.div_add_mod b 176
 have hu := Nat.mod_lt b (show 176 > 0 by norm_num)
 generalize P % 3 = r at *
 generalize P / 3 = q at *
 generalize b % 176 = u at *
 generalize b / 176 = v at *
 subst hP hb
 simp only [ulq, Bool.or_eq_true, decide_eq_true_eq]
 constructor
 · intro h
   have hv : v = q := by omega
   have hu' : u = 40 + 48 * r := by omega
   subst hv hu'
   interval_cases r <;> simp
 · rintro ⟨(h1 | h1) | h1, h2⟩ <;> subst h1 <;> omega
theorem arU (b S : ℕ) : b = 8 + 3 * (S % 3) + 176 * (S / 3) ↔
   (bvq (b % 176) = true ∧ S = 3 * (b / 176) + (b % 176 - 8) / 3) := by
 have hP := Nat.div_add_mod S 3
 have hr := Nat.mod_lt S (show 3 > 0 by norm_num)
 have hb := Nat.div_add_mod b 176
 have hu := Nat.mod_lt b (show 176 > 0 by norm_num)
 generalize S % 3 = r at *
 generalize S / 3 = q at *
 generalize b % 176 = u at *
 generalize b / 176 = v at *
 subst hP hb
 simp only [bvq, Bool.or_eq_true, decide_eq_true_eq]
 constructor
 · intro h
   have hv : v = q := by omega
   have hu' : u = 8 + 3 * r := by omega
   subst hv hu'
   interval_cases r <;> simp
 · rintro ⟨(h1 | h1) | h1, h2⟩ <;> subst h1 <;> omega
theorem arL (b J t0 t1 t2 : ℕ) :
   ((t0 < 176 ∧ b = t0 + 176 * J) ∨ (t1 < 176 ∧ b = t1 + 176 * J) ∨ (t2 < 176 ∧ b = t2 + 176 * J)) ↔
     (J = b / 176 ∧ ((t0 = b % 176 ∨ t1 = b % 176) ∨ t2 = b % 176)) := by
 have hb := Nat.div_add_mod b 176
 have hu := Nat.mod_lt b (show 176 > 0 by norm_num)
 generalize b % 176 = u at *
 generalize b / 176 = v at *
 subst hb
 constructor
 · rintro (⟨h2, h⟩ | ⟨h2, h⟩ | ⟨h2, h⟩)
   · exact ⟨by omega, Or.inl (Or.inl (by omega))⟩
   · exact ⟨by omega, Or.inl (Or.inr (by omega))⟩
   · exact ⟨by omega, Or.inr (by omega)⟩
 · rintro ⟨hJ, (h | h) | h⟩
   · left; exact ⟨by omega, by omega⟩
   · right; left; exact ⟨by omega, by omega⟩
   · right; right; exact ⟨by omega, by omega⟩
theorem lt3 (v w N : ℕ) (h1 : v < N) (h2 : w < 3) : 3 * v + w < N * 3 := by omega
theorem qcm {b N : ℕ} (h : b < N * 176) : b / 176 < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
theorem ex3 (P : Fin 3 → Prop) : (∃ k, P k) ↔ P 0 ∨ P 1 ∨ P 2 := by
 constructor
 · rintro ⟨k, hk⟩
   fin_cases k
   · exact Or.inl hk
   · exact Or.inr (Or.inl hk)
   · exact Or.inr (Or.inr hk)
 · rintro (h | h | h)
   exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
theorem qhl {A T0 T1 T2 D I16 X0 X1 X2 BP BS LOC C1 C2 : Prop} (l0 : T0) (l1 : T1) (l2 : ¬T2 ↔ D)
   (hloc : ((T0 ∧ X0) ∨ (T1 ∧ X1) ∨ (T2 ∧ X2)) ↔ LOC) (hB : (D ∧ I16 ∧ BP) ↔ C2)
   (hU : (D ∧ ¬I16 ∧ BS) ↔ C1) :
   (A ∧ (((T0 ∧ X0) ∨ (¬T0 ∧ I16 ∧ BP) ∨ (¬T0 ∧ ¬I16 ∧ BS)) ∨
         ((T1 ∧ X1) ∨ (¬T1 ∧ I16 ∧ BP) ∨ (¬T1 ∧ ¬I16 ∧ BS)) ∨
         ((T2 ∧ X2) ∨ (¬T2 ∧ I16 ∧ BP) ∨ (¬T2 ∧ ¬I16 ∧ BS)))) ↔ (A ∧ ((LOC ∨ C1) ∨ C2)) := by
 constructor
 · rintro ⟨hA, (h | ⟨h0, -⟩ | ⟨h0, -⟩) | (h | ⟨h1', -⟩ | ⟨h1', -⟩) | (h | h | h)⟩
   · exact ⟨hA, Or.inl (Or.inl (hloc.mp (Or.inl h)))⟩
   · exact absurd l0 h0
   · exact absurd l0 h0
   · exact ⟨hA, Or.inl (Or.inl (hloc.mp (Or.inr (Or.inl h))))⟩
   · exact absurd l1 h1'
   · exact absurd l1 h1'
   · exact ⟨hA, Or.inl (Or.inl (hloc.mp (Or.inr (Or.inr h))))⟩
   · exact ⟨hA, Or.inr (hB.mp ⟨l2.mp h.1, h.2⟩)⟩
   · exact ⟨hA, Or.inl (Or.inr (hU.mp ⟨l2.mp h.1, h.2⟩))⟩
 · rintro ⟨hA, (h | h) | h⟩
   · refine ⟨hA, ?_⟩
     rcases hloc.mpr h with h | h | h
     · exact Or.inl (Or.inl h)
     · exact Or.inr (Or.inl (Or.inl h))
     · exact Or.inr (Or.inr (Or.inl h))
   · obtain ⟨hd, h'⟩ := hU.mpr h
     exact ⟨hA, Or.inr (Or.inr (Or.inr (Or.inr ⟨l2.mpr hd, h'⟩)))⟩
   · obtain ⟨hd, h'⟩ := hB.mpr h
     exact ⟨hA, Or.inr (Or.inr (Or.inr (Or.inl ⟨l2.mpr hd, h'⟩)))⟩
theorem qkx (Φ : q9x) (j : Fin (nc Φ)) (i : Fin 176) (k : Fin 3) (B : Fin (nc Φ * 176)) :
   eqv Φ (gnb Φ (j, i) k) = B ↔
     (tn i.val k.val < 176 ∧ B.val = tn i.val k.val + 176 * j.val) ∨
     (¬ tn i.val k.val < 176 ∧ i.val < 16 ∧
       B.val = 40 + 48 * ((pred Φ (lin Φ j (f3 ((i.val - 8) / 3)))).val % 3) +
         176 * ((pred Φ (lin Φ j (f3 ((i.val - 8) / 3)))).val / 3)) ∨
     (¬ tn i.val k.val < 176 ∧ ¬ i.val < 16 ∧
       B.val = 8 + 3 * ((succ Φ (lin Φ j (f3 ((i.val - 40) / 48)))).val % 3) +
         176 * ((succ Φ (lin Φ j (f3 ((i.val - 40) / 48)))).val / 3)) := by
 unfold gnb
 dsimp only
 rw [Fin.ext_iff]
 split_ifs with h1 h2
 · simp only [eqv, finProdFinEquiv_apply_val, h1, true_and, not_true_eq_false, false_and, or_false] <;>
     first | exact eq_comm | exact Iff.rfl
 · simp only [eqv, finProdFinEquiv_apply_val, h1, h2, unl, ULv, finProdFinEquiv_symm_apply, Fin.coe_divNat,
     Fin.coe_modNat, false_and, not_false_eq_true, true_and, not_true_eq_false, false_or, or_false] <;>
     first | exact eq_comm | exact Iff.rfl
 · simp only [eqv, finProdFinEquiv_apply_val, h1, h2, unl, Bv, finProdFinEquiv_symm_apply, Fin.coe_divNat,
     Fin.coe_modNat, false_and, not_false_eq_true, true_and, false_or] <;>
     first | exact eq_comm | exact Iff.rfl
theorem qgg (F : q7) (o : Fin (nc (toM (qu F)) * 3)) (X : ℕ)
   (hX : X < nc (toM (qu F)) * 3) :
   (pred (toM (qu F)) o).val = X ↔ qcg F X o.val = true := by
 rw [qdu F X o.val hX o.isLt]
 constructor
 · intro h
   have h1 : pred (toM (qu F)) o = ⟨X, hX⟩ := Fin.ext h
   rw [← h1, succ_pred]
 · intro h
   have h1 : succ (toM (qu F)) ⟨X, hX⟩ = o := Fin.ext h
   rw [← h1, pred_succ]
theorem qct (Φ : q9x) (j : Fin (nc Φ)) (x : ℕ) (hx : x < 3) : (lin Φ j (f3 x)).val = 3 * j.val + x := by
 simp only [lin, finProdFinEquiv_apply_val, f3, Nat.mod_eq_of_lt hx]; ring
section E
variable (F : q7)
theorem qm9 (a b : ℕ) (hb : b < nc (toM (qu F)) * 176) (hja : a / 176 < nc (toM (qu F))) :
   (bvq (a % 176) = true ∧
     b = 40 + 48 * ((pred (toM (qu F)) (lin (toM (qu F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 8) / 3)))).val % 3) +
       176 * ((pred (toM (qu F)) (lin (toM (qu F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 8) / 3)))).val / 3)) ↔
     (bvq (a % 176) && ulq (b % 176) &&
       qcg F (3 * (b / 176) + (b % 176 - 40) / 48) (3 * (a / 176) + (a % 176 - 8) / 3)) = true := by
 simp only [Bool.and_eq_true]
 generalize hPd : (pred (toM (qu F)) (lin (toM (qu F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 8) / 3)))).val = P
 rw [arB b P]
 constructor
 · rintro ⟨hbv, hul, hPe⟩
   obtain ⟨hr, -⟩ := qbn hbv
   obtain ⟨hr', -⟩ := qbr hul
   refine ⟨⟨hbv, hul⟩, ?_⟩
   have hX := lt3 _ _ _ (qcm hb) hr'
   have := (qgg F (lin (toM (qu F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 8) / 3))) _ hX).mp
     (by rw [hPd]; exact hPe)
   rwa [qct _ _ _ hr] at this
 · rintro ⟨⟨hbv, hul⟩, hs⟩
   obtain ⟨hr, -⟩ := qbn hbv
   obtain ⟨hr', -⟩ := qbr hul
   have hX := lt3 _ _ _ (qcm hb) hr'
   have := (qgg F (lin (toM (qu F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 8) / 3))) _ hX).mpr
     (by rwa [qct _ _ _ hr])
   rw [hPd] at this
   exact ⟨hbv, hul, this⟩
theorem qmc (a b : ℕ) (hb : b < nc (toM (qu F)) * 176) (hja : a / 176 < nc (toM (qu F))) :
   (ulq (a % 176) = true ∧
     b = 8 + 3 * ((succ (toM (qu F)) (lin (toM (qu F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 40) / 48)))).val % 3) +
       176 * ((succ (toM (qu F)) (lin (toM (qu F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 40) / 48)))).val / 3)) ↔
     (ulq (a % 176) && bvq (b % 176) &&
       qcg F (3 * (a / 176) + (a % 176 - 40) / 48) (3 * (b / 176) + (b % 176 - 8) / 3)) = true := by
 simp only [Bool.and_eq_true]
 constructor
 · rintro ⟨hul, hbe⟩
   obtain ⟨hr, -⟩ := qbr hul
   have hOl := lt3 _ _ _ hja hr
   have hlin : lin (toM (qu F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 40) / 48)) =
       ⟨3 * (a / 176) + (a % 176 - 40) / 48, hOl⟩ := Fin.ext (qct _ _ _ hr)
   rw [hlin] at hbe
   generalize hSd : (succ (toM (qu F)) ⟨3 * (a / 176) + (a % 176 - 40) / 48, hOl⟩).val = S at hbe
   obtain ⟨hbv, hSe⟩ := (arU b S).mp hbe
   obtain ⟨hr', -⟩ := qbn hbv
   refine ⟨⟨hul, hbv⟩, ?_⟩
   have hY := lt3 _ _ _ (qcm hb) hr'
   rw [qdu F _ _ hOl hY, hSd]
   exact hSe
 · rintro ⟨⟨hul, hbv⟩, hs⟩
   obtain ⟨hr, -⟩ := qbr hul
   obtain ⟨hr', -⟩ := qbn hbv
   have hY := lt3 _ _ _ (qcm hb) hr'
   have hOl := lt3 _ _ _ hja hr
   rw [qdu F _ _ hOl hY] at hs
   have hlin : lin (toM (qu F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 40) / 48)) =
       ⟨3 * (a / 176) + (a % 176 - 40) / 48, hOl⟩ := Fin.ext (qct _ _ _ hr)
   refine ⟨hul, ?_⟩
   rw [hlin]
   exact (arU b _).mpr ⟨hbv, hs⟩
theorem qjh (a b : ℕ) (ha : a < nc (toM (qu F)) * 176) (hb : b < nc (toM (qu F)) * 176) :
   decide ((⟨a, ha⟩, ⟨b, hb⟩) ∈ q9s (toM (qu F))) = entry F a b := by
 have hja : a / 176 < nc (toM (qu F)) := qcm ha
 have hia : a % 176 < 176 := Nat.mod_lt _ (by norm_num)
 have hib : b % 176 < 176 := Nat.mod_lt _ (by norm_num)
 have hsymm : (eqv (toM (qu F))).symm ⟨a, ha⟩ = (⟨a / 176, hja⟩, ⟨a % 176, hia⟩) := by
   simp only [eqv, finProdFinEquiv_symm_apply, Prod.mk.injEq]
   exact ⟨Fin.ext (by simp [Fin.coe_divNat]), Fin.ext (by simp [Fin.coe_modNat])⟩
 have hmem : (⟨a, ha⟩, ⟨b, hb⟩) ∈ q9s (toM (qu F)) ↔
     (a < b ∧ ∃ k, eqv (toM (qu F)) (gnb (toM (qu F)) (⟨a / 176, hja⟩, ⟨a % 176, hia⟩) k) = ⟨b, hb⟩) := by
   unfold q9s PG.edges
   rw [Finset.mem_filter]
   simp only [Finset.mem_univ, true_and, hsymm, Fin.mk_lt_mk] <;> rfl
 have t0 := qay hia (show 0 < 3 by norm_num)
 have t1 := qay hia (show 1 < 3 by norm_num)
 have t2 := qay hia (show 2 < 3 by norm_num)
 have r0 := qai hia (show 0 < 3 by norm_num)
 have r1 := qai hia (show 1 < 3 by norm_num)
 have r2 := qai hia (show 2 < 3 by norm_num)
 have l0 : tn (a % 176) 0 < 176 := by
   rcases Nat.lt_or_ge (tn (a % 176) 0) 176 with h | h
   · exact h
   · exact absurd (t0.mp (by omega)).2 (by norm_num)
 have l1 : tn (a % 176) 1 < 176 := by
   rcases Nat.lt_or_ge (tn (a % 176) 1) 176 with h | h
   · exact h
   · exact absurd (t1.mp (by omega)).2 (by norm_num)
 have l2 : ¬ tn (a % 176) 2 < 176 ↔ dng (a % 176) = true := by
   constructor
   · intro h; exact (t2.mp (by omega)).1
   · intro h; have := t2.mpr ⟨h, rfl⟩; omega
 have hloc := arL b (a / 176) (tn (a % 176) 0) (tn (a % 176) 1) (tn (a % 176) 2)
 have hB := qm9 F a b hb hja
 have hU := qmc F a b hb hja
 rw [← qku, and_assoc] at hB
 rw [← qkq, and_assoc] at hU
 simp only [Bool.and_eq_true] at hB hU
 rw [Bool.eq_iff_iff, decide_eq_true_eq, hmem, ex3]
 simp only [qkx, Fin.val_zero, Fin.val_one, Fin.val_two]
 simp only [entry, qf7 0 _ _ hia hib, qf7 1 _ _ hia hib, qf7 2 _ _ hia hib, Bool.and_eq_true,
   Bool.or_eq_true, decide_eq_true_eq]
 exact qhl l0 l1 l2 hloc hB hU
end E
theorem qen {α : Type} (N : ℕ) (f : Fin N → α) (f' : ℕ → α) (hf : ∀ i : Fin N, f i = f' i.val) :
   List.ofFn f = (List.range N).map f' :=
 List.ext_getElem (by simp) (fun k h1 h2 => by simp [hf])
theorem qbt {α : Type} (N : ℕ) (h : ℕ → ℕ → α) : ∀ a : ℕ,
   (List.range (a * N)).map (fun k => h (k / N) (k % N)) =
     ((List.range a).map (fun i => (List.range N).map (fun j => h i j))).flatten
 | 0 => by simp
 | a + 1 => by
   rw [Nat.succ_mul, List.range_add, List.map_append, qbt N h a, List.range_succ, List.map_append,
     List.flatten_append, List.map_map]
   simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
   congr 1
   apply List.map_congr_left
   intro j hj
   simp only [List.mem_range] at hj
   simp only [Function.comp_apply]
   have h1 : (a * N + j) / N = a := by
     rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
   have h2 : (a * N + j) % N = j := by
     rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
   rw [h1, h2]
theorem qfz (N : ℕ) (g : Fin N → Fin N → Bool) (h : ℕ → ℕ → Bool) (hgh : ∀ i j, g i j = h i.val j.val) :
   (List.ofFn fun i => List.ofFn fun j => g i j).flatten = (List.range (N * N)).map (fun k => h (k / N) (k % N)) := by
 rw [qbt N h N]
 congr 1
 exact qen N _ _ (fun i => qen N _ _ (fun j => hgh i j))
theorem qm2 (F : q7) : NN F = nc (toM (qu F)) * 176 := by
 rw [qg7]; unfold NN; simp only [qu]; ring
theorem qli (F : q7) :
   encode (nc (toM (qu F)) * 176) (q9s (toM (qu F))) (2 * (nc (toM (qu F)) * 176)) = qhr F := by
 unfold qhr
 rw [qm2]
 unfold encode
 congr 2
 exact qfz _ _ _ (fun i j => qjh F i.val j.val i.isLt j.isLt)
end G43
namespace G43
open OMA.S_mo_43679 Computability Turing
theorem qid : q1 (q6 (id : Bits → Bits) (id : Bits → Bits))
   (fun p : Bits × Bits => frame p.1 ++ p.2) id := by
 have h1 : q1 (q6 (id : Bits → Bits) (id : Bits → Bits)) (id : Bits → Bits)
     Prod.fst := q2w
 have h2 : q1 (q6 (id : Bits → Bits) (id : Bits → Bits)) (id : Bits → Bits)
     Prod.snd := q4m
 have hf := qdh (qdh (qdh (qhg (qbp h1) true) (qr [false])) h1) h2
 exact hf.qck fun p => rfl
theorem qhq {L : Set Bits} (h : inNP L) : Computability.InNP (id : Bits → Bits) L := by
 obtain ⟨verify, c, k, hV, hiff⟩ := h
 refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ k, verify, ?_, fun x => ?_⟩
 · have hV' : q1 (fun p : Bits × Bits => frame p.1 ++ p.2) encodeBool verify := hV
   exact (qid.comp hV').of_eq fun p => rfl
 · rw [hiff x]
   simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
     Polynomial.eval_one]
theorem qkp : q1l qi (id : Bits → Bits) q88 yesInstances :=
 ⟨qhr, qml, fun F => by rw [q77, qjb, ← qli, qgv]⟩
theorem qmp : ∀ L : Set Bits, inNP L → ∃ f : Bits → Bits,
   poly id id f ∧ ∀ x, x ∈ L ↔ f x ∈ yesInstances := by
 intro L hL
 obtain ⟨f, hf, hfL⟩ := (q6d (qhq hL)).trans qkp
 exact ⟨f, hf, hfL⟩
end G43
namespace G43
def vm (S : List Bool) : ℕ :=
 ((List.range S.length).filter (fun i => (List.range (i + 1)).all (fun j => S.getD j false))).length
def vX (S : List Bool) (p : ℕ) : Bool := S.getD (vm S + 1 + p) false
def vW (S : List Bool) (q : ℕ) : Bool := S.getD (2 * vm S + 1 + q) false
def va (n : ℕ) : ℕ := n.bits.length
def vo (n : ℕ) : ℕ := 2 * va n + 1
def vT (n : ℕ) : ℕ := vo n + n * n
def vM (S : List Bool) (n i j : ℕ) : Bool := vX S (vo n + i * n + j)
def q86 (S : List Bool) (n : ℕ) : Bool :=
 (List.range (va n)).all (fun i => vX S i) && !(vX S (va n)) &&
 (List.range (va n)).all (fun i => vX S (va n + 1 + i) == n.bits.getD i false) && decide (vT n ≤ vm S)
def qcq (S : List Bool) (n : ℕ) : Bool := decide (vm S = vT n) || vX S (vm S - 1)
def qfx (S : List Bool) (n v : ℕ) : ℕ :=
 ((List.range (n * n)).filter (fun k => vM S n (k / n) (k % n) && (decide (k / n = v) || decide (k % n = v)))).length
def qek (S : List Bool) (n : ℕ) : Bool :=
 (List.range n).all (fun i => (List.range n).all (fun j => !(vM S n i j) || decide (i < j))) &&
 (List.range n).all (fun v => decide (qfx S n v = 3))
def qa5 (S : List Bool) (n k : ℕ) : ℕ :=
 ((List.range (n * n)).filter (fun b => vW S (k * (n * n) + b))).length
def qg9 (S : List Bool) (n l : ℕ) : ℕ :=
 ((List.range (n * n)).filter (fun k => vM S n (k / n) (k % n) && decide (qa5 S n k = l))).length
def qep (S : List Bool) (n : ℕ) : Bool :=
 (List.range (n * n + 1)).all (fun l => decide (qg9 S n l = 0) || decide (qg9 S n l = 3))
def qht (S : List Bool) (n l v : ℕ) : Bool :=
 (List.range (n * n)).any (fun k => vM S n (k / n) (k % n) && decide (qa5 S n k = l) &&
   (decide (k / n = v) || decide (k % n = v)))
def qf3 (S : List Bool) (n : ℕ) : ℕ :=
 ((List.range ((n * n + 1) * n)).filter (fun q => qht S n (q / n) (q % n))).length
def qcs (S : List Bool) (n : ℕ) : List Bool := (List.range (vm S - vT n)).map (fun i => vX S (vT n + i))
def qei (S : List Bool) (n : ℕ) : Bool := !((List.range (qf3 S n)).any (fun t => leq t.bits (qcs S n)))
def chk (S : List Bool) (n : ℕ) : Bool := q86 S n && qcq S n && qek S n && qep S n && qei S n
def vfy (S : List Bool) : Bool := (List.range (vm S + 1)).any (fun n => chk S n)
end G43
namespace G43
open Computability Turing
section L
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {S : α → List Bool} {n : α → ℕ}
abbrev E1 (ea : α → List αΓ) := q6 ea q3
theorem cvm (hS : q1 ea id S) : q1 ea q3 (fun x => vm (S x)) := by
 have hS1 : q1 (E1 ea) id (fun p : α × ℕ => S p.1) := q2w.comp hS
 have hS2 : q1 (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := q2w.comp hS1
 have hin := (q3r (q4m (ea := ea)) (qr 1)).forall_lt (qaf hS2 q4m)
 exact ((qbp hS).q6k hin).of_eq fun _ => rfl
theorem cvX (hS : q1 ea id S) {p : α → ℕ} (hp : q1 ea q3 p) :
   q1 ea encodeBool (fun x => vX (S x) (p x)) :=
 (qaf hS (q3r (q3r (cvm hS) (qr 1)) hp)).of_eq fun _ => rfl
theorem cvW (hS : q1 ea id S) {q : α → ℕ} (hq : q1 ea q3 q) :
   q1 ea encodeBool (fun x => vW (S x) (q x)) :=
 (qaf hS (q3r (q3r (q4l (qr 2) (cvm hS)) (qr 1)) hq)).of_eq fun _ => rfl
theorem cva (hn : q1 ea q3 n) : q1 ea q3 (fun x => va (n x)) :=
 (qbp (qec hn)).of_eq fun _ => rfl
theorem cvo (hn : q1 ea q3 n) : q1 ea q3 (fun x => vo (n x)) :=
 (q3r (q4l (qr 2) (cva hn)) (qr 1)).of_eq fun _ => rfl
theorem cvT (hn : q1 ea q3 n) : q1 ea q3 (fun x => vT (n x)) :=
 (q3r (cvo hn) (q4l hn hn)).of_eq fun _ => rfl
theorem cvM (hS : q1 ea id S) (hn : q1 ea q3 n) {i j : α → ℕ}
   (hi : q1 ea q3 i) (hj : q1 ea q3 j) :
   q1 ea encodeBool (fun x => vM (S x) (n x) (i x) (j x)) :=
 (cvX hS (q3r (q3r (cvo hn) (q4l hi hn)) hj)).of_eq fun _ => rfl
section Lift
variable (hS : q1 ea id S) (hn : q1 ea q3 n)
include hS hn
theorem qmh : q1 ea encodeBool (fun x => q86 (S x) (n x)) := by
 have hS1 : q1 (E1 ea) id (fun p : α × ℕ => S p.1) := q2w.comp hS
 have hn1 : q1 (E1 ea) q3 (fun p : α × ℕ => n p.1) := q2w.comp hn
 have h1 := (cva hn).forall_lt (cvX hS1 q4m)
 have h2 := (cvX hS (cva hn)).not
 have h3 := (cva hn).forall_lt ((cvX hS1 (q3r (q3r (cva hn1) (qr 1)) q4m)).qg5
   (qaf (qec hn1) q4m))
 have h4 := qle (cvT hn) (cvm hS)
 exact (((h1.and h2).and h3).and h4).of_eq fun _ => rfl
theorem qm1 : q1 ea encodeBool (fun x => qcq (S x) (n x)) :=
 ((qeq (cvm hS) (cvT hn)).or (cvX hS (qdg (cvm hS) (qr 1)))).of_eq fun _ => rfl
theorem qm0 {v : α → ℕ} (hv : q1 ea q3 v) :
   q1 ea q3 (fun x => qfx (S x) (n x) (v x)) := by
 have hS1 : q1 (E1 ea) id (fun p : α × ℕ => S p.1) := q2w.comp hS
 have hn1 : q1 (E1 ea) q3 (fun p : α × ℕ => n p.1) := q2w.comp hn
 have hv1 : q1 (E1 ea) q3 (fun p : α × ℕ => v p.1) := q2w.comp hv
 have hk : q1 (E1 ea) q3 (fun p : α × ℕ => p.2) := q4m
 have hP := (cvM hS1 hn1 (q7l hk hn1) (qa2 hk hn1)).and ((qeq (q7l hk hn1) hv1).or (qeq (qa2 hk hn1) hv1))
 exact ((q4l hn hn).q6k hP).of_eq fun _ => rfl
theorem qmw : q1 ea encodeBool (fun x => qek (S x) (n x)) := by
 have hS1 : q1 (E1 ea) id (fun p : α × ℕ => S p.1) := q2w.comp hS
 have hn1 : q1 (E1 ea) q3 (fun p : α × ℕ => n p.1) := q2w.comp hn
 have hS2 : q1 (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := q2w.comp hS1
 have hn2 : q1 (E1 (E1 ea)) q3 (fun p : (α × ℕ) × ℕ => n p.1.1) := q2w.comp hn1
 have hi2 : q1 (E1 (E1 ea)) q3 (fun p : (α × ℕ) × ℕ => p.1.2) := q2w.comp q4m
 have hj2 : q1 (E1 (E1 ea)) q3 (fun p : (α × ℕ) × ℕ => p.2) := q4m
 have inner := hn1.forall_lt ((cvM hS2 hn2 hi2 hj2).not.or (qlt hi2 hj2))
 have h1 := hn.forall_lt inner
 have h2 := hn.forall_lt (qeq (qm0 hS1 hn1 q4m) (qr 3))
 exact (h1.and h2).of_eq fun _ => rfl
theorem qjt {k : α → ℕ} (hk : q1 ea q3 k) :
   q1 ea q3 (fun x => qa5 (S x) (n x) (k x)) := by
 have hS1 : q1 (E1 ea) id (fun p : α × ℕ => S p.1) := q2w.comp hS
 have hn1 : q1 (E1 ea) q3 (fun p : α × ℕ => n p.1) := q2w.comp hn
 have hk1 : q1 (E1 ea) q3 (fun p : α × ℕ => k p.1) := q2w.comp hk
 exact ((q4l hn hn).q6k (cvW hS1 (q3r (q4l hk1 (q4l hn1 hn1)) q4m))).of_eq fun _ => rfl
theorem qju {l : α → ℕ} (hl : q1 ea q3 l) :
   q1 ea q3 (fun x => qg9 (S x) (n x) (l x)) := by
 have hS1 : q1 (E1 ea) id (fun p : α × ℕ => S p.1) := q2w.comp hS
 have hn1 : q1 (E1 ea) q3 (fun p : α × ℕ => n p.1) := q2w.comp hn
 have hl1 : q1 (E1 ea) q3 (fun p : α × ℕ => l p.1) := q2w.comp hl
 have hk : q1 (E1 ea) q3 (fun p : α × ℕ => p.2) := q4m
 have hP := (cvM hS1 hn1 (q7l hk hn1) (qa2 hk hn1)).and (qeq (qjt hS1 hn1 hk) hl1)
 exact ((q4l hn hn).q6k hP).of_eq fun _ => rfl
theorem qmr : q1 ea encodeBool (fun x => qep (S x) (n x)) := by
 have hS1 : q1 (E1 ea) id (fun p : α × ℕ => S p.1) := q2w.comp hS
 have hn1 : q1 (E1 ea) q3 (fun p : α × ℕ => n p.1) := q2w.comp hn
 exact ((q3r (q4l hn hn) (qr 1)).forall_lt ((qeq (qju hS1 hn1 q4m) (qr 0)).or
   (qeq (qju hS1 hn1 q4m) (qr 3)))).of_eq fun _ => rfl
theorem qls {l v : α → ℕ} (hl : q1 ea q3 l) (hv : q1 ea q3 v) :
   q1 ea encodeBool (fun x => qht (S x) (n x) (l x) (v x)) := by
 have hS1 : q1 (E1 ea) id (fun p : α × ℕ => S p.1) := q2w.comp hS
 have hn1 : q1 (E1 ea) q3 (fun p : α × ℕ => n p.1) := q2w.comp hn
 have hl1 : q1 (E1 ea) q3 (fun p : α × ℕ => l p.1) := q2w.comp hl
 have hv1 : q1 (E1 ea) q3 (fun p : α × ℕ => v p.1) := q2w.comp hv
 have hk : q1 (E1 ea) q3 (fun p : α × ℕ => p.2) := q4m
 have hP := ((cvM hS1 hn1 (q7l hk hn1) (qa2 hk hn1)).and (qeq (qjt hS1 hn1 hk) hl1)).and
   ((qeq (q7l hk hn1) hv1).or (qeq (qa2 hk hn1) hv1))
 exact ((q4l hn hn).exists_lt hP).of_eq fun _ => rfl
theorem qlx : q1 ea q3 (fun x => qf3 (S x) (n x)) := by
 have hS1 : q1 (E1 ea) id (fun p : α × ℕ => S p.1) := q2w.comp hS
 have hn1 : q1 (E1 ea) q3 (fun p : α × ℕ => n p.1) := q2w.comp hn
 have hq : q1 (E1 ea) q3 (fun p : α × ℕ => p.2) := q4m
 exact ((q4l (q3r (q4l hn hn) (qr 1)) hn).q6k
   (qls hS1 hn1 (q7l hq hn1) (qa2 hq hn1))).of_eq fun _ => rfl
theorem qlh : q1 ea id (fun x => qcs (S x) (n x)) := by
 have hS1 : q1 (E1 ea) id (fun p : α × ℕ => S p.1) := q2w.comp hS
 have hn1 : q1 (E1 ea) q3 (fun p : α × ℕ => n p.1) := q2w.comp hn
 exact ((qdg (cvm hS) (cvT hn)).q8y (cvX hS1 (q3r (cvT hn1) q4m))).of_eq fun _ => rfl
theorem qmu : q1 ea encodeBool (fun x => qei (S x) (n x)) := by
 have hS1 : q1 (E1 ea) id (fun p : α × ℕ => S p.1) := q2w.comp hS
 have hn1 : q1 (E1 ea) q3 (fun p : α × ℕ => n p.1) := q2w.comp hn
 exact ((qlx hS hn).exists_lt (qmg (qec q4m) (qlh hS1 hn1))).not.of_eq fun _ => rfl
theorem qmx : q1 ea encodeBool (fun x => chk (S x) (n x)) :=
 ((((qmh hS hn).and (qm1 hS hn)).and (qmw hS hn)).and (qmr hS hn)).and (qmu hS hn) |>.of_eq fun _ => rfl
end Lift
end L
theorem qmk : q1 (id : List Bool → List Bool) encodeBool vfy := by
 have hS : q1 (id : List Bool → List Bool) id (fun S : List Bool => S) :=
   q1f _
 have hS1 : q1 (E1 (id : List Bool → List Bool)) id (fun p : List Bool × ℕ => p.1) := q2w
 exact ((q3r (cvm hS) (qr 1)).exists_lt (qmx hS1 q4m)).of_eq fun _ => rfl
end G43
namespace G43
open OMA.S_mo_43679
theorem qi6 (N : ℕ) (Q : ℕ → Bool) :
   ((List.range N).filter Q).length = ((Finset.range N).filter (fun k => Q k = true)).card := by
 simp only [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
   Multiset.coe_card, Bool.decide_eq_true]
theorem qgx (N : ℕ) (Q : ℕ → Bool) :
   ((List.range N).filter Q).length = (Finset.univ.filter (fun k : Fin N => Q k.val = true)).card := by
 rw [qi6]
 apply Finset.card_bij' (fun k hk => (⟨k, by simp at hk; exact hk.1⟩ : Fin N)) (fun v _ => v.val)
 case hi =>
   intro a ha
   have h2 := (Finset.mem_filter.mp ha).2
   simp [h2]
 case hj =>
   intro v hv
   have h2 := (Finset.mem_filter.mp hv).2
   simp [h2]
 case left_inv => intro a ha; rfl
 case right_inv => intro v hv; rfl
theorem qdl (n : ℕ) (Q : ℕ → Bool) :
   ((List.range (n * n)).filter Q).length =
     (Finset.univ.filter (fun e : Fin n × Fin n => Q (e.1.val * n + e.2.val) = true)).card := by
 rw [qgx]
 apply Finset.card_equiv finProdFinEquiv.symm
 intro k
 simp only [Finset.mem_filter, Finset.mem_univ, true_and, finProdFinEquiv_symm_apply, Fin.coe_divNat,
   Fin.coe_modNat]
 have : (k : ℕ) / n * n + (k : ℕ) % n = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
 rw [this]
theorem qkc (L n : ℕ) (Q : ℕ → ℕ → Bool) :
   ((List.range (L * n)).filter (fun q => Q (q / n) (q % n))).length =
     ∑ l ∈ Finset.range L, ((List.range n).filter (Q l)).length := by
 induction L with
 | zero => simp
 | succ L ih =>
   rw [Nat.succ_mul, List.range_add, List.filter_append, List.length_append, ih, Finset.sum_range_succ,
     List.filter_map, List.length_map]
   congr 2
   apply List.filter_congr
   intro j hj
   simp only [List.mem_range] at hj
   simp only [Function.comp_apply]
   have h1 : (L * n + j) / n = L := by
     rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
   have h2 : (L * n + j) % n = j := by
     rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
   rw [h1, h2]
theorem dm {n i j : ℕ} (hj : j < n) : (i * n + j) / n = i ∧ (i * n + j) % n = j := by
 refine ⟨?_, ?_⟩
 · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
 · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
theorem q2j {l₁ l₂ : List Bool} {i : ℕ} (h : i < l₁.length) :
   (l₁ ++ l₂).getD i false = l₁.getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
theorem q4f {l₁ l₂ : List Bool} {i : ℕ} (h : l₁.length ≤ i) :
   (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by
 rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]
section Fr
variable (x w : List Bool)
theorem qlc : (frame x ++ w).length = 2 * x.length + 1 + w.length := by
 simp only [frame, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
 omega
theorem qkt {i : ℕ} (h : i < x.length) : (frame x ++ w).getD i false = true := by
 simp only [frame]
 rw [q2j (by simp; omega), q2j (by simp; omega), q2j (by simp; omega)]
 rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt h]
 rfl
theorem qkb : (frame x ++ w).getD x.length false = false := by
 simp only [frame]
 rw [q2j (by simp), q2j (by simp), q4f (by simp)]
 simp
theorem qmi {j : ℕ} (h : j < x.length) : (frame x ++ w).getD (x.length + 1 + j) false = x.getD j false := by
 simp only [frame]
 rw [q2j (by simp; omega), q4f (by simp)]
 simp
theorem qms (q : ℕ) : (frame x ++ w).getD (2 * x.length + 1 + q) false = w.getD q false := by
 simp only [frame]
 rw [q4f (by simp; omega)]
 simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
 congr 1
 omega
theorem q6j : vm (frame x ++ w) = x.length := by
 unfold vm
 have hp : ∀ i ∈ List.range (frame x ++ w).length,
     ((List.range (i + 1)).all (fun j => (frame x ++ w).getD j false)) = decide (i < x.length) := by
   intro i _
   by_cases hi : i < x.length
   · simp only [hi, decide_true, List.all_eq_true, List.mem_range]
     intro j hj
     exact qkt x w (by omega)
   · simp only [hi, decide_false]
     rw [Bool.eq_false_iff]
     intro hall
     simp only [List.all_eq_true, List.mem_range] at hall
     have := hall x.length (by omega)
     rw [qkb] at this
     exact Bool.false_ne_true this
 rw [List.filter_congr hp]
 exact q9n (by rw [qlc]; omega)
theorem q8f {p : ℕ} (h : p < x.length) : vX (frame x ++ w) p = x.getD p false := by
 unfold vX; rw [q6j]; exact qmi x w h
theorem qj4 (q : ℕ) : vW (frame x ++ w) q = w.getD q false := by
 unfold vW; rw [q6j]; exact qms x w q
end Fr
theorem qdd : ∀ L : List Bool, (∀ h : L ≠ [], L.getLast h = true) → ∃ t : ℕ, t.bits = L
 | [], _ => ⟨0, by simp⟩
 | b :: L, h => by
   by_cases hL : L = []
   · subst hL
     have hb : b = true := by simpa using h (by simp)
     subst hb
     exact ⟨1, by decide⟩
   · obtain ⟨t, ht⟩ := qdd L (fun h' => by
       have := h (by simp)
       rwa [List.getLast_cons hL] at this)
     have ht0 : t ≠ 0 := by
       rintro rfl
       exact hL (by simpa using ht.symm)
     exact ⟨Nat.bit b t, by rw [Nat.bits_append_bit t b (fun h0 => absurd h0 ht0), ht]⟩
end G43
namespace G43
open OMA.S_mo_43679
theorem qad (L : List Bool) (i : ℕ) : (frame L).getD i false =
   if i < L.length then true else if i = L.length then false else L.getD (i - L.length - 1) false := by
 unfold frame
 by_cases h1 : i < L.length
 · rw [if_pos h1, q2j (by simp; omega), q2j (by simp; omega),
     List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt h1]
   rfl
 · rw [if_neg h1]
   by_cases h2 : i = L.length
   · subst h2; rw [if_pos rfl, q2j (by simp), q4f (by simp)]; simp
   · rw [if_neg h2, q4f (by simp; omega)]
     simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
     congr 1
section S
variable {x w : List Bool}
theorem qax {n : ℕ} (h : q86 (frame x ++ w) n = true) :
   (∀ i < va n, x.getD i false = true) ∧ x.getD (va n) false = false ∧
   (∀ i < va n, x.getD (va n + 1 + i) false = n.bits.getD i false) ∧ vT n ≤ x.length := by
 simp only [q86, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq,
   beq_iff_eq] at h
 obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
 rw [q6j] at h4
 have hT : vT n = 2 * va n + 1 + n * n := rfl
 refine ⟨fun i hi => ?_, ?_, fun i hi => ?_, h4⟩
 · rw [← q8f x w (by omega)]; exact h1 i hi
 · rw [← q8f x w (by omega)]; exact h2
 · rw [← q8f x w (by omega)]; exact h3 i hi
theorem qhm {n : ℕ} (h : q86 (frame x ++ w) n = true) : x.take (vo n) = frame n.bits := by
 obtain ⟨h1, h2, h3, h4⟩ := qax h
 have hT : vT n = 2 * va n + 1 + n * n := rfl
 have ho : vo n = 2 * va n + 1 := rfl
 have ha : va n = n.bits.length := rfl
 have hlen : (frame n.bits).length = 2 * va n + 1 := by
   simp only [frame, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
 apply List.ext_getElem
 · rw [List.length_take, hlen]; omega
 · intro i hi1 hi2
   rw [List.getElem_take, ← List.getD_eq_getElem _ false, ← List.getD_eq_getElem _ false hi2, qad]
   rw [← ha]
   by_cases hia : i < va n
   · rw [if_pos hia]; exact h1 i hia
   · rw [if_neg hia]
     by_cases hib : i = va n
     · rw [if_pos hib, hib]; exact h2
     · rw [if_neg hib]
       have := h3 (i - va n - 1) (by rw [hlen] at hi2; omega)
       rw [show va n + 1 + (i - va n - 1) = i by omega] at this
       exact this
def vE (S : List Bool) (n : ℕ) : Finset (Edge n) := Finset.univ.filter (fun e => vM S n e.1 e.2 = true)
theorem qlz {n : ℕ} (h : q86 (frame x ++ w) n = true) :
   (x.drop (vo n)).take (n * n) = (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
     decide ((i, j) ∈ vE (frame x ++ w) n)).flatten := by
 obtain ⟨-, -, -, h4⟩ := qax h
 have hT : vT n = vo n + n * n := rfl
 rw [qfz n _ (fun i j => vM (frame x ++ w) n i j) (fun i j => by simp [vE])]
 apply List.ext_getElem
 · simp only [List.length_take, List.length_drop, List.length_map, List.length_range]; omega
 · intro k hk1 hk2
   simp only [List.length_map, List.length_range] at hk2
   rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
   have hkk : k / n * n + k % n = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k n
   unfold vM
   rw [Nat.add_assoc, hkk, q8f x w (by omega), List.getD_eq_getElem _ false (by omega)]
theorem qi0 {n : ℕ} (h : q86 (frame x ++ w) n = true) (ht : qcq (frame x ++ w) n = true) :
   ∃ t : ℕ, t.bits = x.drop (vT n) := by
 obtain ⟨-, -, -, h4⟩ := qax h
 apply qdd
 intro hne
 simp only [qcq, Bool.or_eq_true, decide_eq_true_eq, q6j] at ht
 rcases ht with ht | ht
 · exact absurd (List.drop_eq_nil_of_le (by omega)) hne
 · have hT1 : 1 ≤ vT n := by unfold vT vo; omega
   rw [List.getLast_drop, List.getLast_eq_getElem]
   rw [q8f x w (by omega), List.getD_eq_getElem _ false (by omega)] at ht
   exact ht
theorem qmv {n t : ℕ} (h : q86 (frame x ++ w) n = true) (ht : t.bits = x.drop (vT n)) :
   x = encode n (vE (frame x ++ w) n) t := by
 unfold encode
 rw [← qhm h, ← qlz h, ht]
 have hT : vT n = vo n + n * n := rfl
 rw [hT, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
theorem qiy {n : ℕ} (h : qek (frame x ++ w) n = true) : cubic (vE (frame x ++ w) n) := by
 simp only [qek, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
   decide_eq_true_eq] at h
 obtain ⟨h1, h2⟩ := h
 refine ⟨fun e he => ?_, fun v => ?_⟩
 · simp only [vE, Finset.mem_filter, Finset.mem_univ, true_and] at he
   rcases h1 e.1 e.1.isLt e.2 e.2.isLt with h | h
   · rw [he] at h; exact absurd h (by decide)
   · exact h
 · rw [← h2 v v.isLt, qfx, qdl]
   congr 1
   ext e
   simp only [vE, Finset.mem_filter, Finset.mem_univ, true_and, dm e.2.isLt, Bool.and_eq_true,
     Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
def fib (S : List Bool) (n l : ℕ) : Finset (Edge n) :=
 (vE S n).filter (fun e => qa5 S n (e.1.val * n + e.2.val) = l)
theorem qca (S : List Bool) (n l : ℕ) : qg9 S n l = (fib S n l).card := by
 rw [qg9, qdl]
 congr 1
 ext e
 simp only [fib, vE, Finset.mem_filter, Finset.mem_univ, true_and, dm e.2.isLt, Bool.and_eq_true,
   decide_eq_true_eq]
theorem qjn (S : List Bool) (n l : ℕ) (v : Fin n) :
   qht S n l v.val = true ↔ v ∈ incidentVertices (fib S n l) := by
 simp only [qht, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
   incidentVertices, Finset.mem_union, Finset.mem_image]
 constructor
 · rintro ⟨k, hk, ⟨hM, hl⟩, hv⟩
   have hq : k / n < n := Nat.div_lt_of_lt_mul hk
   have hr : k % n < n := Nat.mod_lt _ (by
     rcases Nat.eq_zero_or_pos n with h0 | h0
     · subst h0; simp at hk
     · exact h0)
   have hkk : k / n * n + k % n = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k n
   have hmem : ((⟨k / n, hq⟩ : Fin n), (⟨k % n, hr⟩ : Fin n)) ∈ fib S n l := by
     simp only [fib, vE, Finset.mem_filter, Finset.mem_univ, true_and]
     exact ⟨hM, by rw [hkk]; exact hl⟩
   rcases hv with hv | hv
   · exact Or.inl ⟨_, hmem, Fin.ext hv⟩
   · exact Or.inr ⟨_, hmem, Fin.ext hv⟩
 · have key : ∀ e ∈ fib S n l, ∃ k < n * n, (vM S n (k / n) (k % n) = true ∧ qa5 S n k = l) ∧
       k / n = e.1.val ∧ k % n = e.2.val := by
     intro e he
     simp only [fib, vE, Finset.mem_filter, Finset.mem_univ, true_and] at he
     refine ⟨e.1.val * n + e.2.val, ?_, ?_, (dm e.2.isLt).1, (dm e.2.isLt).2⟩
     · have := e.1.isLt; have := e.2.isLt; nlinarith
     · rw [(dm e.2.isLt).1, (dm e.2.isLt).2]; exact he
   rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
   · obtain ⟨k, hk, h1, h2, -⟩ := key e he
     exact ⟨k, hk, h1, Or.inl h2⟩
   · obtain ⟨k, hk, h1, -, h3⟩ := key e he
     exact ⟨k, hk, h1, Or.inr h3⟩
theorem qh8 (S : List Bool) (n : ℕ) :
   qf3 S n = ∑ l ∈ Finset.range (n * n + 1), (incidentVertices (fib S n l)).card := by
 rw [qf3, qkc]
 apply Finset.sum_congr rfl
 intro l _
 rw [qgx]
 congr 1
 ext v
 simp only [Finset.mem_filter, Finset.mem_univ, true_and, qjn]
theorem qk7 (S : List Bool) (n k : ℕ) : qa5 S n k ≤ n * n := by
 unfold qa5
 exact (List.length_filter_le _ _).trans (by simp)
theorem qd7 {n : ℕ} (h : q86 (frame x ++ w) n = true) : qcs (frame x ++ w) n = x.drop (vT n) := by
 obtain ⟨-, -, -, h4⟩ := qax h
 apply List.ext_getElem
 · simp [qcs, q6j]
 · intro i h1 h2
   simp only [qcs, q6j, List.length_map, List.length_range] at h1
   simp only [qcs, List.getElem_map, List.getElem_range, List.getElem_drop]
   rw [q8f x w (by omega), List.getD_eq_getElem _ false (by omega)]
theorem qjy {n t : ℕ} (h : q86 (frame x ++ w) n = true) (ht : t.bits = x.drop (vT n))
   (hf : qep (frame x ++ w) n = true) (hth : qei (frame x ++ w) n = true) :
   admitsPartition (vE (frame x ++ w) n) t := by
 set S := frame x ++ w with hS
 simp only [qep, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hf
 have hfib : ∀ l < n * n + 1, (fib S n l).Nonempty → (fib S n l).card = 3 := by
   intro l hl hne
   rcases hf l hl with h0 | h3
   · rw [qca] at h0
     exact absurd (Finset.card_eq_zero.mp h0) hne.ne_empty
   · rwa [qca] at h3
 let I := (Finset.range (n * n + 1)).filter (fun l => (fib S n l).Nonempty)
 have hinj : Set.InjOn (fib S n) I := by
   intro l hl l' hl' heq
   simp only [I, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hl hl'
   obtain ⟨e, he⟩ := hl.2
   have he' : e ∈ fib S n l' := heq ▸ he
   simp only [fib, Finset.mem_filter] at he he'
   rw [← he.2, ← he'.2]
 refine ⟨I.image (fib S n), ?_, ?_, ?_, ?_⟩
 · intro p hp
   obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
   simp only [I, Finset.mem_filter, Finset.mem_range] at hl
   exact hfib l hl.1 hl.2
 · intro p hp q hq hpq
   obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hp
   obtain ⟨l', -, rfl⟩ := Finset.mem_image.mp hq
   have hll : l ≠ l' := fun h => hpq (h ▸ rfl)
   unfold fib
   rw [Finset.disjoint_filter]
   intro e _ h1 h2
   exact hll (h1.symm.trans h2)
 · ext e
   simp only [Finset.mem_biUnion, Finset.mem_image, id]
   constructor
   · rintro ⟨p, ⟨l, -, rfl⟩, he⟩
     exact (Finset.mem_filter.mp he).1
   · intro he
     refine ⟨fib S n (qa5 S n (e.1.val * n + e.2.val)), ⟨qa5 S n (e.1.val * n + e.2.val), ?_, rfl⟩, ?_⟩
     · simp only [I, Finset.mem_filter, Finset.mem_range]
       exact ⟨Nat.lt_succ_of_le (qk7 S n _), ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩⟩
     · exact Finset.mem_filter.mpr ⟨he, rfl⟩
 · rw [Finset.sum_image hinj]
   have hle : ∑ l ∈ I, (incidentVertices (fib S n l)).card ≤ qf3 S n := by
     rw [qh8]
     exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
   refine hle.trans ?_
   simp only [qei, Bool.not_eq_true', List.any_eq_false, List.mem_range] at hth
   by_contra hlt
   push Not at hlt
   have := hth t hlt
   rw [qd7 h, ← ht, (qgy _ _).mpr rfl] at this
   exact this rfl
theorem qi7 (h : vfy (frame x ++ w) = true) : x ∈ yesInstances := by
 simp only [vfy, List.any_eq_true, List.mem_range] at h
 obtain ⟨n, -, hc⟩ := h
 simp only [chk, Bool.and_eq_true] at hc
 obtain ⟨⟨⟨⟨hh, htl⟩, hcub⟩, hfb⟩, hth⟩ := hc
 obtain ⟨t, ht⟩ := qi0 hh htl
 exact ⟨n, vE (frame x ++ w) n, t, qmv hh ht, qiy hcub, qjy hh ht hfb hth⟩
end S
end G43
namespace G43
open OMA.S_mo_43679
theorem qaa {β γ : Type} (B : ℕ) (hB : 0 < B) (f : β → List γ) (hf : ∀ b, (f b).length = B) :
   ∀ (L : List β) (d : ℕ), (L.flatMap f)[d]? = (L[d / B]?).bind (fun b => (f b)[d % B]?)
 | [], d => by simp
 | b :: L, d => by
   rw [List.flatMap_cons]
   by_cases hd : d < B
   · rw [List.getElem?_append_left (by rw [hf]; exact hd)]
     have h1 : d / B = 0 := Nat.div_eq_of_lt hd
     have h2 : d % B = d := Nat.mod_eq_of_lt hd
     simp [h1, h2]
   · rw [List.getElem?_append_right (by rw [hf]; omega), hf, qaa B hB f hf L (d - B)]
     have h1 : d / B = (d - B) / B + 1 := by
       rw [Nat.div_eq_sub_div hB (by omega)]
     have h2 : d % B = (d - B) % B := by
       rw [Nat.mod_eq_sub_mod (by omega)]
     rw [h1, h2, List.getElem?_cons_succ]
theorem qg1 (B : ℕ) (f : ℕ → List Bool) (hf : ∀ a, (f a).length = B) {N k b : ℕ} (hk : k < N)
   (hb : b < B) : ((List.range N).flatMap f).getD (k * B + b) false = (f k).getD b false := by
 rw [List.getD_eq_getElem?_getD, qaa B (by omega) f hf, List.getD_eq_getElem?_getD,
   (dm hb).1, (dm hb).2, List.getElem?_eq_getElem (by simpa using hk), List.getElem_range]
 rfl
def wit (lab : ℕ → ℕ) (N B : ℕ) : List Bool := (List.range N).flatMap (fun k => (List.range B).map (fun b => decide (b < lab k)))
theorem qka (lab : ℕ → ℕ) (N B : ℕ) : (wit lab N B).length = N * B := by
 simp [wit, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
theorem qjc (lab : ℕ → ℕ) {N B k b : ℕ} (hk : k < N) (hb : b < B) :
   (wit lab N B).getD (k * B + b) false = decide (b < lab k) := by
 unfold wit
 rw [qg1 B _ (fun a => by simp) hk hb, List.getD_eq_getElem _ false (by simpa using hb)]
 simp
def pos {n : ℕ} (e : Edge n) : ℕ := e.1.val * n + e.2.val
theorem qkk {n : ℕ} {e e' : Edge n} (h : pos e = pos e') : e = e' := by
 unfold pos at h
 have h1 := dm (n := n) (i := e.1.val) e.2.isLt
 have h2 := dm (n := n) (i := e'.1.val) e'.2.isLt
 rw [h] at h1
 exact Prod.ext (Fin.ext (h1.1.symm.trans h2.1)) (Fin.ext (h1.2.symm.trans h2.2))
noncomputable def q9y {n : ℕ} (parts : Finset (Finset (Edge n))) (k : ℕ) : ℕ :=
 parts.toList.findIdx (fun p => decide (∃ e ∈ p, pos e = k))
section Part
variable {n : ℕ} {E : Finset (Edge n)} {parts : Finset (Finset (Edge n))}
 (hdisj : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q) (hunion : parts.biUnion id = E)
include hdisj hunion
theorem qfh {e : Edge n} (he : e ∈ E) :
   ∃ h : q9y parts (pos e) < parts.toList.length, e ∈ parts.toList[q9y parts (pos e)] := by
 have hex : ∃ p ∈ parts.toList, decide (∃ e' ∈ p, pos e' = pos e) = true := by
   rw [← hunion] at he
   obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.mp he
   exact ⟨p, Finset.mem_toList.mpr hp, by simp only [decide_eq_true_eq]; exact ⟨e, hep, rfl⟩⟩
 have hlt := List.findIdx_lt_length_of_exists hex
 refine ⟨hlt, ?_⟩
 have hsat := List.findIdx_getElem (w := hlt)
 simp only [decide_eq_true_eq] at hsat
 obtain ⟨e', he', hpos⟩ := hsat
 obtain rfl : e' = e := qkk hpos
 exact he'
theorem qg2 {e : Edge n} (he : e ∈ E) (l : ℕ) (hl : l < parts.toList.length) :
   q9y parts (pos e) = l ↔ e ∈ parts.toList[l] := by
 obtain ⟨hlt, hmem⟩ := qfh hdisj hunion he
 constructor
 · intro h
   subst h
   exact hmem
 · intro hm
   by_contra hne
   have hp1 : parts.toList[l] ∈ parts := Finset.mem_toList.mp (List.getElem_mem hl)
   have hp2 : parts.toList[q9y parts (pos e)] ∈ parts := Finset.mem_toList.mp (List.getElem_mem hlt)
   have hneq : parts.toList[l] ≠ parts.toList[q9y parts (pos e)] := by
     intro heq
     exact hne ((List.Nodup.getElem_inj_iff (Finset.nodup_toList parts)).mp heq).symm
   exact Finset.disjoint_left.mp (hdisj _ hp1 _ hp2 hneq) hm hmem
theorem qj1 {p : Finset (Edge n)} (hp : p ∈ parts) : p ⊆ E := by
 intro e he
 rw [← hunion]
 exact Finset.mem_biUnion.mpr ⟨p, hp, he⟩
theorem qke (l : ℕ) : E.filter (fun e => q9y parts (pos e) = l) = parts.toList.getD l ∅ := by
 ext e
 simp only [Finset.mem_filter]
 by_cases hl : l < parts.toList.length
 · rw [List.getD_eq_getElem _ _ hl]
   constructor
   · rintro ⟨he, h⟩
     exact (qg2 hdisj hunion he l hl).mp h
   · intro hm
     have he := qj1 hdisj hunion (Finset.mem_toList.mp (List.getElem_mem hl)) hm
     exact ⟨he, (qg2 hdisj hunion he l hl).mpr hm⟩
 · rw [List.getD_eq_default _ _ (by omega)]
   simp only [Finset.notMem_empty, iff_false, not_and]
   intro he h
   obtain ⟨hlt, -⟩ := qfh hdisj hunion he
   omega
end Part
theorem qg8 {β : Type} (g : β → ℕ) (d : β) : ∀ L : List β,
   ∑ l ∈ Finset.range L.length, g (L.getD l d) = (L.map g).sum
 | [] => by simp
 | a :: L => by
   rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← qg8 g d L]
   simp only [List.getD_cons_succ, List.getD_cons_zero]
   ring
section C
variable {n : ℕ} {E : Finset (Edge n)} {t : ℕ}
theorem qk3 : (encode n E t).length = vT n + t.bits.length := by
 simp only [encode, frame, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
   q9i (fun i j => decide ((i, j) ∈ E))]
 unfold vT vo va
 omega
theorem qew {p : ℕ} (hp : p < vo n) : (encode n E t).getD p false = (frame n.bits).getD p false := by
 unfold encode
 rw [q2j (by rw [List.length_append, q9i]; unfold vo va at hp; simp [frame]; omega),
   q2j (by unfold vo va at hp; simp [frame]; omega)]
theorem qkh {i j : ℕ} (hi : i < n) (hj : j < n) :
   (encode n E t).getD (vo n + i * n + j) false = decide ((⟨i, hi⟩, ⟨j, hj⟩) ∈ E) := by
 have hlf : (frame n.bits).length = vo n := by simp [frame, vo, va]; omega
 have hij : i * n + j < n * n := by nlinarith
 unfold encode
 rw [q2j (by rw [List.length_append, q9i]; omega), q4f (by omega), hlf,
   show vo n + i * n + j - vo n = i * n + j by omega]
 rw [qfz n _ (fun a b => if h : a < n ∧ b < n then decide ((⟨a, h.1⟩, ⟨b, h.2⟩) ∈ E) else false)
   (fun a b => by simp)]
 rw [List.getD_eq_getElem _ false (by simpa using hij), List.getElem_map, List.getElem_range, (dm hj).1,
   (dm hj).2, dif_pos ⟨hi, hj⟩]
theorem qj2 (q : ℕ) : (encode n E t).getD (vT n + q) false = t.bits.getD q false := by
 have hlf : (frame n.bits ++ (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide ((i, j) ∈ E)).flatten).length
     = vT n := by
   rw [List.length_append, q9i]; simp [frame, vT, vo, va]; omega
 unfold encode
 rw [q4f (by omega), hlf, Nat.add_sub_cancel_left]
theorem qig (t : ℕ) (h : t ≠ 0) : t.bits.getD (t.bits.length - 1) false = true := by
 rw [Nat.size_eq_bits_len]
 have hs : 0 < t.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
 have h1 : 2 ^ (t.size - 1) ≤ t := Nat.lt_size.mp (by omega)
 have h2 : t < 2 ^ t.size := Nat.lt_size_self t
 have hpow : 2 ^ t.size = 2 * 2 ^ (t.size - 1) := by
   rw [← pow_succ']; congr 1; omega
 have hq : t / 2 ^ (t.size - 1) = 1 := by
   apply le_antisymm
   · apply Nat.le_of_lt_succ
     rw [Nat.div_lt_iff_lt_mul (by positivity)]
     omega
   · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
 have htb : t.testBit (t.size - 1) = true := by
   rw [Nat.testBit_eq_decide_div_mod_eq, hq]; rfl
 rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD] at htb
 rw [List.getD_eq_getElem?_getD]
 exact htb
end C
end G43
namespace G43
open OMA.S_mo_43679 Computability Turing
theorem qk0 (S : List Bool) (n v : ℕ) :
   qfx S n v = ((vE S n).filter (fun e => e.1.val = v ∨ e.2.val = v)).card := by
 rw [qfx, qdl]
 congr 1
 ext e
 simp only [vE, Finset.mem_filter, Finset.mem_univ, true_and, dm e.2.isLt, Bool.and_eq_true,
   Bool.or_eq_true, decide_eq_true_eq]
theorem ql5 {n : ℕ} (e : Edge n) : pos e < n * n := by
 unfold pos
 have h1 := e.1.isLt
 have h2 := e.2.isLt
 nlinarith
theorem qj0 {n : ℕ} {E : Finset (Edge n)} {t : ℕ} : (encode n E t).drop (vT n) = t.bits := by
 unfold encode
 apply List.drop_left'
 rw [List.length_append, q9i]; simp [frame, vT, vo, va]; omega
theorem qfs {x : List Bool} (hx : x ∈ yesInstances) :
   ∃ w : List Bool, w.length ≤ 1 * (x.length + 1) ^ 2 ∧ vfy (frame x ++ w) = true := by
 obtain ⟨n, E, t, rfl, hcub, parts, h3, hdisj, hunion, hsum⟩ := hx
 have hlen := qk3 (n := n) (E := E) (t := t)
 have hT : vT n = vo n + n * n := rfl
 have hpc : parts.card ≤ n * n := by
   have h1 : E.card = parts.card * 3 := by
     have hb := Finset.card_biUnion (s := parts) (t := id) (fun p hp q hq hpq => hdisj p hp q hq hpq)
     rw [← hunion, hb, Finset.sum_congr rfl (fun p hp => show (id p).card = 3 from h3 p hp)]
     simp
   have h2 : E.card ≤ n * n := (Finset.card_le_univ E).trans (by simp)
   omega
 have hnn : n * n ≤ (encode n E t).length := by rw [hlen, hT]; omega
 refine ⟨wit (q9y parts) (n * n) (n * n), ?_, ?_⟩
 · rw [qka]
   nlinarith
 set S := frame (encode n E t) ++ wit (q9y parts) (n * n) (n * n) with hS
 have hvX : ∀ p < (encode n E t).length, vX S p = (encode n E t).getD p false := fun p hp => q8f _ _ hp
 have hvM : ∀ i j (hi : i < n) (hj : j < n), vM S n i j = decide ((⟨i, hi⟩, ⟨j, hj⟩) ∈ E) := by
   intro i j hi hj
   unfold vM
   have hij : i * n + j < n * n := by nlinarith
   rw [hvX _ (by omega), qkh hi hj]
 have hvE : vE S n = E := by
   ext e
   simp only [vE, Finset.mem_filter, Finset.mem_univ, true_and, hvM e.1.val e.2.val e.1.isLt e.2.isLt,
     decide_eq_true_eq]
 have hvlab : ∀ k < n * n, qa5 S n k = q9y parts k := by
   intro k hk
   unfold qa5
   have hle : q9y parts k ≤ n * n := (List.findIdx_le_length).trans (by rw [Finset.length_toList]; exact hpc)
   rw [List.filter_congr (fun b hb => by
     rw [hS, qj4, qjc (q9y parts) hk (List.mem_range.mp hb)])]
   exact q9n hle
 have hfib : ∀ l, fib S n l = parts.toList.getD l ∅ := by
   intro l
   rw [← qke hdisj hunion l]
   unfold fib
   rw [hvE]
   apply Finset.filter_congr
   intro e _
   change qa5 S n (pos e) = l ↔ q9y parts (pos e) = l
   rw [hvlab _ (ql5 e)]
 have hdr : q86 S n = true := by
   have ha : va n = n.bits.length := rfl
   have hvo : vo n = 2 * va n + 1 := rfl
   simp only [q86, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq,
     beq_iff_eq]
   refine ⟨⟨⟨fun i hi => ?_, ?_⟩, fun i hi => ?_⟩, ?_⟩
   · rw [hvX _ (by omega), qew (by omega), qad, ← ha, if_pos hi]
   · rw [hvX _ (by omega), qew (by omega), qad, ← ha, if_neg (lt_irrefl _), if_pos rfl]
   · rw [hvX _ (by omega), qew (by omega), qad, ← ha, if_neg (by omega), if_neg (by omega),
       show va n + 1 + i - va n - 1 = i by omega]
   · rw [hS, q6j, hlen]; omega
 have hn : n < vm S + 1 := by rw [hS, q6j]; nlinarith
 simp only [vfy, List.any_eq_true, List.mem_range]
 refine ⟨n, hn, ?_⟩
 simp only [chk, Bool.and_eq_true]
 refine ⟨⟨⟨⟨hdr, ?_⟩, ?_⟩, ?_⟩, ?_⟩
 ·
   simp only [qcq, Bool.or_eq_true, decide_eq_true_eq]
   rw [hS, q6j, hlen]
   by_cases ht0 : t = 0
   · left; subst ht0; simp
   · right
     have hbl : 1 ≤ t.bits.length := by
       rw [Nat.size_eq_bits_len]; exact Nat.size_pos.mpr (Nat.pos_of_ne_zero ht0)
     rw [← hS, hvX _ (by omega), show vT n + t.bits.length - 1 = vT n + (t.bits.length - 1) by omega,
       qj2, qig t ht0]
 ·
   simp only [qek, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
     decide_eq_true_eq]
   refine ⟨fun i hi j hj => ?_, fun v hv => ?_⟩
   · rw [hvM i j hi hj]
     by_cases hm : ((⟨i, hi⟩ : Fin n), (⟨j, hj⟩ : Fin n)) ∈ E
     · right; exact Fin.mk_lt_mk.mp (hcub.1 _ hm)
     · left; exact decide_eq_false hm
   · rw [qk0, hvE, ← hcub.2 ⟨v, hv⟩]
     apply congrArg Finset.card
     apply Finset.filter_congr
     intro e _
     simp only [Fin.ext_iff]
 ·
   simp only [qep, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
   intro l _
   rw [qca, hfib l]
   by_cases hl' : l < parts.toList.length
   · right; rw [List.getD_eq_getElem _ _ hl']; exact h3 _ (Finset.mem_toList.mp (List.getElem_mem hl'))
   · left; rw [List.getD_eq_default _ _ (by omega)]; rfl
 ·
   have hvs : qf3 S n ≤ t := by
     rw [qh8]
     simp only [hfib]
     have hL : parts.toList.length ≤ n * n + 1 := by rw [Finset.length_toList]; omega
     rw [← Finset.sum_range_add_sum_Ico _ hL, qg8 (fun p => (incidentVertices p).card) ∅ parts.toList,
       Finset.sum_map_toList]
     have hz : ∑ l ∈ Finset.Ico parts.toList.length (n * n + 1),
         (incidentVertices (parts.toList.getD l ∅)).card = 0 := by
       apply Finset.sum_eq_zero
       intro l hl
       rw [Finset.mem_Ico] at hl
       rw [List.getD_eq_default _ _ hl.1]
       simp [incidentVertices]
     rw [hz, add_zero]
     exact hsum
   simp only [qei, Bool.not_eq_true', List.any_eq_false, List.mem_range]
   intro t' ht' hleq
   rw [qgy, qd7 hdr, qj0] at hleq
   have := qdv hleq
   omega
theorem qj3 : inNP yesInstances := by
 refine ⟨fun p => vfy (frame p.1 ++ p.2), 1, 2, ?_, fun x => ⟨fun hx => qfs hx,
   fun ⟨w, _, hw⟩ => qi7 hw⟩⟩
 have hE : q1 (fun p : Bits × Bits => frame p.1 ++ p.2) (id : List Bool → List Bool)
     (fun p : Bits × Bits => frame p.1 ++ p.2) :=
   (q1f (id : List Bool → List Bool)).q73 fun _ => rfl
 exact hE.comp qmk
end G43
namespace G43
open OMA.S_mo_43679
theorem main' : inNP yesInstances ∧ ∀ L : Set Bits, inNP L → ∃ f : Bits → Bits,
   poly id id f ∧ ∀ x, x ∈ L ↔ f x ∈ yesInstances := ⟨qj3, qmp⟩
end G43

theorem OMA.rootSolution_mo_43679 : type_of% @OMA.S_mo_43679.main := G43.main'

-- Step proof (proverF2t for @YevhenDiachenko0): H2 is the second conjunct of the copied root theorem.
theorem OMA.solution : OMA.R_mo_43679_R1.H2 := OMA.rootSolution_mo_43679.2
