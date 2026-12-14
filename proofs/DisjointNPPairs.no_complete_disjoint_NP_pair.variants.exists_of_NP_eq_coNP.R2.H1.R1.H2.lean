-- Credit: @henry200803
import OMAReductions.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2_H1_R1
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn

namespace DisjointNPCompiler

open Computability Turing ComplexityTheory BitstringEncoding

/-! ### Generic list helpers -/

private lemma q0 {α β γ : Type*} (f : α → β) (g : α → γ) :
    ∀ l : List α, (l.map f).zip (l.map g) = l.map (fun a => (f a, g a))
  | [] => rfl
  | a :: t => congrArg ((f a, g a) :: ·) (q0 f g t)

private lemma q1 {s : List ℕ} :
    ∀ (pat : List ℕ) (n : ℕ),
      (pat.zipIdx n).all (fun e => (s[e.2]?).getD 0 == e.1) = true ↔
        ∀ j : Fin pat.length, (s[n + j.1]?).getD 0 = pat[j.1]
  | [], _ => by
    simp
  | a :: t, n => by
    rw [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq, q1 t (n + 1)]
    constructor
    · rintro ⟨h0, ht⟩ ⟨j, hj⟩
      cases j with
      | zero => simpa using h0
      | succ j =>
        have hj' : j < t.length := Nat.lt_of_succ_lt_succ hj
        have h := ht ⟨j, hj'⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
    · intro h
      refine ⟨by simpa using h ⟨0, Nat.zero_lt_succ _⟩, fun ⟨j, hj⟩ => ?_⟩
      have h' := h ⟨j + 1, Nat.succ_lt_succ hj⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h'

private lemma q2 {s pat : List ℕ} :
    pat.zipIdx.all (fun e => (s[e.2]?).getD 0 == e.1) = true ↔
      ∀ j : Fin pat.length, (s[j.1]?).getD 0 = pat[j.1] := by
  simpa using q1 (s := s) pat 0

private lemma q3?_drop {α : Type*} : ∀ (L : List α) (d : ℕ), (L.drop d).head? = L[d]?
  | L, 0 => by cases L <;> rfl
  | [], _ + 1 => rfl
  | _ :: t, d + 1 => q3?_drop t d

private lemma q4 {α β : Type*} {f g : α → β} {l : List α} {a : α}
    (ha : a ∈ l) (heq : l.map f = l.map g) : f a = g a := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    injection heq with hfb htl
    rcases List.mem_cons.mp ha with rfl | hat
    · exact hfb
    · exact ih hat htl

private lemma q5 {α β : Type*} (L : List α) (f : α → Option β) (y : β) :
    (∃ i : ℕ, i < L.length ∧ (L[i]?).bind f = some y) ↔ ∃ row ∈ L, f row = some y := by
  constructor
  · rintro ⟨i, hi, hb⟩
    rw [List.getElem?_eq_getElem hi] at hb
    exact ⟨L[i], List.getElem_mem hi, hb⟩
  · rintro ⟨row, hmem, hf⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨i, hi, ?_⟩
    rw [List.getElem?_eq_getElem hi]
    exact hf

private def q6 {α : Type*} {P : α → Prop} :
    (o : Option α) → (∀ a, o = some a → P a) → Option {x : α // P x}
  | none, _ => none
  | some a, ho => some ⟨a, ho a rfl⟩

private lemma q7 {α : Type*} {P : α → Prop}
    (o : Option α) (ho : ∀ a, o = some a → P a) :
    (q6 o ho).map Subtype.val = o := by
  cases o <;> rfl

/-! ### Finite tableau compilation of an arbitrary `FinTM2` -/

section Compile

open scoped Classical

variable {R : (List Bool × List Bool) → Bool}
variable (M : TM2ComputableInPolyTime bitEncode bitEncode R)

private noncomputable local instance instFinK : Fintype M.tm.K := M.tm.kFin
private noncomputable local instance instFinΛ : Fintype M.tm.Λ := M.tm.ΛFin
private noncomputable local instance instFinσ : Fintype M.tm.σ := M.tm.σFin

private noncomputable def q8 {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => q8 q + 1
  | .branch _ q₁ q₂ => max (q8 q₁) (q8 q₂) + 1
  | .goto _ | .halt => 0

private noncomputable def q9 : ℕ :=
  1 + Finset.univ.sup (fun l : M.tm.Λ => q8 (M.tm.m l))

private lemma q10 (l : M.tm.Λ) :
    q8 (M.tm.m l) ≤ q9 M := by
  have hsup : q8 (M.tm.m l) ≤ Finset.univ.sup (fun l' : M.tm.Λ => q8 (M.tm.m l')) :=
    Finset.le_sup (f := fun l' : M.tm.Λ => q8 (M.tm.m l')) (Finset.mem_univ l)
  unfold q9
  omega

private noncomputable def q11 (k : M.tm.K) :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → Finset (M.tm.Γ k)
  | .push k' g q =>
    (if hk : k' = k then Finset.univ.image (fun v : M.tm.σ => hk ▸ g v) else ∅) ∪ q11 k q
  | .peek _ _ q => q11 k q
  | .pop _ _ q => q11 k q
  | .load _ q => q11 k q
  | .branch _ q₁ q₂ => q11 k q₁ ∪ q11 k q₂
  | .goto _ => ∅
  | .halt => ∅

private noncomputable def q12 (k : M.tm.K) : Finset (M.tm.Γ k) :=
  (if h0 : k = M.tm.k₀ then
      h0 ▸ ({M.inputAlphabet.invFun false, M.inputAlphabet.invFun true} : Finset (M.tm.Γ M.tm.k₀))
    else ∅) ∪
  (if h1 : k = M.tm.k₁ then
      h1 ▸ ({M.outputAlphabet.invFun false, M.outputAlphabet.invFun true} : Finset (M.tm.Γ M.tm.k₁))
    else ∅) ∪
  Finset.univ.biUnion (fun l : M.tm.Λ => q11 M k (M.tm.m l))

private lemma q13 (b : Bool) :
    M.inputAlphabet.invFun b ∈ q12 M M.tm.k₀ := by
  unfold q12
  rw [Finset.mem_union, Finset.mem_union]
  left; left
  rw [dif_pos rfl]
  cases b <;> simp

private lemma q14 (b : Bool) :
    M.outputAlphabet.invFun b ∈ q12 M M.tm.k₁ := by
  unfold q12
  rw [Finset.mem_union, Finset.mem_union]
  left; right
  rw [dif_pos rfl]
  cases b <;> simp

private lemma q15 (l : M.tm.Λ) (k : M.tm.K) :
    q11 M k (M.tm.m l) ⊆ q12 M k := by
  intro x hx
  unfold q12
  rw [Finset.mem_union]
  right
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hx⟩

private noncomputable def q16 (k : M.tm.K) : List (M.tm.Γ k) :=
  (q12 M k).toList

private noncomputable def q17 (k : M.tm.K) (x : M.tm.Γ k) : ℕ :=
  (q16 M k).idxOf x + 1

private lemma q18 (k : M.tm.K) (x : M.tm.Γ k) : q17 M k x ≠ 0 :=
  Nat.succ_ne_zero _

private lemma q19 {k : M.tm.K} {x y : M.tm.Γ k}
    (hx : x ∈ q12 M k) (hy : y ∈ q12 M k)
    (heq : q17 M k x = q17 M k y) : x = y := by
  have hidx : (q16 M k).idxOf x = (q16 M k).idxOf y := Nat.succ.inj heq
  have hxL : x ∈ q16 M k := Finset.mem_toList.mpr hx
  have hyL : y ∈ q16 M k := Finset.mem_toList.mpr hy
  have hlt_x : (q16 M k).idxOf x < (q16 M k).length := List.idxOf_lt_length_of_mem hxL
  have hlt_y : (q16 M k).idxOf y < (q16 M k).length := List.idxOf_lt_length_of_mem hyL
  have h1 := List.getElem_idxOf hlt_x
  have h2 := List.getElem_idxOf hlt_y
  rw [← h1, ← h2]
  simp [hidx]

private noncomputable def q20 : List M.tm.K :=
  Finset.univ.toList

private lemma q21 (k : M.tm.K) : k ∈ q20 M :=
  Finset.mem_toList.mpr (Finset.mem_univ k)

private noncomputable def q22 (l : Option M.tm.Λ) (v : M.tm.σ) : ℕ :=
  (Fintype.equivFin (Option M.tm.Λ × M.tm.σ) (l, v)).val

private lemma q23 {l₁ l₂ : Option M.tm.Λ} {v₁ v₂ : M.tm.σ}
    (h : q22 M l₁ v₁ = q22 M l₂ v₂) : l₁ = l₂ ∧ v₁ = v₂ := by
  have heq : (l₁, v₁) = (l₂, v₂) :=
    (Fintype.equivFin (Option M.tm.Λ × M.tm.σ)).injective (Fin.ext h)
  exact Prod.mk.inj heq

private abbrev q24 := TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ

private def q25 (c : q24 M) : Prop :=
  ∀ (k : M.tm.K) (x : M.tm.Γ k), x ∈ c.stk k → x ∈ q12 M k

private noncomputable def q26 (c : q24 M) : ℕ × List (List ℕ) :=
  (q22 M c.l c.var, (q20 M).map (fun k => (c.stk k).map (q17 M k)))

private lemma q27 (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (hq : ∀ k, q11 M k q ⊆ q12 M k) (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k))
    (hS : ∀ k x, x ∈ S k → x ∈ q12 M k) :
    q25 M (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q v S) := by
  induction q generalizing v S with
  | push k₀ g q ih =>
    have hq_sub : ∀ k, q11 M k q ⊆ q12 M k := fun k x hx =>
      hq k (Finset.mem_union_right _ hx)
    refine ih hq_sub v _ (fun k x hx => ?_)
    rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
    · rw [@Function.update_self _ _ M.tm.decidableEqK k (g v :: S k) S] at hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · apply hq k
        unfold q11
        rw [Finset.mem_union]
        left
        rw [dif_pos rfl]
        exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      · exact hS k x hxs
    · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ S] at hx
      exact hS k x hx
  | peek k₀ g q ih =>
    exact ih hq (g v (S k₀).head?) S hS
  | pop k₀ g q ih =>
    refine ih hq (g v (S k₀).head?) _ (fun k x hx => ?_)
    rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
    · rw [@Function.update_self _ _ M.tm.decidableEqK k (S k).tail S] at hx
      exact hS k x (List.mem_of_mem_tail hx)
    · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ S] at hx
      exact hS k x hx
  | load a q ih =>
    exact ih hq (a v) S hS
  | branch g q₁ q₂ ih₁ ih₂ =>
    have hq1 : ∀ k, q11 M k q₁ ⊆ q12 M k := fun k x hx =>
      hq k (Finset.mem_union_left _ hx)
    have hq2 : ∀ k, q11 M k q₂ ⊆ q12 M k := fun k x hx =>
      hq k (Finset.mem_union_right _ hx)
    change q25 M (cond (g v)
      (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q₁ v S)
      (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q₂ v S))
    cases g v
    · exact ih₂ hq2 v S hS
    · exact ih₁ hq1 v S hS
  | goto l =>
    exact hS
  | halt =>
    exact hS

private lemma q28 {c : q24 M} (hc : q25 M c) :
    q25 M ((M.tm.step c).getD c) := by
  rcases c with ⟨_ | l, v, S⟩
  · exact hc
  · exact q27 M (M.tm.m l) (q15 M l) v S hc

/-! ### Bounded-prefix simulation -/

private abbrev q29 :=
  ∀ k : M.tm.K, Fin (q9 M) → Option {x : M.tm.Γ k // x ∈ q12 M k}

private noncomputable def q30 {c : q24 M} (hc : q25 M c) : q29 M :=
  fun k j => q6 (c.stk k)[j.1]? (fun a ha => hc k a (List.mem_of_getElem? ha))

private noncomputable def q31 (k : M.tm.K)
    (pk : Fin (q9 M) → Option {x : M.tm.Γ k // x ∈ q12 M k}) : List ℕ :=
  List.ofFn (fun j : Fin (q9 M) =>
    match pk j with
    | none => 0
    | some x => q17 M k x.1)

private lemma q32 (k : M.tm.K) (o : Option (M.tm.Γ k))
    (ho : ∀ a, o = some a → a ∈ q12 M k) :
    (match q6 o ho with | none => 0 | some x => q17 M k x.1) =
      (o.map (q17 M k)).getD 0 := by
  cases o <;> rfl

private lemma q33 (k : M.tm.K)
    (q : Option {x : M.tm.Γ k // x ∈ q12 M k})
    (o : Option (M.tm.Γ k)) (ho : ∀ a, o = some a → a ∈ q12 M k)
    (h : (o.map (q17 M k)).getD 0 = match q with | none => 0 | some x => q17 M k x.1) :
    q = q6 o ho := by
  cases o with
  | none =>
    cases q with
    | none => rfl
    | some x => exact absurd h.symm (q18 M k x.1)
  | some a =>
    cases q with
    | none => exact absurd h (q18 M k a)
    | some x =>
      exact congrArg some (Subtype.ext (q19 M (ho a rfl) x.2 h).symm)

private lemma q34 {c : q24 M} (hc : q25 M c) (k : M.tm.K)
    (pk : Fin (q9 M) → Option {x : M.tm.Γ k // x ∈ q12 M k}) :
    (q31 M k pk).zipIdx.all
      (fun e => (((c.stk k).map (q17 M k))[e.2]?).getD 0 == e.1) = true ↔
      pk = q30 M hc k := by
  rw [q2]
  constructor
  · intro hall
    funext j
    have hj_lt : j.1 < (q31 M k pk).length := by
      simp [q31]
    have hj := hall ⟨j.1, hj_lt⟩
    simp only [q31, List.getElem_ofFn, Fin.eta, List.getElem?_map] at hj
    exact q33 M k (pk j) (c.stk k)[j.1]? _ hj
  · rintro rfl ⟨j, hj⟩
    have hj' : j < q9 M := by simpa [q31] using hj
    simp only [q31, List.getElem_ofFn, List.getElem?_map, q30]
    exact (q32 M k (c.stk k)[j]? _).symm

private abbrev q35 := ∀ k : M.tm.K, List (M.tm.Γ k) × ℕ

private noncomputable def q36 (P : q29 M) (eff : q35 M) (k : M.tm.K) :
    Option (M.tm.Γ k) :=
  match (eff k).1 with
  | x :: _ => some x
  | [] =>
    if hd : (eff k).2 < q9 M then
      (P k ⟨(eff k).2, hd⟩).map Subtype.val
    else none

private noncomputable def q37 (eff : q35 M) (k : M.tm.K) : List (M.tm.Γ k) × ℕ :=
  match (eff k).1 with
  | _ :: ps => (ps, (eff k).2)
  | [] => ([], (eff k).2 + 1)

private noncomputable def q38 (P : q29 M) :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → M.tm.σ → q35 M → (Option M.tm.Λ × M.tm.σ × q35 M)
  | .push k₀ g q, v, eff =>
    q38 P q v (@Function.update _ _ M.tm.decidableEqK eff k₀ (g v :: (eff k₀).1, (eff k₀).2))
  | .peek k₀ g q, v, eff =>
    q38 P q (g v (q36 M P eff k₀)) eff
  | .pop k₀ g q, v, eff =>
    q38 P q (g v (q36 M P eff k₀))
      (@Function.update _ _ M.tm.decidableEqK eff k₀ (q37 M eff k₀))
  | .load a q, v, eff =>
    q38 P q (a v) eff
  | .branch g q₁ q₂, v, eff =>
    cond (g v) (q38 P q₁ v eff) (q38 P q₂ v eff)
  | .goto l, v, eff =>
    (some (l v), v, eff)
  | .halt, v, eff =>
    (none, v, eff)

private lemma q39 {c : q24 M} (hc : q25 M c) (eff : q35 M)
    (k : M.tm.K) (S' : ∀ j, List (M.tm.Γ j))
    (hS' : ∀ j, S' j = (eff j).1 ++ (c.stk j).drop (eff j).2)
    (hd : (eff k).2 < q9 M) :
    q36 M (q30 M hc) eff k = (S' k).head? := by
  rw [hS' k]
  unfold q36
  cases hp : (eff k).1 with
  | cons x ps =>
    rfl
  | nil =>
    rw [List.nil_append, dif_pos hd, q3?_drop]
    exact q7 (c.stk k)[(eff k).2]? _

private lemma q40 {c : q24 M} (hc : q25 M c)
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ)
    (eff : q35 M) (S' : ∀ k, List (M.tm.Γ k))
    (hdepth : ∀ k, (eff k).2 + q8 q ≤ q9 M)
    (hS' : ∀ k, S' k = (eff k).1 ++ (c.stk k).drop (eff k).2) :
    (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q v S').l =
      (q38 M (q30 M hc) q v eff).1 ∧
    (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q v S').var =
      (q38 M (q30 M hc) q v eff).2.1 ∧
    ∀ k, (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q v S').stk k =
      ((q38 M (q30 M hc) q v eff).2.2 k).1 ++
        (c.stk k).drop ((q38 M (q30 M hc) q v eff).2.2 k).2 := by
  induction q generalizing v eff S' with
  | push k₀ g q ih =>
    exact ih v (@Function.update _ _ M.tm.decidableEqK eff k₀ (g v :: (eff k₀).1, (eff k₀).2))
      (@Function.update _ _ M.tm.decidableEqK S' k₀ (g v :: S' k₀))
      (fun k => by
        rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
        · rw [@Function.update_self _ _ M.tm.decidableEqK k _ eff]
          have := hdepth k; unfold q8 at this; omega
        · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ eff]
          have := hdepth k; unfold q8 at this; omega)
      (fun k => by
        rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
        · rw [@Function.update_self _ _ M.tm.decidableEqK k _ S',
            @Function.update_self _ _ M.tm.decidableEqK k _ eff, hS' k, List.cons_append]
        · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ S',
            @Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ eff]
          exact hS' k)
  | peek k₀ g q ih =>
    have hd : (eff k₀).2 < q9 M := by
      have := hdepth k₀; unfold q8 at this; omega
    dsimp only [q38, TM2.stepAux]
    rw [q39 M hc eff k₀ S' hS' hd]
    exact ih (g v (S' k₀).head?) eff S'
      (fun k => by have := hdepth k; unfold q8 at this; omega) hS'
  | pop k₀ g q ih =>
    have hd : (eff k₀).2 < q9 M := by
      have := hdepth k₀; unfold q8 at this; omega
    dsimp only [q38, TM2.stepAux]
    rw [q39 M hc eff k₀ S' hS' hd]
    exact ih (g v (S' k₀).head?)
      (@Function.update _ _ M.tm.decidableEqK eff k₀ (q37 M eff k₀))
      (@Function.update _ _ M.tm.decidableEqK S' k₀ (S' k₀).tail)
      (fun k => by
        rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
        · rw [@Function.update_self _ _ M.tm.decidableEqK k _ eff]
          have := hdepth k; unfold q8 at this
          unfold q37
          cases (eff k).1 <;> dsimp <;> omega
        · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ eff]
          have := hdepth k; unfold q8 at this; omega)
      (fun k => by
        rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
        · rw [@Function.update_self _ _ M.tm.decidableEqK k _ S',
            @Function.update_self _ _ M.tm.decidableEqK k _ eff, hS' k]
          unfold q37
          cases (eff k).1 with
          | cons x ps => rfl
          | nil => simp [List.tail_drop]
        · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ S',
            @Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ eff]
          exact hS' k)
  | load a q ih =>
    exact ih (a v) eff S'
      (fun k => by have := hdepth k; unfold q8 at this; omega) hS'
  | branch g q₁ q₂ ih₁ ih₂ =>
    have hd1 : ∀ k, (eff k).2 + q8 q₁ ≤ q9 M := fun k => by
      have := hdepth k; unfold q8 at this; omega
    have hd2 : ∀ k, (eff k).2 + q8 q₂ ≤ q9 M := fun k => by
      have := hdepth k; unfold q8 at this; omega
    dsimp only [q38, TM2.stepAux]
    cases hgv : g v
    · simp only [cond_false]
      exact ih₂ v eff S' hd2 hS'
    · simp only [cond_true]
      exact ih₁ v eff S' hd1 hS'
  | goto l =>
    exact ⟨rfl, rfl, hS'⟩
  | halt =>
    exact ⟨rfl, rfl, hS'⟩

/-! ### Row table construction and uniqueness -/

private abbrev q41 := (M.tm.Λ × M.tm.σ) × q29 M

private noncomputable def q42 (key : q41 M) :
    ℕ × ℕ × List (List ℕ × ℕ × List ℕ) :=
  let l := key.1.1
  let v := key.1.2
  let P := key.2
  let res := q38 M P (M.tm.m l) v (fun _ => ([], 0))
  (q22 M (some l) v,
   q22 M res.1 res.2.1,
   (q20 M).map (fun k =>
     (q31 M k (P k), (res.2.2 k).2, ((res.2.2 k).1).map (q17 M k))))

private noncomputable def q43 (v : M.tm.σ) :
    ℕ × ℕ × List (List ℕ × ℕ × List ℕ) :=
  (q22 M none v,
   q22 M none v,
   (q20 M).map (fun _ => ([], 0, [])))

private noncomputable def q44 : List (q41 M) :=
  Finset.univ.toList

private noncomputable def q45 : List M.tm.σ :=
  Finset.univ.toList

private noncomputable def q46 : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)) :=
  (q44 M).map (q42 M) ++ (q45 M).map (q43 M)

private noncomputable def q47 : ℕ × ℕ × List (Bool × ℕ × ℕ × List ℕ) :=
  (q22 M (some M.tm.main) M.tm.initialState,
   q22 M none M.tm.initialState,
   (q20 M).map (fun k =>
     (decide (k = M.tm.k₀),
      q17 M M.tm.k₀ (M.inputAlphabet.invFun false),
      q17 M M.tm.k₀ (M.inputAlphabet.invFun true),
      if k = M.tm.k₁ then [q17 M M.tm.k₁ (M.outputAlphabet.invFun true)] else [])))

private lemma q48 {c : q24 M} (hc : q25 M c) (key : q41 M) :
    let row := q42 M key
    let pairs := (q26 M c).2.zip row.2.2
    ((q26 M c).1 = row.1 ∧ (q26 M c).2.length = row.2.2.length ∧
      pairs.all (fun v => v.2.1.zipIdx.all (fun e => (v.1[e.2]?).getD 0 == e.1)) = true) ↔
      (c.l = some key.1.1 ∧ c.var = key.1.2 ∧ key.2 = q30 M hc) := by
  dsimp only [q42, q26]
  rw [q0, List.length_map, List.length_map, List.all_map, List.all_eq_true]
  constructor
  · rintro ⟨hctrl, _, hall⟩
    obtain ⟨hl, hv⟩ := q23 M hctrl
    refine ⟨hl, hv, funext fun k => ?_⟩
    have hk := hall k (q21 M k)
    exact (q34 M hc k (key.2 k)).mp hk
  · rintro ⟨hl, hv, hP⟩
    refine ⟨by rw [hl, hv], rfl, fun k _ => ?_⟩
    rw [hP]
    exact (q34 M hc k (q30 M hc k)).mpr rfl

private lemma q49 (c : q24 M) (v : M.tm.σ) :
    let row := q43 M v
    let pairs := (q26 M c).2.zip row.2.2
    ((q26 M c).1 = row.1 ∧ (q26 M c).2.length = row.2.2.length ∧
      pairs.all (fun u => u.2.1.zipIdx.all (fun e => (u.1[e.2]?).getD 0 == e.1)) = true) ↔
      (c.l = none ∧ c.var = v) := by
  dsimp only [q43, q26]
  rw [q0, List.length_map, List.length_map, List.all_map, List.all_eq_true]
  constructor
  · rintro ⟨hctrl, _, _⟩
    exact q23 M hctrl
  · rintro ⟨hl, hv⟩
    exact ⟨by rw [hl, hv], rfl, fun _ _ => rfl⟩

private lemma q50 {c : q24 M} (hc : q25 M c) (l : M.tm.Λ) (v : M.tm.σ)
    (hl : c.l = some l) (hv : c.var = v) :
    let row := q42 M ((l, v), q30 M hc)
    let pairs := (q26 M c).2.zip row.2.2
    (row.2.1, pairs.map (fun u => u.2.2.2 ++ u.1.drop u.2.2.1)) =
      q26 M ((M.tm.step c).getD c) := by
  rcases c with ⟨cl, cvar, S⟩
  dsimp only at hl hv
  cases hl; cases hv
  have hstep : (M.tm.step ⟨some l, v, S⟩).getD ⟨some l, v, S⟩ =
      @TM2.stepAux _ _ _ _ M.tm.decidableEqK (M.tm.m l) v S := rfl
  rw [hstep]
  have hspec := q40 M hc (M.tm.m l) v (fun _ => ([], 0)) S
    (fun _ => by simpa using q10 M l)
    (fun _ => rfl)
  obtain ⟨hL, hV, hStk⟩ := hspec
  dsimp only [q42, q26]
  rw [q0, List.map_map]
  refine Prod.ext (by rw [hL, hV]) (List.map_congr_left fun k _ => ?_)
  dsimp only [Function.comp_apply]
  rw [hStk k, List.map_append, List.map_drop]

private lemma q51 (c : q24 M) (v : M.tm.σ) (hl : c.l = none) (hv : c.var = v) :
    let row := q43 M v
    let pairs := (q26 M c).2.zip row.2.2
    (row.2.1, pairs.map (fun u => u.2.2.2 ++ u.1.drop u.2.2.1)) =
      q26 M ((M.tm.step c).getD c) := by
  rcases c with ⟨cl, cvar, S⟩
  dsimp only at hl hv
  cases hl; cases hv
  have hstep : (M.tm.step ⟨none, v, S⟩).getD ⟨none, v, S⟩ = ⟨none, v, S⟩ := rfl
  rw [hstep]
  dsimp only [q43, q26]
  rw [q0, List.map_map]
  refine Prod.ext rfl (List.map_congr_left fun k _ => ?_)
  simp

theorem q52 :
    ∃ (h : ℕ × ℕ × List (Bool × ℕ × ℕ × List ℕ))
      (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
      (enc : M.tm.Cfg → ℕ × List (List ℕ))
      (good : M.tm.Cfg → Prop),
      (∀ (x w : List Bool),
        let c := initList M.tm ((bitEncode (x,w)).map M.inputAlphabet.invFun)
        good c ∧ enc c = (h.1, h.2.2.map (fun spec =>
          if spec.1 then (bitEncode (x,w)).map (fun b => if b then spec.2.2.1 else spec.2.1)
          else []))) ∧
      (∀ v : Bool, enc (haltList M.tm ((bitEncode v).map M.outputAlphabet.invFun))
        = (h.2.1, h.2.2.map (fun spec => spec.2.2.2)) ↔ v = true) ∧
      (∀ c, good c →
        let next := (M.tm.step c).getD c
        let step := fun (c : ℕ × List (List ℕ)) (i : ℕ) =>
          (rows[i]?).bind (fun row =>
            let pairs := c.2.zip row.2.2
            if c.1 = row.1 ∧ c.2.length = row.2.2.length ∧
                pairs.all (fun v => v.2.1.zipIdx.all (fun e => (v.1[e.2]?).getD 0 == e.1)) = true
            then some (row.2.1, pairs.map (fun v => v.2.2.2 ++ v.1.drop v.2.2.1))
            else none)
        good next ∧ ∀ y, (∃ i, i < rows.length ∧ step (enc c) i = some y) ↔ y = enc next) := by
  refine ⟨q47 M, q46 M, q26 M, q25 M, ?_, ?_, ?_⟩
  · -- Clause 1: initList
    intro x w
    refine ⟨?_, ?_⟩
    · intro k a ha
      dsimp only [initList] at ha
      rcases @eq_or_ne M.tm.K k M.tm.k₀ with h0 | h0
      · cases h0
        rw [dif_pos rfl] at ha
        have ha' : a ∈ (bitEncode (x, w)).map M.inputAlphabet.invFun := ha
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha'
        exact q13 M b
      · rw [dif_neg h0] at ha
        cases ha
    · dsimp only [q26, q47, initList]
      rw [List.map_map]
      refine Prod.ext rfl (List.map_congr_left fun k _ => ?_)
      dsimp only [Function.comp_apply]
      rcases @eq_or_ne M.tm.K k M.tm.k₀ with h0 | h0
      · cases h0
        rw [dif_pos rfl]
        change ((bitEncode (x, w)).map M.inputAlphabet.invFun).map (q17 M M.tm.k₀) =
          if decide (M.tm.k₀ = M.tm.k₀) = true then
            (bitEncode (x, w)).map (fun b =>
              if b = true then q17 M M.tm.k₀ (M.inputAlphabet.invFun true)
              else q17 M M.tm.k₀ (M.inputAlphabet.invFun false))
          else []
        rw [decide_eq_true rfl, if_pos rfl, List.map_map]
        refine List.map_congr_left fun b _ => ?_
        cases b <;> rfl
      · simp only [dif_neg h0, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, List.map_nil]
  · -- Clause 2: haltList
    intro v
    dsimp only [q26, q47, haltList]
    rw [List.map_map]
    constructor
    · intro heq
      have hlists := (Prod.mk.inj heq).2
      have hk1 := q4 (q21 M M.tm.k₁) hlists
      dsimp only [Function.comp_apply] at hk1
      rw [dif_pos rfl, if_pos rfl] at hk1
      have hbit : bitEncode v = [v] := rfl
      rw [hbit] at hk1
      dsimp only [List.map] at hk1
      have hcode : q17 M M.tm.k₁ (M.outputAlphabet.invFun v) =
          q17 M M.tm.k₁ (M.outputAlphabet.invFun true) := by
        injection hk1
      have hsym := q19 M (q14 M v) (q14 M true) hcode
      exact M.outputAlphabet.symm.injective hsym
    · rintro rfl
      refine Prod.ext rfl (List.map_congr_left fun k _ => ?_)
      dsimp only [Function.comp_apply]
      rcases @eq_or_ne M.tm.K k M.tm.k₁ with h1 | h1
      · cases h1
        rw [dif_pos rfl, if_pos rfl]
        rfl
      · rw [dif_neg h1, if_neg h1]
        rfl
  · -- Clause 3: step transition
    intro (c : q24 M) hc
    refine ⟨q28 M hc, fun y => ?_⟩
    let evalRow (row : ℕ × ℕ × List (List ℕ × ℕ × List ℕ)) : Option (ℕ × List (List ℕ)) :=
      let pairs := (q26 M c).2.zip row.2.2
      if (q26 M c).1 = row.1 ∧ (q26 M c).2.length = row.2.2.length ∧
          pairs.all (fun u => u.2.1.zipIdx.all (fun e => (u.1[e.2]?).getD 0 == e.1)) = true
      then some (row.2.1, pairs.map (fun u => u.2.2.2 ++ u.1.drop u.2.2.1))
      else none
    rw [q5 (q46 M) evalRow y]
    unfold q46
    constructor
    · rintro ⟨row, hmem, hev⟩
      rcases List.mem_append.mp hmem with hact | hhalt
      · obtain ⟨key, _, rfl⟩ := List.mem_map.mp hact
        dsimp only [evalRow] at hev
        split_ifs at hev with hcond
        · obtain ⟨hl, hv, hP⟩ := (q48 M hc key).mp hcond
          have hkey : key = ((key.1.1, key.1.2), q30 M hc) := by
            rcases key with ⟨⟨kl, kv⟩, kP⟩
            dsimp only at hP
            subst hP
            rfl
          rw [hkey] at hev
          have hout := q50 M hc key.1.1 key.1.2 hl hv
          exact (Option.some.inj hev).symm.trans hout
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hhalt
        dsimp only [evalRow] at hev
        split_ifs at hev with hcond
        · obtain ⟨hl, hv⟩ := (q49 M c v).mp hcond
          have hout := q51 M c v hl hv
          exact (Option.some.inj hev).symm.trans hout
    · rintro rfl
      cases hl : c.l with
      | none =>
        have hv_mem : c.var ∈ q45 M :=
          Finset.mem_toList.mpr (Finset.mem_univ c.var)
        refine ⟨q43 M c.var,
          List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c.var, hv_mem, rfl⟩)), ?_⟩
        dsimp only [evalRow]
        have hcond : (q26 M c).1 = (q43 M c.var).1 ∧
            (q26 M c).2.length = (q43 M c.var).2.2.length ∧
            ((q26 M c).2.zip (q43 M c.var).2.2).all
              (fun u => u.2.1.zipIdx.all (fun e => (u.1[e.2]?).getD 0 == e.1)) = true :=
          (q49 M c c.var).mpr ⟨hl, rfl⟩
        rw [if_pos hcond]
        exact congrArg some (q51 M c c.var hl rfl)
      | some l₀ =>
        let key₀ : q41 M := ((l₀, c.var), q30 M hc)
        have hkey_mem : key₀ ∈ q44 M :=
          Finset.mem_toList.mpr (Finset.mem_univ key₀)
        refine ⟨q42 M key₀,
          List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨key₀, hkey_mem, rfl⟩)), ?_⟩
        dsimp only [evalRow]
        have hcond : (q26 M c).1 = (q42 M key₀).1 ∧
            (q26 M c).2.length = (q42 M key₀).2.2.length ∧
            ((q26 M c).2.zip (q42 M key₀).2.2).all
              (fun u => u.2.1.zipIdx.all (fun e => (u.1[e.2]?).getD 0 == e.1)) = true :=
          (q48 M hc key₀).mpr ⟨hl, rfl, rfl⟩
        rw [if_pos hcond]
        exact congrArg some (q50 M hc l₀ c.var hl rfl)

end Compile

end DisjointNPCompiler

theorem OMA.solution :
    OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2_H1_R1.H2 :=
  fun _R M => DisjointNPCompiler.q52 M
