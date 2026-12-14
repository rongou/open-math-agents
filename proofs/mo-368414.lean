import OMAStatements.S_mo_368414
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

open OMA.S_mo_368414

namespace OMA.P_mo_368414

open LaurentPolynomial

/-! ### Section 1: Generic quotient cardinality lemmas -/

lemma eqvGen_map {α β : Type*} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (f : α → β) (hf : ∀ x y, R₁ x y → Relation.EqvGen R₂ (f x) (f y))
    {x y : α} (h : Relation.EqvGen R₁ x y) : Relation.EqvGen R₂ (f x) (f y) := by
  induction h with
  | rel a b hab => exact hf a b hab
  | refl a => exact Relation.EqvGen.refl (f a)
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma card_quotient_eq_of_eqvGen {α β : Type*} [Fintype α] [Fintype β]
    {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (f : α → β) (g : β → α)
    (hf : ∀ x y, R₁ x y → Relation.EqvGen R₂ (f x) (f y))
    (hg : ∀ x y, R₂ x y → Relation.EqvGen R₁ (g x) (g y))
    (hfg : ∀ x, Relation.EqvGen R₁ (g (f x)) x)
    (hgf : ∀ y, Relation.EqvGen R₂ (f (g y)) y) :
    letI := Classical.decRel (Relation.EqvGen R₁)
    letI := Classical.decRel (Relation.EqvGen R₂)
    Fintype.card (Quotient (Relation.EqvGen.setoid R₁)) =
      Fintype.card (Quotient (Relation.EqvGen.setoid R₂)) := by
  classical
  let s₁ := Relation.EqvGen.setoid R₁
  let s₂ := Relation.EqvGen.setoid R₂
  let toFun : Quotient s₁ → Quotient s₂ :=
    Quotient.lift (fun x => Quotient.mk s₂ (f x)) (fun a b h => Quotient.sound (eqvGen_map f hf h))
  let invFun : Quotient s₂ → Quotient s₁ :=
    Quotient.lift (fun y => Quotient.mk s₁ (g y)) (fun a b h => Quotient.sound (eqvGen_map g hg h))
  have hleft : Function.LeftInverse invFun toFun := by
    intro q
    induction q using Quotient.ind with
    | _ x => exact Quotient.sound (hfg x)
  have hright : Function.RightInverse invFun toFun := by
    intro q
    induction q using Quotient.ind with
    | _ y => exact Quotient.sound (hgf y)
  exact Fintype.card_congr ⟨toFun, invFun, hleft, hright⟩

inductive OptionRel {β : Type*} (R : β → β → Prop) : Option β → Option β → Prop
  | some {x y : β} (h : R x y) : OptionRel R (some x) (some y)

lemma eqvGen_optionRel_some_of {β : Type*} {R : β → β → Prop} {x y : β}
    (h : Relation.EqvGen R x y) : Relation.EqvGen (OptionRel R) (some x) (some y) :=
  eqvGen_map Option.some (fun _ _ hr => Relation.EqvGen.rel _ _ (OptionRel.some hr)) h

lemma eqvGen_optionRel_iff {β : Type*} {R : β → β → Prop} {a b : Option β}
    (h : Relation.EqvGen (OptionRel R) a b) :
    (a = none ∧ b = none) ∨ ∃ x y, a = some x ∧ b = some y ∧ Relation.EqvGen R x y := by
  induction h with
  | rel u v huv =>
      cases huv with
      | some hr => exact Or.inr ⟨_, _, rfl, rfl, Relation.EqvGen.rel _ _ hr⟩
  | refl u =>
      cases u with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some x => exact Or.inr ⟨x, x, rfl, rfl, Relation.EqvGen.refl x⟩
  | symm u v _ ih =>
      rcases ih with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, hxy⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨y, x, rfl, rfl, Relation.EqvGen.symm _ _ hxy⟩
  | trans u v w _ _ ih1 ih2 =>
      rcases ih1 with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, hxy⟩
      · rcases ih2 with ⟨_, rfl⟩ | ⟨_, _, hcon, _, _⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · cases hcon
      · rcases ih2 with ⟨hcon, _⟩ | ⟨y', z, hy, rfl, hyz⟩
        · cases hcon
        · cases hy
          exact Or.inr ⟨x, z, rfl, rfl, Relation.EqvGen.trans _ _ _ hxy hyz⟩

lemma card_quotient_optionRel {β : Type*} [Fintype β] (R : β → β → Prop) :
    letI := Classical.decRel (Relation.EqvGen (OptionRel R))
    letI := Classical.decRel (Relation.EqvGen R)
    Fintype.card (Quotient (Relation.EqvGen.setoid (OptionRel R))) =
      Fintype.card (Quotient (Relation.EqvGen.setoid R)) + 1 := by
  classical
  let sO := Relation.EqvGen.setoid (OptionRel R)
  let sR := Relation.EqvGen.setoid R
  let toFun : Quotient sO → Option (Quotient sR) :=
    Quotient.lift
      (fun o => match o with | none => none | some x => some (Quotient.mk sR x))
      (fun a b h => by
        rcases eqvGen_optionRel_iff h with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, hxy⟩
        · rfl
        · exact congrArg some (Quotient.sound hxy))
  let invFun : Option (Quotient sR) → Quotient sO := fun o =>
    match o with
    | none => Quotient.mk sO none
    | some q => Quotient.lift (fun x => Quotient.mk sO (some x))
        (fun x y hxy => Quotient.sound (eqvGen_optionRel_some_of hxy)) q
  have hleft : Function.LeftInverse invFun toFun := by
    intro q
    induction q using Quotient.ind with
    | _ o =>
        cases o <;> rfl
  have hright : Function.RightInverse invFun toFun := by
    intro o
    cases o with
    | none => rfl
    | some q =>
        induction q using Quotient.ind with
        | _ x => rfl
  rw [Fintype.card_congr ⟨toFun, invFun, hleft, hright⟩, Fintype.card_option]

lemma card_quotient_eq_add_one {α β : Type*} [Fintype α] [Fintype β]
    {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (f : α → Option β) (g : Option β → α)
    (hf : ∀ x y, R₁ x y → Relation.EqvGen (OptionRel R₂) (f x) (f y))
    (hg : ∀ x y, R₂ x y → Relation.EqvGen R₁ (g (some x)) (g (some y)))
    (hfg : ∀ x, Relation.EqvGen R₁ (g (f x)) x)
    (hgf : ∀ y, Relation.EqvGen (OptionRel R₂) (f (g y)) y) :
    letI := Classical.decRel (Relation.EqvGen R₁)
    letI := Classical.decRel (Relation.EqvGen R₂)
    Fintype.card (Quotient (Relation.EqvGen.setoid R₁)) =
      Fintype.card (Quotient (Relation.EqvGen.setoid R₂)) + 1 := by
  classical
  have hg' : ∀ a b, OptionRel R₂ a b → Relation.EqvGen R₁ (g a) (g b) := by
    intro a b hab
    cases hab with
    | some h => exact hg _ _ h
  have h1 := card_quotient_eq_of_eqvGen f g hf hg' hfg hgf
  have h2 := card_quotient_optionRel R₂
  omega

/-! ### Section 2: Laurent polynomial & state-sum splitting helpers -/

noncomputable def stateFactor (pos b : Bool) : LaurentPolynomial ℤ :=
  if b then
    if pos then T (-1) else T 1
  else
    if pos then T 1 else T (-1)

lemma stateWeight_eq_prod (w : List (ℕ × Bool)) (s : Fin w.length → Bool) :
    stateWeight w s = ∏ k : Fin w.length, stateFactor (w.get k).2 (s k) := rfl

lemma stateFactor_rii_ff (pos : Bool) :
    stateFactor pos false * stateFactor (!pos) false = 1 := by
  cases pos <;> simp only [stateFactor, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true, ← T_add] <;> norm_num

lemma stateFactor_rii_cancel (pos : Bool) :
    stateFactor pos false * stateFactor (!pos) true +
    stateFactor pos true * stateFactor (!pos) false +
    stateFactor pos true * stateFactor (!pos) true * loopVal = 0 := by
  cases pos <;> simp only [stateFactor, loopVal, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true, mul_sub, sub_mul, mul_neg, neg_mul, ← T_add] <;> norm_num <;> ring

lemma stateFactor_riii_cancel (pos : Bool) :
    stateFactor pos true * stateFactor pos false * stateFactor pos false +
    stateFactor pos false * stateFactor pos false * stateFactor pos true +
    stateFactor pos true * stateFactor pos false * stateFactor pos true * loopVal +
    stateFactor pos true * stateFactor pos true * stateFactor pos true =
    stateFactor pos false * stateFactor pos true * stateFactor pos false := by
  cases pos <;> simp only [stateFactor, loopVal, ↓reduceIte, Bool.false_eq_true,
    mul_sub, sub_mul, mul_neg, neg_mul, ← T_add] <;> norm_num <;> ring

lemma stateFactor_markov2 (pos : Bool) :
    stateFactor pos false * loopVal + stateFactor pos true =
      if pos then -(T 3) else -(T (-3)) := by
  cases pos <;> simp only [stateFactor, loopVal, ↓reduceIte, Bool.false_eq_true,
    mul_sub, sub_mul, mul_neg, neg_mul, ← T_add] <;> norm_num <;> ring

def splitIdxEquiv (a m b : ℕ) : Fin (a + m + b) ≃ Fin (a + b) ⊕ Fin m where
  toFun t :=
    if h1 : t.val < a then Sum.inl ⟨t.val, by omega⟩
    else if h2 : t.val < a + m then Sum.inr ⟨t.val - a, by omega⟩
    else Sum.inl ⟨t.val - m, by omega⟩
  invFun s :=
    match s with
    | Sum.inl t =>
        if h : t.val < a then ⟨t.val, by omega⟩
        else ⟨t.val + m, by omega⟩
    | Sum.inr r => ⟨a + r.val, by omega⟩
  left_inv t := by
    ext
    dsimp
    by_cases h1 : t.val < a
    · simp only [h1, ↓reduceDIte]
      rfl
    · by_cases h2 : t.val < a + m
      · simp only [h1, h2, ↓reduceDIte]; omega
      · simp only [h1, h2, ↓reduceDIte, show ¬ (t.val - m < a) by omega]; dsimp; omega
  right_inv s := by
    cases s with
    | inl t =>
        dsimp
        by_cases h : t.val < a
        · simp [h]
        · simp [h, show ¬ (t.val + m < a) by omega, show ¬ (t.val + m < a + m) by omega]
    | inr r =>
        dsimp
        simp [show ¬ (a + r.val < a) by omega, show a + r.val < a + m by omega]

def joinState (u mid v : List (ℕ × Bool))
    (s₀ : Fin (u ++ v).length → Bool) (b : Fin mid.length → Bool) :
    Fin (u ++ mid ++ v).length → Bool := fun t =>
  if h1 : t.val < u.length then s₀ ⟨t.val, by simp; omega⟩
  else if h2 : t.val < u.length + mid.length then b ⟨t.val - u.length, by omega⟩
  else s₀ ⟨t.val - mid.length, by
    have ht := t.isLt
    simp only [List.length_append] at ht ⊢
    omega⟩

def splitStateEquiv (u mid v : List (ℕ × Bool)) :
    (Fin (u ++ mid ++ v).length → Bool) ≃
      (Fin (u ++ v).length → Bool) × (Fin mid.length → Bool) := by
  have hlen1 : (u ++ mid ++ v).length = u.length + mid.length + v.length := by
    simp [List.length_append, Nat.add_assoc]
  have hlen2 : (u ++ v).length = u.length + v.length := by
    simp [List.length_append]
  refine (Equiv.arrowCongr (finCongr hlen1) (Equiv.refl Bool)).trans ?_
  refine (Equiv.arrowCongr (splitIdxEquiv u.length mid.length v.length) (Equiv.refl Bool)).trans ?_
  refine (Equiv.sumArrowEquivProdArrow _ _ _).trans ?_
  exact Equiv.prodCongr (Equiv.arrowCongr (finCongr hlen2.symm) (Equiv.refl Bool)) (Equiv.refl _)

lemma splitStateEquiv_symm_apply (u mid v : List (ℕ × Bool))
    (s₀ : Fin (u ++ v).length → Bool) (b : Fin mid.length → Bool) :
    (splitStateEquiv u mid v).symm (s₀, b) = joinState u mid v s₀ b := by
  funext t
  simp [splitStateEquiv, splitIdxEquiv, joinState]
  split_ifs <;> rfl

lemma list_get_append_mid_left (u mid v : List (ℕ × Bool)) (t : Fin (u ++ mid ++ v).length)
    (h1 : t.val < u.length) :
    (u ++ mid ++ v).get t = (u ++ v).get ⟨t.val, by simp; omega⟩ := by
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1,
    List.getElem_append_left h1]

lemma list_get_append_mid_center (u mid v : List (ℕ × Bool)) (t : Fin (u ++ mid ++ v).length)
    (h1 : ¬ t.val < u.length) (h2 : t.val < u.length + mid.length) :
    (u ++ mid ++ v).get t = mid.get ⟨t.val - u.length, by omega⟩ := by
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]

lemma list_get_append_mid_right (u mid v : List (ℕ × Bool)) (t : Fin (u ++ mid ++ v).length)
    (h2 : ¬ t.val < u.length + mid.length) :
    (u ++ mid ++ v).get t = (u ++ v).get ⟨t.val - mid.length, by
      have ht := t.isLt; simp only [List.length_append] at ht ⊢; omega⟩ := by
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by omega)]
  congr 1
  simp only [List.length_append]
  omega

lemma stateWeight_joinState (u mid v : List (ℕ × Bool))
    (s₀ : Fin (u ++ v).length → Bool) (b : Fin mid.length → Bool) :
    stateWeight (u ++ mid ++ v) (joinState u mid v s₀ b) =
      stateWeight (u ++ v) s₀ * ∏ r : Fin mid.length, stateFactor (mid.get r).2 (b r) := by
  rw [stateWeight_eq_prod, stateWeight_eq_prod]
  have hlen1 : (u ++ mid ++ v).length = u.length + mid.length + v.length := by
    simp [Nat.add_assoc]
  have hlen2 : (u ++ v).length = u.length + v.length := by simp
  let e : Fin (u ++ mid ++ v).length ≃ Fin (u ++ v).length ⊕ Fin mid.length :=
    (finCongr hlen1).trans ((splitIdxEquiv u.length mid.length v.length).trans
      (Equiv.sumCongr (finCongr hlen2.symm) (Equiv.refl _)))
  rw [Fintype.prod_equiv e _ (fun x => match x with
    | Sum.inl k => stateFactor ((u ++ v).get k).2 (s₀ k)
    | Sum.inr r => stateFactor (mid.get r).2 (b r))]
  · rw [Fintype.prod_sum_type]
  · intro t
    by_cases h1 : t.val < u.length
    · rw [list_get_append_mid_left u mid v t h1]
      simp [e, splitIdxEquiv, joinState, h1]
    · by_cases h2 : t.val < u.length + mid.length
      · rw [list_get_append_mid_center u mid v t h1 h2]
        simp [e, splitIdxEquiv, joinState, h1, h2]
      · rw [list_get_append_mid_right u mid v t h2]
        simp [e, splitIdxEquiv, joinState, h1, h2]

lemma kauffmanBracket_split (n : ℕ) (u mid v : List (ℕ × Bool)) :
    kauffmanBracket n (u ++ mid ++ v) =
      ∑ s₀ : Fin (u ++ v).length → Bool,
        stateWeight (u ++ v) s₀ *
          ∑ b : Fin mid.length → Bool,
            (∏ r : Fin mid.length, stateFactor (mid.get r).2 (b r)) *
              loopVal ^ numLoops n (u ++ mid ++ v) (joinState u mid v s₀ b) := by
  unfold kauffmanBracket
  rw [← Fintype.sum_equiv (splitStateEquiv u mid v).symm _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [splitStateEquiv_symm_apply, stateWeight_joinState, mul_assoc]

/-! ### Section 3: Helper lemmas for StateAdj paths -/

lemma stateAdj_vert {n : ℕ} {w : List (ℕ × Bool)} {s : Fin w.length → Bool}
    (k : Fin w.length) (j : Fin n) (hs : s k = false) :
    StateAdj n w s (k.castSucc, j) (k.succ, j) := by
  by_cases h1 : j.val = (w.get k).1
  · exact StateAdj.vertLeft k j hs h1
  · by_cases h2 : j.val = (w.get k).1 + 1
    · exact StateAdj.vertRight k j hs h2
    · exact StateAdj.pass k j h1 h2

lemma eqvGen_stateAdj_rel {n : ℕ} {w : List (ℕ × Bool)} {s : Fin w.length → Bool}
    {x y : Fin (w.length + 1) × Fin n} (h : StateAdj n w s x y) :
    Relation.EqvGen (StateAdj n w s) x y :=
  Relation.EqvGen.rel x y h

lemma validBraid_get {n : ℕ} {w : List (ℕ × Bool)} (hw : ValidBraid n w) (k : Fin w.length) :
    (w.get k).1 + 1 < n :=
  hw (w.get k) (List.get_mem w k)

lemma joinState_left {u mid v : List (ℕ × Bool)}
    (s₀ : Fin (u ++ v).length → Bool) (b : Fin mid.length → Bool)
    (t : Fin (u ++ mid ++ v).length) (h1 : t.val < u.length) :
    joinState u mid v s₀ b t = s₀ ⟨t.val, by simp; omega⟩ := by
  simp [joinState, h1]

lemma joinState_mid {u mid v : List (ℕ × Bool)}
    (s₀ : Fin (u ++ v).length → Bool) (b : Fin mid.length → Bool)
    (t : Fin (u ++ mid ++ v).length) (h1 : ¬ t.val < u.length) (h2 : t.val < u.length + mid.length) :
    joinState u mid v s₀ b t = b ⟨t.val - u.length, by omega⟩ := by
  simp [joinState, h1, h2]

lemma joinState_right {u mid v : List (ℕ × Bool)}
    (s₀ : Fin (u ++ v).length → Bool) (b : Fin mid.length → Bool)
    (t : Fin (u ++ mid ++ v).length) (h2 : ¬ t.val < u.length + mid.length) :
    joinState u mid v s₀ b t = s₀ ⟨t.val - mid.length, by
      have ht := t.isLt; simp only [List.length_append] at ht ⊢; omega⟩ := by
  have h1 : ¬ t.val < u.length := by omega
  simp [joinState, h1, h2]

/-! ### Section 4: Reidemeister II and square-of-generator graph lemmas -/

def bool2 (b₀ b₁ : Bool) : Fin 2 → Bool := fun r => if r.val = 0 then b₀ else b₁

lemma numLoops_rii_ff (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (p₁ p₂ : Bool)
    (s₀ : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [(i, p₁), (i, p₂)] ++ v) (joinState u [(i, p₁), (i, p₂)] v s₀ (bool2 false false)) =
      numLoops n (u ++ v) s₀ := by
  unfold numLoops
  let mid : List (ℕ × Bool) := [(i, p₁), (i, p₂)]
  let w := u ++ mid ++ v
  let w₀ := u ++ v
  let s := joinState u mid v s₀ (bool2 false false)
  have hlen : w.length = w₀.length + 2 := by simp [w, w₀, mid]; omega
  let f : Fin (w.length + 1) × Fin n → Fin (w₀.length + 1) × Fin n := fun ⟨t, j⟩ =>
    if h1 : t.val ≤ u.length then (⟨t.val, by simp [w₀]; omega⟩, j)
    else if h2 : t.val ≤ u.length + 2 then (⟨u.length, by simp [w₀]⟩, j)
    else (⟨t.val - 2, by omega⟩, j)
  let g : Fin (w₀.length + 1) × Fin n → Fin (w.length + 1) × Fin n := fun ⟨t, j⟩ =>
    if h1 : t.val ≤ u.length then (⟨t.val, by simp [w, mid]; omega⟩, j)
    else (⟨t.val + 2, by omega⟩, j)
  have hstep1 : ∀ j : Fin n, StateAdj n w s (⟨u.length, by simp [w, mid]⟩, j)
      (⟨u.length + 1, by simp [w, mid]⟩, j) := by
    intro j
    have hs : s ⟨u.length, by simp [w, mid]⟩ = false := by
      dsimp only [s]; rw [joinState_mid _ _ _ (by dsimp; omega) (by dsimp; simp [mid])]; simp [bool2]
    exact stateAdj_vert ⟨u.length, by simp [w, mid]⟩ j hs
  have hstep2 : ∀ j : Fin n, StateAdj n w s (⟨u.length + 1, by simp [w, mid]⟩, j)
      (⟨u.length + 2, by simp [w, mid]⟩, j) := by
    intro j
    have hs : s ⟨u.length + 1, by simp [w, mid]⟩ = false := by
      dsimp only [s]; rw [joinState_mid _ _ _ (by dsimp; omega) (by dsimp; simp [mid])]; simp [bool2]
    exact stateAdj_vert ⟨u.length + 1, by simp [w, mid]⟩ j hs
  have hf_mid_c : ∀ (t : Fin w.length) (_ : ¬ t.val < u.length) (_ : t.val < u.length + 2) (j : Fin n),
      f (t.castSucc, j) = (⟨u.length, by simp [w₀]⟩, j) := by
    intro t hu hm j
    dsimp [f]
    by_cases h1 : t.val ≤ u.length
    · simp [h1]; omega
    · simp [h1, show t.val ≤ u.length + 2 by omega]
  have hf_mid_s : ∀ (t : Fin w.length) (_ : ¬ t.val < u.length) (_ : t.val < u.length + 2) (j : Fin n),
      f (t.succ, j) = (⟨u.length, by simp [w₀]⟩, j) := by
    intro t hu hm j
    dsimp [f]
    simp [show ¬ (t.val + 1 ≤ u.length) by omega, show t.val + 1 ≤ u.length + 2 by omega]
  have hf_right_c : ∀ (t : Fin w.length) (_ : ¬ t.val < u.length + 2) (j : Fin n),
      f (t.castSucc, j) = (⟨t.val - 2, by have := t.isLt; omega⟩, j) := by
    intro t hm j
    dsimp [f]
    by_cases h2 : t.val ≤ u.length + 2
    · simp [show ¬ (t.val ≤ u.length) by omega, h2]; omega
    · simp [show ¬ (t.val ≤ u.length) by omega, h2]
  have hf_right_s : ∀ (t : Fin w.length) (_ : ¬ t.val < u.length + 2) (j : Fin n),
      f (t.succ, j) = (⟨t.val - 2 + 1, by have := t.isLt; omega⟩, j) := by
    intro t hm j
    dsimp [f]
    simp [show ¬ (t.val + 1 ≤ u.length) by omega, show ¬ (t.val + 1 ≤ u.length + 2) by omega]
    omega
  have hg_right_c : ∀ (t : Fin w₀.length) (_ : ¬ t.val < u.length) (j : Fin n),
      Relation.EqvGen (StateAdj n w s) (g (t.castSucc, j))
        (⟨t.val + 2, by have := t.isLt; omega⟩, j) := by
    intro t hu j
    dsimp [g]
    by_cases hle : t.val ≤ u.length
    · simp only [hle, ↓reduceDIte]
      have heq : t.val = u.length := by omega
      have h1eq : (⟨t.val, by simp [w, mid]; omega⟩ : Fin (w.length + 1)) =
          ⟨u.length, by simp [w, mid]⟩ := by ext; exact heq
      have h2eq : (⟨t.val + 2, by have := t.isLt; omega⟩ : Fin (w.length + 1)) =
          ⟨u.length + 2, by simp [w, mid]⟩ := by ext; dsimp; omega
      rw [h1eq, h2eq]
      exact Relation.EqvGen.trans _ _ _ (eqvGen_stateAdj_rel (hstep1 j))
        (eqvGen_stateAdj_rel (hstep2 j))
    · simp only [hle, ↓reduceDIte]; exact Relation.EqvGen.refl _
  have hg_right_s : ∀ (t : Fin w₀.length) (_ : ¬ t.val < u.length) (j : Fin n),
      g (t.succ, j) = (⟨t.val + 2 + 1, by have := t.isLt; omega⟩, j) := by
    intro t hu j
    dsimp [g]
    simp [show ¬ (t.val + 1 ≤ u.length) by omega]
  change (letI := Classical.decRel (Relation.EqvGen (StateAdj n w s))
    Fintype.card (Quotient (Relation.EqvGen.setoid (StateAdj n w s)))) =
    (letI := Classical.decRel (Relation.EqvGen (StateAdj n w₀ s₀))
    Fintype.card (Quotient (Relation.EqvGen.setoid (StateAdj n w₀ s₀))))
  apply card_quotient_eq_of_eqvGen f g
  · intro x y hxy
    cases hxy with
    | pass t j h1 h2 =>
        by_cases hu : t.val < u.length
        · have ht1 : f (t.castSucc, j) = (⟨t.val, by simp [w₀]; omega⟩, j) := by
            simp [f, Nat.le_of_lt hu]
          have ht2 : f (t.succ, j) = (⟨t.val + 1, by simp [w₀]; omega⟩, j) := by
            simp [f, hu]
          rw [ht1, ht2]
          have hg := list_get_append_mid_left u mid v t hu
          rw [hg] at h1 h2
          exact eqvGen_stateAdj_rel (StateAdj.pass ⟨t.val, by simp [w₀]; omega⟩ j h1 h2)
        · by_cases hm : t.val < u.length + 2
          · rw [hf_mid_c t hu hm j, hf_mid_s t hu hm j]
            exact Relation.EqvGen.refl _
          · rw [hf_right_c t hm j, hf_right_s t hm j]
            have hg := list_get_append_mid_right u mid v t (by simp [mid]; omega)
            rw [hg] at h1 h2
            exact eqvGen_stateAdj_rel (StateAdj.pass (w := w₀) ⟨t.val - 2, by have := t.isLt; omega⟩ j h1 h2)
    | vertLeft t j hs hj =>
        by_cases hu : t.val < u.length
        · have ht1 : f (t.castSucc, j) = (⟨t.val, by simp [w₀]; omega⟩, j) := by
            simp [f, Nat.le_of_lt hu]
          have ht2 : f (t.succ, j) = (⟨t.val + 1, by simp [w₀]; omega⟩, j) := by
            simp [f, hu]
          rw [ht1, ht2]
          dsimp only [s] at hs
          rw [joinState_left _ _ t hu] at hs
          rw [list_get_append_mid_left u mid v t hu] at hj
          exact eqvGen_stateAdj_rel (StateAdj.vertLeft ⟨t.val, by simp [w₀]; omega⟩ j hs hj)
        · by_cases hm : t.val < u.length + 2
          · rw [hf_mid_c t hu hm j, hf_mid_s t hu hm j]
            exact Relation.EqvGen.refl _
          · rw [hf_right_c t hm j, hf_right_s t hm j]
            dsimp only [s] at hs
            rw [joinState_right _ _ t (by simp [mid]; omega)] at hs
            rw [list_get_append_mid_right u mid v t (by simp [mid]; omega)] at hj
            exact eqvGen_stateAdj_rel (StateAdj.vertLeft (w := w₀) ⟨t.val - 2, by have := t.isLt; omega⟩ j hs hj)
    | vertRight t j hs hj =>
        by_cases hu : t.val < u.length
        · have ht1 : f (t.castSucc, j) = (⟨t.val, by simp [w₀]; omega⟩, j) := by
            simp [f, Nat.le_of_lt hu]
          have ht2 : f (t.succ, j) = (⟨t.val + 1, by simp [w₀]; omega⟩, j) := by
            simp [f, hu]
          rw [ht1, ht2]
          dsimp only [s] at hs
          rw [joinState_left _ _ t hu] at hs
          rw [list_get_append_mid_left u mid v t hu] at hj
          exact eqvGen_stateAdj_rel (StateAdj.vertRight ⟨t.val, by simp [w₀]; omega⟩ j hs hj)
        · by_cases hm : t.val < u.length + 2
          · rw [hf_mid_c t hu hm j, hf_mid_s t hu hm j]
            exact Relation.EqvGen.refl _
          · rw [hf_right_c t hm j, hf_right_s t hm j]
            dsimp only [s] at hs
            rw [joinState_right _ _ t (by simp [mid]; omega)] at hs
            rw [list_get_append_mid_right u mid v t (by simp [mid]; omega)] at hj
            exact eqvGen_stateAdj_rel (StateAdj.vertRight (w := w₀) ⟨t.val - 2, by have := t.isLt; omega⟩ j hs hj)
    | cup t j₁ j₂ hs h1 h2 =>
        by_cases hu : t.val < u.length
        · have ht1 : f (t.castSucc, j₁) = (⟨t.val, by simp [w₀]; omega⟩, j₁) := by
            simp [f, Nat.le_of_lt hu]
          have ht2 : f (t.castSucc, j₂) = (⟨t.val, by simp [w₀]; omega⟩, j₂) := by
            simp [f, Nat.le_of_lt hu]
          rw [ht1, ht2]
          dsimp only [s] at hs
          rw [joinState_left _ _ t hu] at hs
          rw [list_get_append_mid_left u mid v t hu] at h1 h2
          exact eqvGen_stateAdj_rel (StateAdj.cup ⟨t.val, by simp [w₀]; omega⟩ j₁ j₂ hs h1 h2)
        · by_cases hm : t.val < u.length + 2
          · dsimp only [s] at hs
            rw [joinState_mid _ _ t hu (by simp [mid]; omega)] at hs
            simp [bool2] at hs
          · rw [hf_right_c t hm j₁, hf_right_c t hm j₂]
            dsimp only [s] at hs
            rw [joinState_right _ _ t (by simp [mid]; omega)] at hs
            rw [list_get_append_mid_right u mid v t (by simp [mid]; omega)] at h1 h2
            exact eqvGen_stateAdj_rel (StateAdj.cup (w := w₀) ⟨t.val - 2, by have := t.isLt; omega⟩ j₁ j₂ hs h1 h2)
    | cap t j₁ j₂ hs h1 h2 =>
        by_cases hu : t.val < u.length
        · have ht1 : f (t.succ, j₁) = (⟨t.val + 1, by simp [w₀]; omega⟩, j₁) := by
            simp [f, hu]
          have ht2 : f (t.succ, j₂) = (⟨t.val + 1, by simp [w₀]; omega⟩, j₂) := by
            simp [f, hu]
          rw [ht1, ht2]
          dsimp only [s] at hs
          rw [joinState_left _ _ t hu] at hs
          rw [list_get_append_mid_left u mid v t hu] at h1 h2
          exact eqvGen_stateAdj_rel (StateAdj.cap ⟨t.val, by simp [w₀]; omega⟩ j₁ j₂ hs h1 h2)
        · by_cases hm : t.val < u.length + 2
          · dsimp only [s] at hs
            rw [joinState_mid _ _ t hu (by simp [mid]; omega)] at hs
            simp [bool2] at hs
          · rw [hf_right_s t hm j₁, hf_right_s t hm j₂]
            dsimp only [s] at hs
            rw [joinState_right _ _ t (by simp [mid]; omega)] at hs
            rw [list_get_append_mid_right u mid v t (by simp [mid]; omega)] at h1 h2
            exact eqvGen_stateAdj_rel (StateAdj.cap (w := w₀) ⟨t.val - 2, by have := t.isLt; omega⟩ j₁ j₂ hs h1 h2)
    | close j =>
        have ht1 : f (⟨0, Nat.zero_lt_succ w.length⟩, j) = (⟨0, Nat.zero_lt_succ w₀.length⟩, j) := by
          simp [f]
        have ht2 : f (⟨w.length, Nat.lt_succ_self w.length⟩, j) =
            (⟨w₀.length, Nat.lt_succ_self w₀.length⟩, j) := by
          dsimp [f]
          have h1 : ¬ (w.length ≤ u.length) := by simp [w, mid]
          by_cases h2 : w.length ≤ u.length + 2
          · simp [h1, h2]; simp [w, w₀, mid] at h2 ⊢; omega
          · simp [h1, h2]; omega
        rw [ht1, ht2]
        exact eqvGen_stateAdj_rel (StateAdj.close j)
  · intro x y hxy
    cases hxy with
    | pass t j h1 h2 =>
        by_cases hu : t.val < u.length
        · have ht1 : g (t.castSucc, j) = (⟨t.val, by simp [w, mid]; omega⟩, j) := by
            simp [g, Nat.le_of_lt hu]
          have ht2 : g (t.succ, j) = (⟨t.val + 1, by simp [w, mid]; omega⟩, j) := by
            simp [g, hu]
          rw [ht1, ht2]
          have hg := list_get_append_mid_left u mid v ⟨t.val, by simp [w, mid]; omega⟩ hu
          rw [← hg] at h1 h2
          exact eqvGen_stateAdj_rel (StateAdj.pass ⟨t.val, by simp [w, mid]; omega⟩ j h1 h2)
        · rw [hg_right_s t hu j]
          refine Relation.EqvGen.trans _ _ _ (hg_right_c t hu j) ?_
          have hlt : t.val + 2 < (u ++ mid ++ v).length := by have := t.isLt; simp [w₀, mid] at *; omega
          have hg := list_get_append_mid_right u mid v ⟨t.val + 2, hlt⟩ (by dsimp only; simp only [mid, List.length_cons, List.length_nil]; omega)
          have hg' : w.get ⟨t.val + 2, hlt⟩ = w₀.get t := by
            rw [hg]; congr 1
          rw [← hg'] at h1 h2
          exact eqvGen_stateAdj_rel (StateAdj.pass (w := w) ⟨t.val + 2, hlt⟩ j h1 h2)
    | vertLeft t j hs hj =>
        by_cases hu : t.val < u.length
        · have ht1 : g (t.castSucc, j) = (⟨t.val, by simp [w, mid]; omega⟩, j) := by
            simp [g, Nat.le_of_lt hu]
          have ht2 : g (t.succ, j) = (⟨t.val + 1, by simp [w, mid]; omega⟩, j) := by
            simp [g, hu]
          rw [ht1, ht2]
          have hs' : s ⟨t.val, by simp [w, mid]; omega⟩ = false := by
            dsimp only [s]; rw [joinState_left _ _ _ (by dsimp; exact hu)]; exact hs
          have hg := list_get_append_mid_left u mid v ⟨t.val, by simp [w, mid]; omega⟩ hu
          rw [← hg] at hj
          exact eqvGen_stateAdj_rel (StateAdj.vertLeft ⟨t.val, by simp [w, mid]; omega⟩ j hs' hj)
        · rw [hg_right_s t hu j]
          refine Relation.EqvGen.trans _ _ _ (hg_right_c t hu j) ?_
          have hlt : t.val + 2 < (u ++ mid ++ v).length := by have := t.isLt; simp [w₀, mid] at *; omega
          have hs' : s ⟨t.val + 2, hlt⟩ = false := by
            dsimp only [s]; rw [joinState_right _ _ _ (by dsimp only; simp only [mid, List.length_cons, List.length_nil]; omega)]
            convert hs using 2; apply Fin.ext; dsimp; simp [mid]
          have hg := list_get_append_mid_right u mid v ⟨t.val + 2, hlt⟩ (by dsimp only; simp only [mid, List.length_cons, List.length_nil]; omega)
          have hg' : w.get ⟨t.val + 2, hlt⟩ = w₀.get t := by
            rw [hg]; congr 1
          rw [← hg'] at hj
          exact eqvGen_stateAdj_rel (StateAdj.vertLeft (w := w) ⟨t.val + 2, hlt⟩ j hs' hj)
    | vertRight t j hs hj =>
        by_cases hu : t.val < u.length
        · have ht1 : g (t.castSucc, j) = (⟨t.val, by simp [w, mid]; omega⟩, j) := by
            simp [g, Nat.le_of_lt hu]
          have ht2 : g (t.succ, j) = (⟨t.val + 1, by simp [w, mid]; omega⟩, j) := by
            simp [g, hu]
          rw [ht1, ht2]
          have hs' : s ⟨t.val, by simp [w, mid]; omega⟩ = false := by
            dsimp only [s]; rw [joinState_left _ _ _ (by dsimp; exact hu)]; exact hs
          have hg := list_get_append_mid_left u mid v ⟨t.val, by simp [w, mid]; omega⟩ hu
          rw [← hg] at hj
          exact eqvGen_stateAdj_rel (StateAdj.vertRight ⟨t.val, by simp [w, mid]; omega⟩ j hs' hj)
        · rw [hg_right_s t hu j]
          refine Relation.EqvGen.trans _ _ _ (hg_right_c t hu j) ?_
          have hlt : t.val + 2 < (u ++ mid ++ v).length := by have := t.isLt; simp [w₀, mid] at *; omega
          have hs' : s ⟨t.val + 2, hlt⟩ = false := by
            dsimp only [s]; rw [joinState_right _ _ _ (by dsimp only; simp only [mid, List.length_cons, List.length_nil]; omega)]
            convert hs using 2; apply Fin.ext; dsimp; simp [mid]
          have hg := list_get_append_mid_right u mid v ⟨t.val + 2, hlt⟩ (by dsimp only; simp only [mid, List.length_cons, List.length_nil]; omega)
          have hg' : w.get ⟨t.val + 2, hlt⟩ = w₀.get t := by
            rw [hg]; congr 1
          rw [← hg'] at hj
          exact eqvGen_stateAdj_rel (StateAdj.vertRight (w := w) ⟨t.val + 2, hlt⟩ j hs' hj)
    | cup t j₁ j₂ hs h1 h2 =>
        by_cases hu : t.val < u.length
        · have ht1 : g (t.castSucc, j₁) = (⟨t.val, by simp [w, mid]; omega⟩, j₁) := by
            simp [g, Nat.le_of_lt hu]
          have ht2 : g (t.castSucc, j₂) = (⟨t.val, by simp [w, mid]; omega⟩, j₂) := by
            simp [g, Nat.le_of_lt hu]
          rw [ht1, ht2]
          have hs' : s ⟨t.val, by simp [w, mid]; omega⟩ = true := by
            dsimp only [s]; rw [joinState_left _ _ _ (by dsimp; exact hu)]; exact hs
          have hg := list_get_append_mid_left u mid v ⟨t.val, by simp [w, mid]; omega⟩ hu
          rw [← hg] at h1 h2
          exact eqvGen_stateAdj_rel (StateAdj.cup ⟨t.val, by simp [w, mid]; omega⟩ j₁ j₂ hs' h1 h2)
        · refine Relation.EqvGen.trans _ _ _ (hg_right_c t hu j₁) (Relation.EqvGen.trans _ _ _ ?_
            (Relation.EqvGen.symm _ _ (hg_right_c t hu j₂)))
          have hlt : t.val + 2 < (u ++ mid ++ v).length := by have := t.isLt; simp [w₀, mid] at *; omega
          have hs' : s ⟨t.val + 2, hlt⟩ = true := by
            dsimp only [s]; rw [joinState_right _ _ _ (by dsimp only; simp only [mid, List.length_cons, List.length_nil]; omega)]
            convert hs using 2; apply Fin.ext; dsimp; simp [mid]
          have hg := list_get_append_mid_right u mid v ⟨t.val + 2, hlt⟩ (by dsimp only; simp only [mid, List.length_cons, List.length_nil]; omega)
          have hg' : w.get ⟨t.val + 2, hlt⟩ = w₀.get t := by
            rw [hg]; congr 1
          rw [← hg'] at h1 h2
          exact eqvGen_stateAdj_rel (StateAdj.cup (w := w) ⟨t.val + 2, hlt⟩ j₁ j₂ hs' h1 h2)
    | cap t j₁ j₂ hs h1 h2 =>
        by_cases hu : t.val < u.length
        · have ht1 : g (t.succ, j₁) = (⟨t.val + 1, by simp [w, mid]; omega⟩, j₁) := by
            simp [g, hu]
          have ht2 : g (t.succ, j₂) = (⟨t.val + 1, by simp [w, mid]; omega⟩, j₂) := by
            simp [g, hu]
          rw [ht1, ht2]
          have hs' : s ⟨t.val, by simp [w, mid]; omega⟩ = true := by
            dsimp only [s]; rw [joinState_left _ _ _ (by dsimp; exact hu)]; exact hs
          have hg := list_get_append_mid_left u mid v ⟨t.val, by simp [w, mid]; omega⟩ hu
          rw [← hg] at h1 h2
          exact eqvGen_stateAdj_rel (StateAdj.cap ⟨t.val, by simp [w, mid]; omega⟩ j₁ j₂ hs' h1 h2)
        · rw [hg_right_s t hu j₁, hg_right_s t hu j₂]
          have hlt : t.val + 2 < (u ++ mid ++ v).length := by have := t.isLt; simp [w₀, mid] at *; omega
          have hs' : s ⟨t.val + 2, hlt⟩ = true := by
            dsimp only [s]; rw [joinState_right _ _ _ (by dsimp only; simp only [mid, List.length_cons, List.length_nil]; omega)]
            convert hs using 2; apply Fin.ext; dsimp; simp [mid]
          have hg := list_get_append_mid_right u mid v ⟨t.val + 2, hlt⟩ (by dsimp only; simp only [mid, List.length_cons, List.length_nil]; omega)
          have hg' : w.get ⟨t.val + 2, hlt⟩ = w₀.get t := by
            rw [hg]; congr 1
          rw [← hg'] at h1 h2
          exact eqvGen_stateAdj_rel (StateAdj.cap (w := w) ⟨t.val + 2, hlt⟩ j₁ j₂ hs' h1 h2)
    | close j =>
        have ht1 : g (⟨0, Nat.zero_lt_succ w₀.length⟩, j) = (⟨0, Nat.zero_lt_succ w.length⟩, j) := by
          simp [g]
        rw [ht1]
        have ht2 : Relation.EqvGen (StateAdj n w s) (g (⟨w₀.length, Nat.lt_succ_self w₀.length⟩, j))
            (⟨w.length, Nat.lt_succ_self w.length⟩, j) := by
          dsimp [g]
          by_cases hle : w₀.length ≤ u.length
          · simp only [hle, ↓reduceDIte]
            have heq : w₀.length = u.length := by simp [w₀] at hle ⊢; omega
            have h1eq : (⟨w₀.length, by simp [w, mid]; omega⟩ : Fin (w.length + 1)) =
                ⟨u.length, by simp [w, mid]⟩ := by ext; exact heq
            have h2eq : (⟨w.length, Nat.lt_succ_self w.length⟩ : Fin (w.length + 1)) =
                ⟨u.length + 2, by simp [w, mid]⟩ := by ext; dsimp; omega
            rw [h1eq, h2eq]
            exact Relation.EqvGen.trans _ _ _ (eqvGen_stateAdj_rel (hstep1 j))
              (eqvGen_stateAdj_rel (hstep2 j))
          · simp only [hle, ↓reduceDIte]
            have : (⟨w₀.length + 2, by omega⟩ : Fin (w.length + 1)) =
                ⟨w.length, Nat.lt_succ_self w.length⟩ := by ext; dsimp; omega
            rw [this]
            exact Relation.EqvGen.refl _
        exact Relation.EqvGen.trans _ _ _ (eqvGen_stateAdj_rel (StateAdj.close j))
          (Relation.EqvGen.symm _ _ ht2)
  · rintro ⟨t, j⟩
    dsimp [f, g]
    by_cases h1 : t.val ≤ u.length
    · simp only [h1, ↓reduceDIte]; exact Relation.EqvGen.refl _
    · by_cases h2 : t.val ≤ u.length + 2
      · simp [h1, h2]
        change Relation.EqvGen (StateAdj n w s) (⟨u.length, by simp [w, mid]⟩, j) (t, j)
        have ht : t.val = u.length + 1 ∨ t.val = u.length + 2 := by omega
        rcases ht with ht | ht
        · have hteq : t = ⟨u.length + 1, by simp [w, mid]⟩ := by ext; exact ht
          rw [hteq]
          exact eqvGen_stateAdj_rel (hstep1 j)
        · have hteq : t = ⟨u.length + 2, by simp [w, mid]⟩ := by ext; exact ht
          rw [hteq]
          exact Relation.EqvGen.trans _ _ _ (eqvGen_stateAdj_rel (hstep1 j))
            (eqvGen_stateAdj_rel (hstep2 j))
      · simp [h1, h2, show ¬ (t.val - 2 ≤ u.length) by omega]
        have : (⟨t.val - 2 + 2, by omega⟩ : Fin (w.length + 1)) = t := by ext; dsimp; omega
        rw [this]
        exact Relation.EqvGen.refl _
  · rintro ⟨t, j⟩
    dsimp [f, g]
    by_cases h1 : t.val ≤ u.length
    · simp [h1]; exact Relation.EqvGen.refl _
    · simp [h1, show ¬ (t.val + 2 ≤ u.length) by omega,
        show ¬ (t.val + 2 ≤ u.length + 2) by omega]
      exact Relation.EqvGen.refl _

/-! ### Section 4b: Local preservation helper for same-length middle blocks -/

lemma stateAdj_mid_pass {n : ℕ} {u mid v : List (ℕ × Bool)}
    {s₀ : Fin (u ++ v).length → Bool} {b : Fin mid.length → Bool}
    (r : Fin mid.length) (j : Fin n)
    (h1 : j.val ≠ (mid.get r).1) (h2 : j.val ≠ (mid.get r).1 + 1) :
    StateAdj n (u ++ mid ++ v) (joinState u mid v s₀ b)
      (⟨u.length + r.val, by simp; omega⟩, j)
      (⟨u.length + r.val + 1, by simp; omega⟩, j) := by
  let t : Fin (u ++ mid ++ v).length := ⟨u.length + r.val, by simp; omega⟩
  have hget : (u ++ mid ++ v).get t = mid.get r := by
    rw [list_get_append_mid_center u mid v t (by dsimp [t]; omega) (by dsimp [t]; omega)]
    congr 1; ext; dsimp [t]; omega
  rw [← hget] at h1 h2
  exact StateAdj.pass t j h1 h2

lemma stateAdj_mid_vert {n : ℕ} {u mid v : List (ℕ × Bool)}
    {s₀ : Fin (u ++ v).length → Bool} {b : Fin mid.length → Bool}
    (r : Fin mid.length) (j : Fin n) (hb : b r = false) :
    StateAdj n (u ++ mid ++ v) (joinState u mid v s₀ b)
      (⟨u.length + r.val, by simp; omega⟩, j)
      (⟨u.length + r.val + 1, by simp; omega⟩, j) := by
  let t : Fin (u ++ mid ++ v).length := ⟨u.length + r.val, by simp; omega⟩
  have hs : joinState u mid v s₀ b t = false := by
    rw [joinState_mid _ _ t (by dsimp [t]; omega) (by dsimp [t]; omega)]
    convert hb using 1; congr 1; ext; dsimp [t]; omega
  exact stateAdj_vert t j hs

lemma stateAdj_mid_cup {n : ℕ} {u mid v : List (ℕ × Bool)}
    {s₀ : Fin (u ++ v).length → Bool} {b : Fin mid.length → Bool}
    (r : Fin mid.length) (j₁ j₂ : Fin n) (hb : b r = true)
    (h1 : j₁.val = (mid.get r).1) (h2 : j₂.val = (mid.get r).1 + 1) :
    StateAdj n (u ++ mid ++ v) (joinState u mid v s₀ b)
      (⟨u.length + r.val, by simp; omega⟩, j₁)
      (⟨u.length + r.val, by simp; omega⟩, j₂) := by
  let t : Fin (u ++ mid ++ v).length := ⟨u.length + r.val, by simp; omega⟩
  have hs : joinState u mid v s₀ b t = true := by
    rw [joinState_mid _ _ t (by dsimp [t]; omega) (by dsimp [t]; omega)]
    convert hb using 1; congr 1; ext; dsimp [t]; omega
  have hget : (u ++ mid ++ v).get t = mid.get r := by
    rw [list_get_append_mid_center u mid v t (by dsimp [t]; omega) (by dsimp [t]; omega)]
    congr 1; ext; dsimp [t]; omega
  rw [← hget] at h1 h2
  exact StateAdj.cup t j₁ j₂ hs h1 h2

lemma stateAdj_mid_cap {n : ℕ} {u mid v : List (ℕ × Bool)}
    {s₀ : Fin (u ++ v).length → Bool} {b : Fin mid.length → Bool}
    (r : Fin mid.length) (j₁ j₂ : Fin n) (hb : b r = true)
    (h1 : j₁.val = (mid.get r).1) (h2 : j₂.val = (mid.get r).1 + 1) :
    StateAdj n (u ++ mid ++ v) (joinState u mid v s₀ b)
      (⟨u.length + r.val + 1, by simp; omega⟩, j₁)
      (⟨u.length + r.val + 1, by simp; omega⟩, j₂) := by
  let t : Fin (u ++ mid ++ v).length := ⟨u.length + r.val, by simp; omega⟩
  have hs : joinState u mid v s₀ b t = true := by
    rw [joinState_mid _ _ t (by dsimp [t]; omega) (by dsimp [t]; omega)]
    convert hb using 1; congr 1; ext; dsimp [t]; omega
  have hget : (u ++ mid ++ v).get t = mid.get r := by
    rw [list_get_append_mid_center u mid v t (by dsimp [t]; omega) (by dsimp [t]; omega)]
    congr 1; ext; dsimp [t]; omega
  rw [← hget] at h1 h2
  exact StateAdj.cap t j₁ j₂ hs h1 h2

lemma local_stateAdj_preserved {n : ℕ} {u mid₁ mid₂ v : List (ℕ × Bool)}
    (hm : mid₁.length = mid₂.length)
    (s₀ : Fin (u ++ v).length → Bool)
    (b₁ : Fin mid₁.length → Bool) (b₂ : Fin mid₂.length → Bool)
    {β : Type*} {R₂ : β → β → Prop}
    (emb : Fin ((u ++ mid₂ ++ v).length + 1) × Fin n → β)
    (hemb : ∀ x y, StateAdj n (u ++ mid₂ ++ v) (joinState u mid₂ v s₀ b₂) x y →
      Relation.EqvGen R₂ (emb x) (emb y))
    (f : Fin ((u ++ mid₁ ++ v).length + 1) × Fin n → β)
    (hf_ext : ∀ (t : Fin ((u ++ mid₁ ++ v).length + 1)) (j : Fin n),
      (t.val ≤ u.length ∨ u.length + mid₁.length ≤ t.val) →
      f (t, j) = emb (⟨t.val, by have ht := t.isLt; simp only [List.length_append] at ht ⊢; omega⟩, j))
    (hpass : ∀ (r : Fin mid₁.length) (j : Fin n),
      j.val ≠ (mid₁.get r).1 → j.val ≠ (mid₁.get r).1 + 1 →
      Relation.EqvGen R₂
        (f (⟨u.length + r.val, by simp; omega⟩, j))
        (f (⟨u.length + r.val + 1, by simp; omega⟩, j)))
    (hvert : ∀ (r : Fin mid₁.length) (j : Fin n),
      b₁ r = false → (j.val = (mid₁.get r).1 ∨ j.val = (mid₁.get r).1 + 1) →
      Relation.EqvGen R₂
        (f (⟨u.length + r.val, by simp; omega⟩, j))
        (f (⟨u.length + r.val + 1, by simp; omega⟩, j)))
    (hcup : ∀ (r : Fin mid₁.length) (j₁ j₂ : Fin n),
      b₁ r = true → j₁.val = (mid₁.get r).1 → j₂.val = (mid₁.get r).1 + 1 →
      Relation.EqvGen R₂
        (f (⟨u.length + r.val, by simp; omega⟩, j₁))
        (f (⟨u.length + r.val, by simp; omega⟩, j₂)))
    (hcap : ∀ (r : Fin mid₁.length) (j₁ j₂ : Fin n),
      b₁ r = true → j₁.val = (mid₁.get r).1 → j₂.val = (mid₁.get r).1 + 1 →
      Relation.EqvGen R₂
        (f (⟨u.length + r.val + 1, by simp; omega⟩, j₁))
        (f (⟨u.length + r.val + 1, by simp; omega⟩, j₂))) :
    ∀ x y, StateAdj n (u ++ mid₁ ++ v) (joinState u mid₁ v s₀ b₁) x y →
      Relation.EqvGen R₂ (f x) (f y) := by
  have hlen : (u ++ mid₁ ++ v).length = (u ++ mid₂ ++ v).length := by simp [hm]
  have hget_left : ∀ (t : Fin (u ++ mid₁ ++ v).length) (hu : t.val < u.length),
      (u ++ mid₁ ++ v).get t = (u ++ mid₂ ++ v).get ⟨t.val, by omega⟩ := by
    intro t hu
    rw [list_get_append_mid_left u mid₁ v t hu, list_get_append_mid_left u mid₂ v ⟨t.val, by omega⟩ hu]
  have hget_right : ∀ (t : Fin (u ++ mid₁ ++ v).length) (hmid : ¬ t.val < u.length + mid₁.length),
      (u ++ mid₁ ++ v).get t = (u ++ mid₂ ++ v).get ⟨t.val, by omega⟩ := by
    intro t hmid
    rw [list_get_append_mid_right u mid₁ v t hmid,
      list_get_append_mid_right u mid₂ v ⟨t.val, by omega⟩ (by dsimp; omega)]
    congr 1; ext; dsimp; omega
  have hjs_left : ∀ (t : Fin (u ++ mid₁ ++ v).length) (hu : t.val < u.length),
      joinState u mid₁ v s₀ b₁ t = joinState u mid₂ v s₀ b₂ ⟨t.val, by omega⟩ := by
    intro t hu
    rw [joinState_left s₀ b₁ t hu, joinState_left s₀ b₂ ⟨t.val, by omega⟩ hu]
  have hjs_right : ∀ (t : Fin (u ++ mid₁ ++ v).length) (hmid : ¬ t.val < u.length + mid₁.length),
      joinState u mid₁ v s₀ b₁ t = joinState u mid₂ v s₀ b₂ ⟨t.val, by omega⟩ := by
    intro t hmid
    rw [joinState_right s₀ b₁ t hmid,
      joinState_right s₀ b₂ ⟨t.val, by omega⟩ (by dsimp; omega)]
    congr 1; ext; dsimp; omega
  intro x y hxy
  cases hxy with
  | pass t j h1 h2 =>
      by_cases hu : t.val < u.length
      · rw [hf_ext t.castSucc j (Or.inl (by simp; omega)),
          hf_ext t.succ j (Or.inl (by simp; omega))]
        rw [hget_left t hu] at h1 h2
        exact hemb _ _ (StateAdj.pass ⟨t.val, by omega⟩ j h1 h2)
      · by_cases hmid : t.val < u.length + mid₁.length
        · let r : Fin mid₁.length := ⟨t.val - u.length, by omega⟩
          rw [list_get_append_mid_center u mid₁ v t hu hmid] at h1 h2
          have ht1 : t.castSucc = ⟨u.length + r.val, by simp; omega⟩ := by ext; simp [r]; omega
          have ht2 : t.succ = ⟨u.length + r.val + 1, by simp; omega⟩ := by ext; simp [r]; omega
          rw [ht1, ht2]
          exact hpass r j h1 h2
        · rw [hf_ext t.castSucc j (Or.inr (by simp; omega)),
            hf_ext t.succ j (Or.inr (by simp; omega))]
          rw [hget_right t hmid] at h1 h2
          exact hemb _ _ (StateAdj.pass ⟨t.val, by omega⟩ j h1 h2)
  | vertLeft t j hs hj =>
      by_cases hu : t.val < u.length
      · rw [hf_ext t.castSucc j (Or.inl (by simp; omega)),
          hf_ext t.succ j (Or.inl (by simp; omega))]
        rw [hjs_left t hu] at hs
        rw [hget_left t hu] at hj
        exact hemb _ _ (StateAdj.vertLeft ⟨t.val, by omega⟩ j hs hj)
      · by_cases hmid : t.val < u.length + mid₁.length
        · let r : Fin mid₁.length := ⟨t.val - u.length, by omega⟩
          rw [joinState_mid _ _ t hu hmid] at hs
          rw [list_get_append_mid_center u mid₁ v t hu hmid] at hj
          have ht1 : t.castSucc = ⟨u.length + r.val, by simp; omega⟩ := by ext; simp [r]; omega
          have ht2 : t.succ = ⟨u.length + r.val + 1, by simp; omega⟩ := by ext; simp [r]; omega
          rw [ht1, ht2]
          exact hvert r j hs (Or.inl hj)
        · rw [hf_ext t.castSucc j (Or.inr (by simp; omega)),
            hf_ext t.succ j (Or.inr (by simp; omega))]
          rw [hjs_right t hmid] at hs
          rw [hget_right t hmid] at hj
          exact hemb _ _ (StateAdj.vertLeft ⟨t.val, by omega⟩ j hs hj)
  | vertRight t j hs hj =>
      by_cases hu : t.val < u.length
      · rw [hf_ext t.castSucc j (Or.inl (by simp; omega)),
          hf_ext t.succ j (Or.inl (by simp; omega))]
        rw [hjs_left t hu] at hs
        rw [hget_left t hu] at hj
        exact hemb _ _ (StateAdj.vertRight ⟨t.val, by omega⟩ j hs hj)
      · by_cases hmid : t.val < u.length + mid₁.length
        · let r : Fin mid₁.length := ⟨t.val - u.length, by omega⟩
          rw [joinState_mid _ _ t hu hmid] at hs
          rw [list_get_append_mid_center u mid₁ v t hu hmid] at hj
          have ht1 : t.castSucc = ⟨u.length + r.val, by simp; omega⟩ := by ext; simp [r]; omega
          have ht2 : t.succ = ⟨u.length + r.val + 1, by simp; omega⟩ := by ext; simp [r]; omega
          rw [ht1, ht2]
          exact hvert r j hs (Or.inr hj)
        · rw [hf_ext t.castSucc j (Or.inr (by simp; omega)),
            hf_ext t.succ j (Or.inr (by simp; omega))]
          rw [hjs_right t hmid] at hs
          rw [hget_right t hmid] at hj
          exact hemb _ _ (StateAdj.vertRight ⟨t.val, by omega⟩ j hs hj)
  | cup t j₁ j₂ hs h1 h2 =>
      by_cases hu : t.val < u.length
      · rw [hf_ext t.castSucc j₁ (Or.inl (by simp; omega)),
          hf_ext t.castSucc j₂ (Or.inl (by simp; omega))]
        rw [hjs_left t hu] at hs
        rw [hget_left t hu] at h1 h2
        exact hemb _ _ (StateAdj.cup ⟨t.val, by omega⟩ j₁ j₂ hs h1 h2)
      · by_cases hmid : t.val < u.length + mid₁.length
        · let r : Fin mid₁.length := ⟨t.val - u.length, by omega⟩
          rw [joinState_mid _ _ t hu hmid] at hs
          rw [list_get_append_mid_center u mid₁ v t hu hmid] at h1 h2
          have ht1 : t.castSucc = ⟨u.length + r.val, by simp; omega⟩ := by ext; simp [r]; omega
          rw [ht1]
          exact hcup r j₁ j₂ hs h1 h2
        · rw [hf_ext t.castSucc j₁ (Or.inr (by simp; omega)),
            hf_ext t.castSucc j₂ (Or.inr (by simp; omega))]
          rw [hjs_right t hmid] at hs
          rw [hget_right t hmid] at h1 h2
          exact hemb _ _ (StateAdj.cup ⟨t.val, by omega⟩ j₁ j₂ hs h1 h2)
  | cap t j₁ j₂ hs h1 h2 =>
      by_cases hu : t.val < u.length
      · rw [hf_ext t.succ j₁ (Or.inl (by simp; omega)),
          hf_ext t.succ j₂ (Or.inl (by simp; omega))]
        rw [hjs_left t hu] at hs
        rw [hget_left t hu] at h1 h2
        exact hemb _ _ (StateAdj.cap ⟨t.val, by omega⟩ j₁ j₂ hs h1 h2)
      · by_cases hmid : t.val < u.length + mid₁.length
        · let r : Fin mid₁.length := ⟨t.val - u.length, by omega⟩
          rw [joinState_mid _ _ t hu hmid] at hs
          rw [list_get_append_mid_center u mid₁ v t hu hmid] at h1 h2
          have ht2 : t.succ = ⟨u.length + r.val + 1, by simp; omega⟩ := by ext; simp [r]; omega
          rw [ht2]
          exact hcap r j₁ j₂ hs h1 h2
        · rw [hf_ext t.succ j₁ (Or.inr (by simp; omega)),
            hf_ext t.succ j₂ (Or.inr (by simp; omega))]
          rw [hjs_right t hmid] at hs
          rw [hget_right t hmid] at h1 h2
          exact hemb _ _ (StateAdj.cap ⟨t.val, by omega⟩ j₁ j₂ hs h1 h2)
  | close j =>
      rw [hf_ext ⟨0, Nat.zero_lt_succ _⟩ j (Or.inl (Nat.zero_le _)),
        hf_ext ⟨(u ++ mid₁ ++ v).length, Nat.lt_succ_self _⟩ j
          (Or.inr (by simp only [List.length_append]; omega))]
      have h1 : (⟨(u ++ mid₁ ++ v).length, by simp only [List.length_append]; omega⟩ :
          Fin ((u ++ mid₂ ++ v).length + 1)) = ⟨(u ++ mid₂ ++ v).length, Nat.lt_succ_self _⟩ := by
        ext; exact hlen
      rw [h1]
      exact hemb _ _ (StateAdj.close j)

lemma numLoops_rii_ft_tf (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (p₁ p₂ : Bool)
    (s₀ : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [(i, p₁), (i, p₂)] ++ v) (joinState u [(i, p₁), (i, p₂)] v s₀ (bool2 false true)) =
      numLoops n (u ++ [(i, p₁), (i, p₂)] ++ v) (joinState u [(i, p₁), (i, p₂)] v s₀ (bool2 true false)) := by
  set mid : List (ℕ × Bool) := [(i, p₁), (i, p₂)]
  set w := u ++ mid ++ v
  let f : Fin (w.length + 1) × Fin n → Fin (w.length + 1) × Fin n := fun ⟨t, j⟩ =>
    if t.val = u.length + 1 ∧ (j.val = i ∨ j.val = i + 1) then
      (⟨u.length, by simp [w, mid]⟩, j)
    else (t, j)
  let g : Fin (w.length + 1) × Fin n → Fin (w.length + 1) × Fin n := fun ⟨t, j⟩ =>
    if t.val = u.length + 1 ∧ (j.val = i ∨ j.val = i + 1) then
      (⟨u.length + 2, by simp [w, mid]⟩, j)
    else (t, j)
  apply card_quotient_eq_of_eqvGen f g
  · refine local_stateAdj_preserved (mid₁ := mid) (mid₂ := mid) rfl s₀ (bool2 false true) (bool2 true false) id
      (fun _ _ h => eqvGen_stateAdj_rel h) f ?_ ?_ ?_ ?_ ?_
    · intro t j ht; dsimp [f]; split_ifs <;> simp [mid] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ j h1 h2
      simp [mid] at hr; interval_cases r
      · dsimp [f]; split_ifs <;> try (simp [mid] at h1 h2; omega)
        exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨0, by simp [mid]⟩ j h1 h2)
      · dsimp [f]; split_ifs <;> try (simp [mid] at h1 h2; omega)
        exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp [mid]⟩ j rfl)
    · intro ⟨r, hr⟩ j hb hj
      simp [mid] at hr; interval_cases r
      · dsimp [f]; simp [mid] at hj; simp [hj]
        exact Relation.EqvGen.refl _
      · simp [bool2] at hb
    · intro ⟨r, hr⟩ j₁ j₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [bool2] at hb
      · simp [mid] at h1 h2
        dsimp [f]; simp [h1, h2]
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨0, by simp [mid]⟩ j₁ j₂ rfl h1 h2)
    · intro ⟨r, hr⟩ j₁ j₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [bool2] at hb
      · simp [mid] at h1 h2
        dsimp only [f]
        split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool2 true false) ⟨1, by simp [mid]⟩ j₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_cap (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool2 true false) ⟨0, by simp [mid]⟩ j₁ j₂ rfl h1 h2)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool2 true false) ⟨1, by simp [mid]⟩ j₂ rfl)
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ e1)
          (Relation.EqvGen.trans _ _ _ e2 e3)
  · refine local_stateAdj_preserved (mid₁ := mid) (mid₂ := mid) rfl s₀ (bool2 true false) (bool2 false true) id
      (fun _ _ h => eqvGen_stateAdj_rel h) g ?_ ?_ ?_ ?_ ?_
    · intro t j ht; dsimp [g]; split_ifs <;> simp [mid] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ j h1 h2
      simp [mid] at hr; interval_cases r
      · dsimp [g]; split_ifs <;> try (simp [mid] at h1 h2; omega)
        exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp [mid]⟩ j rfl)
      · dsimp [g]; split_ifs <;> try (simp [mid] at h1 h2; omega)
        exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨1, by simp [mid]⟩ j h1 h2)
    · intro ⟨r, hr⟩ j hb hj
      simp [mid] at hr; interval_cases r
      · simp [bool2] at hb
      · simp [mid] at hj
        dsimp [g]; simp [hj]
        exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ j₁ j₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [g]
        split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool2 false true) ⟨0, by simp [mid]⟩ j₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_cup (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool2 false true) ⟨1, by simp [mid]⟩ j₁ j₂ rfl h1 h2)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool2 false true) ⟨0, by simp [mid]⟩ j₂ rfl)
        exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2 (Relation.EqvGen.symm _ _ e3))
      · simp [bool2] at hb
    · intro ⟨r, hr⟩ j₁ j₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp [g]; simp [h1, h2]
        exact eqvGen_stateAdj_rel (stateAdj_mid_cap ⟨1, by simp [mid]⟩ j₁ j₂ rfl h1 h2)
      · simp [bool2] at hb
  · rintro ⟨t, j⟩
    dsimp [f]
    split_ifs with h1
    · dsimp [g]
      have hn : ¬ (u.length = u.length + 1 ∧ (j.val = i ∨ j.val = i + 1)) := by omega
      simp only [hn, ↓reduceIte]
      have ht : t = ⟨u.length + 1, by simp [w, mid]⟩ := by ext; exact h1.1
      rw [ht]
      exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp [mid]⟩ j rfl)
    · dsimp [g]; simp only [h1, ↓reduceIte]; exact Relation.EqvGen.refl _
  · rintro ⟨t, j⟩
    dsimp [g]
    split_ifs with h1
    · dsimp [f]
      have hn : ¬ (u.length + 2 = u.length + 1 ∧ (j.val = i ∨ j.val = i + 1)) := by omega
      simp only [hn, ↓reduceIte]
      have ht : t = ⟨u.length + 1, by simp [w, mid]⟩ := by ext; exact h1.1
      rw [ht]
      exact Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp [mid]⟩ j rfl))
    · dsimp [f]; simp only [h1, ↓reduceIte]; exact Relation.EqvGen.refl _

lemma numLoops_rii_tt (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (p₁ p₂ : Bool)
    (hi : i + 1 < n) (s₀ : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [(i, p₁), (i, p₂)] ++ v) (joinState u [(i, p₁), (i, p₂)] v s₀ (bool2 true true)) =
      numLoops n (u ++ [(i, p₁), (i, p₂)] ++ v) (joinState u [(i, p₁), (i, p₂)] v s₀ (bool2 false true)) + 1 := by
  set mid : List (ℕ × Bool) := [(i, p₁), (i, p₂)]
  set w := u ++ mid ++ v
  let f : Fin (w.length + 1) × Fin n → Option (Fin (w.length + 1) × Fin n) := fun ⟨t, j⟩ =>
    if t.val = u.length + 1 ∧ (j.val = i ∨ j.val = i + 1) then none else some (t, j)
  let g : Option (Fin (w.length + 1) × Fin n) → Fin (w.length + 1) × Fin n := fun o =>
    match o with
    | none => (⟨u.length + 1, by simp [w, mid]⟩, ⟨i, by omega⟩)
    | some ⟨t, j⟩ =>
        if t.val = u.length + 1 ∧ (j.val = i ∨ j.val = i + 1) then
          (⟨u.length, by simp [w, mid]⟩, j)
        else (t, j)
  apply card_quotient_eq_add_one f g
  · refine local_stateAdj_preserved (mid₁ := mid) (mid₂ := mid) rfl s₀ (bool2 true true) (bool2 false true) Option.some
      (fun _ _ h => eqvGen_optionRel_some_of (eqvGen_stateAdj_rel h)) f ?_ ?_ ?_ ?_ ?_
    · intro t j ht; dsimp [f]; split_ifs <;> simp [mid] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ j h1 h2
      simp [mid] at hr; interval_cases r
      · dsimp [f]; split_ifs <;> try (simp [mid] at h1 h2; omega)
        exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp [mid]⟩ j rfl))
      · dsimp [f]; split_ifs <;> try (simp [mid] at h1 h2; omega)
        exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨1, by simp [mid]⟩ j h1 h2))
    · intro ⟨r, hr⟩ j hb _
      simp [mid] at hr; interval_cases r <;> simp [bool2] at hb
    · intro ⟨r, hr⟩ j₁ j₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [f]
        split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool2 false true) ⟨0, by simp [mid]⟩ j₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_cup (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool2 false true) ⟨1, by simp [mid]⟩ j₁ j₂ rfl h1 h2)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool2 false true) ⟨0, by simp [mid]⟩ j₂ rfl)
        exact eqvGen_optionRel_some_of (Relation.EqvGen.trans _ _ _ e1
          (Relation.EqvGen.trans _ _ _ e2 (Relation.EqvGen.symm _ _ e3)))
      · simp [mid] at h1 h2
        dsimp [f]; simp [h1, h2]
        exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ j₁ j₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp [f]; simp [h1, h2]
        exact Relation.EqvGen.refl _
      · simp [mid] at h1 h2
        dsimp only [f]
        split_ifs <;> try omega
        exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel
          (stateAdj_mid_cap ⟨1, by simp [mid]⟩ j₁ j₂ rfl h1 h2))
  · refine local_stateAdj_preserved (mid₁ := mid) (mid₂ := mid) rfl s₀ (bool2 false true) (bool2 true true) id
      (fun _ _ h => eqvGen_stateAdj_rel h) (fun x => g (some x)) ?_ ?_ ?_ ?_ ?_
    · intro t j ht; dsimp [g]; split_ifs <;> simp [mid] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ j h1 h2
      simp [mid] at hr; interval_cases r
      · dsimp [g]; split_ifs <;> try (simp [mid] at h1 h2; omega)
        exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨0, by simp [mid]⟩ j h1 h2)
      · dsimp [g]; split_ifs <;> try (simp [mid] at h1 h2; omega)
        exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨1, by simp [mid]⟩ j h1 h2)
    · intro ⟨r, hr⟩ j hb hj
      simp [mid] at hr; interval_cases r
      · simp [mid] at hj; dsimp [g]; simp [hj]
        exact Relation.EqvGen.refl _
      · simp [bool2] at hb
    · intro ⟨r, hr⟩ j₁ j₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [bool2] at hb
      · simp [mid] at h1 h2; dsimp [g]; simp [h1, h2]
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨0, by simp [mid]⟩ j₁ j₂ rfl h1 h2)
    · intro ⟨r, hr⟩ j₁ j₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [bool2] at hb
      · simp [mid] at h1 h2
        dsimp only [g]
        split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cap ⟨1, by simp [mid]⟩ j₁ j₂ rfl h1 h2)
  · rintro ⟨t, j⟩
    dsimp [f]
    split_ifs with h1
    · dsimp [g]
      have ht : t = ⟨u.length + 1, by simp [w, mid]⟩ := by ext; exact h1.1
      rw [ht]
      rcases h1.2 with hj | hj
      · have : j = ⟨i, by omega⟩ := by ext; exact hj
        rw [this]; exact Relation.EqvGen.refl _
      · exact eqvGen_stateAdj_rel (stateAdj_mid_cap ⟨0, by simp [mid]⟩ ⟨i, by omega⟩ j rfl rfl hj)
    · dsimp [g]; simp only [h1, ↓reduceIte]; exact Relation.EqvGen.refl _
  · intro o
    cases o with
    | none =>
        dsimp [g, f]; simp
        exact Relation.EqvGen.refl _
    | some x =>
        rcases x with ⟨t, j⟩
        dsimp [g]
        split_ifs with h1
        · dsimp [f]
          have hn : ¬ (u.length = u.length + 1 ∧ (j.val = i ∨ j.val = i + 1)) := by omega
          simp only [hn, ↓reduceIte]
          have ht : t = ⟨u.length + 1, by simp [w, mid]⟩ := by ext; exact h1.1
          rw [ht]
          exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp [mid]⟩ j rfl))
        · dsimp [f]; simp only [h1, ↓reduceIte]; exact Relation.EqvGen.refl _

lemma sum_fin2_bool {α : Type*} [AddCommMonoid α] (g₀ g₁ : ℕ × Bool)
    (F : (Fin ([g₀, g₁] : List (ℕ × Bool)).length → Bool) → α) :
    (∑ b : Fin ([g₀, g₁] : List (ℕ × Bool)).length → Bool, F b) =
      F (bool2 false false) + F (bool2 false true) + F (bool2 true false) + F (bool2 true true) := by
  let e : (Fin ([g₀, g₁] : List (ℕ × Bool)).length → Bool) ≃ Bool × Bool :=
    { toFun := fun b => (b ⟨0, by simp⟩, b ⟨1, by simp⟩)
      invFun := fun p => bool2 p.1 p.2
      left_inv := fun b => by funext r; fin_cases r <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.sum_equiv e _ (fun p => F (bool2 p.1 p.2)) (fun b => by
    dsimp [e]; congr 1; funext r; fin_cases r <;> rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

lemma prod_fin2_stateFactor (g₀ g₁ : ℕ × Bool) (b₀ b₁ : Bool) :
    (∏ r : Fin ([g₀, g₁] : List (ℕ × Bool)).length,
      stateFactor (([g₀, g₁] : List (ℕ × Bool)).get r).2 (bool2 b₀ b₁ r)) =
      stateFactor g₀.2 b₀ * stateFactor g₁.2 b₁ :=
  Fin.prod_univ_two _

lemma kauffman_rii (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool)
    (hvalid : ValidBraid n (u ++ (i, pos) :: (i, !pos) :: v)) :
    kauffmanBracket n (u ++ (i, pos) :: (i, !pos) :: v) = kauffmanBracket n (u ++ v) := by
  have hi : i + 1 < n := hvalid (i, pos) (by simp)
  have hlist : u ++ (i, pos) :: (i, !pos) :: v = u ++ [(i, pos), (i, !pos)] ++ v := by simp
  rw [hlist, kauffmanBracket_split]
  unfold kauffmanBracket
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  congr 1
  rw [sum_fin2_bool]
  simp only [prod_fin2_stateFactor]
  rw [numLoops_rii_ff n u v i pos (!pos) s₀,
    ← numLoops_rii_ft_tf n u v i pos (!pos) s₀,
    numLoops_rii_tt n u v i pos (!pos) hi s₀,
    pow_succ]
  set L := numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
    (joinState u [(i, pos), (i, !pos)] v s₀ (bool2 false true))
  have h1 := stateFactor_rii_ff pos
  have h2 := stateFactor_rii_cancel pos
  have hsum :
      stateFactor pos false * stateFactor (!pos) false * loopVal ^ numLoops n (u ++ v) s₀ +
      stateFactor pos false * stateFactor (!pos) true * loopVal ^ L +
      stateFactor pos true * stateFactor (!pos) false * loopVal ^ L +
      stateFactor pos true * stateFactor (!pos) true * (loopVal ^ L * loopVal) =
      loopVal ^ numLoops n (u ++ v) s₀ := by
    calc
      _ = (stateFactor pos false * stateFactor (!pos) false) * loopVal ^ numLoops n (u ++ v) s₀ +
          (stateFactor pos false * stateFactor (!pos) true +
           stateFactor pos true * stateFactor (!pos) false +
           stateFactor pos true * stateFactor (!pos) true * loopVal) * loopVal ^ L := by ring
      _ = 1 * loopVal ^ numLoops n (u ++ v) s₀ + 0 * loopVal ^ L := by rw [h1, h2]
      _ = loopVal ^ numLoops n (u ++ v) s₀ := by ring
  rw [hsum]

/-! ### Section 5: Far commutativity -/

set_option maxHeartbeats 2000000 in
lemma numLoops_far (n : ℕ) (u v : List (ℕ × Bool)) (i j : ℕ) (p₁ p₂ : Bool)
    (hij : i + 2 ≤ j) (s₀ : Fin (u ++ v).length → Bool) (c₁ c₂ : Bool) :
    numLoops n (u ++ [(i, p₁), (j, p₂)] ++ v) (joinState u [(i, p₁), (j, p₂)] v s₀ (bool2 c₁ c₂)) =
      numLoops n (u ++ [(j, p₂), (i, p₁)] ++ v) (joinState u [(j, p₂), (i, p₁)] v s₀ (bool2 c₂ c₁)) := by
  set mid₁ : List (ℕ × Bool) := [(i, p₁), (j, p₂)]
  set mid₂ : List (ℕ × Bool) := [(j, p₂), (i, p₁)]
  set w₁ := u ++ mid₁ ++ v
  set w₂ := u ++ mid₂ ++ v
  have hm : mid₁.length = mid₂.length := rfl
  let f : Fin (w₁.length + 1) × Fin n → Fin (w₂.length + 1) × Fin n := fun ⟨t, m⟩ =>
    if t.val = u.length + 1 then
      if m.val = i ∨ m.val = i + 1 then (⟨u.length + 2, by simp [w₂, mid₂]⟩, m)
      else if m.val = j ∨ m.val = j + 1 then (⟨u.length, by simp [w₂, mid₂]⟩, m)
      else (⟨t.val, by have ht := t.isLt; simp [w₁, w₂, mid₁, mid₂] at ht ⊢; omega⟩, m)
    else (⟨t.val, by have ht := t.isLt; simp [w₁, w₂, mid₁, mid₂] at ht ⊢; omega⟩, m)
  let g : Fin (w₂.length + 1) × Fin n → Fin (w₁.length + 1) × Fin n := fun ⟨t, m⟩ =>
    if t.val = u.length + 1 then
      if m.val = i ∨ m.val = i + 1 then (⟨u.length, by simp [w₁, mid₁]⟩, m)
      else if m.val = j ∨ m.val = j + 1 then (⟨u.length + 2, by simp [w₁, mid₁]⟩, m)
      else (⟨t.val, by have ht := t.isLt; simp [w₁, w₂, mid₁, mid₂] at ht ⊢; omega⟩, m)
    else (⟨t.val, by have ht := t.isLt; simp [w₁, w₂, mid₁, mid₂] at ht ⊢; omega⟩, m)
  apply card_quotient_eq_of_eqvGen f g
  · refine local_stateAdj_preserved hm s₀ (bool2 c₁ c₂) (bool2 c₂ c₁) id
      (fun _ _ h => eqvGen_stateAdj_rel h) f ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [f]; split_ifs <;> simp [mid₁] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid₁] at hr; interval_cases r
      · simp [mid₁] at h1 h2
        dsimp only [f]
        split_ifs <;> try omega
        · exact Relation.EqvGen.refl _
        · exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨0, by simp [mid₂]⟩ m (by simp [mid₂]; omega) (by simp [mid₂]; omega))
      · simp [mid₁] at h1 h2
        dsimp only [f]
        split_ifs <;> try omega
        · exact Relation.EqvGen.refl _
        · exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨1, by simp [mid₂]⟩ m (by simp [mid₂]; omega) (by simp [mid₂]; omega))
    · intro ⟨r, hr⟩ m hb hm'
      simp [mid₁] at hr; interval_cases r
      · simp [mid₁] at hm'
        dsimp only [f]
        split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool2 c₂ c₁) ⟨0, by simp [mid₂]⟩ m (by simp [mid₂]; omega) (by simp [mid₂]; omega))
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool2 c₂ c₁) ⟨1, by simp [mid₂]⟩ m hb)
        exact Relation.EqvGen.trans _ _ _ e1 e2
      · simp [mid₁] at hm'
        dsimp only [f]
        split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool2 c₂ c₁) ⟨0, by simp [mid₂]⟩ m hb)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool2 c₂ c₁) ⟨1, by simp [mid₂]⟩ m (by simp [mid₂]; omega) (by simp [mid₂]; omega))
        exact Relation.EqvGen.trans _ _ _ e1 e2
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₁] at hr; interval_cases r
      · simp [mid₁] at h1 h2
        dsimp only [f]
        split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool2 c₂ c₁) ⟨0, by simp [mid₂]⟩ m₁ (by simp [mid₂]; omega) (by simp [mid₂]; omega))
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_cup (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool2 c₂ c₁) ⟨1, by simp [mid₂]⟩ m₁ m₂ hb h1 h2)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool2 c₂ c₁) ⟨0, by simp [mid₂]⟩ m₂ (by simp [mid₂]; omega) (by simp [mid₂]; omega))
        exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2 (Relation.EqvGen.symm _ _ e3))
      · simp [mid₁] at h1 h2
        dsimp only [f]
        split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨0, by simp [mid₂]⟩ m₁ m₂ hb h1 h2)
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₁] at hr; interval_cases r
      · simp [mid₁] at h1 h2
        dsimp only [f]
        split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cap ⟨1, by simp [mid₂]⟩ m₁ m₂ hb h1 h2)
      · simp [mid₁] at h1 h2
        dsimp only [f]
        split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool2 c₂ c₁) ⟨1, by simp [mid₂]⟩ m₁ (by simp [mid₂]; omega) (by simp [mid₂]; omega))
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_cap (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool2 c₂ c₁) ⟨0, by simp [mid₂]⟩ m₁ m₂ hb h1 h2)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool2 c₂ c₁) ⟨1, by simp [mid₂]⟩ m₂ (by simp [mid₂]; omega) (by simp [mid₂]; omega))
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ e1)
          (Relation.EqvGen.trans _ _ _ e2 e3)
  · refine local_stateAdj_preserved hm.symm s₀ (bool2 c₂ c₁) (bool2 c₁ c₂) id
      (fun _ _ h => eqvGen_stateAdj_rel h) g ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [g]; split_ifs <;> simp [mid₂] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid₂] at hr; interval_cases r
      · simp [mid₂] at h1 h2
        dsimp only [g]
        split_ifs <;> try omega
        · exact Relation.EqvGen.refl _
        · exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨0, by simp [mid₁]⟩ m (by simp [mid₁]; omega) (by simp [mid₁]; omega))
      · simp [mid₂] at h1 h2
        dsimp only [g]
        split_ifs <;> try omega
        · exact Relation.EqvGen.refl _
        · exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨1, by simp [mid₁]⟩ m (by simp [mid₁]; omega) (by simp [mid₁]; omega))
    · intro ⟨r, hr⟩ m hb hm'
      simp [mid₂] at hr; interval_cases r
      · simp [mid₂] at hm'
        dsimp only [g]
        split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool2 c₁ c₂) ⟨0, by simp [mid₁]⟩ m (by simp [mid₁]; omega) (by simp [mid₁]; omega))
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool2 c₁ c₂) ⟨1, by simp [mid₁]⟩ m hb)
        exact Relation.EqvGen.trans _ _ _ e1 e2
      · simp [mid₂] at hm'
        dsimp only [g]
        split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool2 c₁ c₂) ⟨0, by simp [mid₁]⟩ m hb)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool2 c₁ c₂) ⟨1, by simp [mid₁]⟩ m (by simp [mid₁]; omega) (by simp [mid₁]; omega))
        exact Relation.EqvGen.trans _ _ _ e1 e2
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₂] at hr; interval_cases r
      · simp [mid₂] at h1 h2
        dsimp only [g]
        split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool2 c₁ c₂) ⟨0, by simp [mid₁]⟩ m₁ (by simp [mid₁]; omega) (by simp [mid₁]; omega))
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_cup (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool2 c₁ c₂) ⟨1, by simp [mid₁]⟩ m₁ m₂ hb h1 h2)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool2 c₁ c₂) ⟨0, by simp [mid₁]⟩ m₂ (by simp [mid₁]; omega) (by simp [mid₁]; omega))
        exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2 (Relation.EqvGen.symm _ _ e3))
      · simp [mid₂] at h1 h2
        dsimp only [g]
        split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨0, by simp [mid₁]⟩ m₁ m₂ hb h1 h2)
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₂] at hr; interval_cases r
      · simp [mid₂] at h1 h2
        dsimp only [g]
        split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cap ⟨1, by simp [mid₁]⟩ m₁ m₂ hb h1 h2)
      · simp [mid₂] at h1 h2
        dsimp only [g]
        split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool2 c₁ c₂) ⟨1, by simp [mid₁]⟩ m₁ (by simp [mid₁]; omega) (by simp [mid₁]; omega))
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_cap (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool2 c₁ c₂) ⟨0, by simp [mid₁]⟩ m₁ m₂ hb h1 h2)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool2 c₁ c₂) ⟨1, by simp [mid₁]⟩ m₂ (by simp [mid₁]; omega) (by simp [mid₁]; omega))
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ e1)
          (Relation.EqvGen.trans _ _ _ e2 e3)
  · rintro ⟨t, m⟩
    dsimp [f]
    split_ifs with h1 hm1 hm2
    · dsimp [g]
      have hnot2 : u.length + 2 ≠ u.length + 1 := by omega
      simp only [hnot2, ↓reduceIte]
      have ht : t = ⟨u.length + 1, by simp [w₁, mid₁]⟩ := by ext; exact h1
      rw [ht]
      exact Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨1, by simp [mid₁]⟩ m
        (by simp [mid₁]; omega) (by simp [mid₁]; omega)))
    · dsimp [g]
      have hnot0 : u.length ≠ u.length + 1 := by omega
      simp only [hnot0, ↓reduceIte]
      have ht : t = ⟨u.length + 1, by simp [w₁, mid₁]⟩ := by ext; exact h1
      rw [ht]
      exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨0, by simp [mid₁]⟩ m
        (by simp [mid₁]; omega) (by simp [mid₁]; omega))
    · dsimp [g]; simp only [h1, hm1, hm2, ↓reduceIte]; exact Relation.EqvGen.refl _
    · dsimp [g]; simp only [h1, ↓reduceIte]; exact Relation.EqvGen.refl _
  · rintro ⟨t, m⟩
    dsimp [g]
    split_ifs with h1 hm1 hm2
    · dsimp [f]
      have hnot0 : u.length ≠ u.length + 1 := by omega
      simp only [hnot0, ↓reduceIte]
      have ht : t = ⟨u.length + 1, by simp [w₂, mid₂]⟩ := by ext; exact h1
      rw [ht]
      exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨0, by simp [mid₂]⟩ m
        (by simp [mid₂]; omega) (by simp [mid₂]; omega))
    · dsimp [f]
      have hnot2 : u.length + 2 ≠ u.length + 1 := by omega
      simp only [hnot2, ↓reduceIte]
      have ht : t = ⟨u.length + 1, by simp [w₂, mid₂]⟩ := by ext; exact h1
      rw [ht]
      exact Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨1, by simp [mid₂]⟩ m
        (by simp [mid₂]; omega) (by simp [mid₂]; omega)))
    · dsimp [f]; simp only [h1, hm1, hm2, ↓reduceIte]; exact Relation.EqvGen.refl _
    · dsimp [f]; simp only [h1, ↓reduceIte]; exact Relation.EqvGen.refl _

lemma far_ring_aux (a0 a1 b0 b1 d00 d01 d10 d11 : LaurentPolynomial ℤ) :
    a0 * b0 * d00 + a0 * b1 * d10 + a1 * b0 * d01 + a1 * b1 * d11 =
      b0 * a0 * d00 + b0 * a1 * d01 + b1 * a0 * d10 + b1 * a1 * d11 := by
  ring

lemma kauffman_far (n : ℕ) (u v : List (ℕ × Bool)) (i j : ℕ) (p₁ p₂ : Bool)
    (hij : i + 2 ≤ j) :
    kauffmanBracket n (u ++ (i, p₁) :: (j, p₂) :: v) =
      kauffmanBracket n (u ++ (j, p₂) :: (i, p₁) :: v) := by
  have h1 : u ++ (i, p₁) :: (j, p₂) :: v = u ++ [(i, p₁), (j, p₂)] ++ v := by simp
  have h2 : u ++ (j, p₂) :: (i, p₁) :: v = u ++ [(j, p₂), (i, p₁)] ++ v := by simp
  rw [h1, h2, kauffmanBracket_split, kauffmanBracket_split]
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  apply congrArg (stateWeight (u ++ v) s₀ * ·)
  rw [sum_fin2_bool, sum_fin2_bool]
  simp only [prod_fin2_stateFactor]
  rw [numLoops_far n u v i j p₁ p₂ hij s₀ false false,
    numLoops_far n u v i j p₁ p₂ hij s₀ false true,
    numLoops_far n u v i j p₁ p₂ hij s₀ true false,
    numLoops_far n u v i j p₁ p₂ hij s₀ true true]
  exact far_ring_aux _ _ _ _ _ _ _ _

/-! ### Section 6: Reidemeister III -/

def bool3 (b₀ b₁ b₂ : Bool) : Fin 3 → Bool :=
  fun r => if r.val = 0 then b₀ else if r.val = 1 then b₁ else b₂

lemma sum_fin3_bool {α : Type*} [AddCommMonoid α] (g₀ g₁ g₂ : ℕ × Bool)
    (F : (Fin ([g₀, g₁, g₂] : List (ℕ × Bool)).length → Bool) → α) :
    (∑ b : Fin ([g₀, g₁, g₂] : List (ℕ × Bool)).length → Bool, F b) =
      F (bool3 false false false) + F (bool3 true false false) + F (bool3 false false true) +
      F (bool3 true false true) + F (bool3 true true true) + F (bool3 false true false) +
      F (bool3 true true false) + F (bool3 false true true) := by
  let e : (Fin ([g₀, g₁, g₂] : List (ℕ × Bool)).length → Bool) ≃ Bool × (Bool × Bool) :=
    { toFun := fun b => (b ⟨0, by simp⟩, (b ⟨1, by simp⟩, b ⟨2, by simp⟩))
      invFun := fun p => bool3 p.1 p.2.1 p.2.2
      left_inv := fun b => by funext r; fin_cases r <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Fintype.sum_equiv e _ (fun p => F (bool3 p.1 p.2.1 p.2.2)) (fun b => by
    dsimp [e]; congr 1; funext r; fin_cases r <;> rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

lemma prod_fin3_stateFactor (g₀ g₁ g₂ : ℕ × Bool) (b₀ b₁ b₂ : Bool) :
    (∏ r : Fin ([g₀, g₁, g₂] : List (ℕ × Bool)).length,
      stateFactor (([g₀, g₁, g₂] : List (ℕ × Bool)).get r).2 (bool3 b₀ b₁ b₂ r)) =
      stateFactor g₀.2 b₀ * stateFactor g₁.2 b₁ * stateFactor g₂.2 b₂ :=
  Fin.prod_univ_three _

lemma numLoops_3_fff (n : ℕ) (u v : List (ℕ × Bool)) (g₀ g₁ g₂ h₀ h₁ h₂ : ℕ × Bool)
    (s₀ : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [g₀, g₁, g₂] ++ v) (joinState u [g₀, g₁, g₂] v s₀ (bool3 false false false)) =
      numLoops n (u ++ [h₀, h₁, h₂] ++ v) (joinState u [h₀, h₁, h₂] v s₀ (bool3 false false false)) := by
  set mid₁ : List (ℕ × Bool) := [g₀, g₁, g₂]
  set mid₂ : List (ℕ × Bool) := [h₀, h₁, h₂]
  set w₁ := u ++ mid₁ ++ v
  set w₂ := u ++ mid₂ ++ v
  have hm : mid₁.length = mid₂.length := rfl
  let f : Fin (w₁.length + 1) × Fin n → Fin (w₂.length + 1) × Fin n := fun ⟨t, m⟩ =>
    (⟨t.val, by have ht := t.isLt; simp [w₁, w₂, mid₁, mid₂] at ht ⊢; omega⟩, m)
  let g : Fin (w₂.length + 1) × Fin n → Fin (w₁.length + 1) × Fin n := fun ⟨t, m⟩ =>
    (⟨t.val, by have ht := t.isLt; simp [w₁, w₂, mid₁, mid₂] at ht ⊢; omega⟩, m)
  apply card_quotient_eq_of_eqvGen f g
  · refine local_stateAdj_preserved hm s₀ (bool3 false false false) (bool3 false false false) id
      (fun _ _ h => eqvGen_stateAdj_rel h) f (fun _ _ _ => rfl) ?_ ?_ ?_ ?_
    · intro ⟨r, hr⟩ m _ _
      simp [mid₁] at hr; interval_cases r
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp [mid₂]⟩ m rfl)
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp [mid₂]⟩ m rfl)
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp [mid₂]⟩ m rfl)
    · intro ⟨r, hr⟩ m _ _
      simp [mid₁] at hr; interval_cases r
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp [mid₂]⟩ m rfl)
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp [mid₂]⟩ m rfl)
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp [mid₂]⟩ m rfl)
    · intro ⟨r, hr⟩ _ _ hb _ _; simp [mid₁] at hr; interval_cases r <;> simp [bool3] at hb
    · intro ⟨r, hr⟩ _ _ hb _ _; simp [mid₁] at hr; interval_cases r <;> simp [bool3] at hb
  · refine local_stateAdj_preserved hm.symm s₀ (bool3 false false false) (bool3 false false false) id
      (fun _ _ h => eqvGen_stateAdj_rel h) g (fun _ _ _ => rfl) ?_ ?_ ?_ ?_
    · intro ⟨r, hr⟩ m _ _
      simp [mid₂] at hr; interval_cases r
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp [mid₁]⟩ m rfl)
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp [mid₁]⟩ m rfl)
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp [mid₁]⟩ m rfl)
    · intro ⟨r, hr⟩ m _ _
      simp [mid₂] at hr; interval_cases r
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp [mid₁]⟩ m rfl)
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp [mid₁]⟩ m rfl)
      · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp [mid₁]⟩ m rfl)
    · intro ⟨r, hr⟩ _ _ hb _ _; simp [mid₂] at hr; interval_cases r <;> simp [bool3] at hb
    · intro ⟨r, hr⟩ _ _ hb _ _; simp [mid₂] at hr; interval_cases r <;> simp [bool3] at hb
  · intro x; exact Relation.EqvGen.refl _
  · intro y; exact Relation.EqvGen.refl _

set_option maxHeartbeats 800000 in
lemma numLoops_3_e_shift (n : ℕ) (u v : List (ℕ × Bool)) (a b c d e : ℕ) (p : Bool)
    (s₀ : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [(a, p), (b, p), (c, p)] ++ v)
        (joinState u [(a, p), (b, p), (c, p)] v s₀ (bool3 true false false)) =
      numLoops n (u ++ [(d, p), (a, p), (e, p)] ++ v)
        (joinState u [(d, p), (a, p), (e, p)] v s₀ (bool3 false true false)) := by
  set mid₁ : List (ℕ × Bool) := [(a, p), (b, p), (c, p)]
  set mid₂ : List (ℕ × Bool) := [(d, p), (a, p), (e, p)]
  set w₁ := u ++ mid₁ ++ v
  set w₂ := u ++ mid₂ ++ v
  have hm : mid₁.length = mid₂.length := rfl
  let f : Fin (w₁.length + 1) × Fin n → Fin (w₂.length + 1) × Fin n := fun ⟨t, m⟩ =>
    if t.val = u.length + 1 ∨ t.val = u.length + 2 then (⟨u.length + 3, by simp only [w₂, mid₂, List.length_append, List.length_cons, List.length_nil]; omega⟩, m)
    else (⟨t.val, by have ht := t.isLt; simp [w₁, w₂, mid₁, mid₂] at ht ⊢; omega⟩, m)
  let g : Fin (w₂.length + 1) × Fin n → Fin (w₁.length + 1) × Fin n := fun ⟨t, m⟩ =>
    if t.val = u.length + 1 then (⟨u.length, by simp only [w₁, mid₁, List.length_append, List.length_cons, List.length_nil]; omega⟩, m)
    else if t.val = u.length + 2 then (⟨u.length + 3, by simp only [w₁, mid₁, List.length_append, List.length_cons, List.length_nil]; omega⟩, m)
    else (⟨t.val, by have ht := t.isLt; simp [w₁, w₂, mid₁, mid₂] at ht ⊢; omega⟩, m)
  apply card_quotient_eq_of_eqvGen f g
  · refine local_stateAdj_preserved hm s₀ (bool3 true false false) (bool3 false true false) id
      (fun _ _ h => eqvGen_stateAdj_rel h) f ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [f]; split_ifs <;> simp [mid₁] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid₁] at hr; interval_cases r
      · simp [mid₁] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true false) ⟨0, by simp [mid₂]⟩ m rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true false) ⟨1, by simp [mid₂]⟩ m (by simp [mid₂]; omega) (by simp [mid₂]; omega))
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true false) ⟨2, by simp [mid₂]⟩ m rfl)
        exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2 e3)
      · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m hb _
      simp [mid₁] at hr; interval_cases r
      · simp [bool3] at hb
      · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₁] at hr; interval_cases r
      · simp [mid₁] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true false) ⟨0, by simp [mid₂]⟩ m₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_cup (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true false) ⟨1, by simp [mid₂]⟩ m₁ m₂ rfl h1 h2)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true false) ⟨0, by simp [mid₂]⟩ m₂ rfl)
        exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2 (Relation.EqvGen.symm _ _ e3))
      · simp [bool3] at hb
      · simp [bool3] at hb
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₁] at hr; interval_cases r
      · simp [mid₁] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true false) ⟨2, by simp [mid₂]⟩ m₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_cap (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true false) ⟨1, by simp [mid₂]⟩ m₁ m₂ rfl h1 h2)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true false) ⟨2, by simp [mid₂]⟩ m₂ rfl)
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ e1) (Relation.EqvGen.trans _ _ _ e2 e3)
      · simp [bool3] at hb
      · simp [bool3] at hb
  · refine local_stateAdj_preserved hm.symm s₀ (bool3 false true false) (bool3 true false false) id
      (fun _ _ h => eqvGen_stateAdj_rel h) g ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [g]; split_ifs <;> simp [mid₂] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid₂] at hr; interval_cases r
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · simp [mid₂] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨0, by simp [mid₁]⟩ m (by simp [mid₁]; omega) (by simp [mid₁]; omega))
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨1, by simp [mid₁]⟩ m rfl)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨2, by simp [mid₁]⟩ m rfl)
        exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2 e3)
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m hb _
      simp [mid₂] at hr; interval_cases r
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · simp [bool3] at hb
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₂] at hr; interval_cases r
      · simp [bool3] at hb
      · simp [mid₂] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨0, by simp [mid₁]⟩ m₁ m₂ rfl h1 h2)
      · simp [bool3] at hb
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₂] at hr; interval_cases r
      · simp [bool3] at hb
      · simp [mid₂] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨1, by simp [mid₁]⟩ m₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨2, by simp [mid₁]⟩ m₁ rfl)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_cap (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨0, by simp [mid₁]⟩ m₁ m₂ rfl h1 h2)
        have e4 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨1, by simp [mid₁]⟩ m₂ rfl)
        have e5 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨2, by simp [mid₁]⟩ m₂ rfl)
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ e1 e2))
          (Relation.EqvGen.trans _ _ _ e3 (Relation.EqvGen.trans _ _ _ e4 e5))
      · simp [bool3] at hb
  · rintro ⟨t, m⟩
    dsimp only [f]; split_ifs with h1
    · dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
      rcases h1 with h1 | h1
      · have ht : t = ⟨u.length + 1, by simp only [w₁, mid₁, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h1
        rw [ht]
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
          (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp⟩ m rfl))
          (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp⟩ m rfl)))
      · have ht : t = ⟨u.length + 2, by simp only [w₁, mid₁, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h1
        rw [ht]
        exact Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp⟩ m rfl))
    · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
  · rintro ⟨t, m⟩
    dsimp only [g]; split_ifs with h1 h2
    · dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
      have ht : t = ⟨u.length + 1, by simp only [w₂, mid₂, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h1
      rw [ht]
      exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp⟩ m rfl)
    · dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
      have ht : t = ⟨u.length + 2, by simp only [w₂, mid₂, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h2
      rw [ht]
      exact Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp⟩ m rfl))
    · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _

set_option maxHeartbeats 800000 in
lemma numLoops_3_fft (n : ℕ) (u v : List (ℕ × Bool)) (a b : ℕ) (p : Bool)
    (s₀ : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [(a, p), (b, p), (a, p)] ++ v)
        (joinState u [(a, p), (b, p), (a, p)] v s₀ (bool3 false false true)) =
      numLoops n (u ++ [(a, p), (b, p), (a, p)] ++ v)
        (joinState u [(a, p), (b, p), (a, p)] v s₀ (bool3 true false false)) := by
  set mid : List (ℕ × Bool) := [(a, p), (b, p), (a, p)]
  set w := u ++ mid ++ v
  let f : Fin (w.length + 1) × Fin n → Fin (w.length + 1) × Fin n := fun ⟨t, m⟩ =>
    if t.val = u.length + 1 ∨ t.val = u.length + 2 then (⟨u.length, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, m)
    else (t, m)
  let g : Fin (w.length + 1) × Fin n → Fin (w.length + 1) × Fin n := fun ⟨t, m⟩ =>
    if t.val = u.length + 1 ∨ t.val = u.length + 2 then (⟨u.length + 3, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, m)
    else (t, m)
  apply card_quotient_eq_of_eqvGen f g
  · refine local_stateAdj_preserved (mid₁ := mid) (mid₂ := mid) rfl s₀ (bool3 false false true)
      (bool3 true false false) id (fun _ _ h => eqvGen_stateAdj_rel h) f ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [f]; split_ifs <;> simp [mid] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid] at hr; interval_cases r
      · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨0, by simp [mid]⟩ m (by simp [mid]; omega) (by simp [mid]; omega))
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨1, by simp [mid]⟩ m rfl)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨2, by simp [mid]⟩ m rfl)
        exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2 e3)
    · intro ⟨r, hr⟩ m hb _
      simp [mid] at hr; interval_cases r
      · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · simp [bool3] at hb
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [bool3] at hb
      · simp [bool3] at hb
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨0, by simp [mid]⟩ m₁ m₂ rfl h1 h2)
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [bool3] at hb
      · simp [bool3] at hb
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨1, by simp [mid]⟩ m₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨2, by simp [mid]⟩ m₁ rfl)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_cap (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨0, by simp [mid]⟩ m₁ m₂ rfl h1 h2)
        have e4 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨1, by simp [mid]⟩ m₂ rfl)
        have e5 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨2, by simp [mid]⟩ m₂ rfl)
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ e1 e2))
          (Relation.EqvGen.trans _ _ _ e3 (Relation.EqvGen.trans _ _ _ e4 e5))
  · refine local_stateAdj_preserved (mid₁ := mid) (mid₂ := mid) rfl s₀ (bool3 true false false)
      (bool3 false false true) id (fun _ _ h => eqvGen_stateAdj_rel h) g ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [g]; split_ifs <;> simp [mid] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 false false true) ⟨0, by simp [mid]⟩ m rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 false false true) ⟨1, by simp [mid]⟩ m rfl)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 false false true) ⟨2, by simp [mid]⟩ m (by simp [mid]; omega) (by simp [mid]; omega))
        exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2 e3)
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m hb _
      simp [mid] at hr; interval_cases r
      · simp [bool3] at hb
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 false false true) ⟨0, by simp [mid]⟩ m₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 false false true) ⟨1, by simp [mid]⟩ m₁ rfl)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_cup (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 false false true) ⟨2, by simp [mid]⟩ m₁ m₂ rfl h1 h2)
        have e4 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 false false true) ⟨0, by simp [mid]⟩ m₂ rfl)
        have e5 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 false false true) ⟨1, by simp [mid]⟩ m₂ rfl)
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ e1 e2)
          (Relation.EqvGen.trans _ _ _ e3 (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ e4 e5)))
      · simp [bool3] at hb
      · simp [bool3] at hb
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cap ⟨2, by simp [mid]⟩ m₁ m₂ rfl h1 h2)
      · simp [bool3] at hb
      · simp [bool3] at hb
  · rintro ⟨t, m⟩
    dsimp only [f]; split_ifs with h1
    · dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
      rcases h1 with h1 | h1
      · have ht : t = ⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h1
        rw [ht]
        exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp⟩ m rfl)
      · have ht : t = ⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h1
        rw [ht]
        exact Relation.EqvGen.trans _ _ _
          (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp⟩ m rfl))
          (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp⟩ m rfl))
    · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
  · rintro ⟨t, m⟩
    dsimp only [g]; split_ifs with h1
    · dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
      rcases h1 with h1 | h1
      · have ht : t = ⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h1
        rw [ht]
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
          (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp⟩ m rfl))
          (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp⟩ m rfl)))
      · have ht : t = ⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h1
        rw [ht]
        exact Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp⟩ m rfl))
    · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _

set_option maxHeartbeats 800000 in
lemma numLoops_3_tft (n : ℕ) (u v : List (ℕ × Bool)) (a b : ℕ) (p : Bool)
    (ha : a + 1 < n) (s₀ : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [(a, p), (b, p), (a, p)] ++ v)
        (joinState u [(a, p), (b, p), (a, p)] v s₀ (bool3 true false true)) =
      numLoops n (u ++ [(a, p), (b, p), (a, p)] ++ v)
        (joinState u [(a, p), (b, p), (a, p)] v s₀ (bool3 true false false)) + 1 := by
  set mid : List (ℕ × Bool) := [(a, p), (b, p), (a, p)]
  set w := u ++ mid ++ v
  let f : Fin (w.length + 1) × Fin n → Option (Fin (w.length + 1) × Fin n) := fun ⟨t, m⟩ =>
    if (t.val = u.length + 1 ∨ t.val = u.length + 2) ∧ (m.val = a ∨ m.val = a + 1) then none
    else some (t, m)
  let g : Option (Fin (w.length + 1) × Fin n) → Fin (w.length + 1) × Fin n := fun o =>
    match o with
    | none => (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a, by omega⟩)
    | some ⟨t, m⟩ =>
        if (t.val = u.length + 1 ∨ t.val = u.length + 2) ∧ (m.val = a ∨ m.val = a + 1) then
          (⟨u.length + 3, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, m)
        else (t, m)
  apply card_quotient_eq_add_one f g
  · refine local_stateAdj_preserved (mid₁ := mid) (mid₂ := mid) rfl s₀ (bool3 true false true)
      (bool3 true false false) Option.some
      (fun _ _ h => eqvGen_optionRel_some_of (eqvGen_stateAdj_rel h)) f ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [f]; split_ifs <;> simp [mid] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨0, by simp [mid]⟩ m (by simp [mid]; omega) (by simp [mid]; omega)))
      · dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        · exact Relation.EqvGen.refl _
        · exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp [mid]⟩ m rfl))
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp [mid]⟩ m rfl))
    · intro ⟨r, hr⟩ m hb _
      simp [mid] at hr; interval_cases r
      · simp [bool3] at hb
      · dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        · exact Relation.EqvGen.refl _
        · exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp [mid]⟩ m rfl))
      · simp [bool3] at hb
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨0, by simp [mid]⟩ m₁ m₂ rfl h1 h2))
      · simp [bool3] at hb
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact Relation.EqvGen.refl _
      · simp [bool3] at hb
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨1, by simp [mid]⟩ m₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨2, by simp [mid]⟩ m₁ rfl)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_cap (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨0, by simp [mid]⟩ m₁ m₂ rfl h1 h2)
        have e4 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨1, by simp [mid]⟩ m₂ rfl)
        have e5 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨2, by simp [mid]⟩ m₂ rfl)
        exact eqvGen_optionRel_some_of (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ e1 e2))
          (Relation.EqvGen.trans _ _ _ e3 (Relation.EqvGen.trans _ _ _ e4 e5)))
  · refine local_stateAdj_preserved (mid₁ := mid) (mid₂ := mid) rfl s₀ (bool3 true false false)
      (bool3 true false true) id (fun _ _ h => eqvGen_stateAdj_rel h) (fun x => g (some x)) ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [g]; split_ifs <;> simp [mid] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨0, by simp [mid]⟩ m (by simp [mid]; omega) (by simp [mid]; omega))
      · dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        · exact Relation.EqvGen.refl _
        · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp [mid]⟩ m rfl)
      · simp [mid] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨2, by simp [mid]⟩ m (by simp [mid]; omega) (by simp [mid]; omega))
    · intro ⟨r, hr⟩ m hb _
      simp [mid] at hr; interval_cases r
      · simp [bool3] at hb
      · dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        · exact Relation.EqvGen.refl _
        · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp [mid]⟩ m rfl)
      · dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        · exact Relation.EqvGen.refl _
        · exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨2, by simp [mid]⟩ m (by simp [mid]; omega) (by simp [mid]; omega))
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨0, by simp [mid]⟩ m₁ m₂ rfl h1 h2)
      · simp [bool3] at hb
      · simp [bool3] at hb
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cap ⟨2, by simp [mid]⟩ m₁ m₂ rfl h1 h2)
      · simp [bool3] at hb
      · simp [bool3] at hb
  · rintro ⟨t, m⟩
    dsimp only [f, Fin.val_mk]; split_ifs with h1
    · dsimp only [g]
      have ha_cap := eqvGen_stateAdj_rel (stateAdj_mid_cap (n := n) (u := u) (mid := mid) (v := v)
        (s₀ := s₀) (b := bool3 true false true) ⟨0, by simp [mid]⟩ ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl rfl rfl)
      have ha_vert0 := eqvGen_stateAdj_rel (stateAdj_mid_vert (n := n) (u := u) (mid := mid) (v := v)
        (s₀ := s₀) (b := bool3 true false true) ⟨1, by simp [mid]⟩ ⟨a, by omega⟩ rfl)
      have ha_vert1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (n := n) (u := u) (mid := mid) (v := v)
        (s₀ := s₀) (b := bool3 true false true) ⟨1, by simp [mid]⟩ ⟨a + 1, ha⟩ rfl)
      rcases h1 with ⟨ht1 | ht2, hm1 | hm2⟩
      · have ht : t = ⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht1
        have hm : m = ⟨a, by omega⟩ := by ext; exact hm1
        rw [ht, hm]; exact Relation.EqvGen.refl _
      · have ht : t = ⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht1
        have hm : m = ⟨a + 1, ha⟩ := by ext; exact hm2
        rw [ht, hm]; exact ha_cap
      · have ht : t = ⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht2
        have hm : m = ⟨a, by omega⟩ := by ext; exact hm1
        rw [ht, hm]; exact ha_vert0
      · have ht : t = ⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht2
        have hm : m = ⟨a + 1, ha⟩ := by ext; exact hm2
        rw [ht, hm]; exact Relation.EqvGen.trans _ _ _ ha_cap ha_vert1
    · dsimp only [g, Fin.val_mk]; simp only [h1, ↓reduceIte]; exact Relation.EqvGen.refl _
  · intro o
    cases o with
    | none =>
        dsimp only [g]; dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
    | some x =>
        rcases x with ⟨t, m⟩
        dsimp only [g, Fin.val_mk]; split_ifs with h1
        · dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
          rcases h1.1 with ht1 | ht2
          · have ht : t = ⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht1
            rw [ht]
            exact eqvGen_optionRel_some_of (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
              (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp⟩ m rfl))
              (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp⟩ m rfl))))
          · have ht : t = ⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht2
            rw [ht]
            exact eqvGen_optionRel_some_of (Relation.EqvGen.symm _ _
              (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp⟩ m rfl)))
        · dsimp only [f, Fin.val_mk]; simp only [h1, ↓reduceIte]; exact Relation.EqvGen.refl _

set_option maxHeartbeats 1200000 in
lemma numLoops_3_ttt (n : ℕ) (u v : List (ℕ × Bool)) (a b : ℕ) (p : Bool)
    (ha : a + 1 < n) (hb : b + 1 < n) (hab : b = a + 1 ∨ a = b + 1)
    (s₀ : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [(a, p), (b, p), (a, p)] ++ v)
        (joinState u [(a, p), (b, p), (a, p)] v s₀ (bool3 true true true)) =
      numLoops n (u ++ [(a, p), (b, p), (a, p)] ++ v)
        (joinState u [(a, p), (b, p), (a, p)] v s₀ (bool3 true false false)) := by
  set mid : List (ℕ × Bool) := [(a, p), (b, p), (a, p)]
  set w := u ++ mid ++ v
  let c : Fin n := if h : b = a + 1 then ⟨a + 2, by omega⟩ else ⟨b, by omega⟩
  have hc_ne_a : c.val ≠ a ∧ c.val ≠ a + 1 := by
    by_cases h : b = a + 1 <;> simp [c, h] <;> omega
  have hmem_b : ∀ m : Fin n, (m.val = b ∨ m.val = b + 1) →
      (m.val = a ∨ m.val = a + 1 ∨ m.val = c.val) := by
    intro m hm; by_cases h : b = a + 1 <;> simp [c, h] <;> omega
  have hchain :
      Relation.EqvGen (StateAdj n w (joinState u mid v s₀ (bool3 true true true)))
        (⟨u.length, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) ∧
      Relation.EqvGen (StateAdj n w (joinState u mid v s₀ (bool3 true true true)))
        (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a, by omega⟩) ∧
      Relation.EqvGen (StateAdj n w (joinState u mid v s₀ (bool3 true true true)))
        (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a + 1, ha⟩) ∧
      Relation.EqvGen (StateAdj n w (joinState u mid v s₀ (bool3 true true true)))
        (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a, by omega⟩) ∧
      Relation.EqvGen (StateAdj n w (joinState u mid v s₀ (bool3 true true true)))
        (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a + 1, ha⟩) ∧
      Relation.EqvGen (StateAdj n w (joinState u mid v s₀ (bool3 true true true)))
        (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) ∧
      Relation.EqvGen (StateAdj n w (joinState u mid v s₀ (bool3 true true true)))
        (⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 3, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) := by
    have e_pass0 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid) (v := v)
      (s₀ := s₀) (b := bool3 true true true) ⟨0, by simp [mid]⟩ c (by simp [mid]; omega) (by simp [mid]; omega))
    have e_pass2 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid) (v := v)
      (s₀ := s₀) (b := bool3 true true true) ⟨2, by simp [mid]⟩ c (by simp [mid]; omega) (by simp [mid]; omega))
    have e_cap0 := eqvGen_stateAdj_rel (stateAdj_mid_cap (n := n) (u := u) (mid := mid) (v := v)
      (s₀ := s₀) (b := bool3 true true true) ⟨0, by simp [mid]⟩ ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl rfl rfl)
    have e_cup2 := eqvGen_stateAdj_rel (stateAdj_mid_cup (n := n) (u := u) (mid := mid) (v := v)
      (s₀ := s₀) (b := bool3 true true true) ⟨2, by simp [mid]⟩ ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl rfl rfl)
    let R := StateAdj n w (joinState u mid v s₀ (bool3 true true true))
    rcases hab with hba | hab'
    · have hc_val : c = ⟨a + 2, by omega⟩ := by ext; simp [c, hba]
      have e_cup1 := eqvGen_stateAdj_rel (stateAdj_mid_cup (n := n) (u := u) (mid := mid) (v := v)
        (s₀ := s₀) (b := bool3 true true true) ⟨1, by simp [mid]⟩ ⟨a + 1, ha⟩ c rfl (by simp [mid]; omega) (by simp [mid, hc_val]; omega))
      have e_cap1 := eqvGen_stateAdj_rel (stateAdj_mid_cap (n := n) (u := u) (mid := mid) (v := v)
        (s₀ := s₀) (b := bool3 true true true) ⟨1, by simp [mid]⟩ ⟨a + 1, ha⟩ c rfl (by simp [mid]; omega) (by simp [mid, hc_val]; omega))
      have e_pass1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (n := n) (u := u) (mid := mid) (v := v)
        (s₀ := s₀) (b := bool3 true true true) ⟨1, by simp [mid]⟩ ⟨a, by omega⟩ (by simp [mid]; omega) (by simp [mid]; omega))
      have h1a1 : Relation.EqvGen R (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a + 1, ha⟩) :=
        Relation.EqvGen.symm _ _ e_cup1
      have h1a : Relation.EqvGen R (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a, by omega⟩) :=
        Relation.EqvGen.trans _ _ _ h1a1 (Relation.EqvGen.symm _ _ e_cap0)
      have h2a : Relation.EqvGen R (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a, by omega⟩) :=
        Relation.EqvGen.trans _ _ _ h1a e_pass1
      have h2a1 : Relation.EqvGen R (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a + 1, ha⟩) :=
        Relation.EqvGen.trans _ _ _ h2a e_cup2
      have h2c : Relation.EqvGen R (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) :=
        Relation.EqvGen.trans _ _ _ h2a1 e_cap1
      exact ⟨e_pass0, h1a, h1a1, h2a, h2a1, h2c, e_pass2⟩
    · have hnba : ¬ (b = a + 1) := by omega
      have hc_val : c = ⟨b, by omega⟩ := by ext; simp [c, hnba]
      have e_cup1 := eqvGen_stateAdj_rel (stateAdj_mid_cup (n := n) (u := u) (mid := mid) (v := v)
        (s₀ := s₀) (b := bool3 true true true) ⟨1, by simp [mid]⟩ c ⟨a, by omega⟩ rfl (by simp [mid, hc_val]) (by simp [mid]; omega))
      have e_cap1 := eqvGen_stateAdj_rel (stateAdj_mid_cap (n := n) (u := u) (mid := mid) (v := v)
        (s₀ := s₀) (b := bool3 true true true) ⟨1, by simp [mid]⟩ c ⟨a, by omega⟩ rfl (by simp [mid, hc_val]) (by simp [mid]; omega))
      have e_pass1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (n := n) (u := u) (mid := mid) (v := v)
        (s₀ := s₀) (b := bool3 true true true) ⟨1, by simp [mid]⟩ ⟨a + 1, ha⟩ (by simp [mid]; omega) (by simp [mid]; omega))
      have h1a : Relation.EqvGen R (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a, by omega⟩) := e_cup1
      have h1a1 : Relation.EqvGen R (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a + 1, ha⟩) :=
        Relation.EqvGen.trans _ _ _ h1a e_cap0
      have h2a1 : Relation.EqvGen R (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a + 1, ha⟩) :=
        Relation.EqvGen.trans _ _ _ h1a1 e_pass1
      have h2a : Relation.EqvGen R (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨a, by omega⟩) :=
        Relation.EqvGen.trans _ _ _ h2a1 (Relation.EqvGen.symm _ _ e_cup2)
      have h2c : Relation.EqvGen R (⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) (⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c) :=
        Relation.EqvGen.trans _ _ _ h2a (Relation.EqvGen.symm _ _ e_cap1)
      exact ⟨e_pass0, h1a, h1a1, h2a, h2a1, h2c, e_pass2⟩
  let f : Fin (w.length + 1) × Fin n → Fin (w.length + 1) × Fin n := fun ⟨t, m⟩ =>
    if (t.val = u.length + 1 ∨ t.val = u.length + 2) ∧ (m.val = a ∨ m.val = a + 1 ∨ m.val = c.val) then
      (⟨u.length, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, c)
    else (t, m)
  let g : Fin (w.length + 1) × Fin n → Fin (w.length + 1) × Fin n := fun ⟨t, m⟩ =>
    if t.val = u.length + 1 ∨ t.val = u.length + 2 then (⟨u.length + 3, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩, m)
    else (t, m)
  apply card_quotient_eq_of_eqvGen f g
  · refine local_stateAdj_preserved (mid₁ := mid) (mid₂ := mid) rfl s₀ (bool3 true true true)
      (bool3 true false false) id (fun _ _ h => eqvGen_stateAdj_rel h) f ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [f]; split_ifs <;> simp [mid] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs with hc1 hc2 <;> try omega
        · have hmc : m = c := by ext; omega
          rw [hmc]; exact Relation.EqvGen.refl _
        · exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨0, by simp [mid]⟩ m (by simp [mid]; omega) (by simp [mid]; omega))
      · dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        · exact Relation.EqvGen.refl _
        · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp [mid]⟩ m rfl)
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs with hc1 hc2 <;> try omega
        · have hmc : m = c := by ext; omega
          rw [hmc]
          have e1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid) (v := v)
            (s₀ := s₀) (b := bool3 true false false) ⟨0, by simp [mid]⟩ c (by simp [mid]; omega) (by simp [mid]; omega))
          have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
            (s₀ := s₀) (b := bool3 true false false) ⟨1, by simp [mid]⟩ c rfl)
          have e3 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
            (s₀ := s₀) (b := bool3 true false false) ⟨2, by simp [mid]⟩ c rfl)
          exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2 e3)
        · exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp [mid]⟩ m rfl)
    · intro ⟨r, hr⟩ _ hb _
      simp [mid] at hr; interval_cases r <;> simp [bool3] at hb
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨0, by simp [mid]⟩ m₁ m₂ rfl h1 h2)
      · simp [mid] at h1 h2
        have hm1 := hmem_b m₁ (Or.inl h1)
        have hm2 := hmem_b m₂ (Or.inr h2)
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact Relation.EqvGen.refl _
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact Relation.EqvGen.refl _
      · simp [mid] at h1 h2
        have hm1 := hmem_b m₁ (Or.inl h1)
        have hm2 := hmem_b m₂ (Or.inr h2)
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact Relation.EqvGen.refl _
      · simp [mid] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨1, by simp [mid]⟩ m₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨2, by simp [mid]⟩ m₁ rfl)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_cap (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨0, by simp [mid]⟩ m₁ m₂ rfl h1 h2)
        have e4 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨1, by simp [mid]⟩ m₂ rfl)
        have e5 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid) (v := v)
          (s₀ := s₀) (b := bool3 true false false) ⟨2, by simp [mid]⟩ m₂ rfl)
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ e1 e2))
          (Relation.EqvGen.trans _ _ _ e3 (Relation.EqvGen.trans _ _ _ e4 e5))
  · refine local_stateAdj_preserved (mid₁ := mid) (mid₂ := mid) rfl s₀ (bool3 true false false)
      (bool3 true true true) id (fun _ _ h => eqvGen_stateAdj_rel h) g ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [g]; split_ifs <;> simp [mid] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        by_cases hmc : m = c
        · rw [hmc]
          exact Relation.EqvGen.trans _ _ _ hchain.1
            (Relation.EqvGen.trans _ _ _ hchain.2.2.2.2.2.1 hchain.2.2.2.2.2.2)
        · have hmb : m.val ≠ b ∧ m.val ≠ b + 1 := by
            have : m.val ≠ c.val := fun h => hmc (Fin.ext h)
            by_cases h : b = a + 1 <;> simp [c, h] at this <;> omega
          have e1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid) (v := v)
            (s₀ := s₀) (b := bool3 true true true) ⟨0, by simp [mid]⟩ m (by simp [mid]; omega) (by simp [mid]; omega))
          have e2 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid) (v := v)
            (s₀ := s₀) (b := bool3 true true true) ⟨1, by simp [mid]⟩ m (by simp [mid]; omega) (by simp [mid]; omega))
          have e3 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid) (v := v)
            (s₀ := s₀) (b := bool3 true true true) ⟨2, by simp [mid]⟩ m (by simp [mid]; omega) (by simp [mid]; omega))
          exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2 e3)
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m hb _
      simp [mid] at hr; interval_cases r
      · simp [bool3] at hb
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨0, by simp [mid]⟩ m₁ m₂ rfl h1 h2)
      · simp [bool3] at hb
      · simp [bool3] at hb
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid] at hr; interval_cases r
      · simp [mid] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cap ⟨2, by simp [mid]⟩ m₁ m₂ rfl h1 h2)
      · simp [bool3] at hb
      · simp [bool3] at hb
  · rintro ⟨t, m⟩
    dsimp only [f, Fin.val_mk]; split_ifs with h1
    · dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
      rcases h1 with ⟨ht1 | ht2, hm1 | hm2 | hm3⟩
      · have ht : t = ⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht1
        have hm : m = ⟨a, by omega⟩ := by ext; exact hm1
        rw [ht, hm]; exact Relation.EqvGen.trans _ _ _ hchain.1 hchain.2.1
      · have ht : t = ⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht1
        have hm : m = ⟨a + 1, ha⟩ := by ext; exact hm2
        rw [ht, hm]; exact Relation.EqvGen.trans _ _ _ hchain.1 hchain.2.2.1
      · have ht : t = ⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht1
        have hm : m = c := by ext; exact hm3
        rw [ht, hm]; exact hchain.1
      · have ht : t = ⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht2
        have hm : m = ⟨a, by omega⟩ := by ext; exact hm1
        rw [ht, hm]; exact Relation.EqvGen.trans _ _ _ hchain.1 hchain.2.2.2.1
      · have ht : t = ⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht2
        have hm : m = ⟨a + 1, ha⟩ := by ext; exact hm2
        rw [ht, hm]; exact Relation.EqvGen.trans _ _ _ hchain.1 hchain.2.2.2.2.1
      · have ht : t = ⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht2
        have hm : m = c := by ext; exact hm3
        rw [ht, hm]; exact Relation.EqvGen.trans _ _ _ hchain.1 hchain.2.2.2.2.2.1
    · dsimp only [g, Fin.val_mk]; split_ifs with h2
      · have hm_out : m.val ≠ a ∧ m.val ≠ a + 1 ∧ m.val ≠ b ∧ m.val ≠ b + 1 := by
          have : ¬ (m.val = a ∨ m.val = a + 1 ∨ m.val = c.val) := fun hm => h1 ⟨h2, hm⟩
          by_cases h : b = a + 1 <;> simp [c, h] at this <;> omega
        rcases h2 with ht1 | ht2
        · have ht : t = ⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht1
          rw [ht]
          exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
            (eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨1, by simp⟩ m (by simp; omega) (by simp; omega)))
            (eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨2, by simp⟩ m (by simp; omega) (by simp; omega))))
        · have ht : t = ⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht2
          rw [ht]
          exact Relation.EqvGen.symm _ _
            (eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨2, by simp⟩ m (by simp; omega) (by simp; omega)))
      · exact Relation.EqvGen.refl _
  · rintro ⟨t, m⟩
    dsimp only [g, Fin.val_mk]; split_ifs with h1
    · dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
      rcases h1 with ht1 | ht2
      · have ht : t = ⟨u.length + 1, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht1
        rw [ht]
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
          (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨1, by simp⟩ m rfl))
          (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp⟩ m rfl)))
      · have ht : t = ⟨u.length + 2, by simp only [w, mid, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact ht2
        rw [ht]
        exact Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp⟩ m rfl))
    · dsimp only [f, Fin.val_mk]; split_ifs with h2
      · exact absurd h2.1 h1
      · exact Relation.EqvGen.refl _

set_option maxHeartbeats 800000 in
lemma numLoops_3_shift2 (n : ℕ) (u v : List (ℕ × Bool)) (a b c d : ℕ) (p : Bool)
    (s₀ : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [(a, p), (b, p), (c, p)] ++ v)
        (joinState u [(a, p), (b, p), (c, p)] v s₀ (bool3 true true false)) =
      numLoops n (u ++ [(d, p), (a, p), (b, p)] ++ v)
        (joinState u [(d, p), (a, p), (b, p)] v s₀ (bool3 false true true)) := by
  set mid₁ : List (ℕ × Bool) := [(a, p), (b, p), (c, p)]
  set mid₂ : List (ℕ × Bool) := [(d, p), (a, p), (b, p)]
  set w₁ := u ++ mid₁ ++ v
  set w₂ := u ++ mid₂ ++ v
  have hm : mid₁.length = mid₂.length := rfl
  let f : Fin (w₁.length + 1) × Fin n → Fin (w₂.length + 1) × Fin n := fun ⟨t, m⟩ =>
    if t.val = u.length + 1 then (⟨u.length + 2, by simp only [w₂, mid₂, List.length_append, List.length_cons, List.length_nil]; omega⟩, m)
    else if t.val = u.length + 2 then (⟨u.length + 3, by simp only [w₂, mid₂, List.length_append, List.length_cons, List.length_nil]; omega⟩, m)
    else (⟨t.val, by have ht := t.isLt; simp [w₁, w₂, mid₁, mid₂] at ht ⊢; omega⟩, m)
  let g : Fin (w₂.length + 1) × Fin n → Fin (w₁.length + 1) × Fin n := fun ⟨t, m⟩ =>
    if t.val = u.length + 1 then (⟨u.length, by simp only [w₁, mid₁, List.length_append, List.length_cons, List.length_nil]; omega⟩, m)
    else if t.val = u.length + 2 then (⟨u.length + 1, by simp only [w₁, mid₁, List.length_append, List.length_cons, List.length_nil]; omega⟩, m)
    else (⟨t.val, by have ht := t.isLt; simp [w₁, w₂, mid₁, mid₂] at ht ⊢; omega⟩, m)
  apply card_quotient_eq_of_eqvGen f g
  · refine local_stateAdj_preserved hm s₀ (bool3 true true false) (bool3 false true true) id
      (fun _ _ h => eqvGen_stateAdj_rel h) f ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [f]; split_ifs <;> simp [mid₁] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid₁] at hr; interval_cases r
      · simp [mid₁] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true true) ⟨0, by simp [mid₂]⟩ m rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true true) ⟨1, by simp [mid₂]⟩ m (by simp [mid₂]; omega) (by simp [mid₂]; omega))
        exact Relation.EqvGen.trans _ _ _ e1 e2
      · simp [mid₁] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨2, by simp [mid₂]⟩ m (by simp [mid₂]; omega) (by simp [mid₂]; omega))
      · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m hb _
      simp [mid₁] at hr; interval_cases r
      · simp [bool3] at hb
      · simp [bool3] at hb
      · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₁] at hr; interval_cases r
      · simp [mid₁] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true true) ⟨0, by simp [mid₂]⟩ m₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_cup (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true true) ⟨1, by simp [mid₂]⟩ m₁ m₂ rfl h1 h2)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₂) (v := v)
          (s₀ := s₀) (b := bool3 false true true) ⟨0, by simp [mid₂]⟩ m₂ rfl)
        exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2 (Relation.EqvGen.symm _ _ e3))
      · simp [mid₁] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨2, by simp [mid₂]⟩ m₁ m₂ rfl h1 h2)
      · simp [bool3] at hb
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₁] at hr; interval_cases r
      · simp [mid₁] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cap ⟨1, by simp [mid₂]⟩ m₁ m₂ rfl h1 h2)
      · simp [mid₁] at h1 h2
        dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cap ⟨2, by simp [mid₂]⟩ m₁ m₂ rfl h1 h2)
      · simp [bool3] at hb
  · refine local_stateAdj_preserved hm.symm s₀ (bool3 false true true) (bool3 true true false) id
      (fun _ _ h => eqvGen_stateAdj_rel h) g ?_ ?_ ?_ ?_ ?_
    · intro t m ht; dsimp [g]; split_ifs <;> simp [mid₂] at ht ⊢ <;> omega
    · intro ⟨r, hr⟩ m h1 h2
      simp [mid₂] at hr; interval_cases r
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · simp [mid₂] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_pass ⟨0, by simp [mid₁]⟩ m (by simp [mid₁]; omega) (by simp [mid₁]; omega))
      · simp [mid₂] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_pass (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true true false) ⟨1, by simp [mid₁]⟩ m (by simp [mid₁]; omega) (by simp [mid₁]; omega))
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true true false) ⟨2, by simp [mid₁]⟩ m rfl)
        exact Relation.EqvGen.trans _ _ _ e1 e2
    · intro ⟨r, hr⟩ m hb _
      simp [mid₂] at hr; interval_cases r
      · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
      · simp [bool3] at hb
      · simp [bool3] at hb
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₂] at hr; interval_cases r
      · simp [bool3] at hb
      · simp [mid₂] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨0, by simp [mid₁]⟩ m₁ m₂ rfl h1 h2)
      · simp [mid₂] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cup ⟨1, by simp [mid₁]⟩ m₁ m₂ rfl h1 h2)
    · intro ⟨r, hr⟩ m₁ m₂ hb h1 h2
      simp [mid₂] at hr; interval_cases r
      · simp [bool3] at hb
      · simp [mid₂] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        exact eqvGen_stateAdj_rel (stateAdj_mid_cap ⟨0, by simp [mid₁]⟩ m₁ m₂ rfl h1 h2)
      · simp [mid₂] at h1 h2
        dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
        have e1 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true true false) ⟨2, by simp [mid₁]⟩ m₁ rfl)
        have e2 := eqvGen_stateAdj_rel (stateAdj_mid_cap (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true true false) ⟨1, by simp [mid₁]⟩ m₁ m₂ rfl h1 h2)
        have e3 := eqvGen_stateAdj_rel (stateAdj_mid_vert (u := u) (mid := mid₁) (v := v)
          (s₀ := s₀) (b := bool3 true true false) ⟨2, by simp [mid₁]⟩ m₂ rfl)
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ e1) (Relation.EqvGen.trans _ _ _ e2 e3)
  · rintro ⟨t, m⟩
    dsimp only [f]; split_ifs with h1 h2
    · dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
      have ht : t = ⟨u.length + 1, by simp only [w₁, mid₁, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h1
      rw [ht]; exact Relation.EqvGen.refl _
    · dsimp only [g, Fin.val_mk]; split_ifs <;> try omega
      have ht : t = ⟨u.length + 2, by simp only [w₁, mid₁, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h2
      rw [ht]
      exact Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨2, by simp⟩ m rfl))
    · dsimp only [g, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _
  · rintro ⟨t, m⟩
    dsimp only [g]; split_ifs with h1 h2
    · dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
      have ht : t = ⟨u.length + 1, by simp only [w₂, mid₂, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h1
      rw [ht]
      exact eqvGen_stateAdj_rel (stateAdj_mid_vert ⟨0, by simp⟩ m rfl)
    · dsimp only [f, Fin.val_mk]; split_ifs <;> try omega
      have ht : t = ⟨u.length + 2, by simp only [w₂, mid₂, List.length_append, List.length_cons, List.length_nil]; omega⟩ := by ext; exact h2
      rw [ht]; exact Relation.EqvGen.refl _
    · dsimp only [f, Fin.val_mk]; split_ifs <;> first | omega | exact Relation.EqvGen.refl _

lemma riii_ring_aux {A B d d0 d1 d2 d3 d4 : LaurentPolynomial ℤ}
    (hid : A * B * B + B * B * A + A * B * A * d + A * A * A = B * A * B) :
    B * B * B * d0 + A * B * B * d1 + B * B * A * d1 +
        A * B * A * (d1 * d) + A * A * A * d1 + B * A * B * d2 +
        A * A * B * d3 + B * A * A * d4 =
      B * B * B * d0 + A * B * B * d2 + B * B * A * d2 +
        A * B * A * (d2 * d) + A * A * A * d2 + B * A * B * d1 +
        A * A * B * d4 + B * A * A * d3 := by
  calc
    B * B * B * d0 + A * B * B * d1 + B * B * A * d1 +
        A * B * A * (d1 * d) + A * A * A * d1 + B * A * B * d2 +
        A * A * B * d3 + B * A * A * d4
      = B * B * B * d0 + (A * B * B + B * B * A + A * B * A * d + A * A * A) * d1 +
        B * A * B * d2 + A * A * B * d3 + B * A * A * d4 := by ring
    _ = B * B * B * d0 + (B * A * B) * d1 +
        (A * B * B + B * B * A + A * B * A * d + A * A * A) * d2 +
        A * A * B * d3 + B * A * A * d4 := by rw [hid]
    _ = B * B * B * d0 + A * B * B * d2 + B * B * A * d2 +
        A * B * A * (d2 * d) + A * A * A * d2 + B * A * B * d1 +
        A * A * B * d4 + B * A * A * d3 := by ring

lemma kauffman_riii (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool)
    (hi : i + 2 < n) :
    kauffmanBracket n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) =
      kauffmanBracket n (u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v) := by
  have h1 : u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v =
      u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v := by simp
  have h2 : u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v =
      u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v := by simp
  rw [h1, h2, kauffmanBracket_split, kauffmanBracket_split]
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  apply congrArg (stateWeight (u ++ v) s₀ * ·)
  rw [sum_fin3_bool, sum_fin3_bool]
  simp only [prod_fin3_stateFactor]
  rw [numLoops_3_fff n u v (i, pos) (i + 1, pos) (i, pos) (i + 1, pos) (i, pos) (i + 1, pos) s₀]
  rw [numLoops_3_fft n u v i (i + 1) pos s₀]
  rw [numLoops_3_tft n u v i (i + 1) pos (by omega) s₀]
  rw [numLoops_3_ttt n u v i (i + 1) pos (by omega) (by omega) (Or.inl rfl) s₀]
  rw [numLoops_3_e_shift n u v i (i + 1) i (i + 1) (i + 1) pos s₀]
  rw [numLoops_3_fft n u v (i + 1) i pos s₀]
  rw [numLoops_3_tft n u v (i + 1) i pos (by omega) s₀]
  rw [numLoops_3_ttt n u v (i + 1) i pos (by omega) (by omega) (Or.inr rfl) s₀]
  rw [numLoops_3_e_shift n u v (i + 1) i (i + 1) i i pos s₀]
  rw [numLoops_3_shift2 n u v i (i + 1) i (i + 1) pos s₀]
  rw [numLoops_3_shift2 n u v (i + 1) i (i + 1) i pos s₀]
  simp only [pow_succ]
  exact riii_ring_aux (stateFactor_riii_cancel pos)

/-! ### Section 7: Markov I cyclic invariance -/

def rotIdx (u v : List (ℕ × Bool)) : Fin (u ++ v).length ≃ Fin (v ++ u).length where
  toFun t :=
    if h : t.val < u.length then ⟨v.length + t.val, by simp; omega⟩
    else ⟨t.val - u.length, by have ht := t.isLt; simp at ht ⊢; omega⟩
  invFun t :=
    if h : t.val < v.length then ⟨u.length + t.val, by simp; omega⟩
    else ⟨t.val - v.length, by have ht := t.isLt; simp at ht ⊢; omega⟩
  left_inv t := by
    ext; have ht := t.isLt; simp only [List.length_append] at ht
    by_cases h : t.val < u.length
    · simp [h]
    · simp [h, show t.val - u.length < v.length by omega]; omega
  right_inv t := by
    ext; have ht := t.isLt; simp only [List.length_append] at ht
    by_cases h : t.val < v.length
    · simp [h]
    · simp [h, show t.val - v.length < u.length by omega]; omega

lemma get_rotIdx (u v : List (ℕ × Bool)) (t : Fin (u ++ v).length) :
    (v ++ u).get (rotIdx u v t) = (u ++ v).get t := by
  simp only [List.get_eq_getElem, rotIdx, Equiv.coe_fn_mk]
  by_cases h : t.val < u.length
  · simp only [h, ↓reduceDIte, Fin.val_mk]
    rw [List.getElem_append_right (by omega), List.getElem_append_left h]
    congr 1; omega
  · simp only [h, ↓reduceDIte, Fin.val_mk]
    rw [List.getElem_append_left (by have ht := t.isLt; simp at ht; omega),
      List.getElem_append_right (by omega)]

lemma markov1_edge_preserved (n : ℕ) (u v : List (ℕ × Bool)) (hu : 0 < u.length) (hv : 0 < v.length)
    (s : Fin (u ++ v).length → Bool) :
    let f : Fin ((u ++ v).length + 1) × Fin n → Fin ((v ++ u).length + 1) × Fin n := fun ⟨t, j⟩ =>
      if h : t.val < u.length then (⟨v.length + t.val, by simp; omega⟩, j)
      else (⟨t.val - u.length, by have ht := t.isLt; simp at ht ⊢; omega⟩, j)
    ∀ x y, StateAdj n (u ++ v) s x y →
      Relation.EqvGen (StateAdj n (v ++ u) (s ∘ (rotIdx u v).symm)) (f x) (f y) := by
  intro f x y hxy
  have hget : ∀ (t : Fin (u ++ v).length), (v ++ u).get (rotIdx u v t) = (u ++ v).get t := get_rotIdx u v
  have hs_rot : ∀ (t : Fin (u ++ v).length), (s ∘ (rotIdx u v).symm) (rotIdx u v t) = s t := by
    intro t; simp
  have hcast : ∀ (t : Fin (u ++ v).length) (j : Fin n),
      f (t.castSucc, j) = ((rotIdx u v t).castSucc, j) := by
    intro t j
    dsimp [f, rotIdx]
    split_ifs <;> rfl
  have hsucc : ∀ (t : Fin (u ++ v).length) (j : Fin n),
      Relation.EqvGen (StateAdj n (v ++ u) (s ∘ (rotIdx u v).symm))
        (((rotIdx u v t).succ, j)) (f (t.succ, j)) := by
    intro t j
    dsimp [f, rotIdx]
    by_cases h1 : t.val < u.length
    · by_cases h2 : t.val + 1 < u.length
      · simp only [h1, h2, ↓reduceDIte]
        have : (⟨v.length + t.val, by simp; omega⟩ : Fin (v ++ u).length).succ =
            ⟨v.length + (t.val + 1), by simp; omega⟩ := by ext; simp; omega
        rw [this]; exact Relation.EqvGen.refl _
      · have hteq : t.val + 1 = u.length := by omega
        simp only [h1, h2, ↓reduceDIte]
        have he1 : (⟨v.length + t.val, by simp; omega⟩ : Fin (v ++ u).length).succ =
            ⟨(v ++ u).length, Nat.lt_succ_self _⟩ := by ext; simp; omega
        have he2 : (⟨t.val + 1 - u.length, by simp; omega⟩ : Fin ((v ++ u).length + 1)) =
            ⟨0, Nat.zero_lt_succ _⟩ := by ext; simp; omega
        rw [he1, he2]
        exact Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel (StateAdj.close j))
    · have h2 : ¬ (t.val + 1 < u.length) := by omega
      simp only [h1, h2, ↓reduceDIte]
      have : (⟨t.val - u.length, by have ht := t.isLt; simp at ht ⊢; omega⟩ : Fin (v ++ u).length).succ =
          ⟨t.val + 1 - u.length, by have ht := t.isLt; simp at ht ⊢; omega⟩ := by ext; simp; omega
      rw [this]; exact Relation.EqvGen.refl _
  cases hxy with
  | pass t j h1 h2 =>
      rw [hcast t j]
      rw [← hget t] at h1 h2
      exact Relation.EqvGen.trans _ _ _
        (eqvGen_stateAdj_rel (StateAdj.pass (rotIdx u v t) j h1 h2)) (hsucc t j)
  | vertLeft t j hs hj =>
      rw [hcast t j]
      rw [← hget t] at hj
      rw [← hs_rot t] at hs
      exact Relation.EqvGen.trans _ _ _
        (eqvGen_stateAdj_rel (StateAdj.vertLeft (rotIdx u v t) j hs hj)) (hsucc t j)
  | vertRight t j hs hj =>
      rw [hcast t j]
      rw [← hget t] at hj
      rw [← hs_rot t] at hs
      exact Relation.EqvGen.trans _ _ _
        (eqvGen_stateAdj_rel (StateAdj.vertRight (rotIdx u v t) j hs hj)) (hsucc t j)
  | cup t j₁ j₂ hs h1 h2 =>
      rw [hcast t j₁, hcast t j₂]
      rw [← hget t] at h1 h2
      rw [← hs_rot t] at hs
      exact eqvGen_stateAdj_rel (StateAdj.cup (rotIdx u v t) j₁ j₂ hs h1 h2)
  | cap t j₁ j₂ hs h1 h2 =>
      rw [← hget t] at h1 h2
      rw [← hs_rot t] at hs
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hsucc t j₁))
        (Relation.EqvGen.trans _ _ _
          (eqvGen_stateAdj_rel (StateAdj.cap (rotIdx u v t) j₁ j₂ hs h1 h2)) (hsucc t j₂))
  | close j =>
      have hf0 : f (⟨0, Nat.zero_lt_succ _⟩, j) = (⟨v.length, by simp⟩, j) := by
        dsimp [f]; simp [hu]
      have hfL : f (⟨(u ++ v).length, Nat.lt_succ_self _⟩, j) = (⟨v.length, by simp⟩, j) := by
        dsimp [f]; simp
      rw [hf0, hfL]; exact Relation.EqvGen.refl _

lemma kauffman_markov1 (n : ℕ) (u v : List (ℕ × Bool)) :
    kauffmanBracket n (u ++ v) = kauffmanBracket n (v ++ u) := by
  by_cases hu : u.length = 0
  · rw [List.length_eq_zero_iff.mp hu]; simp
  · by_cases hv : v.length = 0
    · rw [List.length_eq_zero_iff.mp hv]; simp
    · have hu' : 0 < u.length := Nat.pos_of_ne_zero hu
      have hv' : 0 < v.length := Nat.pos_of_ne_zero hv
      unfold kauffmanBracket
      let e : (Fin (u ++ v).length → Bool) ≃ (Fin (v ++ u).length → Bool) :=
        Equiv.arrowCongr (rotIdx u v) (Equiv.refl Bool)
      rw [Fintype.sum_equiv e]
      intro s
      have he_eq : e s = s ∘ (rotIdx u v).symm := rfl
      rw [he_eq]
      apply congrArg₂ HMul.hMul
      · rw [stateWeight_eq_prod, stateWeight_eq_prod]
        rw [Fintype.prod_equiv (rotIdx u v)]
        intro t
        dsimp only [Function.comp_apply]
        rw [Equiv.symm_apply_apply, get_rotIdx]
      · apply congrArg (loopVal ^ ·)
        let f : Fin ((u ++ v).length + 1) × Fin n → Fin ((v ++ u).length + 1) × Fin n := fun ⟨t, j⟩ =>
          if h : t.val < u.length then (⟨v.length + t.val, by simp; omega⟩, j)
          else (⟨t.val - u.length, by have ht := t.isLt; simp at ht ⊢; omega⟩, j)
        let g : Fin ((v ++ u).length + 1) × Fin n → Fin ((u ++ v).length + 1) × Fin n := fun ⟨t, j⟩ =>
          if h : t.val < v.length then (⟨u.length + t.val, by simp; omega⟩, j)
          else (⟨t.val - v.length, by have ht := t.isLt; simp at ht ⊢; omega⟩, j)
        apply card_quotient_eq_of_eqvGen f g
        · exact markov1_edge_preserved n u v hu' hv' s
        · have hsymm : (s ∘ (rotIdx u v).symm) ∘ (rotIdx v u).symm = s := by
            funext t
            exact congrArg s ((rotIdx u v).left_inv t)
          have := markov1_edge_preserved n v u hv' hu' (s ∘ (rotIdx u v).symm)
          rw [hsymm] at this
          exact this
        · rintro ⟨t, j⟩
          dsimp only [f]
          by_cases h1 : t.val < u.length
          · simp only [h1, ↓reduceDIte]
            dsimp only [g]
            simp only [show ¬ (v.length + t.val < v.length) by omega, ↓reduceDIte]
            have : (⟨v.length + t.val - v.length, by simp; omega⟩ : Fin ((u ++ v).length + 1)) = t := by
              ext; simp
            rw [this]; exact Relation.EqvGen.refl _
          · simp only [h1, ↓reduceDIte]
            dsimp only [g]
            by_cases h2 : t.val - u.length < v.length
            · simp only [h2, ↓reduceDIte]
              have : (⟨u.length + (t.val - u.length), by simp; omega⟩ : Fin ((u ++ v).length + 1)) = t := by
                ext; simp; omega
              rw [this]; exact Relation.EqvGen.refl _
            · simp only [h2, ↓reduceDIte]
              have hteq : t = ⟨(u ++ v).length, Nat.lt_succ_self _⟩ := by
                ext; have ht := t.isLt; simp at ht ⊢; omega
              have h0 : (⟨t.val - u.length - v.length, by have ht := t.isLt; simp at ht ⊢; omega⟩ :
                  Fin ((u ++ v).length + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := by
                ext; have ht := t.isLt; simp at ht ⊢; omega
              rw [h0, hteq]
              exact eqvGen_stateAdj_rel (StateAdj.close j)
        · rintro ⟨t, j⟩
          dsimp only [g]
          by_cases h1 : t.val < v.length
          · simp only [h1, ↓reduceDIte]
            dsimp only [f]
            simp only [show ¬ (u.length + t.val < u.length) by omega, ↓reduceDIte]
            have : (⟨u.length + t.val - u.length, by simp; omega⟩ : Fin ((v ++ u).length + 1)) = t := by
              ext; simp
            rw [this]; exact Relation.EqvGen.refl _
          · simp only [h1, ↓reduceDIte]
            dsimp only [f]
            by_cases h2 : t.val - v.length < u.length
            · simp only [h2, ↓reduceDIte]
              have : (⟨v.length + (t.val - v.length), by simp; omega⟩ : Fin ((v ++ u).length + 1)) = t := by
                ext; simp; omega
              rw [this]; exact Relation.EqvGen.refl _
            · simp only [h2, ↓reduceDIte]
              have hteq : t = ⟨(v ++ u).length, Nat.lt_succ_self _⟩ := by
                ext; have ht := t.isLt; simp at ht ⊢; omega
              have h0 : (⟨t.val - v.length - u.length, by have ht := t.isLt; simp at ht ⊢; omega⟩ :
                  Fin ((v ++ u).length + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := by
                ext; have ht := t.isLt; simp at ht ⊢; omega
              rw [h0, hteq]
              exact eqvGen_stateAdj_rel (StateAdj.close j)

/-! ### Section 8: Markov II stabilization & Jones bracket invariance -/

def ext1 (w : List (ℕ × Bool)) (g : ℕ × Bool) (s : Fin w.length → Bool) (b : Bool) :
    Fin (w ++ [g]).length → Bool := fun t =>
  if h : t.val < w.length then s ⟨t.val, h⟩ else b

lemma stateAdj_last_strand_pass {n : ℕ} {w : List (ℕ × Bool)} {g : ℕ × Bool}
    (hw : ValidBraid n w) (s : Fin w.length → Bool) (b : Bool)
    (t : ℕ) (ht : t ≤ w.length) :
    Relation.EqvGen (StateAdj (n + 1) (w ++ [g]) (ext1 w g s b))
      (⟨0, Nat.zero_lt_succ _⟩, ⟨n, Nat.lt_succ_self n⟩)
      (⟨t, by simp; omega⟩, ⟨n, Nat.lt_succ_self n⟩) := by
  induction t with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
      refine Relation.EqvGen.trans _ _ _ (ih (by omega)) ?_
      let tk : Fin (w ++ [g]).length := ⟨k, by simp; omega⟩
      have hget : (w ++ [g]).get tk = w.get ⟨k, by omega⟩ := by
        simp only [List.get_eq_getElem, tk]
        rw [List.getElem_append_left (by omega)]
      have hvalid := validBraid_get hw ⟨k, by omega⟩
      rw [← hget] at hvalid
      exact eqvGen_stateAdj_rel (StateAdj.pass tk ⟨n, Nat.lt_succ_self n⟩ (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega))

lemma numLoops_markov2_false (n : ℕ) (w : List (ℕ × Bool)) (pos : Bool)
    (hw : ValidBraid n w) (s : Fin w.length → Bool) :
    numLoops (n + 1) (w ++ [(n - 1, pos)]) (ext1 w (n - 1, pos) s false) =
      numLoops n w s + 1 := by
  set g0 : ℕ × Bool := (n - 1, pos)
  set w' := w ++ [g0]
  set s' := ext1 w g0 s false
  let f : Fin (w'.length + 1) × Fin (n + 1) → Option (Fin (w.length + 1) × Fin n) := fun ⟨t, j⟩ =>
    if h : j.val < n then
      some (if ht : t.val ≤ w.length then ⟨t.val, by omega⟩ else ⟨w.length, Nat.lt_succ_self _⟩, ⟨j.val, h⟩)
    else none
  let g : Option (Fin (w.length + 1) × Fin n) → Fin (w'.length + 1) × Fin (n + 1) := fun o =>
    match o with
    | none => (⟨0, Nat.zero_lt_succ _⟩, ⟨n, Nat.lt_succ_self n⟩)
    | some ⟨t, j⟩ => (⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩, ⟨j.val, by omega⟩)
  have hlast_vert : ∀ j : Fin (n + 1),
      StateAdj (n + 1) w' s' (⟨w.length, by simp [w']⟩, j) (⟨w.length + 1, by simp [w']⟩, j) := by
    intro j
    have hs : s' ⟨w.length, by simp [w']⟩ = false := by simp [s', ext1]
    exact stateAdj_vert ⟨w.length, by simp [w']⟩ j hs
  apply card_quotient_eq_add_one f g
  · intro x y hxy
    cases hxy with
    | pass t j h1 h2 =>
        by_cases hj : j.val < n
        · by_cases ht : t.val < w.length
          · dsimp [f]; simp only [hj, ht, Nat.le_of_lt ht, Nat.succ_le_of_lt ht, ↓reduceDIte]
            have hget : w'.get t = w.get ⟨t.val, ht⟩ := by
              simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left ht]
            rw [hget] at h1 h2
            exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (StateAdj.pass ⟨t.val, ht⟩ ⟨j.val, hj⟩ h1 h2))
          · dsimp [f]; simp only [hj, ↓reduceDIte]
            have hteq : t.val = w.length := by have := t.isLt; simp [w'] at this; omega
            simp only [hteq, le_refl, show ¬ (w.length + 1 ≤ w.length) by omega, ↓reduceDIte]
            exact Relation.EqvGen.refl _
        · dsimp [f]; simp only [hj, ↓reduceDIte]; exact Relation.EqvGen.refl _
    | vertLeft t j hs hj' =>
        by_cases hj : j.val < n
        · by_cases ht : t.val < w.length
          · dsimp [f]; simp only [hj, ht, Nat.le_of_lt ht, Nat.succ_le_of_lt ht, ↓reduceDIte]
            have hs0 : s ⟨t.val, ht⟩ = false := by simpa [s', ext1, ht] using hs
            have hget : w'.get t = w.get ⟨t.val, ht⟩ := by
              simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left ht]
            rw [hget] at hj'
            exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (StateAdj.vertLeft ⟨t.val, ht⟩ ⟨j.val, hj⟩ hs0 hj'))
          · dsimp [f]; simp only [hj, ↓reduceDIte]
            have hteq : t.val = w.length := by have := t.isLt; simp [w'] at this; omega
            simp only [hteq, le_refl, show ¬ (w.length + 1 ≤ w.length) by omega, ↓reduceDIte]
            exact Relation.EqvGen.refl _
        · dsimp [f]; simp only [hj, ↓reduceDIte]; exact Relation.EqvGen.refl _
    | vertRight t j hs hj' =>
        by_cases hj : j.val < n
        · by_cases ht : t.val < w.length
          · dsimp [f]; simp only [hj, ht, Nat.le_of_lt ht, Nat.succ_le_of_lt ht, ↓reduceDIte]
            have hs0 : s ⟨t.val, ht⟩ = false := by simpa [s', ext1, ht] using hs
            have hget : w'.get t = w.get ⟨t.val, ht⟩ := by
              simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left ht]
            rw [hget] at hj'
            exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (StateAdj.vertRight ⟨t.val, ht⟩ ⟨j.val, hj⟩ hs0 hj'))
          · dsimp [f]; simp only [hj, ↓reduceDIte]
            have hteq : t.val = w.length := by have := t.isLt; simp [w'] at this; omega
            simp only [hteq, le_refl, show ¬ (w.length + 1 ≤ w.length) by omega, ↓reduceDIte]
            exact Relation.EqvGen.refl _
        · dsimp [f]; simp only [hj, ↓reduceDIte]; exact Relation.EqvGen.refl _
    | cup t j₁ j₂ hs h1 h2 =>
        by_cases ht : t.val < w.length
        · have hget : w'.get t = w.get ⟨t.val, ht⟩ := by
            simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left ht]
          have hv := validBraid_get hw ⟨t.val, ht⟩
          rw [hget] at h1 h2
          have hj1 : j₁.val < n := by omega
          have hj2 : j₂.val < n := by omega
          have hs0 : s ⟨t.val, ht⟩ = true := by simpa [s', ext1, ht] using hs
          dsimp [f]; simp only [hj1, hj2, Nat.le_of_lt ht, ↓reduceDIte]
          exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (StateAdj.cup ⟨t.val, ht⟩ ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩ hs0 h1 h2))
        · simp [s', ext1, ht] at hs
    | cap t j₁ j₂ hs h1 h2 =>
        by_cases ht : t.val < w.length
        · have hget : w'.get t = w.get ⟨t.val, ht⟩ := by
            simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left ht]
          have hv := validBraid_get hw ⟨t.val, ht⟩
          rw [hget] at h1 h2
          have hj1 : j₁.val < n := by omega
          have hj2 : j₂.val < n := by omega
          have hs0 : s ⟨t.val, ht⟩ = true := by simpa [s', ext1, ht] using hs
          dsimp [f]; simp only [hj1, hj2, Nat.succ_le_of_lt ht, ↓reduceDIte]
          exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (StateAdj.cap ⟨t.val, ht⟩ ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩ hs0 h1 h2))
        · simp [s', ext1, ht] at hs
    | close j =>
        by_cases hj : j.val < n
        · dsimp [f]; simp only [hj, Nat.zero_le, show ¬ (w'.length ≤ w.length) by simp [w'], ↓reduceDIte]
          exact eqvGen_optionRel_some_of (eqvGen_stateAdj_rel (StateAdj.close ⟨j.val, hj⟩))
        · dsimp [f]; simp only [hj, ↓reduceDIte]; exact Relation.EqvGen.refl _
  · intro x y hxy
    cases hxy with
    | pass t j h1 h2 =>
        have hget : w'.get ⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩ = w.get t := by
          simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left t.isLt]
        rw [← hget] at h1 h2
        exact eqvGen_stateAdj_rel (StateAdj.pass ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ ⟨j.val, by omega⟩ h1 h2)
    | vertLeft t j hs hj' =>
        have hs' : s' ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ = false := by simp [s', ext1, t.isLt, hs]
        have hget : w'.get ⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩ = w.get t := by
          simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left t.isLt]
        rw [← hget] at hj'
        exact eqvGen_stateAdj_rel (StateAdj.vertLeft ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ ⟨j.val, by omega⟩ hs' hj')
    | vertRight t j hs hj' =>
        have hs' : s' ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ = false := by simp [s', ext1, t.isLt, hs]
        have hget : w'.get ⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩ = w.get t := by
          simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left t.isLt]
        rw [← hget] at hj'
        exact eqvGen_stateAdj_rel (StateAdj.vertRight ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ ⟨j.val, by omega⟩ hs' hj')
    | cup t j₁ j₂ hs h1 h2 =>
        have hs' : s' ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ = true := by simp [s', ext1, t.isLt, hs]
        have hget : w'.get ⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩ = w.get t := by
          simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left t.isLt]
        rw [← hget] at h1 h2
        exact eqvGen_stateAdj_rel (StateAdj.cup ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ hs' h1 h2)
    | cap t j₁ j₂ hs h1 h2 =>
        have hs' : s' ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ = true := by simp [s', ext1, t.isLt, hs]
        have hget : w'.get ⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩ = w.get t := by
          simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left t.isLt]
        rw [← hget] at h1 h2
        exact eqvGen_stateAdj_rel (StateAdj.cap ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ hs' h1 h2)
    | close j =>
        have hlen : (⟨w.length + 1, by simp [w']⟩ : Fin (w'.length + 1)) = ⟨w'.length, Nat.lt_succ_self _⟩ := by
          ext; simp [w']
        have hv := eqvGen_stateAdj_rel (hlast_vert ⟨j.val, by omega⟩)
        rw [hlen] at hv
        exact Relation.EqvGen.trans _ _ _
          (eqvGen_stateAdj_rel (StateAdj.close ⟨j.val, by omega⟩))
          (Relation.EqvGen.symm _ _ hv)
  · rintro ⟨t, j⟩
    dsimp only [f]
    by_cases hj : j.val < n
    · simp only [hj, ↓reduceDIte]
      by_cases ht : t.val ≤ w.length
      · simp only [ht, ↓reduceDIte, g]; exact Relation.EqvGen.refl _
      · simp only [ht, ↓reduceDIte, g]
        have hteq : t = ⟨w.length + 1, by simp [w']⟩ := by
          ext; dsimp; have := t.isLt; simp [w'] at this; omega
        rw [hteq]
        exact eqvGen_stateAdj_rel (hlast_vert j)
    · simp only [hj, ↓reduceDIte, g]
      have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := by ext; dsimp; omega
      rw [hjeq]
      by_cases ht : t.val ≤ w.length
      · exact stateAdj_last_strand_pass hw s false t.val ht
      · have hteq : t = ⟨w'.length, Nat.lt_succ_self _⟩ := by
          ext; dsimp; have := t.isLt; simp [w'] at this ⊢; omega
        rw [hteq]
        exact eqvGen_stateAdj_rel (StateAdj.close ⟨n, Nat.lt_succ_self n⟩)
  · intro o
    cases o with
    | none =>
        dsimp [g, f]; simp; exact Relation.EqvGen.refl _
    | some x =>
        rcases x with ⟨t, j⟩
        dsimp [g, f]
        simp only [j.isLt, Nat.le_of_lt_succ t.isLt, ↓reduceDIte]
        exact Relation.EqvGen.refl _

lemma numLoops_markov2_true (n : ℕ) (w : List (ℕ × Bool)) (pos : Bool)
    (hn : 1 ≤ n) (hw : ValidBraid n w) (s : Fin w.length → Bool) :
    numLoops (n + 1) (w ++ [(n - 1, pos)]) (ext1 w (n - 1, pos) s true) =
      numLoops n w s := by
  set g0 : ℕ × Bool := (n - 1, pos)
  set w' := w ++ [g0]
  set s' := ext1 w g0 s true
  let f : Fin (w'.length + 1) × Fin (n + 1) → Fin (w.length + 1) × Fin n := fun ⟨t, j⟩ =>
    if h : j.val < n then
      (if ht : t.val ≤ w.length then ⟨t.val, by omega⟩ else ⟨0, Nat.zero_lt_succ _⟩, ⟨j.val, h⟩)
    else (⟨w.length, Nat.lt_succ_self _⟩, ⟨n - 1, by omega⟩)
  let g : Fin (w.length + 1) × Fin n → Fin (w'.length + 1) × Fin (n + 1) := fun ⟨t, j⟩ =>
    (⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩, ⟨j.val, by omega⟩)
  have hlast_get : w'.get ⟨w.length, by simp [w']⟩ = (n - 1, pos) := by
    simp [w', g0]
  have hlast_s : s' ⟨w.length, by simp [w']⟩ = true := by simp [s', ext1]
  have hcup : StateAdj (n + 1) w' s'
      (⟨w.length, by simp [w']⟩, ⟨n - 1, by omega⟩)
      (⟨w.length, by simp [w']⟩, ⟨n, Nat.lt_succ_self n⟩) :=
    StateAdj.cup ⟨w.length, by simp [w']⟩ ⟨n - 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩ hlast_s
      (by rw [hlast_get]) (by rw [hlast_get]; dsimp; omega)
  have hcap : StateAdj (n + 1) w' s'
      (⟨w.length + 1, by simp [w']⟩, ⟨n - 1, by omega⟩)
      (⟨w.length + 1, by simp [w']⟩, ⟨n, Nat.lt_succ_self n⟩) :=
    StateAdj.cap ⟨w.length, by simp [w']⟩ ⟨n - 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩ hlast_s
      (by rw [hlast_get]) (by rw [hlast_get]; dsimp; omega)
  apply card_quotient_eq_of_eqvGen f g
  · intro x y hxy
    cases hxy with
    | pass t j h1 h2 =>
        by_cases hj : j.val < n
        · by_cases ht : t.val < w.length
          · dsimp [f]; simp only [hj, ht, Nat.le_of_lt ht, Nat.succ_le_of_lt ht, ↓reduceDIte]
            have hget : w'.get t = w.get ⟨t.val, ht⟩ := by
              simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left ht]
            rw [hget] at h1 h2
            exact eqvGen_stateAdj_rel (StateAdj.pass ⟨t.val, ht⟩ ⟨j.val, hj⟩ h1 h2)
          · dsimp [f]; simp only [hj, ↓reduceDIte]
            have hteq : t.val = w.length := by have := t.isLt; simp [w'] at this; omega
            simp only [hteq, le_refl, show ¬ (w.length + 1 ≤ w.length) by omega, ↓reduceDIte]
            exact Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel (StateAdj.close ⟨j.val, hj⟩))
        · dsimp [f]; simp only [hj, ↓reduceDIte]; exact Relation.EqvGen.refl _
    | vertLeft t j hs hj' =>
        by_cases ht : t.val < w.length
        · have hget : w'.get t = w.get ⟨t.val, ht⟩ := by
            simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left ht]
          have hv := validBraid_get hw ⟨t.val, ht⟩
          rw [hget] at hj'
          have hj : j.val < n := by omega
          have hs0 : s ⟨t.val, ht⟩ = false := by simpa [s', ext1, ht] using hs
          dsimp [f]; simp only [hj, ht, Nat.le_of_lt ht, Nat.succ_le_of_lt ht, ↓reduceDIte]
          exact eqvGen_stateAdj_rel (StateAdj.vertLeft ⟨t.val, ht⟩ ⟨j.val, hj⟩ hs0 hj')
        · simp [s', ext1, ht] at hs
    | vertRight t j hs hj' =>
        by_cases ht : t.val < w.length
        · have hget : w'.get t = w.get ⟨t.val, ht⟩ := by
            simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left ht]
          have hv := validBraid_get hw ⟨t.val, ht⟩
          rw [hget] at hj'
          have hj : j.val < n := by omega
          have hs0 : s ⟨t.val, ht⟩ = false := by simpa [s', ext1, ht] using hs
          dsimp [f]; simp only [hj, ht, Nat.le_of_lt ht, Nat.succ_le_of_lt ht, ↓reduceDIte]
          exact eqvGen_stateAdj_rel (StateAdj.vertRight ⟨t.val, ht⟩ ⟨j.val, hj⟩ hs0 hj')
        · simp [s', ext1, ht] at hs
    | cup t j₁ j₂ hs h1 h2 =>
        by_cases ht : t.val < w.length
        · have hget : w'.get t = w.get ⟨t.val, ht⟩ := by
            simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left ht]
          have hv := validBraid_get hw ⟨t.val, ht⟩
          rw [hget] at h1 h2
          have hj1 : j₁.val < n := by omega
          have hj2 : j₂.val < n := by omega
          have hs0 : s ⟨t.val, ht⟩ = true := by simpa [s', ext1, ht] using hs
          dsimp [f]; simp only [hj1, hj2, Nat.le_of_lt ht, ↓reduceDIte]
          exact eqvGen_stateAdj_rel (StateAdj.cup ⟨t.val, ht⟩ ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩ hs0 h1 h2)
        · have hteq : t = ⟨w.length, by simp [w']⟩ := by ext; dsimp; have := t.isLt; simp [w'] at this; omega
          rw [hteq, hlast_get] at h1 h2
          have hj1 : j₁.val < n := by dsimp at h1; omega
          have hj2 : ¬ (j₂.val < n) := by dsimp at h2; omega
          dsimp [f]; simp only [hj1, hj2, hteq, le_refl, ↓reduceDIte]
          have : (⟨j₁.val, hj1⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp at h1 ⊢; omega
          rw [this]; exact Relation.EqvGen.refl _
    | cap t j₁ j₂ hs h1 h2 =>
        by_cases ht : t.val < w.length
        · have hget : w'.get t = w.get ⟨t.val, ht⟩ := by
            simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left ht]
          have hv := validBraid_get hw ⟨t.val, ht⟩
          rw [hget] at h1 h2
          have hj1 : j₁.val < n := by omega
          have hj2 : j₂.val < n := by omega
          have hs0 : s ⟨t.val, ht⟩ = true := by simpa [s', ext1, ht] using hs
          dsimp [f]; simp only [hj1, hj2, Nat.succ_le_of_lt ht, ↓reduceDIte]
          exact eqvGen_stateAdj_rel (StateAdj.cap ⟨t.val, ht⟩ ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩ hs0 h1 h2)
        · have hteq : t = ⟨w.length, by simp [w']⟩ := by ext; dsimp; have := t.isLt; simp [w'] at this; omega
          rw [hteq, hlast_get] at h1 h2
          have hj1 : j₁.val < n := by dsimp at h1; omega
          have hj2 : ¬ (j₂.val < n) := by dsimp at h2; omega
          dsimp [f]; simp only [hj1, hj2, hteq, show ¬ (w.length + 1 ≤ w.length) by omega, ↓reduceDIte]
          have : (⟨j₁.val, hj1⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp at h1 ⊢; omega
          rw [this]; exact eqvGen_stateAdj_rel (StateAdj.close ⟨n - 1, by omega⟩)
    | close j =>
        by_cases hj : j.val < n
        · dsimp [f]; simp only [hj, Nat.zero_le, show ¬ (w'.length ≤ w.length) by simp [w'], ↓reduceDIte]
          exact Relation.EqvGen.refl _
        · dsimp [f]; simp only [hj, ↓reduceDIte]; exact Relation.EqvGen.refl _
  · intro x y hxy
    cases hxy with
    | pass t j h1 h2 =>
        have hget : w'.get ⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩ = w.get t := by
          simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left t.isLt]
        rw [← hget] at h1 h2
        exact eqvGen_stateAdj_rel (StateAdj.pass ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ ⟨j.val, by omega⟩ h1 h2)
    | vertLeft t j hs hj' =>
        have hs' : s' ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ = false := by simp [s', ext1, t.isLt, hs]
        have hget : w'.get ⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩ = w.get t := by
          simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left t.isLt]
        rw [← hget] at hj'
        exact eqvGen_stateAdj_rel (StateAdj.vertLeft ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ ⟨j.val, by omega⟩ hs' hj')
    | vertRight t j hs hj' =>
        have hs' : s' ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ = false := by simp [s', ext1, t.isLt, hs]
        have hget : w'.get ⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩ = w.get t := by
          simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left t.isLt]
        rw [← hget] at hj'
        exact eqvGen_stateAdj_rel (StateAdj.vertRight ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ ⟨j.val, by omega⟩ hs' hj')
    | cup t j₁ j₂ hs h1 h2 =>
        have hs' : s' ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ = true := by simp [s', ext1, t.isLt, hs]
        have hget : w'.get ⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩ = w.get t := by
          simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left t.isLt]
        rw [← hget] at h1 h2
        exact eqvGen_stateAdj_rel (StateAdj.cup ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ hs' h1 h2)
    | cap t j₁ j₂ hs h1 h2 =>
        have hs' : s' ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ = true := by simp [s', ext1, t.isLt, hs]
        have hget : w'.get ⟨t.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩ = w.get t := by
          simp only [List.get_eq_getElem, w']; rw [List.getElem_append_left t.isLt]
        rw [← hget] at h1 h2
        exact eqvGen_stateAdj_rel (StateAdj.cap ⟨t.val, by simp only [List.length_append, List.length_singleton]; omega⟩ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ hs' h1 h2)
    | close j =>
        have hlen : (⟨w.length + 1, by simp [w']⟩ : Fin (w'.length + 1)) = ⟨w'.length, Nat.lt_succ_self _⟩ := by
          ext; simp [w']
        by_cases hj : j.val = n - 1
        · have hjeq : (⟨j.val, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by ext; exact hj
          dsimp [g]; rw [hjeq]
          have e1 := eqvGen_stateAdj_rel (StateAdj.close (n := n + 1) (w := w') (s := s') ⟨n - 1, by omega⟩)
          have e2 := eqvGen_stateAdj_rel hcap
          rw [hlen] at e2
          have e3 := Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel (StateAdj.close (n := n + 1) (w := w') (s := s') ⟨n, Nat.lt_succ_self n⟩))
          have e4 := stateAdj_last_strand_pass (g := g0) hw s true w.length (le_refl _)
          have e5 := Relation.EqvGen.symm _ _ (eqvGen_stateAdj_rel hcup)
          exact Relation.EqvGen.trans _ _ _ e1 (Relation.EqvGen.trans _ _ _ e2
            (Relation.EqvGen.trans _ _ _ e3 (Relation.EqvGen.trans _ _ _ e4 e5)))
        · have epass := eqvGen_stateAdj_rel (StateAdj.pass (n := n + 1) (w := w') (s := s')
            ⟨w.length, by simp [w']⟩ ⟨j.val, by omega⟩ (by rw [hlast_get]; dsimp; omega) (by rw [hlast_get]; dsimp; omega))
          have hlen' : (⟨w.length, by simp [w']⟩ : Fin w'.length).succ = ⟨w'.length, Nat.lt_succ_self _⟩ := by
            ext; simp [w']
          rw [hlen'] at epass
          exact Relation.EqvGen.trans _ _ _
            (eqvGen_stateAdj_rel (StateAdj.close ⟨j.val, by omega⟩))
            (Relation.EqvGen.symm _ _ epass)
  · rintro ⟨t, j⟩
    dsimp only [f]
    by_cases hj : j.val < n
    · simp only [hj, ↓reduceDIte]
      by_cases ht : t.val ≤ w.length
      · simp only [ht, ↓reduceDIte, g]; exact Relation.EqvGen.refl _
      · simp only [ht, ↓reduceDIte, g]
        have hteq : t = ⟨w'.length, Nat.lt_succ_self _⟩ := by
          ext; dsimp; have := t.isLt; simp [w'] at this ⊢; omega
        rw [hteq]
        exact eqvGen_stateAdj_rel (StateAdj.close j)
    · simp only [hj, ↓reduceDIte, g]
      have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := by ext; dsimp; omega
      change Relation.EqvGen (StateAdj (n + 1) w' s') (⟨w.length, by simp [w']⟩, ⟨n - 1, Nat.lt_succ_of_le (Nat.sub_le n 1)⟩) (t, j)
      rw [hjeq]
      have e_back := Relation.EqvGen.trans _ _ _ (eqvGen_stateAdj_rel hcup)
        (Relation.EqvGen.symm _ _ (stateAdj_last_strand_pass (g := g0) hw s true w.length (le_refl _)))
      by_cases ht : t.val ≤ w.length
      · exact Relation.EqvGen.trans _ _ _ e_back (stateAdj_last_strand_pass (g := g0) hw s true t.val ht)
      · have hteq : t = ⟨w'.length, Nat.lt_succ_self _⟩ := by
          ext; dsimp; have := t.isLt; simp [w'] at this ⊢; omega
        rw [hteq]
        exact Relation.EqvGen.trans _ _ _ e_back (eqvGen_stateAdj_rel (StateAdj.close ⟨n, Nat.lt_succ_self n⟩))
  · rintro ⟨t, j⟩
    dsimp [g, f]
    simp only [j.isLt, Nat.le_of_lt_succ t.isLt, ↓reduceDIte]
    exact Relation.EqvGen.refl _

lemma kauffman_markov2 (n : ℕ) (w : List (ℕ × Bool)) (pos : Bool)
    (hn : 1 ≤ n) (hw : ValidBraid n w) :
    kauffmanBracket (n + 1) (w ++ [(n - 1, pos)]) =
      (if pos then -(T 3) else -(T (-3))) * kauffmanBracket n w := by
  unfold kauffmanBracket
  let e : (Fin (w ++ [(n - 1, pos)]).length → Bool) ≃ (Fin w.length → Bool) × Bool :=
    { toFun := fun s => (fun k => s ⟨k.val, by simp⟩, s ⟨w.length, by simp⟩)
      invFun := fun p => ext1 w (n - 1, pos) p.1 p.2
      left_inv := fun s => by
        funext t; dsimp [ext1]; split_ifs with h
        · rfl
        · congr 1; ext; dsimp; have := t.isLt; simp at this; omega
      right_inv := fun ⟨s, b⟩ => by
        ext k
        · simp [ext1, k.isLt]
        · simp [ext1] }
  rw [Fintype.sum_equiv e _ (fun p => stateWeight (w ++ [(n - 1, pos)]) (ext1 w (n - 1, pos) p.1 p.2) *
      loopVal ^ numLoops (n + 1) (w ++ [(n - 1, pos)]) (ext1 w (n - 1, pos) p.1 p.2))
    (fun s => by
      dsimp only [e, Equiv.coe_fn_mk]
      have hs : ext1 w (n - 1, pos) (fun k => s ⟨k.val, by simp⟩) (s ⟨w.length, by simp⟩) = s := e.left_inv s
      rw [hs])]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_bool]
  have hwt : ∀ b : Bool, stateWeight (w ++ [(n - 1, pos)]) (ext1 w (n - 1, pos) s b) =
      stateWeight w s * stateFactor pos b := by
    intro b
    rw [stateWeight_eq_prod, stateWeight_eq_prod]
    let eidx : Fin (w ++ [(n - 1, pos)]).length ≃ Fin w.length ⊕ Unit :=
      { toFun := fun t => if h : t.val < w.length then Sum.inl ⟨t.val, h⟩ else Sum.inr ()
        invFun := fun x => match x with
          | Sum.inl k => ⟨k.val, by simp⟩
          | Sum.inr () => ⟨w.length, by simp⟩
        left_inv := fun t => by
          dsimp; split_ifs with h
          · rfl
          · ext; dsimp; have := t.isLt; simp at this; omega
        right_inv := fun x => by
          cases x with
          | inl k => simp [k.isLt]
          | inr u => simp }
    rw [Fintype.prod_equiv eidx _ (fun x => match x with
      | Sum.inl k => stateFactor (w.get k).2 (s k)
      | Sum.inr () => stateFactor pos b)]
    · simp [Fintype.prod_sum_type]
    · intro t
      dsimp [eidx, ext1]
      split_ifs with h
      · simp [List.getElem_append_left h]
      · have ht : t = ⟨w.length, by simp⟩ := by ext; dsimp; have := t.isLt; simp at this; omega
        rw [ht]; simp
  rw [hwt true, hwt false, numLoops_markov2_true n w pos hn hw s,
    numLoops_markov2_false n w pos hw s, pow_succ, ← stateFactor_markov2 pos]
  set sw := stateWeight w s
  set ld := loopVal ^ numLoops n w s
  ring

lemma negOnePow_add_one (k : ℤ) : negOnePow (k + 1) = -negOnePow k := by
  unfold negOnePow
  by_cases h1 : (k + 1) % 2 = 0 <;> by_cases h2 : k % 2 = 0 <;> simp [h1, h2] <;> omega

lemma negOnePow_sub_one (k : ℤ) : negOnePow (k - 1) = -negOnePow k := by
  have := negOnePow_add_one (k - 1)
  have h : k - 1 + 1 = k := by omega
  rw [h] at this
  calc negOnePow (k - 1) = -(-negOnePow (k - 1)) := by ring
    _ = -negOnePow k := by rw [← this]

lemma jones_markov2 (n : ℕ) (w : List (ℕ × Bool)) (pos : Bool)
    (hn : 1 ≤ n) (hw : ValidBraid n w) :
    jonesBracket (n + 1) (w ++ [(n - 1, pos)]) = jonesBracket n w := by
  unfold jonesBracket
  rw [kauffman_markov2 n w pos hn hw]
  have hwr : braidWrithe (w ++ [(n - 1, pos)]) = braidWrithe w + if pos then 1 else -1 := by
    simp [braidWrithe]
  rw [hwr]
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : braidWrithe w + -1 = braidWrithe w - 1 := by omega
    rw [hsub, negOnePow_sub_one]
    have hT : (T (-3 * (braidWrithe w - 1)) : LaurentPolynomial ℤ) * (-(T (-3))) =
        -(T (-3 * braidWrithe w)) := by
      rw [mul_neg, ← T_add]
      congr 2; omega
    calc
      -negOnePow (braidWrithe w) * T (-3 * (braidWrithe w - 1)) *
          (-T (-3) * kauffmanBracket n w)
        = -negOnePow (braidWrithe w) * (T (-3 * (braidWrithe w - 1)) * -T (-3)) *
          kauffmanBracket n w := by ring
      _ = -negOnePow (braidWrithe w) * (-T (-3 * braidWrithe w)) *
          kauffmanBracket n w := by rw [hT]
      _ = negOnePow (braidWrithe w) * T (-3 * braidWrithe w) *
          kauffmanBracket n w := by ring
  · simp only [↓reduceIte]
    rw [negOnePow_add_one]
    have hT : (T (-3 * (braidWrithe w + 1)) : LaurentPolynomial ℤ) * (-(T 3)) =
        -(T (-3 * braidWrithe w)) := by
      rw [mul_neg, ← T_add]
      congr 2; omega
    calc
      -negOnePow (braidWrithe w) * T (-3 * (braidWrithe w + 1)) *
          (-T 3 * kauffmanBracket n w)
        = -negOnePow (braidWrithe w) * (T (-3 * (braidWrithe w + 1)) * -T 3) *
          kauffmanBracket n w := by ring
      _ = -negOnePow (braidWrithe w) * (-T (-3 * braidWrithe w)) *
          kauffmanBracket n w := by rw [hT]
      _ = negOnePow (braidWrithe w) * T (-3 * braidWrithe w) *
          kauffmanBracket n w := by ring

/-! ### Section 9: Color 1 agreement -/

lemma cableOffset_ones (n i : ℕ) (hi : i ≤ n) : cableOffset n (fun _ => 1) i = i := by
  induction i with
  | zero => simp [cableOffset]
  | succ k ih =>
      have hk : k ≤ n := by omega
      unfold cableOffset
      have hsplit : ∀ j : Fin n, (if j.val < k + 1 then (1 : ℕ) else 0) =
          (if j.val < k then 1 else 0) + (if j = ⟨k, by omega⟩ then 1 else 0) := by
        intro j
        by_cases h1 : j.val < k
        · have h2 : j.val < k + 1 := by omega
          have h3 : j ≠ ⟨k, by omega⟩ := by intro h; rw [h] at h1; simp at h1
          simp [h1, h2, h3]
        · by_cases h2 : j.val = k
          · have h3 : j = ⟨k, by omega⟩ := by ext; exact h2
            simp [h3]
          · have h3 : ¬ (j.val < k + 1) := by omega
            have h4 : j ≠ ⟨k, by omega⟩ := by intro h; apply h2; rw [h]
            simp [h1, h3, h4]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have := ih hk
      unfold cableOffset at this
      rw [this]

lemma cableBlock_one_one (p : ℕ) (pos : Bool) : cableBlock p 1 1 pos = [(p, pos)] := by
  cases pos <;> simp [cableBlock, cableBlockPos]

lemma cableBraid_ones (n : ℕ) (w : List (ℕ × Bool)) (hw : ValidBraid n w) :
    cableBraid n w (fun _ => 1) = w := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
      rcases g with ⟨i, pos⟩
      have hi : i + 1 < n := hw (i, pos) (by simp)
      have hrest : ValidBraid n rest := fun x hx => hw x (by simp [hx])
      simp only [cableBraid, show i < n by omega, hi, ↓reduceDIte,
        cableOffset_ones n i (by omega), cableBlock_one_one]
      rw [ih hrest]
      rfl

lemma colored_ones (n : ℕ) (w : List (ℕ × Bool)) (hw : ValidBraid n w) :
    coloredBracket n w (fun _ => 1) = kauffmanBracket n w := by
  unfold coloredBracket
  simp [cableBraid_ones n w hw]

/-! ### Section 10: Colored braid invariance and colored Markov I -/

lemma stepPerm_invol (n i : ℕ) (j : Fin n) : stepPerm n i (stepPerm n i j) = j := by
  unfold stepPerm
  by_cases h1 : j.val = i
  · simp only [h1, ↓reduceIte]
    by_cases hlt : i + 1 < n
    · simp only [hlt, ↓reduceDIte]
      have hne : i + 1 ≠ i := by omega
      have hlt' : i < n := by omega
      simp only [hne, ↓reduceIte, hlt', ↓reduceDIte]
      ext; exact h1.symm
    · simp only [hlt, ↓reduceDIte, h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j.val = i + 1
    · simp only [h2, ↓reduceIte]
      by_cases hlt : i < n
      · simp only [hlt, ↓reduceDIte]
        have hlt' : i + 1 < n := by omega
        simp only [↓reduceIte, hlt', ↓reduceDIte]
        ext; exact h2.symm
      · simp [hlt, h2]
    · simp only [h2, ↓reduceIte, h1]

def stepPermEquiv (n i : ℕ) : Equiv.Perm (Fin n) where
  toFun := stepPerm n i
  invFun := stepPerm n i
  left_inv := stepPerm_invol n i
  right_inv := stepPerm_invol n i

lemma sum_comp_stepPerm (n i : ℕ) (c : Fin n → ℕ) :
    (∑ j : Fin n, c (stepPerm n i j)) = ∑ j : Fin n, c j :=
  Fintype.sum_equiv (stepPermEquiv n i) _ _ (fun _ => rfl)

lemma sum_braidColors (n : ℕ) (w : List (ℕ × Bool)) (c : Fin n → ℕ) :
    (∑ j : Fin n, braidColors n w c j) = ∑ j : Fin n, c j := by
  induction w generalizing c with
  | nil => rfl
  | cons g rest ih =>
      rcases g with ⟨i, pos⟩
      simp only [braidColors]
      rw [ih, sum_comp_stepPerm]

lemma braidColors_append (n : ℕ) (u v : List (ℕ × Bool)) (c : Fin n → ℕ) :
    braidColors n (u ++ v) c = braidColors n v (braidColors n u c) := by
  induction u generalizing c with
  | nil => rfl
  | cons g rest ih =>
      rcases g with ⟨i, pos⟩
      simp only [List.cons_append, braidColors, ih]

lemma cableBraid_append (n : ℕ) (u v : List (ℕ × Bool)) (c : Fin n → ℕ) :
    cableBraid n (u ++ v) c = cableBraid n u c ++ cableBraid n v (braidColors n u c) := by
  induction u generalizing c with
  | nil => rfl
  | cons g rest ih =>
      rcases g with ⟨i, pos⟩
      simp only [List.cons_append, cableBraid, braidColors, ih, List.append_assoc]

lemma stepPerm_eq_of_ne (n i : ℕ) (j : Fin n) (h1 : j.val ≠ i) (h2 : j.val ≠ i + 1) :
    stepPerm n i j = j := by
  simp [stepPerm, h1, h2]

lemma stepPerm_at_left (n i : ℕ) (hi : i + 1 < n) :
    stepPerm n i ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
  simp [stepPerm, hi]

lemma stepPerm_at_right (n i : ℕ) (hi : i + 1 < n) :
    stepPerm n i ⟨i + 1, hi⟩ = ⟨i, by omega⟩ := by
  have hlt : i < n := by omega
  simp [stepPerm, hlt]

lemma cableOffset_succ (n i : ℕ) (hi : i < n) (c : Fin n → ℕ) :
    cableOffset n c (i + 1) = cableOffset n c i + c ⟨i, hi⟩ := by
  unfold cableOffset
  have hsplit : ∀ j : Fin n, (if j.val < i + 1 then c j else 0) =
      (if j.val < i then c j else 0) + (if j = ⟨i, hi⟩ then c j else 0) := by
    intro j
    by_cases h1 : j.val < i
    · have h2 : j.val < i + 1 := by omega
      have h3 : j ≠ ⟨i, hi⟩ := by intro h; rw [h] at h1; simp at h1
      simp [h1, h2, h3]
    · by_cases h2 : j.val = i
      · have h3 : j = ⟨i, hi⟩ := by ext; exact h2
        simp [h3]
      · have h3 : ¬ (j.val < i + 1) := by omega
        have h4 : j ≠ ⟨i, hi⟩ := by intro h; apply h2; rw [h]
        simp [h1, h3, h4]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

lemma cableOffset_le_sum (n i : ℕ) (c : Fin n → ℕ) :
    cableOffset n c i ≤ ∑ j : Fin n, c j := by
  unfold cableOffset
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> omega

lemma cableOffset_mono (n i j : ℕ) (hij : i ≤ j) (c : Fin n → ℕ) :
    cableOffset n c i ≤ cableOffset n c j := by
  unfold cableOffset
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs <;> omega

lemma cableOffset_stepPerm_of_le (n i k : ℕ) (hki : k ≤ i) (c : Fin n → ℕ) :
    cableOffset n (fun j => c (stepPerm n i j)) k = cableOffset n c k := by
  unfold cableOffset
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · dsimp only
    rw [stepPerm_eq_of_ne n i j (by omega) (by omega)]
  · rfl

lemma cableOffset_stepPerm_of_ge (n i k : ℕ) (hi : i + 1 < n) (hik : i + 2 ≤ k) (c : Fin n → ℕ) :
    cableOffset n (fun j => c (stepPerm n i j)) k = cableOffset n c k := by
  unfold cableOffset
  rw [← Fintype.sum_equiv (stepPermEquiv n i)]
  intro j
  dsimp [stepPermEquiv]
  rw [stepPerm_invol]
  have hiff : (stepPerm n i j).val < k ↔ j.val < k := by
    unfold stepPerm
    by_cases h1 : j.val = i
    · simp only [h1, ↓reduceIte, hi, ↓reduceDIte]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j.val = i + 1
      · have hlt : i < n := by omega
        simp only [h2, ↓reduceIte, hlt, ↓reduceDIte]; omega
      · simp only [h2, ↓reduceIte]
  simp only [hiff]

lemma cableBlockPos_mem {p a b : ℕ} {g : ℕ × Bool} (hg : g ∈ cableBlockPos p a b) :
    p ≤ g.1 ∧ g.1 + 1 < p + a + b ∧ g.2 = true := by
  simp only [cableBlockPos, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map] at hg
  rcases hg with ⟨r, hr, col, hcol, rfl⟩
  exact ⟨by omega, by omega, rfl⟩

lemma cableBlock_mem {p a b : ℕ} {pos : Bool} {g : ℕ × Bool} (hg : g ∈ cableBlock p a b pos) :
    p ≤ g.1 ∧ g.1 + 1 < p + a + b := by
  cases pos
  · simp only [cableBlock, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hg
    rcases hg with ⟨x, hx, rfl⟩
    have := cableBlockPos_mem hx
    exact ⟨this.1, by omega⟩
  · simp only [cableBlock, ↓reduceIte] at hg
    have := cableBlockPos_mem hg
    exact ⟨this.1, this.2.1⟩

lemma validBraid_cableBraid (n : ℕ) (w : List (ℕ × Bool)) (c : Fin n → ℕ) (hw : ValidBraid n w) :
    ValidBraid (∑ j : Fin n, c j) (cableBraid n w c) := by
  induction w generalizing c with
  | nil => intro g hg; simp [cableBraid] at hg
  | cons g rest ih =>
      rcases g with ⟨i, pos⟩
      have hi : i + 1 < n := hw (i, pos) (by simp)
      have hrest : ValidBraid n rest := fun x hx => hw x (by simp [hx])
      intro x hx
      simp only [cableBraid, show i < n by omega, hi, ↓reduceDIte, List.mem_append] at hx
      rcases hx with hx | hx
      · have hm := cableBlock_mem hx
        have hsum : cableOffset n c i + c ⟨i, by omega⟩ + c ⟨i + 1, hi⟩ ≤ ∑ j : Fin n, c j := by
          rw [← cableOffset_succ n i (by omega) c, ← cableOffset_succ n (i + 1) hi c]
          exact cableOffset_le_sum n (i + 2) c
        omega
      · have hih := ih (fun j => c (stepPerm n i j)) hrest x hx
        rw [sum_comp_stepPerm] at hih
        exact hih

def revFlip (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  w.reverse.map (fun g => (g.1, !g.2))

lemma revFlip_nil : revFlip [] = [] := rfl

lemma revFlip_cons (g : ℕ × Bool) (w : List (ℕ × Bool)) :
    revFlip (g :: w) = revFlip w ++ [(g.1, !g.2)] := by
  simp [revFlip]

lemma revFlip_append (u v : List (ℕ × Bool)) :
    revFlip (u ++ v) = revFlip v ++ revFlip u := by
  simp [revFlip]

lemma revFlip_revFlip (w : List (ℕ × Bool)) : revFlip (revFlip w) = w := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
      rw [revFlip_cons, revFlip_append, ih]
      simp [revFlip]

lemma cableBlock_true (p a b : ℕ) : cableBlock p a b true = cableBlockPos p a b := rfl

lemma cableBlock_false_eq_revFlip (p a b : ℕ) :
    cableBlock p a b false = revFlip (cableBlockPos p b a) := by
  simp only [cableBlock, Bool.false_eq_true, ↓reduceIte, revFlip]
  apply List.map_congr_left
  intro g hg
  have hgm := cableBlockPos_mem (List.mem_reverse.mp hg)
  rw [hgm.2.2]
  rfl

lemma kauffman_cancel_revFlip (n : ℕ) (u w v : List (ℕ × Bool))
    (hv : ValidBraid n (u ++ w ++ revFlip w ++ v)) :
    kauffmanBracket n (u ++ w ++ revFlip w ++ v) = kauffmanBracket n (u ++ v) := by
  induction w generalizing u v with
  | nil => simp [revFlip]
  | cons g rest ih =>
      rcases g with ⟨i, pos⟩
      have h1 : u ++ (i, pos) :: rest ++ revFlip ((i, pos) :: rest) ++ v =
          (u ++ [(i, pos)]) ++ rest ++ revFlip rest ++ ((i, !pos) :: v) := by
        simp [revFlip_cons, List.append_assoc]
      rw [h1] at hv ⊢
      rw [ih (u ++ [(i, pos)]) ((i, !pos) :: v) hv]
      have h2 : u ++ [(i, pos)] ++ (i, !pos) :: v = u ++ (i, pos) :: (i, !pos) :: v := by simp
      rw [h2]
      have hv2 : ValidBraid n (u ++ (i, pos) :: (i, !pos) :: v) := by
        intro x hx
        apply hv x
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        tauto
      exact kauffman_rii n u v i pos hv2

lemma colored_rii (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool) (c : Fin n → ℕ)
    (hvalid : ValidBraid n (u ++ (i, pos) :: (i, !pos) :: v)) :
    coloredBracket n (u ++ (i, pos) :: (i, !pos) :: v) c = coloredBracket n (u ++ v) c := by
  unfold coloredBracket
  have hi : i + 1 < n := hvalid (i, pos) (by simp)
  have hcab_valid := validBraid_cableBraid n (u ++ (i, pos) :: (i, !pos) :: v) c hvalid
  set c₁ := braidColors n u c
  have hstep_cancel : braidColors n [(i, pos), (i, !pos)] c₁ = c₁ := by
    funext j; simp [braidColors, stepPerm_invol]
  have h1 : cableBraid n (u ++ (i, pos) :: (i, !pos) :: v) c =
      cableBraid n u c ++ cableBraid n [(i, pos), (i, !pos)] c₁ ++ cableBraid n v c₁ := by
    have hsplit : u ++ (i, pos) :: (i, !pos) :: v = u ++ [(i, pos), (i, !pos)] ++ v := by simp
    rw [hsplit, cableBraid_append, cableBraid_append, braidColors_append, hstep_cancel]
  have h2 : cableBraid n (u ++ v) c = cableBraid n u c ++ cableBraid n v c₁ :=
    cableBraid_append n u v c
  rw [h1] at hcab_valid ⊢
  rw [h2]
  set p := cableOffset n c₁ i
  set a := c₁ ⟨i, by omega⟩
  set b := c₁ ⟨i + 1, hi⟩
  have hmid : cableBraid n [(i, pos), (i, !pos)] c₁ =
      cableBlock p a b pos ++ cableBlock p b a (!pos) := by
    simp only [cableBraid, show i < n by omega, hi, ↓reduceDIte, List.append_nil,
      cableOffset_stepPerm_of_le n i i (le_refl i) c₁,
      stepPerm_at_left n i hi, stepPerm_at_right n i hi, p, a, b]
  rw [hmid] at hcab_valid ⊢
  cases pos
  · simp only [Bool.not_false, cableBlock_false_eq_revFlip, cableBlock_true] at hcab_valid ⊢
    have hblk' : revFlip (cableBlockPos p b a) ++ cableBlockPos p b a =
        revFlip (cableBlockPos p b a) ++ revFlip (revFlip (cableBlockPos p b a)) := by
      rw [revFlip_revFlip]
    rw [hblk', ← List.append_assoc] at hcab_valid ⊢
    exact kauffman_cancel_revFlip (∑ j : Fin n, c j) (cableBraid n u c)
      (revFlip (cableBlockPos p b a)) (cableBraid n v c₁) hcab_valid
  · simp only [Bool.not_true, cableBlock_false_eq_revFlip, cableBlock_true] at hcab_valid ⊢
    rw [← List.append_assoc] at hcab_valid ⊢
    exact kauffman_cancel_revFlip (∑ j : Fin n, c j) (cableBraid n u c)
      (cableBlockPos p a b) (cableBraid n v c₁) hcab_valid

/-! #### Braid equivalence relation for colored far commutativity and colored RIII -/

inductive BraidEq (n : ℕ) : List (ℕ × Bool) → List (ℕ × Bool) → Prop
  | refl (w : List (ℕ × Bool)) : BraidEq n w w
  | symm {w₁ w₂} : BraidEq n w₁ w₂ → BraidEq n w₂ w₁
  | trans {w₁ w₂ w₃} : BraidEq n w₁ w₂ → BraidEq n w₂ w₃ → BraidEq n w₁ w₃
  | far (u v : List (ℕ × Bool)) (i j : ℕ) (p₁ p₂ : Bool) (hij : i + 2 ≤ j) :
      BraidEq n (u ++ (i, p₁) :: (j, p₂) :: v) (u ++ (j, p₂) :: (i, p₁) :: v)
  | braid (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool) (hi : i + 2 < n) :
      BraidEq n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v)
        (u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v)

lemma BraidEq.kauffman_eq {n : ℕ} {w₁ w₂ : List (ℕ × Bool)} (h : BraidEq n w₁ w₂) :
    kauffmanBracket n w₁ = kauffmanBracket n w₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | far u v i j p₁ p₂ hij => exact kauffman_far n u v i j p₁ p₂ hij
  | braid u v i pos hi => exact kauffman_riii n u v i pos hi

lemma BraidEq.append_left {n : ℕ} (a : List (ℕ × Bool)) {w₁ w₂ : List (ℕ × Bool)}
    (h : BraidEq n w₁ w₂) : BraidEq n (a ++ w₁) (a ++ w₂) := by
  induction h with
  | refl w => exact BraidEq.refl _
  | symm _ ih => exact BraidEq.symm ih
  | trans _ _ ih1 ih2 => exact BraidEq.trans ih1 ih2
  | far u v i j p₁ p₂ hij =>
      simpa only [List.append_assoc] using BraidEq.far (a ++ u) v i j p₁ p₂ hij
  | braid u v i pos hi =>
      simpa only [List.append_assoc] using BraidEq.braid (a ++ u) v i pos hi

lemma BraidEq.append_right {n : ℕ} {w₁ w₂ : List (ℕ × Bool)} (b : List (ℕ × Bool))
    (h : BraidEq n w₁ w₂) : BraidEq n (w₁ ++ b) (w₂ ++ b) := by
  induction h with
  | refl w => exact BraidEq.refl _
  | symm _ ih => exact BraidEq.symm ih
  | trans _ _ ih1 ih2 => exact BraidEq.trans ih1 ih2
  | far u v i j p₁ p₂ hij =>
      simpa only [List.append_assoc, List.cons_append] using BraidEq.far u (v ++ b) i j p₁ p₂ hij
  | braid u v i pos hi =>
      simpa only [List.append_assoc, List.cons_append] using BraidEq.braid u (v ++ b) i pos hi

lemma BraidEq.congr_mid {n : ℕ} (u v : List (ℕ × Bool)) {w₁ w₂ : List (ℕ × Bool)}
    (h : BraidEq n w₁ w₂) : BraidEq n (u ++ w₁ ++ v) (u ++ w₂ ++ v) :=
  (h.append_left u).append_right v

lemma BraidEq.revFlip_congr {n : ℕ} {w₁ w₂ : List (ℕ × Bool)} (h : BraidEq n w₁ w₂) :
    BraidEq n (revFlip w₁) (revFlip w₂) := by
  induction h with
  | refl w => exact BraidEq.refl _
  | symm _ ih => exact BraidEq.symm ih
  | trans _ _ ih1 ih2 => exact BraidEq.trans ih1 ih2
  | far u v i j p₁ p₂ hij =>
      have h1 : revFlip (u ++ (i, p₁) :: (j, p₂) :: v) =
          revFlip v ++ (j, !p₂) :: (i, !p₁) :: revFlip u := by
        simp [revFlip, List.append_assoc]
      have h2 : revFlip (u ++ (j, p₂) :: (i, p₁) :: v) =
          revFlip v ++ (i, !p₁) :: (j, !p₂) :: revFlip u := by
        simp [revFlip, List.append_assoc]
      rw [h1, h2]
      exact BraidEq.symm (BraidEq.far (revFlip v) (revFlip u) i j (!p₁) (!p₂) hij)
  | braid u v i pos hi =>
      have h1 : revFlip (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) =
          revFlip v ++ (i, !pos) :: (i + 1, !pos) :: (i, !pos) :: revFlip u := by
        simp [revFlip, List.append_assoc]
      have h2 : revFlip (u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v) =
          revFlip v ++ (i + 1, !pos) :: (i, !pos) :: (i + 1, !pos) :: revFlip u := by
        simp [revFlip, List.append_assoc]
      rw [h1, h2]
      exact BraidEq.braid (revFlip v) (revFlip u) i (!pos) hi

lemma BraidEq.single_far_list {n : ℕ} (g : ℕ × Bool) (B : List (ℕ × Bool))
    (hfar : ∀ h ∈ B, g.1 + 2 ≤ h.1) :
    BraidEq n (g :: B) (B ++ [g]) := by
  induction B with
  | nil => exact BraidEq.refl _
  | cons h rest ih =>
      have hgh : g.1 + 2 ≤ h.1 := hfar h (by simp)
      have hrest : ∀ x ∈ rest, g.1 + 2 ≤ x.1 := fun x hx => hfar x (by simp [hx])
      have step1 : BraidEq n (g :: h :: rest) (h :: g :: rest) :=
        BraidEq.far [] rest g.1 h.1 g.2 h.2 hgh
      have step2 : BraidEq n (h :: g :: rest) (h :: (rest ++ [g])) :=
        BraidEq.append_left [h] (ih hrest)
      exact BraidEq.trans step1 step2

lemma BraidEq.blockFar {n : ℕ} (A B : List (ℕ × Bool))
    (hfar : ∀ g ∈ A, ∀ h ∈ B, g.1 + 2 ≤ h.1) :
    BraidEq n (A ++ B) (B ++ A) := by
  induction A with
  | nil => simp; exact BraidEq.refl _
  | cons g rest ih =>
      have hg : ∀ h ∈ B, g.1 + 2 ≤ h.1 := fun h hh => hfar g (by simp) h hh
      have hrest : ∀ x ∈ rest, ∀ h ∈ B, x.1 + 2 ≤ h.1 :=
        fun x hx h hh => hfar x (by simp [hx]) h hh
      have s1 : BraidEq n (g :: (rest ++ B)) (g :: (B ++ rest)) :=
        BraidEq.append_left [g] (ih hrest)
      have s2 : BraidEq n ((g :: B) ++ rest) ((B ++ [g]) ++ rest) :=
        BraidEq.append_right rest (BraidEq.single_far_list g B hg)
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using BraidEq.trans s1 s2

lemma colored_far (n : ℕ) (u v : List (ℕ × Bool)) (i j : ℕ) (p₁ p₂ : Bool) (c : Fin n → ℕ)
    (hij : i + 2 ≤ j) (hvalid : ValidBraid n (u ++ (i, p₁) :: (j, p₂) :: v)) :
    coloredBracket n (u ++ (i, p₁) :: (j, p₂) :: v) c =
      coloredBracket n (u ++ (j, p₂) :: (i, p₁) :: v) c := by
  unfold coloredBracket
  have hi : i + 1 < n := hvalid (i, p₁) (by simp)
  have hj : j + 1 < n := hvalid (j, p₂) (by simp)
  set c₁ := braidColors n u c
  have hcomm_colors : braidColors n [(i, p₁), (j, p₂)] c₁ = braidColors n [(j, p₂), (i, p₁)] c₁ := by
    funext k
    simp only [braidColors]
    congr 1
    by_cases h1 : k.val = i ∨ k.val = i + 1
    · rcases h1 with h1 | h1
      · have hke : k = ⟨i, by omega⟩ := by ext; exact h1
        rw [hke, stepPerm_eq_of_ne n j ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega),
          stepPerm_at_left n i hi, stepPerm_eq_of_ne n j ⟨i + 1, hi⟩ (by dsimp; omega) (by dsimp; omega)]
      · have hke : k = ⟨i + 1, hi⟩ := by ext; exact h1
        rw [hke, stepPerm_eq_of_ne n j ⟨i + 1, hi⟩ (by dsimp; omega) (by dsimp; omega),
          stepPerm_at_right n i hi, stepPerm_eq_of_ne n j ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    · by_cases h2 : k.val = j ∨ k.val = j + 1
      · rcases h2 with h2 | h2
        · have hke : k = ⟨j, by omega⟩ := by ext; exact h2
          rw [hke, stepPerm_eq_of_ne n i ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega),
            stepPerm_at_left n j hj, stepPerm_eq_of_ne n i ⟨j + 1, hj⟩ (by dsimp; omega) (by dsimp; omega)]
        · have hke : k = ⟨j + 1, hj⟩ := by ext; exact h2
          rw [hke, stepPerm_eq_of_ne n i ⟨j + 1, hj⟩ (by dsimp; omega) (by dsimp; omega),
            stepPerm_at_right n j hj, stepPerm_eq_of_ne n i ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      · rw [stepPerm_eq_of_ne n i k (by omega) (by omega),
          stepPerm_eq_of_ne n j k (by omega) (by omega),
          stepPerm_eq_of_ne n i k (by omega) (by omega)]
  have h1 : cableBraid n (u ++ (i, p₁) :: (j, p₂) :: v) c =
      cableBraid n u c ++ cableBraid n [(i, p₁), (j, p₂)] c₁ ++
        cableBraid n v (braidColors n [(i, p₁), (j, p₂)] c₁) := by
    have hs : u ++ (i, p₁) :: (j, p₂) :: v = u ++ [(i, p₁), (j, p₂)] ++ v := by simp
    rw [hs, cableBraid_append, cableBraid_append, braidColors_append]
  have h2 : cableBraid n (u ++ (j, p₂) :: (i, p₁) :: v) c =
      cableBraid n u c ++ cableBraid n [(j, p₂), (i, p₁)] c₁ ++
        cableBraid n v (braidColors n [(i, p₁), (j, p₂)] c₁) := by
    have hs : u ++ (j, p₂) :: (i, p₁) :: v = u ++ [(j, p₂), (i, p₁)] ++ v := by simp
    rw [hs, cableBraid_append, cableBraid_append, braidColors_append, ← hcomm_colors]
  rw [h1, h2]
  apply BraidEq.kauffman_eq
  apply BraidEq.congr_mid
  have hmid1 : cableBraid n [(i, p₁), (j, p₂)] c₁ =
      cableBlock (cableOffset n c₁ i) (c₁ ⟨i, by omega⟩) (c₁ ⟨i + 1, hi⟩) p₁ ++
      cableBlock (cableOffset n c₁ j) (c₁ ⟨j, by omega⟩) (c₁ ⟨j + 1, hj⟩) p₂ := by
    simp only [cableBraid, show i < n by omega, hi, show j < n by omega, hj, ↓reduceDIte,
      List.append_nil, cableOffset_stepPerm_of_ge n i j hi hij c₁,
      stepPerm_eq_of_ne n i ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      stepPerm_eq_of_ne n i ⟨j + 1, hj⟩ (by dsimp; omega) (by dsimp; omega)]
  have hmid2 : cableBraid n [(j, p₂), (i, p₁)] c₁ =
      cableBlock (cableOffset n c₁ j) (c₁ ⟨j, by omega⟩) (c₁ ⟨j + 1, hj⟩) p₂ ++
      cableBlock (cableOffset n c₁ i) (c₁ ⟨i, by omega⟩) (c₁ ⟨i + 1, hi⟩) p₁ := by
    simp only [cableBraid, show i < n by omega, hi, show j < n by omega, hj, ↓reduceDIte,
      List.append_nil, cableOffset_stepPerm_of_le n j i (by omega) c₁,
      stepPerm_eq_of_ne n j ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      stepPerm_eq_of_ne n j ⟨i + 1, hi⟩ (by dsimp; omega) (by dsimp; omega)]
  rw [hmid1, hmid2]
  apply BraidEq.blockFar
  intro g hg h hh
  have hgm := cableBlock_mem hg
  have hhm := cableBlock_mem hh
  have hoff : cableOffset n c₁ i + c₁ ⟨i, by omega⟩ + c₁ ⟨i + 1, hi⟩ ≤ cableOffset n c₁ j := by
    rw [← cableOffset_succ n i (by omega) c₁, ← cableOffset_succ n (i + 1) hi c₁]
    exact cableOffset_mono n (i + 2) j hij c₁
  omega

/-! #### Yang-Baxter for cableBlockPos (colored Reidemeister III) -/

def cableRow (p b : ℕ) : List (ℕ × Bool) :=
  (List.range b).map (fun col => (p + col, true))

lemma cableRow_zero (p : ℕ) : cableRow p 0 = [] := rfl

lemma cableRow_succ (p b : ℕ) : cableRow p (b + 1) = cableRow p b ++ [(p + b, true)] := by
  simp [cableRow, List.range_succ]

lemma cableRow_mem {p b : ℕ} {g : ℕ × Bool} (hg : g ∈ cableRow p b) :
    p ≤ g.1 ∧ g.1 < p + b ∧ g.2 = true := by
  simp only [cableRow, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨col, hcol, rfl⟩
  exact ⟨by omega, by omega, rfl⟩

lemma cableBlockPos_zero_left (p b : ℕ) : cableBlockPos p 0 b = [] := rfl

lemma cableBlockPos_one_left (p b : ℕ) : cableBlockPos p 1 b = cableRow p b := by
  simp [cableBlockPos, cableRow]

lemma cableBlockPos_succ_left (p a b : ℕ) :
    cableBlockPos p (a + 1) b = cableRow (p + a) b ++ cableBlockPos p a b := by
  simp only [cableBlockPos, cableRow, List.range_succ, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.flatMap_cons]

lemma cableBlockPos_succ_shift (p a b : ℕ) :
    cableBlockPos p (a + 1) b = cableBlockPos (p + 1) a b ++ cableRow p b := by
  induction a generalizing p with
  | zero => simp [cableBlockPos_one_left, cableBlockPos_zero_left]
  | succ k ih =>
      rw [cableBlockPos_succ_left, ih p, cableBlockPos_succ_left (p + 1) k b, List.append_assoc]
      have h1 : p + (k + 1) = p + 1 + k := by omega
      rw [h1]

lemma cableBlockPos_yb_1_1 (n p d : ℕ) (hbound : p + 2 + d ≤ n) :
    BraidEq n ([(p, true)] ++ cableRow (p + 1) d ++ cableRow p d)
      (cableRow (p + 1) d ++ cableRow p d ++ [(p + d, true)]) := by
  induction d with
  | zero => simp [cableRow_zero]; exact BraidEq.refl _
  | succ k ih =>
      have hk : p + 2 + k ≤ n := by omega
      rw [cableRow_succ (p + 1) k, cableRow_succ p k]
      have hfar1 : BraidEq n ([(p + 1 + k, true)] ++ cableRow p k)
          (cableRow p k ++ [(p + 1 + k, true)]) := by
        apply BraidEq.symm
        apply BraidEq.blockFar
        intro g hg h hh
        have hgm := cableRow_mem hg
        simp at hh; rw [hh]; omega
      have h1 : BraidEq n
          ([(p, true)] ++ (cableRow (p + 1) k ++ [(p + 1 + k, true)]) ++ (cableRow p k ++ [(p + k, true)]))
          (([(p, true)] ++ cableRow (p + 1) k ++ cableRow p k) ++ [(p + 1 + k, true), (p + k, true)]) := by
        have := BraidEq.congr_mid ([(p, true)] ++ cableRow (p + 1) k) [(p + k, true)] hfar1
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
      have h2 : BraidEq n
          (([(p, true)] ++ cableRow (p + 1) k ++ cableRow p k) ++ [(p + 1 + k, true), (p + k, true)])
          ((cableRow (p + 1) k ++ cableRow p k ++ [(p + k, true)]) ++ [(p + 1 + k, true), (p + k, true)]) :=
        BraidEq.append_right _ (ih hk)
      have h3 : BraidEq n
          ((cableRow (p + 1) k ++ cableRow p k ++ [(p + k, true)]) ++ [(p + 1 + k, true), (p + k, true)])
          (cableRow (p + 1) k ++ cableRow p k ++ [(p + k + 1, true), (p + k, true), (p + k + 1, true)]) := by
        have hpk : p + 1 + k = p + k + 1 := by omega
        rw [hpk]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          BraidEq.braid (cableRow (p + 1) k ++ cableRow p k) [] (p + k) true (by omega)
      have h4 : BraidEq n
          (cableRow (p + 1) k ++ cableRow p k ++ [(p + k + 1, true), (p + k, true), (p + k + 1, true)])
          ((cableRow (p + 1) k ++ [(p + 1 + k, true)]) ++ (cableRow p k ++ [(p + k, true)]) ++ [(p + (k + 1), true)]) := by
        have hpk : p + k + 1 = p + 1 + k := by omega
        have hpk2 : p + (k + 1) = p + 1 + k := by omega
        rw [hpk, hpk2]
        have := BraidEq.congr_mid (cableRow (p + 1) k) [(p + k, true), (p + 1 + k, true)] (BraidEq.symm hfar1)
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
      exact BraidEq.trans h1 (BraidEq.trans h2 (BraidEq.trans h3 h4))

lemma cableBlockPos_yb_1 (n p b d : ℕ) (hbound : p + 1 + b + d ≤ n) :
    BraidEq n (cableRow p b ++ cableRow (p + b) d ++ cableBlockPos p b d)
      (cableBlockPos (p + 1) b d ++ cableRow p d ++ cableRow (p + d) b) := by
  induction b with
  | zero => simp [cableRow_zero, cableBlockPos_zero_left]; exact BraidEq.refl _
  | succ k ih =>
      have hk : p + 1 + k + d ≤ n := by omega
      rw [cableRow_succ p k, cableBlockPos_succ_left p k d,
        cableBlockPos_succ_left (p + 1) k d, cableRow_succ (p + d) k]
      have h1 : BraidEq n
          ((cableRow p k ++ [(p + k, true)]) ++ cableRow (p + (k + 1)) d ++ (cableRow (p + k) d ++ cableBlockPos p k d))
          (cableRow p k ++ (cableRow (p + k + 1) d ++ cableRow (p + k) d ++ [(p + k + d, true)]) ++ cableBlockPos p k d) := by
        have hpk : p + (k + 1) = p + k + 1 := by omega
        rw [hpk]
        have := BraidEq.congr_mid (cableRow p k) (cableBlockPos p k d)
          (cableBlockPos_yb_1_1 n (p + k) d (by omega))
        simpa only [List.append_assoc] using this
      have hfar1 : BraidEq n (cableRow p k ++ cableRow (p + k + 1) d)
          (cableRow (p + k + 1) d ++ cableRow p k) := by
        apply BraidEq.blockFar
        intro g hg h hh
        have hgm := cableRow_mem hg
        have hhm := cableRow_mem hh
        omega
      have hfar2 : BraidEq n ([(p + k + d, true)] ++ cableBlockPos p k d)
          (cableBlockPos p k d ++ [(p + k + d, true)]) := by
        apply BraidEq.symm
        apply BraidEq.blockFar
        intro g hg h hh
        have hgm := cableBlockPos_mem hg
        simp at hh; rw [hh]; omega
      have h2 : BraidEq n
          (cableRow p k ++ (cableRow (p + k + 1) d ++ cableRow (p + k) d ++ [(p + k + d, true)]) ++ cableBlockPos p k d)
          (cableRow (p + k + 1) d ++ (cableRow p k ++ cableRow (p + k) d ++ cableBlockPos p k d) ++ [(p + k + d, true)]) := by
        have s1 : BraidEq n
            (cableRow p k ++ (cableRow (p + k + 1) d ++ cableRow (p + k) d ++ [(p + k + d, true)]) ++ cableBlockPos p k d)
            (cableRow (p + k + 1) d ++ cableRow p k ++ cableRow (p + k) d ++ ([(p + k + d, true)] ++ cableBlockPos p k d)) := by
          simpa only [List.append_assoc] using
            BraidEq.append_right (cableRow (p + k) d ++ [(p + k + d, true)] ++ cableBlockPos p k d) hfar1
        have s2 := BraidEq.append_left (cableRow (p + k + 1) d ++ cableRow p k ++ cableRow (p + k) d) hfar2
        simpa only [List.append_assoc] using BraidEq.trans s1 s2
      have h3 : BraidEq n
          (cableRow (p + k + 1) d ++ (cableRow p k ++ cableRow (p + k) d ++ cableBlockPos p k d) ++ [(p + k + d, true)])
          (cableRow (p + 1 + k) d ++ cableBlockPos (p + 1) k d ++ cableRow p d ++ (cableRow (p + d) k ++ [(p + d + k, true)])) := by
        have hpk1 : p + k + 1 = p + 1 + k := by omega
        have hpk2 : p + k + d = p + d + k := by omega
        rw [hpk1, hpk2]
        have := BraidEq.congr_mid (cableRow (p + 1 + k) d) [(p + d + k, true)] (ih hk)
        simpa only [List.append_assoc] using this
      exact BraidEq.trans h1 (BraidEq.trans h2 h3)

lemma cableBlockPos_yangBaxter (n p a b d : ℕ) (hbound : p + a + b + d ≤ n) :
    BraidEq n (cableBlockPos p a b ++ cableBlockPos (p + b) a d ++ cableBlockPos p b d)
      (cableBlockPos (p + a) b d ++ cableBlockPos p a d ++ cableBlockPos (p + d) a b) := by
  induction a generalizing p with
  | zero => simp [cableBlockPos_zero_left]; exact BraidEq.refl _
  | succ k ih =>
      rw [cableBlockPos_succ_shift p k b, cableBlockPos_succ_shift (p + b) k d,
        cableBlockPos_succ_shift p k d, cableBlockPos_succ_shift (p + d) k b]
      have hfar1 : BraidEq n (cableRow p b ++ cableBlockPos (p + b + 1) k d)
          (cableBlockPos (p + b + 1) k d ++ cableRow p b) := by
        apply BraidEq.blockFar
        intro g hg h hh
        have hgm := cableRow_mem hg
        have hhm := cableBlockPos_mem hh
        omega
      have h1 : BraidEq n
          ((cableBlockPos (p + 1) k b ++ cableRow p b) ++
            (cableBlockPos (p + b + 1) k d ++ cableRow (p + b) d) ++ cableBlockPos p b d)
          (cableBlockPos (p + 1) k b ++ cableBlockPos (p + b + 1) k d ++
            (cableRow p b ++ cableRow (p + b) d ++ cableBlockPos p b d)) := by
        have := BraidEq.congr_mid (cableBlockPos (p + 1) k b) (cableRow (p + b) d ++ cableBlockPos p b d) hfar1
        simpa only [List.append_assoc] using this
      have h2 : BraidEq n
          (cableBlockPos (p + 1) k b ++ cableBlockPos (p + b + 1) k d ++
            (cableRow p b ++ cableRow (p + b) d ++ cableBlockPos p b d))
          ((cableBlockPos (p + 1) k b ++ cableBlockPos (p + 1 + b) k d ++ cableBlockPos (p + 1) b d) ++
            cableRow p d ++ cableRow (p + d) b) := by
        have hpb : p + b + 1 = p + 1 + b := by omega
        rw [hpb]
        have := BraidEq.append_left (cableBlockPos (p + 1) k b ++ cableBlockPos (p + 1 + b) k d)
          (cableBlockPos_yb_1 n p b d (by omega))
        simpa only [List.append_assoc] using this
      have h3 : BraidEq n
          ((cableBlockPos (p + 1) k b ++ cableBlockPos (p + 1 + b) k d ++ cableBlockPos (p + 1) b d) ++
            cableRow p d ++ cableRow (p + d) b)
          ((cableBlockPos (p + 1 + k) b d ++ cableBlockPos (p + 1) k d ++ cableBlockPos (p + 1 + d) k b) ++
            cableRow p d ++ cableRow (p + d) b) := by
        have := BraidEq.append_right (cableRow p d ++ cableRow (p + d) b) (ih (p + 1) (by omega))
        simpa only [List.append_assoc] using this
      have hfar2 : BraidEq n (cableBlockPos (p + 1 + d) k b ++ cableRow p d)
          (cableRow p d ++ cableBlockPos (p + 1 + d) k b) := by
        apply BraidEq.symm
        apply BraidEq.blockFar
        intro g hg h hh
        have hgm := cableRow_mem hg
        have hhm := cableBlockPos_mem hh
        omega
      have h4 : BraidEq n
          ((cableBlockPos (p + 1 + k) b d ++ cableBlockPos (p + 1) k d ++ cableBlockPos (p + 1 + d) k b) ++
            cableRow p d ++ cableRow (p + d) b)
          (cableBlockPos (p + (k + 1)) b d ++ (cableBlockPos (p + 1) k d ++ cableRow p d) ++
            (cableBlockPos (p + d + 1) k b ++ cableRow (p + d) b)) := by
        have hpk : p + 1 + k = p + (k + 1) := by omega
        have hpd : p + 1 + d = p + d + 1 := by omega
        rw [hpk, hpd]
        have := BraidEq.congr_mid (cableBlockPos (p + (k + 1)) b d ++ cableBlockPos (p + 1) k d)
          (cableRow (p + d) b) (by simpa only [hpd] using hfar2)
        simpa only [List.append_assoc] using this
      exact BraidEq.trans h1 (BraidEq.trans h2 (BraidEq.trans h3 h4))

lemma colored_riii (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool) (c : Fin n → ℕ)
    (hi : i + 2 < n) :
    coloredBracket n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) c =
      coloredBracket n (u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v) c := by
  unfold coloredBracket
  set c₁ := braidColors n u c
  have h0 : i < n := by omega
  have h1 : i + 1 < n := by omega
  have hcolors : braidColors n [(i, pos), (i + 1, pos), (i, pos)] c₁ =
      braidColors n [(i + 1, pos), (i, pos), (i + 1, pos)] c₁ := by
    funext k
    simp only [braidColors]
    congr 1
    by_cases hk0 : k.val = i
    · have hke : k = ⟨i, h0⟩ := by ext; exact hk0
      rw [hke, stepPerm_at_left n i h1, stepPerm_at_left n (i + 1) hi,
        stepPerm_eq_of_ne n i ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega),
        stepPerm_eq_of_ne n (i + 1) ⟨i, h0⟩ (by dsimp; omega) (by dsimp; omega),
        stepPerm_at_left n i h1, stepPerm_at_left n (i + 1) hi]
    · by_cases hk1 : k.val = i + 1
      · have hke : k = ⟨i + 1, h1⟩ := by ext; exact hk1
        rw [hke, stepPerm_at_right n i h1,
          stepPerm_eq_of_ne n (i + 1) ⟨i, h0⟩ (by dsimp; omega) (by dsimp; omega),
          stepPerm_at_left n i h1,
          stepPerm_at_left n (i + 1) hi,
          stepPerm_eq_of_ne n i ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega),
          stepPerm_at_right n (i + 1) hi]
      · by_cases hk2 : k.val = i + 2
        · have hke : k = ⟨i + 2, hi⟩ := by ext; exact hk2
          rw [hke, stepPerm_eq_of_ne n i ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega),
            stepPerm_at_right n (i + 1) hi, stepPerm_at_right n i h1,
            stepPerm_eq_of_ne n (i + 1) ⟨i, h0⟩ (by dsimp; omega) (by dsimp; omega)]
        · rw [stepPerm_eq_of_ne n i k hk0 hk1,
            stepPerm_eq_of_ne n (i + 1) k hk1 hk2,
            stepPerm_eq_of_ne n i k hk0 hk1,
            stepPerm_eq_of_ne n (i + 1) k hk1 hk2]
  have hL : cableBraid n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) c =
      cableBraid n u c ++ cableBraid n [(i, pos), (i + 1, pos), (i, pos)] c₁ ++
        cableBraid n v (braidColors n [(i, pos), (i + 1, pos), (i, pos)] c₁) := by
    have hs : u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v =
        u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v := by simp
    rw [hs, cableBraid_append, cableBraid_append, braidColors_append]
  have hR : cableBraid n (u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v) c =
      cableBraid n u c ++ cableBraid n [(i + 1, pos), (i, pos), (i + 1, pos)] c₁ ++
        cableBraid n v (braidColors n [(i, pos), (i + 1, pos), (i, pos)] c₁) := by
    have hs : u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v =
        u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v := by simp
    rw [hs, cableBraid_append, cableBraid_append, braidColors_append, ← hcolors]
  rw [hL, hR]
  apply BraidEq.kauffman_eq
  apply BraidEq.congr_mid
  set p := cableOffset n c₁ i
  set a := c₁ ⟨i, h0⟩
  set b := c₁ ⟨i + 1, h1⟩
  set d := c₁ ⟨i + 2, hi⟩
  have hbound : p + a + b + d ≤ ∑ j : Fin n, c j := by
    rw [← sum_braidColors n u c]
    change p + a + b + d ≤ ∑ j : Fin n, c₁ j
    have hstep1 := cableOffset_succ n i h0 c₁
    have hstep2 : cableOffset n c₁ (i + 2) = cableOffset n c₁ (i + 1) + b :=
      cableOffset_succ n (i + 1) h1 c₁
    have hstep3 : cableOffset n c₁ (i + 3) = cableOffset n c₁ (i + 2) + d :=
      cableOffset_succ n (i + 2) hi c₁
    have hle := cableOffset_le_sum n (i + 3) c₁
    omega
  have hmidL : cableBraid n [(i, pos), (i + 1, pos), (i, pos)] c₁ =
      cableBlock p a b pos ++ cableBlock (p + b) a d pos ++ cableBlock p b d pos := by
    simp only [cableBraid, h0, h1, hi, ↓reduceDIte, List.append_nil, List.append_assoc]
    have ho1 : cableOffset n (fun j => c₁ (stepPerm n i j)) (i + 1) = p + b := by
      rw [cableOffset_succ n i h0, cableOffset_stepPerm_of_le n i i (le_refl i) c₁]
      simp only [stepPerm_at_left n i h1, p, b]
    have ho2 : cableOffset n (fun j => c₁ (stepPerm n i (stepPerm n (i + 1) j))) i = p := by
      rw [cableOffset_stepPerm_of_le n (i + 1) i (by omega) (fun j => c₁ (stepPerm n i j)),
        cableOffset_stepPerm_of_le n i i (le_refl i) c₁]
    rw [ho1, ho2, stepPerm_at_right n i h1,
      stepPerm_eq_of_ne n i ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega),
      stepPerm_eq_of_ne n (i + 1) ⟨i, h0⟩ (by dsimp; omega) (by dsimp; omega),
      stepPerm_at_left n i h1, stepPerm_at_left n (i + 1) hi,
      stepPerm_eq_of_ne n i ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega)]
  have hmidR : cableBraid n [(i + 1, pos), (i, pos), (i + 1, pos)] c₁ =
      cableBlock (p + a) b d pos ++ cableBlock p a d pos ++ cableBlock (p + d) a b pos := by
    simp only [cableBraid, h0, h1, hi, ↓reduceDIte, List.append_nil, List.append_assoc]
    have ho0 : cableOffset n c₁ (i + 1) = p + a := cableOffset_succ n i h0 c₁
    have ho1 : cableOffset n (fun j => c₁ (stepPerm n (i + 1) j)) i = p :=
      cableOffset_stepPerm_of_le n (i + 1) i (by omega) c₁
    have ho2 : cableOffset n (fun j => c₁ (stepPerm n (i + 1) (stepPerm n i j))) (i + 1) = p + d := by
      rw [cableOffset_succ n i h0,
        cableOffset_stepPerm_of_le n i i (le_refl i) (fun j => c₁ (stepPerm n (i + 1) j)),
        cableOffset_stepPerm_of_le n (i + 1) i (by omega) c₁]
      simp only [stepPerm_at_left n i h1, stepPerm_at_left n (i + 1) hi, p, d]
    rw [ho0, ho1, ho2,
      stepPerm_eq_of_ne n (i + 1) ⟨i, h0⟩ (by dsimp; omega) (by dsimp; omega),
      stepPerm_at_left n (i + 1) hi,
      stepPerm_at_right n i h1,
      stepPerm_eq_of_ne n (i + 1) ⟨i, h0⟩ (by dsimp; omega) (by dsimp; omega),
      stepPerm_eq_of_ne n i ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega),
      stepPerm_at_right n (i + 1) hi]
  rw [hmidL, hmidR]
  cases pos
  · simp only [cableBlock_false_eq_revFlip]
    have hrevL : revFlip (cableBlockPos p b a) ++ revFlip (cableBlockPos (p + b) d a) ++
        revFlip (cableBlockPos p d b) =
        revFlip (cableBlockPos p d b ++ cableBlockPos (p + b) d a ++ cableBlockPos p b a) := by
      simp [revFlip_append, List.append_assoc]
    have hrevR : revFlip (cableBlockPos (p + a) d b) ++ revFlip (cableBlockPos p d a) ++
        revFlip (cableBlockPos (p + d) b a) =
        revFlip (cableBlockPos (p + d) b a ++ cableBlockPos p d a ++ cableBlockPos (p + a) d b) := by
      simp [revFlip_append, List.append_assoc]
    rw [hrevL, hrevR]
    exact BraidEq.revFlip_congr (cableBlockPos_yangBaxter (∑ j : Fin n, c j) p d b a (by omega))
  · simp only [cableBlock_true]
    exact cableBlockPos_yangBaxter (∑ j : Fin n, c j) p a b d hbound

lemma colored_markov1 (n : ℕ) (u v : List (ℕ × Bool)) (c : Fin n → ℕ)
    (hc : IsComponentColoring n (u ++ v) c) :
    coloredBracket n (u ++ v) c = coloredBracket n (v ++ u) (braidColors n u c) := by
  unfold coloredBracket
  rw [sum_braidColors, cableBraid_append, cableBraid_append]
  have hcyc : braidColors n v (braidColors n u c) = c := by
    rw [← braidColors_append]; exact hc
  rw [hcyc]
  exact kauffman_markov1 (∑ j : Fin n, c j) (cableBraid n u c) (cableBraid n v (braidColors n u c))

/-! ### Section 11: Strict separation of H ⊔ U₁ via ZMod 5 -/

noncomputable def eval5 : LaurentPolynomial ℤ →+* ZMod 5 :=
  LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 5)) ⟨2, 3, by decide, by decide⟩

lemma eval5_T_one : eval5 (T 1) = 2 := by
  simp [eval5]

lemma eval5_T_neg_one : eval5 (T (-1)) = 3 := by
  simp [eval5]

lemma eval5_loopVal : eval5 loopVal = 2 := by
  unfold loopVal
  simp only [map_sub, map_neg, eval5, eval₂_T]
  decide

lemma eval5_stateFactor_true (b : Bool) :
    eval5 (stateFactor true b) = if b then 3 else 2 := by
  cases b
  · simpa [stateFactor] using eval5_T_one
  · simpa [stateFactor] using eval5_T_neg_one

lemma eval5_kauffman_sq (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (hi : i + 1 < n) :
    eval5 (kauffmanBracket n (u ++ (i, true) :: (i, true) :: v)) =
      -eval5 (kauffmanBracket n (u ++ v)) := by
  have hlist : u ++ (i, true) :: (i, true) :: v = u ++ [(i, true), (i, true)] ++ v := by simp
  rw [hlist, kauffmanBracket_split]
  unfold kauffmanBracket
  simp only [map_sum, map_mul, map_pow, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  rw [sum_fin2_bool]
  simp only [prod_fin2_stateFactor, map_mul]
  rw [numLoops_rii_ff n u v i true true s₀,
    ← numLoops_rii_ft_tf n u v i true true s₀,
    numLoops_rii_tt n u v i true true hi s₀,
    pow_succ, eval5_stateFactor_true false, eval5_stateFactor_true true, eval5_loopVal]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set L := numLoops n (u ++ [(i, true), (i, true)] ++ v)
    (joinState u [(i, true), (i, true)] v s₀ (bool2 false true))
  have hc1 : (2 : ZMod 5) * 2 = -1 := by decide
  have hc2 : (2 : ZMod 5) * 3 + 3 * 2 + 3 * 3 * 2 = 0 := by decide
  calc
    eval5 (stateWeight (u ++ v) s₀) *
        (2 * 2 * 2 ^ numLoops n (u ++ v) s₀ + 2 * 3 * 2 ^ L + 3 * 2 * 2 ^ L +
          3 * 3 * (2 ^ L * 2))
      = eval5 (stateWeight (u ++ v) s₀) *
          ((2 * 2) * 2 ^ numLoops n (u ++ v) s₀ + (2 * 3 + 3 * 2 + 3 * 3 * 2) * 2 ^ L) := by ring
    _ = eval5 (stateWeight (u ++ v) s₀) * ((-1) * 2 ^ numLoops n (u ++ v) s₀ + 0 * 2 ^ L) := by
          rw [hc1, hc2]
    _ = -(eval5 (stateWeight (u ++ v) s₀) * 2 ^ numLoops n (u ++ v) s₀) := by ring

lemma numLoops_nil (n : ℕ) (s : Fin 0 → Bool) : numLoops n [] s = n := by
  unfold numLoops
  let f : Fin (([] : List (ℕ × Bool)).length + 1) × Fin n → Fin n := fun p => p.2
  let g : Fin n → Fin (([] : List (ℕ × Bool)).length + 1) × Fin n := fun j => (⟨0, Nat.zero_lt_succ 0⟩, j)
  have hcard :
      letI := Classical.decRel (Relation.EqvGen (StateAdj n [] s))
      letI := Classical.decRel (Relation.EqvGen (Eq : Fin n → Fin n → Prop))
      Fintype.card (Quotient (Relation.EqvGen.setoid (StateAdj n [] s))) =
        Fintype.card (Quotient (Relation.EqvGen.setoid (Eq : Fin n → Fin n → Prop))) := by
    apply card_quotient_eq_of_eqvGen f g
    · intro x y hxy
      cases hxy with
      | pass t _ _ _ => exact Fin.elim0 t
      | vertLeft t _ _ _ => exact Fin.elim0 t
      | vertRight t _ _ _ => exact Fin.elim0 t
      | cup t _ _ _ _ _ => exact Fin.elim0 t
      | cap t _ _ _ _ _ => exact Fin.elim0 t
      | close j => exact Relation.EqvGen.refl j
    · intro x y hxy; rw [hxy]; exact Relation.EqvGen.refl _
    · rintro ⟨t, j⟩
      have ht : t = ⟨0, Nat.zero_lt_succ 0⟩ := by ext; dsimp; have := t.isLt; simp at this; omega
      rw [ht]; exact Relation.EqvGen.refl _
    · intro j; exact Relation.EqvGen.refl j
  have htriv :
      letI := Classical.decRel (Relation.EqvGen (Eq : Fin n → Fin n → Prop))
      Fintype.card (Quotient (Relation.EqvGen.setoid (Eq : Fin n → Fin n → Prop))) = n := by
    classical
    let sE := Relation.EqvGen.setoid (Eq : Fin n → Fin n → Prop)
    let e : Quotient sE ≃ Fin n :=
      { toFun := Quotient.lift id (fun a b h => by
          induction h with
          | rel _ _ hab => exact hab
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
        invFun := Quotient.mk sE
        left_inv := fun q => by induction q using Quotient.ind with | _ x => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  exact hcard.trans htriv

lemma kauffmanBracket_nil (n : ℕ) : kauffmanBracket n [] = loopVal ^ n := by
  unfold kauffmanBracket
  have huniq : ∀ s : Fin ([] : List (ℕ × Bool)).length → Bool, s = Fin.elim0 := by
    intro s; funext t; exact Fin.elim0 t
  have hsum : (∑ s : Fin ([] : List (ℕ × Bool)).length → Bool,
      stateWeight [] s * loopVal ^ numLoops n [] s) =
      stateWeight [] Fin.elim0 * loopVal ^ numLoops n [] Fin.elim0 := by
    apply Finset.sum_eq_single Fin.elim0
    · intro s _ hs; exact absurd (huniq s) hs
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  simp [stateWeight, numLoops_nil]

lemma separation_example :
    let w : List (ℕ × Bool) := [(0, true), (0, true)]
    let c₁ : Fin 3 → ℕ := fun j => if j.val = 2 then 2 else 1
    let c₂ : Fin 3 → ℕ := fun j => if j.val = 1 then 2 else 1
    ValidBraid 3 w ∧
    IsComponentColoring 3 w c₁ ∧
    IsComponentColoring 3 w c₂ ∧
    (∃ σ : Equiv.Perm (Fin 3), ∀ j, c₂ j = c₁ (σ j)) ∧
    coloredBracket 3 w c₁ ≠ coloredBracket 3 w c₂ := by
  intro w c₁ c₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg; simp [w] at hg; rw [hg]; decide
  · unfold IsComponentColoring; funext j; fin_cases j <;> decide
  · unfold IsComponentColoring; funext j; fin_cases j <;> decide
  · refine ⟨Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩, fun j => ?_⟩
    fin_cases j <;> decide
  · intro heq
    have hsum1 : (∑ j : Fin 3, c₁ j) = 4 := by decide
    have hsum2 : (∑ j : Fin 3, c₂ j) = 4 := by decide
    have hcab1 : cableBraid 3 w c₁ = [(0, true), (0, true)] := by decide
    have hcab2 : cableBraid 3 w c₂ = [(0, true), (1, true), (1, true), (0, true)] := by decide
    have hv1 : eval5 (coloredBracket 3 w c₁) = 4 := by
      unfold coloredBracket
      rw [hsum1, hcab1]
      have hsq := eval5_kauffman_sq 4 [] [] 0 (by decide)
      simp only [List.nil_append, kauffmanBracket_nil, map_pow, eval5_loopVal] at hsq
      rw [hsq]
      decide
    have hv2 : eval5 (coloredBracket 3 w c₂) = 1 := by
      unfold coloredBracket
      rw [hsum2, hcab2]
      have hsq1 := eval5_kauffman_sq 4 [(0, true)] [(0, true)] 1 (by decide)
      have hsq2 := eval5_kauffman_sq 4 [] [] 0 (by decide)
      simp only [List.cons_append, List.nil_append] at hsq1 hsq2
      rw [hsq1, hsq2, neg_neg, kauffmanBracket_nil, map_pow, eval5_loopVal]
      decide
    have hcontra : (4 : ZMod 5) = 1 := by
      rw [← hv1, ← hv2, heq]
    exact absurd hcontra (by decide)

end OMA.P_mo_368414

theorem OMA.solution : type_of% @OMA.S_mo_368414.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_368414.kauffman_rii
  · intro n u v i j p₁ p₂ hij _
    exact OMA.P_mo_368414.kauffman_far n u v i j p₁ p₂ hij
  · intro n u v i pos hi _
    exact OMA.P_mo_368414.kauffman_riii n u v i pos hi
  · intro n u v _
    exact OMA.P_mo_368414.kauffman_markov1 n u v
  · intro n w pos hn hw
    exact ⟨OMA.P_mo_368414.kauffman_markov2 n w pos hn hw,
      OMA.P_mo_368414.jones_markov2 n w pos hn hw⟩
  · exact OMA.P_mo_368414.colored_ones
  · exact OMA.P_mo_368414.colored_rii
  · exact OMA.P_mo_368414.colored_far
  · intro n u v i pos c hi _
    exact OMA.P_mo_368414.colored_riii n u v i pos c hi
  · intro n u v c _ hc
    exact OMA.P_mo_368414.colored_markov1 n u v c hc
  · exact OMA.P_mo_368414.separation_example
