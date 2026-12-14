import OMAStatements.S_mo_241827
open OMA.S_mo_241827 Set Function
namespace FullTypes
private abbrev ar := Ty.arr
private abbrev o := Ty.o
variable {A : Type} {M : Model A}

private lemma fun_ext {a b} (h : Functional M) {f g : Val A (ar a b)}
    (hf : f ∈ M.car (ar a b)) (hg : g ∈ M.car (ar a b))
    (he : ∀ x ∈ M.car a, f x = g x) : f=g := by
  have H : (⟨f,hf⟩ : M.car (ar a b)) = ⟨g,hg⟩ := h a b (funext fun x => Subtype.ext (he x x.2))
  exact congrArg Subtype.val H

private lemma cst (M : Model A) (a : Ty) {b : Ty} {v : Val A b} (hv : v ∈ M.car b) :
    (fun _ : Val A a => v) ∈ M.car (ar a b) := M.app (M.k b a) hv

private lemma ap1 {d a b} {f : Val A (ar d (ar a b))} {g : Val A (ar d a)}
    (hf : f ∈ M.car (ar d (ar a b))) (hg : g ∈ M.car (ar d a)) :
    (fun x => f x (g x)) ∈ M.car (ar d b) := M.app (M.app (M.sub d a b) hf) hg

private lemma ident (M : Model A) (a : Ty) : (fun x : Val A a => x) ∈ M.car (ar a a) :=
  ap1 (M.k a (ar a a)) (M.k a a)

private structure Expr (M : Model A) (p q t : Ty) where
  run : Val A p → Val A q → Val A t
  mem : run ∈ M.car (ar p (ar q t))

private def Expr.lit (p q : Ty) {t : Ty} (a : M.car t) : Expr M p q t :=
  ⟨fun _ _ => a.val,cst M p (cst M q a.2)⟩
private def Expr.fst (M : Model A) (p q : Ty) : Expr M p q p := ⟨_,M.k p q⟩
private def Expr.snd (M : Model A) (p q : Ty) : Expr M p q q := ⟨_,cst M p (ident M q)⟩

private def Expr.ap {p q a b} (f : Expr M p q (ar a b)) (g : Expr M p q a) : Expr M p q b :=
  ⟨fun x y => f.run x y (g.run x y),ap1 (ap1 (cst M p (M.sub q a b)) f.mem) g.mem⟩

private lemma Expr.ext {p q t} (h : Functional M) {u v : Expr M p q t}
    (he : ∀ x : M.car p, ∀ y : M.car q, u.run x y=v.run x y) : u.run=v.run := by
  apply fun_ext h u.mem v.mem
  intro x hx
  exact fun_ext h (M.app u.mem hx) (M.app v.mem hx) (fun y hy => he ⟨x,hx⟩ ⟨y,hy⟩)

private noncomputable def liftF (full : Full M) {a b : Ty} (f : M.car a → M.car b) :
    M.car (ar a b) := (full a b f).choose

private lemma evalF (full : Full M) {a b : Ty} (f : M.car a → M.car b) (x : M.car a) :
    (liftF full f).val x.val = (f x).val :=
  congrArg Subtype.val (congrFun (full a b f).choose_spec x)

private lemma nontrivBase [Nontrivial A] (h : Functional M) : Nontrivial (M.car o) := by
  by_contra! hn
  have H := Expr.ext h (u := Expr.fst M o o) (v := Expr.snd M o o)
    (fun x y => congrArg Subtype.val (Subsingleton.elim x y))
  obtain ⟨a,b,hab⟩ := exists_pair_ne A
  exact hab (congrFun (congrFun H a) b)

private def Generated (B : Type) : Prop :=
  ∃ z : B, ∃ s : B → B, ∀ P : B → Prop, P z → (∀ x, P x → P (s x)) → ∀ x, P x

private lemma transport {B C : Type} (e : B ≃ C) (hc : Generated C) : Generated B := by
  obtain ⟨z,s,hs⟩ := hc
  refine ⟨e.symm z,fun x => e.symm (s (e x)),?_⟩
  intro P hz hstep b
  have H := hs (fun x => P (e.symm x)) hz (fun x hx => by simpa using hstep (e.symm x) hx) (e b)
  simpa using H

private lemma generated (B : Type) [Countable B] [Nonempty B] : Generated B := by
  classical
  rcases finite_or_infinite B with hf|hi
  · let := Fintype.ofFinite B
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := B))
    apply transport ((Fintype.equivFin B).trans (finCongr hn))
    let s (x : Fin (n+1)) : Fin (n+1) := ⟨min (x.val+1) n,by omega⟩
    refine ⟨0,s,?_⟩
    intro P h0 hstep x
    induction x using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      have hh : s j.castSucc=j.succ := Fin.ext (by simp [s])
      exact hh ▸ hstep j.castSucc ih
  · obtain ⟨e : B ≃ ℕ⟩ := nonempty_equiv_of_countable (α := B) (β := ℕ)
    exact transport e ⟨0,Nat.succ,fun P h step x => Nat.rec h step x⟩

private lemma rigid [Nontrivial A] (h : Functional M) (full : Full M) (hc : (M.car o).Countable) :
    ∀ x : A, x ∈ M.car o := by
  classical
  let B := M.car o
  have : Nontrivial B := nontrivBase h
  have : Countable B := hc.to_subtype
  obtain ⟨t,f,htf⟩ := exists_pair_ne B
  obtain ⟨z,s,hs⟩ := generated B
  let step := liftF full (a := o) (b := o) s
  let gate₃ (b x y : B) : B := if b=t then x else y
  let gate₂ (b x : B) := liftF full (a := o) (b := o) (gate₃ b x)
  let gate₁ (b : B) := liftF full (a := o) (b := ar o o) (gate₂ b)
  let gate := liftF full (a := o) (b := ar o (ar o o)) gate₁
  have gate_eq (b x y : B) : gate.val b.val x.val y.val = (gate₃ b x y).val := by
    rw [show gate.val b.val = (gate₁ b).val from evalF full _ b,
      show (gate₁ b).val x.val=(gate₂ b x).val from evalF full _ x, evalF]
  let witness (P : B → B) : B :=
    if edge : ∃ a : B, P a=t ∧ P (s a)≠t then edge.choose else z
  have hw (P : B → B) (hp : P z=t) {x : B} (hx : P x≠t) :
      P (witness P)=t ∧ P (s (witness P))≠t := by
    have H : ∃ a : B, P a=t ∧ P (s a)≠t := by
      by_contra! he
      exact hx (hs (fun a => P a=t) hp he x)
    simpa only [witness,dif_pos H] using H.choose_spec
  let W := liftF full (a := ar o o) (b := o) (fun p => witness (M.restrict o o p))
  let pred := ar o o
  let p := Expr.fst M pred o
  let x := Expr.snd M pred o
  let t' := Expr.lit pred o t
  let w := (Expr.lit pred o W).ap p
  let g := Expr.lit pred o gate
  let test (b u v : Expr M pred o o) := ((g.ap b).ap u).ap v
  let body := test (p.ap (Expr.lit pred o z))
    (test (p.ap w) (test (p.ap ((Expr.lit pred o step).ap w)) (p.ap x) t') (p.ap x)) t'
  have eqbody : body.run=t'.run := by
    apply Expr.ext h
    intro p₀ x₀
    let P := M.restrict o o p₀
    change gate.val (p₀.val z.val)
      (gate.val (p₀.val (W.val p₀.val))
        (gate.val (p₀.val (step.val (W.val p₀.val))) (p₀.val x₀.val) t.val)
        (p₀.val x₀.val)) t.val=t.val
    have wval : W.val p₀.val=(witness P).val := evalF full _ p₀
    rw [wval, evalF full s]
    change gate.val (P z).val (gate.val (P (witness P)).val
      (gate.val (P (s (witness P))).val (P x₀).val t.val) (P x₀).val) t.val=t.val
    rw [gate_eq,gate_eq,gate_eq]
    by_cases h0 : P z=t <;> by_cases hx : P x₀=t
    all_goals simp [gate₃,h0,hx]
    all_goals have H := hw P h0 hx
    all_goals simp [H.1,H.2]
  let mark (a : A) : A := if a ∈ M.car o then t.val else f.val
  have mt (a : A) : mark a=t.val ∨ mark a=f.val := by
    by_cases hm : a ∈ M.car o
    · exact Or.inl (if_pos hm)
    · exact Or.inr (if_neg hm)
  have gT (u v : A) (hu : u=t.val ∨ u=f.val) (hv : v=t.val ∨ v=f.val) :
      gate.val t.val u v=u := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rw [gate_eq] <;> simp [gate₃]
  have gF (u v : A) (hu : u=t.val ∨ u=f.val) (hv : v=t.val ∨ v=f.val) :
      gate.val f.val u v=v := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rw [gate_eq] <;> simp [gate₃,Ne.symm htf]
  intro a
  by_contra ha
  have H := congrFun (congrFun eqbody mark) a
  let w₀ := W.val mark
  change gate.val (mark z.val) (gate.val (mark w₀)
    (gate.val (mark (step.val w₀)) (mark a) t.val) (mark a)) t.val=t.val at H
  have hz : mark z.val=t.val := if_pos z.2
  have hva : mark a=f.val := if_neg ha
  rw [hz,hva] at H
  have hf' : f.val ≠ t.val := fun e => htf (Subtype.ext e.symm)
  have bt : t.val=t.val ∨ t.val=f.val := Or.inl rfl
  have bf : f.val=t.val ∨ f.val=f.val := Or.inr rfl
  by_cases hb : w₀ ∈ M.car o
  · have h₁ : mark w₀=t.val := if_pos hb
    have h₂ : mark (step.val w₀)=t.val := if_pos (M.app step.2 hb)
    rw [h₁,h₂,gT _ _ bf bt,gT _ _ bf bf,gT _ _ bf bt] at H
    exact hf' H
  · have h₁ : mark w₀=f.val := if_neg hb
    rw [h₁] at H
    rcases mt (step.val w₀) with h₂|h₂
    · rw [h₂,gT _ _ bf bt,gF _ _ bf bf,gT _ _ bf bt] at H
      exact hf' H
    · rw [h₂,gF _ _ bf bt,gF _ _ bt bf,gT _ _ bf bt] at H
      exact hf' H

private inductive Code where
 | point (n : ℕ)
 | con (a b : Ty)
 | sub (a b c : Ty)
 | apply (f v : Code)
 | diff (f g : Code)
 deriving Countable

private noncomputable def applyTag (f v : Sigma (Val A)) : Option (Sigma (Val A)) := by
  classical
  exact match f,v with
    | ⟨.arr a b,u⟩, ⟨t,x⟩ =>
      if h : t=a then some ⟨b,u (h ▸ x)⟩ else none
    | _,_ => none

private noncomputable def diffTag (f g : Sigma (Val A)) : Option (Sigma (Val A)) := by
  classical
  exact match f,g with
    | ⟨.arr a b,u⟩, ⟨t,v⟩ =>
      if h : t=ar a b then
        if H : ∃ x, u x ≠ (h ▸ v : Val A (ar a b)) x then some ⟨a,H.choose⟩ else none
      else none
    | _,_ => none

private noncomputable def value (v : ℕ → A) : Code → Option (Sigma (Val A))
 | .point n => some ⟨o,v n⟩
 | .con a b => some ⟨ar a (ar b a),fun x _ => x⟩
 | .sub a b c => some ⟨ar (ar a (ar b c)) (ar (ar a b) (ar a c)), fun f g x => f x (g x)⟩
 | .apply f x => do applyTag (← value v f) (← value v x)
 | .diff f g => do diffTag (← value v f) (← value v g)

private noncomputable def seed (v : ℕ → A) : Model A where
  car t := {x | ∃ u, value v u=some ⟨t,x⟩}
  app := by
    rintro a b f x ⟨u,hu⟩ ⟨w,hw⟩
    exact ⟨.apply u w,by simp [value,hu,hw,applyTag]⟩
  k a b := ⟨.con a b,rfl⟩
  sub a b c := ⟨.sub a b c,rfl⟩

private lemma seed_func (v : ℕ → A) : Functional (seed v) := by
  classical
  intro a b f g h
  apply Subtype.ext
  by_contra hn
  obtain ⟨u,hu⟩ := f.2
  obtain ⟨w,hw⟩ := g.2
  have he : ∃ x, f.val x ≠ g.val x := Function.ne_iff.mp hn
  have hx : he.choose ∈ (seed v).car a :=
    ⟨.diff u w,by simp [value,hu,hw,diffTag,he]⟩
  exact he.choose_spec (congrArg Subtype.val (congrFun h ⟨_,hx⟩))

private lemma seed_count (v : ℕ → A) : ((seed v).car o).Countable := by
  classical
  change Countable {x // x ∈ (seed v).car o}
  let code (x : (seed v).car o) : Code := x.property.choose
  have hcode (x : (seed v).car o) : value v (code x)=some ⟨o,x.val⟩ := x.property.choose_spec
  apply Function.Injective.countable (f := code)
  intro x y he
  have H := (hcode x).symm.trans ((congrArg (value v) he).trans (hcode y))
  apply Subtype.ext
  simpa using H


private lemma maximalAvoid {X : Set A} (M₀ : Model A) (hf₀ : Functional M₀) (ha₀ : Avoids M₀ X) :
    ∃ N : Model A, MaximalAvoiding X N := by
  classical
  let : Preorder (Model A) := {
    le := Extends
    le_refl := fun _ _ => Subset.rfl
    le_trans := fun _ _ _ h k t => (h t).trans (k t) }
  let S := {N : Model A | Functional N ∧ Avoids N X}
  suffices ∃ N : Model A, Maximal (· ∈ S) N by
    obtain ⟨N,hN,hm⟩ := this
    exact ⟨N,hN.1,hN.2,fun P h1 h2 he => hm ⟨h1,h2⟩ he⟩
  obtain ⟨N,_,hN⟩ := zorn_le_nonempty₀ S (x := M₀) (hxs := ⟨hf₀,ha₀⟩) (by
    intro c hS chain M₁ h₁
    let U (t : Ty) : Set (Val A t) := {x | ∃ M ∈ c, x ∈ M.car t}
    have upper (N : Model A) (hN : N ∈ c) (t : Ty) : N.car t ⊆ U t :=
      fun _ hx => ⟨N,hN,hx⟩
    have both {M N : Model A} (hM : M∈c) (hN : N∈c) :
        ∃ P ∈ c, Extends M P ∧ Extends N P := by
      rcases chain.total hM hN with h|h
      · exact ⟨N,hN,h,le_refl N⟩
      · exact ⟨M,hM,le_refl M,h⟩
    let big : Model A := {
      car := U
      app := by
        rintro a b f x ⟨M,hM,hf⟩ ⟨N,hN,hx⟩
        obtain ⟨P,hP,hMP,hNP⟩ := both hM hN
        exact upper P hP b (P.app (hMP _ hf) (hNP _ hx))
      k := fun s t => upper M₁ h₁ _ (M₁.k s t)
      sub := fun a b d => upper M₁ h₁ _ (M₁.sub a b d) }
    refine ⟨big,⟨?_,?_⟩,upper⟩
    · intro a b f g he
      obtain ⟨M,hM,hf⟩ := f.2
      obtain ⟨N,hN,hg⟩ := g.2
      obtain ⟨P,hP,hMP,hNP⟩ := both hM hN
      apply Subtype.ext
      apply fun_ext (hS hP).1 (hMP _ hf) (hNP _ hg)
      intro x hx
      exact congrArg Subtype.val (congrFun he ⟨x,upper P hP _ hx⟩)
    · apply Set.disjoint_left.mpr
      rintro x ⟨M,hM,hx⟩ hX
      exact Set.disjoint_left.mp (hS hM).2 hx hX)
  exact ⟨N,hN⟩

private lemma counterexample :
    ∃ X : Set ℝ, X.Infinite ∧ Xᶜ.Infinite ∧
      (∀ M : Model ℝ, Functional M → Avoids M X → ¬Full M) ∧
      (∃ N : Model ℝ, MaximalAvoiding X N) := by
  let v : ℕ → ℝ := fun n => n
  let Y : Set ℝ := (seed v).car o
  have hY : Y.Countable := seed_count v
  have hi : Y.Infinite := by
    apply (Set.infinite_range_of_injective (f := v) (by exact Nat.cast_injective)).mono
    rintro _ ⟨n,rfl⟩
    exact ⟨.point n,rfl⟩
  have hX : Yᶜ.Infinite := by
    intro hh
    exact Set.not_countable_univ (α := ℝ) (by simpa using hY.union hh.countable)
  refine ⟨Yᶜ,hX,by simpa,?_,maximalAvoid (seed v) (seed_func v) disjoint_compl_right⟩
  intro M hf ha full
  obtain ⟨x,hx⟩ := hX.nonempty
  have hsub : M.car o ⊆ Y := disjoint_compl_right_iff_subset.mp ha
  exact hx (hsub (rigid hf full (hY.mono hsub) x))

end FullTypes

theorem OMA.solution : type_of% @OMA.S_mo_241827.main := by
  obtain ⟨X, hX, hY, noFull, M, hm⟩ := FullTypes.counterexample
  refine ⟨X, hX, hY, ?_, M, hm, noFull M hm.1 hm.2.1⟩
  rintro ⟨N, hFunctional, hFull, hAvoids⟩
  exact noFull N hFunctional hAvoids hFull
