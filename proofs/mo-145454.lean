import OMAStatements.S_mo_145454

namespace OMA.P_mo_145454

open OMA.S_mo_145454

/-! ### Section 1: `AddCommGroup` Structure and Universal Property of `PresGroup R` -/

private def negSum {α : Type*} (l : FormalSum α) : FormalSum α :=
  (l.map (fun p => (!p.1, p.2))).reverse

private theorem negSum_append {α : Type*} (x y : FormalSum α) :
    negSum (x ++ y) = negSum y ++ negSum x := by
  simp [negSum]

private theorem rel_add_neg_bool {α : Type*} {R : FormalSum α → FormalSum α → Prop}
    (s : Bool) (a : α) : RelClosure R [(s, a), (!s, a)] [] := by
  cases s with
  | true => exact RelClosure.add_neg a
  | false =>
      exact RelClosure.trans (RelClosure.add_comm [(false, a)] [(true, a)]) (RelClosure.add_neg a)

private theorem rel_append_negSum {α : Type*} {R : FormalSum α → FormalSum α → Prop} :
    ∀ x : FormalSum α, RelClosure R (x ++ negSum x) []
  | [] => RelClosure.refl []
  | (s, a) :: t => by
      have h1 : ((s, a) :: t) ++ negSum ((s, a) :: t) =
          [(s, a)] ++ (t ++ negSum t) ++ [(!s, a)] := by
        simp [negSum]
      rw [h1]
      have hmid : RelClosure R ([(s, a)] ++ (t ++ negSum t) ++ [(!s, a)])
          ([(s, a)] ++ [] ++ [(!s, a)]) :=
        RelClosure.add_congr
          (RelClosure.add_congr (RelClosure.refl _) (rel_append_negSum t))
          (RelClosure.refl _)
      have hsimp : [(s, a)] ++ ([] : FormalSum α) ++ [(!s, a)] = [(s, a), (!s, a)] := rfl
      rw [hsimp] at hmid
      exact RelClosure.trans hmid (rel_add_neg_bool s a)

private theorem rel_negSum_congr {α : Type*} {R : FormalSum α → FormalSum α → Prop}
    {x y : FormalSum α} (h : RelClosure R x y) : RelClosure R (negSum x) (negSum y) := by
  have h1 : RelClosure R (negSum x) (negSum x ++ (y ++ negSum y)) := by
    have h0 : RelClosure R (negSum x ++ []) (negSum x ++ (y ++ negSum y)) :=
      RelClosure.add_congr (RelClosure.refl _) (RelClosure.symm (rel_append_negSum y))
    simpa using h0
  have h2 : RelClosure R (negSum x ++ (y ++ negSum y)) ((negSum x ++ y) ++ negSum y) := by
    rw [List.append_assoc]; exact RelClosure.refl _
  have h3 : RelClosure R ((negSum x ++ y) ++ negSum y) ((x ++ negSum x) ++ negSum y) :=
    RelClosure.add_congr
      (RelClosure.trans (RelClosure.add_comm _ _)
        (RelClosure.add_congr (RelClosure.symm h) (RelClosure.refl _)))
      (RelClosure.refl _)
  have h4 : RelClosure R ((x ++ negSum x) ++ negSum y) (negSum y) := by
    have h0 : RelClosure R ((x ++ negSum x) ++ negSum y) ([] ++ negSum y) :=
      RelClosure.add_congr (rel_append_negSum x) (RelClosure.refl (negSum y))
    simpa using h0
  exact RelClosure.trans h1 (RelClosure.trans h2 (RelClosure.trans h3 h4))

private def presNeg {α : Type*} {R : FormalSum α → FormalSum α → Prop}
    (x : PresGroup R) : PresGroup R :=
  Quot.liftOn x (fun l => Quot.mk (RelClosure R) (negSum l))
    (fun _ _ h => Quot.sound (rel_negSum_congr h))

private theorem pres_add_assoc {α : Type*} {R : FormalSum α → FormalSum α → Prop}
    (x y z : PresGroup R) :
    PresGroup.add (PresGroup.add x y) z = PresGroup.add x (PresGroup.add y z) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        change Quot.mk (RelClosure R) ((a ++ b) ++ c) = Quot.mk (RelClosure R) (a ++ (b ++ c))
        rw [List.append_assoc]

private theorem pres_zero_add {α : Type*} {R : FormalSum α → FormalSum α → Prop}
    (x : PresGroup R) : PresGroup.add PresGroup.zero x = x := by
  induction x using Quot.ind with
  | _ a => rfl

private theorem pres_add_zero {α : Type*} {R : FormalSum α → FormalSum α → Prop}
    (x : PresGroup R) : PresGroup.add x PresGroup.zero = x := by
  induction x using Quot.ind with
  | _ a =>
    change Quot.mk (RelClosure R) (a ++ []) = Quot.mk (RelClosure R) a
    simp

private theorem pres_add_comm {α : Type*} {R : FormalSum α → FormalSum α → Prop}
    (x y : PresGroup R) : PresGroup.add x y = PresGroup.add y x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact Quot.sound (RelClosure.add_comm a b)

private theorem pres_neg_add_cancel {α : Type*} {R : FormalSum α → FormalSum α → Prop}
    (x : PresGroup R) : PresGroup.add (presNeg x) x = PresGroup.zero := by
  induction x using Quot.ind with
  | _ a =>
    exact Quot.sound (RelClosure.trans (RelClosure.add_comm (negSum a) a) (rel_append_negSum a))

private instance instZeroPresGroup {α : Type*} {R : FormalSum α → FormalSum α → Prop} :
    Zero (PresGroup R) := ⟨PresGroup.zero⟩

private instance instAddPresGroup {α : Type*} {R : FormalSum α → FormalSum α → Prop} :
    Add (PresGroup R) := ⟨PresGroup.add⟩

private instance instNegPresGroup {α : Type*} {R : FormalSum α → FormalSum α → Prop} :
    Neg (PresGroup R) := ⟨presNeg⟩

private instance instAddCommGroupPresGroup {α : Type*} {R : FormalSum α → FormalSum α → Prop} :
    AddCommGroup (PresGroup R) where
  add_assoc := pres_add_assoc
  zero_add := pres_zero_add
  add_zero := pres_add_zero
  add_comm := pres_add_comm
  neg_add_cancel := pres_neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

private def evalSum {α A : Type*} [AddCommGroup A] (φ : α → A) : FormalSum α → A
  | [] => 0
  | (true, a) :: t => φ a + evalSum φ t
  | (false, a) :: t => -φ a + evalSum φ t

private theorem evalSum_append {α A : Type*} [AddCommGroup A] (φ : α → A) :
    ∀ x y : FormalSum α, evalSum φ (x ++ y) = evalSum φ x + evalSum φ y
  | [], y => by simp [evalSum]
  | (true, a) :: t, y => by simp [evalSum, evalSum_append φ t y, add_assoc]
  | (false, a) :: t, y => by simp [evalSum, evalSum_append φ t y, add_assoc]

private theorem evalSum_relClosure {α A : Type*} [AddCommGroup A]
    {R : FormalSum α → FormalSum α → Prop} (φ : α → A)
    (hR : ∀ x y, R x y → evalSum φ x = evalSum φ y)
    {x y : FormalSum α} (h : RelClosure R x y) : evalSum φ x = evalSum φ y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | rel hr => exact hR _ _ hr
  | add_congr _ _ ih1 ih2 => rw [evalSum_append, evalSum_append, ih1, ih2]
  | add_comm a b => rw [evalSum_append, evalSum_append, add_comm]
  | add_neg a => simp [evalSum]

private def presLift {α A : Type*} [AddCommGroup A]
    {R : FormalSum α → FormalSum α → Prop} (φ : α → A)
    (hR : ∀ x y, R x y → evalSum φ x = evalSum φ y) : PresGroup R → A :=
  Quot.lift (evalSum φ) (fun _ _ h => evalSum_relClosure φ hR h)

private theorem presLift_isHom {α A : Type*} [AddCommGroup A]
    {R : FormalSum α → FormalSum α → Prop} (φ : α → A)
    (hR : ∀ x y, R x y → evalSum φ x = evalSum φ y) :
    IsPresHom (presLift φ hR) := by
  refine ⟨rfl, fun x y => ?_⟩
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact evalSum_append φ a b

private theorem presLift_of {α A : Type*} [AddCommGroup A]
    {R : FormalSum α → FormalSum α → Prop} (φ : α → A)
    (hR : ∀ x y, R x y → evalSum φ x = evalSum φ y) (a : α) :
    presLift φ hR (PresGroup.of a) = φ a := by
  change φ a + 0 = φ a
  exact add_zero (φ a)

private theorem isPresHom_zero {α A : Type*} [AddCommGroup A]
    {R : FormalSum α → FormalSum α → Prop} {f : PresGroup R → A}
    (hf : IsPresHom f) : f 0 = 0 := hf.1

private theorem isPresHom_add {α A : Type*} [AddCommGroup A]
    {R : FormalSum α → FormalSum α → Prop} {f : PresGroup R → A}
    (hf : IsPresHom f) (x y : PresGroup R) : f (x + y) = f x + f y := hf.2 x y

private theorem isPresHom_neg {α A : Type*} [AddCommGroup A]
    {R : FormalSum α → FormalSum α → Prop} {f : PresGroup R → A}
    (hf : IsPresHom f) (x : PresGroup R) : f (-x) = -f x := by
  have h0 : f (-x) + f x = 0 := by
    rw [← hf.2 (-x) x]
    change f (PresGroup.add (presNeg x) x) = 0
    rw [pres_neg_add_cancel, hf.1]
  exact eq_neg_of_add_eq_zero_left h0

private def presMk {α : Type*} {R : FormalSum α → FormalSum α → Prop}
    (l : FormalSum α) : PresGroup R := Quot.mk (RelClosure R) l

private theorem isPresHom_ext {α A : Type*} [AddCommGroup A]
    {R : FormalSum α → FormalSum α → Prop} {f g : PresGroup R → A}
    (hf : IsPresHom f) (hg : IsPresHom g)
    (heq : ∀ a : α, f (PresGroup.of a) = g (PresGroup.of a)) : f = g := by
  funext x
  induction x using Quot.ind with
  | _ l =>
  change f (presMk l) = g (presMk l)
  induction l with
  | nil => exact hf.1.trans hg.1.symm
  | cons p t ih =>
      rcases p with ⟨s, a⟩
      have hsplit : (presMk ((s, a) :: t) : PresGroup R) =
          PresGroup.add (presMk [(s, a)]) (presMk t) := rfl
      rw [hsplit, hf.2, hg.2, ih]
      congr 1
      cases s with
      | true => exact heq a
      | false =>
          have hneg : (presMk [(false, a)] : PresGroup R) = -(PresGroup.of a) := rfl
          rw [hneg, isPresHom_neg hf, isPresHom_neg hg, heq a]

private theorem isPresHom_zsmul {α A : Type*} [AddCommGroup A]
    {R : FormalSum α → FormalSum α → Prop} {f : PresGroup R → A}
    (hf : IsPresHom f) (z : ℤ) (x : PresGroup R) : f (z • x) = z • f x := by
  have hnat : ∀ n : ℕ, f (n • x) = n • f x := by
    intro n
    induction n with
    | zero => rw [zero_nsmul, zero_nsmul]; exact hf.1
    | succ n ih =>
        rw [succ_nsmul, succ_nsmul, ← ih]
        exact hf.2 (n • x) x
  cases z with
  | ofNat n => simpa using hnat n
  | negSucc n =>
      rw [negSucc_zsmul, negSucc_zsmul, isPresHom_neg hf, hnat (n + 1)]

private theorem isPresMap_iff_isPresHom {α β : Type*}
    {R : FormalSum α → FormalSum α → Prop} {S : FormalSum β → FormalSum β → Prop}
    (f : PresGroup R → PresGroup S) : IsPresMap f ↔ IsPresHom f := Iff.rfl

private theorem isPresHom_comp {α β A : Type*} [AddCommGroup A]
    {R : FormalSum α → FormalSum α → Prop} {S : FormalSum β → FormalSum β → Prop}
    {f : PresGroup R → PresGroup S} {g : PresGroup S → A}
    (hf : IsPresMap f) (hg : IsPresHom g) : IsPresHom (fun x => g (f x)) :=
  ⟨by dsimp only; rw [hf.1, hg.1], fun x y => by dsimp only; rw [hf.2, hg.2]⟩

private theorem isPresMap_comp {α β γ : Type*}
    {R : FormalSum α → FormalSum α → Prop} {S : FormalSum β → FormalSum β → Prop}
    {T : FormalSum γ → FormalSum γ → Prop}
    {f : PresGroup R → PresGroup S} {g : PresGroup S → PresGroup T}
    (hf : IsPresMap f) (hg : IsPresMap g) : IsPresMap (fun x => g (f x)) :=
  isPresHom_comp hf hg

private theorem isPresMap_id {α : Type*} {R : FormalSum α → FormalSum α → Prop} :
    IsPresMap (id : PresGroup R → PresGroup R) :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem isPresHom_finset_sum {α A ι : Type*} [AddCommGroup A]
    {R : FormalSum α → FormalSum α → Prop} {f : PresGroup R → A}
    (hf : IsPresHom f) (s : Finset ι) (g : ι → PresGroup R) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hf.1
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      exact hf.2 (g a) (∑ i ∈ s, g i)

/-! ### Section 2: Part 1 — Abstract Valuation Group $E(S)$ and Cokernel $\mathcal{P}(S, L)$ -/

private theorem part1A_universal {P A : Type*} [AddCommGroup A]
    (S : PolytopeSystem P) (φ : P → A) (hφ : IsValuation S φ) :
    ∃! f : EGroup S → A, IsPresHom f ∧ ∀ x : P, f (PresGroup.of x) = φ x := by
  have hR : ∀ x y, ValuationRel S x y → evalSum φ x = evalSum φ y := by
    intro x y hr
    cases hr with
    | cong hc => simp [evalSum, hφ.2.1 _ _ hc]
    | incl_excl hu hi =>
        simp only [evalSum, add_zero]
        rw [hφ.2.2 _ _ _ _ hu hi, sub_eq_add_neg, add_assoc]
    | empty => simp [evalSum, hφ.1]
  refine ⟨presLift φ hR, ⟨presLift_isHom φ hR, presLift_of φ hR⟩, ?_⟩
  intro g ⟨hg_hom, hg_of⟩
  exact isPresHom_ext hg_hom (presLift_isHom φ hR) (fun a => by rw [hg_of, presLift_of])

private theorem part1B_cokernel {P A : Type*} [AddCommGroup A]
    (S : PolytopeSystem P) (Lower : P → Prop) :
    ∃ π : EGroup S → PGroup S Lower,
      IsPresMap π ∧
      (∀ x : P, π (PresGroup.of x) = PresGroup.of x) ∧
      (∀ f : EGroup S → A, IsPresHom f →
        ((∀ x : P, Lower x → f (PresGroup.of x) = 0) ↔
         ∃! g : PGroup S Lower → A, IsPresHom g ∧ ∀ y : EGroup S, g (π y) = f y)) := by
  have hRπ : ∀ x y, ValuationRel S x y →
      evalSum (PresGroup.of : P → PGroup S Lower) x =
      evalSum (PresGroup.of : P → PGroup S Lower) y := by
    intro x y hr
    cases hr with
    | cong hc =>
        simp only [evalSum, add_zero]
        exact Quot.sound (RelClosure.rel (ScissorsRel.base (ValuationRel.cong hc)))
    | incl_excl hu hi =>
        simp only [evalSum, add_zero]
        exact Quot.sound (RelClosure.rel (ScissorsRel.base (ValuationRel.incl_excl hu hi)))
    | empty =>
        simp only [evalSum, add_zero]
        exact Quot.sound (RelClosure.rel (ScissorsRel.base ValuationRel.empty))
  let π : EGroup S → PGroup S Lower := presLift (PresGroup.of : P → PGroup S Lower) hRπ
  refine ⟨π, presLift_isHom _ hRπ, presLift_of _ hRπ, ?_⟩
  intro f hf
  constructor
  · intro hlow
    let φ : P → A := fun x => f (PresGroup.of x)
    have hRf : ∀ x y, ScissorsRel S Lower x y → evalSum φ x = evalSum φ y := by
      intro x y hr
      cases hr with
      | base hb =>
          have heq : (presMk x : EGroup S) = presMk y := Quot.sound (RelClosure.rel hb)
          have hfeval : ∀ l : FormalSum P, evalSum φ l = f (presMk l) := by
            intro l
            induction l with
            | nil => exact hf.1.symm
            | cons p t ih =>
                rcases p with ⟨s, a⟩
                have hsp : (presMk ((s, a) :: t) : EGroup S) =
                    PresGroup.add (presMk [(s, a)]) (presMk t) := rfl
                rw [hsp, hf.2, ← ih]
                cases s with
                | true => rfl
                | false =>
                    change -f (PresGroup.of a) + evalSum φ t = f (-(PresGroup.of a)) + evalSum φ t
                    rw [isPresHom_neg hf]
          rw [hfeval x, hfeval y, heq]
      | lower hl =>
          simp only [evalSum, add_zero, φ, hlow _ hl]
    refine ⟨presLift φ hRf, ⟨presLift_isHom φ hRf, ?_⟩, ?_⟩
    · intro y
      have hcomp := isPresHom_comp (presLift_isHom _ hRπ) (presLift_isHom φ hRf)
      exact congrFun (isPresHom_ext hcomp hf (fun a => by
        dsimp only [π, φ]; rw [presLift_of, presLift_of])) y
    · intro g ⟨hg_hom, hg_eq⟩
      exact isPresHom_ext hg_hom (presLift_isHom φ hRf) (fun a => by
        rw [presLift_of]; dsimp only [φ]; rw [← hg_eq (PresGroup.of a)]; dsimp only [π]; rw [presLift_of])
  · intro ⟨g, ⟨hg_hom, hg_eq⟩, _⟩ x hx
    rw [← hg_eq (PresGroup.of x)]; dsimp only [π]; rw [presLift_of]
    have h0 : (PresGroup.of x : PGroup S Lower) = PresGroup.zero :=
      Quot.sound (RelClosure.rel (ScissorsRel.lower hx))
    rw [h0, hg_hom.1]

/-! ### Section 3: Part 2 — Classifications $E_0(K) \cong \mathbb{Z}$, $E_1(K) \cong \mathbb{Z} \times K$, $\mathcal{P}_1(K) \cong K$ -/

private theorem part2A_E0 {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    ∃ χ : EBox K 0 → ℤ,
      IsPresHom χ ∧ Function.Bijective χ ∧
      ∀ b : Box K 0, χ (PresGroup.of b) = 1 := by
  have hR : ∀ x y, BoxRel K 0 x y →
      evalSum (fun _ : Box K 0 => (1 : ℤ)) x = evalSum (fun _ : Box K 0 => (1 : ℤ)) y := by
    intro x y hr
    cases hr with
    | perm _ _ => rfl
    | cut _ i _ _ => exact i.elim0
  let χ : EBox K 0 → ℤ := presLift (fun _ : Box K 0 => (1 : ℤ)) hR
  let pt0 : Box K 0 := fun i => i.elim0
  let ψ : ℤ → EBox K 0 := fun z => z • PresGroup.of pt0
  have hχ_hom : IsPresHom χ := presLift_isHom _ hR
  have hψ_hom : ∀ z1 z2 : ℤ, ψ (z1 + z2) = ψ z1 + ψ z2 := fun z1 z2 => add_zsmul _ z1 z2
  have hleft : ∀ x : EBox K 0, ψ (χ x) = x := by
    have hcomp : IsPresHom (fun x => ψ (χ x)) :=
      ⟨by dsimp only; rw [hχ_hom.1]; rfl, fun x y => by dsimp only; rw [hχ_hom.2, hψ_hom]⟩
    exact congrFun (isPresHom_ext hcomp isPresMap_id (fun b => by
      have hb : b = pt0 := funext (fun i => i.elim0)
      subst hb
      simp [ψ, χ, presLift_of]))
  have hright : ∀ z : ℤ, χ (ψ z) = z := by
    intro z
    simp [ψ, isPresHom_zsmul hχ_hom, χ, presLift_of]
  refine ⟨χ, hχ_hom, ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩,
    fun b => presLift_of _ hR b⟩

private def box1 {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (x : K) (hx : 0 ≤ x) : Box K 1 :=
  fun _ => ⟨x, hx⟩

private theorem box1_eq {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (b : Box K 1) : b = box1 (b 0).1 (b 0).2 := by
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst hi; rfl

private theorem part2B_E1_P1 {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    (∃ Φ : EBox K 1 → ℤ × K,
      IsPresHom Φ ∧ Function.Bijective Φ ∧
      ∀ b : Box K 1, Φ (PresGroup.of b) = (1, (b 0).1)) ∧
    (∃ L : PBox K 1 → K,
      IsPresHom L ∧ Function.Bijective L ∧
      ∀ b : Box K 1, L (PresGroup.of b) = (b 0).1) := by
  -- Part E1 ~= Z x K
  have hR1 : ∀ x y, BoxRel K 1 x y →
      evalSum (fun b : Box K 1 => ((1 : ℤ), (b 0).1)) x =
      evalSum (fun b : Box K 1 => ((1 : ℤ), (b 0).1)) y := by
    intro x y hr
    cases hr with
    | perm b σ =>
        simp only [evalSum, add_zero, Function.comp_apply, Prod.mk.injEq, true_and]
        have h0 : σ 0 = 0 := Fin.eq_zero (σ 0)
        rw [h0]
    | cut b i a c =>
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        simp only [evalSum, add_zero, Function.update_self, Prod.mk_add_mk, Prod.neg_mk,
          Prod.mk.injEq]
        exact ⟨by decide, by simp⟩
  let Φ : EBox K 1 → ℤ × K := presLift (fun b : Box K 1 => ((1 : ℤ), (b 0).1)) hR1
  have hΦ_hom : IsPresHom Φ := presLift_isHom _ hR1
  let pt : EBox K 1 := PresGroup.of (box1 (0 : K) le_rfl)
  let seg : ∀ (t : K), 0 ≤ t → EBox K 1 := fun t ht => PresGroup.of (box1 t ht) - pt
  have hseg_zero : seg 0 le_rfl = 0 := sub_self pt
  have hseg_add : ∀ (a c : K) (ha : 0 ≤ a) (hc : 0 ≤ c),
      seg (a + c) (add_nonneg ha hc) = seg a ha + seg c hc := by
    intro a c ha hc
    have hcut : (PresGroup.of (box1 (a + c) (add_nonneg ha hc)) : EBox K 1) =
        PresGroup.of (box1 a ha) + PresGroup.of (box1 c hc) - pt := by
      have hr := BoxRel.cut (box1 (0 : K) le_rfl) 0 ⟨a, ha⟩ ⟨c, hc⟩
      have hupd : ∀ (x : K) (hx : 0 ≤ x),
          Function.update (box1 (0 : K) le_rfl) 0 ⟨x, hx⟩ = box1 x hx := by
        intro x hx; funext i; rw [Fin.eq_zero i]; simp [box1]
      rw [hupd (a + c) (add_nonneg ha hc), hupd a ha, hupd c hc, hupd 0 le_rfl] at hr
      have hq : (PresGroup.of (box1 (a + c) (add_nonneg ha hc)) : EBox K 1) =
          PresGroup.of (box1 a ha) + (PresGroup.of (box1 c hc) + -pt) := Quot.sound (RelClosure.rel hr)
      rw [hq, ← add_assoc, ← sub_eq_add_neg]
    simp only [seg, hcut, sub_eq_add_neg]
    ac_rfl
  let openSeg : K → EBox K 1 := fun t =>
    if h : 0 ≤ t then seg t h else -(seg (-t) (neg_nonneg.mpr (le_of_not_ge h)))
  have hopenSeg_nonneg : ∀ (t : K) (ht : 0 ≤ t), openSeg t = seg t ht := fun t ht => dif_pos ht
  have hopenSeg_neg : ∀ t : K, openSeg (-t) = -openSeg t := by
    intro t
    by_cases ht : 0 ≤ t
    · by_cases ht0 : t = 0
      · subst ht0; simp [openSeg, hseg_zero]
      · have hneg : ¬ (0 ≤ -t) := by
          intro hle
          have h1 : t = 0 := le_antisymm (neg_nonneg.mp hle) ht
          exact ht0 h1
        simp only [openSeg, dif_pos ht, dif_neg hneg, neg_neg]
    · have hneg : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
      simp only [openSeg, dif_pos hneg, dif_neg ht, neg_neg]
  have hopenSeg_add_nonneg : ∀ (a b : K), 0 ≤ a → openSeg (a + b) = openSeg a + openSeg b := by
    intro a b ha
    by_cases hb : 0 ≤ b
    · rw [hopenSeg_nonneg (a + b) (add_nonneg ha hb), hopenSeg_nonneg a ha,
          hopenSeg_nonneg b hb, hseg_add]
    · have hnb : 0 ≤ -b := neg_nonneg.mpr (le_of_not_ge hb)
      by_cases hab : 0 ≤ a + b
      · have h1 : seg a ha = seg (a + b) hab + seg (-b) hnb := by
          have := hseg_add (a + b) (-b) hab hnb
          simpa [add_neg_cancel_right] using this
        rw [hopenSeg_nonneg (a + b) hab, hopenSeg_nonneg a ha,
            show openSeg b = -seg (-b) hnb from by simp only [openSeg, dif_neg hb], h1]
        exact (add_neg_cancel_right _ _).symm
      · have hnab : 0 ≤ -(a + b) := neg_nonneg.mpr (le_of_not_ge hab)
        have h1 : seg (-b) hnb = seg a ha + seg (-(a + b)) hnab := by
          have := hseg_add a (-(a + b)) ha hnab
          have heq : a + -(a + b) = -b := by rw [neg_add, ← add_assoc, add_neg_cancel, zero_add]
          simpa [heq] using this
        rw [show openSeg (a + b) = -seg (-(a + b)) hnab from by simp only [openSeg, dif_neg hab],
            hopenSeg_nonneg a ha,
            show openSeg b = -seg (-b) hnb from by simp only [openSeg, dif_neg hb], h1]
        have htmp : ∀ x y : EBox K 1, -y = x + -(x + y) := fun x y => by
          rw [neg_add, ← add_assoc, add_neg_cancel, zero_add]
        exact htmp _ _
  have hopenSeg_add : ∀ a b : K, openSeg (a + b) = openSeg a + openSeg b := by
    intro a b
    by_cases ha : 0 ≤ a
    · exact hopenSeg_add_nonneg a b ha
    · have hna : 0 ≤ -a := neg_nonneg.mpr (le_of_not_ge ha)
      have h1 := hopenSeg_add_nonneg (-a) (-b) hna
      rw [show -a + -b = -(a + b) from (neg_add a b).symm, hopenSeg_neg, hopenSeg_neg,
          hopenSeg_neg] at h1
      have h2 := congrArg Neg.neg h1
      simpa [neg_add, add_comm] using h2
  let Ψ : ℤ × K → EBox K 1 := fun p => p.1 • pt + openSeg p.2
  have hΨ_hom : ∀ p q : ℤ × K, Ψ (p + q) = Ψ p + Ψ q := by
    intro p q
    simp only [Ψ, Prod.fst_add, Prod.snd_add, add_zsmul, hopenSeg_add]
    ac_rfl
  have hleft1 : ∀ x : EBox K 1, Ψ (Φ x) = x := by
    have hcomp : IsPresHom (fun x => Ψ (Φ x)) :=
      ⟨by dsimp only; rw [hΦ_hom.1]; simp [Ψ, openSeg, hseg_zero],
       fun x y => by dsimp only; rw [hΦ_hom.2, hΨ_hom]⟩
    exact congrFun (isPresHom_ext hcomp isPresMap_id (fun b => by
      simp only [Ψ, Φ, presLift_of, one_zsmul, hopenSeg_nonneg (b 0).1 (b 0).2, seg,
        add_sub_cancel, ← box1_eq]))
  have hΦ_openSeg : ∀ t : K, Φ (openSeg t) = (0, t) := by
    intro t
    by_cases ht : 0 ≤ t
    · rw [hopenSeg_nonneg t ht]
      dsimp only [seg]
      rw [sub_eq_add_neg, isPresHom_add hΦ_hom, isPresHom_neg hΦ_hom]
      simp only [Φ, presLift_of, pt, box1, Prod.neg_mk, Prod.mk_add_mk, add_neg_cancel,
        neg_zero, add_zero]
    · have hnt : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
      rw [show openSeg t = -seg (-t) hnt from by simp only [openSeg, dif_neg ht],
          isPresHom_neg hΦ_hom]
      dsimp only [seg]
      rw [sub_eq_add_neg, isPresHom_add hΦ_hom, isPresHom_neg hΦ_hom]
      simp only [Φ, presLift_of, pt, box1, Prod.neg_mk, Prod.mk_add_mk, add_neg_cancel,
        neg_zero, add_zero, neg_neg]
  have hright1 : ∀ p : ℤ × K, Φ (Ψ p) = p := by
    intro p
    rcases p with ⟨z, t⟩
    dsimp only [Ψ]
    rw [isPresHom_add hΦ_hom, isPresHom_zsmul hΦ_hom, hΦ_openSeg]
    simp [Φ, presLift_of, pt, box1, Prod.smul_mk]
  -- Part P1 ~= K
  have hRP : ∀ x y, BoxScissorsRel K 1 x y →
      evalSum (fun b : Box K 1 => (b 0).1) x = evalSum (fun b : Box K 1 => (b 0).1) y := by
    intro x y hr
    cases hr with
    | base hb =>
        cases hb with
        | perm b σ =>
            simp only [evalSum, add_zero, Function.comp_apply]
            rw [Fin.eq_zero (σ 0)]
        | cut b i a c =>
            rw [Fin.eq_zero i]
            simp [evalSum]
    | degen hd =>
        rcases hd with ⟨i, hi⟩
        rw [Fin.eq_zero i] at hi
        simp [evalSum, hi]
  let L : PBox K 1 → K := presLift (fun b : Box K 1 => (b 0).1) hRP
  have hL_hom : IsPresHom L := presLift_isHom _ hRP
  let π1 : EBox K 1 → PBox K 1 :=
    presLift (PresGroup.of : Box K 1 → PBox K 1) (fun _ _ hr => by
      cases hr with
      | perm b σ =>
          simp only [evalSum, add_zero]
          exact Quot.sound (RelClosure.rel (BoxScissorsRel.base (BoxRel.perm b σ)))
      | cut b i a c =>
          simp only [evalSum, add_zero]
          exact Quot.sound (RelClosure.rel (BoxScissorsRel.base (BoxRel.cut b i a c))))
  have hπ1_hom : IsPresMap π1 := presLift_isHom _ _
  have hπ1_pt : π1 pt = 0 := by
    simp only [π1, pt, presLift_of]
    exact Quot.sound (RelClosure.rel (BoxScissorsRel.degen ⟨0, rfl⟩))
  let ΨP : K → PBox K 1 := fun t => π1 (openSeg t)
  have hΨP_hom : ∀ a b : K, ΨP (a + b) = ΨP a + ΨP b := fun a b => by
    dsimp only [ΨP]
    rw [hopenSeg_add, isPresHom_add hπ1_hom]
  have hleftP : ∀ x : PBox K 1, ΨP (L x) = x := by
    have hcomp : IsPresHom (fun x => ΨP (L x)) :=
      ⟨by dsimp only [ΨP]; rw [hL_hom.1, hopenSeg_nonneg 0 le_rfl, hseg_zero, isPresHom_zero hπ1_hom],
       fun x y => by dsimp only; rw [hL_hom.2, hΨP_hom]⟩
    exact congrFun (isPresHom_ext hcomp isPresMap_id (fun b => by
      dsimp only [ΨP]
      rw [show L (PresGroup.of b) = (b 0).1 from presLift_of _ hRP b,
          hopenSeg_nonneg (b 0).1 (b 0).2]
      dsimp only [seg]
      rw [sub_eq_add_neg, isPresHom_add hπ1_hom, isPresHom_neg hπ1_hom, hπ1_pt,
          neg_zero, add_zero, ← box1_eq]
      exact presLift_of _ _ b))
  have hrightP : ∀ t : K, L (ΨP t) = t := by
    intro t
    have hLπ : ∀ y : EBox K 1, L (π1 y) = (Φ y).2 := by
      have hcomp1 := isPresHom_comp hπ1_hom hL_hom
      have hcomp2 : IsPresHom (fun y => (Φ y).2) :=
        ⟨by simp [hΦ_hom.1], fun a b => by simp [hΦ_hom.2]⟩
      exact congrFun (isPresHom_ext hcomp1 hcomp2 (fun b => by
        simp [π1, L, Φ, presLift_of]))
    rw [show ΨP t = π1 (openSeg t) from rfl, hLπ, hΦ_openSeg]
  exact ⟨⟨Φ, hΦ_hom,
          ⟨Function.LeftInverse.injective hleft1, Function.RightInverse.surjective hright1⟩,
          fun b => presLift_of _ hR1 b⟩,
         ⟨L, hL_hom,
          ⟨Function.LeftInverse.injective hleftP, Function.RightInverse.surjective hrightP⟩,
          fun b => presLift_of _ hRP b⟩⟩

/-! ### Section 4: Part 3A — Hadwiger Intrinsic Volumes $V_0, \dots, V_n$ and $n$-Volume -/

private theorem card_filter_comp_perm {n : ℕ} (S : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun i : Fin n => S (σ i) = true)).card =
    (Finset.univ.filter (fun i : Fin n => S i = true)).card := by
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i1 _ i2 _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

private theorem elemSymm_perm {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} (k : ℕ) (b : Box K n) (σ : Equiv.Perm (Fin n)) :
    elemSymm k (b ∘ σ) = elemSymm k b := by
  unfold elemSymm
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  refine Fintype.sum_equiv e _ _ (fun S => ?_)
  have heS : ∀ i : Fin n, e S (σ i) = S i := fun i => by simp [e]
  have hcard : (Finset.univ.filter (fun i : Fin n => S i = true)).card =
      (Finset.univ.filter (fun i : Fin n => e S i = true)).card := by
    rw [← card_filter_comp_perm (e S) σ]
    congr 1; ext i; simp [heS]
  rw [hcard]
  split_ifs
  · refine Fintype.prod_equiv σ _ _ (fun i => ?_)
    simp [heS]
  · rfl

private theorem prod_update_affine {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} (S : Fin n → Bool) (b : Box K n) (i : Fin n) (a c : {x : K // 0 ≤ x}) :
    (∏ j : Fin n, if S j then (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩ j).1 else 1) =
    (∏ j : Fin n, if S j then (Function.update b i a j).1 else 1) +
    (∏ j : Fin n, if S j then (Function.update b i c j).1 else 1) -
    (∏ j : Fin n, if S j then (Function.update b i ⟨0, le_rfl⟩ j).1 else 1) := by
  have hsplit : ∀ (t : {x : K // 0 ≤ x}),
      (∏ j : Fin n, if S j then (Function.update b i t j).1 else 1) =
      (if S i then t.1 else 1) *
        ∏ j ∈ Finset.univ.erase i, if S j then (b j).1 else 1 := by
    intro t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsplit ⟨a.1 + c.1, add_nonneg a.2 c.2⟩, hsplit a, hsplit c, hsplit ⟨0, le_rfl⟩]
  cases hSi : S i with
  | false => simp
  | true => simp [add_mul]

private theorem elemSymm_cut {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} (k : ℕ) (b : Box K n) (i : Fin n) (a c : {x : K // 0 ≤ x}) :
    elemSymm k (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) =
    elemSymm k (Function.update b i a) +
    elemSymm k (Function.update b i c) -
    elemSymm k (Function.update b i ⟨0, le_rfl⟩) := by
  unfold elemSymm
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  split_ifs
  · exact prod_update_affine S b i a c
  · simp

private def countBool (n j k : ℕ) : ℕ :=
  (Finset.univ.filter (fun S : Fin n → Bool =>
    (Finset.univ.filter (fun i : Fin n => S i = true)).card = k ∧
    ∀ i : Fin n, S i = true → i.1 < j)).card

private theorem elemSymm_unitCube_eq_count {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (n j k : ℕ) : elemSymm k (unitCube (K := K) n j) = (countBool n j k : K) := by
  unfold elemSymm countBool
  have hterm : ∀ S : Fin n → Bool,
      (if (Finset.univ.filter (fun i : Fin n => S i = true)).card = k
       then ∏ i : Fin n, if S i then (unitCube (K := K) n j i).1 else 1
       else 0) =
      if (Finset.univ.filter (fun i : Fin n => S i = true)).card = k ∧
         ∀ i : Fin n, S i = true → i.1 < j
      then (1 : K) else 0 := by
    intro S
    by_cases hc : (Finset.univ.filter (fun i : Fin n => S i = true)).card = k
    · by_cases hsupp : ∀ i : Fin n, S i = true → i.1 < j
      · rw [if_pos hc, if_pos ⟨hc, hsupp⟩]
        refine Finset.prod_eq_one (fun i _ => ?_)
        cases hSi : S i with
        | false => rfl
        | true => simp [unitCube, hsupp i hSi]
      · rw [if_pos hc, if_neg (fun h => hsupp h.2)]
        push Not at hsupp
        obtain ⟨i0, hi0S, hi0j⟩ := hsupp
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
        have hnot : ¬ (i0.1 < j) := not_lt.mpr hi0j
        simp [hi0S, unitCube, hnot]
    · rw [if_neg hc, if_neg (fun h => hc h.1)]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem card_filter_snoc {n : ℕ} (T : Fin n → Bool) (b : Bool) :
    (Finset.univ.filter (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => Bool) T b i = true)).card =
    (Finset.univ.filter (fun i : Fin n => T i = true)).card + (if b = true then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    refine Fin.lastCases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) i
  have hnotmem : Fin.last n ∉ Finset.univ.image (Fin.castSucc : Fin n → Fin (n + 1)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k hk => Fin.castSucc_ne_last k hk
  have himg : (Finset.filter (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => Bool) T b i = true)
        (Finset.univ.image Fin.castSucc)).card =
      (Finset.univ.filter (fun i : Fin n => T i = true)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
    congr 1; ext i; simp [Fin.snoc_castSucc]
  rw [huniv, Finset.filter_insert]
  simp only [Fin.snoc_last]
  by_cases hb : b = true
  · rw [if_pos hb, if_pos hb]
    have hnm : Fin.last n ∉ Finset.filter (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => Bool) T b i = true)
        (Finset.univ.image Fin.castSucc) := fun hm => hnotmem (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hnm, himg]
  · rw [if_neg hb, if_neg hb, add_zero, himg]

private theorem countBool_eq_choose :
    ∀ (n j k : ℕ), j ≤ n → countBool n j k = Nat.choose j k
  | 0, j, k, hj => by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      unfold countBool
      cases k with
      | zero =>
          have h1 : (Finset.univ.filter (fun S : Fin 0 → Bool =>
              (Finset.univ.filter (fun i : Fin 0 => S i = true)).card = 0 ∧
              ∀ i : Fin 0, S i = true → i.1 < 0)) = Finset.univ := by
            ext S; simp
          rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
          rfl
      | succ k =>
          have h0 : (Finset.univ.filter (fun S : Fin 0 → Bool =>
              (Finset.univ.filter (fun i : Fin 0 => S i = true)).card = k + 1 ∧
              ∀ i : Fin 0, S i = true → i.1 < 0)) = ∅ := by
            ext S; simp
          rw [h0, Finset.card_empty]
          rfl
  | n + 1, j, k, hj => by
      let P : (Fin (n + 1) → Bool) → Prop := fun S =>
        (Finset.univ.filter (fun i : Fin (n + 1) => S i = true)).card = k ∧
        ∀ i : Fin (n + 1), S i = true → i.1 < j
      have hcard_split : countBool (n + 1) j k =
          (Finset.univ.filter (fun T : Fin n → Bool => P (Fin.snoc T false))).card +
          (Finset.univ.filter (fun T : Fin n → Bool => P (Fin.snoc T true))).card := by
        unfold countBool
        have hdisj : Disjoint
            (Finset.univ.filter (fun S : Fin (n + 1) → Bool => P S ∧ S (Fin.last n) = false))
            (Finset.univ.filter (fun S : Fin (n + 1) → Bool => P S ∧ S (Fin.last n) = true)) := by
          rw [Finset.disjoint_filter]
          intro S _ h1 h2; rw [h1.2] at h2; cases h2.2
        have hunion : Finset.univ.filter P =
            Finset.univ.filter (fun S : Fin (n + 1) → Bool => P S ∧ S (Fin.last n) = false) ∪
            Finset.univ.filter (fun S : Fin (n + 1) → Bool => P S ∧ S (Fin.last n) = true) := by
          ext S
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hlast : S (Fin.last n) <;> simp
        rw [show (Finset.univ.filter fun S : Fin (n + 1) → Bool =>
              (Finset.univ.filter fun i => S i = true).card = k ∧ ∀ i, S i = true → i.1 < j) =
            Finset.univ.filter P from rfl, hunion, Finset.card_union_of_disjoint hdisj]
        congr 1
        · refine Finset.card_bij (fun S _ => Fin.init S) ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            have hsnoc : Fin.snoc (Fin.init S) false = S := by
              rw [← hS.2]; exact Fin.snoc_init_self S
            rw [hsnoc]; exact hS.1
          · intro S1 hS1 S2 hS2 hinit
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS1 hS2
            have h1 := Fin.snoc_init_self S1
            have h2 := Fin.snoc_init_self S2
            rw [← h1, ← h2, hinit, hS1.2, hS2.2]
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
            refine ⟨Fin.snoc T false, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hT, by simp⟩
        · refine Finset.card_bij (fun S _ => Fin.init S) ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            have hsnoc : Fin.snoc (Fin.init S) true = S := by
              rw [← hS.2]; exact Fin.snoc_init_self S
            rw [hsnoc]; exact hS.1
          · intro S1 hS1 S2 hS2 hinit
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS1 hS2
            have h1 := Fin.snoc_init_self S1
            have h2 := Fin.snoc_init_self S2
            rw [← h1, ← h2, hinit, hS1.2, hS2.2]
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
            refine ⟨Fin.snoc T true, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hT, by simp⟩
      have hfalse_eq : (Finset.univ.filter (fun T : Fin n → Bool => P (Fin.snoc T false))).card =
          countBool n (min j n) k := by
        unfold countBool
        congr 1; ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, card_filter_snoc,
          Bool.false_eq_true, ↓reduceIte, add_zero]
        constructor
        · intro ⟨hc, hs⟩
          refine ⟨hc, fun i hi => lt_min ?_ i.2⟩
          have := hs i.castSucc (by simpa [Fin.snoc_castSucc] using hi)
          exact this
        · intro ⟨hc, hs⟩
          refine ⟨hc, fun i hi => ?_⟩
          refine Fin.lastCases ?_ ?_ i hi
          · intro hlast; simp [Fin.snoc_last] at hlast
          · intro i' hi'
            simp only [Fin.snoc_castSucc] at hi'
            exact lt_of_lt_of_le (hs i' hi') (min_le_left j n)
      by_cases hjn : j ≤ n
      · have htrue_zero :
            (Finset.univ.filter (fun T : Fin n → Bool => P (Fin.snoc T true))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro T _ hP
          have hlt := hP.2 (Fin.last n) (by simp)
          simp only [Fin.val_last] at hlt
          omega
        rw [hcard_split, hfalse_eq, htrue_zero, add_zero, Nat.min_eq_left hjn]
        exact countBool_eq_choose n j k hjn
      · have hj_eq : j = n + 1 := by omega
        subst hj_eq
        rw [hcard_split, hfalse_eq, Nat.min_eq_right (Nat.le_succ n),
            countBool_eq_choose n n k le_rfl]
        cases k with
        | zero =>
            have htrue_zero :
                (Finset.univ.filter (fun T : Fin n → Bool => P (Fin.snoc T true))).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro T _ hP
              have hc := hP.1
              rw [card_filter_snoc] at hc
              simp at hc
            rw [htrue_zero, add_zero]
            simp
        | succ k' =>
            have htrue_eq :
                (Finset.univ.filter (fun T : Fin n → Bool => P (Fin.snoc T true))).card =
                countBool n n k' := by
              unfold countBool
              congr 1; ext T
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, card_filter_snoc,
                ↓reduceIte, Nat.add_right_cancel_iff]
              constructor
              · intro ⟨hc, _⟩; exact ⟨hc, fun i _ => i.2⟩
              · intro ⟨hc, _⟩; exact ⟨hc, fun i _ => i.2⟩
            rw [htrue_eq, countBool_eq_choose n n k' le_rfl, Nat.choose_succ_succ, add_comm]

private theorem part3A_hadwiger {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] (n : ℕ) :
    (∀ k : ℕ, ∃ V : EBox K n → K,
      IsPresHom V ∧
      (∀ b : Box K n, V (PresGroup.of b) = elemSymm k b) ∧
      (∀ j : ℕ, j ≤ n → V (PresGroup.of (unitCube n j)) = (Nat.choose j k : K))) ∧
    (∃ Vol : PBox K n → K,
      IsPresHom Vol ∧
      ∀ b : Box K n, Vol (PresGroup.of b) = ∏ i : Fin n, (b i).1) := by
  constructor
  · intro k
    have hR : ∀ x y, BoxRel K n x y →
        evalSum (elemSymm (K := K) k) x = evalSum (elemSymm (K := K) k) y := by
      intro x y hr
      cases hr with
      | perm b σ => simp [evalSum, elemSymm_perm]
      | cut b i a c =>
          simp only [evalSum, add_zero]
          rw [elemSymm_cut, sub_eq_add_neg, add_assoc]
    refine ⟨presLift (elemSymm k) hR, presLift_isHom _ hR, presLift_of _ hR, ?_⟩
    intro j hj
    rw [presLift_of, elemSymm_unitCube_eq_count, countBool_eq_choose n j k hj]
  · have hR : ∀ x y, BoxScissorsRel K n x y →
        evalSum (fun b : Box K n => ∏ i : Fin n, (b i).1) x =
        evalSum (fun b : Box K n => ∏ i : Fin n, (b i).1) y := by
      intro x y hr
      cases hr with
      | base hb =>
          cases hb with
          | perm b σ =>
              simp only [evalSum, add_zero, Function.comp_apply]
              exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
          | cut b i a c =>
              simp only [evalSum, add_zero]
              have hsp := prod_update_affine (fun _ : Fin n => true) b i a c
              simp only [↓reduceIte] at hsp
              rw [hsp, sub_eq_add_neg, add_assoc]
      | degen hd =>
          rcases hd with ⟨i, hi⟩
          simp only [evalSum, add_zero]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi, zero_mul]
    exact ⟨presLift _ hR, presLift_isHom _ hR, presLift_of _ hR⟩

/-! ### Section 5: Part 3B — Inclusion-Exclusion Retraction and Split Exact Sequence -/

private def zeroMask {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {m : ℕ}
    (b : Box K m) (S : Fin m → Bool) : Box K m :=
  fun i => if S i then ⟨0, le_rfl⟩ else b i

private theorem ebox_perm_eq {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {m : ℕ} (b : Box K m) (σ : Equiv.Perm (Fin m)) :
    (PresGroup.of (b ∘ σ) : EBox K m) = PresGroup.of b :=
  Quot.sound (RelClosure.rel (BoxRel.perm b σ))

private theorem ebox_drop_zero_indep {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} (b : Box K (n + 1)) (i j : Fin (n + 1))
    (hi : (b i).1 = 0) (hj : (b j).1 = 0) :
    (PresGroup.of (b ∘ i.succAbove) : EBox K n) = PresGroup.of (b ∘ j.succAbove) := by
  let e1 : {x : Fin (n + 1) // x ≠ i} ≃ Fin n :=
    (Equiv.ofBijective (fun k : Fin n => (⟨i.succAbove k, Fin.succAbove_ne i k⟩ : {x // x ≠ i}))
      ⟨fun a b h => Fin.succAbove_right_injective (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hx
         exact ⟨k, Subtype.ext hk⟩⟩).symm
  let e2 : {x : Fin (n + 1) // x ≠ j} ≃ Fin n :=
    (Equiv.ofBijective (fun k : Fin n => (⟨j.succAbove k, Fin.succAbove_ne j k⟩ : {x // x ≠ j}))
      ⟨fun a b h => Fin.succAbove_right_injective (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hx
         exact ⟨k, Subtype.ext hk⟩⟩).symm
  let sw : {x : Fin (n + 1) // x ≠ i} ≃ {x : Fin (n + 1) // x ≠ j} :=
    { toFun := fun ⟨x, hx⟩ => ⟨Equiv.swap i j x, fun h => hx (by
        have := congrArg (Equiv.swap i j) h
        simpa using this)⟩
      invFun := fun ⟨x, hx⟩ => ⟨Equiv.swap i j x, fun h => hx (by
        have := congrArg (Equiv.swap i j) h
        simpa using this)⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (Equiv.swap_apply_self i j x)
      right_inv := fun ⟨x, _⟩ => Subtype.ext (Equiv.swap_apply_self i j x) }
  let σ : Equiv.Perm (Fin n) := e1.symm.trans (sw.trans e2)
  have hcomp : (b ∘ j.succAbove) ∘ σ = b ∘ i.succAbove := by
    funext k
    have h1 : j.succAbove (σ k) = Equiv.swap i j (i.succAbove k) := by
      have he2 : ∀ y : {x : Fin (n + 1) // x ≠ j}, j.succAbove (e2 y) = y.1 := fun y => by
        have := e2.symm_apply_apply y
        exact congrArg Subtype.val this
      have he1 : (e1.symm k).1 = i.succAbove k := rfl
      simpa [σ, sw, he1] using he2 (sw (e1.symm k))
    simp only [Function.comp_apply, h1]
    by_cases hkj : i.succAbove k = j
    · rw [hkj, Equiv.swap_apply_right]
      exact Subtype.ext (hi.trans hj.symm)
    · have hki : i.succAbove k ≠ i := Fin.succAbove_ne i k
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [← hcomp]
  exact ebox_perm_eq (b ∘ j.succAbove) σ

private theorem embedBox_comp_perm {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} (b : Box K n) (σ : Equiv.Perm (Fin n)) :
    (PresGroup.of (embedBox (b ∘ σ)) : EBox K (n + 1)) = PresGroup.of (embedBox b) := by
  let τ : Equiv.Perm (Fin (n + 1)) :=
    { toFun := Fin.lastCases (Fin.last n) (fun i => (σ i).castSucc)
      invFun := Fin.lastCases (Fin.last n) (fun i => (σ.symm i).castSucc)
      left_inv := Fin.lastCases (by simp) (fun i => by simp)
      right_inv := Fin.lastCases (by simp) (fun i => by simp) }
  have hcomp : embedBox b ∘ τ = embedBox (b ∘ σ) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [τ, embedBox]
    · intro k; simp [τ, embedBox]
  rw [← hcomp]
  exact ebox_perm_eq (embedBox b) τ

private theorem embedBox_update {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} (b : Box K n) (i : Fin n) (t : {x : K // 0 ≤ x}) :
    embedBox (Function.update b i t) = Function.update (embedBox b) i.castSucc t := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [embedBox, Fin.ne_of_gt (Fin.castSucc_lt_last i)]
  · intro k
    by_cases h : k = i
    · subst h; simp [embedBox]
    · have hc : k.castSucc ≠ i.castSucc := fun hc => h (Fin.castSucc_inj.mp hc)
      simp [embedBox, h, hc]

private noncomputable def dropZeroBox {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}
    (b : Box K (n + 1)) (S : Fin (n + 1) → Bool) (h : ∃ i, S i = true) : Box K n :=
  zeroMask b S ∘ (Classical.choose h).succAbove

private theorem dropZeroBox_eq_any {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}
    (b : Box K (n + 1)) (S : Fin (n + 1) → Bool) (h : ∃ i, S i = true)
    (j : Fin (n + 1)) (hj : S j = true) :
    (PresGroup.of (dropZeroBox b S h) : EBox K n) = PresGroup.of (zeroMask b S ∘ j.succAbove) :=
  ebox_drop_zero_indep (zeroMask b S) (Classical.choose h) j
    (by simp [zeroMask, Classical.choose_spec h]) (by simp [zeroMask, hj])

private def maskSign {m : ℕ} (S : Fin m → Bool) : ℤ :=
  if (Finset.univ.filter (fun i : Fin m => S i = true)).card % 2 = 1 then 1 else -1

private theorem maskSign_perm {m : ℕ} (S : Fin m → Bool) (σ : Equiv.Perm (Fin m)) :
    maskSign (S ∘ σ) = maskSign S := by
  simp only [maskSign, Function.comp_apply, card_filter_comp_perm]

private noncomputable def retractGen {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}
    (b : Box K (n + 1)) : EBox K n :=
  ∑ S : Fin (n + 1) → Bool,
    if h : ∃ i, S i = true then maskSign S • PresGroup.of (dropZeroBox b S h) else 0

private theorem retractGen_perm {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}
    (b : Box K (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) :
    retractGen (b ∘ σ) = retractGen b := by
  unfold retractGen
  let e : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  refine Fintype.sum_equiv e _ _ (fun S => ?_)
  have heS : ∀ i, e S (σ i) = S i := fun i => by simp [e]
  have heS_comp : e S ∘ σ = S := funext heS
  by_cases hS : ∃ i, S i = true
  · have he : ∃ j, e S j = true := by
      rcases hS with ⟨i, hi⟩
      exact ⟨σ i, by rw [heS, hi]⟩
    rw [dif_pos hS, dif_pos he]
    have hsign : maskSign S = maskSign (e S) :=
      (congrArg maskSign heS_comp.symm).trans (maskSign_perm (e S) σ)
    rw [hsign]
    congr 1
    let i0 := Classical.choose hS
    have hi0 : S i0 = true := Classical.choose_spec hS
    have hji0 : e S (σ i0) = true := by rw [heS, hi0]
    rw [dropZeroBox_eq_any b (e S) he (σ i0) hji0]
    -- Show zeroMask (b ∘ σ) S ∘ i0.succAbove is a permutation of zeroMask b (e S) ∘ (σ i0).succAbove
    let e1 : {x : Fin (n + 1) // x ≠ i0} ≃ Fin n :=
      (Equiv.ofBijective (fun k : Fin n => (⟨i0.succAbove k, Fin.succAbove_ne i0 k⟩ : {x // x ≠ i0}))
        ⟨fun a b h => Fin.succAbove_right_injective (congrArg Subtype.val h),
         fun ⟨x, hx⟩ => by
           obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hx
           exact ⟨k, Subtype.ext hk⟩⟩).symm
    let e2 : {x : Fin (n + 1) // x ≠ σ i0} ≃ Fin n :=
      (Equiv.ofBijective (fun k : Fin n => (⟨(σ i0).succAbove k, Fin.succAbove_ne (σ i0) k⟩ : {x // x ≠ σ i0}))
        ⟨fun a b h => Fin.succAbove_right_injective (congrArg Subtype.val h),
         fun ⟨x, hx⟩ => by
           obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hx
           exact ⟨k, Subtype.ext hk⟩⟩).symm
    let eσ : {x : Fin (n + 1) // x ≠ i0} ≃ {x : Fin (n + 1) // x ≠ σ i0} :=
      { toFun := fun ⟨x, hx⟩ => ⟨σ x, fun h => hx (σ.injective h)⟩
        invFun := fun ⟨x, hx⟩ => ⟨σ.symm x, fun h => hx (by rw [← h, σ.apply_symm_apply])⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
        right_inv := fun ⟨x, _⟩ => Subtype.ext (σ.apply_symm_apply x) }
    let τ : Equiv.Perm (Fin n) := e1.symm.trans (eσ.trans e2)
    have hcomp : (zeroMask b (e S) ∘ (σ i0).succAbove) ∘ τ =
        dropZeroBox (b ∘ σ) S hS := by
      funext k
      have h1 : (σ i0).succAbove (τ k) = σ (i0.succAbove k) := by
        have he2 : ∀ y : {x : Fin (n + 1) // x ≠ σ i0}, (σ i0).succAbove (e2 y) = y.1 := fun y =>
          congrArg Subtype.val (e2.symm_apply_apply y)
        exact he2 (eσ (e1.symm k))
      simp only [Function.comp_apply, h1, dropZeroBox, zeroMask, heS, i0]
    rw [← hcomp]
    exact ebox_perm_eq _ τ
  · have hne : ¬ ∃ j, e S j = true := by
      intro ⟨j, hj⟩
      exact hS ⟨σ.symm j, by rw [← heS, σ.apply_symm_apply, hj]⟩
    rw [dif_neg hS, dif_neg hne]

private theorem retractGen_cut {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}
    (b : Box K (n + 1)) (i : Fin (n + 1)) (a c : {x : K // 0 ≤ x}) :
    retractGen (Function.update b i ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) =
    retractGen (Function.update b i a) +
    retractGen (Function.update b i c) -
    retractGen (Function.update b i ⟨0, le_rfl⟩) := by
  unfold retractGen
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  by_cases hS : ∃ j, S j = true
  · simp only [dif_pos hS]
    by_cases hSi : S i = true
    · have hconst : ∀ t : {x : K // 0 ≤ x},
          dropZeroBox (Function.update b i t) S hS = dropZeroBox b S hS := by
        intro t; funext k
        simp only [dropZeroBox, Function.comp_apply, zeroMask]
        by_cases hki : (Classical.choose hS).succAbove k = i
        · rw [hki, hSi]; rfl
        · rw [Function.update_of_ne hki]
      rw [hconst, hconst, hconst, hconst]
      exact (add_sub_cancel_right _ _).symm
    · have hne : i ≠ Classical.choose hS := fun heq => by
        subst heq; exact hSi (Classical.choose_spec hS)
      obtain ⟨k0, hk0⟩ := Fin.exists_succAbove_eq hne
      have hupd : ∀ t : {x : K // 0 ≤ x},
          dropZeroBox (Function.update b i t) S hS =
          Function.update (dropZeroBox b S hS) k0 t := by
        intro t; funext k
        by_cases hk : k = k0
        · subst hk
          simp only [dropZeroBox, Function.comp_apply, zeroMask, hk0, if_neg hSi,
            Function.update_self]
        · have hne' : (Classical.choose hS).succAbove k ≠ i := by
            rw [← hk0]; intro h; exact hk (Fin.succAbove_right_injective h)
          simp [dropZeroBox, zeroMask, hk, hne']
      rw [hupd, hupd, hupd, hupd]
      have hcut : (PresGroup.of (Function.update (dropZeroBox b S hS) k0
            ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) : EBox K n) =
          PresGroup.of (Function.update (dropZeroBox b S hS) k0 a) +
          PresGroup.of (Function.update (dropZeroBox b S hS) k0 c) -
          PresGroup.of (Function.update (dropZeroBox b S hS) k0 ⟨0, le_rfl⟩) := by
        have hq : (PresGroup.of (Function.update (dropZeroBox b S hS) k0
              ⟨a.1 + c.1, add_nonneg a.2 c.2⟩) : EBox K n) =
            PresGroup.of (Function.update (dropZeroBox b S hS) k0 a) +
            (PresGroup.of (Function.update (dropZeroBox b S hS) k0 c) +
             -PresGroup.of (Function.update (dropZeroBox b S hS) k0 ⟨0, le_rfl⟩)) :=
          Quot.sound (RelClosure.rel (BoxRel.cut (dropZeroBox b S hS) k0 a c))
        rw [hq, ← add_assoc, ← sub_eq_add_neg]
      rw [hcut, sub_eq_add_neg, zsmul_add, zsmul_add, zsmul_neg, ← sub_eq_add_neg]
  · simp [dif_neg hS]

private theorem retractGen_embedBox {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}
    (b : Box K n) : retractGen (embedBox b) = PresGroup.of b := by
  unfold retractGen
  let f : (Fin (n + 1) → Bool) → EBox K n := fun S =>
    if h : ∃ i, S i = true then maskSign S • PresGroup.of (dropZeroBox (embedBox b) S h) else 0
  change ∑ S : Fin (n + 1) → Bool, f S = PresGroup.of b
  -- Split sum by S (Fin.last n) = false vs true via Fin.snoc equivalence
  let e : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun S => (Fin.init S, S (Fin.last n))
      left_inv := fun ⟨T, c⟩ => Prod.ext (by simp) (by simp)
      right_inv := fun S => Fin.snoc_init_self S }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hpair : ∀ T : Fin n → Bool,
      (∑ c : Bool, f (Fin.snoc T c)) = if (∀ i : Fin n, T i = false) then PresGroup.of b else 0 := by
    intro T
    rw [Fintype.sum_bool]
    by_cases hT : ∀ i : Fin n, T i = false
    · have hf_false : f (Fin.snoc T false) = 0 := by
        have hnone : ¬ ∃ i : Fin (n + 1), Fin.snoc (α := fun _ => Bool) T false i = true := by
          intro ⟨i, hi⟩
          refine Fin.lastCases ?_ ?_ i hi
          · intro h; simp [Fin.snoc_last] at h
          · intro k hk; simp [Fin.snoc_castSucc, hT k] at hk
        simp [f, dif_neg hnone]
      have htrue_ex : ∃ i : Fin (n + 1), Fin.snoc (α := fun _ => Bool) T true i = true :=
        ⟨Fin.last n, by simp⟩
      have hcard1 : (Finset.univ.filter (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => Bool) T true i = true)).card = 1 := by
        rw [card_filter_snoc]
        have h0 : (Finset.univ.filter (fun i : Fin n => T i = true)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; simp [hT i]
        simp [h0]
      have hsign1 : maskSign (Fin.snoc T true) = 1 := by simp [maskSign, hcard1]
      have hdrop : (PresGroup.of (dropZeroBox (embedBox b) (Fin.snoc (α := fun _ => Bool) T true) htrue_ex) : EBox K n) =
          PresGroup.of b := by
        rw [dropZeroBox_eq_any (embedBox b) (Fin.snoc (α := fun _ => Bool) T true) htrue_ex (Fin.last n) (by simp)]
        congr 1; funext k
        simp [zeroMask, Fin.succAbove_last, Fin.snoc_castSucc, hT k, embedBox]
      rw [if_pos hT, hf_false, add_zero]
      simp only [f, dif_pos htrue_ex, hsign1, one_zsmul, hdrop]
    · push Not at hT
      obtain ⟨i0, hi0⟩ := hT
      have hi0t : T i0 = true := by cases h : T i0 with | true => rfl | false => exact False.elim (hi0 h)
      have hExF : ∃ i : Fin (n + 1), Fin.snoc (α := fun _ => Bool) T false i = true :=
        ⟨i0.castSucc, by simp [Fin.snoc_castSucc, hi0t]⟩
      have hExT : ∃ i : Fin (n + 1), Fin.snoc (α := fun _ => Bool) T true i = true :=
        ⟨i0.castSucc, by simp [Fin.snoc_castSucc, hi0t]⟩
      have hzm : zeroMask (embedBox b) (Fin.snoc T true) =
          zeroMask (embedBox b) (Fin.snoc T false) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [zeroMask, embedBox, Fin.snoc_last]
        · intro k; simp [zeroMask, Fin.snoc_castSucc]
      have hdrop_eq : (PresGroup.of (dropZeroBox (embedBox b) (Fin.snoc T true) hExT) : EBox K n) =
          PresGroup.of (dropZeroBox (embedBox b) (Fin.snoc T false) hExF) := by
        rw [dropZeroBox_eq_any _ _ hExT i0.castSucc (by simp [Fin.snoc_castSucc, hi0t]),
            dropZeroBox_eq_any _ _ hExF i0.castSucc (by simp [Fin.snoc_castSucc, hi0t]), hzm]
      have hsign_neg : maskSign (Fin.snoc (α := fun _ => Bool) T true) =
          -maskSign (Fin.snoc (α := fun _ => Bool) T false) := by
        unfold maskSign
        rw [card_filter_snoc, card_filter_snoc]
        simp only [↓reduceIte, Bool.false_eq_true, add_zero]
        set c := (Finset.univ.filter (fun i : Fin n => T i = true)).card
        have hmod : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one c
        rcases hmod with h0 | h1
        · have h1' : (c + 1) % 2 = 1 := by omega
          simp [h0, h1']
        · have h0' : (c + 1) % 2 = 0 := by omega
          simp [h0', h1]
      have hnotAll : ¬ (∀ i : Fin n, T i = false) := fun h => hi0 (h i0)
      rw [if_neg hnotAll]
      simp only [f, dif_pos hExT, dif_pos hExF, hdrop_eq, hsign_neg, neg_zsmul, neg_add_cancel]
  simp_rw [show ∀ T : Fin n → Bool, (∑ c : Bool, f (e (T, c))) =
      if (∀ i : Fin n, T i = false) then PresGroup.of b else 0 from hpair]
  have huniq : Finset.univ.filter (fun T : Fin n → Bool => ∀ i : Fin n, T i = false) =
      {fun _ => false} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => funext h, fun h i => by rw [h]⟩
  rw [← Finset.sum_filter, huniq, Finset.sum_singleton]

private theorem part3B_split_exact {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (n : ℕ) :
    ∃ (ι : EBox K n → EBox K (n + 1))
      (r : EBox K (n + 1) → EBox K n)
      (π : EBox K (n + 1) → PBox K (n + 1))
      (σ : PBox K (n + 1) → EBox K (n + 1)),
      IsPresMap ι ∧ IsPresMap r ∧ IsPresMap π ∧ IsPresMap σ ∧
      (∀ b : Box K n, ι (PresGroup.of b) = PresGroup.of (embedBox b)) ∧
      (∀ b : Box K (n + 1), π (PresGroup.of b) = PresGroup.of b) ∧
      (∀ x : EBox K n, r (ι x) = x) ∧
      (∀ z : PBox K (n + 1), π (σ z) = z) ∧
      (∀ y : EBox K (n + 1), PresGroup.add (ι (r y)) (σ (π y)) = y) ∧
      (∀ y : EBox K (n + 1), π y = PresGroup.zero ↔ ∃ x : EBox K n, ι x = y) := by
  -- 1. Embedding ι
  have hRι : ∀ x y, BoxRel K n x y →
      evalSum (fun b : Box K n => (PresGroup.of (embedBox b) : EBox K (n + 1))) x =
      evalSum (fun b : Box K n => (PresGroup.of (embedBox b) : EBox K (n + 1))) y := by
    intro x y hr
    cases hr with
    | perm b σ =>
        simp only [evalSum, add_zero]
        exact embedBox_comp_perm b σ
    | cut b i a c =>
        simp only [evalSum, add_zero, embedBox_update]
        exact Quot.sound (RelClosure.rel (BoxRel.cut (embedBox b) i.castSucc a c))
  let ι : EBox K n → EBox K (n + 1) := presLift _ hRι
  have hι_hom : IsPresMap ι := presLift_isHom _ hRι
  -- 2. Retraction r
  have hRr : ∀ x y, BoxRel K (n + 1) x y →
      evalSum (retractGen (K := K) (n := n)) x =
      evalSum (retractGen (K := K) (n := n)) y := by
    intro x y hr
    cases hr with
    | perm b σ => simp only [evalSum, add_zero]; exact retractGen_perm b σ
    | cut b i a c =>
        simp only [evalSum, add_zero]
        rw [retractGen_cut, sub_eq_add_neg, add_assoc]
  let r : EBox K (n + 1) → EBox K n := presLift retractGen hRr
  have hr_hom : IsPresMap r := presLift_isHom _ hRr
  have hrι : ∀ x : EBox K n, r (ι x) = x :=
    congrFun (isPresHom_ext (isPresMap_comp hι_hom hr_hom) isPresMap_id (fun b => by
      simp only [ι, r, presLift_of, retractGen_embedBox]))
  -- 3. Projection π
  have hRπ : ∀ x y, BoxRel K (n + 1) x y →
      evalSum (PresGroup.of : Box K (n + 1) → PBox K (n + 1)) x =
      evalSum (PresGroup.of : Box K (n + 1) → PBox K (n + 1)) y := by
    intro x y hr
    cases hr with
    | perm b σ =>
        simp only [evalSum, add_zero]
        exact Quot.sound (RelClosure.rel (BoxScissorsRel.base (BoxRel.perm b σ)))
    | cut b i a c =>
        simp only [evalSum, add_zero]
        exact Quot.sound (RelClosure.rel (BoxScissorsRel.base (BoxRel.cut b i a c)))
  let π : EBox K (n + 1) → PBox K (n + 1) := presLift _ hRπ
  have hπ_hom : IsPresMap π := presLift_isHom _ hRπ
  have hπι : ∀ x : EBox K n, π (ι x) = 0 := by
    have hzero : IsPresHom (fun _ : EBox K n => (0 : PBox K (n + 1))) :=
      ⟨rfl, fun _ _ => (add_zero 0).symm⟩
    exact congrFun (isPresHom_ext (isPresMap_comp hι_hom hπ_hom) hzero (fun b => by
      simp only [ι, π, presLift_of]
      exact Quot.sound (RelClosure.rel (BoxScissorsRel.degen ⟨Fin.last n, by simp [embedBox]⟩))))
  -- 4. Splitting section σ induced by y ↦ y - ι (r y)
  let diffMap : EBox K (n + 1) → EBox K (n + 1) := fun y => y - ι (r y)
  have hdiff_hom : IsPresHom diffMap := by
    refine ⟨by simp [diffMap, hr_hom.1, hι_hom.1], fun a b => ?_⟩
    change (a + b) - ι (r (PresGroup.add a b)) = (a - ι (r a)) + (b - ι (r b))
    rw [hr_hom.2, hι_hom.2]
    change (a + b) - (ι (r a) + ι (r b)) = (a - ι (r a)) + (b - ι (r b))
    simp only [sub_eq_add_neg, neg_add]
    ac_rfl
  have hdiff_degen : ∀ b : Box K (n + 1), b.IsDegenerate → diffMap (PresGroup.of b) = 0 := by
    intro b ⟨i, hi⟩
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
    let b' : Box K n := fun k => (b ∘ τ) k.castSucc
    have hemb : embedBox b' = b ∘ τ := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [embedBox, Fin.snoc_last, Function.comp_apply, τ, Equiv.swap_apply_right]
        exact Subtype.ext hi.symm
      · intro k; simp [embedBox, b']
    have hof : (PresGroup.of b : EBox K (n + 1)) = ι (PresGroup.of b') := by
      rw [show ι (PresGroup.of b') = PresGroup.of (embedBox b') from presLift_of _ hRι b',
          hemb, ebox_perm_eq]
    simp only [diffMap, hof, hrι, sub_self]
  have hRσ : ∀ x y, BoxScissorsRel K (n + 1) x y →
      evalSum (fun b => diffMap (PresGroup.of b)) x =
      evalSum (fun b => diffMap (PresGroup.of b)) y := by
    intro x y hr
    cases hr with
    | base hb =>
        have hq : (presMk x : EBox K (n + 1)) = presMk y := Quot.sound (RelClosure.rel hb)
        have hev : ∀ l : FormalSum (Box K (n + 1)),
            evalSum (fun b => diffMap (PresGroup.of b)) l =
            diffMap (presMk l) := by
          intro l
          induction l with
          | nil => exact hdiff_hom.1.symm
          | cons p t ih =>
              rcases p with ⟨s, a⟩
              have hsp : (presMk ((s, a) :: t) : EBox K (n + 1)) =
                  PresGroup.add (presMk [(s, a)]) (presMk t) := rfl
              rw [hsp, hdiff_hom.2, ← ih]
              cases s with
              | true => rfl
              | false =>
                  change -diffMap (PresGroup.of a) + _ = diffMap (-(PresGroup.of a)) + _
                  rw [isPresHom_neg hdiff_hom]
        rw [hev x, hev y, hq]
    | degen hd =>
        simp only [evalSum, add_zero, hdiff_degen _ hd]
  let σ : PBox K (n + 1) → EBox K (n + 1) := presLift _ hRσ
  have hσ_hom : IsPresMap σ := presLift_isHom _ hRσ
  have hσπ : ∀ y : EBox K (n + 1), σ (π y) = diffMap y :=
    congrFun (isPresHom_ext (isPresMap_comp hπ_hom hσ_hom) hdiff_hom (fun b => by
      simp [π, σ, presLift_of]))
  have hπσ : ∀ z : PBox K (n + 1), π (σ z) = z :=
    congrFun (isPresHom_ext (isPresMap_comp hσ_hom hπ_hom) isPresMap_id (fun b => by
      rw [show σ (PresGroup.of b) = diffMap (PresGroup.of b) from presLift_of _ hRσ b]
      change π (PresGroup.of b + -(ι (r (PresGroup.of b)))) = PresGroup.of b
      rw [isPresHom_add hπ_hom, isPresHom_neg hπ_hom, hπι, neg_zero, add_zero]
      exact presLift_of _ hRπ b))
  have hdecomp : ∀ y : EBox K (n + 1), PresGroup.add (ι (r y)) (σ (π y)) = y := by
    intro y
    change ι (r y) + σ (π y) = y
    rw [hσπ, show diffMap y = y - ι (r y) from rfl, add_sub_cancel]
  have hexact : ∀ y : EBox K (n + 1), π y = PresGroup.zero ↔ ∃ x : EBox K n, ι x = y := by
    intro y
    constructor
    · intro h0
      refine ⟨r y, ?_⟩
      have h1 := hdecomp y
      rw [h0, hσ_hom.1] at h1
      simpa [pres_add_zero] using h1
    · intro ⟨x, hx⟩
      rw [← hx]
      exact hπι x
  exact ⟨ι, r, π, σ, hι_hom, hr_hom, hπ_hom, hσ_hom,
    presLift_of _ hRι, presLift_of _ hRπ, hrι, hπσ, hdecomp, hexact⟩

end OMA.P_mo_145454

open OMA.S_mo_145454 in
theorem OMA.solution : type_of% @OMA.S_mo_145454.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P A _ S φ hφ
    exact OMA.P_mo_145454.part1A_universal S φ hφ
  · intro P A _ S Lower
    exact OMA.P_mo_145454.part1B_cokernel S Lower
  · intro K _ _ _
    exact OMA.P_mo_145454.part2A_E0
  · intro K _ _ _
    exact OMA.P_mo_145454.part2B_E1_P1
  · intro K _ _ _ n
    exact OMA.P_mo_145454.part3A_hadwiger n
  · intro K _ _ _ n
    exact OMA.P_mo_145454.part3B_split_exact n
