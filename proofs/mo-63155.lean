import OMAStatements.S_mo_63155
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

open OMA.S_mo_63155

namespace OMA.P_mo_63155

lemma rel_preserve (M N : RelCat) (S : ∀ {X Y}, M.Hom X Y → Prop)
    (q : RelFunctor M N)
    (hS : ∀ {X Y} (s : M.Hom X Y), S s → N.IsWeq (q.map s))
    {X Y} (f : M.Hom X Y) (h : TwoOfThreeClosure M S f) :
    N.IsWeq (q.map f) := by
  induction h with
  | of_weq h => exact q.map_weq _ h
  | of_S h => exact hS _ h
  | comp _ _ ihf ihg =>
    rw [q.map_comp]
    exact N.weq_comp ihf ihg
  | of_comp_left _ _ ihg ihgf =>
    rw [q.map_comp] at ihgf
    exact N.weq_of_comp_left ihg ihgf
  | of_comp_right _ _ ihf ihgf =>
    rw [q.map_comp] at ihgf
    exact N.weq_of_comp_right ihf ihgf

lemma rel_injective (M N : RelCat) (S : ∀ {X Y}, M.Hom X Y → Prop)
    (F G : RelFunctor (relLoc M S) N)
    (h : RelFunctor.comp F (relLocFunctor M S) =
      RelFunctor.comp G (relLocFunctor M S)) : F = G := by
  cases F with
  | mk fo fm fi fc fw =>
    cases G with
    | mk go gm gi gc gw =>
      have ho : fo = go := congrArg RelFunctor.obj h
      subst go
      simp only [RelFunctor.comp, relLocFunctor] at h
      have hh := RelFunctor.mk.inj h
      have hm : @fm = @gm := eq_of_heq hh.2
      cases hm
      rfl

lemma pos_preserve (P Q : PosetCat) (S : P.Obj → P.Obj → Prop)
    (q : PosetFun P Q) (hS : ∀ x y, P.le x y → S x y → q.toFun x = q.toFun y)
    {x y} (h : PreorderClosure P S x y) : Q.le (q.toFun x) (q.toFun y) := by
  induction h with
  | of_le h => exact q.mono h
  | of_inv h hs =>
    rw [hS _ _ h hs]
    exact Q.le_refl _
  | trans _ _ ih1 ih2 => exact Q.le_trans ih1 ih2

lemma pos_eq (P : PosetCat) (S : P.Obj → P.Obj → Prop) (x y : P.Obj)
    (h : P.le x y) (hs : S x y) :
    (posetLocFun P S).toFun x = (posetLocFun P S).toFun y :=
  Quot.sound ⟨PreorderClosure.of_le h, PreorderClosure.of_inv h hs⟩

lemma bad_all (x y : Fin 3) : PreorderClosure fin3Poset sBad x y := by
  have hx : fin3Poset.le x (2 : Fin 3) := by
    change x.val ≤ 2
    omega
  have hy : fin3Poset.le (0 : Fin 3) y := by
    change 0 ≤ y.val
    omega
  have h20 : PreorderClosure fin3Poset sBad (2 : Fin 3) (0 : Fin 3) :=
    PreorderClosure.of_inv (by change 0 ≤ 2; decide) (by unfold sBad; decide)
  exact .trans (.of_le hx) (.trans h20 (.of_le hy))

lemma good_invariant {x y : Fin 3} (h : PreorderClosure fin3Poset sGood x y) :
    x.val = 2 → y.val = 2 := by
  let Q : PosetCat :=
    { Obj := Nat
      le := Nat.le
      le_refl := Nat.le_refl
      le_trans := Nat.le_trans
      le_antisymm := Nat.le_antisymm }
  let q : PosetFun fin3Poset Q :=
    { toFun := fun z => z.val / 2
      mono := by
        intro a b h
        change a.val ≤ b.val at h
        change a.val / 2 ≤ b.val / 2
        omega }
  have hS : ∀ a b, fin3Poset.le a b → sGood a b → q.toFun a = q.toFun b := by
    intro a b _ hab
    change a.val = 0 ∧ b.val = 1 at hab
    change a.val / 2 = b.val / 2
    omega
  have hh := pos_preserve fin3Poset Q sGood q hS h
  change x.val / 2 ≤ y.val / 2 at hh
  omega

end OMA.P_mo_63155

open OMA.P_mo_63155

theorem OMA.solution : type_of% @OMA.S_mo_63155.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M S
    refine ⟨fun s hs => TwoOfThreeClosure.of_S hs, ?_⟩
    intro N q hS
    let F : RelFunctor (relLoc M S) N :=
      { obj := q.obj
        map := q.map
        map_id := q.map_id
        map_comp := q.map_comp
        map_weq := fun f h => rel_preserve M N S q hS f h }
    refine ⟨F, ?_, ?_⟩
    · cases q
      rfl
    · intro G h
      apply rel_injective M N S
      exact h.trans (by cases q; rfl)
  · intro P S
    refine ⟨pos_eq P S, ?_⟩
    intro Q q hS
    let F : PosetFun (posetLoc P S) Q :=
      { toFun := Quot.lift q.toFun (fun x y h =>
          Q.le_antisymm (pos_preserve P Q S q hS h.1) (pos_preserve P Q S q hS h.2))
        mono := by
          intro a b hab
          induction a using Quot.ind with
          | _ x =>
            induction b using Quot.ind with
            | _ y =>
              exact pos_preserve P Q S q hS hab }
    refine ⟨F, fun _ => rfl, ?_⟩
    intro G h a
    induction a using Quot.ind with
    | _ x => exact h x
  · refine ⟨?_, ?_, ?_⟩
    · simp only [PosetIs2of3, fin3Poset, wBad, sBad]
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_succ, Fin.exists_fin_zero]
      norm_num [Fin.ext_iff, Fin.val_succ, Fin.val_zero]
    · simp only [HasPosetTrivCofibFibFact, PosetRLP, PosetLLP, fin3Poset, wBad, sBad]
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_succ, Fin.exists_fin_zero]
      norm_num [Fin.ext_iff, Fin.val_succ, Fin.val_zero]
    · intro a b
      induction a using Quot.ind with
      | _ x =>
        induction b using Quot.ind with
        | _ y => exact Quot.sound ⟨bad_all x y, bad_all y x⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [PosetIs2of3, fin3Poset, wGood, sGood]
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_succ, Fin.exists_fin_zero]
      norm_num [Fin.ext_iff, Fin.val_succ, Fin.val_zero]
    · simp only [HasPosetTrivCofibFibFact, PosetRLP, PosetLLP, fin3Poset, wGood, sGood]
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_succ, Fin.exists_fin_zero]
      norm_num [Fin.ext_iff, Fin.val_succ, Fin.val_zero]
    · exact pos_eq fin3Poset sGood _ _ (by change 0 ≤ 1; decide) (by unfold sGood; decide)
    · intro h
      have h20 : (posetLoc fin3Poset sGood).le
          ((posetLocFun fin3Poset sGood).toFun ⟨2, by decide⟩)
          ((posetLocFun fin3Poset sGood).toFun ⟨0, by decide⟩) := by
        rw [h]
        exact (posetLoc fin3Poset sGood).le_refl _
      have hc : PreorderClosure fin3Poset sGood (2 : Fin 3) (0 : Fin 3) := h20
      have hf := good_invariant hc (by decide)
      exact (by decide : (0 : Fin 3).val ≠ 2) hf
