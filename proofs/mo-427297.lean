import OMAStatements.S_mo_427297
import Mathlib

open OMA.S_mo_427297

namespace OMA.P_mo_427297

theorem hom_ext {P Q : Poly} {f g : PolyHom P Q} (h : f.onPos = g.onPos)
    (k : HEq f.onDir g.onDir) : f = g := by
  cases f
  cases g
  cases h
  cases k
  rfl

theorem unit_hom {A : Type} {P : Poly} (f g : PolyHom (lin A) P)
    (h : f.onPos = g.onPos) : f = g := by
  cases f with
  | mk fp fd =>
    cases g with
    | mk gp gd =>
      dsimp at h
      subst gp
      congr
      funext i d
      exact @Subsingleton.elim PUnit inferInstance _ _

theorem empty_hom {P : Poly} {A : Type} (f g : PolyHom P (constPoly A))
    (h : f.onPos = g.onPos) : f = g := by
  cases f with
  | mk fp fd =>
    cases g with
    | mk gp gd =>
      dsimp at h
      subst gp
      congr
      funext i d
      exact PEmpty.elim d

theorem left_dir {P Q : Poly} (e : P.Pos ≃ Q.Pos)
    (d : ∀ i, Q.Dir (e i) ≃ P.Dir i) (i j : P.Pos)
    (h : j = i) (k : e j = e i) :
    HEq (fun x : P.Dir j => d i (k ▸ (d j).symm x)) (fun x : P.Dir i => x) := by
  subst j
  apply heq_of_eq
  funext x
  exact (d i).apply_symm_apply x

theorem right_dir {P Q : Poly} (e : P.Pos ≃ Q.Pos)
    (d : ∀ i, Q.Dir (e i) ≃ P.Dir i) (j : P.Pos) (q : Q.Pos)
    (h : e j = q) :
    HEq (fun x : Q.Dir (e j) => h ▸ (d j).symm (d j x)) (fun x : Q.Dir q => x) := by
  subst q
  apply heq_of_eq
  funext x
  exact (d j).symm_apply_apply x

noncomputable def mkIso {P Q : Poly} (e : P.Pos ≃ Q.Pos)
    (d : ∀ i, Q.Dir (e i) ≃ P.Dir i) : PolyIso P Q where
  toHom := ⟨e, fun i => d i⟩
  invHom := ⟨e.symm, fun j x => (e.apply_symm_apply j) ▸ (d (e.symm j)).symm x⟩
  inv_to := by
    apply hom_ext
    · funext i
      exact e.symm_apply_apply i
    · simp only [polyComp, polyId]
      apply Function.hfunext
      · rfl
      · intro i j hij
        obtain rfl := eq_of_heq hij
        exact left_dir e d i (e.symm (e i)) (e.symm_apply_apply i) (e.apply_symm_apply (e i))
  to_inv := by
    apply hom_ext
    · funext i
      exact e.apply_symm_apply i
    · simp only [polyComp, polyId]
      apply Function.hfunext
      · rfl
      · intro i j hij
        obtain rfl := eq_of_heq hij
        exact right_dir e d (e.symm i) i (e.apply_symm_apply i)

theorem ev0_inj (P : Poly) : Function.Injective (ev0ToEv1 P) := by
  rintro ⟨i,f⟩ ⟨j,g⟩ h
  change i = j at h
  subst j
  congr
  funext d
  exact PEmpty.elim (f d)

theorem ev0_bij (P : Poly) :
    Function.Bijective (ev0ToEv1 P) ↔ ∀ i : P.Pos, IsEmpty (P.Dir i) := by
  constructor
  · intro h i
    obtain ⟨⟨j,f⟩, hj⟩ := h.2 i
    change j = i at hj
    subst j
    exact ⟨fun d => PEmpty.elim (f d)⟩
  · intro h
    exact ⟨ev0_inj P, fun i => ⟨⟨i, fun d => (h i).elim d⟩, rfl⟩⟩

theorem constant_of_iso {P : Poly} {A : Type} (f : PolyIso (constPoly A) P) :
    ∀ i : P.Pos, IsEmpty (P.Dir i) := by
  intro i
  have h : f.toHom.onPos (f.invHom.onPos i) = i :=
    congrArg (fun g : PolyHom P P => g.onPos i) f.to_inv
  exact ⟨fun x => PEmpty.elim (f.toHom.onDir (f.invHom.onPos i) (h.symm ▸ x))⟩

noncomputable def emptyEquiv (X Y : Type) (hx : IsEmpty X) (hy : IsEmpty Y) : X ≃ Y :=
  ⟨hx.elim, hy.elim, fun x => hx.elim x, fun y => hy.elim y⟩

noncomputable def constant_iso (P : Poly) (h : ∀ i : P.Pos, IsEmpty (P.Dir i)) :
    PolyIso (modS P) P :=
  mkIso (Equiv.ofBijective _ ((ev0_bij P).2 h))
    (fun i => emptyEquiv _ _ (h i.1) ⟨PEmpty.elim⟩)

theorem linear_of_iso (P : Poly) (f : PolyIso (modL P) P) :
    ∀ i : P.Pos, ∃ d₀ : P.Dir i, ∀ d : P.Dir i, d = d₀ := by
  intro i
  refine ⟨f.invHom.onDir i PUnit.unit, ?_⟩
  have h := congrArg (fun g : PolyHom P P => (polyHomToNat g).app (P.Dir i) ⟨i, id⟩) f.to_inv
  have hc : ∀ x y, ((polyHomToNat (polyComp f.toHom f.invHom)).app (P.Dir i) ⟨i,id⟩).2 x =
      ((polyHomToNat (polyComp f.toHom f.invHom)).app (P.Dir i) ⟨i,id⟩).2 y := by
    intro x y
    change f.invHom.onDir i (f.toHom.onDir (f.invHom.onPos i) x) =
      f.invHom.onDir i (f.toHom.onDir (f.invHom.onPos i) y)
    exact congrArg (f.invHom.onDir i) (@Subsingleton.elim PUnit inferInstance _ _)
  rw [h] at hc
  exact fun d => hc d _

end OMA.P_mo_427297

open OMA.P_mo_427297

theorem OMA.solution : type_of% @OMA.S_mo_427297.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q
    refine ⟨fun f => by cases f; rfl, ?_⟩
    intro a
    cases a with
    | mk app nat =>
      unfold polyHomToNat
      congr 1
      funext X x
      rcases x with ⟨i,f⟩
      exact (nat f ⟨i,id⟩).symm
  · intro P
    refine ⟨?_, fun i => ⟨⟨i, fun _ => PUnit.unit⟩, rfl⟩⟩
    rintro ⟨i,f⟩ ⟨j,g⟩ h
    change i = j at h
    subst j
    congr
    funext d
    exact Subsingleton.elim _ _
  · exact fun A P => ⟨fun f => unit_hom _ _ rfl, fun g => rfl⟩
  · intros; rfl
  · exact fun P A => ⟨fun f => empty_hom _ _ rfl, fun g => rfl⟩
  · intros; rfl
  · exact fun A P => ⟨fun f => by cases f; rfl, fun g => by funext a; apply ev0_inj; rfl⟩
  · intros; funext b; apply ev0_inj; rfl
  · intro A B
    exact ⟨fun f g h => congrArg PolyHom.onPos h, fun f => ⟨f.onPos, unit_hom _ _ rfl⟩⟩
  · intro A B
    exact ⟨fun f g h => congrArg PolyHom.onPos h, fun f => ⟨f.onPos, empty_hom _ _ rfl⟩⟩
  · exact ⟨fun x => PEmpty.elim x.1⟩
  · intro P Q
    refine ⟨fun x => match x with
      | ⟨Sum.inl i, f⟩ => Sum.inl ⟨i,f⟩
      | ⟨Sum.inr i, f⟩ => Sum.inr ⟨i,f⟩,
      fun x => match x with
      | Sum.inl ⟨i,f⟩ => ⟨Sum.inl i,f⟩
      | Sum.inr ⟨i,f⟩ => ⟨Sum.inr i,f⟩, ?_, ?_⟩
    · rintro ⟨i,f⟩; cases i <;> rfl
    · rintro (⟨i,f⟩ | ⟨i,f⟩) <;> rfl
  · exact ⟨PEmpty.elim⟩
  · exact fun P Q => ⟨rfl,rfl⟩
  · exact fun A => ⟨fun x => PEmpty.elim (x.2 PUnit.unit)⟩
  · exact fun A => ⟨(ev0_bij _).2 (fun _ => ⟨PEmpty.elim⟩), rfl,rfl⟩
  · exact ev0_inj
  · intros; rfl
  · exact ev0_bij
  · intro P Q
    exact ⟨fun f => adjEv1ConstInv f.onPos, fun g => adjLinEv1Inv g.onPos,
      fun f => unit_hom _ _ rfl, fun g => empty_hom _ _ rfl⟩
  · intro P Q
    exact ⟨fun f => adjEv1ConstInv (adjConstEv0To f),
      fun g => adjConstEv0Inv g.onPos, fun f => by cases f; rfl, fun g => empty_hom _ _ rfl⟩
  · intro P
    exact ⟨⟨mkIso (Equiv.refl _) (fun _ => Equiv.refl _)⟩,
      ⟨mkIso (Equiv.refl _) (fun _ => Equiv.refl _)⟩,
      ⟨constant_iso (modS P) (fun _ => ⟨PEmpty.elim⟩)⟩⟩
  · intro P
    refine ⟨⟨linear_of_iso P ∘ Nonempty.some, ?_⟩, ⟨?_, ?_⟩, ⟨?_, fun h => ⟨constant_iso P h⟩⟩⟩
    · intro h
      exact ⟨mkIso (Equiv.refl _) (fun i => ⟨fun _ => PUnit.unit, fun _ => (h i).choose,
        fun d => ((h i).choose_spec d).symm, fun d => by cases d; rfl⟩)⟩
    · rintro ⟨f⟩
      exact constant_of_iso ⟨f.invHom,f.toHom,f.to_inv,f.inv_to⟩
    · intro h
      exact ⟨mkIso (Equiv.refl _) (fun i => emptyEquiv _ _ ⟨PEmpty.elim⟩ (h i))⟩
    · rintro ⟨f⟩
      exact constant_of_iso f
  · intro P
    refine ⟨?_, ⟨fun x => PEmpty.elim (x.2 x.1.2.some)⟩⟩
    let e : P.Pos ≃ ((Σ i : P.Pos, P.Dir i → PEmpty) ⊕ {i : P.Pos // Nonempty (P.Dir i)}) :=
      { toFun := fun i => if hi : Nonempty (P.Dir i) then Sum.inr ⟨i,hi⟩ else
          Sum.inl ⟨i, fun d => (hi ⟨d⟩).elim⟩
        invFun := Sum.elim (fun i => i.1) (fun i => i.1)
        left_inv := by intro i; by_cases hi : Nonempty (P.Dir i) <;> simp only [dif_pos, dif_neg, hi] <;> rfl
        right_inv := by
          rintro (⟨i,f⟩ | ⟨i,h⟩)
          · have hn : ¬ Nonempty (P.Dir i) := fun ⟨d⟩ => PEmpty.elim (f d)
            dsimp only [Sum.elim]
            rw [dif_neg hn]
            congr
            funext d
            exact PEmpty.elim (f d)
          · dsimp only [Sum.elim]
            rw [dif_pos h] }
    refine ⟨mkIso e (fun i => ?_)⟩
    change Sum.elim (fun _ : Σ j : P.Pos, P.Dir j → PEmpty => PEmpty) (fun j : {j : P.Pos // Nonempty (P.Dir j)} => P.Dir j.1) (if hi : Nonempty (P.Dir i) then Sum.inr ⟨i,hi⟩ else Sum.inl ⟨i, fun d => (hi ⟨d⟩).elim⟩) ≃ P.Dir i
    by_cases hi : Nonempty (P.Dir i)
    · rw [dif_pos hi]
      exact Equiv.refl _
    · rw [dif_neg hi]
      exact emptyEquiv _ _ ⟨PEmpty.elim⟩ ⟨fun d => hi ⟨d⟩⟩
