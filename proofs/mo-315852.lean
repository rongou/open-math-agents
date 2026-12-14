import OMAStatements.S_mo_315852

open OMA.S_mo_315852

namespace OMA.P_mo_315852

/-! ### Part 1: 1-Categorical Initiality Theorem -/

private theorem cone1_ext {J C : SmallCat} {D : Functor1 J C} {X : C.Obj}
    {c1 c2 : Cone1 D X} (h : ∀ j, c1.leg j = c2.leg j) : c1 = c2 := by
  cases c1 with
  | mk l1 _ =>
    cases c2 with
    | mk l2 _ =>
      have hfun : l1 = l2 := funext h
      subst hfun
      rfl

private theorem cone1_zigzag_inv {I J C : SmallCat} {f : Functor1 I J}
    {D : Functor1 J C} {X : C.Obj} (d : Cone1 (D.comp f) X)
    {j : J.Obj} {p q : CommaObj f j} (hz : CommaZigzag p q) :
    C.comp (D.map p.mor) (d.leg p.idx) = C.comp (D.map q.mor) (d.leg q.idx) := by
  induction hz with
  | refl _ => rfl
  | @fwd p q r hstep _ ih =>
    obtain ⟨v, hv⟩ := hstep
    have hc : C.comp (D.map (f.map v)) (d.leg p.idx) = d.leg q.idx := d.comm v
    calc
      C.comp (D.map p.mor) (d.leg p.idx)
          = C.comp (D.map (J.comp q.mor (f.map v))) (d.leg p.idx) := by rw [hv]
      _ = C.comp (C.comp (D.map q.mor) (D.map (f.map v))) (d.leg p.idx) := by rw [D.map_comp]
      _ = C.comp (D.map q.mor) (C.comp (D.map (f.map v)) (d.leg p.idx)) := C.assoc _ _ _
      _ = C.comp (D.map q.mor) (d.leg q.idx) := by rw [hc]
      _ = C.comp (D.map r.mor) (d.leg r.idx) := ih
  | @bwd p q r hstep _ ih =>
    obtain ⟨v, hv⟩ := hstep
    have hc : C.comp (D.map (f.map v)) (d.leg q.idx) = d.leg p.idx := d.comm v
    calc
      C.comp (D.map p.mor) (d.leg p.idx)
          = C.comp (D.map p.mor) (C.comp (D.map (f.map v)) (d.leg q.idx)) := by rw [hc]
      _ = C.comp (C.comp (D.map p.mor) (D.map (f.map v))) (d.leg q.idx) := (C.assoc _ _ _).symm
      _ = C.comp (D.map (J.comp p.mor (f.map v))) (d.leg q.idx) := by rw [D.map_comp]
      _ = C.comp (D.map q.mor) (d.leg q.idx) := by rw [hv]
      _ = C.comp (D.map r.mor) (d.leg r.idx) := ih

private theorem part1_initial1_equiv (I J : SmallCat) (f : Functor1 I J)
    (w : InitialWitness1 f) (C : SmallCat) (D : Functor1 J C) (X : C.Obj) :
    ∃ e : Cone1 D X ≃ Cone1 (D.comp f) X,
      ∀ c : Cone1 D X, e c = c.restrict f := by
  let ext : Cone1 (D.comp f) X → Cone1 D X := fun d =>
    { leg := fun j => C.comp (D.map (w.pick j).mor) (d.leg (w.pick j).idx)
      comm := fun {j j'} u => by
        let p1 : CommaObj f j' := ⟨(w.pick j).idx, J.comp u (w.pick j).mor⟩
        let p2 : CommaObj f j' := w.pick j'
        have hz := cone1_zigzag_inv d (w.connected j' p1 p2)
        dsimp only [p1, p2] at hz
        calc
          C.comp (D.map u) (C.comp (D.map (w.pick j).mor) (d.leg (w.pick j).idx))
              = C.comp (C.comp (D.map u) (D.map (w.pick j).mor)) (d.leg (w.pick j).idx) := (C.assoc _ _ _).symm
          _ = C.comp (D.map (J.comp u (w.pick j).mor)) (d.leg (w.pick j).idx) := by rw [D.map_comp]
          _ = C.comp (D.map (w.pick j').mor) (d.leg (w.pick j').idx) := hz }
  refine ⟨⟨Cone1.restrict f, ext, ?_, ?_⟩, fun _ => rfl⟩
  · intro c
    apply cone1_ext
    intro j
    exact c.comm (w.pick j).mor
  · intro d
    apply cone1_ext
    intro i
    let p1 : CommaObj f (f.obj i) := w.pick (f.obj i)
    let p2 : CommaObj f (f.obj i) := ⟨i, J.id (f.obj i)⟩
    have hz := cone1_zigzag_inv d (w.connected (f.obj i) p1 p2)
    dsimp only [p1, p2, ext, Cone1.restrict] at hz ⊢
    rw [hz, D.map_id]
    exact C.id_comp (d.leg i)

/-! ### Part 2: 2-Categorical $\sigma$-Initiality Theorem -/

private theorem sigmaCone_ext {J : SmallCat} {M : Marking J} {C : Poset2Cat}
    {F : Diagram2 J C} {X : C.Obj}
    {c1 c2 : SigmaCone M F X} (h : ∀ j, c1.leg j = c2.leg j) : c1 = c2 := by
  cases c1 with
  | mk l1 _ _ =>
    cases c2 with
    | mk l2 _ _ =>
      have hfun : l1 = l2 := funext h
      subst hfun
      rfl

private theorem part2_sigma_initial_equiv (I J : SmallCat) (MI : Marking I) (MJ : Marking J)
    (f : Functor1 I J) (hf : ∀ {a b} (u : I.Hom a b), MI.mem u → MJ.mem (f.map u))
    (mr : MarkedRetraction MI MJ f) (C : Poset2Cat) (F : Diagram2 J C) (X : C.Obj) :
    ∃ e : SigmaCone MJ F X ≃ SigmaCone MI (F.precomp f) X,
      ∀ c : SigmaCone MJ F X, e c = c.restrict f hf := by
  let ext : SigmaCone MI (F.precomp f) X → SigmaCone MJ F X := fun d =>
    { leg := fun j => C.comp (F.map (mr.eps j)) (d.leg (mr.r.obj j))
      lax := fun {j j'} u => by
        have hEq :
            C.comp (F.map u) (C.comp (F.map (mr.eps j)) (d.leg (mr.r.obj j))) =
            C.comp (F.map (mr.eps j')) (C.comp ((F.precomp f).map (mr.r.map u)) (d.leg (mr.r.obj j))) := by
          dsimp only [Diagram2.precomp]
          rw [← C.assoc, ← F.map_comp, mr.eps_nat u, F.map_comp, C.assoc]
        rw [hEq]
        exact C.whisker_left (F.map (mr.eps j')) (d.lax (mr.r.map u))
      marked_inv := fun {j j'} u hu => by
        have hEq :
            C.comp (F.map u) (C.comp (F.map (mr.eps j)) (d.leg (mr.r.obj j))) =
            C.comp (F.map (mr.eps j')) (C.comp ((F.precomp f).map (mr.r.map u)) (d.leg (mr.r.obj j))) := by
          dsimp only [Diagram2.precomp]
          rw [← C.assoc, ← F.map_comp, mr.eps_nat u, F.map_comp, C.assoc]
        rw [hEq]
        exact C.whisker_left (F.map (mr.eps j')) (d.marked_inv (mr.r.map u) (mr.r_mem u hu)) }
  refine ⟨⟨SigmaCone.restrict f hf, ext, ?_, ?_⟩, fun _ => rfl⟩
  · intro c
    apply sigmaCone_ext
    intro j
    exact C.two_antisymm (c.lax (mr.eps j)) (c.marked_inv (mr.eps j) (mr.eps_marked j))
  · intro d
    apply sigmaCone_ext
    intro i
    dsimp only [ext, SigmaCone.restrict]
    have aux : ∀ (i' : I.Obj) (hi : i' = i) (e : J.Hom (f.obj i') (f.obj i)),
        HEq e (J.id (f.obj i)) →
        C.comp (F.map e) (d.leg i') = d.leg i := by
      intro i' hi
      subst i'
      intro e he
      have he' : e = J.id (f.obj i) := eq_of_heq he
      rw [he', F.map_id]
      exact C.id_comp (d.leg i)
    exact aux (mr.r.obj (f.obj i)) (mr.r_obj_f i) (mr.eps (f.obj i)) (mr.eps_on_f i)

/-! ### Part 3: Concrete Non-Degenerate Positive & Negative Witnesses -/

private def initWitnessInc0 : InitialWitness1 inc0 where
  pick j := ⟨PUnit.unit, ⟨Or.inl rfl⟩⟩
  connected _ p q := by
    cases p with
    | mk idx1 mor1 =>
      cases q with
      | mk idx2 mor2 =>
        cases idx1; cases idx2
        cases mor1; cases mor2
        exact CommaZigzag.refl _

private def retToUnit : Functor1 arrowCat unitCat where
  obj _ := PUnit.unit
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

private def markedRetAll : MarkedRetraction (markAll unitCat) (markAll arrowCat) inc0 where
  r := retToUnit
  r_obj_f i := by cases i; rfl
  r_mem _ _ := trivial
  eps _ := ⟨Or.inl rfl⟩
  eps_marked _ := trivial
  eps_nat _ := rfl
  eps_on_f i := by cases i; exact HEq.rfl

private theorem part3_witnesses :
    Nonempty (InitialWitness1 inc0) ∧
    (∃ e : SigmaCone (markAll arrowCat) constTwoDiag PUnit.unit ≃
           SigmaCone (markAll unitCat) (constTwoDiag.precomp inc0) PUnit.unit,
       ∀ c, e c = c.restrict inc0 (fun _ _ => trivial)) ∧
    (∃ (hf : ∀ {a b} (u : unitCat.Hom a b), (markId unitCat).mem u → (markId arrowCat).mem (inc0.map u))
       (c1 c2 : SigmaCone (markId arrowCat) constTwoDiag PUnit.unit),
       c1 ≠ c2 ∧ c1.restrict inc0 hf = c2.restrict inc0 hf) := by
  refine ⟨⟨initWitnessInc0⟩,
    part2_sigma_initial_equiv unitCat arrowCat (markAll unitCat) (markAll arrowCat)
      inc0 (fun _ _ => trivial) markedRetAll two2Cat constTwoDiag PUnit.unit, ?_⟩
  have hf : ∀ {a b} (u : unitCat.Hom a b),
      (markId unitCat).mem u → (markId arrowCat).mem (inc0.map u) := by
    intro a b u _
    cases a; cases b; cases u
    exact ⟨rfl, HEq.rfl⟩
  let c1 : SigmaCone (markId arrowCat) constTwoDiag PUnit.unit :=
    { leg := fun _ => false
      lax := fun _ => Or.inl rfl
      marked_inv := fun _ _ => Or.inl rfl }
  let c2 : SigmaCone (markId arrowCat) constTwoDiag PUnit.unit :=
    { leg := fun b => b
      lax := fun {j j'} u => by
        cases j <;> cases j'
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases u with ⟨h1 | h2⟩
          · exact Bool.noConfusion h1
          · exact Bool.noConfusion h2
        · exact Or.inr rfl
      marked_inv := fun {j j'} _ ⟨hEq, _⟩ => by
        subst hEq
        cases j
        · exact Or.inl rfl
        · exact Or.inr rfl }
  refine ⟨hf, c1, c2, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (congrFun (congrArg SigmaCone.leg h) true)
  · apply sigmaCone_ext
    intro i
    cases i
    rfl

end OMA.P_mo_315852

theorem OMA.solution : type_of% @OMA.S_mo_315852.main :=
  ⟨OMA.P_mo_315852.part1_initial1_equiv,
   OMA.P_mo_315852.part2_sigma_initial_equiv,
   OMA.P_mo_315852.part3_witnesses⟩
