import OMAStatements.S_mo_34987

namespace OMA_mo_34987_Proof

open OMA.S_mo_34987

noncomputable def iterLoopZero (G : Type) [TopologicalSpace G] [One G] :
    IterLoop 0 G ≃ₜ G where
  toFun f := f.1 Fin.elim0
  invFun g := ⟨ContinuousMap.const _ g, fun _ ⟨i, _⟩ => Fin.elim0 i⟩
  left_inv f := by
    ext x
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    subst hx
    rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_eval_const Fin.elim0).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk ContinuousMap.continuous_const' _

noncomputable def splitIterLoop (k : ℕ) (G : Type) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] :
    C(Circle, IterLoop k G) ≃ₜ IterLoop k G × IterLoop (k + 1) G where
  toFun f :=
    (f 1,
      ⟨⟨fun x => (f (x 0)).1 (Fin.tail x) * ((f 1).1 (Fin.tail x))⁻¹, by
        have h1 : Continuous (fun x : Fin (k + 1) → Circle => (f (x 0)).1 (Fin.tail x)) := by
          have hcomp : Continuous (fun x : Fin (k + 1) → Circle => ((f (x 0)).1, Fin.tail x)) :=
            (continuous_subtype_val.comp (f.continuous.comp (continuous_apply 0))).prodMk
              (continuous_pi fun j => continuous_apply j.succ)
          exact continuous_eval.comp hcomp
        have h2 : Continuous (fun x : Fin (k + 1) → Circle => ((f 1).1 (Fin.tail x))⁻¹) :=
          ((f 1).1.continuous.comp (continuous_pi fun j => continuous_apply j.succ)).inv
        exact h1.mul h2⟩,
      by
        intro x ⟨i, hi⟩
        refine Fin.cases ?_ ?_ i hi
        · intro h0
          change (f (x 0)).1 (Fin.tail x) * ((f 1).1 (Fin.tail x))⁻¹ = 1
          rw [h0, mul_inv_cancel]
        · intro j hj
          change (f (x 0)).1 (Fin.tail x) * ((f 1).1 (Fin.tail x))⁻¹ = 1
          have ht : ∃ m, Fin.tail x m = 1 := ⟨j, hj⟩
          rw [(f (x 0)).2 (Fin.tail x) ht, (f 1).2 (Fin.tail x) ht, inv_one, one_mul]⟩)
  invFun p :=
    ⟨fun s =>
      ⟨⟨fun y => p.2.1 (Fin.cons s y) * p.1.1 y, by
        have hcons : Continuous (fun y : Fin k → Circle => Fin.cons (α := fun _ => Circle) s y) :=
          continuous_pi fun i => by
            refine Fin.cases ?_ ?_ i
            · simpa using (continuous_const : Continuous fun _ : Fin k → Circle => s)
            · intro j; simpa using (continuous_apply j : Continuous fun y : Fin k → Circle => y j)
        exact (p.2.1.continuous.comp hcons).mul p.1.1.continuous⟩,
      by
        intro y ⟨j, hj⟩
        change p.2.1 (Fin.cons s y) * p.1.1 y = 1
        have h1 : p.2.1 (Fin.cons s y) = 1 := p.2.2 (Fin.cons s y) ⟨j.succ, by simpa using hj⟩
        have h2 : p.1.1 y = 1 := p.1.2 y ⟨j, hj⟩
        rw [h1, h2, one_mul]⟩,
    by
      refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have hcons : Continuous (fun q : Circle × (Fin k → Circle) => Fin.cons (α := fun _ => Circle) q.1 q.2) :=
        continuous_pi fun i => by
          refine Fin.cases ?_ ?_ i
          · simpa using (continuous_fst : Continuous fun q : Circle × (Fin k → Circle) => q.1)
          · intro j
            simp only [Fin.cons_succ]
            fun_prop
      exact (p.2.1.continuous.comp hcons).mul (p.1.1.continuous.comp continuous_snd)⟩
  left_inv f := by
    ext s y
    change (f (Fin.cons (α := fun _ => Circle) s y 0)).1
        (Fin.tail (Fin.cons (α := fun _ => Circle) s y)) *
        ((f 1).1 (Fin.tail (Fin.cons (α := fun _ => Circle) s y)))⁻¹ * (f 1).1 y = (f s).1 y
    simp [Fin.cons_zero, Fin.tail_cons]
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · ext y
      change b.1 (Fin.cons 1 y) * a.1 y = a.1 y
      have hb : b.1 (Fin.cons 1 y) = 1 := b.2 (Fin.cons 1 y) ⟨0, rfl⟩
      rw [hb, one_mul]
    · ext x
      change (b.1 (Fin.cons (x 0) (Fin.tail x)) * a.1 (Fin.tail x)) *
          (b.1 (Fin.cons 1 (Fin.tail x)) * a.1 (Fin.tail x))⁻¹ = b.1 x
      have hb : b.1 (Fin.cons 1 (Fin.tail x)) = 1 := b.2 (Fin.cons 1 (Fin.tail x)) ⟨0, rfl⟩
      rw [Fin.cons_self_tail, hb, one_mul, mul_inv_cancel_right]
  continuous_toFun := by
    refine Continuous.prodMk (continuous_eval_const 1) ?_
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous (fun q : C(Circle, IterLoop k G) × (Fin (k + 1) → Circle) =>
        (q.1 (q.2 0)).1 (Fin.tail q.2)) := by
      have ha : Continuous (fun q : C(Circle, IterLoop k G) × (Fin (k + 1) → Circle) =>
          (q.1 (q.2 0)).1) :=
        continuous_subtype_val.comp (continuous_eval.comp
          (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)))
      have hb : Continuous (fun q : C(Circle, IterLoop k G) × (Fin (k + 1) → Circle) =>
          Fin.tail q.2) :=
        continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd
      exact continuous_eval.comp (ha.prodMk hb)
    have h2 : Continuous (fun q : C(Circle, IterLoop k G) × (Fin (k + 1) → Circle) =>
        ((q.1 1).1 (Fin.tail q.2))⁻¹) := by
      have ha : Continuous (fun q : C(Circle, IterLoop k G) × (Fin (k + 1) → Circle) =>
          (q.1 1).1) :=
        continuous_subtype_val.comp ((continuous_eval_const 1).comp continuous_fst)
      have hb : Continuous (fun q : C(Circle, IterLoop k G) × (Fin (k + 1) → Circle) =>
          Fin.tail q.2) :=
        continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd
      exact (continuous_eval.comp (ha.prodMk hb)).inv
    exact h1.mul h2
  continuous_invFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous (fun q : ((IterLoop k G × IterLoop (k + 1) G) × Circle) × (Fin k → Circle) =>
        q.1.1.2.1 (Fin.cons q.1.2 q.2)) := by
      have ha : Continuous (fun q : ((IterLoop k G × IterLoop (k + 1) G) × Circle) × (Fin k → Circle) =>
          q.1.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
      have hb : Continuous (fun q : ((IterLoop k G × IterLoop (k + 1) G) × Circle) × (Fin k → Circle) =>
          Fin.cons (α := fun _ => Circle) q.1.2 q.2) :=
        continuous_pi fun i => by
          refine Fin.cases ?_ ?_ i
          · simp only [Fin.cons_zero]
            fun_prop
          · intro j
            simp only [Fin.cons_succ]
            fun_prop
      exact continuous_eval.comp (ha.prodMk hb)
    have h2 : Continuous (fun q : ((IterLoop k G × IterLoop (k + 1) G) × Circle) × (Fin k → Circle) =>
        q.1.1.1.1 q.2) := by
      have ha : Continuous (fun q : ((IterLoop k G × IterLoop (k + 1) G) × Circle) × (Fin k → Circle) =>
          q.1.1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
      exact continuous_eval.comp (ha.prodMk continuous_snd)
    exact h1.mul h2

noncomputable def mapCircle {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : C(Circle, A) ≃ₜ C(Circle, B) where
  toFun f := (⟨e, e.continuous⟩ : C(A, B)).comp f
  invFun g := (⟨e.symm, e.symm.continuous⟩ : C(B, A)).comp g
  left_inv f := by ext s; simp
  right_inv g := by ext s; simp
  continuous_toFun := ContinuousMap.continuous_postcomp ⟨e, e.continuous⟩
  continuous_invFun := ContinuousMap.continuous_postcomp ⟨e.symm, e.symm.continuous⟩

noncomputable def prodCircle (A B : Type) [TopologicalSpace A] [TopologicalSpace B] :
    C(Circle, A × B) ≃ₜ C(Circle, A) × C(Circle, B) where
  toFun f := (ContinuousMap.fst.comp f, ContinuousMap.snd.comp f)
  invFun p := ContinuousMap.prodMk p.1 p.2
  left_inv f := by ext s <;> rfl
  right_inv p := by rcases p with ⟨f, g⟩; ext s <;> rfl
  continuous_toFun :=
    (ContinuousMap.continuous_postcomp ContinuousMap.fst).prodMk
      (ContinuousMap.continuous_postcomp ContinuousMap.snd)
  continuous_invFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

noncomputable def step1 (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    C(Circle, G) ≃ₜ IterLoop 0 G × IterLoop 1 G :=
  (mapCircle (iterLoopZero G).symm).trans (splitIterLoop 0 G)

noncomputable def step2 (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    C(Circle × Circle, G) ≃ₜ (IterLoop 0 G × IterLoop 1 G) × (IterLoop 1 G × IterLoop 2 G) :=
  (Homeomorph.curry (X := Circle) (Y := Circle) (Z := G)).trans <|
    (mapCircle (step1 G)).trans <|
      (prodCircle (IterLoop 0 G) (IterLoop 1 G)).trans <|
        (splitIterLoop 0 G).prodCongr (splitIterLoop 1 G)

noncomputable def step3 (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    C(Circle × Circle × Circle, G) ≃ₜ
      ((IterLoop 0 G × IterLoop 1 G) × (IterLoop 1 G × IterLoop 2 G)) ×
      ((IterLoop 1 G × IterLoop 2 G) × (IterLoop 2 G × IterLoop 3 G)) :=
  (Homeomorph.curry (X := Circle) (Y := Circle × Circle) (Z := G)).trans <|
    (mapCircle (step2 G)).trans <|
      (prodCircle _ _).trans <|
        ((prodCircle _ _).trans ((splitIterLoop 0 G).prodCongr (splitIterLoop 1 G))).prodCongr
        ((prodCircle _ _).trans ((splitIterLoop 1 G).prodCongr (splitIterLoop 2 G)))

noncomputable def step4 (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    C(Torus4, G) ≃ₜ
      (((IterLoop 0 G × IterLoop 1 G) × (IterLoop 1 G × IterLoop 2 G)) ×
        ((IterLoop 1 G × IterLoop 2 G) × (IterLoop 2 G × IterLoop 3 G))) ×
      (((IterLoop 1 G × IterLoop 2 G) × (IterLoop 2 G × IterLoop 3 G)) ×
        ((IterLoop 2 G × IterLoop 3 G) × (IterLoop 3 G × IterLoop 4 G))) :=
  (Homeomorph.curry (X := Circle) (Y := Circle × Circle × Circle) (Z := G)).trans <|
    (mapCircle (step3 G)).trans <|
      (prodCircle _ _).trans <|
        ((prodCircle _ _).trans <|
          ((prodCircle _ _).trans ((splitIterLoop 0 G).prodCongr (splitIterLoop 1 G))).prodCongr
          ((prodCircle _ _).trans ((splitIterLoop 1 G).prodCongr (splitIterLoop 2 G)))).prodCongr
        ((prodCircle _ _).trans <|
          ((prodCircle _ _).trans ((splitIterLoop 1 G).prodCongr (splitIterLoop 2 G))).prodCongr
          ((prodCircle _ _).trans ((splitIterLoop 2 G).prodCongr (splitIterLoop 3 G))))

noncomputable def rearrange (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    ((((IterLoop 0 G × IterLoop 1 G) × (IterLoop 1 G × IterLoop 2 G)) ×
        ((IterLoop 1 G × IterLoop 2 G) × (IterLoop 2 G × IterLoop 3 G))) ×
      (((IterLoop 1 G × IterLoop 2 G) × (IterLoop 2 G × IterLoop 3 G)) ×
        ((IterLoop 2 G × IterLoop 3 G) × (IterLoop 3 G × IterLoop 4 G)))) ≃ₜ
    (G ×
      (IterLoop 1 G × IterLoop 1 G × IterLoop 1 G × IterLoop 1 G) ×
      (IterLoop 2 G × IterLoop 2 G × IterLoop 2 G ×
       IterLoop 2 G × IterLoop 2 G × IterLoop 2 G) ×
      (IterLoop 3 G × IterLoop 3 G × IterLoop 3 G × IterLoop 3 G) ×
      IterLoop 4 G) where
  toFun x :=
    ((iterLoopZero G) x.1.1.1.1,
      (x.1.1.1.2, x.1.1.2.1, x.1.2.1.1, x.2.1.1.1),
      (x.1.1.2.2, x.1.2.1.2, x.1.2.2.1, x.2.1.1.2, x.2.1.2.1, x.2.2.1.1),
      (x.1.2.2.2, x.2.1.2.2, x.2.2.1.2, x.2.2.2.1),
      x.2.2.2.2)
  invFun y :=
    (((((iterLoopZero G).symm y.1, y.2.1.1), (y.2.1.2.1, y.2.2.1.1)),
      ((y.2.1.2.2.1, y.2.2.1.2.1), (y.2.2.1.2.2.1, y.2.2.2.1.1))),
     (((y.2.1.2.2.2, y.2.2.1.2.2.2.1), (y.2.2.1.2.2.2.2.1, y.2.2.2.1.2.1)),
      ((y.2.2.1.2.2.2.2.2, y.2.2.2.1.2.2.1), (y.2.2.2.1.2.2.2, y.2.2.2.2))))
  left_inv x := by
    rcases x with ⟨⟨⟨⟨a, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩
    simp
  right_inv y := by
    rcases y with ⟨a, ⟨_, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _⟩, _⟩
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end OMA_mo_34987_Proof

theorem OMA.solution : type_of% @OMA.S_mo_34987.main := by
  intro G _ _ _
  exact ⟨(OMA_mo_34987_Proof.step4 G).trans (OMA_mo_34987_Proof.rearrange G)⟩
