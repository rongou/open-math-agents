import OMAStatements.S_mo_459529

namespace OMA.P_mo_459529

open OMA.S_mo_459529

/-! ### Section 1: Additive Category & Translation Auto-Equivalence Algebra -/

section Algebra

variable {C : AddTransCat}

private theorem add_zero {X Y : C.Obj} (f : C.Hom X Y) : C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

private theorem neg_add_cancel {X Y : C.Obj} (f : C.Hom X Y) : C.add (C.neg f) f = C.zero X Y := by
  rw [C.add_comm, C.add_neg_cancel]

private theorem add_right_cancel {X Y : C.Obj} {f g h : C.Hom X Y}
    (heq : C.add f h = C.add g h) : f = g := by
  have h1 := congrArg (fun x => C.add x (C.neg h)) heq
  rw [C.add_assoc, C.add_assoc, C.add_neg_cancel, add_zero, add_zero] at h1
  exact h1

private theorem neg_unique {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f g = C.zero X Y) : g = C.neg f := by
  have h1 := congrArg (fun x => C.add (C.neg f) x) h
  rw [← C.add_assoc, neg_add_cancel, C.zero_add, add_zero] at h1
  exact h1

private theorem neg_zero (X Y : C.Obj) : C.neg (C.zero X Y) = C.zero X Y :=
  (neg_unique (C.zero_add (C.zero X Y))).symm

private theorem neg_neg {X Y : C.Obj} (f : C.Hom X Y) : C.neg (C.neg f) = f :=
  (neg_unique (neg_add_cancel f)).symm

private theorem neg_add {X Y : C.Obj} (f g : C.Hom X Y) :
    C.neg (C.add f g) = C.add (C.neg f) (C.neg g) := by
  symm
  apply neg_unique
  calc C.add (C.add f g) (C.add (C.neg f) (C.neg g))
      = C.add (C.add f (C.neg f)) (C.add g (C.neg g)) := by
        rw [C.add_assoc, ← C.add_assoc g (C.neg f), C.add_comm g (C.neg f),
          C.add_assoc (C.neg f) g, ← C.add_assoc]
    _ = C.zero X Y := by rw [C.add_neg_cancel, C.add_neg_cancel, C.zero_add]

private theorem sub_self {X Y : C.Obj} (f : C.Hom X Y) : C.sub f f = C.zero X Y :=
  C.add_neg_cancel f

private theorem sub_zero {X Y : C.Obj} (f : C.Hom X Y) : C.sub f (C.zero X Y) = f := by
  rw [AddTransCat.sub, neg_zero, add_zero]

private theorem neg_sub {X Y : C.Obj} (f g : C.Hom X Y) : C.neg (C.sub f g) = C.sub g f := by
  rw [AddTransCat.sub, neg_add, neg_neg, C.add_comm]; rfl

private theorem sub_add_sub {X Y : C.Obj} (f g h : C.Hom X Y) :
    C.add (C.sub f g) (C.sub g h) = C.sub f h := by
  dsimp only [AddTransCat.sub]
  rw [C.add_assoc, ← C.add_assoc (C.neg g) g, neg_add_cancel, C.zero_add]

private theorem add_sub_add {X Y : C.Obj} (f₁ f₂ g₁ g₂ : C.Hom X Y) :
    C.sub (C.add f₁ f₂) (C.add g₁ g₂) = C.add (C.sub f₁ g₁) (C.sub f₂ g₂) := by
  dsimp only [AddTransCat.sub]
  rw [neg_add, C.add_assoc, ← C.add_assoc f₂ (C.neg g₁), C.add_comm f₂ (C.neg g₁),
    C.add_assoc (C.neg g₁) f₂, ← C.add_assoc]

private theorem add_sub_add_cancel {X Y : C.Obj} (a b c : C.Hom X Y) :
    C.sub (C.add a b) (C.add c b) = C.sub a c := by
  rw [add_sub_add, sub_self, add_zero]

private theorem comp_neg {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply neg_unique
  rw [← C.comp_add, C.add_neg_cancel, C.comp_zero]

private theorem neg_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply neg_unique
  rw [← C.add_comp, C.add_neg_cancel, C.zero_comp]

private theorem comp_sub {X Y Z : C.Obj} (g : C.Hom Y Z) (f₁ f₂ : C.Hom X Y) :
    C.comp g (C.sub f₁ f₂) = C.sub (C.comp g f₁) (C.comp g f₂) := by
  rw [AddTransCat.sub, C.comp_add, comp_neg]; rfl

private theorem sub_comp {X Y Z : C.Obj} (g₁ g₂ : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.sub g₁ g₂) f = C.sub (C.comp g₁ f) (C.comp g₂ f) := by
  rw [AddTransCat.sub, C.add_comp, neg_comp]; rfl

private theorem SMap_zero (X Y : C.Obj) :
    C.SMap (C.zero X Y) = C.zero (C.S X) (C.S Y) := by
  have h1 : C.add (C.SMap (C.zero X Y)) (C.SMap (C.zero X Y)) =
      C.add (C.zero _ _) (C.SMap (C.zero X Y)) := by
    rw [← C.SMap_add, C.zero_add, C.zero_add]
  exact add_right_cancel h1

private theorem SMap_neg {X Y : C.Obj} (f : C.Hom X Y) :
    C.SMap (C.neg f) = C.neg (C.SMap f) := by
  apply neg_unique
  rw [← C.SMap_add, C.add_neg_cancel, SMap_zero]

private theorem SMap_sub {X Y : C.Obj} (f g : C.Hom X Y) :
    C.SMap (C.sub f g) = C.sub (C.SMap f) (C.SMap g) := by
  rw [AddTransCat.sub, C.SMap_add, SMap_neg]; rfl

private theorem SInvMap_zero (X Y : C.Obj) :
    C.SInvMap (C.zero X Y) = C.zero (C.SInv X) (C.SInv Y) := by
  have h1 : C.add (C.SInvMap (C.zero X Y)) (C.SInvMap (C.zero X Y)) =
      C.add (C.zero _ _) (C.SInvMap (C.zero X Y)) := by
    rw [← C.SInvMap_add, C.zero_add, C.zero_add]
  exact add_right_cancel h1

private theorem SInvMap_neg {X Y : C.Obj} (f : C.Hom X Y) :
    C.SInvMap (C.neg f) = C.neg (C.SInvMap f) := by
  apply neg_unique
  rw [← C.SInvMap_add, C.add_neg_cancel, SInvMap_zero]

private theorem SMap_unitInv (X : C.Obj) :
    C.SMap (C.unitInv X) = C.counit (C.S X) := by
  calc C.SMap (C.unitInv X)
      = C.comp (C.id (C.S X)) (C.SMap (C.unitInv X)) := (C.id_comp _).symm
    _ = C.comp (C.comp (C.counit (C.S X)) (C.SMap (C.unit X))) (C.SMap (C.unitInv X)) := by
        rw [C.triangle_S]
    _ = C.comp (C.counit (C.S X)) (C.SMap (C.comp (C.unit X) (C.unitInv X))) := by
        rw [C.comp_assoc, C.SMap_comp]
    _ = C.counit (C.S X) := by rw [C.inv_unit, C.SMap_id, C.comp_id]

private theorem unitInv_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.unitInv X) = C.comp (C.unitInv Y) (C.SInvMap (C.SMap f)) := by
  calc C.comp f (C.unitInv X)
      = C.comp (C.comp (C.unitInv Y) (C.unit Y)) (C.comp f (C.unitInv X)) := by
        rw [C.unit_inv, C.id_comp]
    _ = C.comp (C.unitInv Y) (C.comp (C.comp (C.unit Y) f) (C.unitInv X)) := by
        rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.unitInv Y) (C.comp (C.SInvMap (C.SMap f)) (C.comp (C.unit X) (C.unitInv X))) := by
        rw [← C.unit_nat, C.comp_assoc]
    _ = C.comp (C.unitInv Y) (C.SInvMap (C.SMap f)) := by rw [C.inv_unit, C.comp_id]

private theorem counit_SMap_SInvMap_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X (C.S (C.SInv Y))) :
    C.comp (C.counit Z) (C.comp (C.SMap (C.SInvMap g)) f) = C.comp g (C.comp (C.counit Y) f) := by
  rw [← C.comp_assoc (C.counit Z), ← C.counit_nat, C.comp_assoc]

private theorem counit_SMap_unit_comp {X Y : C.Obj} (f : C.Hom X (C.S Y)) :
    C.comp (C.counit (C.S Y)) (C.comp (C.SMap (C.unit Y)) f) = f := by
  rw [← C.comp_assoc, C.triangle_S, C.id_comp]

private theorem unitInv_SInvMap_SMap_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X (C.SInv (C.S Y))) :
    C.comp (C.unitInv Z) (C.comp (C.SInvMap (C.SMap g)) f) = C.comp g (C.comp (C.unitInv Y) f) := by
  rw [← C.comp_assoc (C.unitInv Z), ← unitInv_nat, C.comp_assoc]

private theorem unitInv_unit_comp {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.unitInv Y) (C.comp (C.unit Y) f) = f := by
  rw [← C.comp_assoc, C.unit_inv, C.id_comp]

private theorem SMap_fst_inl_comp {X Y Z : C.Obj} (f : C.Hom Z (C.S X)) :
    C.comp (C.SMap (C.fst X Y)) (C.comp (C.SMap (C.inl X Y)) f) = f := by
  rw [← C.comp_assoc, ← C.SMap_comp, C.fst_inl, C.SMap_id, C.id_comp]

private theorem SMap_snd_inr_comp {X Y Z : C.Obj} (f : C.Hom Z (C.S Y)) :
    C.comp (C.SMap (C.snd X Y)) (C.comp (C.SMap (C.inr X Y)) f) = f := by
  rw [← C.comp_assoc, ← C.SMap_comp, C.snd_inr, C.SMap_id, C.id_comp]

private theorem SMap_fst_inr_comp {X Y Z : C.Obj} (f : C.Hom Z (C.S Y)) :
    C.comp (C.SMap (C.fst X Y)) (C.comp (C.SMap (C.inr X Y)) f) = C.zero Z (C.S X) := by
  rw [← C.comp_assoc, ← C.SMap_comp, C.fst_inr, SMap_zero, C.zero_comp]

private theorem SMap_snd_inl_comp {X Y Z : C.Obj} (f : C.Hom Z (C.S X)) :
    C.comp (C.SMap (C.snd X Y)) (C.comp (C.SMap (C.inl X Y)) f) = C.zero Z (C.S Y) := by
  rw [← C.comp_assoc, ← C.SMap_comp, C.snd_inl, SMap_zero, C.zero_comp]

private theorem SInvMap_fst_inl_comp {X Y Z : C.Obj} (f : C.Hom Z (C.SInv X)) :
    C.comp (C.SInvMap (C.fst X Y)) (C.comp (C.SInvMap (C.inl X Y)) f) = f := by
  rw [← C.comp_assoc, ← C.SInvMap_comp, C.fst_inl, C.SInvMap_id, C.id_comp]

private theorem SInvMap_snd_inl_comp {X Y Z : C.Obj} (f : C.Hom Z (C.SInv X)) :
    C.comp (C.SInvMap (C.snd X Y)) (C.comp (C.SInvMap (C.inl X Y)) f) = C.zero Z (C.SInv Y) := by
  rw [← C.comp_assoc, ← C.SInvMap_comp, C.snd_inl, SInvMap_zero, C.zero_comp]

private theorem fst_inl_comp {X Y Z : C.Obj} (f : C.Hom Z X) :
    C.comp (C.fst X Y) (C.comp (C.inl X Y) f) = f := by
  rw [← C.comp_assoc, C.fst_inl, C.id_comp]

private theorem snd_inr_comp {X Y Z : C.Obj} (f : C.Hom Z Y) :
    C.comp (C.snd X Y) (C.comp (C.inr X Y) f) = f := by
  rw [← C.comp_assoc, C.snd_inr, C.id_comp]

private theorem fst_inr_comp {X Y Z : C.Obj} (f : C.Hom Z Y) :
    C.comp (C.fst X Y) (C.comp (C.inr X Y) f) = C.zero Z X := by
  rw [← C.comp_assoc, C.fst_inr, C.zero_comp]

private theorem snd_inl_comp {X Y Z : C.Obj} (f : C.Hom Z X) :
    C.comp (C.snd X Y) (C.comp (C.inl X Y) f) = C.zero Z Y := by
  rw [← C.comp_assoc, C.snd_inl, C.zero_comp]

private theorem diffHom_ext {A B : DiffObj C} {f g : DiffHom A B} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

private theorem coboundary_zero {A B : DiffObj C} :
    coboundary (A := A) (B := B) (C.zero A.obj (C.SInv B.obj)) = C.zero A.obj B.obj := by
  dsimp only [coboundary]
  rw [SMap_zero, C.zero_comp, C.comp_zero, C.comp_zero, C.comp_zero, C.zero_add]

private theorem coboundary_neg {A B : DiffObj C} (η : C.Hom A.obj (C.SInv B.obj)) :
    coboundary (A := A) (B := B) (C.neg η) = C.neg (coboundary (A := A) (B := B) η) := by
  dsimp only [coboundary]
  rw [SMap_neg, neg_comp, comp_neg, comp_neg, comp_neg, neg_add]

private theorem coboundary_add {A B : DiffObj C} (η₁ η₂ : C.Hom A.obj (C.SInv B.obj)) :
    coboundary (A := A) (B := B) (C.add η₁ η₂) =
      C.add (coboundary (A := A) (B := B) η₁) (coboundary (A := A) (B := B) η₂) := by
  dsimp only [coboundary]
  rw [C.SMap_add, C.add_comp, C.comp_add, C.comp_add, C.comp_add]
  rw [C.add_assoc, ← C.add_assoc (C.comp (C.counit B.obj) (C.comp (C.SMap η₂) A.d)),
    C.add_comm (C.comp (C.counit B.obj) (C.comp (C.SMap η₂) A.d)),
    C.add_assoc (C.comp (C.unitInv B.obj) (C.comp (C.SInvMap B.d) η₁)), ← C.add_assoc]

/-! ### Section 2: Curvature Obstruction & Homotopy Congruence (Part 1) -/

private theorem part1a_curv_obstruction (C : AddTransCat) (A B : DiffObj C)
    (η : C.Hom A.obj (C.SInv B.obj)) :
    C.sub (C.comp B.d (coboundary η)) (C.comp (C.SMap (coboundary η)) A.d) =
      C.sub (C.comp (C.comp B.d (C.comp (C.unitInv B.obj) (C.SInvMap B.d))) η)
            (C.comp (C.SMap (C.counit B.obj)) (C.comp (C.SMap (C.SMap η)) (curvHom A))) := by
  dsimp only [coboundary, curvHom]
  rw [C.comp_add, C.SMap_add, C.add_comp]
  have hmid1 : C.comp B.d (C.comp (C.counit B.obj) (C.comp (C.SMap η) A.d)) =
      C.comp (C.counit (C.S B.obj)) (C.comp (C.SMap (C.SInvMap B.d)) (C.comp (C.SMap η) A.d)) := by
    rw [← C.comp_assoc, C.counit_nat, C.comp_assoc]
  have hmid2 : C.comp (C.SMap (C.comp (C.unitInv B.obj) (C.comp (C.SInvMap B.d) η))) A.d =
      C.comp (C.counit (C.S B.obj)) (C.comp (C.SMap (C.SInvMap B.d)) (C.comp (C.SMap η) A.d)) := by
    rw [C.SMap_comp, C.SMap_comp, SMap_unitInv, C.comp_assoc, C.comp_assoc]
  have hleft : C.comp B.d (C.comp (C.unitInv B.obj) (C.comp (C.SInvMap B.d) η)) =
      C.comp (C.comp B.d (C.comp (C.unitInv B.obj) (C.SInvMap B.d))) η := by
    simp only [C.comp_assoc]
  have hright : C.comp (C.SMap (C.comp (C.counit B.obj) (C.comp (C.SMap η) A.d))) A.d =
      C.comp (C.SMap (C.counit B.obj)) (C.comp (C.SMap (C.SMap η)) (C.comp (C.SMap A.d) A.d)) := by
    simp only [C.SMap_comp, C.comp_assoc]
  rw [hmid1, hmid2, hleft, hright,
    C.add_comm (C.comp (C.counit (C.S B.obj)) _)]
  exact add_sub_add_cancel _ _ _

private theorem homotopic_refl {A B : DiffObj C} (f : DiffHom A B) : Homotopic f f :=
  ⟨C.zero A.obj (C.SInv B.obj), by rw [sub_self, coboundary_zero]⟩

private theorem homotopic_symm {A B : DiffObj C} {f g : DiffHom A B}
    (h : Homotopic f g) : Homotopic g f := by
  rcases h with ⟨η, hη⟩
  refine ⟨C.neg η, ?_⟩
  rw [coboundary_neg, ← hη, neg_sub]

private theorem homotopic_trans {A B : DiffObj C} {f g h : DiffHom A B}
    (h₁ : Homotopic f g) (h₂ : Homotopic g h) : Homotopic f h := by
  rcases h₁ with ⟨η₁, hη₁⟩
  rcases h₂ with ⟨η₂, hη₂⟩
  refine ⟨C.add η₁ η₂, ?_⟩
  rw [coboundary_add, ← hη₁, ← hη₂, sub_add_sub]

private theorem homotopic_add {A B : DiffObj C} {f₁ f₂ g₁ g₂ : DiffHom A B}
    (h₁ : Homotopic f₁ g₁) (h₂ : Homotopic f₂ g₂) :
    Homotopic (DiffHom.add f₁ f₂) (DiffHom.add g₁ g₂) := by
  rcases h₁ with ⟨η₁, hη₁⟩
  rcases h₂ with ⟨η₂, hη₂⟩
  refine ⟨C.add η₁ η₂, ?_⟩
  dsimp only [DiffHom.add]
  rw [add_sub_add, hη₁, hη₂, coboundary_add]

private theorem homotopic_shift {A B : DiffObj C} {f g : DiffHom A B}
    (h : Homotopic f g) : Homotopic (shiftHom f) (shiftHom g) := by
  rcases h with ⟨η, hη⟩
  refine ⟨C.neg (C.comp (C.unit B.obj) (C.comp (C.counit B.obj) (C.SMap η))), ?_⟩
  dsimp only [shiftHom, shiftObj, coboundary]
  rw [← SMap_sub, hη]
  dsimp only [coboundary]
  simp only [C.SMap_add, SMap_neg, SInvMap_neg, neg_comp, comp_neg, neg_neg]
  congr 1
  · simp only [C.SMap_comp, C.comp_assoc, counit_SMap_unit_comp]
  · simp only [C.SMap_comp, SMap_unitInv]
    rw [← C.comp_assoc (C.SInvMap (C.SMap B.d)) (C.unit B.obj), C.unit_nat,
      C.comp_assoc (C.unit (C.S B.obj)), unitInv_unit_comp,
      ← C.comp_assoc B.d (C.counit B.obj), C.counit_nat, C.comp_assoc]

private theorem homotopic_comp_left {A B D : DiffObj C} {f g : DiffHom A B} (u : DiffHom B D)
    (h : Homotopic f g) : Homotopic (DiffHom.comp u f) (DiffHom.comp u g) := by
  rcases h with ⟨η, hη⟩
  refine ⟨C.comp (C.SInvMap u.hom) η, ?_⟩
  dsimp only [DiffHom.comp, coboundary]
  rw [← comp_sub, hη]
  dsimp only [coboundary]
  rw [C.comp_add]
  congr 1
  · rw [C.SMap_comp, ← C.comp_assoc u.hom (C.counit B.obj), C.counit_nat]
    simp only [C.comp_assoc]
  · rw [← C.comp_assoc u.hom (C.unitInv B.obj), unitInv_nat, C.comp_assoc,
      ← C.comp_assoc (C.SInvMap (C.SMap u.hom)), ← C.SInvMap_comp, ← u.comm,
      C.SInvMap_comp, C.comp_assoc]

private theorem homotopic_comp_right {A B D : DiffObj C} {f g : DiffHom A B} (v : DiffHom D A)
    (h : Homotopic f g) : Homotopic (DiffHom.comp f v) (DiffHom.comp g v) := by
  rcases h with ⟨η, hη⟩
  refine ⟨C.comp η v.hom, ?_⟩
  dsimp only [DiffHom.comp, coboundary]
  rw [← sub_comp, hη]
  dsimp only [coboundary]
  rw [C.add_comp]
  congr 1
  · simp only [C.SMap_comp, C.comp_assoc, v.comm]
  · simp only [C.comp_assoc]

/-! ### Section 3: Part 2a (TR1 — Cone Exactness & Contractibility of Cone(id)) -/

private theorem part2a_tr1 (C : AddTransCat) (A B : DiffObj C) (f : DiffHom A B) :
    Homotopic (DiffHom.comp (coneInr f) f) (DiffHom.zero A (coneObj f)) ∧
    (DiffHom.comp (coneFst f) (coneInr f)).hom = C.zero B.obj (C.S A.obj) ∧
    Homotopic (DiffHom.id (coneObj (DiffHom.id A))) (DiffHom.zero _ _) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨C.comp (C.SInvMap (C.inl (C.S A.obj) B.obj)) (C.unit A.obj), ?_⟩
    dsimp only [DiffHom.comp, DiffHom.zero, coneInr, coboundary, coneObj]
    rw [sub_zero]
    simp only [C.SMap_comp, C.SInvMap_add, C.SInvMap_comp, SInvMap_neg,
      C.add_comp, C.comp_add, C.comp_assoc,
      counit_SMap_SInvMap_comp, counit_SMap_unit_comp,
      unitInv_SInvMap_SMap_comp, SInvMap_fst_inl_comp, SInvMap_snd_inl_comp,
      C.unit_inv, C.comp_id, C.comp_zero, add_zero, comp_neg, neg_comp]
    rw [← C.add_assoc, C.add_neg_cancel, C.zero_add]
  · dsimp only [DiffHom.comp, coneFst, coneInr]
    exact C.fst_inr (C.S A.obj) B.obj
  · refine ⟨C.comp (C.SInvMap (C.inl (C.S A.obj) A.obj))
      (C.comp (C.unit A.obj) (C.snd (C.S A.obj) A.obj)), ?_⟩
    dsimp only [DiffHom.id, DiffHom.zero, coboundary, coneObj]
    rw [sub_zero]
    simp only [C.SMap_comp, C.SMap_id, C.SInvMap_add, C.SInvMap_comp, SInvMap_neg,
      C.add_comp, C.comp_add, C.comp_assoc,
      counit_SMap_SInvMap_comp, counit_SMap_unit_comp,
      SMap_snd_inl_comp, SMap_snd_inr_comp,
      unitInv_SInvMap_SMap_comp, SInvMap_fst_inl_comp, SInvMap_snd_inl_comp,
      unitInv_unit_comp, C.id_comp, C.comp_zero, C.zero_add, add_zero,
      comp_neg, neg_comp, neg_zero]
    rw [C.add_assoc, ← C.add_assoc (C.comp (C.inl _ _) (C.comp A.d _)),
      C.add_neg_cancel, C.zero_add, C.biprod_id]

/-! ### Section 4: Part 2b (TR2 — Rotation of Cone Triangles) -/

private theorem part2b_tr2 (C : AddTransCat) (A B : DiffObj C) (f : DiffHom A B) :
    ∃ (p : DiffHom (coneObj (coneInr f)) (shiftObj A))
      (s : DiffHom (shiftObj A) (coneObj (coneInr f))),
      DiffHom.comp p s = DiffHom.id (shiftObj A) ∧
      Homotopic (DiffHom.comp s p) (DiffHom.id (coneObj (coneInr f))) ∧
      DiffHom.comp p (coneInr (coneInr f)) = coneFst f ∧
      DiffHom.comp (coneFst (coneInr f)) s = DiffHom.neg (shiftHom f) := by
  let X := C.S B.obj
  let Y := C.biprod (C.S A.obj) B.obj
  let p : DiffHom (coneObj (coneInr f)) (shiftObj A) :=
    ⟨C.comp (C.fst (C.S A.obj) B.obj) (C.snd X Y), by
      dsimp only [coneObj, shiftObj, coneInr, X, Y]
      simp only [C.SMap_comp, C.comp_add, C.add_comp, C.comp_assoc,
        SMap_snd_inl_comp, SMap_snd_inr_comp, SMap_fst_inl_comp, SMap_fst_inr_comp,
        C.comp_zero, C.zero_add, add_zero]⟩
  let s : DiffHom (shiftObj A) (coneObj (coneInr f)) :=
    ⟨C.add (C.comp (C.inl X Y) (C.neg (C.SMap f.hom)))
           (C.comp (C.inr X Y) (C.inl (C.S A.obj) B.obj)), by
      dsimp only [coneObj, shiftObj, coneInr, X, Y]
      simp only [C.comp_add, C.add_comp, C.SMap_add, C.SMap_comp, SMap_neg,
        C.comp_assoc, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
        C.fst_inl, C.snd_inl, C.comp_id, C.comp_zero, C.zero_add, add_zero,
        neg_comp, comp_neg, neg_neg, neg_zero]
      have hfc : C.comp (C.SMap B.d) (C.SMap f.hom) =
          C.comp (C.SMap (C.SMap f.hom)) (C.SMap A.d) := by
        rw [← C.SMap_comp, f.comm, C.SMap_comp]
      rw [hfc, C.add_assoc, ← C.add_assoc (C.neg (C.comp (C.SMap (C.inr _ _)) _)),
        C.add_comm (C.neg (C.comp (C.SMap (C.inr _ _)) (C.comp (C.SMap (C.inr _ _)) _))),
        C.add_assoc (C.neg (C.comp (C.SMap (C.inr _ _)) (C.comp (C.SMap (C.inl _ _)) _))),
        neg_add_cancel, add_zero]⟩
  refine ⟨p, s, ?_, ?_, ?_, ?_⟩
  · apply diffHom_ext
    dsimp only [DiffHom.comp, DiffHom.id, shiftObj, coneObj, p, s, X, Y]
    simp only [C.comp_add, C.comp_assoc, snd_inl_comp, snd_inr_comp, C.fst_inl,
      C.comp_zero, C.zero_add]
  · refine ⟨C.neg (C.comp (C.SInvMap (C.inl X Y))
      (C.comp (C.unit B.obj) (C.comp (C.snd (C.S A.obj) B.obj) (C.snd X Y)))), ?_⟩
    rw [coboundary_neg]
    have hsp : C.sub (DiffHom.id (coneObj (coneInr f))).hom (DiffHom.comp s p).hom =
        coboundary (A := coneObj (coneInr f)) (B := coneObj (coneInr f))
          (C.comp (C.SInvMap (C.inl X Y))
            (C.comp (C.unit B.obj) (C.comp (C.snd (C.S A.obj) B.obj) (C.snd X Y)))) := by
      dsimp only [DiffHom.id, DiffHom.comp, coboundary, coneObj, coneInr, shiftObj, p, s, X, Y]
      simp only [C.SMap_comp, C.SInvMap_add, C.SInvMap_comp, SInvMap_neg,
        C.comp_add, C.add_comp, C.comp_assoc,
        counit_SMap_SInvMap_comp, counit_SMap_unit_comp,
        SMap_snd_inl_comp, SMap_snd_inr_comp,
        unitInv_SInvMap_SMap_comp, SInvMap_fst_inl_comp, SInvMap_snd_inl_comp,
        unitInv_unit_comp, C.comp_zero, C.zero_add, add_zero, comp_neg, neg_comp, neg_zero]
      have hcancel : C.add
          (C.comp (C.inl X Y) (C.comp B.d (C.comp (C.snd (C.S A.obj) B.obj) (C.snd X Y))))
          (C.neg (C.comp (C.inl X Y) (C.comp B.d (C.comp (C.snd (C.S A.obj) B.obj) (C.snd X Y))))) =
          C.zero _ _ := C.add_neg_cancel _
      rw [C.add_assoc (C.comp (C.inl X Y) (C.fst X Y)),
        C.add_assoc (C.comp (C.inl X Y) (C.comp (C.SMap f.hom) _)),
        ← C.add_assoc (C.comp (C.inl X Y) (C.comp B.d _)),
        hcancel, C.zero_add]
      have hid : C.id (C.biprod X Y) =
          C.add (C.comp (C.inl X Y) (C.fst X Y))
            (C.add
              (C.comp (C.inr X Y) (C.comp (C.inl (C.S A.obj) B.obj) (C.comp (C.fst (C.S A.obj) B.obj) (C.snd X Y))))
              (C.comp (C.inr X Y) (C.comp (C.inr (C.S A.obj) B.obj) (C.comp (C.snd (C.S A.obj) B.obj) (C.snd X Y))))) := by
        rw [← C.comp_add, ← C.comp_assoc (C.inl _ _), ← C.comp_assoc (C.inr _ _),
          ← C.add_comp, C.biprod_id, C.id_comp, C.biprod_id]
      rw [hid, AddTransCat.sub, neg_add, neg_neg]
      have hrearr : ∀ (a b c d : C.Hom (C.biprod X Y) (C.biprod X Y)),
          C.add (C.add a (C.add b c)) (C.add d (C.neg b)) = C.add a (C.add d c) := fun a b c d => by
        rw [C.add_assoc a, C.add_assoc b, C.add_comm c (C.add d (C.neg b)),
          ← C.add_assoc b (C.add d (C.neg b)) c, C.add_comm d (C.neg b),
          ← C.add_assoc b (C.neg b) d, C.add_neg_cancel, C.zero_add]
      exact hrearr _ _ _ _
    rw [← hsp, neg_sub]
  · apply diffHom_ext
    dsimp only [DiffHom.comp, coneInr, coneFst, coneObj, shiftObj, p, X, Y]
    rw [C.comp_assoc, C.snd_inr, C.comp_id]
  · apply diffHom_ext
    dsimp only [DiffHom.comp, DiffHom.neg, coneFst, shiftHom, shiftObj, coneObj, s, X, Y]
    simp only [C.comp_add, fst_inl_comp, fst_inr_comp, add_zero]

/-! ### Section 5: Part 2c (TR3 — Morphism Completion on Mapping Cones) -/

private theorem part2c_tr3 (C : AddTransCat) (A B A' B' : DiffObj C)
    (f : DiffHom A B) (f' : DiffHom A' B') (u : DiffHom A A') (v : DiffHom B B')
    (hsq : Homotopic (DiffHom.comp v f) (DiffHom.comp f' u)) :
    ∃ w : DiffHom (coneObj f) (coneObj f'),
      DiffHom.comp w (coneInr f) = DiffHom.comp (coneInr f') v ∧
      DiffHom.comp (coneFst f') w = DiffHom.comp (shiftHom u) (coneFst f) := by
  rcases hsq with ⟨η, hη⟩
  dsimp only [DiffHom.comp, coboundary] at hη
  have hvf : C.comp v.hom f.hom =
      C.add (C.comp f'.hom u.hom)
        (C.add (C.comp (C.counit B'.obj) (C.comp (C.SMap η) A.d))
               (C.comp (C.unitInv B'.obj) (C.comp (C.SInvMap B'.d) η))) := by
    have h1 := congrArg (fun x => C.add x (C.comp f'.hom u.hom)) hη
    dsimp only [AddTransCat.sub] at h1
    rw [C.add_assoc, neg_add_cancel, add_zero, C.add_comm _ (C.comp f'.hom u.hom)] at h1
    exact h1
  let w : DiffHom (coneObj f) (coneObj f') :=
    ⟨C.add (C.comp (C.inl (C.S A'.obj) B'.obj) (C.comp (C.SMap u.hom) (C.fst (C.S A.obj) B.obj)))
      (C.add (C.comp (C.inr (C.S A'.obj) B'.obj)
               (C.comp (C.counit B'.obj) (C.comp (C.SMap η) (C.fst (C.S A.obj) B.obj))))
             (C.comp (C.inr (C.S A'.obj) B'.obj) (C.comp v.hom (C.snd (C.S A.obj) B.obj)))), by
      dsimp only [coneObj]
      simp only [C.comp_add, C.add_comp, C.SMap_add, C.SMap_comp, C.comp_assoc,
        fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
        SMap_fst_inl_comp, SMap_fst_inr_comp, SMap_snd_inl_comp, SMap_snd_inr_comp,
        C.comp_zero, C.zero_add, add_zero, neg_comp, comp_neg, neg_zero]
      have h1 : C.comp (C.SMap A'.d) (C.comp (C.SMap u.hom) (C.fst (C.S A.obj) B.obj)) =
          C.comp (C.SMap (C.SMap u.hom)) (C.comp (C.SMap A.d) (C.fst (C.S A.obj) B.obj)) := by
        rw [← C.comp_assoc, ← C.comp_assoc, ← C.SMap_comp, ← C.SMap_comp, u.comm]
      have h3 : C.comp B'.d (C.comp v.hom (C.snd (C.S A.obj) B.obj)) =
          C.comp (C.SMap v.hom) (C.comp B.d (C.snd (C.S A.obj) B.obj)) := by
        rw [← C.comp_assoc, ← C.comp_assoc, v.comm]
      have h2 : C.add
          (C.comp (C.SMap f'.hom) (C.comp (C.SMap u.hom) (C.fst (C.S A.obj) B.obj)))
          (C.comp B'.d (C.comp (C.counit B'.obj) (C.comp (C.SMap η) (C.fst (C.S A.obj) B.obj)))) =
        C.add
          (C.neg (C.comp (C.SMap (C.counit B'.obj)) (C.comp (C.SMap (C.SMap η)) (C.comp (C.SMap A.d) (C.fst (C.S A.obj) B.obj)))))
          (C.comp (C.SMap v.hom) (C.comp (C.SMap f.hom) (C.fst (C.S A.obj) B.obj))) := by
        rw [← C.comp_assoc (C.SMap v.hom), ← C.SMap_comp, hvf]
        simp only [C.SMap_add, C.SMap_comp, C.add_comp, C.comp_assoc, SMap_unitInv]
        rw [← C.comp_assoc B'.d (C.counit B'.obj), C.counit_nat]
        simp only [C.comp_assoc]
        rw [← C.add_assoc, C.add_comm (C.neg _), C.add_assoc (C.comp (C.SMap f'.hom) _),
          C.add_comm (C.comp (C.SMap (C.counit B'.obj)) _),
          C.add_comm (C.comp (C.counit (C.S B'.obj)) _),
          ← C.add_assoc (C.neg _), neg_add_cancel, C.zero_add]
      rw [h1, h3, C.add_assoc (C.neg _),
        ← C.add_assoc (C.comp (C.SMap (C.inr _ _)) (C.comp (C.SMap f'.hom) _)),
        ← C.comp_add (C.SMap (C.inr _ _)), h2,
        C.comp_add (C.SMap (C.inr _ _)), comp_neg, ← C.add_assoc, ← C.add_assoc]⟩
  refine ⟨w, ?_, ?_⟩
  · apply diffHom_ext
    dsimp only [DiffHom.comp, coneInr, coneObj, w]
    simp only [C.add_comp, C.comp_assoc, C.fst_inr, C.snd_inr, C.comp_zero, C.comp_id, C.zero_add]
  · apply diffHom_ext
    dsimp only [DiffHom.comp, coneFst, shiftHom, shiftObj, coneObj, w]
    simp only [C.comp_add, fst_inl_comp, fst_inr_comp, add_zero]

/-! ### Section 6: Part 2d (TR4 — Octahedral Axiom) -/

private theorem part2d_tr4 (C : AddTransCat) (A B D : DiffObj C)
    (f : DiffHom A B) (g : DiffHom B D) :
    ∃ (α : DiffHom (coneObj f) (coneObj (DiffHom.comp g f)))
      (β : DiffHom (coneObj (DiffHom.comp g f)) (coneObj g))
      (φ : DiffHom (coneObj α) (coneObj g))
      (ψ : DiffHom (coneObj g) (coneObj α)),
      DiffHom.comp α (coneInr f) = DiffHom.comp (coneInr (DiffHom.comp g f)) g ∧
      DiffHom.comp (coneFst (DiffHom.comp g f)) α = coneFst f ∧
      DiffHom.comp β (coneInr (DiffHom.comp g f)) = coneInr g ∧
      DiffHom.comp (coneFst g) β = DiffHom.comp (shiftHom f) (coneFst (DiffHom.comp g f)) ∧
      DiffHom.comp φ ψ = DiffHom.id (coneObj g) ∧
      Homotopic (DiffHom.comp ψ φ) (DiffHom.id (coneObj α)) ∧
      DiffHom.comp φ (coneInr α) = β ∧
      DiffHom.comp (coneFst α) ψ = DiffHom.comp (shiftHom (coneInr f)) (coneFst g) := by
  let αh : C.Hom (C.biprod (C.S A.obj) B.obj) (C.biprod (C.S A.obj) D.obj) :=
    C.add (C.comp (C.inl (C.S A.obj) D.obj) (C.fst (C.S A.obj) B.obj))
          (C.comp (C.inr (C.S A.obj) D.obj) (C.comp g.hom (C.snd (C.S A.obj) B.obj)))
  let α : DiffHom (coneObj f) (coneObj (DiffHom.comp g f)) :=
    ⟨αh, by
      dsimp only [coneObj, DiffHom.comp, αh]
      simp only [C.comp_add, C.add_comp, C.SMap_add, C.SMap_comp, C.comp_assoc,
        fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
        SMap_fst_inl_comp, SMap_fst_inr_comp, SMap_snd_inl_comp, SMap_snd_inr_comp,
        C.comp_zero, C.zero_add, add_zero]
      rw [← C.comp_assoc D.d g.hom, g.comm, C.comp_assoc]⟩
  let βh : C.Hom (C.biprod (C.S A.obj) D.obj) (C.biprod (C.S B.obj) D.obj) :=
    C.add (C.comp (C.inl (C.S B.obj) D.obj) (C.comp (C.SMap f.hom) (C.fst (C.S A.obj) D.obj)))
          (C.comp (C.inr (C.S B.obj) D.obj) (C.snd (C.S A.obj) D.obj))
  let β : DiffHom (coneObj (DiffHom.comp g f)) (coneObj g) :=
    ⟨βh, by
      dsimp only [coneObj, DiffHom.comp, βh]
      simp only [C.comp_add, C.add_comp, C.SMap_add, C.SMap_comp, C.comp_assoc,
        fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
        SMap_fst_inl_comp, SMap_fst_inr_comp, SMap_snd_inl_comp, SMap_snd_inr_comp,
        C.comp_zero, C.zero_add, add_zero, neg_comp, comp_neg, neg_zero]
      have hfc : C.comp (C.SMap B.d) (C.SMap f.hom) =
          C.comp (C.SMap (C.SMap f.hom)) (C.SMap A.d) := by
        rw [← C.SMap_comp, f.comm, C.SMap_comp]
      rw [← C.comp_assoc (C.SMap B.d) (C.SMap f.hom), hfc, C.comp_assoc]⟩
  let P := C.S (C.biprod (C.S A.obj) B.obj)
  let Q := C.biprod (C.S A.obj) D.obj
  let df : C.Hom (C.biprod (C.S A.obj) B.obj) (C.S (C.biprod (C.S A.obj) B.obj)) := (coneObj f).d
  let dgf : C.Hom Q (C.S Q) := (coneObj (DiffHom.comp g f)).d
  let dg : C.Hom (C.biprod (C.S B.obj) D.obj) (C.S (C.biprod (C.S B.obj) D.obj)) := (coneObj g).d
  have hβ_raw : C.comp dg βh = C.comp (C.SMap βh) dgf := β.comm
  let φ : DiffHom (coneObj α) (coneObj g) :=
    ⟨C.add (C.comp (C.inl (C.S B.obj) D.obj) (C.comp (C.SMap (C.snd (C.S A.obj) B.obj)) (C.fst P Q)))
           (C.comp βh (C.snd P Q)), by
      change C.comp dg (C.add (C.comp (C.inl (C.S B.obj) D.obj) (C.comp (C.SMap (C.snd (C.S A.obj) B.obj)) (C.fst P Q)))
                              (C.comp βh (C.snd P Q))) =
        C.comp (C.SMap (C.add (C.comp (C.inl (C.S B.obj) D.obj) (C.comp (C.SMap (C.snd (C.S A.obj) B.obj)) (C.fst P Q)))
                              (C.comp βh (C.snd P Q))))
          (C.add
            (C.add (C.comp (C.SMap (C.inl P Q)) (C.comp (C.neg (C.SMap df)) (C.fst P Q)))
              (C.comp (C.SMap (C.inr P Q)) (C.comp (C.SMap αh) (C.fst P Q))))
            (C.comp (C.SMap (C.inr P Q)) (C.comp dgf (C.snd P Q))))
      have hlhs : C.comp dg
          (C.add (C.comp (C.inl (C.S B.obj) D.obj) (C.comp (C.SMap (C.snd (C.S A.obj) B.obj)) (C.fst P Q)))
                 (C.comp βh (C.snd P Q))) =
        C.add
          (C.add
            (C.comp (C.SMap (C.inl (C.S B.obj) D.obj))
              (C.comp (C.neg (C.SMap B.d)) (C.comp (C.SMap (C.snd (C.S A.obj) B.obj)) (C.fst P Q))))
            (C.comp (C.SMap (C.inr (C.S B.obj) D.obj))
              (C.comp (C.SMap g.hom) (C.comp (C.SMap (C.snd (C.S A.obj) B.obj)) (C.fst P Q)))))
          (C.comp (C.SMap βh) (C.comp dgf (C.snd P Q))) := by
        rw [C.comp_add, ← C.comp_assoc dg βh, hβ_raw, C.comp_assoc]
        congr 1
        dsimp only [dg, coneObj]
        simp only [C.add_comp, C.comp_assoc, fst_inl_comp, snd_inl_comp, C.comp_zero, add_zero]
      have hrhs : C.comp
          (C.SMap (C.add (C.comp (C.inl (C.S B.obj) D.obj) (C.comp (C.SMap (C.snd (C.S A.obj) B.obj)) (C.fst P Q)))
                         (C.comp βh (C.snd P Q))))
          (C.add
            (C.add (C.comp (C.SMap (C.inl P Q)) (C.comp (C.neg (C.SMap df)) (C.fst P Q)))
              (C.comp (C.SMap (C.inr P Q)) (C.comp (C.SMap αh) (C.fst P Q))))
            (C.comp (C.SMap (C.inr P Q)) (C.comp dgf (C.snd P Q)))) =
        C.add
          (C.add
            (C.comp (C.SMap (C.inl (C.S B.obj) D.obj))
              (C.comp (C.SMap (C.SMap (C.snd (C.S A.obj) B.obj))) (C.comp (C.neg (C.SMap df)) (C.fst P Q))))
            (C.comp (C.SMap βh) (C.comp (C.SMap αh) (C.fst P Q))))
          (C.comp (C.SMap βh) (C.comp dgf (C.snd P Q))) := by
        dsimp only [P, Q]
        simp only [C.SMap_add, C.SMap_comp, C.add_comp, C.comp_add, C.comp_assoc,
          SMap_fst_inl_comp, SMap_fst_inr_comp, SMap_snd_inl_comp, SMap_snd_inr_comp,
          C.comp_zero, C.zero_add, add_zero]
        rw [← C.add_assoc]
      rw [hlhs, hrhs]
      congr 1
      have hterm1 : C.comp (C.SMap (C.SMap (C.snd (C.S A.obj) B.obj))) (C.neg (C.SMap df)) =
          C.add
            (C.comp (C.neg (C.SMap (C.SMap f.hom))) (C.SMap (C.fst (C.S A.obj) B.obj)))
            (C.comp (C.neg (C.SMap B.d)) (C.SMap (C.snd (C.S A.obj) B.obj))) := by
        dsimp only [df, coneObj]
        rw [comp_neg, ← C.SMap_comp]
        simp only [C.comp_add, SMap_snd_inl_comp, SMap_snd_inr_comp,
          C.zero_add, C.SMap_add, neg_add, C.SMap_comp, neg_comp]
      have hterm2 : C.comp (C.SMap βh) (C.SMap αh) =
          C.add
            (C.comp (C.SMap (C.inl (C.S B.obj) D.obj))
              (C.comp (C.SMap (C.SMap f.hom)) (C.SMap (C.fst (C.S A.obj) B.obj))))
            (C.comp (C.SMap (C.inr (C.S B.obj) D.obj))
              (C.comp (C.SMap g.hom) (C.SMap (C.snd (C.S A.obj) B.obj)))) := by
        rw [← C.SMap_comp]
        have hba : C.comp βh αh =
            C.add (C.comp (C.inl (C.S B.obj) D.obj) (C.comp (C.SMap f.hom) (C.fst (C.S A.obj) B.obj)))
                  (C.comp (C.inr (C.S B.obj) D.obj) (C.comp g.hom (C.snd (C.S A.obj) B.obj))) := by
          dsimp only [αh, βh]
          simp only [C.comp_add, C.add_comp, C.comp_assoc, fst_inl_comp, fst_inr_comp,
            snd_inl_comp, snd_inr_comp, C.comp_zero, C.zero_add, add_zero]
        rw [hba, C.SMap_add, C.SMap_comp, C.SMap_comp, C.SMap_comp, C.SMap_comp]
      rw [← C.comp_assoc (C.SMap (C.SMap (C.snd _ _))), hterm1, C.add_comp,
        C.comp_add (C.SMap (C.inl _ _)), ← C.comp_assoc (C.SMap βh), hterm2, C.add_comp]
      simp only [C.comp_assoc]
      rw [C.add_comm (C.comp (C.SMap (C.inl _ _)) (C.comp (C.neg (C.SMap (C.SMap f.hom))) _)),
        C.add_assoc, ← C.add_assoc (C.comp (C.SMap (C.inl _ _)) (C.comp (C.neg (C.SMap (C.SMap f.hom))) _)),
        ← C.comp_add (C.SMap (C.inl _ _)), ← C.add_comp,
        neg_add_cancel, C.zero_comp, C.comp_zero, C.zero_add]⟩
  let ψ : DiffHom (coneObj g) (coneObj α) :=
    ⟨C.add (C.comp (C.inl P Q) (C.comp (C.SMap (C.inr (C.S A.obj) B.obj)) (C.fst (C.S B.obj) D.obj)))
           (C.comp (C.inr P Q) (C.comp (C.inr (C.S A.obj) D.obj) (C.snd (C.S B.obj) D.obj))), by
      change C.comp
          (C.add
            (C.add (C.comp (C.SMap (C.inl P Q)) (C.comp (C.neg (C.SMap df)) (C.fst P Q)))
              (C.comp (C.SMap (C.inr P Q)) (C.comp (C.SMap αh) (C.fst P Q))))
            (C.comp (C.SMap (C.inr P Q)) (C.comp dgf (C.snd P Q))))
          (C.add (C.comp (C.inl P Q) (C.comp (C.SMap (C.inr (C.S A.obj) B.obj)) (C.fst (C.S B.obj) D.obj)))
                 (C.comp (C.inr P Q) (C.comp (C.inr (C.S A.obj) D.obj) (C.snd (C.S B.obj) D.obj)))) =
        C.comp
          (C.SMap (C.add (C.comp (C.inl P Q) (C.comp (C.SMap (C.inr (C.S A.obj) B.obj)) (C.fst (C.S B.obj) D.obj)))
                         (C.comp (C.inr P Q) (C.comp (C.inr (C.S A.obj) D.obj) (C.snd (C.S B.obj) D.obj)))))
          dg
      have hlhs : C.comp
          (C.add
            (C.add (C.comp (C.SMap (C.inl P Q)) (C.comp (C.neg (C.SMap df)) (C.fst P Q)))
              (C.comp (C.SMap (C.inr P Q)) (C.comp (C.SMap αh) (C.fst P Q))))
            (C.comp (C.SMap (C.inr P Q)) (C.comp dgf (C.snd P Q))))
          (C.add (C.comp (C.inl P Q) (C.comp (C.SMap (C.inr (C.S A.obj) B.obj)) (C.fst (C.S B.obj) D.obj)))
                 (C.comp (C.inr P Q) (C.comp (C.inr (C.S A.obj) D.obj) (C.snd (C.S B.obj) D.obj)))) =
        C.add
          (C.add
            (C.comp (C.SMap (C.inl P Q))
              (C.comp (C.neg (C.SMap df)) (C.comp (C.SMap (C.inr (C.S A.obj) B.obj)) (C.fst (C.S B.obj) D.obj))))
            (C.comp (C.SMap (C.inr P Q))
              (C.comp (C.SMap αh) (C.comp (C.SMap (C.inr (C.S A.obj) B.obj)) (C.fst (C.S B.obj) D.obj)))))
          (C.comp (C.SMap (C.inr P Q))
            (C.comp dgf (C.comp (C.inr (C.S A.obj) D.obj) (C.snd (C.S B.obj) D.obj)))) := by
        dsimp only [P, Q]
        simp only [C.comp_add, C.add_comp, C.comp_assoc, fst_inl_comp, fst_inr_comp,
          snd_inl_comp, snd_inr_comp, C.comp_zero, C.zero_add, add_zero]
      have hrhs : C.comp
          (C.SMap (C.add (C.comp (C.inl P Q) (C.comp (C.SMap (C.inr (C.S A.obj) B.obj)) (C.fst (C.S B.obj) D.obj)))
                         (C.comp (C.inr P Q) (C.comp (C.inr (C.S A.obj) D.obj) (C.snd (C.S B.obj) D.obj)))))
          dg =
        C.add
          (C.add
            (C.comp (C.SMap (C.inl P Q))
              (C.comp (C.SMap (C.SMap (C.inr (C.S A.obj) B.obj))) (C.comp (C.neg (C.SMap B.d)) (C.fst (C.S B.obj) D.obj))))
            (C.comp (C.SMap (C.inr P Q))
              (C.comp (C.SMap (C.inr (C.S A.obj) D.obj)) (C.comp (C.SMap g.hom) (C.fst (C.S B.obj) D.obj)))))
          (C.comp (C.SMap (C.inr P Q))
            (C.comp (C.SMap (C.inr (C.S A.obj) D.obj)) (C.comp D.d (C.snd (C.S B.obj) D.obj)))) := by
        dsimp only [dg, coneObj]
        simp only [C.SMap_add, C.SMap_comp, C.add_comp, C.comp_add, C.comp_assoc,
          SMap_fst_inl_comp, SMap_fst_inr_comp, SMap_snd_inl_comp, SMap_snd_inr_comp,
          C.comp_zero, C.zero_add, add_zero]
        rw [← C.add_assoc]
      rw [hlhs, hrhs]
      congr 1
      · congr 1
        · congr 1
          have hcinr : C.comp df (C.inr (C.S A.obj) B.obj) =
              C.comp (C.SMap (C.inr (C.S A.obj) B.obj)) B.d := (coneInr f).comm
          rw [← C.comp_assoc (C.neg (C.SMap df)), neg_comp, ← C.SMap_comp,
            hcinr, C.SMap_comp, ← comp_neg, C.comp_assoc]
        · congr 1
          have hαinr : C.comp αh (C.inr (C.S A.obj) B.obj) =
              C.comp (C.inr (C.S A.obj) D.obj) g.hom := by
            dsimp only [αh]
            simp only [C.add_comp, C.comp_assoc, C.fst_inr, C.snd_inr, C.comp_zero, C.comp_id, C.zero_add]
          rw [← C.comp_assoc (C.SMap αh), ← C.SMap_comp, hαinr, C.SMap_comp, C.comp_assoc]
      · congr 1
        have hcinrgf : C.comp dgf (C.inr (C.S A.obj) D.obj) =
            C.comp (C.SMap (C.inr (C.S A.obj) D.obj)) D.d := (coneInr (DiffHom.comp g f)).comm
        rw [← C.comp_assoc dgf, hcinrgf, C.comp_assoc]⟩
  refine ⟨α, β, φ, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply diffHom_ext
    dsimp only [DiffHom.comp, coneInr, coneObj, α, αh]
    simp only [C.add_comp, C.comp_assoc, C.fst_inr, C.snd_inr, C.comp_zero, C.comp_id, C.zero_add]
  · apply diffHom_ext
    dsimp only [DiffHom.comp, coneFst, coneObj, shiftObj, α, αh]
    simp only [C.comp_add, fst_inl_comp, fst_inr_comp, add_zero]
  · apply diffHom_ext
    dsimp only [DiffHom.comp, coneInr, coneObj, β, βh]
    simp only [C.add_comp, C.comp_assoc, C.fst_inr, C.snd_inr, C.comp_zero, C.comp_id, C.zero_add]
  · apply diffHom_ext
    dsimp only [DiffHom.comp, coneFst, shiftHom, shiftObj, coneObj, β, βh]
    simp only [C.comp_add, fst_inl_comp, fst_inr_comp, add_zero]
  · apply diffHom_ext
    dsimp only [DiffHom.comp, DiffHom.id, coneObj, φ, ψ, βh, P, Q]
    simp only [C.comp_add, C.add_comp, C.comp_assoc,
      fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
      SMap_snd_inr_comp, C.comp_zero, C.zero_add, add_zero, C.biprod_id]
  · let ηh : C.Hom (C.biprod P Q) (C.SInv (C.biprod P Q)) :=
      C.comp (C.SInvMap (C.inl P Q))
        (C.comp (C.SInvMap (C.SMap (C.inl (C.S A.obj) B.obj)))
          (C.comp (C.unit (C.S A.obj)) (C.comp (C.fst (C.S A.obj) D.obj) (C.snd P Q))))
    refine ⟨C.neg ηh, ?_⟩
    have hψφ : C.sub (DiffHom.id (coneObj α)).hom (DiffHom.comp ψ φ).hom =
        coboundary (A := coneObj α) (B := coneObj α) ηh := by
      have ht1 : C.comp (C.counit (C.biprod P Q))
          (C.comp (C.SMap ηh)
            (C.add
              (C.add (C.comp (C.SMap (C.inl P Q)) (C.comp (C.neg (C.SMap df)) (C.fst P Q)))
                (C.comp (C.SMap (C.inr P Q)) (C.comp (C.SMap αh) (C.fst P Q))))
              (C.comp (C.SMap (C.inr P Q)) (C.comp dgf (C.snd P Q))))) =
          C.add
            (C.comp (C.inl P Q)
              (C.comp (C.SMap (C.inl (C.S A.obj) B.obj)) (C.comp (C.SMap (C.fst (C.S A.obj) B.obj)) (C.fst P Q))))
            (C.comp (C.inl P Q)
              (C.comp (C.SMap (C.inl (C.S A.obj) B.obj))
                (C.comp (C.neg (C.SMap A.d)) (C.comp (C.fst (C.S A.obj) D.obj) (C.snd P Q))))) := by
        dsimp only [ηh, dgf, coneObj, αh, P, Q]
        simp only [C.SMap_add, C.SMap_comp, C.comp_add, C.add_comp, C.comp_assoc,
          counit_SMap_SInvMap_comp, counit_SMap_unit_comp,
          SMap_snd_inl_comp, SMap_snd_inr_comp, SMap_fst_inl_comp, SMap_fst_inr_comp,
          C.comp_zero, C.zero_add, add_zero]
      have ht2 : C.comp (C.unitInv (C.biprod P Q))
          (C.comp
            (C.SInvMap
              (C.add
                (C.add (C.comp (C.SMap (C.inl P Q)) (C.comp (C.neg (C.SMap df)) (C.fst P Q)))
                  (C.comp (C.SMap (C.inr P Q)) (C.comp (C.SMap αh) (C.fst P Q))))
                (C.comp (C.SMap (C.inr P Q)) (C.comp dgf (C.snd P Q)))))
            ηh) =
          C.add
            (C.add
              (C.comp (C.inl P Q)
                (C.comp (C.SMap (C.inl (C.S A.obj) B.obj))
                  (C.comp (C.SMap A.d) (C.comp (C.fst (C.S A.obj) D.obj) (C.snd P Q)))))
              (C.comp (C.inl P Q)
                (C.comp (C.SMap (C.inr (C.S A.obj) B.obj))
                  (C.comp (C.neg (C.SMap f.hom)) (C.comp (C.fst (C.S A.obj) D.obj) (C.snd P Q))))))
            (C.comp (C.inr P Q)
              (C.comp (C.inl (C.S A.obj) D.obj) (C.comp (C.fst (C.S A.obj) D.obj) (C.snd P Q)))) := by
        dsimp only [ηh, P, Q]
        simp only [C.SInvMap_add, C.SInvMap_comp, SInvMap_neg,
          C.add_comp, C.comp_add, C.comp_assoc,
          unitInv_SInvMap_SMap_comp, SInvMap_fst_inl_comp, SInvMap_snd_inl_comp,
          unitInv_unit_comp, C.comp_zero, add_zero, comp_neg, neg_comp]
        have hcone_inl : C.comp df (C.inl (C.S A.obj) B.obj) =
            C.add (C.comp (C.SMap (C.inl (C.S A.obj) B.obj)) (C.neg (C.SMap A.d)))
                  (C.comp (C.SMap (C.inr (C.S A.obj) B.obj)) (C.SMap f.hom)) := by
          dsimp only [df, coneObj]
          simp only [C.add_comp, C.comp_assoc, C.fst_inl, C.snd_inl, C.comp_id, C.comp_zero, add_zero]
        have hα_inl : C.comp αh (C.inl (C.S A.obj) B.obj) = C.inl (C.S A.obj) D.obj := by
          dsimp only [αh]
          simp only [C.add_comp, C.comp_assoc, C.fst_inl, C.snd_inl, C.comp_id, C.comp_zero, add_zero]
        rw [← C.comp_assoc df, hcone_inl,
          ← C.comp_assoc αh, hα_inl,
          C.add_comp, C.comp_add (C.inl _ _), neg_add]
        simp only [comp_neg, neg_comp, neg_neg, C.comp_assoc]
      change C.sub (DiffHom.id (coneObj α)).hom (DiffHom.comp ψ φ).hom =
        C.add
          (C.comp (C.counit (C.biprod P Q))
            (C.comp (C.SMap ηh)
              (C.add
                (C.add (C.comp (C.SMap (C.inl P Q)) (C.comp (C.neg (C.SMap df)) (C.fst P Q)))
                  (C.comp (C.SMap (C.inr P Q)) (C.comp (C.SMap αh) (C.fst P Q))))
                (C.comp (C.SMap (C.inr P Q)) (C.comp dgf (C.snd P Q))))))
          (C.comp (C.unitInv (C.biprod P Q))
            (C.comp
              (C.SInvMap
                (C.add
                  (C.add (C.comp (C.SMap (C.inl P Q)) (C.comp (C.neg (C.SMap df)) (C.fst P Q)))
                    (C.comp (C.SMap (C.inr P Q)) (C.comp (C.SMap αh) (C.fst P Q))))
                  (C.comp (C.SMap (C.inr P Q)) (C.comp dgf (C.snd P Q)))))
              ηh))
      rw [ht1, ht2]
      have hcancel : C.add
          (C.comp (C.inl P Q)
            (C.comp (C.SMap (C.inl (C.S A.obj) B.obj))
              (C.comp (C.neg (C.SMap A.d)) (C.comp (C.fst (C.S A.obj) D.obj) (C.snd P Q)))))
          (C.comp (C.inl P Q)
            (C.comp (C.SMap (C.inl (C.S A.obj) B.obj))
              (C.comp (C.SMap A.d) (C.comp (C.fst (C.S A.obj) D.obj) (C.snd P Q))))) =
          C.zero _ _ := by
        rw [← C.comp_add, ← C.comp_add, ← C.add_comp, neg_add_cancel, C.zero_comp,
          C.comp_zero, C.comp_zero]
      rw [C.add_assoc, ← C.add_assoc (C.comp (C.inl P Q) (C.comp (C.SMap (C.inl _ _)) (C.comp (C.neg (C.SMap A.d)) _))),
        ← C.add_assoc (C.comp (C.inl P Q) (C.comp (C.SMap (C.inl _ _)) (C.comp (C.neg (C.SMap A.d)) _))),
        hcancel, C.zero_add]
      have hid : (DiffHom.id (coneObj α)).hom =
          C.add
            (C.add
              (C.comp (C.inl P Q)
                (C.comp (C.SMap (C.inl (C.S A.obj) B.obj)) (C.comp (C.SMap (C.fst (C.S A.obj) B.obj)) (C.fst P Q))))
              (C.comp (C.inl P Q)
                (C.comp (C.SMap (C.inr (C.S A.obj) B.obj)) (C.comp (C.SMap (C.snd (C.S A.obj) B.obj)) (C.fst P Q)))))
            (C.add
              (C.comp (C.inr P Q)
                (C.comp (C.inl (C.S A.obj) D.obj) (C.comp (C.fst (C.S A.obj) D.obj) (C.snd P Q))))
              (C.comp (C.inr P Q)
                (C.comp (C.inr (C.S A.obj) D.obj) (C.comp (C.snd (C.S A.obj) D.obj) (C.snd P Q))))) := by
        dsimp only [DiffHom.id, coneObj, P, Q]
        rw [← C.comp_add (C.inl P Q),
          ← C.comp_assoc (C.SMap (C.inl _ _)), ← C.comp_assoc (C.SMap (C.inr _ _)),
          ← C.add_comp _ _ (C.fst P Q),
          ← C.SMap_comp, ← C.SMap_comp, ← C.SMap_add, C.biprod_id, C.SMap_id, C.id_comp,
          ← C.comp_add (C.inr P Q),
          ← C.comp_assoc (C.inl _ _), ← C.comp_assoc (C.inr _ _),
          ← C.add_comp _ _ (C.snd P Q), C.biprod_id, C.id_comp,
          C.biprod_id]
      have hcomp : (DiffHom.comp ψ φ).hom =
          C.add
            (C.comp (C.inl P Q)
              (C.comp (C.SMap (C.inr (C.S A.obj) B.obj)) (C.comp (C.SMap (C.snd (C.S A.obj) B.obj)) (C.fst P Q))))
            (C.add
              (C.comp (C.inl P Q)
                (C.comp (C.SMap (C.inr (C.S A.obj) B.obj))
                  (C.comp (C.SMap f.hom) (C.comp (C.fst (C.S A.obj) D.obj) (C.snd P Q)))))
              (C.comp (C.inr P Q)
                (C.comp (C.inr (C.S A.obj) D.obj) (C.comp (C.snd (C.S A.obj) D.obj) (C.snd P Q))))) := by
        dsimp only [DiffHom.comp, coneObj, ψ, φ, βh, P, Q]
        simp only [C.comp_add, C.add_comp, C.comp_assoc,
          fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
          C.comp_zero, C.zero_add, add_zero]
      rw [hid, hcomp]
      dsimp only [AddTransCat.sub, coneObj]
      rw [neg_add, neg_add,
        neg_comp (C.SMap f.hom), comp_neg (C.SMap (C.inr _ _)), comp_neg (C.inl P Q)]
      have hrearr : ∀ (a b c d e : C.Hom (C.biprod P Q) (C.biprod P Q)),
          C.add (C.add (C.add a b) (C.add c d)) (C.add (C.neg b) (C.add e (C.neg d))) =
            C.add a (C.add e c) := fun a b c d e => by
        have h1 : C.add (C.add c d) (C.add e (C.neg d)) = C.add e c := by
          rw [C.add_comm c d, C.add_assoc d c, C.add_comm e (C.neg d),
            ← C.add_assoc c (C.neg d) e, C.add_comm c (C.neg d),
            C.add_assoc (C.neg d) c e, ← C.add_assoc d (C.neg d),
            C.add_neg_cancel, C.zero_add, C.add_comm]
        rw [C.add_assoc a b, C.add_assoc a,
          C.add_assoc b (C.add c d),
          C.add_comm (C.add c d) (C.add (C.neg b) (C.add e (C.neg d))),
          C.add_assoc (C.neg b) (C.add e (C.neg d)) (C.add c d),
          ← C.add_assoc b (C.neg b), C.add_neg_cancel, C.zero_add,
          C.add_comm (C.add e (C.neg d)), h1]
      exact hrearr _ _ _ _ _
    have hcb : coboundary (A := coneObj α) (B := coneObj α) (C.neg ηh) =
        C.neg (coboundary (A := coneObj α) (B := coneObj α) ηh) :=
      coboundary_neg (A := coneObj α) (B := coneObj α) ηh
    rw [hcb, ← hψφ, neg_sub]
  · apply diffHom_ext
    dsimp only [DiffHom.comp, coneInr, coneObj, φ, β, P, Q]
    simp only [C.add_comp, C.comp_assoc, C.fst_inr, C.snd_inr, C.comp_zero, C.comp_id, C.zero_add]
  · apply diffHom_ext
    dsimp only [DiffHom.comp, coneFst, shiftHom, shiftObj, coneInr, coneObj, ψ, P, Q]
    simp only [C.comp_add, fst_inl_comp, fst_inr_comp, add_zero]

/-! ### Section 7: Part 3a (Curvature Naturality & Complex Closure) -/

private theorem part3a_curvature (C : AddTransCat) (A B : DiffObj C) (f : DiffHom A B) :
    C.comp (C.SMap (C.SMap f.hom)) (curvHom A) = C.comp (curvHom B) f.hom ∧
    (IsComplex A → IsComplex (shiftObj A)) ∧
    (IsComplex A → IsComplex B → IsComplex (coneObj f)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [curvHom]
    rw [← C.comp_assoc, ← C.SMap_comp, ← f.comm, C.SMap_comp, C.comp_assoc, ← f.comm, ← C.comp_assoc]
  · intro hA
    dsimp only [IsComplex, curvHom, shiftObj] at hA ⊢
    rw [SMap_neg, neg_comp, comp_neg, neg_neg, ← C.SMap_comp, hA, SMap_zero]
  · intro hA hB
    dsimp only [IsComplex, curvHom, coneObj] at hA hB ⊢
    simp only [C.SMap_add, C.SMap_comp, C.add_comp, C.comp_add, C.comp_assoc,
      SMap_fst_inl_comp, SMap_fst_inr_comp, SMap_snd_inl_comp, SMap_snd_inr_comp,
      C.comp_zero, C.zero_add, add_zero]
    have ht1 : C.comp (C.SMap (C.neg (C.SMap A.d))) (C.comp (C.neg (C.SMap A.d)) (C.fst (C.S A.obj) B.obj)) =
        C.zero _ _ := by
      rw [← C.comp_assoc, SMap_neg, neg_comp, comp_neg, neg_neg, ← C.SMap_comp, hA, SMap_zero, C.zero_comp]
    have ht23 : C.add
        (C.comp (C.SMap (C.SMap (C.inr (C.S A.obj) B.obj)))
          (C.comp (C.SMap (C.SMap f.hom)) (C.comp (C.neg (C.SMap A.d)) (C.fst (C.S A.obj) B.obj))))
        (C.add
          (C.comp (C.SMap (C.SMap (C.inr (C.S A.obj) B.obj)))
            (C.comp (C.SMap B.d) (C.comp (C.SMap f.hom) (C.fst (C.S A.obj) B.obj))))
          (C.comp (C.SMap (C.SMap (C.inr (C.S A.obj) B.obj)))
            (C.comp (C.SMap B.d) (C.comp B.d (C.snd (C.S A.obj) B.obj))))) =
        C.zero _ _ := by
      rw [← C.comp_assoc (C.SMap B.d) B.d, hB, C.zero_comp, C.comp_zero, add_zero,
        ← C.comp_add (C.SMap (C.SMap (C.inr _ _))),
        ← C.comp_assoc (C.SMap (C.SMap f.hom)), ← C.comp_assoc (C.SMap B.d),
        ← C.add_comp, comp_neg, ← C.SMap_comp, ← C.SMap_comp, ← f.comm,
        neg_add_cancel, C.zero_comp, C.comp_zero]
    rw [ht1, C.comp_zero, C.zero_add]
    exact ht23

end Algebra

/-! ### Section 8: Part 3b (Strict Non-Flat Separation via `(ℤ, id)` in `AddTransCat`) -/

private structure AddMap (m n : Nat) where
  fn : (Fin m → Int) → (Fin n → Int)
  map_add : ∀ x y, fn (fun i => x i + y i) = fun j => fn x j + fn y j

private theorem addMap_ext {m n : Nat} {f g : AddMap m n}
    (h : ∀ x j, f.fn x j = g.fn x j) : f = g := by
  cases f; cases g
  simp only [AddMap.mk.injEq]
  funext x j
  exact h x j

private theorem addMap_zero {m n : Nat} (f : AddMap m n) :
    f.fn (fun _ => 0) = fun _ => 0 := by
  have h := f.map_add (fun _ => 0) (fun _ => 0)
  funext j
  have hj := congrFun h j
  change f.fn (fun _ => 0) j = f.fn (fun _ => 0) j + f.fn (fun _ => 0) j at hj
  omega

private def intCat : AddTransCat where
  Obj := Nat
  Hom := AddMap
  id := fun _ => ⟨fun x => x, fun _ _ => rfl⟩
  comp := fun g f => ⟨fun x => g.fn (f.fn x), fun x y => by rw [f.map_add, g.map_add]⟩
  comp_id := fun _ => rfl
  id_comp := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  zero := fun _ _ => ⟨fun _ _ => 0, fun _ _ => by funext _; rfl⟩
  add := fun f g => ⟨fun x j => f.fn x j + g.fn x j, fun x y => by
    funext j; rw [f.map_add, g.map_add]; dsimp only; omega⟩
  neg := fun f => ⟨fun x j => -f.fn x j, fun x y => by
    funext j; rw [f.map_add]; dsimp only; omega⟩
  add_assoc := fun _ _ _ => addMap_ext fun _ _ => by dsimp only; omega
  add_comm := fun _ _ => addMap_ext fun _ _ => by dsimp only; omega
  zero_add := fun _ => addMap_ext fun _ _ => by dsimp only; omega
  add_neg_cancel := fun _ => addMap_ext fun _ _ => by dsimp only; omega
  comp_zero := fun g => addMap_ext fun _ j => congrFun (addMap_zero g) j
  zero_comp := fun _ => rfl
  comp_add := fun g f₁ f₂ => addMap_ext fun x j => congrFun (g.map_add (f₁.fn x) (f₂.fn x)) j
  add_comp := fun _ _ _ => rfl
  biprod := fun m n => m + n
  inl := fun m _ => ⟨fun x k => if h : k.val < m then x ⟨k.val, h⟩ else 0, fun x y => by
    funext k; dsimp only; split <;> omega⟩
  inr := fun m _ => ⟨fun y k => if h : k.val < m then 0 else y ⟨k.val - m, by omega⟩, fun x y => by
    funext k; dsimp only; split <;> omega⟩
  fst := fun m _ => ⟨fun z i => z ⟨i.val, by omega⟩, fun _ _ => rfl⟩
  snd := fun m _ => ⟨fun z j => z ⟨m + j.val, by omega⟩, fun _ _ => rfl⟩
  fst_inl := fun _ _ => addMap_ext fun _ i => by
    dsimp only; rw [dif_pos i.isLt]
  snd_inr := fun m _ => addMap_ext fun y j => by
    dsimp only
    have hnot : ¬ (m + j.val < m) := by omega
    rw [dif_neg hnot]
    have hsub : m + j.val - m = j.val := by omega
    have hfin : (⟨m + j.val - m, by omega⟩ : Fin _) = j := Fin.ext hsub
    rw [hfin]
  fst_inr := fun _ _ => addMap_ext fun _ i => by
    dsimp only; rw [dif_pos i.isLt]
  snd_inl := fun m _ => addMap_ext fun _ j => by
    dsimp only
    have hnot : ¬ (m + j.val < m) := by omega
    rw [dif_neg hnot]
  biprod_id := fun m _ => addMap_ext fun z k => by
    dsimp only
    by_cases hk : k.val < m
    · rw [dif_pos hk, dif_pos hk]
      have hfin : (⟨k.val, by omega⟩ : Fin _) = k := Fin.ext rfl
      rw [hfin]; omega
    · rw [dif_neg hk, dif_neg hk]
      have hadd : m + (k.val - m) = k.val := by omega
      have hfin : (⟨m + (k.val - m), by omega⟩ : Fin _) = k := Fin.ext hadd
      rw [hfin]; omega
  S := fun n => n
  SMap := fun f => f
  SMap_id := fun _ => rfl
  SMap_comp := fun _ _ => rfl
  SMap_add := fun _ _ => rfl
  SInv := fun n => n
  SInvMap := fun f => f
  SInvMap_id := fun _ => rfl
  SInvMap_comp := fun _ _ => rfl
  SInvMap_add := fun _ _ => rfl
  counit := fun _ => ⟨fun x => x, fun _ _ => rfl⟩
  counitInv := fun _ => ⟨fun x => x, fun _ _ => rfl⟩
  counit_inv := fun _ => rfl
  inv_counit := fun _ => rfl
  counit_nat := fun _ => rfl
  unit := fun _ => ⟨fun x => x, fun _ _ => rfl⟩
  unitInv := fun _ => ⟨fun x => x, fun _ _ => rfl⟩
  unit_inv := fun _ => rfl
  inv_unit := fun _ => rfl
  unit_nat := fun _ => rfl
  triangle_S := fun _ => rfl
  triangle_SInv := fun _ => rfl

private theorem part3b_separation :
    ∃ (C : AddTransCat) (A : DiffObj C),
      ¬ IsComplex A ∧
      ¬ Homotopic (DiffHom.id A) (DiffHom.zero A A) ∧
      ∀ B : DiffObj C, IsComplex B → ¬ HomotopyEquiv A B := by
  let A : DiffObj intCat := ⟨(1 : Nat), intCat.id (1 : Nat)⟩
  have hnot_hom : ¬ Homotopic (DiffHom.id A) (DiffHom.zero A A) := by
    rintro ⟨η, hη⟩
    dsimp only [intCat, AddTransCat.sub, DiffHom.id, DiffHom.zero, coboundary, A] at hη
    have hval := congrArg (fun m => m.fn (fun _ => (1 : Int)) ⟨0, by decide⟩) hη
    dsimp only at hval
    omega
  refine ⟨intCat, A, ?_, hnot_hom, ?_⟩
  · intro hc
    dsimp only [IsComplex, intCat, curvHom, A] at hc
    have hval := congrArg (fun m => m.fn (fun _ => (1 : Int)) ⟨0, by decide⟩) hc
    dsimp only at hval
    omega
  · intro B hB ⟨f, g, hgf, _⟩
    have hgf_curv : Homotopic (DiffHom.comp g f) (DiffHom.zero A A) := by
      have hnat := (part3a_curvature intCat A B f).1
      have h0 : (DiffHom.comp g f).hom = (DiffHom.zero A A).hom := by
        dsimp only [DiffHom.comp, DiffHom.zero]
        have hf0 : intCat.comp (curvHom B) f.hom = intCat.zero A.obj B.obj := by
          rw [hB, intCat.zero_comp]; rfl
        have hf1 : f.hom = intCat.zero A.obj B.obj :=
          Eq.trans (rfl : f.hom = intCat.comp (intCat.SMap (intCat.SMap f.hom)) (curvHom A))
            (Eq.trans hnat hf0)
        rw [hf1, intCat.comp_zero]
      have heq : DiffHom.comp g f = DiffHom.zero A A := diffHom_ext h0
      rw [heq]
      exact homotopic_refl _
    exact hnot_hom (homotopic_trans (homotopic_symm hgf) hgf_curv)

end OMA.P_mo_459529

theorem OMA.solution : type_of% @OMA.S_mo_459529.main :=
  ⟨OMA.P_mo_459529.part1a_curv_obstruction,
   fun _ =>
     ⟨fun _ _ => OMA.P_mo_459529.homotopic_refl,
      fun _ _ _ _ => OMA.P_mo_459529.homotopic_symm,
      fun _ _ _ _ _ => OMA.P_mo_459529.homotopic_trans,
      fun _ _ _ _ _ _ => OMA.P_mo_459529.homotopic_add,
      fun _ _ _ _ => OMA.P_mo_459529.homotopic_shift,
      fun _ _ _ _ _ => OMA.P_mo_459529.homotopic_comp_left,
      fun _ _ _ v _ _ => OMA.P_mo_459529.homotopic_comp_right v⟩,
   OMA.P_mo_459529.part2a_tr1,
   OMA.P_mo_459529.part2b_tr2,
   OMA.P_mo_459529.part2c_tr3,
   OMA.P_mo_459529.part2d_tr4,
   OMA.P_mo_459529.part3a_curvature,
   OMA.P_mo_459529.part3b_separation⟩
