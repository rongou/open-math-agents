import OMAStatements.S_mo_312148

namespace OMA.P_mo_312148

open OMA.S_mo_312148

universe u v

/-! ### Part 1: Finitely Supported Measures Monad on Set & `Set^{H_R} ≅ CommSemimod_R` -/

private theorem evalList_append {R : CommSemiring.{u}} {X : Type u} (M : CommSemimodule.{u} R)
    (f : X → M.Carrier) : ∀ l₁ l₂,
    evalList M f (l₁ ++ l₂) = M.add (evalList M f l₁) (evalList M f l₂)
  | [], l₂ => (M.zero_add _).symm
  | (_, _) :: xs, l₂ => by
      simp only [List.cons_append, evalList, evalList_append M f xs l₂, M.add_assoc]

private theorem evalList_map_smul {R : CommSemiring.{u}} {X : Type u} (M : CommSemimodule.{u} R)
    (f : X → M.Carrier) (r : R.Carrier) : ∀ l,
    evalList M f (l.map (fun p => (R.mul r p.1, p.2))) = M.smul r (evalList M f l)
  | [] => (M.smul_zero r).symm
  | (_, _) :: xs => by
      simp only [List.map_cons, evalList, evalList_map_smul M f r xs, M.mul_smul, M.smul_add]

private theorem evalList_hom {R : CommSemiring.{u}} {X : Type u} {M N : CommSemimodule.{u} R}
    (h : SemimodHom M N) (f : X → M.Carrier) : ∀ l,
    h.toFun (evalList M f l) = evalList N (fun x => h.toFun (f x)) l
  | [] => h.map_zero
  | (r, x) :: xs => by
      simp only [evalList, h.map_add, h.map_smul, evalList_hom h f xs]

private def measEvalHom {R : CommSemiring.{u}} {X : Type u} (M : CommSemimodule.{u} R)
    (f : X → M.Carrier) : SemimodHom (freeSemimodule R X) M where
  toFun := measEval M f
  map_zero := rfl
  map_add := fun x y => Quotient.inductionOn₂ x y (fun l₁ l₂ => evalList_append M f l₁ l₂)
  map_smul := fun r x => Quotient.inductionOn x (fun l => evalList_map_smul M f r l)

private theorem measEval_add {R : CommSemiring.{u}} {X : Type u} (M : CommSemimodule.{u} R)
    (f : X → M.Carrier) (μ₁ μ₂ : FinSuppMeas R X) :
    measEval M f (measAdd μ₁ μ₂) = M.add (measEval M f μ₁) (measEval M f μ₂) :=
  Quotient.inductionOn₂ μ₁ μ₂ (fun l₁ l₂ => evalList_append M f l₁ l₂)

private theorem measEval_smul {R : CommSemiring.{u}} {X : Type u} (M : CommSemimodule.{u} R)
    (f : X → M.Carrier) (r : R.Carrier) (μ : FinSuppMeas R X) :
    measEval M f (measSmul r μ) = M.smul r (measEval M f μ) :=
  Quotient.inductionOn μ (fun l => evalList_map_smul M f r l)

private theorem measBind_add {R : CommSemiring.{u}} {X Y : Type u}
    (μ₁ μ₂ : FinSuppMeas R X) (k : X → FinSuppMeas R Y) :
    measBind (measAdd μ₁ μ₂) k = measAdd (measBind μ₁ k) (measBind μ₂ k) :=
  measEval_add (freeSemimodule R Y) k μ₁ μ₂

private theorem measBind_smul {R : CommSemiring.{u}} {X Y : Type u}
    (r : R.Carrier) (μ : FinSuppMeas R X) (k : X → FinSuppMeas R Y) :
    measBind (measSmul r μ) k = measSmul r (measBind μ k) :=
  measEval_smul (freeSemimodule R Y) k r μ

private theorem measEval_dirac {R : CommSemiring.{u}} {X : Type u} (M : CommSemimodule.{u} R)
    (f : X → M.Carrier) (x : X) :
    measEval M f (dirac x) = f x := by
  change M.add (M.smul R.one (f x)) M.zero = f x
  rw [M.one_smul, M.add_comm, M.zero_add]

private theorem evalList_free_dirac {R : CommSemiring.{u}} {X : Type u} :
    ∀ l : List (R.Carrier × X),
      evalList (freeSemimodule R X) dirac l = Quotient.mk (measSetoid R X) l
  | [] => rfl
  | (r, x) :: xs => by
      simp only [evalList, evalList_free_dirac xs]
      apply Quotient.sound
      intro M f
      have hr : R.mul r R.one = r := by rw [R.mul_comm, R.one_mul]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalList, hr]

private theorem measBind_dirac_left {R : CommSemiring.{u}} {X Y : Type u}
    (x : X) (k : X → FinSuppMeas R Y) :
    measBind (dirac x) k = k x :=
  measEval_dirac (freeSemimodule R Y) k x

private theorem measBind_dirac_right {R : CommSemiring.{u}} {X : Type u}
    (μ : FinSuppMeas R X) :
    measBind μ dirac = μ :=
  Quotient.inductionOn μ (fun l => evalList_free_dirac l)

private theorem measEval_bind {R : CommSemiring.{u}} {X Y : Type u}
    (M : CommSemimodule.{u} R) (g : Y → M.Carrier)
    (μ : FinSuppMeas R X) (k : X → FinSuppMeas R Y) :
    measEval M g (measBind μ k) = measEval M (fun x => measEval M g (k x)) μ :=
  Quotient.inductionOn μ (fun l => evalList_hom (measEvalHom M g) k l)

private theorem measBind_assoc {R : CommSemiring.{u}} {X Y Z : Type u}
    (μ : FinSuppMeas R X) (k : X → FinSuppMeas R Y) (g : Y → FinSuppMeas R Z) :
    measBind (measBind μ k) g = measBind μ (fun x => measBind (k x) g) :=
  measEval_bind (freeSemimodule R Z) g μ k

private abbrev setCat : SmallCat.{1, 0} where
  Obj := Type 0
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun g f x => g (f x)
  comp_id_left := fun _ => rfl
  comp_id_right := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private def setMonad (R : CommSemiring.{0}) : CatMonad setCat where
  T :=
    { onObj := fun X => FinSuppMeas R X
      onHom := fun f => measMap f
      map_id := fun _ => funext (fun μ => measBind_dirac_right μ)
      map_comp := fun g f => funext (fun μ => by
        change measBind μ (fun x => dirac (g (f x))) =
          measBind (measBind μ (fun x => dirac (f x))) (fun y => dirac (g y))
        rw [measBind_assoc]
        congr 1; funext x; exact (measBind_dirac_left (f x) (fun y => dirac (g y))).symm) }
  eta := fun _ => dirac
  mu := fun _ => measJoin
  eta_nat := fun f => funext (fun x => measBind_dirac_left x (fun y => dirac (f y)))
  mu_nat := fun f => funext (fun μ => by
    change measBind (measBind μ id) (fun x => dirac (f x)) =
      measBind (measBind μ (fun m => dirac (measBind m (fun x => dirac (f x))))) id
    rw [measBind_assoc, measBind_assoc]
    congr 1; funext m; exact (measBind_dirac_left _ id).symm)
  mu_eta_left := fun _ => funext (fun μ => measBind_dirac_left μ id)
  mu_eta_right := fun X => funext (fun μ => by
    have h1 := measBind_assoc (R := R) μ (fun (x : X) => dirac (R := R) (dirac (R := R) x)) id
    have h2 : (fun (x : X) => measBind (R := R) (dirac (R := R) (dirac (R := R) x)) id) =
        dirac (R := R) :=
      funext (fun (x : X) => measBind_dirac_left (R := R) (dirac (R := R) x) id)
    exact h1.trans ((congrArg (measBind (R := R) μ) h2).trans (measBind_dirac_right (R := R) μ)))
  mu_assoc := fun _ => funext (fun μ => by
    change measBind (measBind μ id) id =
      measBind (measBind μ (fun m => dirac (measBind m id))) id
    rw [measBind_assoc, measBind_assoc]
    congr 1; funext m; exact (measBind_dirac_left _ id).symm)

private theorem em_alg_eval {R : CommSemiring.{0}} (A : EMAlgebra (setMonad R))
    (m : FinSuppMeas R (FinSuppMeas R A.carrier)) :
    A.alg (measBind m id) = A.alg (measBind m (fun x => dirac (A.alg x))) :=
  congrFun A.alg_mul m

private theorem em_alg_dirac {R : CommSemiring.{0}} (A : EMAlgebra (setMonad R)) (x : A.carrier) :
    A.alg (dirac x) = x :=
  congrFun A.alg_unit x

private theorem em_alg_add {R : CommSemiring.{0}} (A : EMAlgebra (setMonad R))
    (μ₁ μ₂ : FinSuppMeas R A.carrier) :
    A.alg (measAdd μ₁ μ₂) = A.alg (measAdd (dirac (A.alg μ₁)) (dirac (A.alg μ₂))) := by
  let m : FinSuppMeas R (FinSuppMeas R A.carrier) := measAdd (dirac μ₁) (dirac μ₂)
  have h1 : measBind m id = measAdd μ₁ μ₂ := by
    rw [measBind_add, measBind_dirac_left, measBind_dirac_left]; rfl
  have h2 : measBind m (fun x => dirac (A.alg x)) =
      measAdd (dirac (A.alg μ₁)) (dirac (A.alg μ₂)) := by
    rw [measBind_add, measBind_dirac_left, measBind_dirac_left]
  rw [← h1, ← h2]
  exact em_alg_eval A m

private theorem em_alg_smul {R : CommSemiring.{0}} (A : EMAlgebra (setMonad R))
    (r : R.Carrier) (μ : FinSuppMeas R A.carrier) :
    A.alg (measSmul r μ) = A.alg (measSmul r (dirac (A.alg μ))) := by
  let m : FinSuppMeas R (FinSuppMeas R A.carrier) := measSmul r (dirac μ)
  have h1 : measBind m id = measSmul r μ := by
    rw [measBind_smul, measBind_dirac_left]; rfl
  have h2 : measBind m (fun x => dirac (A.alg x)) = measSmul r (dirac (A.alg μ)) := by
    rw [measBind_smul, measBind_dirac_left]
  rw [← h1, ← h2]
  exact em_alg_eval A m

private def emToSemimod {R : CommSemiring.{0}} (A : EMAlgebra (setMonad R)) :
    CommSemimodule.{0} R where
  Carrier := A.carrier
  zero := A.alg (measZero R A.carrier)
  add x y := A.alg (measAdd (dirac x) (dirac y))
  smul r x := A.alg (measSmul r (dirac x))
  add_assoc x y z := by
    have h1 := em_alg_add A (measAdd (dirac x) (dirac y)) (dirac z)
    rw [em_alg_dirac] at h1
    have h2 := em_alg_add A (dirac x) (measAdd (dirac y) (dirac z))
    rw [em_alg_dirac] at h2
    exact h1.symm.trans ((congrArg A.alg ((freeSemimodule R A.carrier).add_assoc (dirac x) (dirac y) (dirac z))).trans h2)
  add_comm x y :=
    congrArg A.alg ((freeSemimodule R A.carrier).add_comm (dirac x) (dirac y))
  zero_add x := by
    have h1 := em_alg_add A (measZero R A.carrier) (dirac x)
    rw [em_alg_dirac] at h1
    exact h1.symm.trans ((congrArg A.alg ((freeSemimodule R A.carrier).zero_add (dirac x))).trans (em_alg_dirac A x))
  smul_add r x y := by
    have h1 := em_alg_smul A r (measAdd (dirac x) (dirac y))
    have h2 := congrArg A.alg ((freeSemimodule R A.carrier).smul_add r (dirac x) (dirac y))
    have h3 := em_alg_add A (measSmul r (dirac x)) (measSmul r (dirac y))
    exact h1.symm.trans (h2.trans h3)
  add_smul r s x := by
    have h2 := congrArg A.alg ((freeSemimodule R A.carrier).add_smul r s (dirac x))
    have h3 := em_alg_add A (measSmul r (dirac x)) (measSmul s (dirac x))
    exact h2.trans h3
  mul_smul r s x := by
    have h2 := congrArg A.alg ((freeSemimodule R A.carrier).mul_smul r s (dirac x))
    have h3 := em_alg_smul A r (measSmul s (dirac x))
    exact h2.trans h3
  one_smul x := by
    exact (congrArg A.alg ((freeSemimodule R A.carrier).one_smul (dirac x))).trans (em_alg_dirac A x)
  zero_smul x :=
    congrArg A.alg ((freeSemimodule R A.carrier).zero_smul (dirac x))
  smul_zero r := by
    have h1 := em_alg_smul A r (measZero R A.carrier)
    exact h1.symm.trans (congrArg A.alg ((freeSemimodule R A.carrier).smul_zero r))

private theorem em_alg_eq_measEval {R : CommSemiring.{0}} (A : EMAlgebra (setMonad R))
    (μ : FinSuppMeas R A.carrier) :
    A.alg μ = measEval (emToSemimod A) id μ := by
  refine Quotient.inductionOn μ (fun l => ?_)
  induction l with
  | nil => rfl
  | cons p xs ih =>
      rcases p with ⟨r, x⟩
      change A.alg (Quotient.mk (measSetoid R A.carrier) ((r, x) :: xs)) =
        (emToSemimod A).add ((emToSemimod A).smul r x) (evalList (emToSemimod A) id xs)
      have hcons : Quotient.mk (measSetoid R A.carrier) ((r, x) :: xs) =
          measAdd (measSmul r (dirac x)) (Quotient.mk (measSetoid R A.carrier) xs) := by
        apply Quotient.sound
        intro M f
        have hr : R.mul r R.one = r := by rw [R.mul_comm, R.one_mul]
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalList, hr]
      exact (congrArg A.alg hcons).trans
        ((em_alg_add A (measSmul r (dirac x)) (Quotient.mk (measSetoid R A.carrier) xs)).trans
          (congrArg (fun z => A.alg (measAdd (dirac (A.alg (measSmul r (dirac x)))) (dirac z))) ih))

private def semimodToEM {R : CommSemiring.{0}} (M : CommSemimodule.{0} R) :
    EMAlgebra (setMonad R) where
  carrier := M.Carrier
  alg := measEval M id
  alg_unit := funext (fun x => measEval_dirac M id x)
  alg_mul := funext (fun μ => by
    have h1 := measEval_bind M id μ id
    have h2 := measEval_bind M id μ (fun m => dirac (measEval M id m))
    exact h1.trans ((congrArg (fun f => measEval M f μ)
      (funext (fun m => (measEval_dirac M id (measEval M id m)).symm))).trans h2.symm))

private theorem emToSemimod_semimodToEM {R : CommSemiring.{0}} (M : CommSemimodule.{0} R) :
    emToSemimod (semimodToEM M) = M := by
  cases M with
  | mk Carrier zero add smul add_assoc add_comm zero_add smul_add add_smul mul_smul one_smul zero_smul smul_zero =>
    have hadd : (fun x y => measEval ⟨Carrier, zero, add, smul, add_assoc, add_comm, zero_add,
        smul_add, add_smul, mul_smul, one_smul, zero_smul, smul_zero⟩ id (measAdd (dirac x) (dirac y))) = add := by
      funext x y
      change add (smul R.one x) (add (smul R.one y) zero) = add x y
      rw [one_smul, one_smul, add_comm y zero, zero_add]
    have hsmul : (fun r x => measEval ⟨Carrier, zero, add, smul, add_assoc, add_comm, zero_add,
        smul_add, add_smul, mul_smul, one_smul, zero_smul, smul_zero⟩ id (measSmul r (dirac x))) = smul := by
      funext r x
      change add (smul (R.mul r R.one) x) zero = smul r x
      have hr : R.mul r R.one = r := by rw [R.mul_comm, R.one_mul]
      rw [hr, add_comm _ zero, zero_add]
    simp only [emToSemimod, semimodToEM, measEval, measZero]
    congr 1

private theorem semimodToEM_emToSemimod {R : CommSemiring.{0}} (A : EMAlgebra (setMonad R)) :
    semimodToEM (emToSemimod A) = A := by
  cases A with
  | mk carrier alg alg_unit alg_mul =>
    have halg : measEval (emToSemimod ⟨carrier, alg, alg_unit, alg_mul⟩) id = alg :=
      funext (fun μ => (em_alg_eq_measEval ⟨carrier, alg, alg_unit, alg_mul⟩ μ).symm)
    simp only [semimodToEM, emToSemimod]
    congr 1

private theorem clause1 (R : CommSemiring.{0}) :
    ∃ (H_set : CatMonad.{1, 0} setCat),
      (∀ X, H_set.T.onObj X = FinSuppMeas R X) ∧
      (∃ eObj : EMAlgebra H_set ≃ CommSemimodule.{0} R,
        ∀ A B : EMAlgebra H_set,
          Nonempty (EMHom A B ≃ SemimodHom (eObj A) (eObj B))) := by
  refine ⟨setMonad R, fun _ => rfl, ?_⟩
  refine ⟨⟨emToSemimod, semimodToEM, semimodToEM_emToSemimod, emToSemimod_semimodToEM⟩, fun A B => ⟨?_⟩⟩
  refine
    { toFun := fun f =>
        { toFun := f.hom
          map_zero := by
            have hc := congrFun f.comm (measZero R A.carrier)
            exact hc
          map_add := fun x y => by
            have hc := congrFun f.comm (measAdd (R := R) (dirac x) (dirac y))
            have hm : measMap (R := R) f.hom (measAdd (dirac x) (dirac y)) =
                measAdd (dirac (f.hom x)) (dirac (f.hom y)) := by
              change measBind (measAdd (dirac x) (dirac y)) (fun z => dirac (f.hom z)) = _
              rw [measBind_add, measBind_dirac_left, measBind_dirac_left]
            exact hc.trans (congrArg B.alg hm)
          map_smul := fun r x => by
            have hc := congrFun f.comm (measSmul (R := R) r (dirac x))
            have hm : measMap (R := R) f.hom (measSmul r (dirac x)) = measSmul r (dirac (f.hom x)) := by
              change measBind (measSmul r (dirac x)) (fun z => dirac (f.hom z)) = _
              rw [measBind_smul, measBind_dirac_left]
            exact hc.trans (congrArg B.alg hm) }
      invFun := fun g =>
        { hom := g.toFun
          comm := funext (fun μ => by
            change g.toFun (A.alg μ) = B.alg (measMap g.toFun μ)
            rw [em_alg_eq_measEval A μ, em_alg_eq_measEval B (measMap g.toFun μ)]
            refine Quotient.inductionOn μ (fun l => ?_)
            have h1 := measEval_bind (emToSemimod B) id (Quotient.mk (measSetoid R A.carrier) l) (fun x => dirac (g.toFun x))
            exact (evalList_hom g id l).trans ((congrArg (fun k => evalList (emToSemimod B) k l)
              (funext (fun x => (measEval_dirac (emToSemimod B) id (g.toFun x)).symm))).trans h1.symm)) }
      left_inv := fun f => by cases f; rfl
      right_inv := fun g => by cases g; rfl }

/-! ### Part 2: Category of Factorizations of Any Monad (Kleisli Initial & Eilenberg–Moore Terminal) -/

private theorem castHom_rfl (C : SmallCat.{u, v}) {X Y : C.Obj} (f : C.Hom X Y) :
    castHom C rfl rfl f = f := rfl

private theorem castHom_trans (C : SmallCat.{u, v}) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃) (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (f : C.Hom X₁ Y₁) :
    castHom C hX₂ hY₂ (castHom C hX₁ hY₁ f) = castHom C (hX₁.trans hX₂) (hY₁.trans hY₂) f := by
  cases hX₁; cases hX₂; cases hY₁; cases hY₂; rfl

private theorem castHom_comp (C : SmallCat.{u, v}) {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (g : C.Hom Y₁ Z₁) (f : C.Hom X₁ Y₁) :
    C.comp (castHom C hY hZ g) (castHom C hX hY f) = castHom C hX hZ (C.comp g f) := by
  cases hX; cases hY; cases hZ; rfl

private theorem castHom_id (C : SmallCat.{u, v}) {X₁ X₂ : C.Obj} (h : X₁ = X₂) :
    castHom C h h (C.id X₁) = C.id X₂ := by
  cases h; rfl

private theorem map_castHom {C D : SmallCat.{u, v}} (F : CatFunctor C D)
    {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : C.Hom X₁ Y₁) :
    F.onHom (castHom C hX hY f) =
      castHom D (congrArg F.onObj hX) (congrArg F.onObj hY) (F.onHom f) := by
  cases hX; cases hY; rfl

private abbrev kleisliCat {C : SmallCat.{max u v, v}} (M : CatMonad C) : SmallCat.{max u v, v} where
  Obj := C.Obj
  Hom X Y := C.Hom X (M.T.onObj Y)
  id X := M.eta X
  comp {X Y Z} g f := C.comp (M.mu Z) (C.comp (M.T.onHom g) f)
  comp_id_left {X Y} f := by
    rw [← C.comp_assoc, M.mu_eta_right, C.comp_id_left]
  comp_id_right {X Y} f := by
    rw [M.eta_nat, ← C.comp_assoc, M.mu_eta_left, C.comp_id_left]
  comp_assoc {W X Y Z} h g f := by
    rw [M.T.map_comp, M.T.map_comp, C.comp_assoc, ← C.comp_assoc (M.mu Z),
        ← M.mu_assoc, C.comp_assoc, C.comp_assoc,
        ← C.comp_assoc (M.mu (M.T.onObj Z)), ← M.mu_nat h,
        C.comp_assoc]

private abbrev kleisliFact {C : SmallCat.{max u v, v}} (M : CatMonad C) : MonadFactorization M where
  D := kleisliCat M
  F :=
    { onObj := fun X => X
      onHom := fun {X Y} f => C.comp (M.eta Y) f
      map_id := fun X => C.comp_id_right (M.eta X)
      map_comp := fun {X Y Z} g f => by
        change C.comp (M.eta Z) (C.comp g f) =
          C.comp (M.mu Z) (C.comp (M.T.onHom (C.comp (M.eta Z) g)) (C.comp (M.eta Y) f))
        rw [M.T.map_comp, C.comp_assoc, ← C.comp_assoc (M.T.onHom g), M.eta_nat g,
            ← C.comp_assoc (M.mu Z),
            M.mu_eta_right, C.comp_id_left, C.comp_assoc] }
  U :=
    { onObj := fun X => M.T.onObj X
      onHom := fun {X Y} f => C.comp (M.mu Y) (M.T.onHom f)
      map_id := fun X => M.mu_eta_right X
      map_comp := fun {X Y Z} g f => by
        change C.comp (M.mu Z) (M.T.onHom (C.comp (M.mu Z) (C.comp (M.T.onHom g) f))) =
          C.comp (C.comp (M.mu Z) (M.T.onHom g)) (C.comp (M.mu Y) (M.T.onHom f))
        rw [M.T.map_comp, M.T.map_comp, ← C.comp_assoc (M.mu Z), ← M.mu_assoc,
            C.comp_assoc, ← C.comp_assoc (M.mu (M.T.onObj Z)), ← M.mu_nat g,
            C.comp_assoc, C.comp_assoc] }
  uf_obj _ := rfl
  counit X := C.id (M.T.onObj X)
  counit_nat {Y₁ Y₂} k := by
    change C.comp (M.mu Y₂) (C.comp (M.T.onHom k) (C.id (M.T.onObj Y₁))) =
      C.comp (M.mu Y₂) (C.comp (M.T.onHom (C.id (M.T.onObj Y₂)))
        (C.comp (M.eta (M.T.onObj Y₂)) (C.comp (M.mu Y₂) (M.T.onHom k))))
    rw [C.comp_id_right, M.T.map_id, C.comp_id_left, ← C.comp_assoc, M.mu_eta_left, C.comp_id_left]
  triangle_F X := by
    change C.comp (M.mu X) (C.comp (M.T.onHom (C.id (M.T.onObj X)))
      (C.comp (M.eta (M.T.onObj X)) (M.eta X))) = M.eta X
    rw [M.T.map_id, C.comp_id_left, ← C.comp_assoc, M.mu_eta_left, C.comp_id_left]
  triangle_U Y := by
    change C.comp (C.comp (M.mu Y) (M.T.onHom (C.id (M.T.onObj Y)))) (M.eta (M.T.onObj Y)) =
      C.id (M.T.onObj Y)
    rw [M.T.map_id, C.comp_id_right, M.mu_eta_left]
  uf_hom {X Y} f := by
    change C.comp (M.mu Y) (M.T.onHom (C.comp (M.eta Y) f)) = M.T.onHom f
    rw [M.T.map_comp, ← C.comp_assoc, M.mu_eta_right, C.comp_id_left]
  mu_eq X := by
    change C.comp (M.mu X) (M.T.onHom (C.id (M.T.onObj X))) = M.mu X
    rw [M.T.map_id, C.comp_id_right]

private theorem emHom_ext {C : SmallCat.{max u v, v}} {M : CatMonad C} {A B : EMAlgebra M}
    {f g : EMHom A B} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

private abbrev emCat {C : SmallCat.{max u v, v}} (M : CatMonad C) : SmallCat.{max u v, v} where
  Obj := EMAlgebra M
  Hom := EMHom
  id A := ⟨C.id A.carrier, by rw [M.T.map_id, C.comp_id_left, C.comp_id_right]⟩
  comp g f := ⟨C.comp g.hom f.hom, by
    rw [M.T.map_comp, C.comp_assoc, f.comm, ← C.comp_assoc, g.comm, C.comp_assoc]⟩
  comp_id_left f := emHom_ext (C.comp_id_left f.hom)
  comp_id_right f := emHom_ext (C.comp_id_right f.hom)
  comp_assoc h g f := emHom_ext (C.comp_assoc h.hom g.hom f.hom)

private abbrev emFact {C : SmallCat.{max u v, v}} (M : CatMonad C) : MonadFactorization M where
  D := emCat M
  F :=
    { onObj := fun X => ⟨M.T.onObj X, M.mu X, M.mu_eta_left X, M.mu_assoc X⟩
      onHom := fun f => ⟨M.T.onHom f, M.mu_nat f⟩
      map_id := fun X => emHom_ext (M.T.map_id X)
      map_comp := fun g f => emHom_ext (M.T.map_comp g f) }
  U :=
    { onObj := fun A => A.carrier
      onHom := fun f => f.hom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  uf_obj _ := rfl
  counit A := ⟨A.alg, A.alg_mul⟩
  counit_nat k := emHom_ext k.comm
  triangle_F X := emHom_ext (M.mu_eta_right X)
  triangle_U A := A.alg_unit
  uf_hom _ := rfl
  mu_eq _ := rfl

private theorem fact_U_counit_F {C : SmallCat.{max u v, v}} {M : CatMonad C}
    (E : MonadFactorization M) (X : C.Obj) :
    E.U.onHom (E.counit (E.F.onObj X)) =
      castHom C ((E.uf_obj (E.U.onObj (E.F.onObj X))).trans (congrArg M.T.onObj (E.uf_obj X))).symm
        (E.uf_obj X).symm (M.mu X) := by
  have h := E.mu_eq X
  rw [← h, castHom_trans]
  rfl

private theorem fact_U_F_hom {C : SmallCat.{max u v, v}} {M : CatMonad C}
    (E : MonadFactorization M) {X Y : C.Obj} (f : C.Hom X Y) :
    E.U.onHom (E.F.onHom f) = castHom C (E.uf_obj X).symm (E.uf_obj Y).symm (M.T.onHom f) := by
  have h := E.uf_hom f
  rw [← h, castHom_trans]
  rfl

private def kleisliInitial {C : SmallCat.{max u v, v}} {M : CatMonad C}
    (E : MonadFactorization M) : FactorizationMor (kleisliFact M) E where
  K :=
    { onObj := fun X => E.F.onObj X
      onHom := fun {X Y} f =>
        E.D.comp (E.counit (E.F.onObj Y)) (E.F.onHom (castHom C rfl (E.uf_obj Y).symm f))
      map_id := fun X => E.triangle_F X
      map_comp := fun {X Y Z} g f => by
        change E.D.comp (E.counit (E.F.onObj Z))
            (E.F.onHom (castHom C rfl (E.uf_obj Z).symm
              (C.comp (M.mu Z) (C.comp (M.T.onHom g) f)))) =
          E.D.comp (E.D.comp (E.counit (E.F.onObj Z))
              (E.F.onHom (castHom C rfl (E.uf_obj Z).symm g)))
            (E.D.comp (E.counit (E.F.onObj Y))
              (E.F.onHom (castHom C rfl (E.uf_obj Y).symm f)))
        have hRHS :
            E.D.comp (E.D.comp (E.counit (E.F.onObj Z))
                (E.F.onHom (castHom C rfl (E.uf_obj Z).symm g)))
              (E.D.comp (E.counit (E.F.onObj Y))
                (E.F.onHom (castHom C rfl (E.uf_obj Y).symm f))) =
            E.D.comp (E.counit (E.F.onObj Z))
              (E.F.onHom (C.comp (E.U.onHom (E.counit (E.F.onObj Z)))
                (C.comp (E.U.onHom (E.F.onHom (castHom C rfl (E.uf_obj Z).symm g)))
                  (castHom C rfl (E.uf_obj Y).symm f)))) := by
          rw [E.D.comp_assoc,
              ← E.D.comp_assoc (E.F.onHom (castHom C rfl (E.uf_obj Z).symm g)),
              E.counit_nat (E.F.onHom (castHom C rfl (E.uf_obj Z).symm g)),
              ← E.D.comp_assoc (E.counit (E.F.onObj Z)),
              ← E.D.comp_assoc (E.counit (E.F.onObj Z)),
              E.counit_nat (E.counit (E.F.onObj Z)),
              E.D.comp_assoc, E.D.comp_assoc, ← E.F.map_comp, ← E.F.map_comp]
        rw [hRHS]
        congr 1; congr 1
        rw [fact_U_counit_F E Z, fact_U_F_hom E (castHom C rfl (E.uf_obj Z).symm g),
            map_castHom M.T rfl (E.uf_obj Z).symm g, castHom_trans]
        have hc1 := castHom_comp C rfl (E.uf_obj Y).symm
          ((E.uf_obj (E.U.onObj (E.F.onObj Z))).trans (congrArg M.T.onObj (E.uf_obj Z))).symm
          (M.T.onHom g) f
        have hc2 := castHom_comp C rfl
          ((E.uf_obj (E.U.onObj (E.F.onObj Z))).trans (congrArg M.T.onObj (E.uf_obj Z))).symm
          (E.uf_obj Z).symm (M.mu Z) (C.comp (M.T.onHom g) f)
        exact (hc2.symm.trans (congrArg (C.comp _) hc1.symm)) }
  comm_F_obj _ := rfl
  comm_F_hom {X Y} f := by
    change E.D.comp (E.counit (E.F.onObj Y))
      (E.F.onHom (castHom C rfl (E.uf_obj Y).symm (C.comp (M.eta Y) f))) = E.F.onHom f
    rw [← castHom_comp C rfl rfl (E.uf_obj Y).symm (M.eta Y) f,
        E.F.map_comp, ← E.D.comp_assoc, E.triangle_F Y, E.D.comp_id_left, castHom_rfl]
  comm_U_obj X := E.uf_obj X
  comm_U_hom {X Y} f := by
    change castHom C (E.uf_obj X) (E.uf_obj Y)
      (E.U.onHom (E.D.comp (E.counit (E.F.onObj Y))
        (E.F.onHom (castHom C rfl (E.uf_obj Y).symm f)))) =
      C.comp (M.mu Y) (M.T.onHom f)
    rw [E.U.map_comp, fact_U_counit_F E Y, fact_U_F_hom E (castHom C rfl (E.uf_obj Y).symm f),
        map_castHom M.T rfl (E.uf_obj Y).symm f, castHom_trans,
        castHom_comp C (E.uf_obj X).symm
          ((E.uf_obj (E.U.onObj (E.F.onObj Y))).trans (congrArg M.T.onObj (E.uf_obj Y))).symm
          (E.uf_obj Y).symm,
        castHom_trans]
    rfl
  comm_counit X := by
    change castHom E.D (congrArg E.F.onObj (E.uf_obj X).symm) rfl
      (E.D.comp (E.counit (E.F.onObj X))
        (E.F.onHom (castHom C rfl (E.uf_obj X).symm (C.id (M.T.onObj X))))) =
      E.counit (E.F.onObj X)
    have hid : castHom C (E.uf_obj X).symm (E.uf_obj X).symm (C.id (M.T.onObj X)) =
        C.id (E.U.onObj (E.F.onObj X)) := castHom_id C (E.uf_obj X).symm
    have h1 : E.D.comp (E.counit (E.F.onObj X))
        (E.F.onHom (castHom C rfl (E.uf_obj X).symm (C.id (M.T.onObj X)))) =
        castHom E.D (congrArg E.F.onObj (E.uf_obj X)) rfl (E.counit (E.F.onObj X)) := by
      have h2 := E.D.comp_id_right (E.counit (E.F.onObj X))
      have h3 : castHom C rfl (E.uf_obj X).symm (C.id (M.T.onObj X)) =
          castHom C (E.uf_obj X) rfl (C.id (E.U.onObj (E.F.onObj X))) := by
        rw [← hid, castHom_trans]
      rw [h3, map_castHom E.F, E.F.map_id]
      have hcomp := castHom_comp E.D (congrArg E.F.onObj (E.uf_obj X)) rfl rfl
        (E.counit (E.F.onObj X)) (E.D.id (E.F.onObj (E.U.onObj (E.F.onObj X))))
      exact hcomp.trans (congrArg (castHom E.D (congrArg E.F.onObj (E.uf_obj X)) rfl) h2)
    rw [h1, castHom_trans]
    rfl

private def emTerminal {C : SmallCat.{max u v, v}} {M : CatMonad C}
    (E : MonadFactorization M) : FactorizationMor E (emFact M) where
  K :=
    { onObj := fun Y =>
        { carrier := E.U.onObj Y
          alg := castHom C (E.uf_obj (E.U.onObj Y)) rfl (E.U.onHom (E.counit Y))
          alg_unit := by
            have h := E.triangle_U Y
            have hc := castHom_comp C rfl (E.uf_obj (E.U.onObj Y)).symm rfl
              (castHom C (E.uf_obj (E.U.onObj Y)) rfl (E.U.onHom (E.counit Y)))
              (M.eta (E.U.onObj Y))
            rw [castHom_trans] at hc
            exact hc.symm.trans h
          alg_mul := by
            have hnat0 := congrArg E.U.onHom (E.counit_nat (E.counit Y))
            rw [E.U.map_comp, E.U.map_comp] at hnat0
            have hL : C.comp (castHom C (E.uf_obj (E.U.onObj Y)) rfl (E.U.onHom (E.counit Y)))
                (M.mu (E.U.onObj Y)) =
                castHom C ((E.uf_obj (E.U.onObj (E.F.onObj (E.U.onObj Y)))).trans
                  (congrArg M.T.onObj (E.uf_obj (E.U.onObj Y)))) rfl
                  (C.comp (E.U.onHom (E.counit Y))
                    (E.U.onHom (E.counit (E.F.onObj (E.U.onObj Y))))) := by
              rw [fact_U_counit_F E (E.U.onObj Y)]
              have hc := castHom_comp C
                ((E.uf_obj (E.U.onObj (E.F.onObj (E.U.onObj Y)))).trans
                  (congrArg M.T.onObj (E.uf_obj (E.U.onObj Y))))
                (E.uf_obj (E.U.onObj Y)) rfl
                (E.U.onHom (E.counit Y))
                (castHom C ((E.uf_obj (E.U.onObj (E.F.onObj (E.U.onObj Y)))).trans
                  (congrArg M.T.onObj (E.uf_obj (E.U.onObj Y)))).symm
                  (E.uf_obj (E.U.onObj Y)).symm (M.mu (E.U.onObj Y)))
              rw [castHom_trans] at hc
              exact hc
            have hR : C.comp (castHom C (E.uf_obj (E.U.onObj Y)) rfl (E.U.onHom (E.counit Y)))
                (M.T.onHom (castHom C (E.uf_obj (E.U.onObj Y)) rfl (E.U.onHom (E.counit Y)))) =
                castHom C ((E.uf_obj (E.U.onObj (E.F.onObj (E.U.onObj Y)))).trans
                  (congrArg M.T.onObj (E.uf_obj (E.U.onObj Y)))) rfl
                  (C.comp (E.U.onHom (E.counit Y))
                    (E.U.onHom (E.F.onHom (E.U.onHom (E.counit Y))))) := by
              rw [fact_U_F_hom E (E.U.onHom (E.counit Y)), map_castHom M.T]
              have hc := castHom_comp C
                ((E.uf_obj (E.U.onObj (E.F.onObj (E.U.onObj Y)))).trans
                  (congrArg M.T.onObj (E.uf_obj (E.U.onObj Y))))
                (E.uf_obj (E.U.onObj Y)) rfl
                (E.U.onHom (E.counit Y))
                (castHom C (E.uf_obj (E.U.onObj (E.F.onObj (E.U.onObj Y)))).symm
                  (E.uf_obj (E.U.onObj Y)).symm (M.T.onHom (E.U.onHom (E.counit Y))))
              rw [castHom_trans] at hc
              exact hc
            rw [hL, hR]
            exact congrArg (castHom C _ rfl) hnat0 }
      onHom := fun {Y₁ Y₂} g =>
        { hom := E.U.onHom g
          comm := by
            have hnat := congrArg E.U.onHom (E.counit_nat g)
            rw [E.U.map_comp, E.U.map_comp, fact_U_F_hom E (E.U.onHom g)] at hnat
            have h1 := congrArg (castHom C (E.uf_obj (E.U.onObj Y₁)) rfl) hnat
            rw [← castHom_comp C (E.uf_obj (E.U.onObj Y₁)) rfl rfl (E.U.onHom g) (E.U.onHom (E.counit Y₁)),
                ← castHom_comp C (E.uf_obj (E.U.onObj Y₁)) (E.uf_obj (E.U.onObj Y₂)) rfl
                  (E.U.onHom (E.counit Y₂)),
                castHom_trans] at h1
            exact h1 }
      map_id := fun Y => emHom_ext (E.U.map_id Y)
      map_comp := fun g f => emHom_ext (E.U.map_comp g f) }
  comm_F_obj X := by
    have hEq : ∀ (Y : C.Obj) (hY : Y = M.T.onObj X) (a : C.Hom (M.T.onObj Y) Y) (au am),
        castHom C (congrArg M.T.onObj hY) hY a = M.mu X →
        (⟨Y, a, au, am⟩ : EMAlgebra M) = ⟨M.T.onObj X, M.mu X, M.mu_eta_left X, M.mu_assoc X⟩ := by
      intro Y hY; cases hY; intro a _ _ ha; cases ha; rfl
    apply hEq _ (E.uf_obj X)
    rw [castHom_trans]
    exact E.mu_eq X
  comm_F_hom {X Y} f := by
    apply emHom_ext
    have h1 : ∀ {A₁ A₂ B₁ B₂ : EMAlgebra M} (hA : A₁ = A₂) (hB : B₁ = B₂) (k : EMHom A₁ B₁),
        (castHom (emCat M) hA hB k).hom =
          castHom C (congrArg EMAlgebra.carrier hA) (congrArg EMAlgebra.carrier hB) k.hom := by
      intro _ _ _ _ hA hB k; cases hA; cases hB; rfl
    rw [h1]
    exact E.uf_hom f
  comm_U_obj _ := rfl
  comm_U_hom _ := rfl
  comm_counit Y := by
    apply emHom_ext
    have h1 : ∀ {A₁ A₂ B : EMAlgebra M} (hA : A₁ = A₂) (k : EMHom A₁ B),
        (castHom (emCat M) hA rfl k).hom =
          castHom C (congrArg EMAlgebra.carrier hA) rfl k.hom := by
      intro _ _ _ hA k; cases hA; rfl
    rw [h1]

private theorem clause2 (C : SmallCat.{max u v, v}) (M : CatMonad C) :
    ∃ (Kl EM : MonadFactorization M),
      (∀ E : MonadFactorization M,
        ∃ L : FactorizationMor Kl E,
          ∀ L' : FactorizationMor Kl E,
            (∀ X, L.K.onObj X = L'.K.onObj X) ∧
            (∀ {X Y} (f : Kl.D.Hom (Kl.F.onObj X) (Kl.F.onObj Y)),
              castHom E.D (L.comm_F_obj X) (L.comm_F_obj Y) (L.K.onHom f) =
              castHom E.D (L'.comm_F_obj X) (L'.comm_F_obj Y) (L'.K.onHom f))) ∧
      (∀ E : MonadFactorization M,
        ∃ K : FactorizationMor E EM,
          ∀ K' : FactorizationMor E EM,
            (∀ Y, K.K.onObj Y = K'.K.onObj Y)) := by
  refine ⟨kleisliFact M, emFact M, ?_, ?_⟩
  · intro E
    refine ⟨kleisliInitial E, fun L' => ⟨fun X => (L'.comm_F_obj X).symm, ?_⟩⟩
    intro X Y f
    -- In Kl.D, f = Kl.D.comp (Kl.counit Y) (Kl.F.onHom f)
    have hf : f = (kleisliFact M).D.comp ((kleisliFact M).counit Y) ((kleisliFact M).F.onHom f) := by
      dsimp only [kleisliFact, kleisliCat]
      rw [M.T.map_id, C.comp_id_left, ← C.comp_assoc, M.mu_eta_left, C.comp_id_left]
    have hL' : castHom E.D (L'.comm_F_obj X) (L'.comm_F_obj Y) (L'.K.onHom f) =
        E.D.comp (E.counit (E.F.onObj Y)) (E.F.onHom (castHom C rfl (E.uf_obj Y).symm f)) := by
      rw [show L'.K.onHom f = L'.K.onHom ((kleisliFact M).D.comp ((kleisliFact M).counit Y) ((kleisliFact M).F.onHom f)) from congrArg L'.K.onHom hf]
      rw [L'.K.map_comp]
      have hcu := L'.comm_counit Y
      have hF := L'.comm_F_hom f
      have hcomp := castHom_comp E.D
        (L'.comm_F_obj X)
        ((L'.comm_F_obj (M.T.onObj Y)).trans (congrArg E.F.onObj (L'.comm_U_obj Y).symm))
        (L'.comm_F_obj Y)
        (L'.K.onHom ((kleisliFact M).counit Y))
        (L'.K.onHom ((kleisliFact M).F.onHom f))
      rw [← hcomp]
      -- Simplify the two factors via hcu and hF:
      have hfac1 : castHom E.D
          ((L'.comm_F_obj (M.T.onObj Y)).trans (congrArg E.F.onObj (L'.comm_U_obj Y).symm))
          (L'.comm_F_obj Y)
          (L'.K.onHom ((kleisliFact M).counit Y)) =
          castHom E.D rfl (L'.comm_F_obj Y) (E.counit (L'.K.onObj Y)) := by
        rw [← hcu, castHom_trans]
      have hfac2 : castHom E.D (L'.comm_F_obj X)
          ((L'.comm_F_obj (M.T.onObj Y)).trans (congrArg E.F.onObj (L'.comm_U_obj Y).symm))
          (L'.K.onHom ((kleisliFact M).F.onHom f)) =
          castHom E.D rfl (congrArg E.F.onObj (L'.comm_U_obj Y).symm) (E.F.onHom f) := by
        rw [← castHom_trans E.D (L'.comm_F_obj X) rfl (L'.comm_F_obj (M.T.onObj Y))
              (congrArg E.F.onObj (L'.comm_U_obj Y).symm), hF]
      rw [hfac1, hfac2]
      have hfinish : ∀ (Z : E.D.Obj) (hZ : Z = E.F.onObj Y) (hUZ : E.U.onObj Z = M.T.onObj Y),
          E.D.comp (castHom E.D rfl hZ (E.counit Z))
            (castHom E.D rfl (congrArg E.F.onObj hUZ.symm) (E.F.onHom f)) =
          E.D.comp (E.counit (E.F.onObj Y)) (E.F.onHom (castHom C rfl (E.uf_obj Y).symm f)) := by
        intro Z hZ; cases hZ; intro hUZ
        rw [← map_castHom E.F rfl hUZ.symm f]
        rfl
      exact hfinish (L'.K.onObj Y) (L'.comm_F_obj Y) (L'.comm_U_obj Y)
    exact hL'.symm
  · intro E
    refine ⟨emTerminal E, fun K' Y => ?_⟩
    have hcar : (K'.K.onObj Y).carrier = E.U.onObj Y := K'.comm_U_obj Y
    have halg : castHom C (congrArg M.T.onObj hcar) hcar (K'.K.onObj Y).alg =
        castHom C (E.uf_obj (E.U.onObj Y)) rfl (E.U.onHom (E.counit Y)) := by
      have hcu := congrArg (fun k => (emFact M).U.onHom k) (K'.comm_counit Y)
      have hU := K'.comm_U_hom (E.counit Y)
      have h1 : ∀ {A₁ A₂ B : EMAlgebra M} (hA : A₁ = A₂) (k : EMHom A₁ B),
          (castHom (emCat M) hA rfl k).hom =
            castHom C (congrArg EMAlgebra.carrier hA) rfl k.hom := by
        intro _ _ _ hA k; cases hA; rfl
      dsimp only [emFact, emCat] at hcu
      rw [h1] at hcu
      change castHom C _ rfl (K'.K.onHom (E.counit Y)).hom = (K'.K.onObj Y).alg at hcu
      rw [← hcu, castHom_trans, ← hU, castHom_trans]
    have hEq : ∀ (A : EMAlgebra M) (hcar : A.carrier = E.U.onObj Y),
        castHom C (congrArg M.T.onObj hcar) hcar A.alg =
          castHom C (E.uf_obj (E.U.onObj Y)) rfl (E.U.onHom (E.counit Y)) →
        (emTerminal E).K.onObj Y = A := by
      intro A; cases A with
      | mk car alg au am =>
        intro hcar; cases hcar; intro ha
        change ({ carrier := E.U.onObj Y, alg := _, alg_unit := _, alg_mul := _ } : EMAlgebra M) =
          ⟨E.U.onObj Y, alg, au, am⟩
        congr 1; exact ha.symm
    exact hEq (K'.K.onObj Y) hcar halg

/-! ### Part 3: Lifting $H_R$ to Groupoids via `FreeSemimodGpd` -/

private inductive MorTerm (R : CommSemiring.{0}) (G : SmallGroupoid.{0}) :
    FinSuppMeas R G.Obj → FinSuppMeas R G.Obj → Type 0 where
  | ofMor : ∀ (f : G.Mor), MorTerm R G (dirac (G.src f)) (dirac (G.tgt f))
  | zero : MorTerm R G (measZero R G.Obj) (measZero R G.Obj)
  | idMor : ∀ (a : FinSuppMeas R G.Obj), MorTerm R G a a
  | add : ∀ {a₁ b₁ a₂ b₂}, MorTerm R G a₁ b₁ → MorTerm R G a₂ b₂ →
      MorTerm R G (measAdd a₁ a₂) (measAdd b₁ b₂)
  | smul : ∀ (r : R.Carrier) {a b}, MorTerm R G a b →
      MorTerm R G (measSmul r a) (measSmul r b)
  | inv : ∀ {a b}, MorTerm R G a b → MorTerm R G b a
  | comp : ∀ {a b c}, MorTerm R G b c → MorTerm R G a b → MorTerm R G a c

private structure TotalMorTerm (R : CommSemiring.{0}) (G : SmallGroupoid.{0}) where
  a : FinSuppMeas R G.Obj
  b : FinSuppMeas R G.Obj
  term : MorTerm R G a b

private def evalMorTerm {R : CommSemiring.{0}} {G : SmallGroupoid.{0}}
    (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M)) :
    ∀ {a b : FinSuppMeas R G.Obj}, MorTerm R G a b →
      { m : M.Mor.Carrier // M.src.toFun m = measEval M.Ob Φ.onObj a ∧
                           M.tgt.toFun m = measEval M.Ob Φ.onObj b }
  | _, _, .ofMor f =>
      ⟨Φ.onMor f,
        (Φ.map_src f).trans (measEval_dirac M.Ob Φ.onObj (G.src f)).symm,
        (Φ.map_tgt f).trans (measEval_dirac M.Ob Φ.onObj (G.tgt f)).symm⟩
  | _, _, .zero =>
      ⟨M.Mor.zero, M.src.map_zero, M.tgt.map_zero⟩
  | _, _, .idMor a =>
      ⟨M.idMor.toFun (measEval M.Ob Φ.onObj a), M.src_id _, M.tgt_id _⟩
  | _, _, .add t₁ t₂ =>
      let r₁ := evalMorTerm M Φ t₁
      let r₂ := evalMorTerm M Φ t₂
      ⟨M.Mor.add r₁.1 r₂.1,
        (M.src.map_add r₁.1 r₂.1).trans ((congrArg₂ M.Ob.add r₁.2.1 r₂.2.1).trans (measEval_add M.Ob Φ.onObj _ _).symm),
        (M.tgt.map_add r₁.1 r₂.1).trans ((congrArg₂ M.Ob.add r₁.2.2 r₂.2.2).trans (measEval_add M.Ob Φ.onObj _ _).symm)⟩
  | _, _, .smul r t =>
      let res := evalMorTerm M Φ t
      ⟨M.Mor.smul r res.1,
        (M.src.map_smul r res.1).trans ((congrArg (M.Ob.smul r) res.2.1).trans (measEval_smul M.Ob Φ.onObj r _).symm),
        (M.tgt.map_smul r res.1).trans ((congrArg (M.Ob.smul r) res.2.2).trans (measEval_smul M.Ob Φ.onObj r _).symm)⟩
  | _, _, .inv t =>
      let res := evalMorTerm M Φ t
      ⟨M.inv.toFun res.1,
        (M.src_inv res.1).trans res.2.2,
        (M.tgt_inv res.1).trans res.2.1⟩
  | _, _, .comp t₂ t₁ =>
      let r₂ := evalMorTerm M Φ t₂
      let r₁ := evalMorTerm M Φ t₁
      ⟨M.comp r₂.1 r₁.1 (r₂.2.1.trans r₁.2.2.symm),
        (M.src_comp r₂.1 r₁.1 _).trans r₁.2.1,
        (M.tgt_comp r₂.1 r₁.1 _).trans r₂.2.2⟩

private def totalMorRel (R : CommSemiring.{0}) (G : SmallGroupoid.{0})
    (t₁ t₂ : TotalMorTerm R G) : Prop :=
  t₁.a = t₂.a ∧ t₁.b = t₂.b ∧
  ∀ (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M)),
    (evalMorTerm M Φ t₁.term).1 = (evalMorTerm M Φ t₂.term).1

private def totalMorSetoid (R : CommSemiring.{0}) (G : SmallGroupoid.{0}) :
    Setoid (TotalMorTerm R G) where
  r := totalMorRel R G
  iseqv :=
    ⟨fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩,
     fun h => ⟨h.1.symm, h.2.1.symm, fun M Φ => (h.2.2 M Φ).symm⟩,
     fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun M Φ => (h₁.2.2 M Φ).trans (h₂.2.2 M Φ)⟩⟩

private def FreeMor (R : CommSemiring.{0}) (G : SmallGroupoid.{0}) : Type 0 :=
  Quotient (totalMorSetoid R G)

private def freeMorSrc {R : CommSemiring.{0}} {G : SmallGroupoid.{0}} :
    FreeMor R G → FinSuppMeas R G.Obj :=
  Quotient.lift (fun t => t.a) (fun _ _ h => h.1)

private def freeMorTgt {R : CommSemiring.{0}} {G : SmallGroupoid.{0}} :
    FreeMor R G → FinSuppMeas R G.Obj :=
  Quotient.lift (fun t => t.b) (fun _ _ h => h.2.1)

private def freeMorZero (R : CommSemiring.{0}) (G : SmallGroupoid.{0}) : FreeMor R G :=
  Quotient.mk (totalMorSetoid R G) ⟨measZero R G.Obj, measZero R G.Obj, .zero⟩

private def freeMorAdd {R : CommSemiring.{0}} {G : SmallGroupoid.{0}} :
    FreeMor R G → FreeMor R G → FreeMor R G :=
  Quotient.lift₂ (fun t₁ t₂ => Quotient.mk (totalMorSetoid R G) ⟨_, _, .add t₁.term t₂.term⟩)
    (fun _ _ _ _ h₁ h₂ => Quotient.sound
      ⟨by dsimp only; rw [h₁.1, h₂.1], by dsimp only; rw [h₁.2.1, h₂.2.1],
       fun M Φ => by
         change M.Mor.add (evalMorTerm M Φ _).1 (evalMorTerm M Φ _).1 =
           M.Mor.add (evalMorTerm M Φ _).1 (evalMorTerm M Φ _).1
         rw [h₁.2.2 M Φ, h₂.2.2 M Φ]⟩)

private def freeMorSmul {R : CommSemiring.{0}} {G : SmallGroupoid.{0}} (r : R.Carrier) :
    FreeMor R G → FreeMor R G :=
  Quotient.lift (fun t => Quotient.mk (totalMorSetoid R G) ⟨_, _, .smul r t.term⟩)
    (fun _ _ h => Quotient.sound
      ⟨by dsimp only; rw [h.1], by dsimp only; rw [h.2.1],
       fun M Φ => by
         change M.Mor.smul r (evalMorTerm M Φ _).1 = M.Mor.smul r (evalMorTerm M Φ _).1
         rw [h.2.2 M Φ]⟩)

private abbrev freeMorSemimodule (R : CommSemiring.{0}) (G : SmallGroupoid.{0}) :
    CommSemimodule.{0} R where
  Carrier := FreeMor R G
  zero := freeMorZero R G
  add := freeMorAdd
  smul := freeMorSmul
  add_assoc x y z := Quotient.inductionOn₃ x y z (fun _ _ _ =>
    Quotient.sound ⟨(freeSemimodule R G.Obj).add_assoc _ _ _,
      (freeSemimodule R G.Obj).add_assoc _ _ _,
      fun M _ => M.Mor.add_assoc _ _ _⟩)
  add_comm x y := Quotient.inductionOn₂ x y (fun _ _ =>
    Quotient.sound ⟨(freeSemimodule R G.Obj).add_comm _ _,
      (freeSemimodule R G.Obj).add_comm _ _,
      fun M _ => M.Mor.add_comm _ _⟩)
  zero_add x := Quotient.inductionOn x (fun _ =>
    Quotient.sound ⟨(freeSemimodule R G.Obj).zero_add _,
      (freeSemimodule R G.Obj).zero_add _,
      fun M _ => M.Mor.zero_add _⟩)
  smul_add r x y := Quotient.inductionOn₂ x y (fun _ _ =>
    Quotient.sound ⟨(freeSemimodule R G.Obj).smul_add r _ _,
      (freeSemimodule R G.Obj).smul_add r _ _,
      fun M _ => M.Mor.smul_add r _ _⟩)
  add_smul r s x := Quotient.inductionOn x (fun _ =>
    Quotient.sound ⟨(freeSemimodule R G.Obj).add_smul r s _,
      (freeSemimodule R G.Obj).add_smul r s _,
      fun M _ => M.Mor.add_smul r s _⟩)
  mul_smul r s x := Quotient.inductionOn x (fun _ =>
    Quotient.sound ⟨(freeSemimodule R G.Obj).mul_smul r s _,
      (freeSemimodule R G.Obj).mul_smul r s _,
      fun M _ => M.Mor.mul_smul r s _⟩)
  one_smul x := Quotient.inductionOn x (fun _ =>
    Quotient.sound ⟨(freeSemimodule R G.Obj).one_smul _,
      (freeSemimodule R G.Obj).one_smul _,
      fun M _ => M.Mor.one_smul _⟩)
  zero_smul x := Quotient.inductionOn x (fun _ =>
    Quotient.sound ⟨(freeSemimodule R G.Obj).zero_smul _,
      (freeSemimodule R G.Obj).zero_smul _,
      fun M _ => M.Mor.zero_smul _⟩)
  smul_zero r := Quotient.sound ⟨(freeSemimodule R G.Obj).smul_zero r,
    (freeSemimodule R G.Obj).smul_zero r,
    fun M _ => M.Mor.smul_zero r⟩

private def freeMorId {R : CommSemiring.{0}} {G : SmallGroupoid.{0}}
    (a : FinSuppMeas R G.Obj) : FreeMor R G :=
  Quotient.mk (totalMorSetoid R G) ⟨a, a, .idMor a⟩

private def freeMorInv {R : CommSemiring.{0}} {G : SmallGroupoid.{0}} :
    FreeMor R G → FreeMor R G :=
  Quotient.lift (fun t => Quotient.mk (totalMorSetoid R G) ⟨t.b, t.a, .inv t.term⟩)
    (fun _ _ h => Quotient.sound
      ⟨h.2.1, h.1, fun M Φ => by
        change M.inv.toFun (evalMorTerm M Φ _).1 = M.inv.toFun (evalMorTerm M Φ _).1
        rw [h.2.2 M Φ]⟩)

private theorem evalMorTerm_cast {R : CommSemiring.{0}} {G : SmallGroupoid.{0}}
    (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M))
    {a₁ a₂ b : FinSuppMeas R G.Obj} (h : a₁ = a₂) (t : MorTerm R G a₁ b) :
    (evalMorTerm M Φ (h ▸ t)).1 = (evalMorTerm M Φ t).1 := by
  cases h; rfl

private theorem evalMorTerm_cast_right {R : CommSemiring.{0}} {G : SmallGroupoid.{0}}
    (M : SemimodGpd.{0} R) (Φ : GpdFunctor G (forgetSemimodGpd M))
    {a b₁ b₂ : FinSuppMeas R G.Obj} (h : b₁ = b₂) (t : MorTerm R G a b₁) :
    (evalMorTerm M Φ (h ▸ t)).1 = (evalMorTerm M Φ t).1 := by
  cases h; rfl

private def freeMorComp {R : CommSemiring.{0}} {G : SmallGroupoid.{0}}
    (g f : FreeMor R G) (h : freeMorSrc g = freeMorTgt f) : FreeMor R G :=
  Quotient.hrecOn₂ (φ := fun g f => freeMorSrc g = freeMorTgt f → FreeMor R G) g f
    (fun t₂ t₁ => fun (h' : t₂.a = t₁.b) =>
      Quotient.mk (totalMorSetoid R G) ⟨t₁.a, t₂.b, .comp (h' ▸ t₂.term) t₁.term⟩)
    (fun t₂ t₁ t₂' t₁' h₂ h₁ => by
      refine Function.hfunext (by rw [h₂.1, h₁.2.1]) (fun p q _ => ?_)
      refine heq_of_eq (Quotient.sound ⟨h₁.1, h₂.2.1, fun M Φ => ?_⟩)
      change M.comp (evalMorTerm M Φ (p ▸ t₂.term)).1 (evalMorTerm M Φ t₁.term).1 _ =
        M.comp (evalMorTerm M Φ (q ▸ t₂'.term)).1 (evalMorTerm M Φ t₁'.term).1 _
      have hg : (evalMorTerm M Φ (p ▸ t₂.term)).1 = (evalMorTerm M Φ (q ▸ t₂'.term)).1 := by
        rw [evalMorTerm_cast, evalMorTerm_cast, h₂.2.2 M Φ]
      have hf : (evalMorTerm M Φ t₁.term).1 = (evalMorTerm M Φ t₁'.term).1 := h₁.2.2 M Φ
      have hcomp_congr : ∀ {x₁ x₂ y₁ y₂ : M.Mor.Carrier} (hx : x₁ = x₂) (hy : y₁ = y₂)
          (e₁ : M.src.toFun x₁ = M.tgt.toFun y₁) (e₂ : M.src.toFun x₂ = M.tgt.toFun y₂),
          M.comp x₁ y₁ e₁ = M.comp x₂ y₂ e₂ := by
        intro _ _ _ _ hx hy _ _; cases hx; cases hy; rfl
      exact hcomp_congr hg hf _ _)
    h

private theorem freeMorComp_mk {R : CommSemiring.{0}} {G : SmallGroupoid.{0}}
    (t₂ t₁ : TotalMorTerm R G) (h : t₂.a = t₁.b) :
    freeMorComp (Quotient.mk (totalMorSetoid R G) t₂) (Quotient.mk (totalMorSetoid R G) t₁) h =
      Quotient.mk (totalMorSetoid R G) ⟨t₁.a, t₂.b, .comp (h ▸ t₂.term) t₁.term⟩ := rfl

private theorem m_comp_congr {R : CommSemiring.{0}} (M : SemimodGpd.{0} R)
    {x₁ x₂ y₁ y₂ : M.Mor.Carrier} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (e₁ : M.src.toFun x₁ = M.tgt.toFun y₁) (e₂ : M.src.toFun x₂ = M.tgt.toFun y₂) :
    M.comp x₁ y₁ e₁ = M.comp x₂ y₂ e₂ := by
  cases hx; cases hy; rfl

private abbrev freeSemimodGpd (R : CommSemiring.{0}) (G : SmallGroupoid.{0}) : SemimodGpd.{0} R where
  Ob := freeSemimodule R G.Obj
  Mor := freeMorSemimodule R G
  src :=
    { toFun := freeMorSrc
      map_zero := rfl
      map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
      map_smul := fun _ x => Quotient.inductionOn x (fun _ => rfl) }
  tgt :=
    { toFun := freeMorTgt
      map_zero := rfl
      map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
      map_smul := fun _ x => Quotient.inductionOn x (fun _ => rfl) }
  idMor :=
    { toFun := freeMorId
      map_zero := Quotient.sound ⟨rfl, rfl, fun M _ => M.idMor.map_zero⟩
      map_add := fun a b => Quotient.sound ⟨rfl, rfl, fun M Φ =>
        (congrArg M.idMor.toFun (measEval_add M.Ob Φ.onObj a b)).trans (M.idMor.map_add _ _)⟩
      map_smul := fun r a => Quotient.sound ⟨rfl, rfl, fun M Φ =>
        (congrArg M.idMor.toFun (measEval_smul M.Ob Φ.onObj r a)).trans (M.idMor.map_smul r _)⟩ }
  inv :=
    { toFun := freeMorInv
      map_zero := Quotient.sound ⟨rfl, rfl, fun M _ => M.inv.map_zero⟩
      map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ =>
        Quotient.sound ⟨rfl, rfl, fun M _ => M.inv.map_add _ _⟩)
      map_smul := fun r x => Quotient.inductionOn x (fun _ =>
        Quotient.sound ⟨rfl, rfl, fun M _ => M.inv.map_smul r _⟩) }
  comp := freeMorComp
  src_id _ := rfl
  tgt_id _ := rfl
  src_inv f := Quotient.inductionOn f (fun _ => rfl)
  tgt_inv f := Quotient.inductionOn f (fun _ => rfl)
  src_comp g f := Quotient.inductionOn₂ g f (fun _ _ _ => rfl)
  tgt_comp g f := Quotient.inductionOn₂ g f (fun _ _ _ => rfl)
  comp_id_left f := Quotient.inductionOn f (fun t =>
    Quotient.sound ⟨rfl, rfl, fun M Φ =>
      (m_comp_congr M (congrArg M.idMor.toFun (evalMorTerm M Φ t.term).2.2.symm) rfl _ _).trans
        (M.comp_id_left (evalMorTerm M Φ t.term).1)⟩)
  comp_id_right f := Quotient.inductionOn f (fun t =>
    Quotient.sound ⟨rfl, rfl, fun M Φ =>
      (m_comp_congr M rfl (congrArg M.idMor.toFun (evalMorTerm M Φ t.term).2.1.symm) _ _).trans
        (M.comp_id_right (evalMorTerm M Φ t.term).1)⟩)
  comp_assoc h g f := Quotient.inductionOn₃ h g f (fun t₃ t₂ t₁ h₁ h₂ =>
    Quotient.sound ⟨rfl, rfl, fun M Φ => by
      have h₁' : t₃.a = t₂.b := h₁
      have h₂' : t₂.a = t₁.b := h₂
      have heq := M.comp_assoc (evalMorTerm M Φ t₃.term).1 (evalMorTerm M Φ t₂.term).1
        (evalMorTerm M Φ t₁.term).1
        ((evalMorTerm M Φ t₃.term).2.1.trans ((congrArg (measEval M.Ob Φ.onObj) h₁').trans (evalMorTerm M Φ t₂.term).2.2.symm))
        ((evalMorTerm M Φ t₂.term).2.1.trans ((congrArg (measEval M.Ob Φ.onObj) h₂').trans (evalMorTerm M Φ t₁.term).2.2.symm))
      have hLHS0 : (evalMorTerm M Φ (MorTerm.comp (h₁' ▸ t₃.term) t₂.term)).1 =
          M.comp (evalMorTerm M Φ t₃.term).1 (evalMorTerm M Φ t₂.term).1
            ((evalMorTerm M Φ t₃.term).2.1.trans ((congrArg (measEval M.Ob Φ.onObj) h₁').trans (evalMorTerm M Φ t₂.term).2.2.symm)) :=
        m_comp_congr M (evalMorTerm_cast M Φ h₁' t₃.term) rfl _ _
      have hLHS : (evalMorTerm M Φ (h₂' ▸ MorTerm.comp (h₁' ▸ t₃.term) t₂.term)).1 =
          M.comp (evalMorTerm M Φ t₃.term).1 (evalMorTerm M Φ t₂.term).1
            ((evalMorTerm M Φ t₃.term).2.1.trans ((congrArg (measEval M.Ob Φ.onObj) h₁').trans (evalMorTerm M Φ t₂.term).2.2.symm)) :=
        (evalMorTerm_cast M Φ h₂' (MorTerm.comp (h₁' ▸ t₃.term) t₂.term)).trans hLHS0
      exact (m_comp_congr M hLHS rfl _ _).trans
        (heq.trans (m_comp_congr M (evalMorTerm_cast M Φ h₁' t₃.term).symm
          (m_comp_congr M (evalMorTerm_cast M Φ h₂' t₂.term).symm rfl _ _) _ _))⟩)
  comp_inv_left f := Quotient.inductionOn f (fun t =>
    Quotient.sound ⟨rfl, rfl, fun M Φ =>
      (M.comp_inv_left (evalMorTerm M Φ t.term).1).trans
        (congrArg M.idMor.toFun (evalMorTerm M Φ t.term).2.1)⟩)
  comp_inv_right f := Quotient.inductionOn f (fun t =>
    Quotient.sound ⟨rfl, rfl, fun M Φ =>
      (M.comp_inv_right (evalMorTerm M Φ t.term).1).trans
        (congrArg M.idMor.toFun (evalMorTerm M Φ t.term).2.2)⟩)
  comp_zero := Quotient.sound ⟨rfl, rfl, fun M _ => M.comp_zero⟩
  comp_add g₁ f₁ g₂ f₂ := Quotient.inductionOn₂ g₁ f₁ (fun tg₁ tf₁ => Quotient.inductionOn₂ g₂ f₂ (fun tg₂ tf₂ h₁ h₂ =>
    Quotient.sound ⟨rfl, rfl, fun M Φ => by
      have h₁' : tg₁.a = tf₁.b := h₁
      have h₂' : tg₂.a = tf₂.b := h₂
      have hsum : measAdd tg₁.a tg₂.a = measAdd tf₁.b tf₂.b := congrArg₂ measAdd h₁' h₂'
      change M.comp (evalMorTerm M Φ (hsum ▸ MorTerm.add tg₁.term tg₂.term)).1
          (M.Mor.add (evalMorTerm M Φ tf₁.term).1 (evalMorTerm M Φ tf₂.term).1) _ =
        M.Mor.add (M.comp (evalMorTerm M Φ (h₁' ▸ tg₁.term)).1 (evalMorTerm M Φ tf₁.term).1 _)
          (M.comp (evalMorTerm M Φ (h₂' ▸ tg₂.term)).1 (evalMorTerm M Φ tf₂.term).1 _)
      have hcast := evalMorTerm_cast M Φ hsum (MorTerm.add tg₁.term tg₂.term)
      have hc1 := evalMorTerm_cast M Φ h₁' tg₁.term
      have hc2 := evalMorTerm_cast M Φ h₂' tg₂.term
      have hadd := M.comp_add (evalMorTerm M Φ tg₁.term).1 (evalMorTerm M Φ tf₁.term).1
        (evalMorTerm M Φ tg₂.term).1 (evalMorTerm M Φ tf₂.term).1
        ((evalMorTerm M Φ tg₁.term).2.1.trans ((congrArg (measEval M.Ob Φ.onObj) h₁').trans (evalMorTerm M Φ tf₁.term).2.2.symm))
        ((evalMorTerm M Φ tg₂.term).2.1.trans ((congrArg (measEval M.Ob Φ.onObj) h₂').trans (evalMorTerm M Φ tf₂.term).2.2.symm))
      exact (m_comp_congr M hcast rfl _ _).trans (hadd.trans
        (congrArg₂ M.Mor.add (m_comp_congr M hc1.symm rfl _ _) (m_comp_congr M hc2.symm rfl _ _)))⟩))
  comp_smul r g f := Quotient.inductionOn₂ g f (fun tg tf h =>
    Quotient.sound ⟨rfl, rfl, fun M Φ => by
      have h' : tg.a = tf.b := h
      have hsm_eq : measSmul r tg.a = measSmul r tf.b := congrArg (measSmul r) h'
      change M.comp (evalMorTerm M Φ (hsm_eq ▸ MorTerm.smul r tg.term)).1
          (M.Mor.smul r (evalMorTerm M Φ tf.term).1) _ =
        M.Mor.smul r (M.comp (evalMorTerm M Φ (h' ▸ tg.term)).1 (evalMorTerm M Φ tf.term).1 _)
      have hcast := evalMorTerm_cast M Φ hsm_eq (MorTerm.smul r tg.term)
      have hc := evalMorTerm_cast M Φ h' tg.term
      have hsm := M.comp_smul r (evalMorTerm M Φ tg.term).1 (evalMorTerm M Φ tf.term).1
        ((evalMorTerm M Φ tg.term).2.1.trans ((congrArg (measEval M.Ob Φ.onObj) h').trans (evalMorTerm M Φ tf.term).2.2.symm))
      exact (m_comp_congr M hcast rfl _ _).trans (hsm.trans
        (congrArg (M.Mor.smul r) (m_comp_congr M hc.symm rfl _ _)))⟩)

private def etaGpd (R : CommSemiring.{0}) (G : SmallGroupoid.{0}) :
    GpdFunctor G (forgetSemimodGpd (freeSemimodGpd R G)) where
  onObj x := dirac x
  onMor f := Quotient.mk (totalMorSetoid R G) ⟨dirac (G.src f), dirac (G.tgt f), .ofMor f⟩
  map_src _ := rfl
  map_tgt _ := rfl
  map_id x := Quotient.sound ⟨congrArg dirac (G.src_id x), congrArg dirac (G.tgt_id x), fun M Φ =>
    (Φ.map_id x).trans (congrArg M.idMor.toFun (measEval_dirac M.Ob Φ.onObj x).symm)⟩
  map_inv f := Quotient.sound ⟨congrArg dirac (G.src_inv f), congrArg dirac (G.tgt_inv f), fun M Φ => Φ.map_inv f⟩
  map_comp g f h := Quotient.sound ⟨congrArg dirac (G.src_comp g f h), congrArg dirac (G.tgt_comp g f h), fun M Φ => by
    change Φ.onMor (G.comp g f h) =
      M.comp (evalMorTerm M Φ ((congrArg dirac h) ▸ MorTerm.ofMor g)).1 (Φ.onMor f) _
    rw [Φ.map_comp g f h]
    exact m_comp_congr M (evalMorTerm_cast M Φ (congrArg dirac h) (MorTerm.ofMor g)).symm rfl _ _⟩

private def liftGpd {R : CommSemiring.{0}} {G : SmallGroupoid.{0}} {M : SemimodGpd.{0} R}
    (Φ : GpdFunctor G (forgetSemimodGpd M)) : SemimodGpdHom (freeSemimodGpd R G) M where
  onObj := measEvalHom M.Ob Φ.onObj
  onMor :=
    { toFun := Quotient.lift (fun t => (evalMorTerm M Φ t.term).1) (fun _ _ h => h.2.2 M Φ)
      map_zero := rfl
      map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
      map_smul := fun _ x => Quotient.inductionOn x (fun _ => rfl) }
  map_src f := Quotient.inductionOn f (fun t => (evalMorTerm M Φ t.term).2.1)
  map_tgt f := Quotient.inductionOn f (fun t => (evalMorTerm M Φ t.term).2.2)
  map_id _ := rfl
  map_inv f := Quotient.inductionOn f (fun _ => rfl)
  map_comp g f := Quotient.inductionOn₂ g f (fun tg tf h => by
    have h' : tg.a = tf.b := h
    change M.comp (evalMorTerm M Φ (h' ▸ tg.term)).1 (evalMorTerm M Φ tf.term).1 _ =
      M.comp (evalMorTerm M Φ tg.term).1 (evalMorTerm M Φ tf.term).1 _
    exact m_comp_congr M (evalMorTerm_cast M Φ h' tg.term) rfl _ _)

private theorem semimodHom_ext {R : CommSemiring.{0}} {M N : CommSemimodule.{0} R}
    {f g : SemimodHom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [SemimodHom.mk.injEq]; exact funext h

private theorem semimodGpdHom_ext {R : CommSemiring.{0}} {G H : SemimodGpd.{0} R}
    {f g : SemimodGpdHom G H}
    (hObj : ∀ x, f.onObj.toFun x = g.onObj.toFun x)
    (hMor : ∀ m, f.onMor.toFun m = g.onMor.toFun m) : f = g := by
  cases f; cases g
  simp only [SemimodGpdHom.mk.injEq]
  exact ⟨semimodHom_ext hObj, semimodHom_ext hMor⟩

private theorem liftGpd_unique {R : CommSemiring.{0}} {G : SmallGroupoid.{0}} {M : SemimodGpd.{0} R}
    (Φ : GpdFunctor G (forgetSemimodGpd M)) (Ψ : SemimodGpdHom (freeSemimodGpd R G) M)
    (hObj : ∀ x, Ψ.onObj.toFun ((etaGpd R G).onObj x) = Φ.onObj x)
    (hMor : ∀ f, Ψ.onMor.toFun ((etaGpd R G).onMor f) = Φ.onMor f) :
    Ψ = liftGpd Φ := by
  have hObEq : ∀ a, Ψ.onObj.toFun a = measEval M.Ob Φ.onObj a := fun a =>
    Quotient.inductionOn a (fun l => by
      have h1 := evalList_hom Ψ.onObj dirac l
      have h2 := congrArg Ψ.onObj.toFun (evalList_free_dirac l).symm
      have h3 : evalList M.Ob (fun x => Ψ.onObj.toFun (dirac x)) l = evalList M.Ob Φ.onObj l :=
        congrArg (fun k => evalList M.Ob k l) (funext hObj)
      exact h2.trans (h1.trans h3))
  refine semimodGpdHom_ext hObEq (fun m => Quotient.inductionOn m (fun t => ?_))
  rcases t with ⟨a, b, term⟩
  induction term with
  | ofMor f => exact hMor f
  | zero => exact Ψ.onMor.map_zero
  | idMor a =>
      have hi := Ψ.map_id a
      exact hi.trans (congrArg M.idMor.toFun (hObEq a))
  | add t₁ t₂ ih₁ ih₂ =>
      have ha := Ψ.onMor.map_add (Quotient.mk _ ⟨_, _, t₁⟩) (Quotient.mk _ ⟨_, _, t₂⟩)
      exact ha.trans (congrArg₂ M.Mor.add ih₁ ih₂)
  | smul r t ih =>
      have hs := Ψ.onMor.map_smul r (Quotient.mk _ ⟨_, _, t⟩)
      exact hs.trans (congrArg (M.Mor.smul r) ih)
  | inv t ih =>
      have hi := Ψ.map_inv (Quotient.mk _ ⟨_, _, t⟩)
      exact hi.trans (congrArg M.inv.toFun ih)
  | comp t₂ t₁ ih₂ ih₁ =>
      have hc := Ψ.map_comp (Quotient.mk _ ⟨_, _, t₂⟩) (Quotient.mk _ ⟨_, _, t₁⟩) rfl
      exact hc.trans (m_comp_congr M ih₂ ih₁ _ _)

private theorem clause3 (R : CommSemiring.{0}) :
    ∃ (F : SmallGroupoid.{0} → SemimodGpd.{0} R)
      (etaG : ∀ G, GpdFunctor G (forgetSemimodGpd (F G))),
      (∀ G, (F G).Ob.Carrier = FinSuppMeas R G.Obj) ∧
      (∀ (G : SmallGroupoid.{0}) (M : SemimodGpd.{0} R)
          (Φ : GpdFunctor G (forgetSemimodGpd M)),
        ∃! Ψ : SemimodGpdHom (F G) M,
          (∀ x, Ψ.onObj.toFun ((etaG G).onObj x) = Φ.onObj x) ∧
          (∀ f, Ψ.onMor.toFun ((etaG G).onMor f) = Φ.onMor f)) := by
  refine ⟨freeSemimodGpd R, etaGpd R, fun _ => rfl, fun G M Φ => ?_⟩
  refine ⟨liftGpd Φ, ⟨fun x => measEval_dirac M.Ob Φ.onObj x, fun _ => rfl⟩,
    fun Ψ hΨ => liftGpd_unique Φ Ψ hΨ.1 hΨ.2⟩

/-! ### Part 4: Eilenberg–Moore Category on Groupoids `Gpd^{H̃_R} ≅ SemimodGpd_R` -/

private abbrev gpdCat : SmallCat.{1, 0} where
  Obj := SmallGroupoid.{0}
  Hom := GpdFunctor.{0}
  id := fun _ => ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  comp := fun Ψ Φ =>
    ⟨fun x => Ψ.onObj (Φ.onObj x),
     fun f => Ψ.onMor (Φ.onMor f),
     fun f => by rw [Ψ.map_src, Φ.map_src],
     fun f => by rw [Ψ.map_tgt, Φ.map_tgt],
     fun x => by rw [Φ.map_id, Ψ.map_id],
     fun f => by rw [Φ.map_inv, Ψ.map_inv],
     fun g f h => by rw [Φ.map_comp, Ψ.map_comp]⟩
  comp_id_left := fun _ => rfl
  comp_id_right := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private theorem gpdFunctor_ext {G H : SmallGroupoid.{0}} {Φ Ψ : GpdFunctor G H}
    (hObj : ∀ x, Φ.onObj x = Ψ.onObj x) (hMor : ∀ f, Φ.onMor f = Ψ.onMor f) : Φ = Ψ := by
  cases Φ; cases Ψ
  simp only [GpdFunctor.mk.injEq]
  exact ⟨funext hObj, funext hMor⟩

private def forgetHom {R : CommSemiring.{0}} {G H : SemimodGpd.{0} R}
    (Ψ : SemimodGpdHom G H) : GpdFunctor (forgetSemimodGpd G) (forgetSemimodGpd H) where
  onObj := Ψ.onObj.toFun
  onMor := Ψ.onMor.toFun
  map_src := Ψ.map_src
  map_tgt := Ψ.map_tgt
  map_id := Ψ.map_id
  map_inv := Ψ.map_inv
  map_comp := Ψ.map_comp

private def semimodGpdComp {R : CommSemiring.{0}} {G H K : SemimodGpd.{0} R}
    (Ψ : SemimodGpdHom H K) (Φ : SemimodGpdHom G H) : SemimodGpdHom G K where
  onObj :=
    { toFun := fun x => Ψ.onObj.toFun (Φ.onObj.toFun x)
      map_zero := by rw [Φ.onObj.map_zero, Ψ.onObj.map_zero]
      map_add := fun x y => by rw [Φ.onObj.map_add, Ψ.onObj.map_add]
      map_smul := fun r x => by rw [Φ.onObj.map_smul, Ψ.onObj.map_smul] }
  onMor :=
    { toFun := fun f => Ψ.onMor.toFun (Φ.onMor.toFun f)
      map_zero := by rw [Φ.onMor.map_zero, Ψ.onMor.map_zero]
      map_add := fun f g => by rw [Φ.onMor.map_add, Ψ.onMor.map_add]
      map_smul := fun r f => by rw [Φ.onMor.map_smul, Ψ.onMor.map_smul] }
  map_src f := by rw [Ψ.map_src, Φ.map_src]
  map_tgt f := by rw [Ψ.map_tgt, Φ.map_tgt]
  map_id x := by dsimp only; rw [Φ.map_id, Ψ.map_id]
  map_inv f := by dsimp only; rw [Φ.map_inv, Ψ.map_inv]
  map_comp g f h := by dsimp only; rw [Φ.map_comp, Ψ.map_comp]

private def semimodGpdId {R : CommSemiring.{0}} (G : SemimodGpd.{0} R) : SemimodGpdHom G G where
  onObj := ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  onMor := ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  map_src _ := rfl
  map_tgt _ := rfl
  map_id _ := rfl
  map_inv _ := rfl
  map_comp _ _ _ := rfl

private def freeMap {R : CommSemiring.{0}} {G H : SmallGroupoid.{0}}
    (Φ : GpdFunctor G H) : SemimodGpdHom (freeSemimodGpd R G) (freeSemimodGpd R H) :=
  liftGpd (gpdCat.comp (etaGpd R H) Φ)

private def counitGpd {R : CommSemiring.{0}} (M : SemimodGpd.{0} R) :
    SemimodGpdHom (freeSemimodGpd R (forgetSemimodGpd M)) M :=
  liftGpd (gpdCat.id (forgetSemimodGpd M))

private def gpdMonad (R : CommSemiring.{0}) : CatMonad gpdCat where
  T :=
    { onObj := fun G => forgetSemimodGpd (freeSemimodGpd R G)
      onHom := fun Φ => forgetHom (freeMap Φ)
      map_id := fun G => by
        have h : freeMap (gpdCat.id G) = semimodGpdId (freeSemimodGpd R G) := by
          symm
          exact liftGpd_unique _ _ (fun _ => rfl) (fun _ => rfl)
        exact congrArg forgetHom h
      map_comp := fun {G H K} Ψ Φ => by
        have h : freeMap (R := R) (gpdCat.comp Ψ Φ) =
            semimodGpdComp (freeMap (R := R) Ψ) (freeMap (R := R) Φ) := by
          symm
          refine liftGpd_unique _ _ (fun x => ?_) (fun _ => rfl)
          exact (congrArg (freeMap (R := R) Ψ).onObj.toFun
            (measEval_dirac (freeSemimodule R H.Obj) (fun y => dirac (Φ.onObj y)) x)).trans
            (measEval_dirac (freeSemimodule R K.Obj) (fun y => dirac (Ψ.onObj y)) (Φ.onObj x))
        exact congrArg forgetHom h }
  eta := fun G => etaGpd R G
  mu := fun G => forgetHom (counitGpd (freeSemimodGpd R G))
  eta_nat := fun {G H} Φ => gpdFunctor_ext
    (fun x => measEval_dirac (freeSemimodule R H.Obj) (fun y => dirac (Φ.onObj y)) x)
    (fun _ => rfl)
  mu_nat := fun {G H} Φ => by
    have h : semimodGpdComp (freeMap Φ) (counitGpd (freeSemimodGpd R G)) =
        semimodGpdComp (counitGpd (freeSemimodGpd R H)) (freeMap (forgetHom (freeMap Φ))) := by
      have h1 := liftGpd_unique (forgetHom (freeMap Φ))
        (semimodGpdComp (freeMap Φ) (counitGpd (freeSemimodGpd R G)))
        (fun a => congrArg (freeMap (R := R) Φ).onObj.toFun
          (measEval_dirac (freeSemimodule R G.Obj) id a))
        (fun _ => rfl)
      have h2 := liftGpd_unique (forgetHom (freeMap Φ))
        (semimodGpdComp (counitGpd (freeSemimodGpd R H)) (freeMap (forgetHom (freeMap Φ))))
        (fun a =>
          (congrArg (measEval (freeSemimodule R H.Obj) id)
            (measEval_dirac (freeSemimodule R (FinSuppMeas R H.Obj))
              (fun y => dirac ((freeMap (R := R) Φ).onObj.toFun y)) a)).trans
            (measEval_dirac (freeSemimodule R H.Obj) id ((freeMap (R := R) Φ).onObj.toFun a)))
        (fun _ => rfl)
      exact h1.trans h2.symm
    exact congrArg forgetHom h
  mu_eta_left := fun G => gpdFunctor_ext
    (fun a => measEval_dirac (freeSemimodule R G.Obj) id a)
    (fun _ => rfl)
  mu_eta_right := fun G => by
    have h : semimodGpdComp (counitGpd (freeSemimodGpd R G)) (freeMap (etaGpd R G)) =
        semimodGpdId (freeSemimodGpd R G) := by
      have h1 := liftGpd_unique (etaGpd R G)
        (semimodGpdComp (counitGpd (freeSemimodGpd R G)) (freeMap (etaGpd R G)))
        (fun x =>
          (congrArg (measEval (freeSemimodule R G.Obj) id)
            (measEval_dirac (freeSemimodule R (FinSuppMeas R G.Obj)) (fun y => dirac (dirac y)) x)).trans
            (measEval_dirac (freeSemimodule R G.Obj) id (dirac x)))
        (fun _ => rfl)
      have h2 := liftGpd_unique (etaGpd R G) (semimodGpdId (freeSemimodGpd R G))
        (fun _ => rfl) (fun _ => rfl)
      exact h1.trans h2.symm
    exact congrArg forgetHom h
  mu_assoc := fun G => by
    have h : semimodGpdComp (counitGpd (freeSemimodGpd R G))
          (counitGpd (freeSemimodGpd R (forgetSemimodGpd (freeSemimodGpd R G)))) =
        semimodGpdComp (counitGpd (freeSemimodGpd R G))
          (freeMap (forgetHom (counitGpd (freeSemimodGpd R G)))) := by
      have h1 := liftGpd_unique (forgetHom (counitGpd (freeSemimodGpd R G)))
        (semimodGpdComp (counitGpd (freeSemimodGpd R G))
          (counitGpd (freeSemimodGpd R (forgetSemimodGpd (freeSemimodGpd R G)))))
        (fun a => congrArg (measEval (freeSemimodule R G.Obj) id)
          (measEval_dirac (freeSemimodule R (FinSuppMeas R G.Obj)) id a))
        (fun _ => rfl)
      have h2 := liftGpd_unique (forgetHom (counitGpd (freeSemimodGpd R G)))
        (semimodGpdComp (counitGpd (freeSemimodGpd R G))
          (freeMap (forgetHom (counitGpd (freeSemimodGpd R G)))))
        (fun a =>
          (congrArg (measEval (freeSemimodule R G.Obj) id)
            (measEval_dirac (freeSemimodule R (FinSuppMeas R G.Obj))
              (fun y => dirac (measEval (freeSemimodule R G.Obj) id y)) a)).trans
            (measEval_dirac (freeSemimodule R G.Obj) id (measEval (freeSemimodule R G.Obj) id a)))
        (fun _ => rfl)
      exact h1.trans h2.symm
    exact congrArg forgetHom h

private def gpdAlgToSetAlg {R : CommSemiring.{0}} (A : EMAlgebra (gpdMonad R)) :
    EMAlgebra (setMonad R) where
  carrier := A.carrier.Obj
  alg := A.alg.onObj
  alg_unit := funext (fun x => congrFun (congrArg GpdFunctor.onObj A.alg_unit) x)
  alg_mul := funext (fun μ => congrFun (congrArg GpdFunctor.onObj A.alg_mul) μ)

private theorem gpd_alg_mor_unit {R : CommSemiring.{0}} (A : EMAlgebra (gpdMonad R))
    (f : A.carrier.Mor) :
    A.alg.onMor ((etaGpd R A.carrier).onMor f) = f :=
  congrFun (congrArg GpdFunctor.onMor A.alg_unit) f

private theorem gpd_alg_mor_mul {R : CommSemiring.{0}} (A : EMAlgebra (gpdMonad R))
    (m : FreeMor R (forgetSemimodGpd (freeSemimodGpd R A.carrier))) :
    A.alg.onMor ((counitGpd (freeSemimodGpd R A.carrier)).onMor.toFun m) =
      A.alg.onMor ((freeMap A.alg).onMor.toFun m) :=
  congrFun (congrArg GpdFunctor.onMor A.alg_mul) m

private theorem gpd_alg_mor_add {R : CommSemiring.{0}} (A : EMAlgebra (gpdMonad R))
    (m₁ m₂ : FreeMor R A.carrier) :
    A.alg.onMor (freeMorAdd m₁ m₂) =
      A.alg.onMor (freeMorAdd ((etaGpd R A.carrier).onMor (A.alg.onMor m₁))
        ((etaGpd R A.carrier).onMor (A.alg.onMor m₂))) := by
  let big : FreeMor R (forgetSemimodGpd (freeSemimodGpd R A.carrier)) :=
    freeMorAdd ((etaGpd R _).onMor m₁) ((etaGpd R _).onMor m₂)
  exact gpd_alg_mor_mul A big

private theorem gpd_alg_mor_smul {R : CommSemiring.{0}} (A : EMAlgebra (gpdMonad R))
    (r : R.Carrier) (m : FreeMor R A.carrier) :
    A.alg.onMor (freeMorSmul r m) =
      A.alg.onMor (freeMorSmul r ((etaGpd R A.carrier).onMor (A.alg.onMor m))) := by
  let big : FreeMor R (forgetSemimodGpd (freeSemimodGpd R A.carrier)) :=
    freeMorSmul r ((etaGpd R _).onMor m)
  exact gpd_alg_mor_mul A big

private def gpdEMToSemimodGpd {R : CommSemiring.{0}} (A : EMAlgebra (gpdMonad R)) :
    SemimodGpd.{0} R where
  Ob := emToSemimod (gpdAlgToSetAlg A)
  Mor :=
    { Carrier := A.carrier.Mor
      zero := A.alg.onMor (freeMorZero R A.carrier)
      add f g := A.alg.onMor (freeMorAdd ((etaGpd R A.carrier).onMor f) ((etaGpd R A.carrier).onMor g))
      smul r f := A.alg.onMor (freeMorSmul r ((etaGpd R A.carrier).onMor f))
      add_assoc f g h := by
        have h1 := gpd_alg_mor_add A
          (freeMorAdd ((etaGpd R A.carrier).onMor f) ((etaGpd R A.carrier).onMor g))
          ((etaGpd R A.carrier).onMor h)
        rw [gpd_alg_mor_unit] at h1
        have h2 := gpd_alg_mor_add A
          ((etaGpd R A.carrier).onMor f)
          (freeMorAdd ((etaGpd R A.carrier).onMor g) ((etaGpd R A.carrier).onMor h))
        rw [gpd_alg_mor_unit] at h2
        exact h1.symm.trans ((congrArg A.alg.onMor ((freeMorSemimodule R A.carrier).add_assoc
          ((etaGpd R A.carrier).onMor f) ((etaGpd R A.carrier).onMor g) ((etaGpd R A.carrier).onMor h))).trans h2)
      add_comm f g := congrArg A.alg.onMor ((freeMorSemimodule R A.carrier).add_comm
        ((etaGpd R A.carrier).onMor f) ((etaGpd R A.carrier).onMor g))
      zero_add f := by
        have h1 := gpd_alg_mor_add A (freeMorZero R A.carrier) ((etaGpd R A.carrier).onMor f)
        rw [gpd_alg_mor_unit] at h1
        exact h1.symm.trans ((congrArg A.alg.onMor ((freeMorSemimodule R A.carrier).zero_add _)).trans (gpd_alg_mor_unit A f))
      smul_add r f g := by
        have h1 := gpd_alg_mor_smul A r (freeMorAdd ((etaGpd R A.carrier).onMor f) ((etaGpd R A.carrier).onMor g))
        have h2 := congrArg A.alg.onMor ((freeMorSemimodule R A.carrier).smul_add r
          ((etaGpd R A.carrier).onMor f) ((etaGpd R A.carrier).onMor g))
        have h3 := gpd_alg_mor_add A (freeMorSmul r ((etaGpd R A.carrier).onMor f))
          (freeMorSmul r ((etaGpd R A.carrier).onMor g))
        exact h1.symm.trans (h2.trans h3)
      add_smul r s f :=
        (congrArg A.alg.onMor ((freeMorSemimodule R A.carrier).add_smul r s ((etaGpd R A.carrier).onMor f))).trans
          (gpd_alg_mor_add A (freeMorSmul r ((etaGpd R A.carrier).onMor f))
            (freeMorSmul s ((etaGpd R A.carrier).onMor f)))
      mul_smul r s f :=
        (congrArg A.alg.onMor ((freeMorSemimodule R A.carrier).mul_smul r s ((etaGpd R A.carrier).onMor f))).trans
          (gpd_alg_mor_smul A r (freeMorSmul s ((etaGpd R A.carrier).onMor f)))
      one_smul f :=
        (congrArg A.alg.onMor ((freeMorSemimodule R A.carrier).one_smul ((etaGpd R A.carrier).onMor f))).trans
          (gpd_alg_mor_unit A f)
      zero_smul f :=
        congrArg A.alg.onMor ((freeMorSemimodule R A.carrier).zero_smul ((etaGpd R A.carrier).onMor f))
      smul_zero r := by
        have h1 := gpd_alg_mor_smul A r (freeMorZero R A.carrier)
        exact h1.symm.trans (congrArg A.alg.onMor ((freeMorSemimodule R A.carrier).smul_zero r)) }
  src :=
    { toFun := A.carrier.src
      map_zero := A.alg.map_src (freeMorZero R A.carrier)
      map_add := fun f g => A.alg.map_src (freeMorAdd ((etaGpd R A.carrier).onMor f) ((etaGpd R A.carrier).onMor g))
      map_smul := fun r f => A.alg.map_src (freeMorSmul r ((etaGpd R A.carrier).onMor f)) }
  tgt :=
    { toFun := A.carrier.tgt
      map_zero := A.alg.map_tgt (freeMorZero R A.carrier)
      map_add := fun f g => A.alg.map_tgt (freeMorAdd ((etaGpd R A.carrier).onMor f) ((etaGpd R A.carrier).onMor g))
      map_smul := fun r f => A.alg.map_tgt (freeMorSmul r ((etaGpd R A.carrier).onMor f)) }
  idMor :=
    { toFun := A.carrier.idMor
      map_zero :=
        (A.alg.map_id (measZero R A.carrier.Obj)).symm.trans
          (congrArg A.alg.onMor (freeSemimodGpd R A.carrier).idMor.map_zero)
      map_add := fun x y => by
        have h1 := (A.alg.map_id (measAdd (dirac x) (dirac y))).symm
        have h2 := congrArg A.alg.onMor ((freeSemimodGpd R A.carrier).idMor.map_add (dirac x) (dirac y))
        have h3 := gpd_alg_mor_add A (freeMorId (dirac x)) (freeMorId (dirac y))
        have hx : A.alg.onMor (freeMorId (dirac x)) = A.carrier.idMor x :=
          (A.alg.map_id (dirac x)).trans (congrArg A.carrier.idMor (em_alg_dirac (gpdAlgToSetAlg A) x))
        have hy : A.alg.onMor (freeMorId (dirac y)) = A.carrier.idMor y :=
          (A.alg.map_id (dirac y)).trans (congrArg A.carrier.idMor (em_alg_dirac (gpdAlgToSetAlg A) y))
        exact h1.trans (h2.trans (h3.trans
          (congrArg A.alg.onMor
            (congrArg₂ (fun u v => freeMorAdd ((etaGpd R A.carrier).onMor u) ((etaGpd R A.carrier).onMor v)) hx hy))))
      map_smul := fun r x => by
        have h1 := (A.alg.map_id (measSmul r (dirac x))).symm
        have h2 := congrArg A.alg.onMor ((freeSemimodGpd R A.carrier).idMor.map_smul r (dirac x))
        have h3 := gpd_alg_mor_smul A r (freeMorId (dirac x))
        have hx : A.alg.onMor (freeMorId (dirac x)) = A.carrier.idMor x :=
          (A.alg.map_id (dirac x)).trans (congrArg A.carrier.idMor (em_alg_dirac (gpdAlgToSetAlg A) x))
        exact h1.trans (h2.trans (h3.trans
          (congrArg (fun u => A.alg.onMor (freeMorSmul r ((etaGpd R A.carrier).onMor u))) hx))) }
  inv :=
    { toFun := A.carrier.inv
      map_zero :=
        (A.alg.map_inv (freeMorZero R A.carrier)).symm.trans
          (congrArg A.alg.onMor (freeSemimodGpd R A.carrier).inv.map_zero)
      map_add := fun f g => by
        have h1 := (A.alg.map_inv (freeMorAdd ((etaGpd R A.carrier).onMor f) ((etaGpd R A.carrier).onMor g))).symm
        have h2 := congrArg A.alg.onMor ((freeSemimodGpd R A.carrier).inv.map_add
          ((etaGpd R A.carrier).onMor f) ((etaGpd R A.carrier).onMor g))
        have h3 := gpd_alg_mor_add A (freeMorInv ((etaGpd R A.carrier).onMor f))
          (freeMorInv ((etaGpd R A.carrier).onMor g))
        have hf : A.alg.onMor (freeMorInv ((etaGpd R A.carrier).onMor f)) = A.carrier.inv f :=
          (A.alg.map_inv ((etaGpd R A.carrier).onMor f)).trans (congrArg A.carrier.inv (gpd_alg_mor_unit A f))
        have hg : A.alg.onMor (freeMorInv ((etaGpd R A.carrier).onMor g)) = A.carrier.inv g :=
          (A.alg.map_inv ((etaGpd R A.carrier).onMor g)).trans (congrArg A.carrier.inv (gpd_alg_mor_unit A g))
        exact h1.trans (h2.trans (h3.trans
          (congrArg A.alg.onMor
            (congrArg₂ (fun u v => freeMorAdd ((etaGpd R A.carrier).onMor u) ((etaGpd R A.carrier).onMor v)) hf hg))))
      map_smul := fun r f => by
        have h1 := (A.alg.map_inv (freeMorSmul r ((etaGpd R A.carrier).onMor f))).symm
        have h2 := congrArg A.alg.onMor ((freeSemimodGpd R A.carrier).inv.map_smul r ((etaGpd R A.carrier).onMor f))
        have h3 := gpd_alg_mor_smul A r (freeMorInv ((etaGpd R A.carrier).onMor f))
        have hf : A.alg.onMor (freeMorInv ((etaGpd R A.carrier).onMor f)) = A.carrier.inv f :=
          (A.alg.map_inv ((etaGpd R A.carrier).onMor f)).trans (congrArg A.carrier.inv (gpd_alg_mor_unit A f))
        exact h1.trans (h2.trans (h3.trans
          (congrArg (fun u => A.alg.onMor (freeMorSmul r ((etaGpd R A.carrier).onMor u))) hf))) }
  comp := A.carrier.comp
  src_id := A.carrier.src_id
  tgt_id := A.carrier.tgt_id
  src_inv := A.carrier.src_inv
  tgt_inv := A.carrier.tgt_inv
  src_comp := A.carrier.src_comp
  tgt_comp := A.carrier.tgt_comp
  comp_id_left := A.carrier.comp_id_left
  comp_id_right := A.carrier.comp_id_right
  comp_assoc := A.carrier.comp_assoc
  comp_inv_left := A.carrier.comp_inv_left
  comp_inv_right := A.carrier.comp_inv_right
  comp_zero := by
    have h := A.alg.map_comp (freeMorZero R A.carrier) (freeMorZero R A.carrier) rfl
    rw [← h]
    exact congrArg A.alg.onMor (freeSemimodGpd R A.carrier).comp_zero
  comp_add g₁ f₁ g₂ f₂ h₁ h₂ := by
    have he₁ : freeMorSrc ((etaGpd R A.carrier).onMor g₁) = freeMorTgt ((etaGpd R A.carrier).onMor f₁) :=
      congrArg dirac h₁
    have he₂ : freeMorSrc ((etaGpd R A.carrier).onMor g₂) = freeMorTgt ((etaGpd R A.carrier).onMor f₂) :=
      congrArg dirac h₂
    have heSum : freeMorSrc (freeMorAdd ((etaGpd R A.carrier).onMor g₁) ((etaGpd R A.carrier).onMor g₂)) =
        freeMorTgt (freeMorAdd ((etaGpd R A.carrier).onMor f₁) ((etaGpd R A.carrier).onMor f₂)) :=
      congrArg₂ measAdd he₁ he₂
    have h1 := (A.alg.map_comp
      (freeMorAdd ((etaGpd R A.carrier).onMor g₁) ((etaGpd R A.carrier).onMor g₂))
      (freeMorAdd ((etaGpd R A.carrier).onMor f₁) ((etaGpd R A.carrier).onMor f₂)) heSum).symm
    have h2 := congrArg A.alg.onMor ((freeSemimodGpd R A.carrier).comp_add
      ((etaGpd R A.carrier).onMor g₁) ((etaGpd R A.carrier).onMor f₁)
      ((etaGpd R A.carrier).onMor g₂) ((etaGpd R A.carrier).onMor f₂) he₁ he₂)
    have h3 := gpd_alg_mor_add A
      (freeMorComp ((etaGpd R A.carrier).onMor g₁) ((etaGpd R A.carrier).onMor f₁) he₁)
      (freeMorComp ((etaGpd R A.carrier).onMor g₂) ((etaGpd R A.carrier).onMor f₂) he₂)
    have hcongr : ∀ {x₁ x₂ y₁ y₂ : A.carrier.Mor} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (e₁ : A.carrier.src x₁ = A.carrier.tgt y₁) (e₂ : A.carrier.src x₂ = A.carrier.tgt y₂),
        A.carrier.comp x₁ y₁ e₁ = A.carrier.comp x₂ y₂ e₂ := by
      intro _ _ _ _ hx hy _ _; cases hx; cases hy; rfl
    have hc₁ : A.alg.onMor (freeMorComp ((etaGpd R A.carrier).onMor g₁) ((etaGpd R A.carrier).onMor f₁) he₁) =
        A.carrier.comp g₁ f₁ h₁ :=
      (A.alg.map_comp ((etaGpd R A.carrier).onMor g₁) ((etaGpd R A.carrier).onMor f₁) he₁).trans (hcongr (gpd_alg_mor_unit A g₁) (gpd_alg_mor_unit A f₁) _ h₁)
    have hc₂ : A.alg.onMor (freeMorComp ((etaGpd R A.carrier).onMor g₂) ((etaGpd R A.carrier).onMor f₂) he₂) =
        A.carrier.comp g₂ f₂ h₂ :=
      (A.alg.map_comp ((etaGpd R A.carrier).onMor g₂) ((etaGpd R A.carrier).onMor f₂) he₂).trans (hcongr (gpd_alg_mor_unit A g₂) (gpd_alg_mor_unit A f₂) _ h₂)
    exact h1.trans (h2.trans (h3.trans
      (congrArg A.alg.onMor
        (congrArg₂ (fun u v => freeMorAdd ((etaGpd R A.carrier).onMor u) ((etaGpd R A.carrier).onMor v)) hc₁ hc₂))))
  comp_smul r g f h := by
    have he : freeMorSrc ((etaGpd R A.carrier).onMor g) = freeMorTgt ((etaGpd R A.carrier).onMor f) :=
      congrArg dirac h
    have heSm : freeMorSrc (freeMorSmul r ((etaGpd R A.carrier).onMor g)) =
        freeMorTgt (freeMorSmul r ((etaGpd R A.carrier).onMor f)) :=
      congrArg (measSmul r) he
    have h1 := (A.alg.map_comp
      (freeMorSmul r ((etaGpd R A.carrier).onMor g))
      (freeMorSmul r ((etaGpd R A.carrier).onMor f)) heSm).symm
    have h2 := congrArg A.alg.onMor ((freeSemimodGpd R A.carrier).comp_smul r
      ((etaGpd R A.carrier).onMor g) ((etaGpd R A.carrier).onMor f) he)
    have h3 := gpd_alg_mor_smul A r (freeMorComp ((etaGpd R A.carrier).onMor g) ((etaGpd R A.carrier).onMor f) he)
    have hcongr : ∀ {x₁ x₂ y₁ y₂ : A.carrier.Mor} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (e₁ : A.carrier.src x₁ = A.carrier.tgt y₁) (e₂ : A.carrier.src x₂ = A.carrier.tgt y₂),
        A.carrier.comp x₁ y₁ e₁ = A.carrier.comp x₂ y₂ e₂ := by
      intro _ _ _ _ hx hy _ _; cases hx; cases hy; rfl
    have hc : A.alg.onMor (freeMorComp ((etaGpd R A.carrier).onMor g) ((etaGpd R A.carrier).onMor f) he) =
        A.carrier.comp g f h :=
      (A.alg.map_comp ((etaGpd R A.carrier).onMor g) ((etaGpd R A.carrier).onMor f) he).trans (hcongr (gpd_alg_mor_unit A g) (gpd_alg_mor_unit A f) _ h)
    exact h1.trans (h2.trans (h3.trans
      (congrArg (fun u => A.alg.onMor (freeMorSmul r ((etaGpd R A.carrier).onMor u))) hc)))

private theorem gpd_alg_eq_counit {R : CommSemiring.{0}} (A : EMAlgebra (gpdMonad R)) :
    A.alg = forgetHom (counitGpd (gpdEMToSemimodGpd A)) := by
  refine gpdFunctor_ext (fun a => em_alg_eq_measEval (gpdAlgToSetAlg A) a)
    (fun m => Quotient.inductionOn m (fun t => ?_))
  rcases t with ⟨a, b, term⟩
  induction term with
  | ofMor f => exact gpd_alg_mor_unit A f
  | zero => rfl
  | idMor a =>
      have hi := A.alg.map_id a
      exact hi.trans (congrArg A.carrier.idMor (em_alg_eq_measEval (gpdAlgToSetAlg A) a))
  | add t₁ t₂ ih₁ ih₂ =>
      exact (gpd_alg_mor_add A (Quotient.mk _ ⟨_, _, t₁⟩) (Quotient.mk _ ⟨_, _, t₂⟩)).trans
        (congrArg A.alg.onMor
          (congrArg₂ (fun x y => freeMorAdd ((etaGpd R A.carrier).onMor x) ((etaGpd R A.carrier).onMor y)) ih₁ ih₂))
  | smul r t ih =>
      exact (gpd_alg_mor_smul A r (Quotient.mk _ ⟨_, _, t⟩)).trans
        (congrArg (fun x => A.alg.onMor (freeMorSmul r ((etaGpd R A.carrier).onMor x))) ih)
  | inv t ih =>
      have hi := A.alg.map_inv (Quotient.mk _ ⟨_, _, t⟩)
      exact hi.trans (congrArg A.carrier.inv ih)
  | comp t₂ t₁ ih₂ ih₁ =>
      have hc := A.alg.map_comp (Quotient.mk _ ⟨_, _, t₂⟩) (Quotient.mk _ ⟨_, _, t₁⟩) rfl
      have hcongr : ∀ {x₁ x₂ y₁ y₂ : A.carrier.Mor} (hx : x₁ = x₂) (hy : y₁ = y₂)
          (e₁ : A.carrier.src x₁ = A.carrier.tgt y₁) (e₂ : A.carrier.src x₂ = A.carrier.tgt y₂),
          A.carrier.comp x₁ y₁ e₁ = A.carrier.comp x₂ y₂ e₂ := by
        intro _ _ _ _ hx hy _ _; cases hx; cases hy; rfl
      exact hc.trans (hcongr ih₂ ih₁ _ _)

private def semimodGpdToEM {R : CommSemiring.{0}} (M : SemimodGpd.{0} R) :
    EMAlgebra (gpdMonad R) where
  carrier := forgetSemimodGpd M
  alg := forgetHom (counitGpd M)
  alg_unit := gpdFunctor_ext (fun x => measEval_dirac M.Ob id x) (fun _ => rfl)
  alg_mul := by
    have h1 := liftGpd_unique (forgetHom (counitGpd M))
      (semimodGpdComp (counitGpd M) (counitGpd (freeSemimodGpd R (forgetSemimodGpd M))))
      (fun a => congrArg (measEval M.Ob id)
        (measEval_dirac (freeSemimodule R M.Ob.Carrier) id a))
      (fun _ => rfl)
    have h2 := liftGpd_unique (forgetHom (counitGpd M))
      (semimodGpdComp (counitGpd M) (freeMap (forgetHom (counitGpd M))))
      (fun a =>
        (congrArg (measEval M.Ob id)
          (measEval_dirac (freeSemimodule R M.Ob.Carrier) (fun y => dirac (measEval M.Ob id y)) a)).trans
          (measEval_dirac M.Ob id (measEval M.Ob id a)))
      (fun _ => rfl)
    exact congrArg forgetHom (h1.trans h2.symm)

private theorem gpdEMToSemimodGpd_inv_left {R : CommSemiring.{0}} (A : EMAlgebra (gpdMonad R)) :
    semimodGpdToEM (gpdEMToSemimodGpd A) = A := by
  cases A with
  | mk carrier alg alg_unit alg_mul =>
    have halg := (gpd_alg_eq_counit ⟨carrier, alg, alg_unit, alg_mul⟩).symm
    change ({ carrier := carrier
              alg := forgetHom (counitGpd (gpdEMToSemimodGpd ⟨carrier, alg, alg_unit, alg_mul⟩))
              alg_unit := _
              alg_mul := _ } : EMAlgebra (gpdMonad R)) = ⟨carrier, alg, alg_unit, alg_mul⟩
    congr 1

private theorem semimodGpd_ext {R : CommSemiring.{0}} {M₁ M₂ : SemimodGpd.{0} R}
    (hOb : M₁.Ob = M₂.Ob) (hMor : M₁.Mor = M₂.Mor)
    (hsrc : HEq M₁.src.toFun M₂.src.toFun) (htgt : HEq M₁.tgt.toFun M₂.tgt.toFun)
    (hid : HEq M₁.idMor.toFun M₂.idMor.toFun) (hinv : HEq M₁.inv.toFun M₂.inv.toFun)
    (hcomp : HEq M₁.comp M₂.comp) : M₁ = M₂ := by
  cases M₁; cases M₂
  dsimp only at hOb hMor hsrc htgt hid hinv hcomp
  cases hOb; cases hMor
  have hsrc' : ∀ {M N : CommSemimodule.{0} R} {a b : SemimodHom M N}, HEq a.toFun b.toFun → a = b := by
    intro _ _ a b h; cases a; cases b; cases eq_of_heq h; rfl
  have h1 := hsrc' hsrc
  have h2 := hsrc' htgt
  have h3 := hsrc' hid
  have h4 := hsrc' hinv
  cases h1; cases h2; cases h3; cases h4
  cases eq_of_heq hcomp
  rfl

private theorem gpdEMToSemimodGpd_inv_right {R : CommSemiring.{0}} (M : SemimodGpd.{0} R) :
    gpdEMToSemimodGpd (semimodGpdToEM M) = M := by
  refine semimodGpd_ext (emToSemimod_semimodToEM M.Ob) ?_ HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  cases M with
  | mk Ob Mor src tgt idMor inv comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases Mor; rfl

private theorem clause4 (R : CommSemiring.{0}) :
    ∃ (H_gpd : CatMonad.{1, 0} gpdCat),
      (∀ G, (H_gpd.T.onObj G).Obj = FinSuppMeas R G.Obj) ∧
      (∃ eObj : EMAlgebra H_gpd ≃ SemimodGpd.{0} R,
        ∀ A B : EMAlgebra H_gpd,
          Nonempty (EMHom A B ≃ SemimodGpdHom (eObj A) (eObj B))) := by
  refine ⟨gpdMonad R, fun _ => rfl, ?_⟩
  refine ⟨⟨gpdEMToSemimodGpd, semimodGpdToEM, gpdEMToSemimodGpd_inv_left, gpdEMToSemimodGpd_inv_right⟩,
    fun A B => ⟨?_⟩⟩
  refine
    { toFun := fun f =>
        { onObj :=
            { toFun := f.hom.onObj
              map_zero := congrFun (congrArg GpdFunctor.onObj f.comm) (measZero R A.carrier.Obj)
              map_add := fun x y => by
                have hc := congrFun (congrArg GpdFunctor.onObj f.comm) (measAdd (dirac x) (dirac y))
                have hm : (freeMap (R := R) f.hom).onObj.toFun (measAdd (dirac x) (dirac y)) =
                    measAdd (dirac (f.hom.onObj x)) (dirac (f.hom.onObj y)) := by
                  exact ((freeMap (R := R) f.hom).onObj.map_add (dirac x) (dirac y)).trans
                    (congrArg₂ measAdd
                      (measEval_dirac (freeSemimodule R B.carrier.Obj) (fun z => dirac (f.hom.onObj z)) x)
                      (measEval_dirac (freeSemimodule R B.carrier.Obj) (fun z => dirac (f.hom.onObj z)) y))
                exact hc.trans (congrArg B.alg.onObj hm)
              map_smul := fun r x => by
                have hc := congrFun (congrArg GpdFunctor.onObj f.comm) (measSmul r (dirac x))
                have hm : (freeMap (R := R) f.hom).onObj.toFun (measSmul r (dirac x)) =
                    measSmul r (dirac (f.hom.onObj x)) := by
                  exact ((freeMap (R := R) f.hom).onObj.map_smul r (dirac x)).trans
                    (congrArg (measSmul r)
                      (measEval_dirac (freeSemimodule R B.carrier.Obj) (fun z => dirac (f.hom.onObj z)) x))
                exact hc.trans (congrArg B.alg.onObj hm) }
          onMor :=
            { toFun := f.hom.onMor
              map_zero := congrFun (congrArg GpdFunctor.onMor f.comm) (freeMorZero R A.carrier)
              map_add := fun m₁ m₂ => by
                have hc := congrFun (congrArg GpdFunctor.onMor f.comm)
                  (freeMorAdd ((etaGpd R A.carrier).onMor m₁) ((etaGpd R A.carrier).onMor m₂))
                exact hc
              map_smul := fun r m => by
                have hc := congrFun (congrArg GpdFunctor.onMor f.comm)
                  (freeMorSmul r ((etaGpd R A.carrier).onMor m))
                exact hc }
          map_src := f.hom.map_src
          map_tgt := f.hom.map_tgt
          map_id := f.hom.map_id
          map_inv := f.hom.map_inv
          map_comp := f.hom.map_comp }
      invFun := fun g =>
        { hom := forgetHom g
          comm := by
            rw [gpd_alg_eq_counit A, gpd_alg_eq_counit B]
            have h1 := liftGpd_unique (forgetHom g)
              (semimodGpdComp g (counitGpd (gpdEMToSemimodGpd A)))
              (fun x => congrArg g.onObj.toFun
                (measEval_dirac (gpdEMToSemimodGpd A).Ob id x))
              (fun _ => rfl)
            have h2 := liftGpd_unique (forgetHom g)
              (semimodGpdComp (counitGpd (gpdEMToSemimodGpd B)) (freeMap (R := R) (forgetHom g)))
              (fun x =>
                (congrArg (measEval (gpdEMToSemimodGpd B).Ob id)
                  (measEval_dirac (freeSemimodule R B.carrier.Obj) (fun y => dirac (g.onObj.toFun y)) x)).trans
                  (measEval_dirac (gpdEMToSemimodGpd B).Ob id (g.onObj.toFun x)))
              (fun _ => rfl)
            exact congrArg forgetHom (h1.trans h2.symm) }
      left_inv := fun f => by cases f with | mk hom _ => cases hom; rfl
      right_inv := fun g => by cases g; rfl }

/-! ### Part 5 & Part 6: Non-Degenerate Positive and Negative Witnesses -/

private abbrev natSemimodule : CommSemimodule.{0} natSemiring where
  Carrier := Nat
  zero := 0
  add := Nat.add
  smul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  smul_add := Nat.left_distrib
  add_smul := Nat.right_distrib
  mul_smul := Nat.mul_assoc
  one_smul := Nat.one_mul
  zero_smul := Nat.zero_mul
  smul_zero := Nat.mul_zero

private def natZ2Smul (r : Nat) (p : Nat × Bool) : Nat × Bool :=
  (r * p.1, (r % 2 == 1) && p.2)

private theorem parity_add (r s : Nat) :
    ((r + s) % 2 == 1) = xor (r % 2 == 1) (s % 2 == 1) := by
  have h : (r + s) % 2 = (r % 2 + s % 2) % 2 := Nat.add_mod r s 2
  rw [h]
  have hr : r % 2 = 0 ∨ r % 2 = 1 := Nat.mod_two_eq_zero_or_one r
  have hs : s % 2 = 0 ∨ s % 2 = 1 := Nat.mod_two_eq_zero_or_one s
  rcases hr with hr | hr <;> rcases hs with hs | hs <;> rw [hr, hs] <;> rfl

private theorem parity_mul (r s : Nat) :
    ((r * s) % 2 == 1) = ((r % 2 == 1) && (s % 2 == 1)) := by
  have h : (r * s) % 2 = ((r % 2) * (s % 2)) % 2 := Nat.mul_mod r s 2
  rw [h]
  have hr : r % 2 = 0 ∨ r % 2 = 1 := Nat.mod_two_eq_zero_or_one r
  have hs : s % 2 = 0 ∨ s % 2 = 1 := Nat.mod_two_eq_zero_or_one s
  rcases hr with hr | hr <;> rcases hs with hs | hs <;> rw [hr, hs] <;> rfl

private abbrev natZ2MorSemimodule : CommSemimodule.{0} natSemiring where
  Carrier := Nat × Bool
  zero := (0, false)
  add p q := (p.1 + q.1, xor p.2 q.2)
  smul := natZ2Smul
  add_assoc p q r := by
    cases p with | mk n₁ b₁ =>
    cases q with | mk n₂ b₂ =>
    cases r with | mk n₃ b₃ =>
    simp only [Prod.mk.injEq, Nat.add_assoc, true_and]
    cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  add_comm p q := by
    cases p with | mk n₁ b₁ =>
    cases q with | mk n₂ b₂ =>
    simp only [Prod.mk.injEq, Nat.add_comm, true_and]
    cases b₁ <;> cases b₂ <;> rfl
  zero_add p := by
    cases p with | mk n b =>
    simp only [Prod.mk.injEq, Nat.zero_add, true_and]
    cases b <;> rfl
  smul_add r p q := by
    dsimp only [natSemiring] at r
    cases p with | mk n₁ b₁ =>
    cases q with | mk n₂ b₂ =>
    simp only [natZ2Smul, Prod.mk.injEq, Nat.left_distrib, true_and]
    cases (r % 2 == 1) <;> cases b₁ <;> cases b₂ <;> rfl
  add_smul r s p := by
    dsimp only [natSemiring] at r s
    cases p with | mk n b =>
    refine Prod.ext (Nat.right_distrib r s n) ?_
    change ((r + s) % 2 == 1 && b) = ((r % 2 == 1 && b) ^^ (s % 2 == 1 && b))
    rw [parity_add]
    cases (r % 2 == 1) <;> cases (s % 2 == 1) <;> cases b <;> rfl
  mul_smul r s p := by
    dsimp only [natSemiring] at r s
    cases p with | mk n b =>
    refine Prod.ext (Nat.mul_assoc r s n) ?_
    change ((r * s) % 2 == 1 && b) = (r % 2 == 1 && (s % 2 == 1 && b))
    rw [parity_mul]
    cases (r % 2 == 1) <;> cases (s % 2 == 1) <;> cases b <;> rfl
  one_smul p := by
    cases p with | mk n b =>
    simp only [natZ2Smul, natSemiring, Prod.mk.injEq, Nat.one_mul, true_and]
    cases b <;> rfl
  zero_smul p := by
    cases p with | mk n b =>
    simp only [natZ2Smul, natSemiring, Prod.mk.injEq, Nat.zero_mul, true_and]
    rfl
  smul_zero r := by
    dsimp only [natSemiring] at r
    simp only [natZ2Smul, Prod.mk.injEq, Nat.mul_zero, true_and]
    cases (r % 2 == 1) <;> rfl

private abbrev natZ2SemimodGpd : SemimodGpd.{0} natSemiring where
  Ob := natSemimodule
  Mor := natZ2MorSemimodule
  src := ⟨Prod.fst, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  tgt := ⟨Prod.fst, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  idMor := ⟨fun n => (n, false), rfl, fun _ _ => rfl, fun r n => by
    dsimp only [natSemiring] at r
    refine Prod.ext rfl ?_
    change false = ((r % 2 == 1) && false)
    cases (r % 2 == 1) <;> rfl⟩
  inv := ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  comp g f _ := (g.1, xor g.2 f.2)
  src_id _ := rfl
  tgt_id _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_comp g f h := h
  tgt_comp _ _ _ := rfl
  comp_id_left f := by cases f with | mk n b => cases b <;> rfl
  comp_id_right f := by cases f with | mk n b => cases b <;> rfl
  comp_assoc h g f _ _ := by
    cases h with | mk n₃ b₃ =>
    cases g with | mk n₂ b₂ =>
    cases f with | mk n₁ b₁ =>
    cases b₃ <;> cases b₂ <;> cases b₁ <;> rfl
  comp_inv_left f := by cases f with | mk n b => cases b <;> rfl
  comp_inv_right f := by cases f with | mk n b => cases b <;> rfl
  comp_zero := rfl
  comp_add g₁ f₁ g₂ f₂ _ _ := by
    cases g₁ with | mk n₁ b₁ =>
    cases f₁ with | mk m₁ c₁ =>
    cases g₂ with | mk n₂ b₂ =>
    cases f₂ with | mk m₂ c₂ =>
    simp only [natZ2MorSemimodule, Prod.mk.injEq, true_and]
    cases b₁ <;> cases c₁ <;> cases b₂ <;> cases c₂ <;> rfl
  comp_smul r g f _ := by
    dsimp only [natSemiring] at r
    cases g with | mk n₁ b₁ =>
    cases f with | mk m₁ c₁ =>
    simp only [natZ2MorSemimodule, natZ2Smul, Prod.mk.injEq, true_and]
    cases (r % 2 == 1) <;> cases b₁ <;> cases c₁ <;> rfl

private theorem clause5 :
    measAdd (R := natSemiring) (dirac false) (dirac true) ≠
      measSmul (R := natSemiring) (2 : Nat) (dirac false) ∧
    ∃ (M : SemimodGpd.{0} natSemiring) (Φ : GpdFunctor bZ2Groupoid (forgetSemimodGpd M)),
      Φ.onMor false ≠ Φ.onMor true := by
  refine ⟨?_, natZ2SemimodGpd, ?_, ?_⟩
  · intro heq
    have hv := congrArg (measEval natSemimodule (fun b : Bool => if b then 0 else 1)) heq
    change (1 : Nat) = 2 at hv
    cases hv
  · exact
      { onObj := fun _ => (1 : Nat)
        onMor := fun b => (1, b)
        map_src := fun _ => rfl
        map_tgt := fun _ => rfl
        map_id := fun _ => rfl
        map_inv := fun _ => rfl
        map_comp := fun _ _ _ => rfl }
  · intro h
    have hb := congrArg Prod.snd h
    exact Bool.noConfusion hb

private theorem clause6 :
    ∃ μ₁ μ₂ : FinSuppMeas natSemiring (Bool × Bool),
      μ₁ ≠ μ₂ ∧
      measMap Prod.fst μ₁ = measMap Prod.fst μ₂ ∧
      measMap Prod.snd μ₁ = measMap Prod.snd μ₂ := by
  let μ₁ : FinSuppMeas natSemiring (Bool × Bool) :=
    measAdd (dirac (false, false)) (dirac (true, true))
  let μ₂ : FinSuppMeas natSemiring (Bool × Bool) :=
    measAdd (dirac (false, true)) (dirac (true, false))
  refine ⟨μ₁, μ₂, ?_, ?_, ?_⟩
  · intro heq
    have hv := congrArg
      (measEval natSemimodule (fun p : Bool × Bool => if p.1 == p.2 then 1 else 0)) heq
    change (2 : Nat) = 0 at hv
    cases hv
  · apply Quotient.sound
    intro M f
    change M.add (M.smul (Nat.mul 1 1) (f false)) (M.add (M.smul (Nat.mul 1 1) (f true)) M.zero) =
      M.add (M.smul (Nat.mul 1 1) (f false)) (M.add (M.smul (Nat.mul 1 1) (f true)) M.zero)
    rfl
  · apply Quotient.sound
    intro M f
    change M.add (M.smul (Nat.mul 1 1) (f false)) (M.add (M.smul (Nat.mul 1 1) (f true)) M.zero) =
      M.add (M.smul (Nat.mul 1 1) (f true)) (M.add (M.smul (Nat.mul 1 1) (f false)) M.zero)
    have h1 : Nat.mul 1 1 = natSemiring.one := rfl
    rw [h1, M.one_smul, M.one_smul, M.add_comm (f true) M.zero, M.zero_add,
        M.add_comm (f false) M.zero, M.zero_add]
    exact M.add_comm (f false) (f true)

end OMA.P_mo_312148

theorem OMA.solution : type_of% @OMA.S_mo_312148.main :=
  ⟨OMA.P_mo_312148.clause1,
   OMA.P_mo_312148.clause2,
   OMA.P_mo_312148.clause3,
   OMA.P_mo_312148.clause4,
   OMA.P_mo_312148.clause5,
   OMA.P_mo_312148.clause6⟩
