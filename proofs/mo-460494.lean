import OMAStatements.S_mo_460494

namespace OMA.P_mo_460494

open OMA.S_mo_460494

/-! ### 0. Helper Lemmas on `FreeMod` and Equivalences -/

namespace FM

open FreeMod

variable {k : CommRingData} {α β γ : Type}

private theorem add_assoc (x y z : FreeMod k α) : add (add x y) z = add x (add y z) :=
  Quot.inductionOn x fun x' => Quot.inductionOn y fun y' => Quot.inductionOn z fun z' =>
    Quot.sound (FreeRel.add_assoc x' y' z')

private theorem add_comm (x y : FreeMod k α) : add x y = add y x :=
  Quot.inductionOn x fun x' => Quot.inductionOn y fun y' => Quot.sound (FreeRel.add_comm x' y')

private theorem zero_add (x : FreeMod k α) : add zero x = x :=
  Quot.inductionOn x fun x' => Quot.sound (FreeRel.zero_add x')

private theorem smul_zero (r : k.Carrier) : smul (α := α) r zero = zero :=
  Quot.sound (.smul_zero r)

private theorem zero_smul (x : FreeMod k α) : smul k.zero x = zero :=
  Quot.inductionOn x fun x' => Quot.sound (FreeRel.zero_smul x')

private theorem one_smul (x : FreeMod k α) : smul k.one x = x :=
  Quot.inductionOn x fun x' => Quot.sound (FreeRel.one_smul x')

private theorem smul_add (r : k.Carrier) (x y : FreeMod k α) :
    smul r (add x y) = add (smul r x) (smul r y) :=
  Quot.inductionOn x fun x' => Quot.inductionOn y fun y' => Quot.sound (FreeRel.smul_add r x' y')

private theorem add_smul (r s : k.Carrier) (x : FreeMod k α) :
    smul (k.add r s) x = add (smul r x) (smul s x) :=
  Quot.inductionOn x fun x' => Quot.sound (FreeRel.add_smul r s x')

private theorem mul_smul (r s : k.Carrier) (x : FreeMod k α) :
    smul (k.mul r s) x = smul r (smul s x) :=
  Quot.inductionOn x fun x' => Quot.sound (FreeRel.mul_smul r s x')

private theorem bind_basis (f : α → FreeMod k β) (a : α) : bind f (basis a) = f a := rfl
private theorem bind_zero (f : α → FreeMod k β) : bind f zero = zero := rfl

private theorem bind_add (f : α → FreeMod k β) (x y : FreeMod k α) :
    bind f (add x y) = add (bind f x) (bind f y) :=
  Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private theorem bind_smul (f : α → FreeMod k β) (r : k.Carrier) (x : FreeMod k α) :
    bind f (smul r x) = smul r (bind f x) :=
  Quot.inductionOn x fun _ => rfl

private theorem bind_id (x : FreeMod k α) : bind basis x = x := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => rfl
  | basis _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change add (bind basis (Quot.mk _ t₁)) (bind basis (Quot.mk _ t₂)) =
      add (Quot.mk _ t₁) (Quot.mk _ t₂)
    rw [ih₁, ih₂]
  | smul r t ih =>
    change smul r (bind basis (Quot.mk _ t)) = smul r (Quot.mk _ t)
    rw [ih]

private theorem bind_bind (g : β → FreeMod k γ) (f : α → FreeMod k β) (x : FreeMod k α) :
    bind g (bind f x) = bind (fun a => bind g (f a)) x := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => rfl
  | basis _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change bind g (add (bind f (Quot.mk _ t₁)) (bind f (Quot.mk _ t₂))) =
      add (bind (fun a => bind g (f a)) (Quot.mk _ t₁))
          (bind (fun a => bind g (f a)) (Quot.mk _ t₂))
    rw [bind_add, ih₁, ih₂]
  | smul r t ih =>
    change bind g (smul r (bind f (Quot.mk _ t))) =
      smul r (bind (fun a => bind g (f a)) (Quot.mk _ t))
    rw [bind_smul, ih]

private theorem bind_congr {f g : α → FreeMod k β} (h : ∀ a, f a = g a) (x : FreeMod k α) :
    bind f x = bind g x :=
  congrArg (fun fn => bind fn x) (funext h)

private theorem bind_zero_fn (x : FreeMod k α) : bind (fun _ => (zero : FreeMod k β)) x = zero := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => rfl
  | basis _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change add (bind (fun _ => zero) (Quot.mk _ t₁)) (bind (fun _ => zero) (Quot.mk _ t₂)) = zero
    rw [ih₁, ih₂, zero_add]
  | smul r t ih =>
    change smul r (bind (fun _ => zero) (Quot.mk _ t)) = zero
    rw [ih, smul_zero]

private theorem bind_add_fn (f g : α → FreeMod k β) (x : FreeMod k α) :
    bind (fun a => add (f a) (g a)) x = add (bind f x) (bind g x) := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => exact (zero_add zero).symm
  | basis _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change add (bind (fun a => add (f a) (g a)) (Quot.mk _ t₁))
               (bind (fun a => add (f a) (g a)) (Quot.mk _ t₂)) =
           add (add (bind f (Quot.mk _ t₁)) (bind f (Quot.mk _ t₂)))
               (add (bind g (Quot.mk _ t₁)) (bind g (Quot.mk _ t₂)))
    rw [ih₁, ih₂, add_assoc, add_assoc]
    apply congrArg (add _)
    rw [← add_assoc (bind g (Quot.mk _ t₁)), add_comm (bind g (Quot.mk _ t₁)), add_assoc]
  | smul r t ih =>
    change smul r (bind (fun a => add (f a) (g a)) (Quot.mk _ t)) =
      add (smul r (bind f (Quot.mk _ t))) (smul r (bind g (Quot.mk _ t)))
    rw [ih, smul_add]

private theorem bind_smul_fn (r : k.Carrier) (f : α → FreeMod k β) (x : FreeMod k α) :
    bind (fun a => smul r (f a)) x = smul r (bind f x) := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => exact (smul_zero r).symm
  | basis _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change add (bind (fun a => smul r (f a)) (Quot.mk _ t₁))
               (bind (fun a => smul r (f a)) (Quot.mk _ t₂)) =
           smul r (add (bind f (Quot.mk _ t₁)) (bind f (Quot.mk _ t₂)))
    rw [ih₁, ih₂, smul_add]
  | smul s t ih =>
    change smul s (bind (fun a => smul r (f a)) (Quot.mk _ t)) =
      smul r (smul s (bind f (Quot.mk _ t)))
    rw [ih, ← mul_smul, k.mul_comm s r, mul_smul]

private theorem bind_comm (f : α → β → FreeMod k γ) (x : FreeMod k α) (y : FreeMod k β) :
    bind (fun a => bind (fun b => f a b) y) x =
    bind (fun b => bind (fun a => f a b) x) y := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | zero => exact (bind_zero_fn y).symm
  | basis a => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change add (bind (fun a => bind (fun b => f a b) y) (Quot.mk _ t₁))
               (bind (fun a => bind (fun b => f a b) y) (Quot.mk _ t₂)) =
           bind (fun b => add (bind (fun a => f a b) (Quot.mk _ t₁))
                              (bind (fun a => f a b) (Quot.mk _ t₂))) y
    rw [ih₁, ih₂, bind_add_fn]
  | smul r t ih =>
    change smul r (bind (fun a => bind (fun b => f a b) y) (Quot.mk _ t)) =
      bind (fun b => smul r (bind (fun a => f a b) (Quot.mk _ t))) y
    rw [ih, bind_smul_fn]

private theorem eval_basis (f : α → k.Carrier) (a : α) :
    eval f (basis a) = f a := rfl

private theorem eval_zero (f : α → k.Carrier) :
    eval f zero = k.zero := rfl

private theorem eval_add (f : α → k.Carrier) (x y : FreeMod k α) :
    eval f (add x y) = k.add (eval f x) (eval f y) :=
  Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private theorem eval_smul (f : α → k.Carrier) (r : k.Carrier) (x : FreeMod k α) :
    eval f (smul r x) = k.mul r (eval f x) :=
  Quot.inductionOn x fun _ => rfl

private theorem eq_smul_basis_of_subsingleton (hsub : ∀ a b : α, a = b) (a₀ : α) (x : FreeMod k α) :
    x = smul (eval (fun _ => k.one) x) (basis a₀) := by
  refine Quot.inductionOn x fun t => ?_
  induction t with
  | basis a =>
    change basis a = smul k.one (basis a₀)
    rw [one_smul, hsub a a₀]
  | zero =>
    change zero = smul k.zero (basis a₀)
    rw [zero_smul]
  | add t₁ t₂ ih₁ ih₂ =>
    change add (Quot.mk _ t₁) (Quot.mk _ t₂) =
      smul (k.add (eval (fun _ => k.one) (Quot.mk _ t₁))
                  (eval (fun _ => k.one) (Quot.mk _ t₂))) (basis a₀)
    rw [add_smul, ← ih₁, ← ih₂]
  | smul r t ih =>
    change smul r (Quot.mk _ t) =
      smul (k.mul r (eval (fun _ => k.one) (Quot.mk _ t))) (basis a₀)
    rw [mul_smul, ← ih]


theorem bind_bind_lin {k : CommRingData} {α β γ : Type}
    (g : LinMap k β γ) (f : α → FreeMod k β) (x : FreeMod k α) :
    FreeMod.bind g (FreeMod.bind f x) = FreeMod.bind (fun a => FreeMod.bind g (f a)) x :=
  bind_bind g f x

theorem bind_basis_lin {k : CommRingData} {α β : Type}
    (g : LinMap k α β) (a : α) :
    FreeMod.bind g (FreeMod.basis a) = g a :=
  bind_basis g a

theorem bind_smul_lin {k : CommRingData} {α β : Type}
    (g : LinMap k α β) (r : k.Carrier) (x : FreeMod k α) :
    FreeMod.bind g (FreeMod.smul r x) = FreeMod.smul r (FreeMod.bind g x) :=
  bind_smul g r x

end FM

private def castV {k : CommRingData} {D : BraidedFusionData k}
    {a₁ a₂ b₁ b₂ c₁ c₂ : D.I} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (v : D.V a₁ b₁ c₁) : D.V a₂ b₂ c₂ := by
  subst ha hb hc; exact v

private def castObj {I : Type} {X : GradedObj I} {i j : I} (h : i = j) (x : X i) : X j := by
  subst h; exact x

private theorem equiv_elim {α β : Type} (σ : α ≃ β) {P : β → Prop} (h : ∀ a, P (σ a)) (b : β) : P b :=
  σ.apply_symm_apply b ▸ h (σ.symm b)

private theorem castObj_castObj {I : Type} {X : GradedObj I} {i j l : I}
    (h₁ : i = j) (h₂ : j = l) (x : X i) :
    castObj h₂ (castObj h₁ x) = castObj (h₁.trans h₂) x := by
  subst h₁ h₂; rfl

private theorem castObj_rfl {I : Type} {X : GradedObj I} {i : I} (x : X i) :
    castObj (X := X) rfl x = x := rfl

private theorem castV_castV {k : CommRingData} {D : BraidedFusionData k}
    {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : D.I}
    (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃)
    (hc₁ : c₁ = c₂) (hc₂ : c₂ = c₃) (v : D.V a₁ b₁ c₁) :
    castV ha₂ hb₂ hc₂ (castV ha₁ hb₁ hc₁ v) = castV (ha₁.trans ha₂) (hb₁.trans hb₂) (hc₁.trans hc₂) v := by
  subst ha₁ ha₂ hb₁ hb₂ hc₁ hc₂; rfl

private theorem castV_rfl {k : CommRingData} {D : BraidedFusionData k} {a b c : D.I}
    (v : D.V a b c) : castV (D := D) rfl rfl rfl v = v := rfl

/-! ### 1. Forward Direction — `GaugeEquiv D₁ D₂ → BraidedMonoidalEquiv (catOf D₁) (catOf D₂)` -/

section Forward

variable {k : CommRingData} {D₁ D₂ : BraidedFusionData k} (G : GaugeEquiv D₁ D₂)

private def fwdJHom (X Y : GradedObj D₁.I) :
    GradedHom k (fusionTensorObj D₂ (relabelObj G.σ X) (relabelObj G.σ Y))
                (relabelObj G.σ (fusionTensorObj D₁ X Y)) :=
  fun c ⟨a, b, x, y, ν⟩ =>
    FreeMod.map (fun μ => ⟨G.σ.symm a, G.σ.symm b, x, y, μ⟩)
      ((G.u (G.σ.symm a) (G.σ.symm b) (G.σ.symm c)).invFun
        (castV (G.σ.apply_symm_apply a).symm (G.σ.apply_symm_apply b).symm
               (G.σ.apply_symm_apply c).symm ν))

private def fwdJInv (X Y : GradedObj D₁.I) :
    GradedHom k (relabelObj G.σ (fusionTensorObj D₁ X Y))
                (fusionTensorObj D₂ (relabelObj G.σ X) (relabelObj G.σ Y)) :=
  fun c ⟨a, b, x, y, μ⟩ =>
    FreeMod.map (fun ν => ⟨G.σ a, G.σ b,
      castObj (X := X) (G.σ.symm_apply_apply a).symm x,
      castObj (X := Y) (G.σ.symm_apply_apply b).symm y,
      castV rfl rfl (G.σ.apply_symm_apply c) ν⟩)
      ((G.u a b (G.σ.symm c)).toFun μ)

private theorem fwdJ_inv_hom (X Y : GradedObj D₁.I) :
    (catOf D₂).comp (fwdJInv G X Y) (fwdJHom G X Y) =
      (catOf D₂).id (fusionTensorObj D₂ (relabelObj G.σ X) (relabelObj G.σ Y)) := by
  funext c ⟨a, b, x, y, ν⟩
  simp only [catOf, LinMap.comp, LinMap.id, fwdJHom, FreeMod.map,
    FM.bind_bind]
  have hcomp := congrFun (G.u (G.σ.symm a) (G.σ.symm b) (G.σ.symm c)).comp_inv
    (castV (G.σ.apply_symm_apply a).symm (G.σ.apply_symm_apply b).symm
           (G.σ.apply_symm_apply c).symm ν)
  have hlift := congrArg (FreeMod.map (fun ν' : D₂.V (G.σ (G.σ.symm a)) (G.σ (G.σ.symm b)) (G.σ (G.σ.symm c)) =>
    (⟨G.σ (G.σ.symm a), G.σ (G.σ.symm b),
      castObj (X := X) (G.σ.symm_apply_apply (G.σ.symm a)).symm x,
      castObj (X := Y) (G.σ.symm_apply_apply (G.σ.symm b)).symm y,
      castV rfl rfl (G.σ.apply_symm_apply c) ν'⟩ :
      fusionTensorObj D₂ (relabelObj G.σ X) (relabelObj G.σ Y) c))) hcomp
  simp only [LinMap.comp, LinMap.id, FreeMod.map, FM.bind_bind, FM.bind_basis] at hlift
  refine hlift.trans ?_
  apply congrArg FreeMod.basis
  have hPt : ∀ (a' b' c' : D₂.I) (ha : a' = a) (hb : b' = b) (hc : c' = c)
      (hsa : G.σ.symm a' = G.σ.symm a) (hsb : G.σ.symm b' = G.σ.symm b)
      (ν : D₂.V a b c),
      (⟨a', b', castObj (X := X) hsa.symm x, castObj (X := Y) hsb.symm y,
        castV rfl rfl hc (castV ha.symm hb.symm hc.symm ν)⟩ :
        fusionTensorObj D₂ (relabelObj G.σ X) (relabelObj G.σ Y) c) =
      ⟨a, b, x, y, ν⟩ := by
    intro a' b' c' ha hb hc hsa hsb ν; subst ha hb hc; rfl
  exact hPt _ _ _ (G.σ.apply_symm_apply a) (G.σ.apply_symm_apply b) (G.σ.apply_symm_apply c)
    (G.σ.symm_apply_apply (G.σ.symm a)) (G.σ.symm_apply_apply (G.σ.symm b)) ν

private theorem fwdJ_hom_inv (X Y : GradedObj D₁.I) :
    (catOf D₂).comp (fwdJHom G X Y) (fwdJInv G X Y) =
      (catOf D₂).id (relabelObj G.σ (fusionTensorObj D₁ X Y)) := by
  funext c ⟨a, b, x, y, μ⟩
  simp only [catOf, LinMap.comp, LinMap.id, fwdJHom, fwdJInv, FreeMod.map,
    FM.bind_bind, FM.bind_basis]
  have hcomp := congrFun (G.u a b (G.σ.symm c)).inv_comp μ
  have hlift := congrArg (FreeMod.map (fun μ' : D₁.V a b (G.σ.symm c) =>
    (⟨a, b, x, y, μ'⟩ : relabelObj G.σ (fusionTensorObj D₁ X Y) c))) hcomp
  simp only [LinMap.comp, LinMap.id, FreeMod.map, FM.bind_bind, FM.bind_basis] at hlift
  refine Eq.trans ?_ hlift
  have hAux : ∀ (a₁ b₁ : D₁.I) (ha : a₁ = a) (hb : b₁ = b)
      (ha' : G.σ a = G.σ a₁) (hb' : G.σ b = G.σ b₁)
      (hc : G.σ (G.σ.symm c) = c),
      FreeMod.bind (fun ν => FreeMod.bind (fun μ' =>
        FreeMod.basis (⟨a₁, b₁, castObj (X := X) ha.symm x, castObj (X := Y) hb.symm y, μ'⟩ :
          relabelObj G.σ (fusionTensorObj D₁ X Y) c))
        ((G.u a₁ b₁ (G.σ.symm c)).invFun (castV ha' hb' hc.symm (castV rfl rfl hc ν))))
        ((G.u a b (G.σ.symm c)).toFun μ) =
      FreeMod.bind (fun ν => FreeMod.bind (fun μ' =>
        FreeMod.basis (⟨a, b, x, y, μ'⟩ : relabelObj G.σ (fusionTensorObj D₁ X Y) c))
        ((G.u a b (G.σ.symm c)).invFun ν))
        ((G.u a b (G.σ.symm c)).toFun μ) := by
    intro a₁ b₁ ha hb ha' hb' hc
    subst ha hb
    apply FM.bind_congr; intro ν
    rw [castV_castV, castV_rfl]; rfl
  exact hAux (G.σ.symm (G.σ a)) (G.σ.symm (G.σ b))
    (G.σ.symm_apply_apply a) (G.σ.symm_apply_apply b)
    (G.σ.apply_symm_apply (G.σ a)).symm (G.σ.apply_symm_apply (G.σ b)).symm
    (G.σ.apply_symm_apply c)

private theorem fwdJ_nat {X₁ X₂ Y₁ Y₂ : GradedObj D₁.I}
    (f : GradedHom k X₁ X₂) (g : GradedHom k Y₁ Y₂) :
    (catOf D₂).comp (fwdJHom G X₂ Y₂) ((catOf D₂).tensorHom (relabelHom G.σ f) (relabelHom G.σ g)) =
    (catOf D₂).comp (relabelHom G.σ ((catOf D₁).tensorHom f g)) (fwdJHom G X₁ Y₁) := by
  funext c ⟨a, b, x, y, ν⟩
  have hL : (catOf D₂).comp (fwdJHom G X₂ Y₂) ((catOf D₂).tensorHom (relabelHom G.σ f) (relabelHom G.σ g))
        c ⟨a, b, x, y, ν⟩ =
      FreeMod.bind (fun x' => FreeMod.bind (fun y' =>
        FreeMod.bind (fun μ => FreeMod.basis (⟨G.σ.symm a, G.σ.symm b, x', y', μ⟩ :
          fusionTensorObj D₁ X₂ Y₂ (G.σ.symm c)))
          ((G.u (G.σ.symm a) (G.σ.symm b) (G.σ.symm c)).invFun
            (castV (G.σ.apply_symm_apply a).symm (G.σ.apply_symm_apply b).symm (G.σ.apply_symm_apply c).symm ν)))
        (g (G.σ.symm b) y)) (f (G.σ.symm a) x) :=
    (FM.bind_bind (fwdJHom G X₂ Y₂ c) _ _).trans
      (FM.bind_congr (fun x' => (FM.bind_bind (fwdJHom G X₂ Y₂ c) _ _).trans
        (FM.bind_congr (fun y' => FM.bind_basis (fwdJHom G X₂ Y₂ c) _) _)) _)
  have hR : (catOf D₂).comp (relabelHom G.σ ((catOf D₁).tensorHom f g)) (fwdJHom G X₁ Y₁)
        c ⟨a, b, x, y, ν⟩ =
      FreeMod.bind (fun μ => FreeMod.bind (fun x' => FreeMod.bind (fun y' =>
        FreeMod.basis (⟨G.σ.symm a, G.σ.symm b, x', y', μ⟩ :
          fusionTensorObj D₁ X₂ Y₂ (G.σ.symm c)))
        (g (G.σ.symm b) y)) (f (G.σ.symm a) x))
        ((G.u (G.σ.symm a) (G.σ.symm b) (G.σ.symm c)).invFun
          (castV (G.σ.apply_symm_apply a).symm (G.σ.apply_symm_apply b).symm (G.σ.apply_symm_apply c).symm ν)) :=
    (FM.bind_bind (fusionTensorHom D₁ f g (G.σ.symm c)) _ _).trans
      (FM.bind_congr (fun μ => FM.bind_basis (fusionTensorHom D₁ f g (G.σ.symm c)) _) _)
  refine hL.trans (Eq.trans ?_ hR.symm)
  symm
  rw [FM.bind_comm]; apply FM.bind_congr; intro x'
  rw [FM.bind_comm]

private def fwdJ₀Hom : GradedHom k (simpleObj D₂.unit) (relabelObj G.σ (simpleObj D₁.unit)) :=
  fun _ ⟨h⟩ => FreeMod.basis (PLift.up (G.σ.symm_apply_eq.mpr (G.map_unit.trans h).symm).symm)

private def fwdJ₀Inv : GradedHom k (relabelObj G.σ (simpleObj D₁.unit)) (simpleObj D₂.unit) :=
  fun _ ⟨h⟩ => FreeMod.basis (PLift.up (G.map_unit.symm.trans ((congrArg G.σ h).trans (G.σ.apply_symm_apply _))))

private theorem fwdJ_leftUnit (X : GradedObj D₁.I) :
    (catOf D₂).comp (relabelHom G.σ ((catOf D₁).leftUnitHom X))
      ((catOf D₂).comp (fwdJHom G (simpleObj D₁.unit) X)
        ((catOf D₂).tensorHom (fwdJ₀Hom G) ((catOf D₂).id (relabelObj G.σ X)))) =
    (catOf D₂).leftUnitHom (relabelObj G.σ X) := by
  refine funext (equiv_elim G.σ fun c₀ => ?_)
  funext ⟨u, b, ⟨hu⟩, x, ν⟩
  subst hu
  revert b x ν
  refine equiv_elim G.σ fun b₀ => ?_
  intro x ν
  have hLHS :
      (catOf D₂).comp (relabelHom G.σ ((catOf D₁).leftUnitHom X))
        ((catOf D₂).comp (fwdJHom G (simpleObj D₁.unit) X)
          ((catOf D₂).tensorHom (fwdJ₀Hom G) ((catOf D₂).id (relabelObj G.σ X))))
        (G.σ c₀) ⟨D₂.unit, G.σ b₀, PLift.up rfl, x, ν⟩ =
      FreeMod.bind (fun μ => FreeMod.bind (fun h : PLift (G.σ.symm (G.σ b₀) = G.σ.symm (G.σ c₀)) =>
        FreeMod.basis (castObj (X := X) h.down x))
        ((D₁.leftUnit (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ c₀))).toFun
          ((G.σ.symm_apply_eq.mpr G.map_unit.symm).symm ▸ μ)))
        ((G.u (G.σ.symm D₂.unit) (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ c₀))).invFun
          (castV (G.σ.apply_symm_apply D₂.unit).symm (G.σ.apply_symm_apply (G.σ b₀)).symm
            (G.σ.apply_symm_apply (G.σ c₀)).symm ν)) := by
    refine (FM.bind_bind (fusionLeftUnitHom D₁ X (G.σ.symm (G.σ c₀))) _ _).trans ?_
    exact FM.bind_congr (fun μ => FM.bind_basis (fusionLeftUnitHom D₁ X (G.σ.symm (G.σ c₀))) _) _
  refine hLHS.trans ?_
  -- Actually let's state `hAux` directly in `X (G.σ.symm (G.σ c₀))` so no cast is needed!
  have hAux : ∀ (u₁ b₁ c₁ : D₁.I) (hu₁ : D₁.unit = u₁) (hb₁ : b₁ = b₀) (hc₁ : c₁ = c₀)
      (hsu : D₂.unit = G.σ u₁) (hsb : G.σ b₀ = G.σ b₁) (hsc : G.σ c₀ = G.σ c₁)
      (x₁ : X b₁) (ν : D₂.V D₂.unit (G.σ b₀) (G.σ c₀)),
      FreeMod.bind (fun μ => FreeMod.bind (fun h : PLift (b₁ = c₁) =>
        FreeMod.basis (h.down ▸ x₁)) ((D₁.leftUnit b₁ c₁).toFun (hu₁ ▸ μ)))
        ((G.u u₁ b₁ c₁).invFun (castV hsu hsb hsc ν)) =
      FreeMod.bind (fun h : PLift (G.σ b₀ = G.σ c₀) =>
        FreeMod.basis (castObj (X := X) (hb₁.trans ((G.σ.injective h.down).trans hc₁.symm)) x₁))
        ((D₂.leftUnit (G.σ b₀) (G.σ c₀)).toFun ν) := by
    intro u₁ b₁ c₁ hu₁ hb₁ hc₁ hsu hsb hsc x₁ ν
    subst hu₁ hb₁ hc₁
    have hcomp := congrFun (G.u D₁.unit b₁ c₁).comp_inv (castV hsu rfl rfl ν)
    have h1 := congrArg (FreeMod.bind (fun ν'' => (D₂.leftUnit (G.σ b₁) (G.σ c₁)).toFun (G.map_unit ▸ ν''))) hcomp
    simp only [LinMap.comp, LinMap.id, FM.bind_bind, FM.bind_basis] at h1
    have h2 :
        FreeMod.bind (fun μ => FreeMod.bind (fun ν'' => (D₂.leftUnit (G.σ b₁) (G.σ c₁)).toFun (G.map_unit ▸ ν''))
          ((G.u D₁.unit b₁ c₁).toFun μ)) ((G.u D₁.unit b₁ c₁).invFun (castV hsu rfl rfl ν)) =
        FreeMod.bind (fun μ => FreeMod.map (fun h : PLift (b₁ = c₁) => PLift.up (congrArg G.σ h.down))
          ((D₁.leftUnit b₁ c₁).toFun μ)) ((G.u D₁.unit b₁ c₁).invFun (castV hsu rfl rfl ν)) :=
      FM.bind_congr (fun μ => G.u_leftUnit b₁ c₁ μ) _
    have h3 := congrArg (FreeMod.map (fun h : PLift (G.σ b₁ = G.σ c₁) =>
      castObj (X := X) (G.σ.injective h.down) x₁)) (h2.symm.trans h1)
    simp only [FreeMod.map, FM.bind_bind, FM.bind_basis] at h3
    refine Eq.trans ?_ (h3.trans ?_)
    · apply FM.bind_congr; intro μ
      apply FM.bind_congr; intro ⟨h'⟩; subst h'; rfl
    · have hcast : (G.map_unit ▸ castV hsu rfl rfl ν) = ν := by
        have hU : ∀ (u₁ u₂ : D₂.I) (h : u₁ = u₂) (v : D₂.V u₂ (G.σ b₁) (G.σ c₁)),
            (h ▸ castV h.symm rfl rfl v) = v := fun _ _ h _ => by subst h; rfl
        exact hU _ _ G.map_unit ν
      rw [hcast]
  refine (hAux (G.σ.symm D₂.unit) (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ c₀))
    (G.σ.symm_apply_eq.mpr G.map_unit.symm).symm (G.σ.symm_apply_apply b₀) (G.σ.symm_apply_apply c₀)
    (G.σ.apply_symm_apply D₂.unit).symm (G.σ.apply_symm_apply (G.σ b₀)).symm (G.σ.apply_symm_apply (G.σ c₀)).symm
    x ν).trans ?_
  apply FM.bind_congr; intro ⟨h'⟩
  have hbc : b₀ = c₀ := G.σ.injective h'
  subst hbc; rfl

private theorem fwdJ_rightUnit (X : GradedObj D₁.I) :
    (catOf D₂).comp (relabelHom G.σ ((catOf D₁).rightUnitHom X))
      ((catOf D₂).comp (fwdJHom G X (simpleObj D₁.unit))
        ((catOf D₂).tensorHom ((catOf D₂).id (relabelObj G.σ X)) (fwdJ₀Hom G))) =
    (catOf D₂).rightUnitHom (relabelObj G.σ X) := by
  refine funext (equiv_elim G.σ fun c₀ => ?_)
  funext ⟨a, u, x, ⟨hu⟩, ν⟩
  subst hu
  revert a x ν
  refine equiv_elim G.σ fun a₀ => ?_
  intro x ν
  have hLHS :
      (catOf D₂).comp (relabelHom G.σ ((catOf D₁).rightUnitHom X))
        ((catOf D₂).comp (fwdJHom G X (simpleObj D₁.unit))
          ((catOf D₂).tensorHom ((catOf D₂).id (relabelObj G.σ X)) (fwdJ₀Hom G)))
        (G.σ c₀) ⟨G.σ a₀, D₂.unit, x, PLift.up rfl, ν⟩ =
      FreeMod.bind (fun μ => FreeMod.bind (fun h : PLift (G.σ.symm (G.σ a₀) = G.σ.symm (G.σ c₀)) =>
        FreeMod.basis (castObj (X := X) h.down x))
        ((D₁.rightUnit (G.σ.symm (G.σ a₀)) (G.σ.symm (G.σ c₀))).toFun
          ((G.σ.symm_apply_eq.mpr G.map_unit.symm).symm ▸ μ)))
        ((G.u (G.σ.symm (G.σ a₀)) (G.σ.symm D₂.unit) (G.σ.symm (G.σ c₀))).invFun
          (castV (G.σ.apply_symm_apply (G.σ a₀)).symm (G.σ.apply_symm_apply D₂.unit).symm
            (G.σ.apply_symm_apply (G.σ c₀)).symm ν)) := by
    refine (FM.bind_bind (fusionRightUnitHom D₁ X (G.σ.symm (G.σ c₀))) _ _).trans ?_
    exact FM.bind_congr (fun μ => FM.bind_basis (fusionRightUnitHom D₁ X (G.σ.symm (G.σ c₀))) _) _
  refine hLHS.trans ?_
  have hAux : ∀ (a₁ u₁ c₁ : D₁.I) (ha₁ : a₁ = a₀) (hu₁ : D₁.unit = u₁) (hc₁ : c₁ = c₀)
      (hsa : G.σ a₀ = G.σ a₁) (hsu : D₂.unit = G.σ u₁) (hsc : G.σ c₀ = G.σ c₁)
      (x₁ : X a₁) (ν : D₂.V (G.σ a₀) D₂.unit (G.σ c₀)),
      FreeMod.bind (fun μ => FreeMod.bind (fun h : PLift (a₁ = c₁) =>
        FreeMod.basis (h.down ▸ x₁)) ((D₁.rightUnit a₁ c₁).toFun (hu₁ ▸ μ)))
        ((G.u a₁ u₁ c₁).invFun (castV hsa hsu hsc ν)) =
      FreeMod.bind (fun h : PLift (G.σ a₀ = G.σ c₀) =>
        FreeMod.basis (castObj (X := X) (ha₁.trans ((G.σ.injective h.down).trans hc₁.symm)) x₁))
        ((D₂.rightUnit (G.σ a₀) (G.σ c₀)).toFun ν) := by
    intro a₁ u₁ c₁ ha₁ hu₁ hc₁ hsa hsu hsc x₁ ν
    subst ha₁ hu₁ hc₁
    have hcomp := congrFun (G.u a₁ D₁.unit c₁).comp_inv (castV rfl hsu rfl ν)
    have h1 := congrArg (FreeMod.bind (fun ν'' => (D₂.rightUnit (G.σ a₁) (G.σ c₁)).toFun (G.map_unit ▸ ν''))) hcomp
    simp only [LinMap.comp, LinMap.id, FM.bind_bind, FM.bind_basis] at h1
    have h2 :
        FreeMod.bind (fun μ => FreeMod.bind (fun ν'' => (D₂.rightUnit (G.σ a₁) (G.σ c₁)).toFun (G.map_unit ▸ ν''))
          ((G.u a₁ D₁.unit c₁).toFun μ)) ((G.u a₁ D₁.unit c₁).invFun (castV rfl hsu rfl ν)) =
        FreeMod.bind (fun μ => FreeMod.map (fun h : PLift (a₁ = c₁) => PLift.up (congrArg G.σ h.down))
          ((D₁.rightUnit a₁ c₁).toFun μ)) ((G.u a₁ D₁.unit c₁).invFun (castV rfl hsu rfl ν)) :=
      FM.bind_congr (fun μ => G.u_rightUnit a₁ c₁ μ) _
    have h3 := congrArg (FreeMod.map (fun h : PLift (G.σ a₁ = G.σ c₁) =>
      castObj (X := X) (G.σ.injective h.down) x₁)) (h2.symm.trans h1)
    simp only [FreeMod.map, FM.bind_bind, FM.bind_basis] at h3
    refine Eq.trans ?_ (h3.trans ?_)
    · apply FM.bind_congr; intro μ
      apply FM.bind_congr; intro ⟨h'⟩; subst h'; rfl
    · have hcast : (G.map_unit ▸ castV rfl hsu rfl ν) = ν := by
        have hU : ∀ (u₁ u₂ : D₂.I) (h : u₁ = u₂) (v : D₂.V (G.σ a₁) u₂ (G.σ c₁)),
            (h ▸ castV rfl h.symm rfl v) = v := fun _ _ h _ => by subst h; rfl
        exact hU _ _ G.map_unit ν
      rw [hcast]
  refine (hAux (G.σ.symm (G.σ a₀)) (G.σ.symm D₂.unit) (G.σ.symm (G.σ c₀))
    (G.σ.symm_apply_apply a₀) (G.σ.symm_apply_eq.mpr G.map_unit.symm).symm (G.σ.symm_apply_apply c₀)
    (G.σ.apply_symm_apply (G.σ a₀)).symm (G.σ.apply_symm_apply D₂.unit).symm (G.σ.apply_symm_apply (G.σ c₀)).symm
    x ν).trans ?_
  apply FM.bind_congr; intro ⟨h'⟩
  have hac : a₀ = c₀ := G.σ.injective h'
  subst hac; rfl

private theorem fwdJ_braid (X Y : GradedObj D₁.I) :
    (catOf D₂).comp (relabelHom G.σ ((catOf D₁).braidHom X Y)) (fwdJHom G X Y) =
    (catOf D₂).comp (fwdJHom G Y X) ((catOf D₂).braidHom (relabelObj G.σ X) (relabelObj G.σ Y)) := by
  refine funext (equiv_elim G.σ fun c₀ => ?_)
  funext ⟨a, b, x, y, ν⟩
  revert a b x y ν
  refine equiv_elim G.σ fun a₀ => ?_
  refine equiv_elim G.σ fun b₀ => ?_
  intro x y ν
  have hLHS :
      (catOf D₂).comp (relabelHom G.σ ((catOf D₁).braidHom X Y)) (fwdJHom G X Y)
        (G.σ c₀) ⟨G.σ a₀, G.σ b₀, x, y, ν⟩ =
      FreeMod.bind (fun μ => FreeMod.bind (fun ν' => FreeMod.basis (⟨G.σ.symm (G.σ b₀), G.σ.symm (G.σ a₀), y, x, ν'⟩ :
          fusionTensorObj D₁ Y X (G.σ.symm (G.σ c₀))))
        ((D₁.R (G.σ.symm (G.σ a₀)) (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ c₀))).toFun μ))
        ((G.u (G.σ.symm (G.σ a₀)) (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ c₀))).invFun
          (castV (G.σ.apply_symm_apply (G.σ a₀)).symm (G.σ.apply_symm_apply (G.σ b₀)).symm
            (G.σ.apply_symm_apply (G.σ c₀)).symm ν)) :=
    (FM.bind_bind (fusionBraidHom D₁ X Y (G.σ.symm (G.σ c₀))) _ _).trans
      (FM.bind_congr (fun μ => FM.bind_basis (fusionBraidHom D₁ X Y (G.σ.symm (G.σ c₀))) _) _)
  have hRHS :
      (catOf D₂).comp (fwdJHom G Y X) ((catOf D₂).braidHom (relabelObj G.σ X) (relabelObj G.σ Y))
        (G.σ c₀) ⟨G.σ a₀, G.σ b₀, x, y, ν⟩ =
      FreeMod.bind (fun ν' => FreeMod.bind (fun μ' => FreeMod.basis (⟨G.σ.symm (G.σ b₀), G.σ.symm (G.σ a₀), y, x, μ'⟩ :
          fusionTensorObj D₁ Y X (G.σ.symm (G.σ c₀))))
        ((G.u (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ a₀)) (G.σ.symm (G.σ c₀))).invFun
          (castV (G.σ.apply_symm_apply (G.σ b₀)).symm (G.σ.apply_symm_apply (G.σ a₀)).symm
            (G.σ.apply_symm_apply (G.σ c₀)).symm ν')))
        ((D₂.R (G.σ a₀) (G.σ b₀) (G.σ c₀)).toFun ν) :=
    (FM.bind_bind (fwdJHom G Y X (G.σ c₀)) _ _).trans
      (FM.bind_congr (fun ν' => FM.bind_basis (fwdJHom G Y X (G.σ c₀)) _) _)
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  have hR_inv : ∀ (a₁ b₁ c₁ : D₁.I) (w : D₂.V (G.σ a₁) (G.σ b₁) (G.σ c₁)),
      FreeMod.bind (D₁.R a₁ b₁ c₁).toFun ((G.u a₁ b₁ c₁).invFun w) =
      FreeMod.bind (G.u b₁ a₁ c₁).invFun ((D₂.R (G.σ a₁) (G.σ b₁) (G.σ c₁)).toFun w) := by
    intro a₁ b₁ c₁ w
    have h1 := congrFun (G.u a₁ b₁ c₁).comp_inv w
    have h2 := congrArg (FreeMod.bind (G.u b₁ a₁ c₁).invFun)
      (congrArg (FreeMod.bind (D₂.R (G.σ a₁) (G.σ b₁) (G.σ c₁)).toFun) h1)
    simp only [LinMap.comp, LinMap.id, FM.bind_bind, FM.bind_basis] at h2
    refine Eq.trans ?_ h2
    apply FM.bind_congr; intro μ
    symm
    rw [← FM.bind_bind, ← G.u_R a₁ b₁ c₁ μ, FM.bind_bind]
    have h4 : ∀ ν', FreeMod.bind (G.u b₁ a₁ c₁).invFun ((G.u b₁ a₁ c₁).toFun ν') = FreeMod.basis ν' :=
      fun ν' => congrFun (G.u b₁ a₁ c₁).inv_comp ν'
    rw [FM.bind_congr h4, FM.bind_id]
  have hAux : ∀ (a₁ b₁ c₁ : D₁.I) (ha : a₁ = a₀) (hb : b₁ = b₀) (hc : c₁ = c₀)
      (hsa : G.σ a₀ = G.σ a₁) (hsb : G.σ b₀ = G.σ b₁) (hsc : G.σ c₀ = G.σ c₁)
      (x₁ : X a₁) (y₁ : Y b₁),
      FreeMod.bind (fun μ => FreeMod.bind (fun ν' => FreeMod.basis (⟨b₁, a₁, y₁, x₁, ν'⟩ :
          fusionTensorObj D₁ Y X c₁)) ((D₁.R a₁ b₁ c₁).toFun μ))
        ((G.u a₁ b₁ c₁).invFun (castV hsa hsb hsc ν)) =
      FreeMod.bind (fun ν' => FreeMod.bind (fun μ' => FreeMod.basis (⟨b₁, a₁, y₁, x₁, μ'⟩ :
          fusionTensorObj D₁ Y X c₁)) ((G.u b₁ a₁ c₁).invFun (castV hsb hsa hsc ν')))
        ((D₂.R (G.σ a₀) (G.σ b₀) (G.σ c₀)).toFun ν) := by
    intro a₁ b₁ c₁ ha hb hc hsa hsb hsc x₁ y₁
    subst ha hb hc
    have hLift := congrArg (FreeMod.map (fun ν' : D₁.V b₁ a₁ c₁ =>
      (⟨b₁, a₁, y₁, x₁, ν'⟩ : fusionTensorObj D₁ Y X c₁))) (hR_inv a₁ b₁ c₁ ν)
    simpa only [FreeMod.map, FM.bind_bind, FM.bind_basis, castV_rfl] using hLift
  exact hAux (G.σ.symm (G.σ a₀)) (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ c₀))
    (G.σ.symm_apply_apply a₀) (G.σ.symm_apply_apply b₀) (G.σ.symm_apply_apply c₀)
    (G.σ.apply_symm_apply (G.σ a₀)).symm (G.σ.apply_symm_apply (G.σ b₀)).symm (G.σ.apply_symm_apply (G.σ c₀)).symm
    x y

private theorem fwdJ_assoc (X Y Z : GradedObj D₁.I) :
    (catOf D₂).comp (relabelHom G.σ ((catOf D₁).assocHom X Y Z))
      ((catOf D₂).comp (fwdJHom G (fusionTensorObj D₁ X Y) Z)
        ((catOf D₂).tensorHom (fwdJHom G X Y) ((catOf D₂).id (relabelObj G.σ Z)))) =
    (catOf D₂).comp (fwdJHom G X (fusionTensorObj D₁ Y Z))
      ((catOf D₂).comp ((catOf D₂).tensorHom ((catOf D₂).id (relabelObj G.σ X)) (fwdJHom G Y Z))
        ((catOf D₂).assocHom (relabelObj G.σ X) (relabelObj G.σ Y) (relabelObj G.σ Z))) := by
  refine funext (equiv_elim G.σ fun d₀ => ?_)
  funext ⟨e, c, ⟨a, b, x, y, ν₁⟩, z, ν₂⟩
  revert e c a b x y ν₁ z ν₂
  refine equiv_elim G.σ fun e₀ => ?_
  refine equiv_elim G.σ fun c₀ => ?_
  refine equiv_elim G.σ fun a₀ => ?_
  refine equiv_elim G.σ fun b₀ => ?_
  intro x y ν₁ z ν₂
  have hLHS :
      (catOf D₂).comp (relabelHom G.σ ((catOf D₁).assocHom X Y Z))
        ((catOf D₂).comp (fwdJHom G (fusionTensorObj D₁ X Y) Z)
          ((catOf D₂).tensorHom (fwdJHom G X Y) ((catOf D₂).id (relabelObj G.σ Z))))
        (G.σ d₀) ⟨G.σ e₀, G.σ c₀, ⟨G.σ a₀, G.σ b₀, x, y, ν₁⟩, z, ν₂⟩ =
      FreeMod.bind (fun μ₁ => FreeMod.bind (fun μ₂ =>
        FreeMod.bind (fun p => FreeMod.basis (⟨G.σ.symm (G.σ a₀), p.1, x,
            ⟨G.σ.symm (G.σ b₀), G.σ.symm (G.σ c₀), y, z, p.2.1⟩, p.2.2⟩ :
            fusionTensorObj D₁ X (fusionTensorObj D₁ Y Z) (G.σ.symm (G.σ d₀))))
          ((D₁.F (G.σ.symm (G.σ a₀)) (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ c₀)) (G.σ.symm (G.σ d₀))).toFun
            ⟨G.σ.symm (G.σ e₀), μ₁, μ₂⟩))
        ((G.u (G.σ.symm (G.σ e₀)) (G.σ.symm (G.σ c₀)) (G.σ.symm (G.σ d₀))).invFun
          (castV (G.σ.apply_symm_apply (G.σ e₀)).symm (G.σ.apply_symm_apply (G.σ c₀)).symm
            (G.σ.apply_symm_apply (G.σ d₀)).symm ν₂)))
        ((G.u (G.σ.symm (G.σ a₀)) (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ e₀))).invFun
          (castV (G.σ.apply_symm_apply (G.σ a₀)).symm (G.σ.apply_symm_apply (G.σ b₀)).symm
            (G.σ.apply_symm_apply (G.σ e₀)).symm ν₁)) := by
    have hInner :
        (catOf D₂).comp (fwdJHom G (fusionTensorObj D₁ X Y) Z)
          ((catOf D₂).tensorHom (fwdJHom G X Y) ((catOf D₂).id (relabelObj G.σ Z)))
          (G.σ d₀) ⟨G.σ e₀, G.σ c₀, ⟨G.σ a₀, G.σ b₀, x, y, ν₁⟩, z, ν₂⟩ =
        FreeMod.bind (fun μ₁ => FreeMod.bind (fun μ₂ =>
          FreeMod.basis (⟨G.σ.symm (G.σ e₀), G.σ.symm (G.σ c₀),
            ⟨G.σ.symm (G.σ a₀), G.σ.symm (G.σ b₀), x, y, μ₁⟩, z, μ₂⟩ :
            fusionTensorObj D₁ (fusionTensorObj D₁ X Y) Z (G.σ.symm (G.σ d₀))))
          ((G.u (G.σ.symm (G.σ e₀)) (G.σ.symm (G.σ c₀)) (G.σ.symm (G.σ d₀))).invFun
            (castV (G.σ.apply_symm_apply (G.σ e₀)).symm (G.σ.apply_symm_apply (G.σ c₀)).symm
              (G.σ.apply_symm_apply (G.σ d₀)).symm ν₂)))
          ((G.u (G.σ.symm (G.σ a₀)) (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ e₀))).invFun
            (castV (G.σ.apply_symm_apply (G.σ a₀)).symm (G.σ.apply_symm_apply (G.σ b₀)).symm
              (G.σ.apply_symm_apply (G.σ e₀)).symm ν₁)) := by
      refine (FM.bind_bind (fwdJHom G (fusionTensorObj D₁ X Y) Z (G.σ d₀)) _ _).trans ?_
      refine (FM.bind_bind _ _ _).trans ?_
      apply FM.bind_congr; intro μ₁
      exact (FM.bind_basis _ _).trans
        ((FM.bind_bind (fwdJHom G (fusionTensorObj D₁ X Y) Z (G.σ d₀)) _ _).trans
          ((FM.bind_basis _ _).trans (FM.bind_basis (fwdJHom G (fusionTensorObj D₁ X Y) Z (G.σ d₀)) _)))
    refine (congrArg (FreeMod.bind (fusionAssocHom D₁ X Y Z (G.σ.symm (G.σ d₀)))) hInner).trans ?_
    refine (FM.bind_bind (fusionAssocHom D₁ X Y Z (G.σ.symm (G.σ d₀))) _ _).trans ?_
    apply FM.bind_congr; intro μ₁
    exact (FM.bind_bind (fusionAssocHom D₁ X Y Z (G.σ.symm (G.σ d₀))) _ _).trans
      (FM.bind_congr (fun μ₂ => FM.bind_basis (fusionAssocHom D₁ X Y Z (G.σ.symm (G.σ d₀))) _) _)
  have hRHS :
      (catOf D₂).comp (fwdJHom G X (fusionTensorObj D₁ Y Z))
        ((catOf D₂).comp ((catOf D₂).tensorHom ((catOf D₂).id (relabelObj G.σ X)) (fwdJHom G Y Z))
          ((catOf D₂).assocHom (relabelObj G.σ X) (relabelObj G.σ Y) (relabelObj G.σ Z)))
        (G.σ d₀) ⟨G.σ e₀, G.σ c₀, ⟨G.σ a₀, G.σ b₀, x, y, ν₁⟩, z, ν₂⟩ =
      FreeMod.bind (fun p =>
        FreeMod.bind (fun νbc => FreeMod.bind (fun νaf =>
          FreeMod.basis (⟨G.σ.symm (G.σ a₀), G.σ.symm p.1, x,
            ⟨G.σ.symm (G.σ b₀), G.σ.symm (G.σ c₀), y, z, νbc⟩, νaf⟩ :
            fusionTensorObj D₁ X (fusionTensorObj D₁ Y Z) (G.σ.symm (G.σ d₀))))
          ((G.u (G.σ.symm (G.σ a₀)) (G.σ.symm p.1) (G.σ.symm (G.σ d₀))).invFun
            (castV (G.σ.apply_symm_apply (G.σ a₀)).symm (G.σ.apply_symm_apply p.1).symm
              (G.σ.apply_symm_apply (G.σ d₀)).symm p.2.2)))
          ((G.u (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ c₀)) (G.σ.symm p.1)).invFun
            (castV (G.σ.apply_symm_apply (G.σ b₀)).symm (G.σ.apply_symm_apply (G.σ c₀)).symm
              (G.σ.apply_symm_apply p.1).symm p.2.1)))
        ((D₂.F (G.σ a₀) (G.σ b₀) (G.σ c₀) (G.σ d₀)).toFun ⟨G.σ e₀, ν₁, ν₂⟩) := by
    refine (FM.bind_bind (fwdJHom G X (fusionTensorObj D₁ Y Z) (G.σ d₀)) _ _).trans ?_
    refine (FM.bind_bind _ _ _).trans ?_
    apply FM.bind_congr; intro p
    refine (FM.bind_basis _ _).trans ?_
    refine (FM.bind_bind (fwdJHom G X (fusionTensorObj D₁ Y Z) (G.σ d₀)) _ _).trans ?_
    refine (FM.bind_basis _ _).trans ?_
    refine (FM.bind_congr (fun a => FM.bind_basis (fwdJHom G X (fusionTensorObj D₁ Y Z) (G.σ d₀)) _) _).trans ?_
    refine (FM.bind_bind _ _ _).trans ?_
    apply FM.bind_congr; intro νbc
    exact FM.bind_basis _ _
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  have hF_inv : ∀ (a₁ b₁ c₁ d₁ e₁ : D₁.I)
      (w₁ : D₂.V (G.σ a₁) (G.σ b₁) (G.σ e₁)) (w₂ : D₂.V (G.σ e₁) (G.σ c₁) (G.σ d₁)),
      FreeMod.bind (fun μ₁ =>
        FreeMod.bind (fun μ₂ => (D₁.F a₁ b₁ c₁ d₁).toFun ⟨e₁, μ₁, μ₂⟩)
          ((G.u e₁ c₁ d₁).invFun w₂))
        ((G.u a₁ b₁ e₁).invFun w₁) =
      FreeMod.bind (fun ⟨f', wbc, waf⟩ =>
        FreeMod.bind (fun νbc =>
          FreeMod.map (fun νaf => (⟨G.σ.symm f', νbc, νaf⟩ :
            Σ f : D₁.I, D₁.V b₁ c₁ f × D₁.V a₁ f d₁))
            ((G.u a₁ (G.σ.symm f') d₁).invFun (castV rfl (G.σ.apply_symm_apply f').symm rfl waf)))
          ((G.u b₁ c₁ (G.σ.symm f')).invFun (castV rfl rfl (G.σ.apply_symm_apply f').symm wbc)))
        ((D₂.F (G.σ a₁) (G.σ b₁) (G.σ c₁) (G.σ d₁)).toFun ⟨G.σ e₁, w₁, w₂⟩) := by
    intro a₁ b₁ c₁ d₁ e₁ w₁ w₂
    let invPair : (Σ f' : D₂.I, D₂.V (G.σ b₁) (G.σ c₁) f' × D₂.V (G.σ a₁) f' (G.σ d₁)) →
        FreeMod k (Σ f : D₁.I, D₁.V b₁ c₁ f × D₁.V a₁ f d₁) :=
      fun ⟨f', wbc, waf⟩ =>
        FreeMod.bind (fun νbc =>
          FreeMod.map (fun νaf => ⟨G.σ.symm f', νbc, νaf⟩)
            ((G.u a₁ (G.σ.symm f') d₁).invFun (castV rfl (G.σ.apply_symm_apply f').symm rfl waf)))
          ((G.u b₁ c₁ (G.σ.symm f')).invFun (castV rfl rfl (G.σ.apply_symm_apply f').symm wbc))
    have hcomp₁ := congrFun (G.u a₁ b₁ e₁).comp_inv w₁
    have hcomp₂ := congrFun (G.u e₁ c₁ d₁).comp_inv w₂
    have hStart :
        FreeMod.bind invPair ((D₂.F (G.σ a₁) (G.σ b₁) (G.σ c₁) (G.σ d₁)).toFun ⟨G.σ e₁, w₁, w₂⟩) =
        FreeMod.bind (fun v₁ =>
          FreeMod.bind (fun v₂ =>
            FreeMod.bind invPair ((D₂.F (G.σ a₁) (G.σ b₁) (G.σ c₁) (G.σ d₁)).toFun ⟨G.σ e₁, v₁, v₂⟩))
            (FreeMod.bind (G.u e₁ c₁ d₁).toFun ((G.u e₁ c₁ d₁).invFun w₂)))
          (FreeMod.bind (G.u a₁ b₁ e₁).toFun ((G.u a₁ b₁ e₁).invFun w₁)) := by
      rw [show FreeMod.bind (G.u a₁ b₁ e₁).toFun ((G.u a₁ b₁ e₁).invFun w₁) = FreeMod.basis w₁ from hcomp₁,
          show FreeMod.bind (G.u e₁ c₁ d₁).toFun ((G.u e₁ c₁ d₁).invFun w₂) = FreeMod.basis w₂ from hcomp₂,
          FM.bind_basis, FM.bind_basis]
    refine Eq.trans ?_ hStart.symm
    rw [FM.bind_bind]
    apply FM.bind_congr; intro μ₁
    rw [FM.bind_comm, FM.bind_bind]
    apply FM.bind_congr; intro μ₂
    have huF := congrArg (FreeMod.bind invPair) (G.u_F a₁ b₁ c₁ d₁ e₁ μ₁ μ₂)
    have huF_l : FreeMod.bind invPair (FreeMod.bind (fun p =>
        FreeMod.bind (fun wbc => FreeMod.map (fun waf =>
          (⟨G.σ p.1, wbc, waf⟩ : Σ f' : D₂.I, D₂.V (G.σ b₁) (G.σ c₁) f' × D₂.V (G.σ a₁) f' (G.σ d₁)))
          ((G.u a₁ p.1 d₁).toFun p.2.2)) ((G.u b₁ c₁ p.1).toFun p.2.1))
        ((D₁.F a₁ b₁ c₁ d₁).toFun ⟨e₁, μ₁, μ₂⟩)) =
      FreeMod.bind (fun p => FreeMod.bind invPair
        (FreeMod.bind (fun wbc => FreeMod.map (fun waf =>
          (⟨G.σ p.1, wbc, waf⟩ : Σ f' : D₂.I, D₂.V (G.σ b₁) (G.σ c₁) f' × D₂.V (G.σ a₁) f' (G.σ d₁)))
          ((G.u a₁ p.1 d₁).toFun p.2.2)) ((G.u b₁ c₁ p.1).toFun p.2.1)))
        ((D₁.F a₁ b₁ c₁ d₁).toFun ⟨e₁, μ₁, μ₂⟩) := FM.bind_bind _ _ _
    have huF_r : FreeMod.bind invPair (FreeMod.bind (fun w₁ => FreeMod.bind (fun w₂ =>
        (D₂.F (G.σ a₁) (G.σ b₁) (G.σ c₁) (G.σ d₁)).toFun ⟨G.σ e₁, w₁, w₂⟩)
        ((G.u e₁ c₁ d₁).toFun μ₂)) ((G.u a₁ b₁ e₁).toFun μ₁)) =
      FreeMod.bind (fun w₁ => FreeMod.bind (fun w₂ =>
        FreeMod.bind invPair ((D₂.F (G.σ a₁) (G.σ b₁) (G.σ c₁) (G.σ d₁)).toFun ⟨G.σ e₁, w₁, w₂⟩))
        ((G.u e₁ c₁ d₁).toFun μ₂)) ((G.u a₁ b₁ e₁).toFun μ₁) := by
      simp only [FM.bind_bind]
    rw [FM.bind_comm]
    refine Eq.trans ?_ (huF_l.symm.trans (huF.trans huF_r))
    symm
    have hcancel : ∀ (p : Σ f : D₁.I, D₁.V b₁ c₁ f × D₁.V a₁ f d₁),
        FreeMod.bind invPair
          (FreeMod.bind (fun wbc => FreeMod.map (fun waf =>
            (⟨G.σ p.1, wbc, waf⟩ : Σ f' : D₂.I, D₂.V (G.σ b₁) (G.σ c₁) f' × D₂.V (G.σ a₁) f' (G.σ d₁)))
            ((G.u a₁ p.1 d₁).toFun p.2.2)) ((G.u b₁ c₁ p.1).toFun p.2.1)) =
        FreeMod.basis p := by
      intro ⟨f, νbc, νaf⟩
      simp only [invPair, FreeMod.map, FM.bind_bind, FM.bind_basis]
      have hsub : ∀ (f' : D₁.I) (hf : f' = f) (haf' : G.σ f = G.σ f'),
          FreeMod.bind (fun wbc => FreeMod.bind (fun waf =>
            FreeMod.bind (fun νbc' => FreeMod.bind (fun νaf' => FreeMod.basis (⟨f', νbc', νaf'⟩ :
              Σ f : D₁.I, D₁.V b₁ c₁ f × D₁.V a₁ f d₁))
              ((G.u a₁ f' d₁).invFun (castV rfl haf' rfl waf)))
              ((G.u b₁ c₁ f').invFun (castV rfl rfl haf' wbc))) ((G.u a₁ f d₁).toFun νaf))
            ((G.u b₁ c₁ f).toFun νbc) = FreeMod.basis ⟨f, νbc, νaf⟩ := by
        intro f' hf haf'
        subst hf
        simp only [castV_rfl]
        rw [FM.bind_comm (fun wbc waf => _)]
        have h_c1 : ∀ waf,
            FreeMod.bind (fun wbc => FreeMod.bind (fun νbc' => FreeMod.bind (fun νaf' =>
              FreeMod.basis (⟨f', νbc', νaf'⟩ : Σ f : D₁.I, D₁.V b₁ c₁ f × D₁.V a₁ f d₁))
              ((G.u a₁ f' d₁).invFun waf)) ((G.u b₁ c₁ f').invFun wbc)) ((G.u b₁ c₁ f').toFun νbc) =
            FreeMod.bind (fun νaf' => FreeMod.basis ⟨f', νbc, νaf'⟩) ((G.u a₁ f' d₁).invFun waf) := by
          intro waf
          rw [← FM.bind_bind]
          have hc' : FreeMod.bind (G.u b₁ c₁ f').invFun ((G.u b₁ c₁ f').toFun νbc) = FreeMod.basis νbc :=
            congrFun (G.u b₁ c₁ f').inv_comp νbc
          rw [hc', FM.bind_basis]
        rw [FM.bind_congr h_c1]
        rw [← FM.bind_bind]
        have hc'' : FreeMod.bind (G.u a₁ f' d₁).invFun ((G.u a₁ f' d₁).toFun νaf) = FreeMod.basis νaf :=
          congrFun (G.u a₁ f' d₁).inv_comp νaf
        rw [hc'', FM.bind_basis]
      exact hsub (G.σ.symm (G.σ f)) (G.σ.symm_apply_apply f) (G.σ.apply_symm_apply (G.σ f)).symm
    rw [FM.bind_congr hcancel, FM.bind_id]
  have hAux : ∀ (a₁ b₁ c₁ d₁ e₁ : D₁.I)
      (ha : a₁ = a₀) (hb : b₁ = b₀) (hc : c₁ = c₀) (hd : d₁ = d₀) (he : e₁ = e₀)
      (hsa : G.σ a₀ = G.σ a₁) (hsb : G.σ b₀ = G.σ b₁) (hsc : G.σ c₀ = G.σ c₁)
      (hsd : G.σ d₀ = G.σ d₁) (hse : G.σ e₀ = G.σ e₁)
      (x₁ : X a₁) (y₁ : Y b₁) (z₁ : Z c₁),
      FreeMod.bind (fun μ₁ => FreeMod.bind (fun μ₂ =>
        FreeMod.bind (fun p => FreeMod.basis (⟨a₁, p.1, x₁, ⟨b₁, c₁, y₁, z₁, p.2.1⟩, p.2.2⟩ :
            fusionTensorObj D₁ X (fusionTensorObj D₁ Y Z) d₁))
          ((D₁.F a₁ b₁ c₁ d₁).toFun ⟨e₁, μ₁, μ₂⟩))
        ((G.u e₁ c₁ d₁).invFun (castV hse hsc hsd ν₂)))
        ((G.u a₁ b₁ e₁).invFun (castV hsa hsb hse ν₁)) =
      FreeMod.bind (fun p =>
        FreeMod.bind (fun νbc => FreeMod.bind (fun νaf =>
          FreeMod.basis (⟨a₁, G.σ.symm p.1, x₁, ⟨b₁, c₁, y₁, z₁, νbc⟩, νaf⟩ :
            fusionTensorObj D₁ X (fusionTensorObj D₁ Y Z) d₁))
          ((G.u a₁ (G.σ.symm p.1) d₁).invFun (castV hsa (G.σ.apply_symm_apply p.1).symm hsd p.2.2)))
          ((G.u b₁ c₁ (G.σ.symm p.1)).invFun (castV hsb hsc (G.σ.apply_symm_apply p.1).symm p.2.1)))
        ((D₂.F (G.σ a₀) (G.σ b₀) (G.σ c₀) (G.σ d₀)).toFun ⟨G.σ e₀, ν₁, ν₂⟩) := by
    intro a₁ b₁ c₁ d₁ e₁ ha hb hc hd he hsa hsb hsc hsd hse x₁ y₁ z₁
    subst ha hb hc hd he
    have hLift := congrArg (FreeMod.map (fun ⟨f, νbc, νaf⟩ =>
      (⟨a₁, f, x₁, ⟨b₁, c₁, y₁, z₁, νbc⟩, νaf⟩ :
        fusionTensorObj D₁ X (fusionTensorObj D₁ Y Z) d₁))) (hF_inv a₁ b₁ c₁ d₁ e₁ ν₁ ν₂)
    simpa only [FreeMod.map, FM.bind_bind, FM.bind_basis, castV_rfl] using hLift
  exact hAux (G.σ.symm (G.σ a₀)) (G.σ.symm (G.σ b₀)) (G.σ.symm (G.σ c₀))
    (G.σ.symm (G.σ d₀)) (G.σ.symm (G.σ e₀))
    (G.σ.symm_apply_apply a₀) (G.σ.symm_apply_apply b₀) (G.σ.symm_apply_apply c₀)
    (G.σ.symm_apply_apply d₀) (G.σ.symm_apply_apply e₀)
    (G.σ.apply_symm_apply (G.σ a₀)).symm (G.σ.apply_symm_apply (G.σ b₀)).symm
    (G.σ.apply_symm_apply (G.σ c₀)).symm (G.σ.apply_symm_apply (G.σ d₀)).symm
    (G.σ.apply_symm_apply (G.σ e₀)).symm x y z

private def gaugeToBraidedEquiv : BraidedMonoidalEquiv (catOf D₁) (catOf D₂) where
  onObj := relabelObj G.σ
  onHom := relabelHom G.σ
  map_id _ := rfl
  map_comp _ _ := rfl
  invObj := relabelObj G.σ.symm
  invHom := relabelHom G.σ.symm
  inv_map_id _ := rfl
  inv_map_comp _ _ := rfl
  unitIso X :=
    { hom := fun i x => FreeMod.basis (castObj (X := X) (G.σ.symm_apply_apply i).symm x)
      inv := fun i x => FreeMod.basis (castObj (X := X) (G.σ.symm_apply_apply i) x)
      inv_hom := funext fun i => funext fun x => by
        exact congrArg FreeMod.basis ((castObj_castObj (X := X) _ _ x).trans (castObj_rfl x))
      hom_inv := funext fun i => funext fun x => by
        exact congrArg FreeMod.basis ((castObj_castObj (X := X) _ _ x).trans (castObj_rfl x)) }
  unitIso_nat f := funext fun i => funext fun x => by
    simp only [catOf, LinMap.comp, relabelHom]
    have hAux : ∀ (i₁ : D₁.I) (h : i₁ = i),
        FreeMod.bind (fun x' => FreeMod.basis (castObj (X := _) h.symm x')) (f i x) =
        f i₁ (castObj (X := _) h.symm x) := by
      intro i₁ h; subst h; exact FM.bind_id (f i₁ x)
    exact hAux (G.σ.symm (G.σ i)) (G.σ.symm_apply_apply i)
  counitIso Y :=
    { hom := fun j y => FreeMod.basis (castObj (X := Y) (G.σ.apply_symm_apply j) y)
      inv := fun j y => FreeMod.basis (castObj (X := Y) (G.σ.apply_symm_apply j).symm y)
      inv_hom := funext fun j => funext fun y => by
        exact congrArg FreeMod.basis ((castObj_castObj (X := Y) _ _ y).trans (castObj_rfl y))
      hom_inv := funext fun j => funext fun y => by
        exact congrArg FreeMod.basis ((castObj_castObj (X := Y) _ _ y).trans (castObj_rfl y)) }
  counitIso_nat g := funext fun j => funext fun y => by
    simp only [catOf, LinMap.comp, relabelHom, FM.bind_basis]
    have hAux : ∀ (j₁ : D₂.I) (h : j₁ = j) (y₁ : _),
        g j (castObj (X := _) h y₁) =
        FreeMod.bind (fun y' => FreeMod.basis (castObj (X := _) h y')) (g j₁ y₁) := by
      intro j₁ h y₁; subst h; exact (FM.bind_id (g j₁ y₁)).symm
    exact hAux (G.σ (G.σ.symm j)) (G.σ.apply_symm_apply j) y
  J X Y :=
    { hom := fwdJHom G X Y
      inv := fwdJInv G X Y
      inv_hom := fwdJ_inv_hom G X Y
      hom_inv := fwdJ_hom_inv G X Y }
  J_nat f g := fwdJ_nat G f g
  J₀ :=
    { hom := fwdJ₀Hom G
      inv := fwdJ₀Inv G
      inv_hom := funext fun j => funext fun ⟨h⟩ => rfl
      hom_inv := funext fun j => funext fun ⟨h⟩ => rfl }
  J_assoc := fwdJ_assoc G
  J_leftUnit := fwdJ_leftUnit G
  J_rightUnit := fwdJ_rightUnit G
  J_braid := fwdJ_braid G

end Forward

/-! ### 2. Abstract Transport of Monoidal Structure Along a Natural Isomorphism -/

section AbstractTransport

variable {k : CommRingData} {C₁ C₂ : BraidedMonoidalCat k}
variable (E : BraidedMonoidalEquiv C₁ C₂)
variable (FObj : C₁.Obj → C₂.Obj)
variable (FHom : ∀ {X Y}, C₁.Hom X Y → C₂.Hom (FObj X) (FObj Y))
variable (θ : ∀ X, CatIso C₂ (E.onObj X) (FObj X))
variable (hθ : ∀ {X Y} (f : C₁.Hom X Y), C₂.comp (θ Y).hom (E.onHom f) = C₂.comp (FHom f) (θ X).hom)

private def absJHom (X Y : C₁.Obj) : C₂.Hom (C₂.tensorObj (FObj X) (FObj Y)) (FObj (C₁.tensorObj X Y)) :=
  C₂.comp (θ (C₁.tensorObj X Y)).hom (C₂.comp (E.J X Y).hom (C₂.tensorHom (θ X).inv (θ Y).inv))

private def absJInv (X Y : C₁.Obj) : C₂.Hom (FObj (C₁.tensorObj X Y)) (C₂.tensorObj (FObj X) (FObj Y)) :=
  C₂.comp (C₂.tensorHom (θ X).hom (θ Y).hom) (C₂.comp (E.J X Y).inv (θ (C₁.tensorObj X Y)).inv)

private def absJ₀Hom : C₂.Hom C₂.unitObj (FObj C₁.unitObj) :=
  C₂.comp (θ C₁.unitObj).hom E.J₀.hom

private def absJ₀Inv : C₂.Hom (FObj C₁.unitObj) C₂.unitObj :=
  C₂.comp E.J₀.inv (θ C₁.unitObj).inv

private theorem absJ_inv_hom (X Y : C₁.Obj) :
    C₂.comp (absJInv E FObj θ X Y) (absJHom E FObj θ X Y) = C₂.id (C₂.tensorObj (FObj X) (FObj Y)) := by
  unfold absJInv absJHom
  rw [C₂.comp_assoc, C₂.comp_assoc, ← C₂.comp_assoc (θ (C₁.tensorObj X Y)).inv,
      (θ (C₁.tensorObj X Y)).inv_hom, C₂.id_comp, ← C₂.comp_assoc (E.J X Y).inv,
      (E.J X Y).inv_hom, C₂.id_comp, ← C₂.tensor_comp, (θ X).hom_inv, (θ Y).hom_inv, C₂.tensor_id]

private theorem absJ_hom_inv (X Y : C₁.Obj) :
    C₂.comp (absJHom E FObj θ X Y) (absJInv E FObj θ X Y) = C₂.id (FObj (C₁.tensorObj X Y)) := by
  unfold absJHom absJInv
  rw [C₂.comp_assoc, C₂.comp_assoc, ← C₂.comp_assoc (C₂.tensorHom (θ X).inv (θ Y).inv),
      ← C₂.tensor_comp, (θ X).inv_hom, (θ Y).inv_hom, C₂.tensor_id, C₂.id_comp,
      ← C₂.comp_assoc (E.J X Y).hom, (E.J X Y).hom_inv, C₂.id_comp, (θ (C₁.tensorObj X Y)).hom_inv]

private theorem absJ₀_inv_hom :
    C₂.comp (absJ₀Inv E FObj θ) (absJ₀Hom E FObj θ) = C₂.id C₂.unitObj := by
  unfold absJ₀Inv absJ₀Hom
  rw [C₂.comp_assoc, ← C₂.comp_assoc (θ C₁.unitObj).inv, (θ C₁.unitObj).inv_hom, C₂.id_comp, E.J₀.inv_hom]

private theorem absJ₀_hom_inv :
    C₂.comp (absJ₀Hom E FObj θ) (absJ₀Inv E FObj θ) = C₂.id (FObj C₁.unitObj) := by
  unfold absJ₀Hom absJ₀Inv
  rw [C₂.comp_assoc, ← C₂.comp_assoc E.J₀.hom, E.J₀.hom_inv, C₂.id_comp, (θ C₁.unitObj).hom_inv]

include hθ in
private theorem abs_inv_nat {A B : C₁.Obj} (h : C₁.Hom A B) :
    C₂.comp (θ B).inv (FHom h) = C₂.comp (E.onHom h) (θ A).inv := by
  have h1 := congrArg (fun m => C₂.comp (θ B).inv (C₂.comp m (θ A).inv)) (hθ h)
  simp only [← C₂.comp_assoc, (θ B).inv_hom, C₂.id_comp] at h1
  rw [C₂.comp_assoc, C₂.comp_assoc, (θ A).hom_inv, C₂.comp_id] at h1
  exact h1.symm

include hθ in
private theorem absJ_nat {X₁ X₂ Y₁ Y₂ : C₁.Obj} (f : C₁.Hom X₁ X₂) (g : C₁.Hom Y₁ Y₂) :
    C₂.comp (absJHom E FObj θ X₂ Y₂) (C₂.tensorHom (FHom f) (FHom g)) =
    C₂.comp (FHom (C₁.tensorHom f g)) (absJHom E FObj θ X₁ Y₁) := by
  unfold absJHom
  rw [C₂.comp_assoc, C₂.comp_assoc, ← C₂.tensor_comp,
      abs_inv_nat E FObj FHom θ hθ f, abs_inv_nat E FObj FHom θ hθ g,
      C₂.tensor_comp, ← C₂.comp_assoc (E.J X₂ Y₂).hom, E.J_nat f g,
      C₂.comp_assoc, ← C₂.comp_assoc (θ (C₁.tensorObj X₂ Y₂)).hom,
      hθ (C₁.tensorHom f g), C₂.comp_assoc]

include hθ in
private theorem absJ_leftUnit (X : C₁.Obj) :
    C₂.comp (FHom (C₁.leftUnitHom X))
      (C₂.comp (absJHom E FObj θ C₁.unitObj X) (C₂.tensorHom (absJ₀Hom E FObj θ) (C₂.id (FObj X)))) =
    C₂.leftUnitHom (FObj X) := by
  unfold absJHom absJ₀Hom
  rw [C₂.comp_assoc (θ (C₁.tensorObj C₁.unitObj X)).hom, ← C₂.comp_assoc (FHom (C₁.leftUnitHom X)) (θ _).hom, ← hθ (C₁.leftUnitHom X),
      C₂.comp_assoc, C₂.comp_assoc,
      ← C₂.tensor_comp, ← C₂.comp_assoc (θ C₁.unitObj).inv, (θ C₁.unitObj).inv_hom,
      C₂.id_comp, C₂.comp_id]
  have hSplit : C₂.tensorHom E.J₀.hom (θ X).inv =
      C₂.comp (C₂.tensorHom E.J₀.hom (C₂.id (E.onObj X)))
              (C₂.tensorHom (C₂.id C₂.unitObj) (θ X).inv) := by
    rw [← C₂.tensor_comp, C₂.comp_id, C₂.id_comp]
  rw [hSplit, ← C₂.comp_assoc (E.J C₁.unitObj X).hom,
      ← C₂.comp_assoc (E.onHom (C₁.leftUnitHom X)), E.J_leftUnit X,
      C₂.leftUnit_nat (θ X).inv, ← C₂.comp_assoc, (θ X).hom_inv, C₂.id_comp]

include hθ in
private theorem absJ_rightUnit (X : C₁.Obj) :
    C₂.comp (FHom (C₁.rightUnitHom X))
      (C₂.comp (absJHom E FObj θ X C₁.unitObj) (C₂.tensorHom (C₂.id (FObj X)) (absJ₀Hom E FObj θ))) =
    C₂.rightUnitHom (FObj X) := by
  unfold absJHom absJ₀Hom
  rw [C₂.comp_assoc (θ (C₁.tensorObj X C₁.unitObj)).hom, ← C₂.comp_assoc (FHom (C₁.rightUnitHom X)) (θ _).hom, ← hθ (C₁.rightUnitHom X),
      C₂.comp_assoc, C₂.comp_assoc,
      ← C₂.tensor_comp, ← C₂.comp_assoc (θ C₁.unitObj).inv, (θ C₁.unitObj).inv_hom,
      C₂.id_comp, C₂.comp_id]
  have hSplit : C₂.tensorHom (θ X).inv E.J₀.hom =
      C₂.comp (C₂.tensorHom (C₂.id (E.onObj X)) E.J₀.hom)
              (C₂.tensorHom (θ X).inv (C₂.id C₂.unitObj)) := by
    rw [← C₂.tensor_comp, C₂.id_comp, C₂.comp_id]
  rw [hSplit, ← C₂.comp_assoc (E.J X C₁.unitObj).hom,
      ← C₂.comp_assoc (E.onHom (C₁.rightUnitHom X)), E.J_rightUnit X,
      C₂.rightUnit_nat (θ X).inv, ← C₂.comp_assoc, (θ X).hom_inv, C₂.id_comp]

include hθ in
private theorem absJ_braid (X Y : C₁.Obj) :
    C₂.comp (FHom (C₁.braidHom X Y)) (absJHom E FObj θ X Y) =
    C₂.comp (absJHom E FObj θ Y X) (C₂.braidHom (FObj X) (FObj Y)) := by
  unfold absJHom
  rw [← C₂.comp_assoc (FHom (C₁.braidHom X Y)), ← hθ (C₁.braidHom X Y),
      C₂.comp_assoc, ← C₂.comp_assoc (E.onHom (C₁.braidHom X Y)), E.J_braid X Y,
      C₂.comp_assoc, C₂.comp_assoc, C₂.comp_assoc, ← C₂.braid_nat (θ X).inv (θ Y).inv]

include hθ in
private theorem absJ_assoc (X Y Z : C₁.Obj) :
    C₂.comp (FHom (C₁.assocHom X Y Z))
      (C₂.comp (absJHom E FObj θ (C₁.tensorObj X Y) Z)
        (C₂.tensorHom (absJHom E FObj θ X Y) (C₂.id (FObj Z)))) =
    C₂.comp (absJHom E FObj θ X (C₁.tensorObj Y Z))
      (C₂.comp (C₂.tensorHom (C₂.id (FObj X)) (absJHom E FObj θ Y Z))
        (C₂.assocHom (FObj X) (FObj Y) (FObj Z))) := by
  have h1 : C₂.comp (C₂.tensorHom (θ (C₁.tensorObj X Y)).inv (θ Z).inv)
      (C₂.tensorHom (absJHom E FObj θ X Y) (C₂.id (FObj Z))) =
      C₂.comp (C₂.tensorHom (E.J X Y).hom (C₂.id (E.onObj Z)))
              (C₂.tensorHom (C₂.tensorHom (θ X).inv (θ Y).inv) (θ Z).inv) := by
    rw [← C₂.tensor_comp, ← C₂.tensor_comp, C₂.comp_id, C₂.id_comp]
    congr 1
    unfold absJHom
    rw [← C₂.comp_assoc, (θ (C₁.tensorObj X Y)).inv_hom, C₂.id_comp]
  have h2 : C₂.comp (C₂.tensorHom (θ X).inv (θ (C₁.tensorObj Y Z)).inv)
      (C₂.tensorHom (C₂.id (FObj X)) (absJHom E FObj θ Y Z)) =
      C₂.comp (C₂.tensorHom (C₂.id (E.onObj X)) (E.J Y Z).hom)
              (C₂.tensorHom (θ X).inv (C₂.tensorHom (θ Y).inv (θ Z).inv)) := by
    rw [← C₂.tensor_comp, ← C₂.tensor_comp, C₂.comp_id, C₂.id_comp]
    congr 1
    unfold absJHom
    rw [← C₂.comp_assoc, (θ (C₁.tensorObj Y Z)).inv_hom, C₂.id_comp]
  have hL :
      C₂.comp (FHom (C₁.assocHom X Y Z))
        (C₂.comp (absJHom E FObj θ (C₁.tensorObj X Y) Z)
          (C₂.tensorHom (absJHom E FObj θ X Y) (C₂.id (FObj Z)))) =
      C₂.comp (θ (C₁.tensorObj X (C₁.tensorObj Y Z))).hom
        (C₂.comp (C₂.comp (E.onHom (C₁.assocHom X Y Z))
          (C₂.comp (E.J (C₁.tensorObj X Y) Z).hom (C₂.tensorHom (E.J X Y).hom (C₂.id (E.onObj Z)))))
          (C₂.tensorHom (C₂.tensorHom (θ X).inv (θ Y).inv) (θ Z).inv)) := by
    change C₂.comp (FHom (C₁.assocHom X Y Z))
      (C₂.comp (C₂.comp (θ _).hom (C₂.comp (E.J (C₁.tensorObj X Y) Z).hom
        (C₂.tensorHom (θ (C₁.tensorObj X Y)).inv (θ Z).inv)))
        (C₂.tensorHom (absJHom E FObj θ X Y) (C₂.id (FObj Z)))) = _
    rw [C₂.comp_assoc (θ (C₁.tensorObj (C₁.tensorObj X Y) Z)).hom, ← C₂.comp_assoc (FHom (C₁.assocHom X Y Z)) (θ _).hom, ← hθ (C₁.assocHom X Y Z),
        C₂.comp_assoc, C₂.comp_assoc, h1,
        ← C₂.comp_assoc (E.J (C₁.tensorObj X Y) Z).hom,
        ← C₂.comp_assoc (E.onHom (C₁.assocHom X Y Z))]
  have hR :
      C₂.comp (absJHom E FObj θ X (C₁.tensorObj Y Z))
        (C₂.comp (C₂.tensorHom (C₂.id (FObj X)) (absJHom E FObj θ Y Z))
          (C₂.assocHom (FObj X) (FObj Y) (FObj Z))) =
      C₂.comp (θ (C₁.tensorObj X (C₁.tensorObj Y Z))).hom
        (C₂.comp (C₂.comp (E.J X (C₁.tensorObj Y Z)).hom
          (C₂.comp (C₂.tensorHom (C₂.id (E.onObj X)) (E.J Y Z).hom)
            (C₂.assocHom (E.onObj X) (E.onObj Y) (E.onObj Z))))
          (C₂.tensorHom (C₂.tensorHom (θ X).inv (θ Y).inv) (θ Z).inv)) := by
    change C₂.comp (C₂.comp (θ _).hom (C₂.comp (E.J X (C₁.tensorObj Y Z)).hom
      (C₂.tensorHom (θ X).inv (θ (C₁.tensorObj Y Z)).inv)))
      (C₂.comp (C₂.tensorHom (C₂.id (FObj X)) (absJHom E FObj θ Y Z))
        (C₂.assocHom (FObj X) (FObj Y) (FObj Z))) = _
    rw [C₂.comp_assoc, C₂.comp_assoc, ← C₂.comp_assoc (C₂.tensorHom (θ X).inv (θ (C₁.tensorObj Y Z)).inv),
        h2, C₂.comp_assoc,
        ← C₂.assoc_nat (θ X).inv (θ Y).inv (θ Z).inv,
        ← C₂.comp_assoc (C₂.tensorHom (C₂.id (E.onObj X)) (E.J Y Z).hom),
        ← C₂.comp_assoc (E.J X (C₁.tensorObj Y Z)).hom]
  rw [hL, hR, E.J_assoc X Y Z]

end AbstractTransport

/-! ### 3. Converse Direction — `BraidedMonoidalEquiv` + `SimpleRelabeling` → `GaugeEquiv` -/

section Converse

variable {k : CommRingData} {D₁ D₂ : BraidedFusionData k}
variable (E : BraidedMonoidalEquiv (catOf D₁) (catOf D₂))
variable (σ : D₁.I ≃ D₂.I) (hunit : σ D₁.unit = D₂.unit)
variable (R : SimpleRelabeling E σ)

private abbrev trJHom (X Y : GradedObj D₁.I) :=
  absJHom E (relabelObj σ) R.iso X Y

private abbrev trJInv (X Y : GradedObj D₁.I) :=
  absJInv E (relabelObj σ) R.iso X Y

private abbrev trJ₀Hom :=
  absJ₀Hom E (relabelObj σ) R.iso

private abbrev trJ₀Inv :=
  absJ₀Inv E (relabelObj σ) R.iso

private def α₀ : k.Carrier :=
  FreeMod.eval (fun _ => k.one) (trJ₀Hom E σ R D₂.unit (PLift.up rfl))

private def α₀Inv : k.Carrier :=
  FreeMod.eval (fun _ => k.one)
    (trJ₀Inv E σ R D₂.unit (PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm))

private theorem trJ₀Hom_eq :
    absJ₀Hom E (relabelObj σ) R.iso D₂.unit (PLift.up rfl) =
      FreeMod.smul (α₀ E σ R) (FreeMod.basis (PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm)) :=
  FM.eq_smul_basis_of_subsingleton (fun ⟨_⟩ ⟨_⟩ => rfl) _ _

private theorem trJ₀Inv_eq :
    absJ₀Inv E (relabelObj σ) R.iso D₂.unit (PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm) =
      FreeMod.smul (α₀Inv E σ hunit R) (FreeMod.basis (PLift.up rfl)) :=
  FM.eq_smul_basis_of_subsingleton (fun ⟨_⟩ ⟨_⟩ => rfl) _ _

private theorem α₀_mul_inv : k.mul (α₀ E σ R) (α₀Inv E σ hunit R) = k.one := by
  have h := congrFun (congrFun (absJ₀_inv_hom E (relabelObj σ) R.iso) D₂.unit) (PLift.up rfl)
  have h1 : trJ₀Hom E σ R D₂.unit (PLift.up rfl) =
      FreeMod.smul (α₀ E σ R) (FreeMod.basis (PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm)) :=
    trJ₀Hom_eq E σ hunit R
  have h2 : trJ₀Inv E σ R D₂.unit (PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm) =
      FreeMod.smul (α₀Inv E σ hunit R) (FreeMod.basis (PLift.up rfl)) :=
    trJ₀Inv_eq E σ hunit R
  have h3 : FreeMod.smul (k.mul (α₀ E σ R) (α₀Inv E σ hunit R)) (FreeMod.basis (PLift.up rfl)) =
      FreeMod.basis (PLift.up rfl) :=
    (FM.mul_smul _ _ _).trans
      ((congrArg (FreeMod.smul (α₀ E σ R)) h2.symm).trans
        ((congrArg (FreeMod.smul (α₀ E σ R)) (FM.bind_basis (trJ₀Inv E σ R D₂.unit) _).symm).trans
          ((FM.bind_smul (trJ₀Inv E σ R D₂.unit) _ _).symm.trans
            ((congrArg (FreeMod.bind (trJ₀Inv E σ R D₂.unit)) h1.symm).trans h))))
  have hev := congrArg (FreeMod.eval (fun _ => k.one)) h3
  rw [FM.eval_smul, FM.eval_basis, k.mul_comm, k.one_mul] at hev
  exact hev

private theorem α₀_inv_mul : k.mul (α₀Inv E σ hunit R) (α₀ E σ R) = k.one := by
  rw [k.mul_comm]; exact α₀_mul_inv E σ hunit R

private def inclObj {I : Type} {X : GradedObj I} (a : I) (x : X a) :
    GradedHom k (simpleObj a) X :=
  fun _ ⟨h⟩ => FreeMod.basis (h ▸ x)

private def convUInv (a b c : D₁.I) : LinMap k (D₂.V (σ a) (σ b) (σ c)) (D₁.V a b c) :=
  fun ν => FreeMod.smul (α₀ E σ R)
    (FreeMod.map (fun ⟨_, _, ⟨ha⟩, ⟨hb⟩, μ⟩ =>
        castV ha.symm hb.symm (σ.symm_apply_apply c) μ)
      (trJHom E σ R (simpleObj a) (simpleObj b) (σ c)
        ⟨σ a, σ b, PLift.up (σ.symm_apply_apply a).symm,
          PLift.up (σ.symm_apply_apply b).symm, ν⟩))

private def convUTo (a b c : D₁.I) : LinMap k (D₁.V a b c) (D₂.V (σ a) (σ b) (σ c)) :=
  fun μ => FreeMod.smul (α₀Inv E σ hunit R)
    (FreeMod.map (fun ⟨_, _, ⟨ha⟩, ⟨hb⟩, ν⟩ =>
        castV (σ.symm_apply_eq.mp ha.symm) (σ.symm_apply_eq.mp hb.symm) rfl ν)
      (trJInv E σ R (simpleObj a) (simpleObj b) (σ c)
        ⟨a, b, PLift.up rfl, PLift.up rfl, castV rfl rfl (σ.symm_apply_apply c).symm μ⟩))

private theorem trJHom_eq_convUInv (X Y : GradedObj D₁.I) (a b c : D₁.I)
    (x : X a) (y : Y b) (ν : D₂.V (σ a) (σ b) (σ c)) :
    FreeMod.smul (α₀ E σ R)
      (trJHom E σ R X Y (σ c)
        ⟨σ a, σ b, castObj (X := X) (σ.symm_apply_apply a).symm x,
          castObj (X := Y) (σ.symm_apply_apply b).symm y, ν⟩) =
    FreeMod.map (fun μ : D₁.V a b c =>
      (⟨a, b, x, y, castV rfl rfl (σ.symm_apply_apply c).symm μ⟩ :
        relabelObj σ (fusionTensorObj D₁ X Y) (σ c)))
      (convUInv E σ R a b c ν) := by
  have hNat := congrFun (congrFun (absJ_nat E (relabelObj σ) (relabelHom σ) R.iso R.nat
    (inclObj a x) (inclObj b y)) (σ c))
    ⟨σ a, σ b, PLift.up (σ.symm_apply_apply a).symm, PLift.up (σ.symm_apply_apply b).symm, ν⟩
  simp only [catOf, LinMap.comp, fusionTensorHom, relabelHom, inclObj, FreeMod.map
    ] at hNat
  have hS := congrArg (FreeMod.smul (α₀ E σ R)) hNat
  refine Eq.trans ?_ (hS.trans ?_)
  · rfl
  · simp only [convUInv, FreeMod.map, FM.bind_smul, FM.bind_bind, FM.bind_basis]
    apply congrArg (FreeMod.smul (α₀ E σ R))
    apply FM.bind_congr; intro ⟨a₁, b₁, ⟨ha⟩, ⟨hb⟩, μ⟩
    subst ha hb
    apply congrArg FreeMod.basis
    rw [castV_castV, castV_rfl]

private theorem convU_inv_comp (a b c : D₁.I) :
    LinMap.comp (convUInv E σ R a b c) (convUTo E σ hunit R a b c) = LinMap.id := by
  funext μ
  simp only [LinMap.comp, LinMap.id, convUInv, convUTo, FreeMod.map,
    FM.bind_smul, FM.bind_bind, FM.bind_basis]
  have hHI := congrFun (congrFun (absJ_hom_inv E (relabelObj σ) R.iso (simpleObj a) (simpleObj b)) (σ c))
    ⟨a, b, PLift.up rfl, PLift.up rfl, castV rfl rfl (σ.symm_apply_apply c).symm μ⟩
  simp only [catOf, LinMap.comp, LinMap.id] at hHI
  have hLift := congrArg (FreeMod.map (fun ⟨_, _, ⟨ha⟩, ⟨hb⟩, μ'⟩ =>
    castV ha.symm hb.symm (σ.symm_apply_apply c) μ')) hHI
  simp only [FreeMod.map, FM.bind_bind] at hLift
  rw [FM.bind_smul_fn, ← FM.mul_smul, α₀_inv_mul E σ hunit R, FM.one_smul]
  refine Eq.trans ?_ (hLift.trans ?_)
  · apply FM.bind_congr; intro ⟨a', b', ⟨ha⟩, ⟨hb⟩, ν⟩
    have ha' : a' = σ a := σ.symm_apply_eq.mp ha.symm
    have hb' : b' = σ b := σ.symm_apply_eq.mp hb.symm
    subst ha' hb'; rfl
  · change FreeMod.basis (castV rfl rfl (σ.symm_apply_apply c) (castV rfl rfl (σ.symm_apply_apply c).symm μ)) = FreeMod.basis μ
    rw [castV_castV, castV_rfl]

private theorem convU_comp_inv (a b c : D₁.I) :
    LinMap.comp (convUTo E σ hunit R a b c) (convUInv E σ R a b c) = LinMap.id := by
  funext ν
  simp only [LinMap.comp, LinMap.id, convUInv, convUTo, FreeMod.map,
    FM.bind_smul, FM.bind_bind, FM.bind_basis]
  have hIH := congrFun (congrFun (absJ_inv_hom E (relabelObj σ) R.iso (simpleObj a) (simpleObj b)) (σ c))
    ⟨σ a, σ b, PLift.up (σ.symm_apply_apply a).symm, PLift.up (σ.symm_apply_apply b).symm, ν⟩
  simp only [catOf, LinMap.comp, LinMap.id] at hIH
  have hLift := congrArg (FreeMod.map (fun ⟨_, _, ⟨ha⟩, ⟨hb⟩, ν'⟩ =>
    castV (σ.symm_apply_eq.mp ha.symm) (σ.symm_apply_eq.mp hb.symm) rfl ν')) hIH
  simp only [FreeMod.map, FM.bind_bind, FM.bind_basis] at hLift
  rw [FM.bind_smul_fn, ← FM.mul_smul, α₀_mul_inv E σ hunit R, FM.one_smul]
  refine Eq.trans ?_ (hLift.trans ?_)
  · apply FM.bind_congr; intro ⟨a₁, b₁, ⟨ha⟩, ⟨hb⟩, μ⟩
    subst ha hb
    rw [castV_castV, castV_rfl]; rfl
  · rfl

private def convU (a b c : D₁.I) : LinIso k (D₁.V a b c) (D₂.V (σ a) (σ b) (σ c)) where
  toFun := convUTo E σ hunit R a b c
  invFun := convUInv E σ R a b c
  inv_comp := convU_inv_comp E σ hunit R a b c
  comp_inv := convU_comp_inv E σ hunit R a b c

private theorem convU_leftUnit (a c : D₁.I) (μ : D₁.V D₁.unit a c) :
    FreeMod.bind (fun ν => (D₂.leftUnit (σ a) (σ c)).toFun (hunit ▸ ν))
      ((convU E σ hunit R D₁.unit a c).toFun μ) =
    FreeMod.map (fun h : PLift (a = c) => PLift.up (congrArg σ h.down))
      ((D₁.leftUnit a c).toFun μ) := by
  have hInv : ∀ ν : D₂.V D₂.unit (σ a) (σ c),
      FreeMod.bind (fun μ' => FreeMod.map (fun h : PLift (a = c) => PLift.up (congrArg σ h.down))
        ((D₁.leftUnit a c).toFun μ'))
        (convUInv E σ R D₁.unit a c (castV hunit.symm rfl rfl ν)) =
      (D₂.leftUnit (σ a) (σ c)).toFun ν := by
    intro ν
    have hLU := congrFun (congrFun (absJ_leftUnit E (relabelObj σ) (relabelHom σ) R.iso R.nat (simpleObj a)) (σ c))
      ⟨D₂.unit, σ a, PLift.up rfl, PLift.up (σ.symm_apply_apply a).symm, ν⟩
    have hJ0 : trJ₀Hom E σ R D₂.unit (PLift.up rfl) =
        FreeMod.smul (α₀ E σ R) (FreeMod.basis (PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm)) :=
      trJ₀Hom_eq E σ hunit R
    have hLU' :
        FreeMod.smul (α₀ E σ R)
          (FreeMod.bind (fusionLeftUnitHom D₁ (simpleObj a) (σ.symm (σ c)))
            (trJHom E σ R (simpleObj D₁.unit) (simpleObj a) (σ c)
              ⟨D₂.unit, σ a, PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm,
                PLift.up (σ.symm_apply_apply a).symm, ν⟩)) =
        (catOf D₂).leftUnitHom (relabelObj σ (simpleObj a)) (σ c)
          ⟨D₂.unit, σ a, PLift.up rfl, PLift.up (σ.symm_apply_apply a).symm, ν⟩ := by
      have hStep :
          (catOf D₂).comp (relabelHom σ ((catOf D₁).leftUnitHom (simpleObj a)))
            ((catOf D₂).comp (absJHom E (relabelObj σ) R.iso (catOf D₁).unitObj (simpleObj a))
              ((catOf D₂).tensorHom (absJ₀Hom E (relabelObj σ) R.iso) ((catOf D₂).id (relabelObj σ (simpleObj a)))))
            (σ c) ⟨D₂.unit, σ a, PLift.up rfl, PLift.up (σ.symm_apply_apply a).symm, ν⟩ =
          FreeMod.smul (α₀ E σ R)
            (FreeMod.bind (fusionLeftUnitHom D₁ (simpleObj a) (σ.symm (σ c)))
              (trJHom E σ R (simpleObj D₁.unit) (simpleObj a) (σ c)
                ⟨D₂.unit, σ a, PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm,
                  PLift.up (σ.symm_apply_apply a).symm, ν⟩)) := by
        have hInner :
            (catOf D₂).comp (absJHom E (relabelObj σ) R.iso (catOf D₁).unitObj (simpleObj a))
              ((catOf D₂).tensorHom (absJ₀Hom E (relabelObj σ) R.iso) ((catOf D₂).id (relabelObj σ (simpleObj a))))
              (σ c) ⟨D₂.unit, σ a, PLift.up rfl, PLift.up (σ.symm_apply_apply a).symm, ν⟩ =
            FreeMod.smul (α₀ E σ R)
              (trJHom E σ R (simpleObj D₁.unit) (simpleObj a) (σ c)
                ⟨D₂.unit, σ a, PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm,
                  PLift.up (σ.symm_apply_apply a).symm, ν⟩) := by
          refine (FM.bind_bind (trJHom E σ R (simpleObj D₁.unit) (simpleObj a) (σ c)) _ _).trans ?_
          refine (congrArg (FreeMod.bind _) hJ0).trans ?_
          exact (FM.bind_smul _ _ _).trans (congrArg (FreeMod.smul _)
            ((FM.bind_basis _ _).trans ((FM.bind_bind (trJHom E σ R (simpleObj D₁.unit) (simpleObj a) (σ c)) _ _).trans
              ((FM.bind_basis _ _).trans (FM.bind_basis (trJHom E σ R (simpleObj D₁.unit) (simpleObj a) (σ c)) _)))))
        exact (congrArg (FreeMod.bind (fusionLeftUnitHom D₁ (simpleObj a) (σ.symm (σ c)))) hInner).trans
          (FM.bind_smul (fusionLeftUnitHom D₁ (simpleObj a) (σ.symm (σ c))) _ _)
      exact hStep.symm.trans hLU
    have hLU := hLU'
    have hLift := congrArg (FreeMod.map (fun h : PLift (a = σ.symm (σ c)) =>
      PLift.up ((congrArg σ h.down).trans (σ.apply_symm_apply (σ c))))) hLU
    simp only [catOf, fusionLeftUnitHom, FreeMod.map, FM.bind_smul] at hLift
    refine Eq.trans ?_ (hLift.trans ?_)
    · simp only [convUInv, FreeMod.map, FM.bind_smul, FM.bind_bind, FM.bind_basis]
      have h_tr : trJHom E σ R (simpleObj D₁.unit) (simpleObj a) (σ c)
          ⟨σ D₁.unit, σ a, PLift.up (σ.symm_apply_apply D₁.unit).symm,
            PLift.up (σ.symm_apply_apply a).symm, castV hunit.symm rfl rfl ν⟩ =
          trJHom E σ R (simpleObj D₁.unit) (simpleObj a) (σ c)
            ⟨D₂.unit, σ a, PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm,
              PLift.up (σ.symm_apply_apply a).symm, ν⟩ := by
        have hU : ∀ (u : D₂.I) (hu : σ D₁.unit = u) (ν' : D₂.V u (σ a) (σ c)),
            trJHom E σ R (simpleObj D₁.unit) (simpleObj a) (σ c)
              ⟨σ D₁.unit, σ a, PLift.up (σ.symm_apply_apply D₁.unit).symm,
                PLift.up (σ.symm_apply_apply a).symm, castV hu.symm rfl rfl ν'⟩ =
            trJHom E σ R (simpleObj D₁.unit) (simpleObj a) (σ c)
              ⟨u, σ a, PLift.up (σ.symm_apply_eq.mpr hu.symm).symm,
                PLift.up (σ.symm_apply_apply a).symm, ν'⟩ := by
          intro u hu ν'; subst hu; rfl
        exact hU D₂.unit hunit ν
      rw [h_tr]
      apply congrArg (FreeMod.smul (α₀ E σ R))
      refine Eq.trans ?_ (FM.bind_bind _ (fusionLeftUnitHom D₁ (simpleObj a) (σ.symm (σ c))) _).symm
      apply FM.bind_congr; intro ⟨u₁, a₁, ⟨hu₁⟩, ⟨ha₁⟩, μ₁⟩
      subst hu₁ ha₁
      have hAux : ∀ (c₁ : D₁.I) (hc : c₁ = c) (μ₁ : D₁.V D₁.unit a c₁),
          FreeMod.bind (fun h : PLift (a = c) => FreeMod.basis (PLift.up (congrArg σ h.down)))
            ((D₁.leftUnit a c).toFun (castV rfl rfl hc μ₁)) =
          FreeMod.bind (fun h : PLift (a = c₁) => FreeMod.basis
            (PLift.up ((congrArg σ (h.down.trans hc)).trans rfl)))
            ((D₁.leftUnit a c₁).toFun μ₁) := by
        intro c₁ hc μ₁; subst hc; rfl
      refine (hAux (σ.symm (σ c)) (σ.symm_apply_apply c) μ₁).trans ?_
      refine Eq.trans ?_ (FM.bind_bind _ _ _).symm
      apply FM.bind_congr; intro ⟨h'⟩
      refine Eq.trans ?_ (FM.bind_basis _ _).symm
      subst h'; rfl
    · refine (FM.bind_bind _ _ _).trans ((FM.bind_congr (fun ⟨h'⟩ => ?_) _).trans (FM.bind_id _))
      exact (FM.bind_basis _ _).trans (by have hac : a = c := σ.injective h'; subst hac; rfl)
  have h1 := congrArg (FreeMod.bind (fun μ' =>
    FreeMod.map (fun h : PLift (a = c) => PLift.up (congrArg σ h.down))
      ((D₁.leftUnit a c).toFun μ'))) (congrFun (convU_inv_comp E σ hunit R D₁.unit a c) μ)
  simp only [LinMap.comp, LinMap.id, FM.bind_bind, FM.bind_basis] at h1
  refine Eq.trans ?_ h1
  apply FM.bind_congr; intro ν
  have h2 := hInv (hunit ▸ ν)
  have h_eq : castV hunit.symm rfl rfl (hunit ▸ ν) = ν := by
    have hAux : ∀ (u₁ u₂ : D₂.I) (hu : u₁ = u₂) (v : D₂.V u₁ (σ a) (σ c)),
        castV hu.symm rfl rfl (hu ▸ v) = v := fun _ _ hu _ => by subst hu; rfl
    exact hAux _ _ hunit ν
  rw [h_eq] at h2
  exact h2.symm

private theorem convU_rightUnit (a c : D₁.I) (μ : D₁.V a D₁.unit c) :
    FreeMod.bind (fun ν => (D₂.rightUnit (σ a) (σ c)).toFun (hunit ▸ ν))
      ((convU E σ hunit R a D₁.unit c).toFun μ) =
    FreeMod.map (fun h : PLift (a = c) => PLift.up (congrArg σ h.down))
      ((D₁.rightUnit a c).toFun μ) := by
  have hInv : ∀ ν : D₂.V (σ a) D₂.unit (σ c),
      FreeMod.bind (fun μ' => FreeMod.map (fun h : PLift (a = c) => PLift.up (congrArg σ h.down))
        ((D₁.rightUnit a c).toFun μ'))
        (convUInv E σ R a D₁.unit c (castV rfl hunit.symm rfl ν)) =
      (D₂.rightUnit (σ a) (σ c)).toFun ν := by
    intro ν
    have hRU := congrFun (congrFun (absJ_rightUnit E (relabelObj σ) (relabelHom σ) R.iso R.nat (simpleObj a)) (σ c))
      ⟨σ a, D₂.unit, PLift.up (σ.symm_apply_apply a).symm, PLift.up rfl, ν⟩
    have hJ0 : trJ₀Hom E σ R D₂.unit (PLift.up rfl) =
        FreeMod.smul (α₀ E σ R) (FreeMod.basis (PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm)) :=
      trJ₀Hom_eq E σ hunit R
    have hRU' :
        FreeMod.smul (α₀ E σ R)
          (FreeMod.bind (fusionRightUnitHom D₁ (simpleObj a) (σ.symm (σ c)))
            (trJHom E σ R (simpleObj a) (simpleObj D₁.unit) (σ c)
              ⟨σ a, D₂.unit, PLift.up (σ.symm_apply_apply a).symm,
                PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm, ν⟩)) =
        (catOf D₂).rightUnitHom (relabelObj σ (simpleObj a)) (σ c)
          ⟨σ a, D₂.unit, PLift.up (σ.symm_apply_apply a).symm, PLift.up rfl, ν⟩ := by
      have hStep :
          (catOf D₂).comp (relabelHom σ ((catOf D₁).rightUnitHom (simpleObj a)))
            ((catOf D₂).comp (absJHom E (relabelObj σ) R.iso (simpleObj a) (catOf D₁).unitObj)
              ((catOf D₂).tensorHom ((catOf D₂).id (relabelObj σ (simpleObj a))) (absJ₀Hom E (relabelObj σ) R.iso)))
            (σ c) ⟨σ a, D₂.unit, PLift.up (σ.symm_apply_apply a).symm, PLift.up rfl, ν⟩ =
          FreeMod.smul (α₀ E σ R)
            (FreeMod.bind (fusionRightUnitHom D₁ (simpleObj a) (σ.symm (σ c)))
              (trJHom E σ R (simpleObj a) (simpleObj D₁.unit) (σ c)
                ⟨σ a, D₂.unit, PLift.up (σ.symm_apply_apply a).symm,
                  PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm, ν⟩)) := by
        have hInner :
            (catOf D₂).comp (absJHom E (relabelObj σ) R.iso (simpleObj a) (catOf D₁).unitObj)
              ((catOf D₂).tensorHom ((catOf D₂).id (relabelObj σ (simpleObj a))) (absJ₀Hom E (relabelObj σ) R.iso))
              (σ c) ⟨σ a, D₂.unit, PLift.up (σ.symm_apply_apply a).symm, PLift.up rfl, ν⟩ =
            FreeMod.smul (α₀ E σ R)
              (trJHom E σ R (simpleObj a) (simpleObj D₁.unit) (σ c)
                ⟨σ a, D₂.unit, PLift.up (σ.symm_apply_apply a).symm,
                  PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm, ν⟩) := by
          refine (FM.bind_bind (trJHom E σ R (simpleObj a) (simpleObj D₁.unit) (σ c)) _ _).trans ?_
          refine (FM.bind_basis _ _).trans ?_
          refine (congrArg (FreeMod.bind _) hJ0).trans ?_
          exact (FM.bind_smul _ _ _).trans (congrArg (FreeMod.smul _)
            ((FM.bind_basis _ _).trans (FM.bind_basis (trJHom E σ R (simpleObj a) (simpleObj D₁.unit) (σ c)) _)))
        exact (congrArg (FreeMod.bind (fusionRightUnitHom D₁ (simpleObj a) (σ.symm (σ c)))) hInner).trans
          (FM.bind_smul (fusionRightUnitHom D₁ (simpleObj a) (σ.symm (σ c))) _ _)
      exact hStep.symm.trans hRU
    have hRU := hRU'
    have hLift := congrArg (FreeMod.map (fun h : PLift (a = σ.symm (σ c)) =>
      PLift.up ((congrArg σ h.down).trans (σ.apply_symm_apply (σ c))))) hRU
    simp only [catOf, fusionRightUnitHom, FreeMod.map, FM.bind_smul] at hLift
    refine Eq.trans ?_ (hLift.trans ?_)
    · simp only [convUInv, FreeMod.map, FM.bind_smul, FM.bind_bind, FM.bind_basis]
      have h_tr : trJHom E σ R (simpleObj a) (simpleObj D₁.unit) (σ c)
          ⟨σ a, σ D₁.unit, PLift.up (σ.symm_apply_apply a).symm,
            PLift.up (σ.symm_apply_apply D₁.unit).symm, castV rfl hunit.symm rfl ν⟩ =
          trJHom E σ R (simpleObj a) (simpleObj D₁.unit) (σ c)
            ⟨σ a, D₂.unit, PLift.up (σ.symm_apply_apply a).symm,
              PLift.up (σ.symm_apply_eq.mpr hunit.symm).symm, ν⟩ := by
        have hU : ∀ (u : D₂.I) (hu : σ D₁.unit = u) (ν' : D₂.V (σ a) u (σ c)),
            trJHom E σ R (simpleObj a) (simpleObj D₁.unit) (σ c)
              ⟨σ a, σ D₁.unit, PLift.up (σ.symm_apply_apply a).symm,
                PLift.up (σ.symm_apply_apply D₁.unit).symm, castV rfl hu.symm rfl ν'⟩ =
            trJHom E σ R (simpleObj a) (simpleObj D₁.unit) (σ c)
              ⟨σ a, u, PLift.up (σ.symm_apply_apply a).symm,
                PLift.up (σ.symm_apply_eq.mpr hu.symm).symm, ν'⟩ := by
          intro u hu ν'; subst hu; rfl
        exact hU D₂.unit hunit ν
      rw [h_tr]
      apply congrArg (FreeMod.smul (α₀ E σ R))
      refine Eq.trans ?_ (FM.bind_bind _ (fusionRightUnitHom D₁ (simpleObj a) (σ.symm (σ c))) _).symm
      apply FM.bind_congr; intro ⟨a₁, u₁, ⟨ha₁⟩, ⟨hu₁⟩, μ₁⟩
      subst ha₁ hu₁
      have hAux : ∀ (c₁ : D₁.I) (hc : c₁ = c) (μ₁ : D₁.V a D₁.unit c₁),
          FreeMod.bind (fun h : PLift (a = c) => FreeMod.basis (PLift.up (congrArg σ h.down)))
            ((D₁.rightUnit a c).toFun (castV rfl rfl hc μ₁)) =
          FreeMod.bind (fun h : PLift (a = c₁) => FreeMod.basis
            (PLift.up ((congrArg σ (h.down.trans hc)).trans rfl)))
            ((D₁.rightUnit a c₁).toFun μ₁) := by
        intro c₁ hc μ₁; subst hc; rfl
      refine (hAux (σ.symm (σ c)) (σ.symm_apply_apply c) μ₁).trans ?_
      refine Eq.trans ?_ (FM.bind_bind _ _ _).symm
      apply FM.bind_congr; intro ⟨h'⟩
      refine Eq.trans ?_ (FM.bind_basis _ _).symm
      subst h'; rfl
    · refine (FM.bind_bind _ _ _).trans ((FM.bind_congr (fun ⟨h'⟩ => ?_) _).trans (FM.bind_id _))
      exact (FM.bind_basis _ _).trans (by have hac : a = c := σ.injective h'; subst hac; rfl)
  have h1 := congrArg (FreeMod.bind (fun μ' =>
    FreeMod.map (fun h : PLift (a = c) => PLift.up (congrArg σ h.down))
      ((D₁.rightUnit a c).toFun μ'))) (congrFun (convU_inv_comp E σ hunit R a D₁.unit c) μ)
  simp only [LinMap.comp, LinMap.id, FM.bind_bind, FM.bind_basis] at h1
  refine Eq.trans ?_ h1
  apply FM.bind_congr; intro ν
  have h2 := hInv (hunit ▸ ν)
  have h_eq : castV rfl hunit.symm rfl (hunit ▸ ν) = ν := by
    have hAux : ∀ (u₁ u₂ : D₂.I) (hu : u₁ = u₂) (v : D₂.V (σ a) u₁ (σ c)),
        castV rfl hu.symm rfl (hu ▸ v) = v := fun _ _ hu _ => by subst hu; rfl
    exact hAux _ _ hunit ν
  rw [h_eq] at h2
  exact h2.symm

private theorem convU_R (a b c : D₁.I) (μ : D₁.V a b c) :
    FreeMod.bind (convU E σ hunit R b a c).toFun ((D₁.R a b c).toFun μ) =
    FreeMod.bind (D₂.R (σ a) (σ b) (σ c)).toFun ((convU E σ hunit R a b c).toFun μ) := by
  have hInv : ∀ ν : D₂.V (σ a) (σ b) (σ c),
      FreeMod.bind (D₁.R a b c).toFun (convUInv E σ R a b c ν) =
      FreeMod.bind (convUInv E σ R b a c) ((D₂.R (σ a) (σ b) (σ c)).toFun ν) := by
    intro ν
    have hB := congrFun (congrFun (absJ_braid E (relabelObj σ) (relabelHom σ) R.iso R.nat
      (simpleObj a) (simpleObj b)) (σ c))
      ⟨σ a, σ b, PLift.up (σ.symm_apply_apply a).symm, PLift.up (σ.symm_apply_apply b).symm, ν⟩
    simp only [catOf, LinMap.comp, relabelHom, fusionBraidHom, FreeMod.map,
      FM.bind_bind, FM.bind_basis] at hB
    have hS := congrArg (FreeMod.smul (α₀ E σ R))
      (congrArg (FreeMod.map (fun ⟨_, _, ⟨hb⟩, ⟨ha⟩, μ'⟩ =>
        castV hb.symm ha.symm (σ.symm_apply_apply c) μ')) hB)
    simp only [FreeMod.map, FM.bind_bind] at hS
    refine Eq.trans ?_ (hS.trans ?_)
    · simp only [convUInv, trJHom, FreeMod.map, FM.bind_smul, FM.bind_bind, FM.bind_basis]
      apply congrArg (FreeMod.smul (α₀ E σ R))
      refine Eq.trans ?_ (FM.bind_bind _ (fusionBraidHom D₁ (simpleObj a) (simpleObj b) (σ.symm (σ c))) _).symm
      apply FM.bind_congr; intro ⟨a₁, b₁, ⟨ha₁⟩, ⟨hb₁⟩, μ₁⟩
      subst ha₁ hb₁
      simp only [fusionBraidHom, FreeMod.map]
      have hAux : ∀ (c₁ : D₁.I) (hc : c₁ = c) (μ₁ : D₁.V a b c₁),
          (D₁.R a b c).toFun (castV rfl rfl hc μ₁) =
          FreeMod.bind (fun μ' => FreeMod.basis (castV rfl rfl hc μ')) ((D₁.R a b c₁).toFun μ₁) := by
        intro c₁ hc μ₁; subst hc; exact (FM.bind_id _).symm
      refine (hAux (σ.symm (σ c)) (σ.symm_apply_apply c) μ₁).trans ?_
      refine Eq.trans ?_ (FM.bind_bind _ _ _).symm
      exact FM.bind_congr (fun μ' => (FM.bind_basis _ _).symm) _
    · rw [← FM.bind_smul_fn]; rfl
  have h1 := congrArg (FreeMod.bind (convUTo E σ hunit R b a c))
    (congrArg (FreeMod.bind (D₁.R a b c).toFun) (congrFun (convU_inv_comp E σ hunit R a b c) μ))
  simp only [LinMap.comp, LinMap.id, FM.bind_bind, FM.bind_basis] at h1
  refine h1.symm.trans ?_
  apply FM.bind_congr; intro ν
  rw [← FM.bind_bind, hInv ν, FM.bind_bind]
  have hc : ∀ w, FreeMod.bind (convUTo E σ hunit R b a c) (convUInv E σ R b a c w) = FreeMod.basis w :=
    fun w => congrFun (convU_comp_inv E σ hunit R b a c) w
  rw [FM.bind_congr hc, FM.bind_id]

private theorem convU_F (a b c d e : D₁.I) (μ₁ : D₁.V a b e) (μ₂ : D₁.V e c d) :
    FreeMod.bind
      (fun ⟨f, νbc, νaf⟩ =>
        FreeMod.bind
          (fun wbc => FreeMod.map (fun waf => (⟨σ f, wbc, waf⟩ :
            Σ f' : D₂.I, D₂.V (σ b) (σ c) f' × D₂.V (σ a) f' (σ d)))
            ((convU E σ hunit R a f d).toFun νaf))
          ((convU E σ hunit R b c f).toFun νbc))
      ((D₁.F a b c d).toFun ⟨e, μ₁, μ₂⟩) =
    FreeMod.bind
      (fun w₁ =>
        FreeMod.bind
          (fun w₂ => (D₂.F (σ a) (σ b) (σ c) (σ d)).toFun ⟨σ e, w₁, w₂⟩)
          ((convU E σ hunit R e c d).toFun μ₂))
      ((convU E σ hunit R a b e).toFun μ₁) := by
  have hInv : ∀ (w₁ : D₂.V (σ a) (σ b) (σ e)) (w₂ : D₂.V (σ e) (σ c) (σ d)),
      FreeMod.bind (fun μ₁' =>
        FreeMod.bind (fun μ₂' => (D₁.F a b c d).toFun ⟨e, μ₁', μ₂'⟩)
          (convUInv E σ R e c d w₂))
        (convUInv E σ R a b e w₁) =
      FreeMod.bind (fun ⟨f', wbc, waf⟩ =>
        FreeMod.bind (fun νbc =>
          FreeMod.map (fun νaf => (⟨σ.symm f', νbc, νaf⟩ :
            Σ f : D₁.I, D₁.V b c f × D₁.V a f d))
            (convUInv E σ R a (σ.symm f') d (castV rfl (σ.apply_symm_apply f').symm rfl waf)))
          (convUInv E σ R b c (σ.symm f') (castV rfl rfl (σ.apply_symm_apply f').symm wbc)))
        ((D₂.F (σ a) (σ b) (σ c) (σ d)).toFun ⟨σ e, w₁, w₂⟩) := by
    intro w₁ w₂
    let X := simpleObj a
    let Y := simpleObj b
    let Z := simpleObj c
    have hA := congrFun (congrFun (absJ_assoc E (relabelObj σ) (relabelHom σ) R.iso R.nat X Y Z) (σ d))
      ⟨σ e, σ c,
        ⟨σ a, σ b, PLift.up (σ.symm_apply_apply a).symm, PLift.up (σ.symm_apply_apply b).symm, w₁⟩,
        PLift.up (σ.symm_apply_apply c).symm, w₂⟩
    simp only [catOf, LinMap.comp, LinMap.id, relabelHom, fusionAssocHom, fusionTensorHom,
      FreeMod.map, FM.bind_bind, FM.bind_basis] at hA
    let proj : relabelObj σ (fusionTensorObj D₁ X (fusionTensorObj D₁ Y Z)) (σ d) →
        (Σ f : D₁.I, D₁.V b c f × D₁.V a f d) :=
      fun ⟨_, f, ⟨ha⟩, ⟨_, _, ⟨hb⟩, ⟨hc⟩, νbc⟩, νaf⟩ =>
        ⟨f, castV hb.symm hc.symm rfl νbc, castV ha.symm rfl (σ.symm_apply_apply d) νaf⟩
    have hS := congrArg (FreeMod.smul (k.mul (α₀ E σ R) (α₀ E σ R)))
      (congrArg (FreeMod.map proj) hA)
    simp only [FreeMod.map, FM.bind_bind] at hS
    refine Eq.trans ?_ (hS.trans ?_)
    · have hOuter : ∀ (p : relabelObj σ (fusionTensorObj D₁ X Y) (σ e)),
          FreeMod.smul (α₀ E σ R)
            (trJHom E σ R (fusionTensorObj D₁ X Y) Z (σ d)
              ⟨σ e, σ c, p, PLift.up (σ.symm_apply_apply c).symm, w₂⟩) =
          FreeMod.map (fun μ₂' : D₁.V e c d =>
            (⟨e, c, castObj (X := fusionTensorObj D₁ X Y) (σ.symm_apply_apply e) p,
              PLift.up rfl, castV rfl rfl (σ.symm_apply_apply d).symm μ₂'⟩ :
              relabelObj σ (fusionTensorObj D₁ (fusionTensorObj D₁ X Y) Z) (σ d)))
            (convUInv E σ R e c d w₂) := by
        intro p
        have hEq := trJHom_eq_convUInv E σ R (fusionTensorObj D₁ X Y) Z e c d
          (castObj (X := fusionTensorObj D₁ X Y) (σ.symm_apply_apply e) p) (PLift.up rfl) w₂
        have hp : castObj (X := fusionTensorObj D₁ X Y) (σ.symm_apply_apply e).symm
            (castObj (X := fusionTensorObj D₁ X Y) (σ.symm_apply_apply e) p) = p :=
          (castObj_castObj (X := fusionTensorObj D₁ X Y) _ _ p).trans (castObj_rfl p)
        have hc : castObj (X := Z) (σ.symm_apply_apply c).symm (PLift.up rfl) =
            PLift.up (σ.symm_apply_apply c).symm := by
          have hAux : ∀ (c₁ : D₁.I) (h : c₁ = c), castObj (X := simpleObj c) h.symm (PLift.up rfl) = PLift.up h.symm :=
            fun _ h => by subst h; rfl
          exact hAux _ (σ.symm_apply_apply c)
        rw [hp, hc] at hEq
        exact hEq
      rw [FM.mul_smul, ← FM.bind_smul_fn]
      symm
      simp only [convUInv, trJHom, FreeMod.map, FM.bind_smul, FM.bind_bind, FM.bind_basis]
      apply congrArg (FreeMod.smul (α₀ E σ R))
      refine (FM.bind_bind _ (fusionAssocHom D₁ X Y Z (σ.symm (σ d))) _).trans ?_
      refine (FM.bind_bind _ _ _).trans ?_
      apply FM.bind_congr; intro p
      refine (FM.bind_bind _ _ _).trans ((FM.bind_basis _ _).trans ?_)
      have hMoveSmul : ∀ a₁, FreeMod.bind (fun a₂ => FreeMod.smul (α₀ E σ R) (FreeMod.basis (proj a₂)))
          (fusionAssocHom D₁ X Y Z (σ.symm (σ d)) a₁) =
        FreeMod.smul (α₀ E σ R) (FreeMod.bind (fun a₂ => FreeMod.basis (proj a₂))
          (fusionAssocHom D₁ X Y Z (σ.symm (σ d)) a₁)) :=
        fun a₁ => FM.bind_smul_fn _ _ _
      refine (FM.bind_congr hMoveSmul _).trans ((FM.bind_smul_fn _ _ _).trans ?_)
      refine (FM.bind_smul _ _ _).symm.trans ?_
      refine (congrArg (FreeMod.bind _) (hOuter p)).trans ?_
      rcases p with ⟨a₁, b₁, ⟨ha₁⟩, ⟨hb₁⟩, μ₁'⟩
      subst ha₁ hb₁
      simp only [convUInv, trJHom, FreeMod.map, FM.bind_smul, FM.bind_bind, FM.bind_basis]
      refine (FM.bind_smul _ _ _).trans (congrArg (FreeMod.smul (α₀ E σ R)) ((FM.bind_bind _ _ _).trans ?_))
      apply FM.bind_congr; intro ⟨e₁, c₁, ⟨he₁⟩, ⟨hc₁⟩, μ₂'⟩
      subst he₁ hc₁
      refine (FM.bind_basis _ _).trans ?_
      let μ₂'' : D₁.V e c d := castV rfl rfl (σ.symm_apply_apply d) μ₂'
      change FreeMod.bind (fun p => FreeMod.basis (proj p))
        (fusionAssocHom D₁ X Y Z (σ.symm (σ d))
          ⟨e, c, castObj (X := fusionTensorObj D₁ X Y) (σ.symm_apply_apply e)
            ⟨a, b, PLift.up rfl, PLift.up rfl, μ₁'⟩, PLift.up rfl,
            castV rfl rfl (σ.symm_apply_apply d).symm μ₂''⟩) =
        (D₁.F a b c d).toFun ⟨e, castV rfl rfl (σ.symm_apply_apply e) μ₁', μ₂''⟩
      generalize μ₂'' = μ₂'
      have hAux : ∀ (e₁ d₁ : D₁.I) (he : e₁ = e) (hd : d₁ = d) (μ₁' : D₁.V a b e₁),
          FreeMod.bind (fun p => FreeMod.basis
            (⟨p.1, p.2.1, castV rfl rfl hd p.2.2⟩ : Σ f : D₁.I, D₁.V b c f × D₁.V a f d))
            ((D₁.F a b c d₁).toFun ⟨e, castV rfl rfl he μ₁', castV rfl rfl hd.symm μ₂'⟩) =
          (D₁.F a b c d).toFun ⟨e, castV rfl rfl he μ₁', μ₂'⟩ := by
        intro e₁ d₁ he hd μ₁'; subst he hd; exact FM.bind_id _
      have hCastObj : castObj (X := fusionTensorObj D₁ X Y) (σ.symm_apply_apply e)
          (⟨a, b, PLift.up rfl, PLift.up rfl, μ₁'⟩ : fusionTensorObj D₁ X Y (σ.symm (σ e))) =
          ⟨a, b, PLift.up rfl, PLift.up rfl, castV rfl rfl (σ.symm_apply_apply e) μ₁'⟩ := by
        have hAuxO : ∀ (e₁ : D₁.I) (he : e₁ = e) (μ₁' : D₁.V a b e₁),
            castObj (X := fusionTensorObj D₁ X Y) he ⟨a, b, PLift.up rfl, PLift.up rfl, μ₁'⟩ =
            ⟨a, b, PLift.up rfl, PLift.up rfl, castV rfl rfl he μ₁'⟩ := by
          intro e₁ he μ₁'; subst he; rfl
        exact hAuxO (σ.symm (σ e)) (σ.symm_apply_apply e) μ₁'
      rw [hCastObj]
      refine (FM.bind_bind _ _ _).trans ((FM.bind_congr (fun p => FM.bind_basis _ _) _).trans ?_)
      exact hAux (σ.symm (σ e)) (σ.symm (σ d)) (σ.symm_apply_apply e) (σ.symm_apply_apply d) μ₁'
    · rw [FM.mul_smul, ← FM.bind_smul_fn, ← FM.bind_smul_fn]
      apply FM.bind_congr; intro ⟨f', wbc, waf⟩
      revert f' wbc waf
      refine equiv_elim σ fun f₀ => ?_
      intro wbc waf
      rw [← FM.bind_smul_fn]
      have hOuterR : ∀ (q : relabelObj σ (fusionTensorObj D₁ Y Z) (σ f₀)),
          FreeMod.smul (α₀ E σ R)
            (trJHom E σ R X (fusionTensorObj D₁ Y Z) (σ d)
              ⟨σ a, σ f₀, PLift.up (σ.symm_apply_apply a).symm, q, waf⟩) =
          FreeMod.map (fun νaf : D₁.V a f₀ d =>
            (⟨a, f₀, PLift.up rfl, castObj (X := fusionTensorObj D₁ Y Z) (σ.symm_apply_apply f₀) q,
              castV rfl rfl (σ.symm_apply_apply d).symm νaf⟩ :
              relabelObj σ (fusionTensorObj D₁ X (fusionTensorObj D₁ Y Z)) (σ d)))
            (convUInv E σ R a f₀ d waf) := by
        intro q
        have hEq := trJHom_eq_convUInv E σ R X (fusionTensorObj D₁ Y Z) a f₀ d
          (PLift.up rfl) (castObj (X := fusionTensorObj D₁ Y Z) (σ.symm_apply_apply f₀) q) waf
        have hq : castObj (X := fusionTensorObj D₁ Y Z) (σ.symm_apply_apply f₀).symm
            (castObj (X := fusionTensorObj D₁ Y Z) (σ.symm_apply_apply f₀) q) = q :=
          (castObj_castObj (X := fusionTensorObj D₁ Y Z) _ _ q).trans (castObj_rfl q)
        have ha : castObj (X := X) (σ.symm_apply_apply a).symm (PLift.up rfl) =
            PLift.up (σ.symm_apply_apply a).symm := by
          have hAux : ∀ (a₁ : D₁.I) (h : a₁ = a), castObj (X := simpleObj a) h.symm (PLift.up rfl) = PLift.up h.symm :=
            fun _ h => by subst h; rfl
          exact hAux _ (σ.symm_apply_apply a)
        rw [ha, hq] at hEq
        exact hEq
      have hEqR :
          FreeMod.smul (α₀ E σ R)
            (FreeMod.bind (fun q => FreeMod.smul (α₀ E σ R)
              (FreeMod.bind (fun r => FreeMod.basis (proj r))
                (trJHom E σ R X (fusionTensorObj D₁ Y Z) (σ d)
                  ⟨σ a, σ f₀, PLift.up (σ.symm_apply_apply a).symm, q, waf⟩)))
              (trJHom E σ R Y Z (σ f₀)
                ⟨σ b, σ c, PLift.up (σ.symm_apply_apply b).symm,
                  PLift.up (σ.symm_apply_apply c).symm, wbc⟩)) =
          FreeMod.bind (fun νbc =>
            FreeMod.map (fun νaf => (⟨f₀, νbc, νaf⟩ : Σ f : D₁.I, D₁.V b c f × D₁.V a f d))
              (convUInv E σ R a f₀ d waf))
            (convUInv E σ R b c f₀ wbc) := by
        simp only [convUInv, FreeMod.map, FM.bind_smul, FM.bind_bind, FM.bind_basis]
        apply congrArg (FreeMod.smul (α₀ E σ R))
        apply FM.bind_congr; intro q
        have hL1 : FreeMod.smul (α₀ E σ R)
            (FreeMod.bind (fun r => FreeMod.basis (proj r))
              (trJHom E σ R X (fusionTensorObj D₁ Y Z) (σ d)
                ⟨σ a, σ f₀, PLift.up (σ.symm_apply_apply a).symm, q, waf⟩)) =
            FreeMod.bind (fun r => FreeMod.basis (proj r))
              (FreeMod.smul (α₀ E σ R)
                (trJHom E σ R X (fusionTensorObj D₁ Y Z) (σ d)
                  ⟨σ a, σ f₀, PLift.up (σ.symm_apply_apply a).symm, q, waf⟩)) :=
          (FM.bind_smul _ _ _).symm
        refine hL1.trans ((congrArg (FreeMod.bind (fun r => FreeMod.basis (proj r))) (hOuterR q)).trans ?_)
        rcases q with ⟨b₁, c₁, ⟨hb₁⟩, ⟨hc₁⟩, νbc⟩
        subst hb₁ hc₁
        simp only [convUInv, FreeMod.map, FM.bind_smul, FM.bind_bind, FM.bind_basis]
        refine (FM.bind_smul _ _ _).trans (congrArg (FreeMod.smul (α₀ E σ R)) ((FM.bind_bind _ _ _).trans ?_))
        apply FM.bind_congr; intro ⟨a₁, f₁, ⟨ha₁⟩, ⟨hf₁⟩, νaf⟩
        subst ha₁ hf₁
        refine (FM.bind_basis _ _).trans ?_
        let νaf' : D₁.V a f₀ d := castV rfl rfl (σ.symm_apply_apply d) νaf
        change FreeMod.basis (proj ⟨a, f₀, PLift.up rfl,
          castObj (X := fusionTensorObj D₁ Y Z) (σ.symm_apply_apply f₀)
            ⟨b, c, PLift.up rfl, PLift.up rfl, νbc⟩,
          castV rfl rfl (σ.symm_apply_apply d).symm νaf'⟩) =
          FreeMod.basis ⟨f₀, castV rfl rfl (σ.symm_apply_apply f₀) νbc, νaf'⟩
        generalize νaf' = νaf
        have hCastQ : castObj (X := fusionTensorObj D₁ Y Z) (σ.symm_apply_apply f₀)
            (⟨b, c, PLift.up rfl, PLift.up rfl, νbc⟩ : fusionTensorObj D₁ Y Z (σ.symm (σ f₀))) =
            ⟨b, c, PLift.up rfl, PLift.up rfl, castV rfl rfl (σ.symm_apply_apply f₀) νbc⟩ := by
          have hAuxQ : ∀ (f₁ : D₁.I) (hf : f₁ = f₀) (νbc : D₁.V b c f₁),
              castObj (X := fusionTensorObj D₁ Y Z) hf ⟨b, c, PLift.up rfl, PLift.up rfl, νbc⟩ =
              ⟨b, c, PLift.up rfl, PLift.up rfl, castV rfl rfl hf νbc⟩ := by
            intro f₁ hf νbc; subst hf; rfl
          exact hAuxQ (σ.symm (σ f₀)) (σ.symm_apply_apply f₀) νbc
        rw [hCastQ]
        apply congrArg FreeMod.basis
        simp only [proj, castV_castV, castV_rfl]
      refine Eq.trans ?_ (hEqR.trans ?_)
      · exact congrArg (FreeMod.smul (α₀ E σ R)) ((FM.bind_basis _ _).trans (FM.bind_smul_fn _ _ _).symm)
      · have hAuxF : ∀ (f₁ : D₁.I) (hf : f₁ = f₀) (hf' : σ f₀ = σ f₁),
            FreeMod.bind (fun νbc => FreeMod.map (fun νaf => (⟨f₀, νbc, νaf⟩ :
              Σ f : D₁.I, D₁.V b c f × D₁.V a f d)) (convUInv E σ R a f₀ d waf))
              (convUInv E σ R b c f₀ wbc) =
            FreeMod.bind (fun νbc => FreeMod.map (fun νaf => (⟨f₁, νbc, νaf⟩ :
              Σ f : D₁.I, D₁.V b c f × D₁.V a f d))
              (convUInv E σ R a f₁ d (castV rfl hf' rfl waf)))
              (convUInv E σ R b c f₁ (castV rfl rfl hf' wbc)) := by
          intro f₁ hf hf'; subst hf; rfl
        exact hAuxF (σ.symm (σ f₀)) (σ.symm_apply_apply f₀) (σ.apply_symm_apply (σ f₀)).symm
  let toPair : (Σ f : D₁.I, D₁.V b c f × D₁.V a f d) →
      FreeMod k (Σ f' : D₂.I, D₂.V (σ b) (σ c) f' × D₂.V (σ a) f' (σ d)) :=
    fun ⟨f, νbc, νaf⟩ =>
      FreeMod.bind (fun wbc => FreeMod.map (fun waf => ⟨σ f, wbc, waf⟩)
        (convUTo E σ hunit R a f d νaf)) (convUTo E σ hunit R b c f νbc)
  have hc₁ := congrFun (convU_inv_comp E σ hunit R a b e) μ₁
  have hc₂ := congrFun (convU_inv_comp E σ hunit R e c d) μ₂
  have hStart :
      FreeMod.bind toPair ((D₁.F a b c d).toFun ⟨e, μ₁, μ₂⟩) =
      FreeMod.bind (fun μ₁' =>
        FreeMod.bind (fun μ₂' => FreeMod.bind toPair ((D₁.F a b c d).toFun ⟨e, μ₁', μ₂'⟩))
          (FreeMod.bind (convUInv E σ R e c d) (convUTo E σ hunit R e c d μ₂)))
        (FreeMod.bind (convUInv E σ R a b e) (convUTo E σ hunit R a b e μ₁)) := by
    rw [show FreeMod.bind (convUInv E σ R a b e) (convUTo E σ hunit R a b e μ₁) = FreeMod.basis μ₁ from hc₁,
        show FreeMod.bind (convUInv E σ R e c d) (convUTo E σ hunit R e c d μ₂) = FreeMod.basis μ₂ from hc₂,
        FM.bind_basis, FM.bind_basis]
  refine hStart.trans ?_
  rw [FM.bind_bind]
  apply FM.bind_congr; intro w₁
  rw [FM.bind_comm, FM.bind_bind]
  apply FM.bind_congr; intro w₂
  have hLift := congrArg (FreeMod.bind toPair) (hInv w₁ w₂)
  simp only [FM.bind_bind] at hLift
  rw [FM.bind_comm]
  refine hLift.trans ?_
  have hCancel : ∀ p : (Σ f' : D₂.I, D₂.V (σ b) (σ c) f' × D₂.V (σ a) f' (σ d)),
      FreeMod.bind (fun νbc => FreeMod.bind (fun νaf => toPair ⟨σ.symm p.1, νbc, νaf⟩)
        (convUInv E σ R a (σ.symm p.1) d (castV rfl (σ.apply_symm_apply p.1).symm rfl p.2.2)))
        (convUInv E σ R b c (σ.symm p.1) (castV rfl rfl (σ.apply_symm_apply p.1).symm p.2.1)) =
      FreeMod.basis p := by
    intro ⟨f', wbc, waf⟩
    revert f' wbc waf
    refine equiv_elim σ fun f₀ => ?_
    intro wbc waf
    have hAuxC : ∀ (f₁ : D₁.I) (hf : f₁ = f₀) (hf' : σ f₀ = σ f₁),
        FreeMod.bind (fun νbc => FreeMod.bind (fun νaf => toPair ⟨f₁, νbc, νaf⟩)
          (convUInv E σ R a f₁ d (castV rfl hf' rfl waf)))
          (convUInv E σ R b c f₁ (castV rfl rfl hf' wbc)) =
        FreeMod.basis ⟨σ f₀, wbc, waf⟩ := by
      intro f₁ hf hf'; subst hf
      simp only [toPair, FreeMod.map, castV_rfl]
      have h1 : ∀ νbc,
          FreeMod.bind (fun νaf => FreeMod.bind (fun wbc' => FreeMod.bind (fun waf' =>
            FreeMod.basis (⟨σ f₁, wbc', waf'⟩ : Σ f' : D₂.I, D₂.V (σ b) (σ c) f' × D₂.V (σ a) f' (σ d)))
            (convUTo E σ hunit R a f₁ d νaf)) (convUTo E σ hunit R b c f₁ νbc))
            (convUInv E σ R a f₁ d waf) =
          FreeMod.bind (fun wbc' => FreeMod.basis ⟨σ f₁, wbc', waf⟩) (convUTo E σ hunit R b c f₁ νbc) := by
        intro νbc
        rw [FM.bind_comm]
        apply FM.bind_congr; intro wbc'
        rw [← FM.bind_bind]
        have hc' : FreeMod.bind (convUTo E σ hunit R a f₁ d) (convUInv E σ R a f₁ d waf) = FreeMod.basis waf :=
          congrFun (convU_comp_inv E σ hunit R a f₁ d) waf
        rw [hc', FM.bind_basis]
      rw [FM.bind_congr h1, ← FM.bind_bind]
      have hc'' : FreeMod.bind (convUTo E σ hunit R b c f₁) (convUInv E σ R b c f₁ wbc) = FreeMod.basis wbc :=
        congrFun (convU_comp_inv E σ hunit R b c f₁) wbc
      rw [hc'', FM.bind_basis]
    exact hAuxC (σ.symm (σ f₀)) (σ.symm_apply_apply f₀) (σ.apply_symm_apply (σ f₀)).symm
  have hRes :
      FreeMod.bind (fun x => FreeMod.bind (fun a_1 => FreeMod.bind (fun a_2 =>
        toPair ⟨σ.symm x.fst, a_1, a_2⟩)
        (convUInv E σ R a (σ.symm x.fst) d (castV rfl (σ.apply_symm_apply x.fst).symm rfl x.snd.snd)))
        (convUInv E σ R b c (σ.symm x.fst) (castV rfl rfl (σ.apply_symm_apply x.fst).symm x.snd.fst)))
        ((D₂.F (σ a) (σ b) (σ c) (σ d)).toFun ⟨σ e, w₁, w₂⟩) =
      (D₂.F (σ a) (σ b) (σ c) (σ d)).toFun ⟨σ e, w₁, w₂⟩ := by
    rw [FM.bind_congr hCancel, FM.bind_id]
  simpa only [FreeMod.map, FM.bind_bind, FM.bind_basis] using hRes

private def braidedEquivToGauge : GaugeEquiv D₁ D₂ where
  σ := σ
  map_unit := hunit
  u := convU E σ hunit R
  u_leftUnit := convU_leftUnit E σ hunit R
  u_rightUnit := convU_rightUnit E σ hunit R
  u_F := convU_F E σ hunit R
  u_R := convU_R E σ hunit R

end Converse

/-! ### 4. Positive Witness (`kleinStd` vs `kleinTwisted`) -/

private theorem klein_R_ne :
    (kleinStd.R (true, false) (false, true) (true, true)).toFun (PLift.up rfl) ≠
    (kleinTwisted.R (true, false) (false, true) (true, true)).toFun (PLift.up rfl) := by
  intro h
  have hev := congrArg (FreeMod.eval (fun _ => intRing.one)) h
  change (1 : Int) = (-1 : Int) at hev
  cases hev

private def kleinGaugeU (x y z : Bool × Bool) :
    LinIso intRing (GroupV kleinOp x y z) (GroupV kleinOp x y z) where
  toFun := fun h => FreeMod.smul (boolSign (x.1 && y.2)) (FreeMod.basis h)
  invFun := fun h => FreeMod.smul (boolSign (x.1 && y.2)) (FreeMod.basis h)
  inv_comp := funext fun h => by
    change FreeMod.bind (fun h' => FreeMod.smul (boolSign (x.1 && y.2)) (FreeMod.basis h'))
      (FreeMod.smul (boolSign (x.1 && y.2)) (FreeMod.basis h)) = FreeMod.basis h
    rw [FM.bind_smul, FM.bind_basis, ← FM.mul_smul]
    have hsq : intRing.mul (boolSign (x.1 && y.2)) (boolSign (x.1 && y.2)) = intRing.one := by
      cases x.1 <;> cases y.2 <;> rfl
    rw [hsq, FM.one_smul]
  comp_inv := funext fun h => by
    change FreeMod.bind (fun h' => FreeMod.smul (boolSign (x.1 && y.2)) (FreeMod.basis h'))
      (FreeMod.smul (boolSign (x.1 && y.2)) (FreeMod.basis h)) = FreeMod.basis h
    rw [FM.bind_smul, FM.bind_basis, ← FM.mul_smul]
    have hsq : intRing.mul (boolSign (x.1 && y.2)) (boolSign (x.1 && y.2)) = intRing.one := by
      cases x.1 <;> cases y.2 <;> rfl
    rw [hsq, FM.one_smul]

private def kleinGauge : GaugeEquiv kleinStd kleinTwisted where
  σ := Equiv.refl _
  map_unit := rfl
  u := kleinGaugeU
  u_leftUnit a c μ := by
    rcases a with ⟨a₁, a₂⟩; rcases c with ⟨c₁, c₂⟩; rcases μ with ⟨h⟩
    exact (FM.bind_smul (fun ν => (kleinTwisted.leftUnit (a₁, a₂) (c₁, c₂)).toFun ν)
      (boolSign (false && a₂)) (FreeMod.basis (PLift.up h))).trans
      ((congrArg (FreeMod.smul _) (FM.bind_basis _ _)).trans
        (by cases a₁ <;> cases a₂ <;> exact FM.one_smul _))
  u_rightUnit a c μ := by
    rcases a with ⟨a₁, a₂⟩; rcases c with ⟨c₁, c₂⟩; rcases μ with ⟨h⟩
    exact (FM.bind_smul (fun ν => (kleinTwisted.rightUnit (a₁, a₂) (c₁, c₂)).toFun ν)
      (boolSign (a₁ && false)) (FreeMod.basis (PLift.up h))).trans
      ((congrArg (FreeMod.smul _) (FM.bind_basis _ _)).trans
        (by cases a₁ <;> cases a₂ <;> exact FM.one_smul _))
  u_F a b c d e μ₁ μ₂ := by
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩; rcases c with ⟨c₁, c₂⟩
    rcases μ₁ with ⟨rfl⟩; rcases μ₂ with ⟨rfl⟩
    have hL : ∀ (α β γ : Type) (r s : intRing.Carrier) (x : α) (y : β) (f : α → β → γ),
        FreeMod.bind (fun u => FreeMod.map (fun v => f u v) (FreeMod.smul s (FreeMod.basis y)))
          (FreeMod.smul r (FreeMod.basis x)) =
        FreeMod.smul (intRing.mul r s) (FreeMod.basis (f x y)) := by
      intro α β γ r s x y f
      rw [FM.bind_smul, FM.bind_basis]
      change FreeMod.smul r (FreeMod.bind (fun v => FreeMod.basis (f x v)) (FreeMod.smul s (FreeMod.basis y))) = _
      rw [FM.bind_smul, FM.bind_basis, ← FM.mul_smul]
    have hR : ∀ (α β γ : Type) (r s : intRing.Carrier) (x : α) (y : β) (f : α → β → FreeMod intRing γ),
        FreeMod.bind (fun u => FreeMod.bind (fun v => f u v) (FreeMod.smul s (FreeMod.basis y)))
          (FreeMod.smul r (FreeMod.basis x)) =
        FreeMod.smul (intRing.mul r s) (f x y) := by
      intro α β γ r s x y f
      rw [FM.bind_smul, FM.bind_basis, FM.bind_smul, FM.bind_basis, ← FM.mul_smul]
    have hSign :
        intRing.mul (boolSign (b₁ && c₂)) (boolSign (a₁ && (kleinOp (b₁, b₂) (c₁, c₂)).2)) =
        intRing.mul (boolSign (a₁ && b₂)) (boolSign ((kleinOp (a₁, a₂) (b₁, b₂)).1 && c₂)) := by
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl
    dsimp only [kleinStd, kleinTwisted, mkAbelianData, kleinGaugeU]
    rw [FM.bind_basis]
    refine (hL _ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (hR _ _ _ _ _ _ _ _).symm
    rw [hSign]; rfl
  u_R a b c μ := by
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩; rcases μ with ⟨rfl⟩
    have hStep : ∀ (α β : Type) (r s : intRing.Carrier) (x : α) (f : α → β),
        FreeMod.bind (fun u => FreeMod.smul s (FreeMod.basis (f u))) (FreeMod.smul r (FreeMod.basis x)) =
        FreeMod.smul (intRing.mul r s) (FreeMod.basis (f x)) := by
      intro α β r s x f
      rw [FM.bind_smul, FM.bind_basis, ← FM.mul_smul]
    have hSign :
        intRing.mul (boolSign false) (boolSign (b₁ && a₂)) =
        intRing.mul (boolSign (a₁ && b₂)) (boolSign (xor (a₁ && b₂) (a₂ && b₁))) := by
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl
    refine (hStep _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (hStep _ _ _ _ _ _).symm
    rw [hSign]; rfl

/-! ### 5. Negative Witness (`vecZ2` vs `sVecZ2`) -/

private theorem vecZ2_not_gauge_sVecZ2 : IsEmpty (GaugeEquiv vecZ2 sVecZ2) := by
  refine ⟨fun G => ?_⟩
  have hFalse : G.σ false = false := G.map_unit
  have hTrue : G.σ true = true := by
    cases h : G.σ true
    · exact Bool.noConfusion (G.σ.injective (h.trans hFalse.symm))
    · rfl
  have huR := G.u_R true true false (PLift.up rfl)
  have hEval := congrArg (FreeMod.eval (fun _ => intRing.one)) huR
  dsimp only [vecZ2, sVecZ2, mkAbelianData] at hEval
  rw [FM.bind_smul, FM.bind_basis] at hEval
  have hMul : ∀ (α β : Type) (hsub : ∀ x y : α, x = y) (a₀ : α)
      (g : α → FreeMod intRing β) (x : FreeMod intRing α),
      FreeMod.eval (fun _ => intRing.one) (FreeMod.bind g x) =
      intRing.mul (FreeMod.eval (fun _ => intRing.one) x)
        (FreeMod.eval (fun _ => intRing.one) (g a₀)) := by
    intro α β hsub a₀ g x
    have hx := FM.eq_smul_basis_of_subsingleton hsub a₀ x
    conv => lhs; rw [hx]
    rw [FM.bind_smul, FM.bind_basis, FM.eval_smul]
  have hSub : ∀ (a b c : Bool) (x y : GroupV z2Op a b c), x = y := by
    intro _ _ _ ⟨_⟩ ⟨_⟩; rfl
  let a0 : GroupV z2Op (G.σ true) (G.σ true) (G.σ false) :=
    PLift.up (by rw [hTrue, hFalse]; rfl)
  let v : Int := FreeMod.eval (fun _ => intRing.one) ((G.u true true false).toFun (PLift.up rfl))
  let w : Int := FreeMod.eval (fun _ => intRing.one) ((G.u true true false).invFun a0)
  have h1 : v = -v := by
    have hL : FreeMod.eval (fun _ => intRing.one)
        (FreeMod.smul (boolSign false) ((G.u true true false).toFun (PLift.up rfl))) = v := by
      rw [FM.eval_smul]; exact Int.one_mul v
    have hR : FreeMod.eval (fun _ => intRing.one)
        (FreeMod.bind (fun h => FreeMod.smul (boolSign (G.σ true && G.σ true))
          (FreeMod.basis (PLift.up ((by cases G.σ true <;> rfl : z2Op (G.σ true) (G.σ true) = z2Op (G.σ true) (G.σ true)).trans h.down))))
          ((G.u true true false).toFun (PLift.up rfl))) = -v := by
      have hM := hMul (sVecZ2.V (G.σ true) (G.σ true) (G.σ false)) (sVecZ2.V (G.σ true) (G.σ true) (G.σ false)) (hSub _ _ _) a0
        (sVecZ2.R (G.σ true) (G.σ true) (G.σ false)).toFun ((G.u true true false).toFun (PLift.up rfl))
      refine hM.trans ?_
      have hEv : FreeMod.eval (fun _ : sVecZ2.V (G.σ true) (G.σ true) (G.σ false) => intRing.one)
          ((sVecZ2.R (G.σ true) (G.σ true) (G.σ false)).toFun a0) = intRing.neg intRing.one :=
        (FM.eval_smul _ _ _).trans
          ((congrArg (intRing.mul _) (FM.eval_basis _ _)).trans (by rw [hTrue]; rfl))
      change intRing.mul v (FreeMod.eval (fun _ => intRing.one) ((sVecZ2.R (G.σ true) (G.σ true) (G.σ false)).toFun a0)) = -v
      rw [hEv]; exact Int.mul_neg_one v
    exact hL.symm.trans (hEval.trans hR)
  have h2 : v * w = 1 := by
    have hc := congrArg (FreeMod.eval (fun _ => intRing.one))
      (congrFun (G.u true true false).inv_comp (PLift.up rfl))
    change FreeMod.eval (fun _ => intRing.one)
      (FreeMod.bind (G.u true true false).invFun ((G.u true true false).toFun (PLift.up rfl))) = (1 : Int) at hc
    have hM := hMul (sVecZ2.V (G.σ true) (G.σ true) (G.σ false)) (vecZ2.V true true false) (hSub _ _ _) a0
      (G.u true true false).invFun ((G.u true true false).toFun (PLift.up rfl))
    exact hM.symm.trans hc
  have hv0 : v + v = 0 := by
    have hsum := congrArg (fun x : Int => v + x) h1
    rw [Int.add_right_neg] at hsum
    exact hsum
  have hzero : (v + v) * w = 0 := by rw [hv0]; exact Int.zero_mul w
  have htwo : (v + v) * w = 2 := by
    rw [Int.add_mul, h2]; rfl
  have h02 : (0 : Int) = 2 := hzero.symm.trans htwo
  cases h02

/-! ### 6. Main Solution Theorem -/

theorem main_proof :
    (∀ (k : CommRingData) (D₁ D₂ : BraidedFusionData k),
      GaugeEquiv D₁ D₂ → Nonempty (BraidedMonoidalEquiv (catOf D₁) (catOf D₂))) ∧
    (∀ (k : CommRingData) (D₁ D₂ : BraidedFusionData k)
      (E : BraidedMonoidalEquiv (catOf D₁) (catOf D₂)) (σ : D₁.I ≃ D₂.I),
      σ D₁.unit = D₂.unit → SimpleRelabeling E σ → Nonempty (GaugeEquiv D₁ D₂)) ∧
    ((kleinStd.R (true, false) (false, true) (true, true)).toFun (PLift.up rfl) ≠
        (kleinTwisted.R (true, false) (false, true) (true, true)).toFun (PLift.up rfl) ∧
      Nonempty (GaugeEquiv kleinStd kleinTwisted) ∧
      Nonempty (BraidedMonoidalEquiv (catOf kleinStd) (catOf kleinTwisted))) ∧
    (vecZ2.V = sVecZ2.V ∧
      (∀ a b c d, vecZ2.F a b c d = sVecZ2.F a b c d) ∧
      IsEmpty (GaugeEquiv vecZ2 sVecZ2)) :=
  ⟨fun _ _ _ G => ⟨gaugeToBraidedEquiv G⟩,
   fun _ _ _ E σ hunit R => ⟨braidedEquivToGauge E σ hunit R⟩,
   ⟨klein_R_ne, ⟨kleinGauge⟩, ⟨gaugeToBraidedEquiv kleinGauge⟩⟩,
   ⟨rfl, fun _ _ _ _ => rfl, vecZ2_not_gauge_sVecZ2⟩⟩

end OMA.P_mo_460494

theorem OMA.solution : type_of% @OMA.S_mo_460494.main := OMA.P_mo_460494.main_proof
