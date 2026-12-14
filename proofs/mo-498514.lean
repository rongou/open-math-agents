import OMAStatements.S_mo_498514

open OMA.S_mo_498514

namespace OMA.P_mo_498514

variable {k : Type} [Field k] {C : KLinCat k}
variable {P : RightMod C} {Q : LeftMod C} {V : Type} [AddCommGroup V] [Module k V]

def app' (a : LeftModHom Q (rightModHom P V)) (X : C.Obj) :
    Q.obj X →ₗ[k] (P.obj X →ₗ[k] V) := a.app X

def ev (a : LeftModHom Q (rightModHom P V)) : BTExpr P Q → V
  | .zero => 0
  | .tmul X p q => app' a X q p
  | .add x y => ev a x + ev a y
  | .neg x => -ev a x
  | .smul r x => r • ev a x

lemma ev_rel (a : LeftModHom Q (rightModHom P V)) {x y : BTExpr P Q}
    (h : BTRel P Q x y) : ev a x = ev a y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => simp only [ev, ih₁, ih₂]
  | neg_congr _ ih => simp only [ev, ih]
  | smul_congr _ _ ih => simp only [ev, ih]
  | add_assoc => simp only [ev, add_assoc]
  | zero_add => simp only [ev, zero_add]
  | add_zero => simp only [ev, add_zero]
  | neg_add_cancel => simp only [ev, neg_add_cancel]
  | add_comm => simp only [ev, add_comm]
  | one_smul => simp only [ev, one_smul]
  | mul_smul => simp only [ev, mul_smul]
  | smul_zero => simp only [ev, smul_zero]
  | smul_add => simp only [ev, smul_add]
  | add_smul => simp only [ev, add_smul]
  | zero_smul => simp only [ev, zero_smul]
  | tmul_add_left => simp only [ev, map_add]
  | tmul_add_right => simp only [ev, map_add, LinearMap.add_apply]
  | tmul_smul_left => simp only [ev, map_smul]
  | tmul_smul_right => simp only [ev, map_smul, LinearMap.smul_apply]
  | bal f p q =>
    exact (congrArg (fun l : P.obj _ →ₗ[k] V => l p) (a.naturality f q)).symm

def inv (a : LeftModHom Q (rightModHom P V)) : BalancedTensor P Q →ₗ[k] V where
  toFun := Quot.lift (ev a) (fun _ _ h => ev_rel a h)
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  map_smul' r x := Quot.inductionOn x fun _ => rfl

lemma hom_ext {M N : LeftMod C} {a b : LeftModHom M N}
    (h : ∀ X, a.app X = b.app X) : a = b := by
  cases a
  cases b
  congr
  exact funext h

def mk (e : BTExpr P Q) : BalancedTensor P Q := Quot.mk _ e

lemma bij : Function.Bijective (tensorHomMap P Q V) := by
  constructor
  · intro f g h
    apply LinearMap.ext
    intro x
    refine Quot.inductionOn x ?_
    intro e
    induction e with
    | zero => exact (map_zero f).trans (map_zero g).symm
    | tmul X p q =>
      exact congrArg (fun a : LeftModHom Q (rightModHom P V) => app' a X q p) h
    | add x y hx hy =>
      change f (mk x + mk y) =
        g (mk x + mk y)
      change f (mk x) = g (mk x) at hx
      change f (mk y) = g (mk y) at hy
      rw [map_add, map_add, hx, hy]
    | neg x hx =>
      change f (-mk x) = g (-mk x)
      change f (mk x) = g (mk x) at hx
      rw [map_neg, map_neg, hx]
    | smul r x hx =>
      change f (r • mk x) = g (r • mk x)
      change f (mk x) = g (mk x) at hx
      rw [map_smul, map_smul, hx]
  · intro a
    refine ⟨inv a, hom_ext ?_⟩
    intro X
    apply LinearMap.ext
    intro q
    apply LinearMap.ext
    intro p
    rfl

def tri (k : Type) [Field k] (x y : Bool) : Submodule k k :=
  if x = true ∧ y = false then ⊥ else ⊤

lemma tri_mul {x y z : Bool} (g : tri k y z) (f : tri k x y) :
    g.val * f.val ∈ tri k x z := by
  have hg := g.property
  have hf := f.property
  cases x <;> cases y <;> cases z <;> simp_all [tri]

def cat (k : Type) [Field k] : KLinCat k where
  Obj := Bool
  Hom x y := tri k x y
  homAdd _ _ := inferInstance
  homMod _ _ := inferInstance
  id x := ⟨1, by cases x <;> simp [tri]⟩
  comp {X Y Z} := {
    toFun := fun g => {
      toFun := fun f => ⟨g.val * f.val, tri_mul g f⟩
      map_add' := fun f f' => Subtype.ext (mul_add _ _ _)
      map_smul' := fun r f => Subtype.ext (by
        change g.val * (r * f.val) = r * (g.val * f.val)
        rw [mul_left_comm])
    }
    map_add' := fun g g' => LinearMap.ext fun f => Subtype.ext (add_mul _ _ _)
    map_smul' := fun r g => LinearMap.ext fun f => Subtype.ext (by
      change (r * g.val) * f.val = r * (g.val * f.val)
      exact mul_assoc _ _ _)
  }
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  comp_assoc h g f := Subtype.ext (mul_assoc _ _ _)

lemma example_cat : ∃ (X : KLinCat k) (x y : X.Obj),
    Subsingleton ((diagLeft X).obj (x, y)) ∧
    ¬ Subsingleton ((diagRight X).obj (x, y)) ∧
    ¬ Subsingleton ((dualBimod X).obj (x, y)) := by
  refine ⟨cat k, false, true, ?_, ?_, ?_⟩
  · change Subsingleton (tri k true false)
    constructor
    intro a b
    have ha := a.property
    have hb := b.property
    simp [tri] at ha hb
    exact ha.trans hb.symm
  · change ¬ Subsingleton (tri k false true)
    intro h
    let a : tri k false true := ⟨1, by simp [tri]⟩
    exact one_ne_zero (congrArg Subtype.val (h.elim a 0))
  · change ¬ Subsingleton (tri k false true →ₗ[k] k)
    intro h
    let a : tri k false true := ⟨1, by simp [tri]⟩
    exact one_ne_zero (congrArg (fun f : tri k false true →ₗ[k] k => f a)
      (h.elim (tri k false true).subtype 0))

end OMA.P_mo_498514

open OMA.P_mo_498514

theorem OMA.solution : type_of% @OMA.S_mo_498514.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intros
    exact bij
  · intros
    apply hom_ext
    intro X
    rfl
  · intros
    apply hom_ext
    intro X
    rfl
  · intros
    exact bij
  · intros
    exact example_cat
