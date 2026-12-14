import OMAStatements.S_mo_195335
import Mathlib
-- Credit: @pankajarm

open CategoryTheory MonoidalCategory
open OMA.S_mo_195335

namespace OMA.X195335

universe u v

noncomputable abbrev kField {K : Type u} (F : FieldData K) : Field K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  letI : Inv K := ⟨F.inv⟩
  Field.ofMinimalAxioms K F.add_assoc F.zero_add F.add_left_neg F.mul_assoc F.mul_comm
    F.one_mul (fun a ha => F.mul_inv_cancel a ha) F.inv_zero F.left_distrib
    ⟨F.zero, F.one, F.zero_ne_one⟩

section fieldlemmas
variable {K : Type u} (F : FieldData K)
lemma kf_add (a b : K) : F.add a b = @HAdd.hAdd K K K (@instHAdd K (kField F).toAdd) a b := rfl
lemma kf_mul (a b : K) : F.mul a b = @HMul.hMul K K K (@instHMul K (kField F).toMul) a b := rfl
lemma kf_neg (a : K) : F.neg a = @Neg.neg K (kField F).toNeg a := rfl
lemma kf_inv (a : K) : F.inv a = @Inv.inv K (kField F).toInv a := rfl
lemma kf_zero : F.zero = @OfNat.ofNat K 0 (@Zero.toOfNat0 K (kField F).toZero) := rfl
lemma kf_one : F.one = @OfNat.ofNat K 1 (@One.toOfNat1 K (kField F).toOne) := rfl
lemma kf_add' (a b : K) : letI := kField F; F.add a b = a + b := rfl
lemma kf_mul' (a b : K) : letI := kField F; F.mul a b = a * b := rfl
lemma kf_neg' (a : K) : letI := kField F; F.neg a = -a := rfl
lemma kf_inv' (a : K) : letI := kField F; F.inv a = a⁻¹ := rfl
lemma kf_zero' : letI := kField F; F.zero = 0 := rfl
lemma kf_one' : letI := kField F; F.one = 1 := rfl
end fieldlemmas

section bridge
variable {K : Type u} {F : FieldData K}

abbrev W (C : KLinMonoidalCat.{u, v} F) : Type v := C.Obj

instance catW (C : KLinMonoidalCat.{u, v} F) : Category.{v} (W C) where
  Hom X Y := C.Hom X Y
  id X := C.id X
  comp f g := C.comp g f
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  assoc f g h := C.comp_assoc h g f

def isoW (C : KLinMonoidalCat.{u, v} F) {X Y : C.Obj} (f : C.Hom X Y) (g : C.Hom Y X)
    (h1 : C.comp g f = C.id X) (h2 : C.comp f g = C.id Y) : @Iso (W C) _ X Y :=
  ⟨f, g, h1, h2⟩

instance structW (C : KLinMonoidalCat.{u, v} F) : MonoidalCategoryStruct (W C) where
  tensorObj X Y := C.tensorObj X Y
  whiskerLeft X _ _ f := C.tensorHom (C.id X) f
  whiskerRight f Y := C.tensorHom f (C.id Y)
  tensorHom f g := C.tensorHom f g
  tensorUnit := C.one
  associator X Y Z := isoW C (C.assoc X Y Z) (C.assocInv X Y Z) (C.assoc_inv_l X Y Z)
    (C.assoc_inv_r X Y Z)
  leftUnitor X := isoW C (C.lunit X) (C.lunitInv X) (C.lunit_inv_l X) (C.lunit_inv_r X)
  rightUnitor X := isoW C (C.runit X) (C.runitInv X) (C.runit_inv_l X) (C.runit_inv_r X)

instance monW (C : KLinMonoidalCat.{u, v} F) : MonoidalCategory (W C) :=
  MonoidalCategory.ofTensorHom (fun X Y => C.tensor_id X Y) (fun _ _ _ _ => rfl)
    (fun _ _ => rfl)
    (fun f₁ f₂ g₁ g₂ => (C.tensor_comp g₁ f₁ g₂ f₂).symm)
    (fun f₁ f₂ f₃ => C.assoc_nat f₁ f₂ f₃)
    (fun f => C.lunit_nat f) (fun f => C.runit_nat f)
    (fun W X Y Z => by have h := (C.pentagon W X Y Z).symm; rw [C.comp_assoc] at h; exact h) (fun X Y => C.triangle X Y)

variable (C : KLinMonoidalCat.{u, v} F)

lemma smul_comp' {X Y Z : W C} (a : K) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (C.smul a f : X ⟶ Y) ≫ g = C.smul a (f ≫ g) := C.comp_smul_right a g f
lemma comp_smul' {X Y Z : W C} (a : K) (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ (C.smul a g : Y ⟶ Z) = C.smul a (f ≫ g) := C.comp_smul_left a g f
lemma smul_whiskerRight' {X Y : W C} (a : K) (f : X ⟶ Y) (Z : W C) :
    (C.smul a f : X ⟶ Y) ▷ Z = C.smul a (f ▷ Z) := C.tensor_smul_left a f (C.id Z)
lemma whiskerLeft_smul' {X Y : W C} (a : K) (f : X ⟶ Y) (Z : W C) :
    Z ◁ (C.smul a f : X ⟶ Y) = C.smul a (Z ◁ f) := C.tensor_smul_right a (C.id Z) f
lemma smul_smul' {X Y : W C} (a b : K) (f : X ⟶ Y) :
    C.smul a (C.smul b f) = C.smul (F.mul a b) f := (C.mul_smul a b f).symm

lemma zero_smul' {X Y : C.Obj} (f : C.Hom X Y) : C.smul F.zero f = C.hzero X Y := by
  have h : C.smul F.zero f = C.hadd (C.smul F.zero f) (C.smul F.zero f) := by
    rw [← C.add_smul, F.zero_add]
  set z := C.smul F.zero f
  calc z = C.hadd (C.hadd (C.hneg z) z) z := by rw [C.hadd_left_neg, C.hzero_add]
    _ = C.hadd (C.hneg z) (C.hadd z z) := C.hadd_assoc _ _ _
    _ = C.hadd (C.hneg z) z := by rw [← h]
    _ = C.hzero X Y := C.hadd_left_neg z

lemma smul_hzero' {X Y : C.Obj} (a : K) : C.smul a (C.hzero X Y) = C.hzero X Y := by
  rw [← zero_smul' C (C.hzero X Y), ← C.mul_smul]
  have : F.mul a F.zero = F.zero := by
    letI := kField F
    rw [kf_mul, kf_zero, mul_zero]
  rw [this]

lemma smul_cancel {X Y : C.Obj} {f : C.Hom X Y} (hf : f ≠ C.hzero X Y) {a b : K}
    (h : C.smul a f = C.smul b f) : a = b := by
  letI := kField F
  by_contra hab
  have hd : a + -b ≠ 0 := by
    intro h'; apply hab; linear_combination h'
  have h1 : C.smul (a + -b) f = C.hzero X Y := by
    rw [show a + -b = F.add a (F.neg b) from rfl, C.add_smul, h, ← C.add_smul,
      show F.add b (F.neg b) = F.zero from add_neg_cancel b, zero_smul']
  apply hf
  calc f = C.smul F.one f := (C.one_smul f).symm
    _ = C.smul ((a + -b)⁻¹ * (a + -b)) f := by rw [inv_mul_cancel₀ hd]; rfl
    _ = C.hzero X Y := by rw [← kf_mul, C.mul_smul, h1, smul_hzero']

lemma comp_hzero {A B D : W C} (f : A ⟶ B) : f ≫ (C.hzero B D : B ⟶ D) = C.hzero A D := by
  rw [← zero_smul' C (C.hzero B D), comp_smul', zero_smul']
lemma hzero_comp {A B D : W C} (f : B ⟶ D) : (C.hzero A B : A ⟶ B) ≫ f = C.hzero A D := by
  rw [← zero_smul' C (C.hzero A B), smul_comp', zero_smul']
lemma hzero_whiskerRight {A B : W C} (Z : W C) : (C.hzero A B : A ⟶ B) ▷ Z = C.hzero _ _ := by
  rw [← zero_smul' C (C.hzero A B), smul_whiskerRight', zero_smul']
lemma whiskerLeft_hzero {A B : W C} (Z : W C) : Z ◁ (C.hzero A B : A ⟶ B) = C.hzero _ _ := by
  rw [← zero_smul' C (C.hzero A B), whiskerLeft_smul', zero_smul']

end bridge

section pairing
variable {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)

def EV {X Y : W C} (P : ExactPairing X Y) : Y ⊗ X ⟶ 𝟙_ (W C) := P.evaluation'
def CO {X Y : W C} (P : ExactPairing X Y) : 𝟙_ (W C) ⟶ X ⊗ Y := P.coevaluation'

lemma CO_EV {X Y : W C} (P : ExactPairing X Y) :
    Y ◁ CO C P ≫ (α_ _ _ _).inv ≫ EV C P ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv :=
  P.coevaluation_evaluation'
lemma EV_CO {X Y : W C} (P : ExactPairing X Y) :
    CO C P ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ EV C P = (λ_ X).hom ≫ (ρ_ X).inv :=
  P.evaluation_coevaluation'
lemma CO_EV' {X Y : W C} (P : ExactPairing X Y) :
    (ρ_ Y).inv ≫ Y ◁ CO C P ≫ (α_ _ _ _).inv ≫ EV C P ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by
  rw [show Y ◁ CO C P ≫ (α_ _ _ _).inv ≫ EV C P ▷ Y ≫ (λ_ Y).hom =
    (Y ◁ CO C P ≫ (α_ _ _ _).inv ≫ EV C P ▷ Y) ≫ (λ_ Y).hom by simp only [Category.assoc],
    CO_EV]
  simp
lemma EV_CO' {X Y : W C} (P : ExactPairing X Y) :
    (λ_ X).inv ≫ CO C P ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ EV C P ≫ (ρ_ X).hom = 𝟙 X := by
  rw [show CO C P ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ EV C P ≫ (ρ_ X).hom =
    (CO C P ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ EV C P) ≫ (ρ_ X).hom by simp only [Category.assoc],
    EV_CO]
  simp

lemma span_ev {X : W C} (P : ExactPairing X X) (hX : IsSimple C X)
    (f : X ⊗ X ⟶ 𝟙_ (W C)) : ∃ c, f = C.smul c (EV C P) := by
  let E := @tensorRightHomEquiv (W C) _ _ X X X (𝟙_ (W C)) P
  have hE : ∀ g, E g = (ρ_ X).inv ≫ X ◁ CO C P ≫ (α_ _ _ _).inv ≫ g ▷ X := fun g => rfl
  obtain ⟨c, hc⟩ := hX.2 (E f ≫ (λ_ X).hom)
  refine ⟨c, E.injective ?_⟩
  have h1 : E f = C.smul c (λ_ X).inv := by
    calc E f = (E f ≫ (λ_ X).hom) ≫ (λ_ X).inv := by simp
    _ = _ := by rw [hc]; exact (smul_comp' C c (𝟙 X) _).trans (by rw [Category.id_comp])
  have h2 : E (C.smul c (EV C P)) = C.smul c (λ_ X).inv := by
    rw [hE, smul_whiskerRight', comp_smul', comp_smul', comp_smul', CO_EV]
    simp
  rw [h1, h2]

lemma span_coev {X : W C} (P : ExactPairing X X) (hX : IsSimple C X)
    (g : 𝟙_ (W C) ⟶ X ⊗ X) : ∃ c, g = C.smul c (CO C P) := by
  let E := @tensorLeftHomEquiv (W C) _ _ (𝟙_ (W C)) X X X P
  have hE : ∀ h, E h = (λ_ _).inv ≫ CO C P ▷ _ ≫ (α_ _ _ _).hom ≫ X ◁ h := fun h => rfl
  have hE' : ∀ h, E.symm h = X ◁ h ≫ (α_ _ _ _).inv ≫ EV C P ▷ _ ≫ (λ_ _).hom := fun h => rfl
  obtain ⟨c, hc⟩ := hX.2 ((ρ_ X).inv ≫ E.symm g)
  have hh : E.symm g = C.smul c (ρ_ X).hom := by
    calc E.symm g = (ρ_ X).hom ≫ ((ρ_ X).inv ≫ E.symm g) := by simp
      _ = _ := by rw [hc]; exact (comp_smul' C c _ (𝟙 X)).trans (by rw [Category.comp_id])
  have hco : E (ρ_ X).hom = CO C P := by
    have : E.symm (CO C P) = (ρ_ X).hom := by
      rw [hE', show X ◁ CO C P ≫ (α_ _ _ _).inv ≫ EV C P ▷ X ≫ (λ_ X).hom =
        (X ◁ CO C P ≫ (α_ _ _ _).inv ≫ EV C P ▷ X) ≫ (λ_ X).hom by simp only [Category.assoc],
        CO_EV]
      simp
    rw [← this, Equiv.apply_symm_apply]
  refine ⟨c, ?_⟩
  calc g = E (E.symm g) := (E.apply_symm_apply g).symm
    _ = E (C.smul c (ρ_ X).hom) := by rw [hh]
    _ = C.smul c (E (ρ_ X).hom) := by
      rw [hE, hE, whiskerLeft_smul', comp_smul', comp_smul', comp_smul']
    _ = _ := by rw [hco]

lemma pair_scalars {X : W C} (P Q : ExactPairing X X) (hX : IsSimple C X) :
    ∃ α β, EV C Q = C.smul α (EV C P) ∧ CO C Q = C.smul β (CO C P) ∧ F.mul α β = F.one := by
  obtain ⟨α, hα⟩ := span_ev C P hX (EV C Q)
  obtain ⟨β, hβ⟩ := span_coev C P hX (CO C Q)
  refine ⟨α, β, hα, hβ, ?_⟩
  have h := CO_EV C Q
  rw [hα, hβ] at h
  simp only [whiskerLeft_smul', smul_whiskerRight', smul_comp', comp_smul', smul_smul'] at h
  rw [CO_EV] at h
  have hne : ((ρ_ X).hom ≫ (λ_ X).inv : X ⊗ 𝟙_ (W C) ⟶ 𝟙_ (W C) ⊗ X) ≠ C.hzero _ _ := by
    intro h0
    apply hX.1
    have : (𝟙 X : X ⟶ X) = (ρ_ X).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom := by simp
    exact this.trans (by rw [h0, hzero_comp, comp_hzero])
  exact smul_cancel C hne (h.trans (C.one_smul _).symm)

lemma loop_indep {X : W C} (P Q : ExactPairing X X) (hX : IsSimple C X) :
    CO C Q ≫ EV C Q = CO C P ≫ EV C P := by
  obtain ⟨α, β, hα, hβ, hαβ⟩ := pair_scalars C P Q hX
  rw [hα, hβ, smul_comp', comp_smul', smul_smul', F.mul_comm, hαβ, C.one_smul]

abbrev toEP {X Y : W C} (d : LeftDual C X Y) : ExactPairing X Y where
  coevaluation' := d.coev
  evaluation' := d.ev
  coevaluation_evaluation' := by
    have h : ((((ρ_ Y).inv ≫ Y ◁ d.coev) ≫ (α_ Y X Y).inv) ≫ d.ev ▷ Y) ≫ (λ_ Y).hom = 𝟙 Y :=
      d.snake_left
    simp only [Category.assoc] at h
    calc _ = (ρ_ Y).hom ≫ (((ρ_ Y).inv ≫ Y ◁ d.coev ≫ (α_ Y X Y).inv ≫ d.ev ▷ Y ≫
          (λ_ Y).hom) ≫ (λ_ Y).inv) := by simp
      _ = _ := by rw [h]; simp
  evaluation_coevaluation' := by
    have h : ((((λ_ X).inv ≫ d.coev ▷ X) ≫ (α_ X Y X).hom) ≫ X ◁ d.ev) ≫ (ρ_ X).hom = 𝟙 X :=
      d.snake_right
    simp only [Category.assoc] at h
    calc _ = (λ_ X).hom ≫ (((λ_ X).inv ≫ d.coev ▷ X ≫ (α_ X Y X).hom ≫ X ◁ d.ev ≫
          (ρ_ X).hom) ≫ (ρ_ X).inv) := by simp
      _ = _ := by rw [h]; simp

lemma leftSnake_eq {X Y : W C} (ev : Y ⊗ X ⟶ 𝟙_ (W C)) (coev : 𝟙_ (W C) ⟶ X ⊗ Y) :
    leftSnake C ev coev = (ρ_ Y).inv ≫ Y ◁ coev ≫ (α_ Y X Y).inv ≫ ev ▷ Y ≫ (λ_ Y).hom := by
  show ((((ρ_ Y).inv ≫ Y ◁ coev) ≫ (α_ Y X Y).inv) ≫ ev ▷ Y) ≫ (λ_ Y).hom = _
  simp only [Category.assoc]

lemma rightSnake_eq {X Y : W C} (ev : Y ⊗ X ⟶ 𝟙_ (W C)) (coev : 𝟙_ (W C) ⟶ X ⊗ Y) :
    rightSnake C ev coev = (λ_ X).inv ≫ coev ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ev ≫ (ρ_ X).hom := by
  show ((((λ_ X).inv ≫ coev ▷ X) ≫ (α_ X Y X).hom) ≫ X ◁ ev) ≫ (ρ_ X).hom = _
  simp only [Category.assoc]

lemma snake_inv {X : W C} (P : ExactPairing X X) (hX : IsSimple C X) (a : K)
    (ha : CO C P ≫ EV C P = C.smul a (𝟙 (𝟙_ (W C)))) : IsSnakeInvariant C X a := by
  intro ev coev hev hcoev
  obtain ⟨c, hc⟩ := span_ev C P hX ev
  obtain ⟨d, hd⟩ := span_coev C P hX coev
  have hc0 : c ≠ F.zero := fun h => hev (by rw [hc, h, zero_smul']; rfl)
  have hd0 : d ≠ F.zero := fun h => hcoev (by rw [hd, h, zero_smul']; rfl)
  refine ⟨F.mul c d, ?_, ?_, ?_, ?_⟩
  · letI := kField F
    exact (mul_ne_zero hc0 hd0 : c * d ≠ 0)
  · rw [leftSnake_eq, hc, hd]
    simp only [whiskerLeft_smul', smul_whiskerRight', smul_comp', comp_smul', smul_smul']
    rw [CO_EV', F.mul_comm]; rfl
  · rw [rightSnake_eq, hc, hd]
    simp only [whiskerLeft_smul', smul_whiskerRight', smul_comp', comp_smul', smul_smul']
    rw [EV_CO']; rfl
  · show @CategoryStruct.comp (W C) _ _ _ _ coev ev = _
    rw [hc, hd, smul_comp', comp_smul', ha, smul_smul', smul_smul']
    congr 1
    letI := kField F
    simp only [kf_mul']; ring

lemma EV_ne {X : W C} (P : ExactPairing X X) (hX : IsSimple C X) :
    EV C P ≠ C.hzero _ _ := by
  intro h0; apply hX.1
  have := CO_EV' C P
  simp only [h0, hzero_whiskerRight, hzero_comp, comp_hzero] at this
  exact this.symm

lemma CO_ne {X : W C} (P : ExactPairing X X) (hX : IsSimple C X) :
    CO C P ≠ C.hzero _ _ := by
  intro h0; apply hX.1
  have := CO_EV' C P
  simp only [h0, whiskerLeft_hzero, hzero_comp, comp_hzero] at this
  exact this.symm

lemma snake_uniq {X : W C} (P : ExactPairing X X) (hX : IsSimple C X)
    (h1 : IsSimple C C.one) (a : K)
    (ha : CO C P ≫ EV C P = C.smul a (𝟙 (𝟙_ (W C)))) (a' : K) (h' : IsSnakeInvariant C X a') :
    a' = a := by
  obtain ⟨s, -, hsl, -, hloop⟩ := h' (EV C P) (CO C P) (EV_ne C P hX) (CO_ne C P hX)
  rw [leftSnake_eq, CO_EV'] at hsl
  have hs : F.one = s := smul_cancel C hX.1 ((C.one_smul _).trans hsl)
  have hl : C.smul (F.mul a' s) (C.id C.one) = C.smul a (C.id C.one) := hloop.symm.trans ha
  have hh := smul_cancel C h1.1 hl
  rw [← hs] at hh
  letI := kField F
  have h2 : a' * 1 = a := hh
  simpa using h2

lemma muger {X : W C} (P : ExactPairing X X) (hX : IsSimple C X) (a : K)
    (ha : CO C P ≫ EV C P = C.smul a (𝟙 (𝟙_ (W C)))) : IsMugerSqDim C X (F.mul a a) := by
  intro Y Z dL dR ψ
  let PL : ExactPairing X Y := toEP C dL
  let PR : ExactPairing Z X := toEP C dR
  let θ : X ≅ Z := (leftDualIso PR P).symm
  let ψ' : (Y : W C) ≅ Z := isoW C ψ.hom ψ.inv ψ.inv_hom ψ.hom_inv
  let μ : X ≅ Y := θ ≪≫ ψ'.symm
  let PA : ExactPairing X X := @exactPairingCongrRight _ _ _ X X Y PL μ
  let PB : ExactPairing X X := @exactPairingCongrLeft _ _ _ X Z X PR θ
  obtain ⟨αA, βA, hεA, hηA, hA⟩ := pair_scalars C P PA hX
  obtain ⟨αB, βB, hεB, hηB, hB⟩ := pair_scalars C P PB hX
  change ((CO C PL ≫ X ◁ ψ'.hom) ≫ EV C PR) ≫ ((CO C PR ≫ ψ'.inv ▷ X) ≫ EV C PL) = _
  have e1 : (CO C PL ≫ X ◁ ψ'.hom) ≫ EV C PR = CO C PA ≫ EV C PB := by
    show _ = (CO C PL ≫ X ◁ μ.inv) ≫ (X ◁ θ.hom ≫ EV C PR)
    simp [μ]
  have e2 : (CO C PR ≫ ψ'.inv ▷ X) ≫ EV C PL = CO C PB ≫ EV C PA := by
    show _ = (CO C PR ≫ θ.inv ▷ X) ≫ (μ.hom ▷ X ≫ EV C PL)
    simp [μ]
  rw [e1, e2, hεA, hηA, hεB, hηB]
  simp only [smul_comp', comp_smul', smul_smul', ha, Category.id_comp]
  congr 1
  letI := kField F
  have hA' : αA * βA = 1 := hA
  have hB' : αB * βB = 1 := hB
  show (αA * (βB * a)) * (αB * (βA * a)) = a * a
  linear_combination (a * a * αB * βB) * hA' + (a * a) * hB'

end pairing


section functor
variable {K : Type u} {F : FieldData K} {C D : KLinMonoidalCat.{u, v} F}
  (G : KLinMonoidalFunctor C D)

def GF : W C ⥤ W D where
  obj := G.mapObj
  map f := G.mapHom f
  map_id := G.map_id
  map_comp f g := G.map_comp g f

def muI (A B : W C) : ((GF G).obj A ⊗ (GF G).obj B : W D) ≅ (GF G).obj (A ⊗ B) :=
  isoW D (G.mu A B).hom (G.mu A B).inv (G.mu A B).inv_hom (G.mu A B).hom_inv

def epsI : (𝟙_ (W D)) ≅ (GF G).obj (𝟙_ (W C)) :=
  isoW D G.eps.hom G.eps.inv G.eps.inv_hom G.eps.hom_inv

lemma GL_tensor {A A' B B' : W C} (f : A ⟶ A') (g : B ⟶ B') :
    (GF G).map f ⊗ₘ (GF G).map g = (muI G A B).hom ≫ (GF G).map (f ⊗ₘ g) ≫ (muI G A' B').inv := by
  have h : (muI G A B).hom ≫ (GF G).map (f ⊗ₘ g) =
      ((GF G).map f ⊗ₘ (GF G).map g) ≫ (muI G A' B').hom := G.mu_nat f g
  rw [← Category.assoc, h]; simp

lemma GL1 {A B B' : W C} (g : B ⟶ B') :
    (GF G).obj A ◁ (GF G).map g = (muI G A B).hom ≫ (GF G).map (A ◁ g) ≫ (muI G A B').inv := by
  have := GL_tensor G (𝟙 A) g
  simpa using this

lemma GL2 {A A' B : W C} (f : A ⟶ A') :
    (GF G).map f ▷ (GF G).obj B = (muI G A B).hom ≫ (GF G).map (f ▷ B) ≫ (muI G A' B).inv := by
  have := GL_tensor G f (𝟙 B)
  simpa using this

lemma GL3 (A B Z : W C) :
    (α_ ((GF G).obj A) ((GF G).obj B) ((GF G).obj Z)).inv =
      (GF G).obj A ◁ (muI G B Z).hom ≫ (muI G A (B ⊗ Z)).hom ≫ (GF G).map (α_ A B Z).inv ≫
        (muI G (A ⊗ B) Z).inv ≫ (muI G A B).inv ▷ (GF G).obj Z := by
  have h : (((muI G A B).hom ▷ (GF G).obj Z) ≫ (muI G (A ⊗ B) Z).hom) ≫ (GF G).map (α_ A B Z).hom
      = ((α_ ((GF G).obj A) ((GF G).obj B) ((GF G).obj Z)).hom ≫
        ((GF G).obj A ◁ (muI G B Z).hom)) ≫ (muI G A (B ⊗ Z)).hom := G.mu_assoc A B Z
  apply Iso.inv_ext
  have h2 : (α_ ((GF G).obj A) ((GF G).obj B) ((GF G).obj Z)).hom =
      (((muI G A B).hom ▷ (GF G).obj Z) ≫ (muI G (A ⊗ B) Z).hom ≫ (GF G).map (α_ A B Z).hom) ≫
        (muI G A (B ⊗ Z)).inv ≫ (GF G).obj A ◁ (muI G B Z).inv := by
    simp only [Category.assoc] at h ⊢
    rw [reassoc_of% h]; simp
  rw [h2]
  simp [← Functor.map_comp_assoc]

lemma GL4 (A : W C) :
    (ρ_ ((GF G).obj A)).inv = (GF G).map (ρ_ A).inv ≫ (muI G A (𝟙_ (W C))).inv ≫
      (GF G).obj A ◁ (epsI G).inv := by
  have h : (((GF G).obj A ◁ (epsI G).hom) ≫ (muI G A (𝟙_ (W C))).hom) ≫ (GF G).map (ρ_ A).hom
      = (ρ_ ((GF G).obj A)).hom := G.mu_runit A
  simp only [Category.assoc] at h
  apply Iso.inv_ext
  rw [← h]
  simp [← Functor.map_comp_assoc]

lemma GL5 (A : W C) :
    (λ_ ((GF G).obj A)).hom = (epsI G).hom ▷ (GF G).obj A ≫ (muI G (𝟙_ (W C)) A).hom ≫
      (GF G).map (λ_ A).hom := by
  have h : (((epsI G).hom ▷ (GF G).obj A) ≫ (muI G (𝟙_ (W C)) A).hom) ≫ (GF G).map (λ_ A).hom
      = (λ_ ((GF G).obj A)).hom := G.mu_lunit A
  simp only [Category.assoc] at h
  exact h.symm

lemma GL4' (A : W C) :
    (λ_ ((GF G).obj A)).inv = (GF G).map (λ_ A).inv ≫ (muI G (𝟙_ (W C)) A).inv ≫
      (epsI G).inv ▷ (GF G).obj A := by
  apply Iso.inv_ext
  rw [GL5]
  simp [← Functor.map_comp_assoc]

lemma GL5' (A : W C) :
    (ρ_ ((GF G).obj A)).hom = (GF G).obj A ◁ (epsI G).hom ≫ (muI G A (𝟙_ (W C))).hom ≫
      (GF G).map (ρ_ A).hom := by
  have h : (((GF G).obj A ◁ (epsI G).hom) ≫ (muI G A (𝟙_ (W C))).hom) ≫ (GF G).map (ρ_ A).hom
      = (ρ_ ((GF G).obj A)).hom := G.mu_runit A
  simp only [Category.assoc] at h
  exact h.symm

lemma GL3' (A B Z : W C) :
    (α_ ((GF G).obj A) ((GF G).obj B) ((GF G).obj Z)).hom =
      (muI G A B).hom ▷ (GF G).obj Z ≫ (muI G (A ⊗ B) Z).hom ≫ (GF G).map (α_ A B Z).hom ≫
        (muI G A (B ⊗ Z)).inv ≫ (GF G).obj A ◁ (muI G B Z).inv := by
  rw [← cancel_mono (α_ ((GF G).obj A) ((GF G).obj B) ((GF G).obj Z)).inv, Iso.hom_inv_id, GL3]
  simp [← Functor.map_comp_assoc]

abbrev mapEP {X : W C} (P : ExactPairing X X) : ExactPairing ((GF G).obj X) ((GF G).obj X) where
  evaluation' := (muI G X X).hom ≫ (GF G).map (EV C P) ≫ (epsI G).inv
  coevaluation' := (epsI G).hom ≫ (GF G).map (CO C P) ≫ (muI G X X).inv
  coevaluation_evaluation' := by
    have key := congrArg (GF G).map (CO_EV C P)
    simp only [Functor.map_comp] at key
    rw [GL3, GL5', GL4']
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [GL1, GL2]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
      Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv_assoc]
    rw [reassoc_of% key]
  evaluation_coevaluation' := by
    have key := congrArg (GF G).map (EV_CO C P)
    simp only [Functor.map_comp] at key
    rw [GL3', GL5, GL4]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [GL1, GL2]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
      Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv_assoc]
    rw [reassoc_of% key]

end functor

lemma mapEP_loop {K : Type u} {F : FieldData K} {C D : KLinMonoidalCat.{u, v} F}
    (G : KLinMonoidalFunctor C D) {X : W C} (P : ExactPairing X X) (a : K)
    (ha : CO C P ≫ EV C P = C.smul a (𝟙 (𝟙_ (W C)))) :
    CO D (mapEP G P) ≫ EV D (mapEP G P) = D.smul a (𝟙 (𝟙_ (W D))) := by
  show ((epsI G).hom ≫ (GF G).map (CO C P) ≫ (muI G X X).inv) ≫
    ((muI G X X).hom ≫ (GF G).map (EV C P) ≫ (epsI G).inv) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, ha,
    show (GF G).map (C.smul a (𝟙 (𝟙_ (W C)))) = D.smul a ((GF G).map (𝟙 _)) from G.map_smul a _,
    show (GF G).map (𝟙 (𝟙_ (W C))) = 𝟙 _ from G.map_id _, smul_comp', comp_smul']
  simp

theorem part1 : ∀ {K : Type u} (F : FieldData K) (C : KLinMonoidalCat.{u, v} F) (X : C.Obj),
      IsSimple C C.one → IsSimple C X → Nonempty (LeftDual C X X) →
      ∃ a : K,
        IsSnakeInvariant C X a ∧
        (∀ a' : K, IsSnakeInvariant C X a' → a' = a) ∧
        IsMugerSqDim C X (F.mul a a) ∧
        (∀ (D : KLinMonoidalCat.{u, v} F) (G : KLinMonoidalFunctor C D),
          IsSimple D D.one → IsSimple D (G.mapObj X) →
          IsSnakeInvariant D (G.mapObj X) a) := by
  intro K F C X h1 hX hd
  obtain ⟨d⟩ := hd
  let P : ExactPairing (X : W C) X := toEP C d
  obtain ⟨a, ha⟩ := h1.2 (CO C P ≫ EV C P)
  refine ⟨a, snake_inv C P hX a ha, fun a' h' => snake_uniq C P hX h1 a ha a' h',
    muger C P hX a ha, ?_⟩
  intro D G _ hDX
  exact snake_inv D (mapEP G P) hDX a (mapEP_loop G P a ha)


lemma loop_congr {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)
    {X Y : W C} (Q : ExactPairing Y Y) (φ : X ≅ Y) :
    CO C (@exactPairingCongr _ _ _ X Y X Y Q φ φ) ≫ EV C (@exactPairingCongr _ _ _ X Y X Y Q φ φ)
      = CO C Q ≫ EV C Q := by
  show ((CO C Q ≫ Y ◁ φ.inv) ≫ φ.inv ▷ X) ≫ (X ◁ φ.hom ≫ (φ.hom ▷ Y ≫ EV C Q)) = _
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]
  simp

lemma part2core {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F) {X Y Z : C.Obj}
    (d₁ : LeftDual C X Y) (d₂ : LeftDual C Y Z) (φ₀ : Iso C X Y) (j : Iso C X Z)
    (h1 : IsSimple C C.one) (hX : IsSimple C X) :
    ∃ a ν : K, ν ≠ F.zero ∧ IsSnakeInvariant C X a ∧ IsFS2 C d₁ d₂ j ν ∧
      IsLeftPivDim C d₁ d₂ j (F.mul ν a) ∧ IsRightPivDim C d₁ d₂ j (F.mul (F.inv ν) a) := by
  let P1 : ExactPairing (X : W C) Y := toEP C d₁
  let P2 : ExactPairing (Y : W C) Z := toEP C d₂
  let φ : (X : W C) ≅ Y := isoW C φ₀.hom φ₀.inv φ₀.inv_hom φ₀.hom_inv
  let J : (X : W C) ≅ Z := isoW C j.hom j.inv j.inv_hom j.hom_inv
  let P : ExactPairing (X : W C) X := @exactPairingCongrRight _ _ _ X X Y P1 φ
  obtain ⟨a, ha⟩ := h1.2 (CO C P ≫ EV C P)
  let hX' : HasRightDual (X : W C) := @HasRightDual.mk _ _ _ X Y P1
  let hY' : HasRightDual (Y : W C) := @HasRightDual.mk _ _ _ Y Z P2
  let mate : ∀ {A B : W C} [HasRightDual A] [HasRightDual B] (f : A ⟶ B), _ :=
    fun {A B} [HasRightDual A] [HasRightDual B] f => @rightAdjointMate _ _ _ A B _ _ f
  let ψ : (Z : W C) ⟶ Y := @rightAdjointMate _ _ _ X Y hX' hY' φ.hom
  let ψi : (Y : W C) ⟶ Z := @rightAdjointMate _ _ _ Y X hY' hX' φ.inv
  have hψ1 : ψ ≫ ψi = 𝟙 _ := by
    have := @comp_rightAdjointMate _ _ _ Y X Y hY' hX' hY' φ.inv φ.hom
    rw [Iso.inv_hom_id, @rightAdjointMate_id _ _ _ Y hY'] at this
    exact this.symm
  have hψ2 : ψi ≫ ψ = 𝟙 _ := by
    have := @comp_rightAdjointMate _ _ _ X Y X hX' hY' hX' φ.hom φ.inv
    rw [Iso.hom_inv_id, @rightAdjointMate_id _ _ _ X hX'] at this
    exact this.symm
  have hdual : ∀ f : (X : W C) ⟶ Y, dualHom C d₁ d₂ f = @rightAdjointMate _ _ _ X Y hX' hY' f := by
    intro f
    show ((((ρ_ (Z : W C)).inv ≫ (Z : W C) ◁ (CO C P1 ≫ f ▷ (Y : W C))) ≫ _) ≫ _) ≫ _ = _
    simp only [whiskerLeft_comp, Category.assoc]
    rfl
  have hmate_smul : ∀ (c : K) (f : (X : W C) ⟶ Y),
      @rightAdjointMate _ _ _ X Y hX' hY' (C.smul c f) =
        C.smul c (@rightAdjointMate _ _ _ X Y hX' hY' f) := by
    intro c f
    simp only [rightAdjointMate, smul_whiskerRight', whiskerLeft_smul', smul_comp', comp_smul']
  obtain ⟨ν, hν⟩ := hX.2 (J.hom ≫ ψ ≫ φ.inv)
  have hν0 : ν ≠ F.zero := by
    intro h0
    apply hX.1
    have e : (𝟙 (X : W C)) = (J.hom ≫ ψ ≫ φ.inv) ≫ φ.hom ≫ ψi ≫ J.inv := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% hψ1]; simp
    exact e.trans (by rw [show (J.hom ≫ ψ ≫ φ.inv : (X : W C) ⟶ X) = C.hzero X X from
      hν.trans (by rw [h0, zero_smul']), hzero_comp])
  refine ⟨a, ν, hν0, snake_inv C P hX a ha, ?_, ?_, ?_⟩
  · intro φ'
    obtain ⟨c, hc⟩ := hX.2 (φ'.hom ≫ φ.inv)
    obtain ⟨c', hc'⟩ := hX.2 (φ.hom ≫ φ'.inv)
    have e1 : (φ'.hom : (X : W C) ⟶ Y) = C.smul c φ.hom := by
      calc (φ'.hom : (X : W C) ⟶ Y) = (φ'.hom ≫ φ.inv) ≫ φ.hom := by simp
        _ = _ := by rw [hc]; exact (smul_comp' C c _ _).trans (congrArg (C.smul c) (Category.id_comp _))
    have e2 : (φ'.inv : (Y : W C) ⟶ X) = C.smul c' φ.inv := by
      calc (φ'.inv : (Y : W C) ⟶ X) = φ.inv ≫ (φ.hom ≫ φ'.inv) := by simp
        _ = _ := by rw [hc']; exact (comp_smul' C c' _ _).trans (congrArg (C.smul c') (Category.comp_id _))
    have hcc : F.mul c c' = F.one := by
      have h3 : C.comp φ'.inv φ'.hom = C.id X := φ'.inv_hom
      change @CategoryStruct.comp (W C) _ X Y X φ'.hom φ'.inv = 𝟙 _ at h3
      rw [e1, e2, smul_comp', comp_smul', smul_smul', Iso.hom_inv_id] at h3
      exact smul_cancel C hX.1 (h3.trans (C.one_smul _).symm)
    show (J.hom ≫ dualHom C d₁ d₂ φ'.hom) ≫ φ'.inv = _
    rw [hdual, e1, e2, hmate_smul]
    simp only [comp_smul', smul_comp', smul_smul']
    rw [F.mul_comm, hcc, C.one_smul]
    simp only [Category.assoc]
    exact hν
  · let ψI : (Y : W C) ≅ Z := ⟨ψi, ψ, hψ2, hψ1⟩
    let Q : ExactPairing (Y : W C) Y := @exactPairingCongrRight _ _ _ Y Y Z P2 ψI
    let Q' : ExactPairing (X : W C) X := @exactPairingCongr _ _ _ X Y X Y Q φ φ
    have hloop : CO C Q ≫ EV C Q = C.smul a (C.id C.one) := by
      rw [← loop_congr C Q φ, loop_indep C P Q' hX, ha]
    have hJ : J.hom = C.smul ν (φ.hom ≫ ψi) := by
      calc J.hom = (J.hom ≫ ψ ≫ φ.inv) ≫ φ.hom ≫ ψi := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc]; rw [hψ1, Category.comp_id]
        _ = _ := by rw [hν, smul_comp']; exact congrArg (C.smul ν) (Category.id_comp _)
    have hcoev : CO C P1 ≫ φ.hom ▷ (Y : W C) = CO C P2 ≫ (Y : W C) ◁ ψ :=
      (@coevaluation_comp_rightAdjointMate _ _ _ X Y hX' hY' φ.hom).symm
    change (CO C P1 ≫ J.hom ▷ (Y : W C)) ≫ EV C P2 = _
    calc (CO C P1 ≫ J.hom ▷ (Y : W C)) ≫ EV C P2
        = C.smul ν ((CO C P1 ≫ φ.hom ▷ (Y : W C)) ≫ ψi ▷ (Y : W C) ≫ EV C P2) := by
          rw [hJ, smul_whiskerRight', comp_smul', smul_comp', comp_whiskerRight]
          simp only [Category.assoc]
      _ = C.smul ν (CO C Q ≫ EV C Q) := by
          rw [hcoev]
          show _ = C.smul ν ((CO C P2 ≫ _ ◁ ψ) ≫ (ψi ▷ _ ≫ EV C P2))
          simp only [Category.assoc]
      _ = _ := by rw [hloop, smul_smul']
  · let ψI : (Y : W C) ≅ Z := ⟨ψi, ψ, hψ2, hψ1⟩
    let Q : ExactPairing (Y : W C) Y := @exactPairingCongrRight _ _ _ Y Y Z P2 ψI
    let Q' : ExactPairing (X : W C) X := @exactPairingCongr _ _ _ X Y X Y Q φ φ
    have hloop : CO C Q ≫ EV C Q = C.smul a (C.id C.one) := by
      rw [← loop_congr C Q φ, loop_indep C P Q' hX, ha]
    have h4 : ψ ≫ φ.inv = C.smul ν J.inv := by
      calc ψ ≫ φ.inv = J.inv ≫ (J.hom ≫ ψ ≫ φ.inv) := by simp
        _ = _ := by rw [hν, comp_smul']; exact congrArg (C.smul ν) (Category.comp_id _)
    have hinv : F.mul (F.inv ν) ν = F.one := by
      letI := kField F
      exact (inv_mul_cancel₀ hν0 : ν⁻¹ * ν = 1)
    have hJi : J.inv = C.smul (F.inv ν) (ψ ≫ φ.inv) := by
      rw [h4, smul_smul', hinv, C.one_smul]
    have hev : ψ ▷ (X : W C) ≫ EV C P1 = (Z : W C) ◁ φ.hom ≫ EV C P2 :=
      @rightAdjointMate_comp_evaluation _ _ _ X Y hX' hY' φ.hom
    have hk : (Y : W C) ◁ φ.inv ≫ EV C P1 = ψi ▷ (Y : W C) ≫ EV C P2 := by
      calc (Y : W C) ◁ φ.inv ≫ EV C P1
          = (Y : W C) ◁ φ.inv ≫ (ψi ≫ ψ) ▷ (X : W C) ≫ EV C P1 := by rw [hψ2]; simp
        _ = (Y : W C) ◁ φ.inv ≫ ψi ▷ (X : W C) ≫ ψ ▷ (X : W C) ≫ EV C P1 := by
            rw [comp_whiskerRight]; simp only [Category.assoc]
        _ = (Y : W C) ◁ φ.inv ≫ ψi ▷ (X : W C) ≫ (Z : W C) ◁ φ.hom ≫ EV C P2 := by rw [hev]
        _ = ψi ▷ (Y : W C) ≫ (Z : W C) ◁ φ.inv ≫ (Z : W C) ◁ φ.hom ≫ EV C P2 := by
            rw [whisker_exchange_assoc]
        _ = _ := by simp
    change (CO C P2 ≫ (Y : W C) ◁ J.inv) ≫ EV C P1 = _
    calc (CO C P2 ≫ (Y : W C) ◁ J.inv) ≫ EV C P1
        = C.smul (F.inv ν) (CO C P2 ≫ (Y : W C) ◁ ψ ≫ ((Y : W C) ◁ φ.inv ≫ EV C P1)) := by
          rw [hJi, whiskerLeft_smul', comp_smul', smul_comp', whiskerLeft_comp]
          simp only [Category.assoc]
      _ = C.smul (F.inv ν) (CO C Q ≫ EV C Q) := by
          rw [hk]
          show _ = C.smul (F.inv ν) ((CO C P2 ≫ _ ◁ ψ) ≫ (ψi ▷ _ ≫ EV C P2))
          simp only [Category.assoc]
      _ = _ := by rw [hloop, smul_smul']


section ordered
variable {K : Type u} (F : OrderedFieldData K)

lemma o_neg_of_pos {x : K} (h : F.lt F.zero x) : F.lt (F.neg x) F.zero := by
  have := F.add_lt_add_left F.zero x (F.neg x)
  rw [F.add_comm (F.neg x) F.zero, F.zero_add, F.add_left_neg] at this
  exact this h

lemma o_pos_of_neg {x : K} (h : F.lt x F.zero) : F.lt F.zero (F.neg x) := by
  have := F.add_lt_add_left x F.zero (F.neg x)
  rw [F.add_comm (F.neg x) F.zero, F.zero_add, F.add_left_neg] at this
  exact this h

lemma o_neg_of_neg_pos {x : K} (h : F.lt F.zero (F.neg x)) : F.lt x F.zero := by
  have := F.add_lt_add_left F.zero (F.neg x) x
  rw [F.add_comm x F.zero, F.zero_add, F.add_comm x (F.neg x), F.add_left_neg] at this
  exact this h

lemma o_zero_lt_one : F.lt F.zero F.one := by
  rcases F.lt_trichotomy F.zero F.one with h | h | h
  · exact h
  · exact absurd h F.zero_ne_one
  · have h2 := F.mul_pos (o_pos_of_neg F h) (o_pos_of_neg F h)
    have e : F.mul (F.neg F.one) (F.neg F.one) = F.one := by
      letI := kField F.toFieldData
      show (-1 : K) * -1 = 1; ring
    rw [e] at h2
    exact absurd (F.lt_trans h h2) (F.lt_irrefl _)

lemma o_sq_one {ν : K} (h : F.mul ν ν = F.one) : ν = F.one ∨ ν = F.neg F.one := by
  letI := kField F.toFieldData
  have h' : ν * ν = 1 := h
  have : (ν - 1) * (ν + 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.1 this with h1 | h1
  · left; show ν = 1; linear_combination h1
  · right; show ν = -1; linear_combination h1

end ordered

theorem part2 : ∀ {K : Type u} (F : OrderedFieldData K)
      (C : KLinMonoidalCat.{u, v} F.toFieldData) {X Y Z : C.Obj}
      (d₁ : LeftDual C X Y) (d₂ : LeftDual C Y Z)
      (φ₀ : Iso C X Y) (j : Iso C X Z),
      IsSimple C C.one → IsSimple C X →
      ∃ a ν dL dR : K,
        ν ≠ F.zero ∧
        IsSnakeInvariant C X a ∧
        IsFS2 C d₁ d₂ j ν ∧
        IsLeftPivDim C d₁ d₂ j dL ∧
        IsRightPivDim C d₁ d₂ j dR ∧
        dL = F.mul ν a ∧
        dR = F.mul (F.inv ν) a ∧
        F.mul dL dR = F.mul a a ∧
        (a ≠ F.zero → (dL = dR ↔ F.mul ν ν = F.one)) ∧
        (F.lt F.zero dL → F.mul ν ν = F.one → IsSignOf F ν a) ∧
        (∀ s : K, IsSignOf F s a → F.mul ν ν = F.one →
          IsSignOf F (F.mul ν s) dL) := by
  intro K F C X Y Z d₁ d₂ φ₀ j h1 hX
  obtain ⟨a, ν, hν0, hs, hfs, hL, hR⟩ := part2core C d₁ d₂ φ₀ j h1 hX
  refine ⟨a, ν, _, _, hν0, hs, hfs, hL, hR, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · letI := kField F.toFieldData
    have hν0' : ν ≠ 0 := hν0
    show ν * a * (ν⁻¹ * a) = a * a
    field_simp
  · intro ha
    letI := kField F.toFieldData
    have ha' : a ≠ 0 := ha
    have hν0' : ν ≠ 0 := hν0
    show ν * a = ν⁻¹ * a ↔ ν * ν = 1
    constructor
    · intro h
      have h2 : ν = ν⁻¹ := mul_right_cancel₀ ha' h
      calc ν * ν = ν * ν⁻¹ := by rw [← h2]
        _ = 1 := mul_inv_cancel₀ hν0'
    · intro h
      rw [← eq_inv_of_mul_eq_one_left h]
  · intro hpos hsq
    rcases o_sq_one F hsq with h | h
    · left
      refine ⟨h, ?_⟩
      have e : F.mul ν a = a := by rw [h, F.one_mul]
      rwa [e] at hpos
    · right
      refine ⟨h, ?_⟩
      have e : F.mul ν a = F.neg a := by
        letI := kField F.toFieldData
        have h' : ν = -1 := h
        show ν * a = -a; rw [h']; ring
      rw [e] at hpos
      exact o_neg_of_neg_pos F hpos
  · intro s hsg hsq
    rcases o_sq_one F hsq with h | h
    · have e1 : F.mul ν s = s := by rw [h, F.one_mul]
      have e2 : F.mul ν a = a := by rw [h, F.one_mul]
      rw [e1, e2]; exact hsg
    · have e1 : F.mul ν s = F.neg s := by
        letI := kField F.toFieldData
        have h' : ν = -1 := h
        show ν * s = -s; rw [h']; ring
      have e2 : F.mul ν a = F.neg a := by
        letI := kField F.toFieldData
        have h' : ν = -1 := h
        show ν * a = -a; rw [h']; ring
      rw [e1, e2]
      rcases hsg with ⟨hs1, hpos⟩ | ⟨hs1, hneg⟩
      · right
        exact ⟨by rw [hs1], o_neg_of_pos F hpos⟩
      · left
        refine ⟨?_, o_pos_of_neg F hneg⟩
        rw [hs1]
        letI := kField F.toFieldData
        show -(-1 : K) = 1; ring


lemma concrete_pack {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F) {X : C.Obj}
    (d : LeftDual C X X) (h1 : IsSimple C C.one) (hX : IsSimple C X) (a : K)
    (ha : C.comp d.ev d.coev = C.smul a (C.id C.one)) (j : Iso C X X) (ν : K)
    (hj : j.hom = C.smul ν (C.id X)) :
    IsSnakeInvariant C X a ∧ IsMugerSqDim C X (F.mul a a) ∧ IsFS2 C d d j ν ∧
      IsLeftPivDim C d d j (F.mul ν a) ∧ IsRightPivDim C d d j (F.mul (F.inv ν) a) := by
  let P : ExactPairing (X : W C) X := toEP C d
  have ha' : CO C P ≫ EV C P = C.smul a (𝟙 (𝟙_ (W C))) := ha
  let I : Iso C X X := ⟨C.id X, C.id X, C.id_comp _, C.id_comp _⟩
  obtain ⟨a', ν', _, hs', hfs', hL', hR'⟩ := part2core C d d I j h1 hX
  have haa : a' = a := snake_uniq C P hX h1 a ha' a' hs'
  have hdid : dualHom C d d (C.id X) = C.id X := by
    simp only [dualHom, C.tensor_id, C.id_comp]
    exact d.snake_left
  have hνν : ν' = ν := by
    have h := hfs' I
    simp only [I, hdid, C.id_comp, C.comp_id, hj] at h
    exact smul_cancel C hX.1 h.symm
  subst haa hνν
  exact ⟨hs', muger C P hX a' ha', hfs', hL', hR'⟩

open Matrix
open scoped Kronecker

inductive Code : Type | one | v | t (a b : Code)
abbrev Bs : Code → Type
  | .one => Unit
  | .v => Bool
  | .t a b => Bs a × Bs b
instance instFT : ∀ c : Code, Fintype (Bs c)
  | .one => (inferInstance : Fintype Unit)
  | .v => (inferInstance : Fintype Bool)
  | .t a b => @instFintypeProd (Bs a) (Bs b) (instFT a) (instFT b)
instance instDE : ∀ c : Code, DecidableEq (Bs c)
  | .one => (inferInstance : DecidableEq Unit)
  | .v => (inferInstance : DecidableEq Bool)
  | .t a b => @instDecidableEqProd (Bs a) (Bs b) (instDE a) (instDE b)

section mat
variable {K : Type u} [Field K]

def rep (x : Matrix Bool Bool K) : (c : Code) → Matrix (Bs c) (Bs c) K
  | .one => 1
  | .v => x
  | .t a b => rep x a ⊗ₖ rep x b

def Pm {α β : Type} [Fintype α] [DecidableEq β] (e : α ≃ β) : Matrix β α K :=
  fun i j => if i = e j then 1 else 0

lemma Pm_mul_apply {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (M : Matrix α γ K) (i : β) (k : γ) : ((Pm e : Matrix β α K) * M) i k = M (e.symm i) k := by
  simp only [Pm, Matrix.mul_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; apply hb; rw [h]; simp
  · simp

lemma mul_Pm_apply {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (M : Matrix γ β K) (i : γ) (k : α) : (M * (Pm e : Matrix β α K)) i k = M i (e k) := by
  simp only [Pm, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (e k)]
  · simp
  · intro b _ hb; rw [if_neg hb]
  · simp

lemma Pm_mul_Pm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (f : α ≃ β) (e : β ≃ γ) :
    (Pm e : Matrix γ β K) * (Pm f : Matrix β α K) = Pm (f.trans e) := by
  ext i k
  rw [Pm_mul_apply]
  simp only [Pm, Equiv.trans_apply, Equiv.symm_apply_eq]
  split_ifs <;> simp_all

lemma Pm_refl {α : Type} [Fintype α] [DecidableEq α] : (Pm (Equiv.refl α) : Matrix α α K) = 1 := by
  ext i j; simp only [Pm, Equiv.refl_apply, Matrix.one_apply]; split_ifs <;> simp_all

lemma Pm_kron {α β γ δ : Type} [Fintype α] [DecidableEq β] [Fintype γ] [DecidableEq δ]
    (e : α ≃ β) (f : γ ≃ δ) :
    (Pm e : Matrix β α K) ⊗ₖ (Pm f : Matrix δ γ K) = Pm (e.prodCongr f) := by
  ext ⟨i, i'⟩ ⟨k, k'⟩
  simp only [Pm, kronecker_apply, Equiv.prodCongr_apply, Prod.map, Prod.mk.injEq, ite_mul,
    one_mul, zero_mul]
  by_cases h1 : i = e k <;> by_cases h2 : i' = f k' <;> simp [h1, h2]

lemma nat_assoc {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype α']
    [Fintype β'] [Fintype γ'] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq α']
    [DecidableEq β'] [DecidableEq γ']
    (A : Matrix α' α K) (B : Matrix β' β K) (C : Matrix γ' γ K) :
    (Pm (Equiv.prodAssoc α' β' γ') : Matrix (α' × (β' × γ')) ((α' × β') × γ') K) *
      ((A ⊗ₖ B) ⊗ₖ C) = (A ⊗ₖ (B ⊗ₖ C)) *
        (Pm (Equiv.prodAssoc α β γ) : Matrix (α × (β × γ)) ((α × β) × γ) K) := by
  ext ⟨i, j, k⟩ ⟨⟨a, b⟩, c⟩
  rw [Pm_mul_apply, mul_Pm_apply]
  simp [kronecker_apply, mul_assoc]

lemma nat_assoc' {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype α']
    [Fintype β'] [Fintype γ'] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq α']
    [DecidableEq β'] [DecidableEq γ']
    (A : Matrix α' α K) (B : Matrix β' β K) (C : Matrix γ' γ K) :
    (Pm (Equiv.prodAssoc α' β' γ').symm : Matrix ((α' × β') × γ') (α' × (β' × γ')) K) *
      (A ⊗ₖ (B ⊗ₖ C)) = ((A ⊗ₖ B) ⊗ₖ C) *
        (Pm (Equiv.prodAssoc α β γ).symm : Matrix ((α × β) × γ) (α × (β × γ)) K) := by
  ext ⟨⟨i, j⟩, k⟩ ⟨a, b, c⟩
  rw [Pm_mul_apply, mul_Pm_apply]
  simp [kronecker_apply, mul_assoc]

lemma nat_lunit {α α' : Type} [Fintype α] [Fintype α'] [DecidableEq α] [DecidableEq α']
    (A : Matrix α' α K) :
    (Pm (Equiv.punitProd α') : Matrix α' (Unit × α') K) * ((1 : Matrix Unit Unit K) ⊗ₖ A) =
      A * (Pm (Equiv.punitProd α) : Matrix α (Unit × α) K) := by
  ext i ⟨u, a⟩
  rw [Pm_mul_apply, mul_Pm_apply]
  simp [kronecker_apply]

lemma nat_lunit' {α α' : Type} [Fintype α] [Fintype α'] [DecidableEq α] [DecidableEq α']
    (A : Matrix α' α K) :
    (Pm (Equiv.punitProd α').symm : Matrix (Unit × α') α' K) * A =
      ((1 : Matrix Unit Unit K) ⊗ₖ A) * (Pm (Equiv.punitProd α).symm : Matrix (Unit × α) α K) := by
  ext ⟨u, i⟩ a
  rw [Pm_mul_apply, mul_Pm_apply]
  simp [kronecker_apply]

lemma nat_runit {α α' : Type} [Fintype α] [Fintype α'] [DecidableEq α] [DecidableEq α']
    (A : Matrix α' α K) :
    (Pm (Equiv.prodPUnit α') : Matrix α' (α' × Unit) K) * (A ⊗ₖ (1 : Matrix Unit Unit K)) =
      A * (Pm (Equiv.prodPUnit α) : Matrix α (α × Unit) K) := by
  ext i ⟨a, u⟩
  rw [Pm_mul_apply, mul_Pm_apply]
  simp [kronecker_apply]

lemma nat_runit' {α α' : Type} [Fintype α] [Fintype α'] [DecidableEq α] [DecidableEq α']
    (A : Matrix α' α K) :
    (Pm (Equiv.prodPUnit α').symm : Matrix (α' × Unit) α' K) * A =
      (A ⊗ₖ (1 : Matrix Unit Unit K)) * (Pm (Equiv.prodPUnit α).symm : Matrix (α × Unit) α K) := by
  ext ⟨i, u⟩ a
  rw [Pm_mul_apply, mul_Pm_apply]
  simp [kronecker_apply]

def Eqv (S : Set (Matrix Bool Bool K)) (a b : Code) (M : Matrix (Bs b) (Bs a) K) : Prop :=
  ∀ x ∈ S, rep x b * M = M * rep x a

def MH (S : Set (Matrix Bool Bool K)) (A B : ULift.{u} Code) : Type u :=
  {M : Matrix (Bs B.down) (Bs A.down) K // Eqv S A.down B.down M}

lemma one_mul_Pm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : (Pm e : Matrix β α K) * (Pm e.symm : Matrix α β K) = (1 : Matrix β β K) := by
  rw [Pm_mul_Pm, Equiv.symm_trans_self, Pm_refl]

lemma one_mul_Pm' {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : (Pm e.symm : Matrix α β K) * (Pm e : Matrix β α K) = (1 : Matrix α α K) := by
  rw [Pm_mul_Pm, Equiv.self_trans_symm, Pm_refl]

def matCat (S : Set (Matrix Bool Bool K)) (F : FieldData K) (hm : ∀ a b, F.mul a b = a * b)
    (ha : ∀ a b, F.add a b = a + b) (h1 : F.one = 1) : KLinMonoidalCat.{u, u} F where
  Obj := ULift.{u} Code
  Hom A B := MH S A B
  id A := ⟨1, fun x _ => by rw [Matrix.mul_one, Matrix.one_mul]⟩
  comp g f := ⟨g.1 * f.1, fun x hx => by
    rw [← Matrix.mul_assoc, g.2 x hx, Matrix.mul_assoc, f.2 x hx, Matrix.mul_assoc]⟩
  comp_id f := Subtype.ext (Matrix.mul_one _)
  id_comp f := Subtype.ext (Matrix.one_mul _)
  comp_assoc h g f := Subtype.ext (Matrix.mul_assoc _ _ _).symm
  hzero A B := ⟨0, fun x _ => by rw [Matrix.mul_zero, Matrix.zero_mul]⟩
  hadd f g := ⟨f.1 + g.1, fun x hx => by rw [Matrix.mul_add, Matrix.add_mul, f.2 x hx, g.2 x hx]⟩
  hneg f := ⟨-f.1, fun x hx => by rw [Matrix.mul_neg, Matrix.neg_mul, f.2 x hx]⟩
  smul a f := ⟨a • f.1, fun x hx => by rw [Matrix.mul_smul, Matrix.smul_mul, f.2 x hx]⟩
  hadd_assoc f g h := Subtype.ext (add_assoc _ _ _)
  hzero_add f := Subtype.ext (zero_add _)
  hadd_comm f g := Subtype.ext (add_comm _ _)
  hadd_left_neg f := Subtype.ext (neg_add_cancel _)
  one_smul f := Subtype.ext (by show F.one • f.1 = f.1; rw [h1, one_smul])
  mul_smul a b f := Subtype.ext (by show F.mul a b • f.1 = a • b • f.1; rw [hm, mul_smul])
  smul_add a f g := Subtype.ext (smul_add _ _ _)
  add_smul a b f := Subtype.ext (by show F.add a b • f.1 = a • f.1 + b • f.1; rw [ha, add_smul])
  comp_add_left g₁ g₂ f := Subtype.ext (Matrix.add_mul _ _ _)
  comp_add_right g f₁ f₂ := Subtype.ext (Matrix.mul_add _ _ _)
  comp_smul_left a g f := Subtype.ext (Matrix.smul_mul _ _ _)
  comp_smul_right a g f := Subtype.ext (Matrix.mul_smul _ _ _)
  one := ⟨Code.one⟩
  tensorObj A B := ⟨Code.t A.down B.down⟩
  tensorHom f g := ⟨f.1 ⊗ₖ g.1, fun x hx => by
    show (rep x _ ⊗ₖ rep x _) * (f.1 ⊗ₖ g.1) = (f.1 ⊗ₖ g.1) * (rep x _ ⊗ₖ rep x _)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, f.2 x hx, g.2 x hx]⟩
  tensor_id X Y := Subtype.ext (Matrix.one_kronecker_one)
  tensor_comp g₁ f₁ g₂ f₂ := Subtype.ext (Matrix.mul_kronecker_mul g₁.1 f₁.1 g₂.1 f₂.1)
  tensor_add_left f₁ f₂ g := Subtype.ext (Matrix.add_kronecker _ _ _)
  tensor_add_right f g₁ g₂ := Subtype.ext (Matrix.kronecker_add _ _ _)
  tensor_smul_left a f g := Subtype.ext (Matrix.smul_kronecker _ _ _)
  tensor_smul_right a f g := Subtype.ext (Matrix.kronecker_smul _ _ _)
  assoc X Y Z := ⟨Pm (Equiv.prodAssoc _ _ _), fun x _ => (nat_assoc _ _ _).symm⟩
  assocInv X Y Z := ⟨Pm (Equiv.prodAssoc _ _ _).symm, fun x _ => (nat_assoc' _ _ _).symm⟩
  assoc_inv_l X Y Z := Subtype.ext (one_mul_Pm' _)
  assoc_inv_r X Y Z := Subtype.ext (one_mul_Pm _)
  assoc_nat f g h := Subtype.ext (nat_assoc _ _ _)
  lunit X := ⟨Pm (Equiv.punitProd _), fun x _ => (nat_lunit _).symm⟩
  lunitInv X := ⟨Pm (Equiv.punitProd _).symm, fun x _ => (nat_lunit' _).symm⟩
  lunit_inv_l X := Subtype.ext (one_mul_Pm' _)
  lunit_inv_r X := Subtype.ext (one_mul_Pm _)
  lunit_nat f := Subtype.ext (nat_lunit _)
  runit X := ⟨Pm (Equiv.prodPUnit _), fun x _ => (nat_runit _).symm⟩
  runitInv X := ⟨Pm (Equiv.prodPUnit _).symm, fun x _ => (nat_runit' _).symm⟩
  runit_inv_l X := Subtype.ext (one_mul_Pm' _)
  runit_inv_r X := Subtype.ext (one_mul_Pm _)
  runit_nat f := Subtype.ext (nat_runit _)
  pentagon W X Y Z := Subtype.ext (by
    dsimp only
    simp only [← Pm_refl (K := K), Pm_kron, Pm_mul_Pm]
    congr 1)
  triangle X Y := Subtype.ext (by
    dsimp only
    simp only [← Pm_refl (K := K), Pm_kron, Pm_mul_Pm]
    congr 1)

end mat

section conc
variable {K : Type u} [Field K] (S : Set (Matrix Bool Bool K)) (F : FieldData K)
  (hm : ∀ a b, F.mul a b = a * b) (ha : ∀ a b, F.add a b = a + b) (h1 : F.one = 1)

lemma mc_simple_one : IsSimple (matCat S F hm ha h1) (matCat S F hm ha h1).one := by
  refine ⟨fun h => ?_, fun f => ⟨f.1 () (), Subtype.ext ?_⟩⟩
  · have := congrArg (fun M : MH S _ _ => M.1 () ()) h
    simp [matCat] at this
  · ext i j
    cases i; cases j
    show f.1 () () = (f.1 () () • (1 : Matrix Unit Unit K)) () ()
    simp

abbrev vObj : (matCat S F hm ha h1).Obj := ⟨Code.v⟩

lemma mc_id_ne : (matCat S F hm ha h1).id (vObj S F hm ha h1) ≠
    (matCat S F hm ha h1).hzero (vObj S F hm ha h1) (vObj S F hm ha h1) := by
  intro h
  have := congrArg (fun M : MH S _ _ => M.1 true true) h
  simp only [matCat] at this
  change (1 : Matrix Bool Bool K) true true = (0 : Matrix Bool Bool K) true true at this
  simp at this

def evM (B : Matrix Bool Bool K) : Matrix Unit (Bool × Bool) K := fun _ p => B p.1 p.2
def coM (c : Matrix Bool Bool K) : Matrix (Bool × Bool) Unit K := fun p _ => c p.1 p.2

def mcDual (B c : Matrix Bool Bool K) (hE : Eqv S (.t .v .v) .one (evM B))
    (hC : Eqv S .one (.t .v .v) (coM c))
    (hl : ∀ k j, B k false * c false j + B k true * c true j = if j = k then 1 else 0)
    (hr : ∀ k j, c k false * B false j + c k true * B true j = if k = j then 1 else 0) :
    LeftDual (matCat S F hm ha h1) (vObj S F hm ha h1) (vObj S F hm ha h1) where
  ev := ⟨evM B, hE⟩
  coev := ⟨coM c, hC⟩
  snake_left := Subtype.ext (by
    ext i j
    simp only [leftSnake, matCat]
    simp only [Matrix.mul_assoc, Pm_mul_apply, mul_Pm_apply]
    simp [Matrix.mul_apply, Pm, kronecker_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, evM, coM, Matrix.one_apply]
    have e1 := hl false false; have e2 := hl false true
    have e3 := hl true false; have e4 := hl true true
    simp only [if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, reduceIte] at e1 e2 e3 e4
    rcases i with _|_ <;> rcases j with _|_ <;> simp <;>
      first | linear_combination e1 | linear_combination e2 |
        linear_combination e3 | linear_combination e4)
  snake_right := Subtype.ext (by
    ext i j
    simp only [rightSnake, matCat]
    simp only [Matrix.mul_assoc, Pm_mul_apply, mul_Pm_apply]
    simp [Matrix.mul_apply, Pm, kronecker_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, evM, coM, Matrix.one_apply]
    have e1 := hr false false; have e2 := hr false true
    have e3 := hr true false; have e4 := hr true true
    simp only [if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, reduceIte] at e1 e2 e3 e4
    rcases i with _|_ <;> rcases j with _|_ <;> simp <;>
      first | linear_combination e1 | linear_combination e2 |
        linear_combination e3 | linear_combination e4)

end conc

section boolcat
variable {K : Type u} [Field K]

def omg (A B C : ULift.{u} Bool) : K := if A.down && B.down && C.down then -1 else 1

def BH (A B : ULift.{u} Bool) : Type u := {x : K // A = B ∨ x = 0}

lemma omg_sq (A B C : ULift.{u} Bool) : (omg A B C : K) * omg A B C = 1 := by
  unfold omg; split_ifs <;> ring

def boolCat (F : FieldData K) (hm : ∀ a b, F.mul a b = a * b)
    (ha : ∀ a b, F.add a b = a + b) (h1 : F.one = 1) : KLinMonoidalCat.{u, u} F where
  Obj := ULift.{u} Bool
  Hom A B := BH (K := K) A B
  id A := ⟨1, Or.inl rfl⟩
  comp g f := ⟨g.1 * f.1, by
    rcases f.2 with h | h
    · rcases g.2 with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (by rw [h', zero_mul])
    · exact Or.inr (by rw [h, mul_zero])⟩
  comp_id f := Subtype.ext (mul_one _)
  id_comp f := Subtype.ext (one_mul _)
  comp_assoc h g f := Subtype.ext (mul_assoc _ _ _).symm
  hzero A B := ⟨0, Or.inr rfl⟩
  hadd f g := ⟨f.1 + g.1, by
    rcases f.2 with h | h
    · exact Or.inl h
    · rcases g.2 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by rw [h, h', add_zero])⟩
  hneg f := ⟨-f.1, by rcases f.2 with h | h; exact Or.inl h; exact Or.inr (by rw [h, neg_zero])⟩
  smul a f := ⟨a * f.1, by rcases f.2 with h | h; exact Or.inl h; exact Or.inr (by rw [h, mul_zero])⟩
  hadd_assoc f g h := Subtype.ext (add_assoc _ _ _)
  hzero_add f := Subtype.ext (zero_add _)
  hadd_comm f g := Subtype.ext (add_comm _ _)
  hadd_left_neg f := Subtype.ext (neg_add_cancel _)
  one_smul f := Subtype.ext (by show F.one * f.1 = f.1; rw [h1, one_mul])
  mul_smul a b f := Subtype.ext (by show F.mul a b * f.1 = a * (b * f.1); rw [hm, mul_assoc])
  smul_add a f g := Subtype.ext (mul_add _ _ _)
  add_smul a b f := Subtype.ext (by show F.add a b * f.1 = a * f.1 + b * f.1; rw [ha, add_mul])
  comp_add_left g₁ g₂ f := Subtype.ext (add_mul _ _ _)
  comp_add_right g f₁ f₂ := Subtype.ext (mul_add _ _ _)
  comp_smul_left a g f := Subtype.ext (mul_assoc _ _ _)
  comp_smul_right a g f := Subtype.ext (by show g.1 * (a * f.1) = a * (g.1 * f.1); ring)
  one := ⟨false⟩
  tensorObj A B := ⟨xor A.down B.down⟩
  tensorHom f g := ⟨f.1 * g.1, by
    rcases f.2 with h | h
    · rcases g.2 with h' | h'
      · exact Or.inl (by rw [h, h'])
      · exact Or.inr (by rw [h', mul_zero])
    · exact Or.inr (by rw [h, zero_mul])⟩
  tensor_id X Y := Subtype.ext (mul_one _)
  tensor_comp g₁ f₁ g₂ f₂ := Subtype.ext (by show g₁.1 * f₁.1 * (g₂.1 * f₂.1) = g₁.1 * g₂.1 * (f₁.1 * f₂.1); ring)
  tensor_add_left f₁ f₂ g := Subtype.ext (add_mul _ _ _)
  tensor_add_right f g₁ g₂ := Subtype.ext (mul_add _ _ _)
  tensor_smul_left a f g := Subtype.ext (mul_assoc _ _ _)
  tensor_smul_right a f g := Subtype.ext (by show f.1 * (a * g.1) = a * (f.1 * g.1); ring)
  assoc X Y Z := ⟨omg X Y Z, Or.inl (congrArg ULift.up (Bool.xor_assoc _ _ _))⟩
  assocInv X Y Z := ⟨omg X Y Z, Or.inl (congrArg ULift.up (Bool.xor_assoc _ _ _).symm)⟩
  assoc_inv_l X Y Z := Subtype.ext (omg_sq X Y Z)
  assoc_inv_r X Y Z := Subtype.ext (omg_sq X Y Z)
  assoc_nat {X₁ Y₁ X₂ Y₂ X₃ Y₃} f g h := Subtype.ext (by
    show omg Y₁ Y₂ Y₃ * (f.1 * g.1 * h.1) = f.1 * (g.1 * h.1) * omg X₁ X₂ X₃
    rcases f.2 with e1 | e1
    · rcases g.2 with e2 | e2
      · rcases h.2 with e3 | e3
        · subst e1 e2 e3; ring
        · rw [e3]; ring
      · rw [e2]; ring
    · rw [e1]; ring)
  lunit X := ⟨1, Or.inl (by cases X; simp)⟩
  lunitInv X := ⟨1, Or.inl (by cases X; simp)⟩
  lunit_inv_l X := Subtype.ext (mul_one _)
  lunit_inv_r X := Subtype.ext (mul_one _)
  lunit_nat f := Subtype.ext (by show 1 * (1 * f.1) = f.1 * 1; ring)
  runit X := ⟨1, Or.inl (by cases X; simp)⟩
  runitInv X := ⟨1, Or.inl (by cases X; simp)⟩
  runit_inv_l X := Subtype.ext (mul_one _)
  runit_inv_r X := Subtype.ext (mul_one _)
  runit_nat f := Subtype.ext (by show 1 * (f.1 * 1) = f.1 * 1; ring)
  pentagon W X Y Z := Subtype.ext (by
    show omg W X _ * omg _ Y Z = 1 * omg X Y Z * (omg W _ Z * (omg W X Y * 1))
    rcases W with ⟨_ | _⟩ <;> rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
      rcases Z with ⟨_ | _⟩ <;> simp [omg])
  triangle X Y := Subtype.ext (by
    show 1 * 1 * omg X _ Y = 1 * 1
    simp [omg])

end boolcat

section part3sec
variable {K : Type u} (F : OrderedFieldData K)

noncomputable def bC : KLinMonoidalCat.{u, u} F.toFieldData :=
  letI := kField F.toFieldData
  boolCat F.toFieldData (fun _ _ => rfl) (fun _ _ => rfl) rfl

lemma bC_simple (A : (bC F).Obj) : IsSimple (bC F) A := by
  letI := kField F.toFieldData
  refine ⟨fun h => ?_, fun f => ⟨f.1, Subtype.ext ?_⟩⟩
  · have h2 := congrArg Subtype.val h
    exact F.zero_ne_one h2.symm
  · show f.1 = f.1 * 1
    rw [mul_one]

noncomputable def bDualT : LeftDual (bC F) (⟨true⟩ : ULift.{u} Bool) (⟨true⟩ : ULift.{u} Bool) :=
  letI := kField F.toFieldData
  { ev := ⟨1, Or.inl rfl⟩
    coev := ⟨-1, Or.inl rfl⟩
    snake_left := Subtype.ext (by
      simp [leftSnake, bC, boolCat, omg])
    snake_right := Subtype.ext (by
      simp [rightSnake, bC, boolCat, omg]) }

noncomputable def bDualF : LeftDual (bC F) (⟨false⟩ : ULift.{u} Bool) (⟨false⟩ : ULift.{u} Bool) :=
  letI := kField F.toFieldData
  { ev := ⟨1, Or.inl rfl⟩
    coev := ⟨1, Or.inl rfl⟩
    snake_left := Subtype.ext (by
      simp [leftSnake, bC, boolCat, omg])
    snake_right := Subtype.ext (by
      simp [rightSnake, bC, boolCat, omg]) }

end part3sec

theorem part3 : ∀ {K : Type u} (F : OrderedFieldData K),
      (∃ (C : KLinMonoidalCat.{u, u} F.toFieldData) (X : C.Obj)
          (d : LeftDual C X X) (j : Iso C X X),
        IsSimple C C.one ∧ IsSimple C X ∧
        IsSnakeInvariant C X F.one ∧
        IsSignOf F F.one F.one ∧
        IsFS2 C d d j (F.neg F.one) ∧
        IsLeftPivDim C d d j (F.neg F.one) ∧
        IsRightPivDim C d d j (F.neg F.one) ∧
        IsMugerSqDim C X F.one) ∧
      (∃ (C : KLinMonoidalCat.{u, u} F.toFieldData) (X : C.Obj)
          (d : LeftDual C X X) (jPos jNeg : Iso C X X),
        IsSimple C C.one ∧ IsSimple C X ∧
        IsSnakeInvariant C X (F.neg F.one) ∧
        IsSignOf F (F.neg F.one) (F.neg F.one) ∧
        IsMugerSqDim C X F.one ∧
        IsLeftPivDim C d d jPos F.one ∧
        IsRightPivDim C d d jPos F.one ∧
        IsFS2 C d d jPos (F.neg F.one) ∧
        IsLeftPivDim C d d jNeg (F.neg F.one) ∧
        IsRightPivDim C d d jNeg (F.neg F.one) ∧
        IsFS2 C d d jNeg F.one) := by
  intro K F
  letI := kField F.toFieldData
  have e1 : F.mul F.one F.one = F.one := F.one_mul _
  have e2 : F.mul (F.neg F.one) F.one = F.neg F.one := by
    show (-1 : K) * 1 = -1; ring
  have e3 : F.mul (F.inv (F.neg F.one)) F.one = F.neg F.one := by
    show (-1 : K)⁻¹ * 1 = -1; norm_num
  have e4 : F.mul (F.neg F.one) (F.neg F.one) = F.one := by
    show (-1 : K) * -1 = 1; ring
  have e5 : F.mul (F.neg F.one) (F.neg F.one) = F.one := e4
  have e6 : F.mul F.one (F.neg F.one) = F.neg F.one := F.one_mul _
  have e7 : F.mul (F.inv F.one) (F.neg F.one) = F.neg F.one := by
    show (1 : K)⁻¹ * -1 = -1; norm_num
  have e8 : F.mul (F.inv (F.neg F.one)) (F.neg F.one) = F.one := by
    show (-1 : K)⁻¹ * -1 = 1; norm_num
  let C := bC F
  let mI : ∀ (A : C.Obj) (ν : K), F.mul ν ν = F.one → Iso C A A := fun A ν h =>
    ⟨C.smul ν (C.id A), C.smul ν (C.id A),
      by rw [C.comp_smul_left, C.comp_smul_right, ← C.mul_smul, h, C.id_comp, C.one_smul],
      by rw [C.comp_smul_left, C.comp_smul_right, ← C.mul_smul, h, C.id_comp, C.one_smul]⟩
  constructor
  · let X : C.Obj := ⟨false⟩
    have ha : C.comp (bDualF F).ev (bDualF F).coev = C.smul F.one (C.id C.one) :=
      Subtype.ext (by simp [C, bC, boolCat, bDualF]; rfl)
    obtain ⟨hs, hm, hf, hl, hr⟩ := concrete_pack C (bDualF F) (bC_simple F _) (bC_simple F X)
      F.one ha (mI X (F.neg F.one) e4) (F.neg F.one) rfl
    rw [e1] at hm; rw [e2] at hl; rw [e3] at hr
    exact ⟨C, X, bDualF F, mI X (F.neg F.one) e4, bC_simple F _, bC_simple F X, hs,
      Or.inl ⟨rfl, o_zero_lt_one F⟩, hf, hl, hr, hm⟩
  · let X : C.Obj := ⟨true⟩
    have ha : C.comp (bDualT F).ev (bDualT F).coev = C.smul (F.neg F.one) (C.id C.one) :=
      Subtype.ext (by simp [C, bC, boolCat, bDualT]; rfl)
    obtain ⟨hs, hm, hf, hl, hr⟩ := concrete_pack C (bDualT F) (bC_simple F _) (bC_simple F X)
      (F.neg F.one) ha (mI X (F.neg F.one) e4) (F.neg F.one) rfl
    obtain ⟨-, -, hf', hl', hr'⟩ := concrete_pack C (bDualT F) (bC_simple F _) (bC_simple F X)
      (F.neg F.one) ha (mI X F.one e1) F.one rfl
    rw [e5] at hm; rw [e4] at hl; rw [e8] at hr; rw [e6] at hl'; rw [e7] at hr'
    exact ⟨C, X, bDualT F, mI X (F.neg F.one) e4, mI X F.one e1, bC_simple F _,
      bC_simple F X, hs, Or.inr ⟨rfl, o_neg_of_pos F (o_zero_lt_one F)⟩, hm, hl, hr, hf,
      hl', hr', hf'⟩


section conc2
variable {K : Type u} [Field K] (S : Set (Matrix Bool Bool K)) (F : FieldData K)
  (hm : ∀ a b, F.mul a b = a * b) (ha : ∀ a b, F.add a b = a + b) (h1 : F.one = 1)

lemma mc_simple_v (hS : ∀ M : Matrix Bool Bool K, (∀ x ∈ S, x * M = M * x) → ∃ c : K, M = c • 1) :
    IsSimple (matCat S F hm ha h1) (vObj S F hm ha h1) := by
  refine ⟨mc_id_ne S F hm ha h1, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hS f.1 (fun x hx => f.2 x hx)
  exact ⟨c, Subtype.ext hc⟩

lemma mc_loop (B c : Matrix Bool Bool K) (hE : Eqv S (.t .v .v) .one (evM B))
    (hC : Eqv S .one (.t .v .v) (coM c))
    (hl : ∀ k j, B k false * c false j + B k true * c true j = if j = k then 1 else 0)
    (hr : ∀ k j, c k false * B false j + c k true * B true j = if k = j then 1 else 0) (a : K)
    (h : B false false * c false false + B false true * c false true +
      B true false * c true false + B true true * c true true = a) :
    (matCat S F hm ha h1).comp (mcDual S F hm ha h1 B c hE hC hl hr).ev
      (mcDual S F hm ha h1 B c hE hC hl hr).coev =
    (matCat S F hm ha h1).smul a ((matCat S F hm ha h1).id (matCat S F hm ha h1).one) := by
  apply Subtype.ext
  ext i j
  cases i; cases j
  show (evM B * coM c) () () = (a • (1 : Matrix Unit Unit K)) () ()
  simp [Matrix.mul_apply, evM, coM, Fintype.sum_prod_type, Fintype.sum_bool]
  linear_combination h

end conc2

section mats
variable {K : Type u} [Field K]

def mDg : Matrix Bool Bool K := fun i j => bif i then (bif j then -1 else 0) else (bif j then 0 else 1)
def mSw : Matrix Bool Bool K := fun i j => bif i then (bif j then 0 else 1) else (bif j then 1 else 0)
def mJ : Matrix Bool Bool K := fun i j => bif i then (bif j then 0 else -1) else (bif j then 1 else 0)
def mJn : Matrix Bool Bool K := fun i j => bif i then (bif j then 0 else 1) else (bif j then -1 else 0)
def mU : Matrix Bool Bool K := fun i j => bif i then (bif j then 1 else 0) else 1

def S1 : Set (Matrix Bool Bool K) := {mDg, mSw}
def S2 : Set (Matrix Bool Bool K) := {mJ, mU}

lemma comm1 (h2 : (2 : K) ≠ 0) :
    ∀ M : Matrix Bool Bool K, (∀ x ∈ (S1 : Set (Matrix Bool Bool K)), x * M = M * x) →
      ∃ c : K, M = c • 1 := by
  intro M hM
  have hD := hM mDg (Or.inl rfl)
  have hW := hM mSw (Or.inr rfl)
  have a1 := congrFun (congrFun hD false) true
  have a3 := congrFun (congrFun hW false) false
  have a4 := congrFun (congrFun hW false) true
  simp [Matrix.mul_apply, Fintype.sum_bool, mDg, mSw] at a1 a3 a4
  have e1 : M false true = 0 := by
    have : (2 : K) * M false true = 0 := by linear_combination a1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · exact h
  refine ⟨M false false, ?_⟩
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply] <;>
    first | linear_combination e1 | linear_combination a3 + e1 | linear_combination a4 |
      linear_combination -a4

lemma comm2 :
    ∀ M : Matrix Bool Bool K, (∀ x ∈ (S2 : Set (Matrix Bool Bool K)), x * M = M * x) →
      ∃ c : K, M = c • 1 := by
  intro M hM
  have hJ := hM mJ (Or.inl rfl)
  have hU := hM mU (Or.inr rfl)
  have a1 := congrFun (congrFun hJ false) false
  have a3 := congrFun (congrFun hU false) false
  have a4 := congrFun (congrFun hU false) true
  simp [Matrix.mul_apply, Fintype.sum_bool, mJ, mU] at a1 a3 a4
  refine ⟨M false false, ?_⟩
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply] <;>
    first | linear_combination a3 | linear_combination a1 + a3 | linear_combination -a1 - a3 |
      linear_combination a4 | linear_combination -a4 | linear_combination a1 - a3

lemma eqv1e : Eqv (S1 : Set (Matrix Bool Bool K)) (.t .v .v) .one (evM 1) := by
  intro x hx
  simp only [S1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;>
  · ext u ⟨k, l⟩
    simp [rep, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, Fintype.sum_bool, evM,
      mDg, mSw, Matrix.one_apply]
    cases k <;> cases l <;> simp

lemma eqv1c : Eqv (S1 : Set (Matrix Bool Bool K)) .one (.t .v .v) (coM 1) := by
  intro x hx
  simp only [S1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;>
  · ext ⟨k, l⟩ u
    simp [rep, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, Fintype.sum_bool, coM,
      mDg, mSw, Matrix.one_apply]
    cases k <;> cases l <;> simp

lemma eqv2e : Eqv (S2 : Set (Matrix Bool Bool K)) (.t .v .v) .one (evM mJ) := by
  intro x hx
  simp only [S2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;>
  · ext u ⟨k, l⟩
    simp [rep, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, Fintype.sum_bool, evM,
      mJ, mU]
    cases k <;> cases l <;> simp

lemma eqv2c : Eqv (S2 : Set (Matrix Bool Bool K)) .one (.t .v .v) (coM mJn) := by
  intro x hx
  simp only [S2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;>
  · ext ⟨k, l⟩ u
    simp [rep, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, Fintype.sum_bool, coM,
      mJn, mU, mJ]
    cases k <;> cases l <;> simp

lemma hl1 : ∀ k j, (1 : Matrix Bool Bool K) k false * (1 : Matrix Bool Bool K) false j +
    (1 : Matrix Bool Bool K) k true * (1 : Matrix Bool Bool K) true j =
      if j = k then 1 else 0 := by
  intro k j; cases k <;> cases j <;> simp [Matrix.one_apply]

lemma hr1 : ∀ k j, (1 : Matrix Bool Bool K) k false * (1 : Matrix Bool Bool K) false j +
    (1 : Matrix Bool Bool K) k true * (1 : Matrix Bool Bool K) true j =
      if k = j then 1 else 0 := by
  intro k j; cases k <;> cases j <;> simp [Matrix.one_apply]

lemma hl2 : ∀ k j, (mJ : Matrix Bool Bool K) k false * (mJn : Matrix Bool Bool K) false j +
    (mJ : Matrix Bool Bool K) k true * (mJn : Matrix Bool Bool K) true j =
      if j = k then 1 else 0 := by
  intro k j; cases k <;> cases j <;> simp [mJ, mJn]

lemma hr2 : ∀ k j, (mJn : Matrix Bool Bool K) k false * (mJ : Matrix Bool Bool K) false j +
    (mJn : Matrix Bool Bool K) k true * (mJ : Matrix Bool Bool K) true j =
      if k = j then 1 else 0 := by
  intro k j; cases k <;> cases j <;> simp [mJ, mJn]

end mats

section part4sec
variable {K : Type u} (F : OrderedFieldData K)

lemma o_two_pos : F.lt F.zero (F.add F.one F.one) := by
  have h0 := o_zero_lt_one F
  have h := F.add_lt_add_left F.zero F.one F.one h0
  have e : F.add F.one F.zero = F.one := by rw [F.add_comm, F.zero_add]
  rw [e] at h
  exact F.lt_trans h0 h

lemma o_not_lt_self_neg {x : K} (h1 : F.lt x F.zero) (h2 : F.lt F.zero x) : False :=
  F.lt_irrefl _ (F.lt_trans h1 h2)

lemma o_inv_pos {x : K} (h : F.lt F.zero x) : F.lt F.zero (F.inv x) := by
  letI := kField F.toFieldData
  have hx : x ≠ 0 := fun e => F.lt_irrefl F.zero (by rw [e] at h; exact h)
  rcases F.lt_trichotomy F.zero (F.inv x) with h' | h' | h'
  · exact h'
  · exfalso
    have : x⁻¹ = 0 := h'.symm
    exact hx (inv_eq_zero.1 this)
  · exfalso
    have hp := F.mul_pos (o_pos_of_neg F h') h
    have e : F.mul (F.neg (F.inv x)) x = F.neg F.one := by
      show -(x⁻¹) * x = -1
      field_simp
    rw [e] at hp
    exact o_not_lt_self_neg F (o_neg_of_pos F (o_zero_lt_one F)) hp

noncomputable def C1 : KLinMonoidalCat.{u, u} F.toFieldData :=
  letI := kField F.toFieldData
  matCat S1 F.toFieldData (fun _ _ => rfl) (fun _ _ => rfl) rfl

noncomputable def C2 : KLinMonoidalCat.{u, u} F.toFieldData :=
  letI := kField F.toFieldData
  matCat S2 F.toFieldData (fun _ _ => rfl) (fun _ _ => rfl) rfl

noncomputable def D1 : LeftDual (C1 F) (⟨Code.v⟩ : ULift.{u} Code) (⟨Code.v⟩ : ULift.{u} Code) :=
  letI := kField F.toFieldData
  mcDual S1 F.toFieldData (fun _ _ => rfl) (fun _ _ => rfl) rfl 1 1 eqv1e eqv1c hl1 hr1

noncomputable def D2 : LeftDual (C2 F) (⟨Code.v⟩ : ULift.{u} Code) (⟨Code.v⟩ : ULift.{u} Code) :=
  letI := kField F.toFieldData
  mcDual S2 F.toFieldData (fun _ _ => rfl) (fun _ _ => rfl) rfl mJ mJn eqv2e eqv2c hl2 hr2

lemma C1_one : IsSimple (C1 F) (C1 F).one := by
  letI := kField F.toFieldData
  exact mc_simple_one S1 F.toFieldData (fun _ _ => rfl) (fun _ _ => rfl) rfl

lemma C2_one : IsSimple (C2 F) (C2 F).one := by
  letI := kField F.toFieldData
  exact mc_simple_one S2 F.toFieldData (fun _ _ => rfl) (fun _ _ => rfl) rfl

lemma C1_v : IsSimple (C1 F) (⟨Code.v⟩ : ULift.{u} Code) := by
  letI := kField F.toFieldData
  have h2 : (2 : K) ≠ 0 := by
    intro e
    have h := o_two_pos F
    have e' : F.add F.one F.one = F.zero := by
      show (1 : K) + 1 = 0
      rw [one_add_one_eq_two]; exact e
    rw [e'] at h
    exact F.lt_irrefl _ h
  exact mc_simple_v S1 F.toFieldData (fun _ _ => rfl) (fun _ _ => rfl) rfl (comm1 h2)

lemma C2_v : IsSimple (C2 F) (⟨Code.v⟩ : ULift.{u} Code) := by
  letI := kField F.toFieldData
  exact mc_simple_v S2 F.toFieldData (fun _ _ => rfl) (fun _ _ => rfl) rfl comm2

lemma D1_loop : (C1 F).comp (D1 F).ev (D1 F).coev =
    (C1 F).smul (F.add F.one F.one) ((C1 F).id (C1 F).one) := by
  letI := kField F.toFieldData
  exact mc_loop S1 F.toFieldData (fun _ _ => rfl) (fun _ _ => rfl) rfl 1 1 eqv1e eqv1c hl1 hr1
    (F.add F.one F.one) (by show _ = (1 : K) + 1; simp)

lemma D2_loop : (C2 F).comp (D2 F).ev (D2 F).coev =
    (C2 F).smul (F.neg (F.add F.one F.one)) ((C2 F).id (C2 F).one) := by
  letI := kField F.toFieldData
  exact mc_loop S2 F.toFieldData (fun _ _ => rfl) (fun _ _ => rfl) rfl mJ mJn eqv2e eqv2c hl2 hr2
    (F.neg (F.add F.one F.one)) (by show _ = -((1 : K) + 1); simp [mJ, mJn])

end part4sec

theorem part4 : ∀ {K : Type u} (F : OrderedFieldData K),
      let four := F.add (F.add F.one F.one) (F.add F.one F.one)
      (∃ τPos τNeg : K,
        F.lt F.zero τPos ∧ F.lt τNeg F.zero ∧
        F.mul four (F.mul τPos τPos) = F.one ∧
        F.mul four (F.mul τNeg τNeg) = F.one) ∧
      (∀ τ : K, F.mul four (F.mul τ τ) = F.one →
        ∃ (C : KLinMonoidalCat.{u, u} F.toFieldData) (m : C.Obj)
          (d : LeftDual C m m) (j : Iso C m m),
          IsSimple C C.one ∧ IsSimple C m ∧
          IsSnakeInvariant C m (F.inv τ) ∧
          IsMugerSqDim C m four ∧
          (∀ s : K, IsSignOf F s τ →
            IsSignOf F s (F.inv τ) ∧
            IsFS2 C d d j s ∧
            IsLeftPivDim C d d j (F.mul s (F.inv τ)) ∧
            IsRightPivDim C d d j (F.mul s (F.inv τ)) ∧
            F.lt F.zero (F.mul s (F.inv τ)))) := by
  intro K F four
  letI := kField F.toFieldData
  have h2 := o_two_pos F
  have hi2 := o_inv_pos F h2
  have hfour : four = (1 + 1) + (1 + 1) := rfl
  have h2ne : (1 : K) + 1 ≠ 0 := by
    intro e
    have e' : F.add F.one F.one = F.zero := e
    rw [e'] at h2
    exact F.lt_irrefl _ h2
  let mI : ∀ (C : KLinMonoidalCat.{u, u} F.toFieldData) (A : C.Obj) (ν : K),
      F.mul ν ν = F.one → Iso C A A := fun C A ν h =>
    ⟨C.smul ν (C.id A), C.smul ν (C.id A),
      by rw [C.comp_smul_left, C.comp_smul_right, ← C.mul_smul, h, C.id_comp, C.one_smul],
      by rw [C.comp_smul_left, C.comp_smul_right, ← C.mul_smul, h, C.id_comp, C.one_smul]⟩
  have e1 : F.mul F.one F.one = F.one := F.one_mul _
  have e4 : F.mul (F.neg F.one) (F.neg F.one) = F.one := by
    show (-1 : K) * -1 = 1; ring
  constructor
  · refine ⟨F.inv (F.add F.one F.one), F.neg (F.inv (F.add F.one F.one)), hi2,
      o_neg_of_pos F hi2, ?_, ?_⟩
    · rw [hfour]; show ((1 + 1) + (1 + 1)) * (((1 : K) + 1)⁻¹ * ((1 : K) + 1)⁻¹) = 1
      field_simp
    · rw [hfour]; show ((1 + 1) + (1 + 1)) * ((-((1 : K) + 1)⁻¹) * (-((1 : K) + 1)⁻¹)) = 1
      field_simp
  · intro τ hτ
    rw [hfour] at hτ
    have hτ' : ((1 + 1) + (1 + 1)) * (τ * τ) = (1 : K) := hτ
    have hfac : ((τ + τ) - 1) * ((τ + τ) + 1) = 0 := by linear_combination hτ'
    rcases F.lt_trichotomy τ F.zero with hneg | hz | hpos
    · -- τ = -1/2
      have hττ : F.lt (F.add τ τ) F.zero := by
        have h := F.add_lt_add_left τ F.zero τ hneg
        have e : F.add τ F.zero = τ := by rw [F.add_comm, F.zero_add]
        rw [e] at h
        exact F.lt_trans h hneg
      have hv : τ + τ = -1 := by
        rcases mul_eq_zero.1 hfac with h | h
        · exfalso
          have e : F.add τ τ = F.one := by show τ + τ = 1; linear_combination h
          rw [e] at hττ
          exact o_not_lt_self_neg F hττ (o_zero_lt_one F)
        · linear_combination h
      have hinv : F.inv τ = F.neg (F.add F.one F.one) := by
        show τ⁻¹ = -((1 : K) + 1)
        have : τ = -(1 + 1)⁻¹ := by
          field_simp
          linear_combination hv
        rw [this, inv_neg, inv_inv]
      let C := C2 F
      let X : C.Obj := ⟨Code.v⟩
      obtain ⟨hs, hm, hf, hl, hr⟩ := concrete_pack C (D2 F) (C2_one F) (C2_v F)
        (F.inv τ) (by rw [hinv]; exact D2_loop F) (mI C X (F.neg F.one) e4) (F.neg F.one) rfl
      refine ⟨C, X, D2 F, mI C X (F.neg F.one) e4, C2_one F, C2_v F, hs, ?_, ?_⟩
      · have e : F.mul (F.inv τ) (F.inv τ) = (1 + 1) + (1 + 1) := by
          rw [hinv]; show (-((1 : K) + 1)) * (-((1 : K) + 1)) = _; ring
        rw [e] at hm; exact @hm
      · intro s hs'
        have hs1 : s = F.neg F.one := by
          rcases hs' with ⟨-, h⟩ | ⟨h, -⟩
          · exact absurd hneg (fun h' => o_not_lt_self_neg F h' h)
          · exact h
        subst hs1
        have einv : F.mul (F.inv (F.neg F.one)) (F.inv τ) = F.mul (F.neg F.one) (F.inv τ) := by
          show (-1 : K)⁻¹ * τ⁻¹ = -1 * τ⁻¹; norm_num
        have e2 : F.mul (F.neg F.one) (F.inv τ) = F.add F.one F.one := by
          rw [hinv]; show (-1 : K) * (-((1 : K) + 1)) = 1 + 1; ring
        rw [einv] at hr
        refine ⟨Or.inr ⟨rfl, ?_⟩, hf, hl, hr, ?_⟩
        · rw [hinv]; exact o_neg_of_pos F h2
        · rw [e2]; exact h2
    · exfalso
      rw [hz] at hτ'
      have h0 : ((1 : K) + 1 + (1 + 1)) * (0 * 0) = 1 := hτ'
      simp at h0
    · -- τ = 1/2
      have hττ : F.lt F.zero (F.add τ τ) := by
        have h := F.add_lt_add_left F.zero τ τ hpos
        have e : F.add τ F.zero = τ := by rw [F.add_comm, F.zero_add]
        rw [e] at h
        exact F.lt_trans hpos h
      have hv : τ + τ = 1 := by
        rcases mul_eq_zero.1 hfac with h | h
        · linear_combination h
        · exfalso
          have e : F.add τ τ = F.neg F.one := by show τ + τ = -1; linear_combination h
          rw [e] at hττ
          exact o_not_lt_self_neg F (o_neg_of_pos F (o_zero_lt_one F)) hττ
      have hinv : F.inv τ = F.add F.one F.one := by
        show τ⁻¹ = (1 : K) + 1
        have : τ = (1 + 1)⁻¹ := by
          field_simp
          linear_combination hv
        rw [this, inv_inv]
      let C := C1 F
      let X : C.Obj := ⟨Code.v⟩
      obtain ⟨hs, hm, hf, hl, hr⟩ := concrete_pack C (D1 F) (C1_one F) (C1_v F)
        (F.inv τ) (by rw [hinv]; exact D1_loop F) (mI C X F.one e1) F.one rfl
      refine ⟨C, X, D1 F, mI C X F.one e1, C1_one F, C1_v F, hs, ?_, ?_⟩
      · have e : F.mul (F.inv τ) (F.inv τ) = (1 + 1) + (1 + 1) := by
          rw [hinv]; show ((1 : K) + 1) * ((1 : K) + 1) = _; ring
        rw [e] at hm; exact @hm
      · intro s hs'
        have hs1 : s = F.one := by
          rcases hs' with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · exact absurd hpos (fun h' => o_not_lt_self_neg F h h')
        subst hs1
        have einv : F.mul (F.inv F.one) (F.inv τ) = F.mul F.one (F.inv τ) := by
          show (1 : K)⁻¹ * τ⁻¹ = 1 * τ⁻¹; norm_num
        have e2 : F.mul F.one (F.inv τ) = F.add F.one F.one := by
          rw [hinv]; exact F.one_mul _
        rw [einv] at hr
        refine ⟨Or.inl ⟨rfl, ?_⟩, hf, hl, hr, ?_⟩
        · rw [hinv]; exact h2
        · rw [e2]; exact h2

end OMA.X195335

theorem OMA.solution : type_of% @OMA.S_mo_195335.main :=
  ⟨OMA.X195335.part1, OMA.X195335.part2, OMA.X195335.part3, OMA.X195335.part4⟩
