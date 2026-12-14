import OMAStatements.S_mo_281926
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

open OMA.S_mo_281926
open CategoryTheory MonoidalCategory

namespace OMA.P_mo_281926

universe u

def Ob (C : SymmMonCat.{u}) := C.Obj

instance (C : SymmMonCat.{u}) : Category.{u} (Ob C) where
  Hom := C.Hom
  id := C.id
  comp := C.comp
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.comp_assoc

instance (C : SymmMonCat.{u}) : MonoidalCategory (Ob C) where
  tensorObj := C.tensorObj
  whiskerLeft X _ _ f := C.tensorHom (C.id X) f
  whiskerRight {X₁ X₂} f Y := C.tensorHom f (C.id Y)
  tensorHom := C.tensorHom
  tensorUnit := C.unit
  associator X Y Z := ⟨C.assoc X Y Z, C.assocInv X Y Z, C.assoc_inv X Y Z, C.inv_assoc X Y Z⟩
  leftUnitor X := ⟨C.leftUnitor X, C.leftUnitorInv X, C.leftUnitor_inv X, C.inv_leftUnitor X⟩
  rightUnitor X := ⟨C.rightUnitor X, C.rightUnitorInv X, C.rightUnitor_inv X, C.inv_rightUnitor X⟩

  tensorHom_def f g := by
    change C.tensorHom f g = C.comp (C.tensorHom f (C.id _)) (C.tensorHom (C.id _) g)
    erw [C.tensor_comp, C.comp_id, C.id_comp]
  id_tensorHom_id := C.tensor_id
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := C.tensor_comp f₁ g₁ f₂ g₂
  whiskerLeft_id := C.tensor_id
  id_whiskerRight := C.tensor_id
  associator_naturality := C.assoc_nat
  leftUnitor_naturality := C.leftUnitor_nat
  rightUnitor_naturality := C.rightUnitor_nat
  pentagon := C.pentagon
  triangle := C.triangle

lemma snake (C : SymmMonCat.{u}) (X : C.Obj) (F : CommFrobeniusMonoid C X) :
      C.comp (C.rightUnitorInv X)
        (C.comp (C.tensorHom (C.id X) (frobCup F))
          (C.comp (C.assocInv X X X)
            (C.comp (C.tensorHom (frobCap F) (C.id X)) (C.leftUnitor X)))) = C.id X ∧
      C.comp (C.leftUnitorInv X)
        (C.comp (C.tensorHom (frobCup F) (C.id X))
          (C.comp (C.assoc X X X)
            (C.comp (C.tensorHom (C.id X) (frobCap F)) (C.rightUnitor X)))) = C.id X := by
  constructor
  · have h₁ : C.tensorHom (C.id X) (frobCup F) =
        C.comp (C.tensorHom (C.id X) F.eta) (C.tensorHom (C.id X) F.comul) := by
      rw [C.tensor_comp, C.id_comp]; rfl
    have h₂ : C.tensorHom (frobCap F) (C.id X) =
        C.comp (C.tensorHom F.mul (C.id X)) (C.tensorHom F.eps (C.id X)) := by
      rw [C.tensor_comp, C.id_comp]; rfl
    rw [h₁, h₂]
    calc
      _ = C.comp (C.comp (C.rightUnitorInv X) (C.tensorHom (C.id X) F.eta))
          (C.comp (C.comp (C.tensorHom (C.id X) F.comul)
            (C.comp (C.assocInv X X X) (C.tensorHom F.mul (C.id X))))
            (C.comp (C.tensorHom F.eps (C.id X)) (C.leftUnitor X))) := by simp only [C.comp_assoc]
      _ = C.id X := by
        rw [F.frobenius_left]
        calc
          _ = C.comp (C.comp (C.rightUnitorInv X) (C.comp (C.tensorHom (C.id X) F.eta) F.mul))
              (C.comp F.comul (C.comp (C.tensorHom F.eps (C.id X)) (C.leftUnitor X))) := by simp only [C.comp_assoc]
          _ = _ := by rw [F.mul_right_unit, C.id_comp, F.comul_left_counit]
  · have h₁ : C.tensorHom (frobCup F) (C.id X) =
        C.comp (C.tensorHom F.eta (C.id X)) (C.tensorHom F.comul (C.id X)) := by
      rw [C.tensor_comp, C.id_comp]; rfl
    have h₂ : C.tensorHom (C.id X) (frobCap F) =
        C.comp (C.tensorHom (C.id X) F.mul) (C.tensorHom (C.id X) F.eps) := by
      rw [C.tensor_comp, C.id_comp]; rfl
    rw [h₁, h₂]
    calc
      _ = C.comp (C.comp (C.leftUnitorInv X) (C.tensorHom F.eta (C.id X)))
          (C.comp (C.comp (C.tensorHom F.comul (C.id X))
            (C.comp (C.assoc X X X) (C.tensorHom (C.id X) F.mul)))
            (C.comp (C.tensorHom (C.id X) F.eps) (C.rightUnitor X))) := by simp only [C.comp_assoc]
      _ = C.id X := by
        rw [F.frobenius_right]
        calc
          _ = C.comp (C.comp (C.leftUnitorInv X) (C.comp (C.tensorHom F.eta (C.id X)) F.mul))
              (C.comp F.comul (C.comp (C.tensorHom (C.id X) F.eps) (C.rightUnitor X))) := by simp only [C.comp_assoc]
          _ = _ := by rw [F.mul_left_unit, C.id_comp, F.comul_right_counit]

def pairing (C : SymmMonCat.{u}) (X : Ob C) (F : CommFrobeniusMonoid C X) : ExactPairing X X where
  coevaluation' := frobCup F
  evaluation' := frobCap F
  coevaluation_evaluation' := by
    have h := (snake C X F).1
    change (ρ_ X).inv ≫ X ◁ frobCup F ≫ (α_ X X X).inv ≫ frobCap F ▷ X ≫ (λ_ X).hom = 𝟙 X at h
    have hh := (Iso.inv_comp_eq _).mp h
    apply (Iso.comp_inv_eq (λ_ X).symm).mp
    simpa only [Category.assoc, Category.comp_id, Iso.symm_inv] using hh
  evaluation_coevaluation' := by
    have h := (snake C X F).2
    change (λ_ X).inv ≫ frobCup F ▷ X ≫ (α_ X X X).hom ≫ X ◁ frobCap F ≫ (ρ_ X).hom = 𝟙 X at h
    have hh := (Iso.inv_comp_eq _).mp h
    apply (Iso.comp_inv_eq (ρ_ X).symm).mp
    simpa only [Category.assoc, Category.comp_id, Iso.symm_inv] using hh

def dual (C : SymmMonCat.{u}) (X : Ob C) (F : CommFrobeniusMonoid C X) : HasRightDual X where
  rightDual := X
  exact := pairing C X F

lemma mate_eq (C : SymmMonCat.{u}) (X Y : Ob C)
    (FX : CommFrobeniusMonoid C X) (FY : CommFrobeniusMonoid C Y) (f : C.Hom X Y) :
    @rightAdjointMate (Ob C) _ _ X Y (dual C X FX) (dual C Y FY) f = frobTranspose FX FY f := by
  change C.comp (C.rightUnitorInv Y)
    (C.comp (C.tensorHom (C.id Y) (frobCup FX))
      (C.comp (C.tensorHom (C.id Y) (C.tensorHom f (C.id X)))
        (C.comp (C.assocInv Y Y X) (C.comp (C.tensorHom (frobCap FY) (C.id X)) (C.leftUnitor X))))) = _
  unfold frobTranspose
  erw [← C.comp_assoc (C.tensorHom (C.id Y) (frobCup FX)),
    C.tensor_comp, C.id_comp]

lemma mate_cap (C : SymmMonCat.{u}) (X Y : Ob C)
    (FX : CommFrobeniusMonoid C X) (FY : CommFrobeniusMonoid C Y) (f : C.Hom X Y) :
    C.comp (C.tensorHom (frobTranspose FX FY f) (C.id X)) (frobCap FX) =
      C.comp (C.tensorHom (C.id Y) f) (frobCap FY) := by
  letI : HasRightDual X := dual C X FX
  letI : HasRightDual Y := dual C Y FY
  have h := rightAdjointMate_comp_evaluation (C := Ob C) f
  change C.comp (C.tensorHom (@rightAdjointMate (Ob C) _ _ X Y (dual C X FX) (dual C Y FY) f) (C.id X)) (frobCap FX) = _ at h
  rw [mate_eq] at h
  exact h

lemma cap_inj (C : SymmMonCat.{u}) (X Y : Ob C) (FX : CommFrobeniusMonoid C X)
    (f g : C.Hom Y X)
    (h : C.comp (C.tensorHom f (C.id X)) (frobCap FX) =
      C.comp (C.tensorHom g (C.id X)) (frobCap FX)) : f = g := by
  letI : ExactPairing X X := pairing C X FX
  have hh : (tensorRightHomEquiv Y X X (𝟙_ (Ob C))).symm (f ≫ (λ_ X).inv) =
      (tensorRightHomEquiv Y X X (𝟙_ (Ob C))).symm (g ≫ (λ_ X).inv) := by
    dsimp [tensorRightHomEquiv]
    simp only [comp_whiskerRight, Category.assoc]
    have hh' : (λ_ X).inv ▷ X ≫ (α_ (𝟙_ (Ob C)) X X).hom ≫ 𝟙_ (Ob C) ◁ ExactPairing.evaluation X X ≫ (ρ_ (𝟙_ (Ob C))).hom =
      ExactPairing.evaluation X X := by monoidal
    rw [hh']
    exact h
  have hfg := (tensorRightHomEquiv Y X X (𝟙_ (Ob C))).symm.injective hh
  exact (cancel_mono (λ_ X).inv).mp hfg

lemma flip_cap (C : SymmMonCat.{u}) (X Y : C.Obj) (FY : CommFrobeniusMonoid C Y)
    (f : C.Hom X Y) :
    C.comp (C.swap X Y) (C.comp (C.tensorHom (C.id Y) f) (frobCap FY)) =
      C.comp (C.tensorHom f (C.id Y)) (frobCap FY) := by
  rw [← C.comp_assoc, ← C.swap_nat, C.comp_assoc]
  unfold frobCap
  rw [← C.comp_assoc (C.swap Y Y), FY.mul_comm]

lemma transpose_props (C : SymmMonCat.{u}) (X Y Z : Ob C)
    (FX : CommFrobeniusMonoid C X) (FY : CommFrobeniusMonoid C Y)
    (FZ : CommFrobeniusMonoid C Z) (f : C.Hom X Y) (g : C.Hom Y Z) :
    frobTranspose FX FX (C.id X) = C.id X ∧
      frobTranspose FX FZ (C.comp f g) =
        C.comp (frobTranspose FY FZ g) (frobTranspose FX FY f) ∧
      frobTranspose FY FX (frobTranspose FX FY f) = f := by
  letI : HasRightDual X := dual C X FX
  letI : HasRightDual Y := dual C Y FY
  letI : HasRightDual Z := dual C Z FZ
  refine ⟨?_, ?_, ?_⟩
  · rw [← mate_eq C X X FX FX]
    exact rightAdjointMate_id (C := Ob C) (X := X)
  · rw [← mate_eq C X Z FX FZ, ← mate_eq C Y Z FY FZ, ← mate_eq C X Y FX FY]
    exact comp_rightAdjointMate (C := Ob C) (f := f) (g := g)
  · apply cap_inj C Y X FY
    rw [mate_cap]
    have h := congrArg (C.comp (C.swap X Y)) (mate_cap C X Y FX FY f)
    rw [flip_cap C X Y FY f] at h
    have hh := congrArg (C.comp (C.swap X Y)) (flip_cap C Y X FX (frobTranspose FX FY f))
    erw [← C.comp_assoc, C.swap_swap X Y, C.id_comp] at hh
    exact hh.trans h

lemma collapse (C : SymmMonCat.{u}) (X : Ob C) (F : CommFrobeniusMonoid C X)
    (h : IsCausalMul F) : C.comp F.eps F.eta = C.id X := by
  let e : X ⟶ 𝟙_ (Ob C) := F.eps
  let c : 𝟙_ (Ob C) ⟶ X ⊗ X := frobCup F
  let d : X ⊗ X ⟶ 𝟙_ (Ob C) := frobCap F
  have hd : d = (e ⊗ₘ e) ≫ (λ_ (𝟙_ (Ob C))).hom := h
  have hs : (ρ_ X).inv ≫ X ◁ c ≫ (α_ X X X).inv ≫ d ▷ X ≫ (λ_ X).hom = 𝟙 X := (snake C X F).1
  have hc : c ≫ e ▷ X ≫ (λ_ X).hom = F.eta := by
    change C.comp (frobCup F) (C.comp (C.tensorHom F.eps (C.id X)) (C.leftUnitor X)) = F.eta
    unfold frobCup
    erw [C.comp_assoc, F.comul_left_counit, C.comp_id]
  change e ≫ F.eta = 𝟙 X
  symm
  calc
    _ = (ρ_ X).inv ≫ X ◁ c ≫ (α_ X X X).inv ≫ d ▷ X ≫ (λ_ X).hom := hs.symm
    _ = 𝟙 X ⊗≫ X ◁ c ⊗≫ (e ▷ (X ⊗ X)) ⊗≫ (𝟙_ (Ob C)) ◁ (e ▷ X) ⊗≫ 𝟙 X := by
      rw [hd, tensorHom_def, comp_whiskerRight, comp_whiskerRight]
      monoidal
    _ = 𝟙 X ⊗≫ (X ◁ c ≫ e ▷ (X ⊗ X)) ⊗≫ (𝟙_ (Ob C)) ◁ (e ▷ X) ⊗≫ 𝟙 X := by monoidal
    _ = 𝟙 X ⊗≫ (e ▷ (𝟙_ (Ob C)) ≫ (𝟙_ (Ob C)) ◁ c) ⊗≫ (𝟙_ (Ob C)) ◁ (e ▷ X) ⊗≫ 𝟙 X := by
      rw [whisker_exchange]
    _ = e ⊗≫ c ⊗≫ e ▷ X ⊗≫ 𝟙 X := by monoidal
    _ = e ≫ F.eta := by rw [← hc]; monoidal

def relF (X : Type u) : CommFrobeniusMonoid relCat.{u} X where
  mul p x := p.1 = x ∧ p.2 = x
  eta _ _ := True
  comul x p := x = p.1 ∧ x = p.2
  eps _ _ := True
  mul_comm := by funext ⟨a,b⟩ x; apply propext; simp [relCat, and_comm]
  mul_left_unit := by funext x y; apply propext; simp [relCat]
  mul_right_unit := by funext x y; apply propext; simp [relCat]
  comul_comm := by funext x ⟨a,b⟩; apply propext; simp [relCat, and_comm]
  comul_left_counit := by funext x y; apply propext; simp [relCat]
  comul_right_counit := by funext x y; apply propext; simp [relCat]
  frobenius_left := by funext ⟨a,b⟩ ⟨x,y⟩; apply propext; simp [relCat]; grind
  frobenius_right := by funext ⟨a,b⟩ ⟨x,y⟩; apply propext; simp [relCat]; grind

end OMA.P_mo_281926

open OMA.P_mo_281926

theorem OMA.solution : type_of% @OMA.S_mo_281926.main := by
  refine ⟨snake, transpose_props, ?_, ?_⟩
  · intro C X F h
    exact ⟨collapse C X F h, fun hh => ⟨collapse C X F h, hh⟩⟩
  · refine ⟨relF, ?_, ?_⟩
    · intro X
      funext x y
      apply propext
      simp [relCat, relF]
    · intro X Y R y x
      simp [frobTranspose, frobCup, frobCap, relCat, relF]
