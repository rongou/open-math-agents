import OMAStatements.S_mo_401859
import Mathlib

namespace OMA.P401859

open CategoryTheory CategoryTheory.Limits

section gen

variable {D : Type*} [Category D] [Preadditive D] [HasBinaryBiproducts D] {ι : Type*} (f : ι → D)

noncomputable def bic {a b c : ι} (e : f c ≅ f a ⊞ f b) : BinaryBicone (C := InducedCategory D f) a b where
  pt := c
  fst := InducedCategory.homMk (e.hom ≫ biprod.fst)
  snd := InducedCategory.homMk (e.hom ≫ biprod.snd)
  inl := InducedCategory.homMk (biprod.inl ≫ e.inv)
  inr := InducedCategory.homMk (biprod.inr ≫ e.inv)
  inl_fst := by ext; simp
  inl_snd := by ext; simp; rfl
  inr_fst := by ext; simp; rfl
  inr_snd := by ext; simp

noncomputable def bicLim {a b c : ι} (e : f c ≅ f a ⊞ f b) : (bic f e).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    ext
    simp only [bic]
    change (e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) + (e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv) = 𝟙 _
    simp only [Category.assoc, ← Preadditive.comp_add]
    rw [← Category.assoc biprod.fst, ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total]
    simp)

theorem hasBB (h : ∀ a b, ∃ c, Nonempty (f c ≅ f a ⊞ f b)) :
    HasBinaryBiproducts (InducedCategory D f) := by
  constructor
  intro a b
  obtain ⟨c, ⟨e⟩⟩ := h a b
  exact HasBinaryBiproduct.mk ⟨bic f e, bicLim f e⟩

theorem isoBB [HasBinaryBiproducts (InducedCategory D f)] {a b c : ι} (e : f c ≅ f a ⊞ f b) :
    Nonempty (@Iso (InducedCategory D f) _ c (biprod (C := InducedCategory D f) a b)) :=
  ⟨biprod.uniqueUpToIso (C := InducedCategory D f) a b (bicLim f e)⟩

end gen

abbrev V : Type := ℕ →₀ ℚ

noncomputable abbrev fB : Bool → ModuleCat.{0} ℚ
  | false => ModuleCat.of ℚ PUnit
  | true => ModuleCat.of ℚ V

noncomputable def swV : V ≃ₗ[ℚ] V × V :=
  (Finsupp.domLCongr Equiv.natSumNatEquivNat.symm).trans (Finsupp.sumFinsuppLEquivProdFinsupp ℚ)

theorem exB (a b : Bool) : Nonempty (fB (a || b) ≅ fB a ⊞ fB b) := by
  cases a <;> cases b
  · exact ⟨(LinearEquiv.ofSubsingleton (R := ℚ) PUnit (PUnit × PUnit)).toModuleIso.trans
      (ModuleCat.biprodIsoProd (fB false) (fB false)).symm⟩
  · exact ⟨(LinearEquiv.uniqueProd (R := ℚ) (M₂ := PUnit) (M := V)).symm.toModuleIso.trans
      (ModuleCat.biprodIsoProd (fB false) (fB true)).symm⟩
  · exact ⟨(LinearEquiv.prodUnique (R := ℚ) (M₂ := PUnit) (M := V)).symm.toModuleIso.trans
      (ModuleCat.biprodIsoProd (fB true) (fB false)).symm⟩
  · exact ⟨swV.toModuleIso.trans (ModuleCat.biprodIsoProd (fB true) (fB true)).symm⟩

abbrev B : Type := InducedCategory (ModuleCat.{0} ℚ) fB

def b0 : B := false
def b1 : B := true

instance : HasBinaryBiproducts B := hasBB fB (fun a b => ⟨_, exB a b⟩)

theorem zB : IsZero b0 := by
  rw [IsZero.iff_id_eq_zero]
  apply InducedCategory.hom_ext
  exact (ModuleCat.isZero_of_subsingleton (fB false)).eq_of_src _ _

theorem nzB : ¬ IsZero b1 := by
  intro h
  rw [IsZero.iff_id_eq_zero] at h
  have h2 := congrArg (fun g => InducedCategory.Hom.hom g) h
  have h3 : (𝟙 (fB true) : fB true ⟶ fB true) = 0 := h2
  have h4 := congrArg (fun g => (ModuleCat.Hom.hom g) (Finsupp.single 0 1 : V)) h3
  simp at h4

instance : HasZeroObject B := zB.hasZeroObject

theorem absorb (W : B) : Nonempty ((W ⊞ b1) ≅ b1) := by
  obtain ⟨e⟩ := exB W true
  have : (W || true) = true := by cases W <;> rfl
  rw [this] at e
  obtain ⟨e'⟩ := isoBB fB e
  exact ⟨e'.symm⟩

abbrev A : Type := InducedCategory B (fun _ : Unit => b0)

instance : HasBinaryBiproducts A :=
  hasBB (fun _ : Unit => b0) (fun _ _ => ⟨(), ⟨zB.iso ((biprod_isZero_iff _ _).2 ⟨zB, zB⟩)⟩⟩)

def a0 : A := ()

theorem zA (a : A) : IsZero a := by
  rw [IsZero.iff_id_eq_zero]
  apply InducedCategory.hom_ext
  exact zB.eq_of_src _ _

instance : HasZeroObject A := (zA a0).hasZeroObject

noncomputable abbrev FF : A ⥤ B := inducedFunctor _

theorem notHE (D : ChainComplex A ℤ) :
    IsEmpty (HomotopyEquiv ((HomologicalComplex.single B (ComplexShape.down ℤ) 0).obj b1)
      ((FF.mapHomologicalComplex _).obj D)) := by
  constructor
  intro e
  have hc := e.homotopyHomInvId.comm 0
  have hz : IsZero ((FF.mapHomologicalComplex (ComplexShape.down ℤ)).obj D |>.X 0) := zB
  have h1 : (e.hom ≫ e.inv).f 0 = 0 := by
    rw [HomologicalComplex.comp_f, hz.eq_of_src (e.inv.f 0) 0]; simp
  simp [h1, HomologicalComplex.single_obj_d] at hc
  apply nzB
  refine IsZero.of_iso ?_ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 b1).symm
  rw [IsZero.iff_id_eq_zero]
  exact hc.symm

theorem bij : Function.Bijective (OMA.S_mo_401859.K0Map FF) := by
  constructor
  · intro x y _
    induction x using Quotient.ind with | _ p => ?_
    induction y using Quotient.ind with | _ q => ?_
    obtain ⟨⟨⟩, ⟨⟩⟩ := p
    obtain ⟨⟨⟩, ⟨⟩⟩ := q
    rfl
  · intro y
    induction y using Quotient.ind with | _ p => ?_
    refine ⟨Quotient.mk _ (a0, a0), ?_⟩
    apply Quotient.sound
    obtain ⟨e1⟩ := absorb (FF.obj a0 ⊞ p.2)
    obtain ⟨e2⟩ := absorb (p.1 ⊞ FF.obj a0)
    exact ⟨b1, ⟨e1.trans e2.symm⟩⟩

end OMA.P401859

open CategoryTheory CategoryTheory.Limits OMA.P401859 in
theorem OMA.solution : type_of% @OMA.S_mo_401859.main := by
  have : HasFiniteProducts A := hasFiniteProducts_of_has_binary_and_terminal
  have : HasFiniteProducts B := hasFiniteProducts_of_has_binary_and_terminal
  have : HasFiniteBiproducts A := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasFiniteBiproducts B := HasFiniteBiproducts.of_hasFiniteProducts
  exact ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, FF, inferInstance,
    inferInstance, inferInstance, bij, _, notHE⟩
