import OMAStatements.S_mo_317153

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_317153

universe v u

section ReflectiveCategoryBasics

variable {C : Type u} [Category.{v} C]
  {L : ObjectProperty C} {a : C ⥤ L.FullSubcategory} (adj : a ⊣ L.ι)

include adj

lemma unit_nat {X Y : C} (f : X ⟶ Y) :
    f ≫ adj.unit.app Y = adj.unit.app X ≫ (a ⋙ L.ι).map f :=
  adj.unit.naturality f

/-- Explicit inverse to the counit component `adj.counit.app Y` for a full reflective subcategory. -/
noncomputable def counitInv (Y : L.FullSubcategory) : Y ⟶ a.obj (L.ι.obj Y) :=
  L.fullyFaithfulι.preimage (adj.unit.app (L.ι.obj Y))

lemma counitInv_comp_counit (Y : L.FullSubcategory) :
    counitInv adj Y ≫ adj.counit.app Y = 𝟙 Y := by
  apply L.fullyFaithfulι.map_injective
  rw [Functor.map_comp, CategoryTheory.Functor.map_id, counitInv, Functor.FullyFaithful.map_preimage]
  exact adj.right_triangle_components Y

lemma counit_comp_counitInv (Y : L.FullSubcategory) :
    adj.counit.app Y ≫ counitInv adj Y = 𝟙 (a.obj (L.ι.obj Y)) := by
  apply (adj.homEquiv (L.ι.obj Y) (a.obj (L.ι.obj Y))).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, L.ι.map_comp, counitInv,
    L.fullyFaithfulι.map_preimage, CategoryTheory.Functor.map_id, ← Category.assoc,
    adj.right_triangle_components Y, Category.id_comp]
  exact (Category.comp_id _).symm

lemma isIso_counit_app (Y : L.FullSubcategory) : IsIso (adj.counit.app Y) :=
  ⟨counitInv adj Y, counit_comp_counitInv adj Y, counitInv_comp_counit adj Y⟩

lemma isIso_unit_of_L {Y : C} (hY : L Y) : IsIso (adj.unit.app Y) := by
  let Y' : L.FullSubcategory := ⟨Y, hY⟩
  have h1 : adj.unit.app Y ≫ L.ι.map (adj.counit.app Y') = 𝟙 Y :=
    adj.right_triangle_components Y'
  have h2 : L.ι.map (adj.counit.app Y') ≫ adj.unit.app Y = 𝟙 ((a ⋙ L.ι).obj Y) := by
    calc L.ι.map (adj.counit.app Y') ≫ adj.unit.app Y
        = L.ι.map (adj.counit.app Y') ≫ L.ι.map (counitInv adj Y') := by
          rw [counitInv, L.fullyFaithfulι.map_preimage]; rfl
      _ = L.ι.map (adj.counit.app Y' ≫ counitInv adj Y') := (L.ι.map_comp _ _).symm
      _ = L.ι.map (𝟙 (a.obj (L.ι.obj Y'))) := by rw [counit_comp_counitInv adj Y']
      _ = 𝟙 ((a ⋙ L.ι).obj Y) := L.ι.map_id _
  exact ⟨L.ι.map (adj.counit.app Y'), h1, h2⟩

lemma isIso_map_unit (X : C) : IsIso ((a ⋙ L.ι).map (adj.unit.app X)) := by
  have : IsIso (adj.counit.app (a.obj X)) := isIso_counit_app adj (a.obj X)
  have htri : a.map (adj.unit.app X) ≫ adj.counit.app (a.obj X) = 𝟙 (a.obj X) :=
    adj.left_triangle_components X
  have : IsIso (a.map (adj.unit.app X)) := by
    refine ⟨adj.counit.app (a.obj X), htri, ?_⟩
    apply (cancel_mono (adj.counit.app (a.obj X))).mp
    rw [Category.assoc, htri]
    dsimp
    rw [Category.comp_id, Category.id_comp]
  exact Functor.map_isIso L.ι (a.map (adj.unit.app X))

lemma unit_factor {X Y : C} (hY : L Y) (g : X ⟶ Y) :
    ∃ h : (a ⋙ L.ι).obj X ⟶ Y, adj.unit.app X ≫ h = g := by
  let Y' : L.FullSubcategory := ⟨Y, hY⟩
  refine ⟨L.ι.map ((adj.homEquiv X Y').symm g), ?_⟩
  have h := (adj.homEquiv X Y').apply_symm_apply g
  rw [Adjunction.homEquiv_unit] at h
  exact h

lemma unit_ext {X Y : C} (hY : L Y) {h₁ h₂ : (a ⋙ L.ι).obj X ⟶ Y}
    (heq : adj.unit.app X ≫ h₁ = adj.unit.app X ≫ h₂) : h₁ = h₂ := by
  let Y' : L.FullSubcategory := ⟨Y, hY⟩
  have h1 : h₁ = L.ι.map (L.fullyFaithfulι.preimage (X := a.obj X) (Y := Y') h₁) :=
    (L.fullyFaithfulι.map_preimage (X := a.obj X) (Y := Y') h₁).symm
  have h2 : h₂ = L.ι.map (L.fullyFaithfulι.preimage (X := a.obj X) (Y := Y') h₂) :=
    (L.fullyFaithfulι.map_preimage (X := a.obj X) (Y := Y') h₂).symm
  rw [h1, h2]
  congr 1
  apply (adj.homEquiv X Y').injective
  simp only [Adjunction.homEquiv_unit, ← h1, ← h2]
  exact heq

lemma L_of_isIso_unit [L.IsClosedUnderIsomorphisms] {Y : C} [IsIso (adj.unit.app Y)] : L Y :=
  L.prop_of_iso (asIso (adj.unit.app Y)).symm (a.obj Y).property

end ReflectiveCategoryBasics

section ReflectiveAbelianBasics

variable {C : Type u} [Category.{v} C] [Abelian C]
  {L : ObjectProperty C} {a : C ⥤ L.FullSubcategory} (adj : a ⊣ L.ι)

include adj

lemma reflector_map_zero (X Y : C) : (a ⋙ L.ι).map (0 : X ⟶ Y) = 0 := by
  apply unit_ext adj (a.obj Y).property
  rw [← unit_nat adj (0 : X ⟶ Y), Limits.zero_comp, Limits.comp_zero]

lemma hom_eq_zero_of_S_L {X Y : C} (hX : ReflectorKernel L a X) (hY : L Y) (f : X ⟶ Y) :
    f = 0 := by
  obtain ⟨h, hh⟩ := unit_factor adj hY f
  rw [← hh, hX.eq_of_tgt (adj.unit.app X) 0, Limits.zero_comp]

lemma S_of_epi {B D : C} (g : B ⟶ D) [Epi g] (hB : ReflectorKernel L a B) :
    ReflectorKernel L a D := by
  change IsZero ((a ⋙ L.ι).obj D)
  rw [IsZero.iff_id_eq_zero]
  apply unit_ext adj (a.obj D).property
  rw [Category.comp_id, Limits.comp_zero]
  apply (cancel_epi g).mp
  rw [Limits.comp_zero, unit_nat adj g, hB.eq_of_tgt (adj.unit.app B) 0, Limits.zero_comp]

lemma S_cokernel_unit (X : C) : ReflectorKernel L a (cokernel (adj.unit.app X)) := by
  change IsZero ((a ⋙ L.ι).obj (cokernel (adj.unit.app X)))
  rw [IsZero.iff_id_eq_zero]
  apply unit_ext adj (a.obj (cokernel (adj.unit.app X))).property
  rw [Category.comp_id, Limits.comp_zero]
  apply (cancel_epi (cokernel.π (adj.unit.app X))).mp
  rw [Limits.comp_zero, unit_nat adj (cokernel.π (adj.unit.app X))]
  have : IsIso ((a ⋙ L.ι).map (adj.unit.app X)) := isIso_map_unit adj X
  have hcomp : (a ⋙ L.ι).map (adj.unit.app X) ≫
      (a ⋙ L.ι).map (cokernel.π (adj.unit.app X)) = 0 := by
    rw [← Functor.map_comp, cokernel.condition, reflector_map_zero adj]
  have hzero : (a ⋙ L.ι).map (cokernel.π (adj.unit.app X)) = 0 := by
    apply (cancel_epi ((a ⋙ L.ι).map (adj.unit.app X))).mp
    rw [hcomp, Limits.comp_zero]
  rw [hzero, Limits.comp_zero]

lemma L_kernel [L.IsClosedUnderIsomorphisms] {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) (hY₁ : L Y₁) (hY₂ : L Y₂) :
    L (kernel f) := by
  obtain ⟨h, hh⟩ := unit_factor adj hY₁ (kernel.ι f)
  have hhf : h ≫ f = 0 := by
    apply unit_ext adj hY₂
    rw [← Category.assoc, hh, kernel.condition, Limits.comp_zero]
  let r : (a ⋙ L.ι).obj (kernel f) ⟶ kernel f := kernel.lift f h hhf
  have h1 : adj.unit.app (kernel f) ≫ r = 𝟙 (kernel f) := by
    apply (cancel_mono (kernel.ι f)).mp
    rw [Category.assoc, kernel.lift_ι, hh]
    exact (Category.id_comp (kernel.ι f)).symm
  have h2 : r ≫ adj.unit.app (kernel f) = 𝟙 ((a ⋙ L.ι).obj (kernel f)) := by
    apply unit_ext adj (a.obj (kernel f)).property
    rw [← Category.assoc, h1]
    dsimp
    rw [Category.id_comp, Category.comp_id]
  have : IsIso (adj.unit.app (kernel f)) := ⟨r, h1, h2⟩
  exact L_of_isIso_unit adj

end ReflectiveAbelianBasics

section ForwardDirection

variable {C : Type u} [Category.{v} C] [Abelian C]
  {L : ObjectProperty C} {a : C ⥤ L.FullSubcategory} (adj : a ⊣ L.ι)

include adj

lemma isLimit_map_kernel {A B D : C} (u : A ⟶ B) (p : B ⟶ D) (hup : IsKernelOf u p)
    (hpres : PreservesLimit (parallelPair p 0) (a ⋙ L.ι)) :
    IsKernelOf ((a ⋙ L.ι).map u) ((a ⋙ L.ι).map p) := by
  obtain ⟨w, ⟨hl⟩⟩ := hup
  have hw : (a ⋙ L.ι).map u ≫ (a ⋙ L.ι).map p = 0 := by
    rw [← Functor.map_comp, w, reflector_map_zero adj]
  refine ⟨hw, ⟨?_⟩⟩
  let c := (a ⋙ L.ι).mapCone (KernelFork.ofι u w)
  have hc : IsLimit c := isLimitOfPreserves (a ⋙ L.ι) hl
  let e_diag : parallelPair p 0 ⋙ (a ⋙ L.ι) ≅ parallelPair ((a ⋙ L.ι).map p) 0 :=
    parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp)
      (by dsimp; rw [Category.comp_id, Category.id_comp]; exact reflector_map_zero adj B D)
  refine IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv e_diag c).symm hc)
    (Cone.ext (Iso.refl _) ?_)
  rintro ⟨_ | _⟩
  · change (a ⋙ L.ι).map u ≫ 𝟙 _ = 𝟙 _ ≫ (a ⋙ L.ι).map u
    rw [Category.comp_id, Category.id_comp]
  · change (a ⋙ L.ι).map (u ≫ p) ≫ 𝟙 _ = 𝟙 _ ≫ ((a ⋙ L.ι).map u ≫ (a ⋙ L.ι).map p)
    rw [Category.comp_id, Category.id_comp, Functor.map_comp]

lemma mono_map_of_preserves_kernels
    (hK : ∀ {X Y : C} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) (a ⋙ L.ι))
    {A B : C} (f : A ⟶ B) [Mono f] : Mono ((a ⋙ L.ι).map f) := by
  have hker : IsKernelOf (kernel.ι f) f := ⟨kernel.condition f, ⟨kernelIsKernel f⟩⟩
  obtain ⟨w, ⟨hl⟩⟩ := isLimit_map_kernel adj (kernel.ι f) f hker (hK f)
  have hι0 : (a ⋙ L.ι).map (kernel.ι f) = 0 := by
    have hk0 : kernel.ι f = 0 := by
      apply (cancel_mono f).mp
      rw [kernel.condition, Limits.zero_comp]
    rw [hk0, reflector_map_zero adj]
  refine ⟨fun {Z} g₁ g₂ h => ?_⟩
  rw [← sub_eq_zero]
  have hsub : (g₁ - g₂) ≫ (a ⋙ L.ι).map f = 0 := by
    rw [Preadditive.sub_comp, h, sub_self]
  let l : Z ⟶ (a ⋙ L.ι).obj (kernel f) := hl.lift (KernelFork.ofι (g₁ - g₂) hsub)
  have hfac : l ≫ (a ⋙ L.ι).map (kernel.ι f) = g₁ - g₂ :=
    hl.fac (KernelFork.ofι (g₁ - g₂) hsub) WalkingParallelPair.zero
  rw [hι0, Limits.comp_zero] at hfac
  exact hfac.symm

omit adj in
lemma isIso_of_isKernelOf_zero {A B D : C} (u : A ⟶ B) (p : B ⟶ D)
    (hup : IsKernelOf u p) (hp : p = 0) : IsIso u := by
  obtain ⟨w, ⟨hl⟩⟩ := hup
  have h0 : 𝟙 B ≫ p = 0 := by rw [hp, Limits.comp_zero]
  let r : B ⟶ A := hl.lift (KernelFork.ofι (𝟙 B) h0)
  have hru : r ≫ u = 𝟙 B := hl.fac (KernelFork.ofι (𝟙 B) h0) WalkingParallelPair.zero
  have hur : u ≫ r = 𝟙 A := by
    apply Fork.IsLimit.hom_ext hl
    rw [Category.assoc, KernelFork.ι_ofι, hru, Category.comp_id, Category.id_comp]
  exact ⟨r, hur, hru⟩

lemma forward_direction [L.IsClosedUnderIsomorphisms]
    (hK : ∀ {X Y : C} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) (a ⋙ L.ι)) :
    IsSerreSubcategory (ReflectorKernel L a) ∧
    (∀ X : C, ReflectorKernel L a (kernel (adj.unit.app X))) ∧
    (∀ Y : C, L Y ↔ IsSClosed (ReflectorKernel L a) Y) := by
  have hSub : ∀ {A B : C} (f : A ⟶ B), Mono f →
      ReflectorKernel L a B → ReflectorKernel L a A := by
    intro A B f hf hB
    have : Mono f := hf
    have : Mono ((a ⋙ L.ι).map f) := mono_map_of_preserves_kernels adj hK f
    change IsZero ((a ⋙ L.ι).obj A)
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono ((a ⋙ L.ι).map f)).mp
    rw [Category.id_comp, Limits.zero_comp]
    exact hB.eq_of_tgt _ 0
  have hSerre : IsSerreSubcategory (ReflectorKernel L a) := by
    refine ⟨hSub, fun g hg hB => ?_, fun f g _ _ hfg hA hD => ?_⟩
    · have : Epi g := hg
      exact S_of_epi adj g hB
    · have hRf := isLimit_map_kernel adj f g hfg (hK g)
      have hRg0 : (a ⋙ L.ι).map g = 0 := hD.eq_of_tgt _ 0
      have : IsIso ((a ⋙ L.ι).map f) := isIso_of_isKernelOf_zero _ _ hRf hRg0
      exact IsZero.of_iso hA (asIso ((a ⋙ L.ι).map f)).symm
  have hKerUnit : ∀ X : C, ReflectorKernel L a (kernel (adj.unit.app X)) := by
    intro X
    have hker : IsKernelOf (kernel.ι (adj.unit.app X)) (adj.unit.app X) :=
      ⟨kernel.condition _, ⟨kernelIsKernel _⟩⟩
    obtain ⟨w, ⟨hl⟩⟩ := isLimit_map_kernel adj _ _ hker (hK (adj.unit.app X))
    have : IsIso ((a ⋙ L.ι).map (adj.unit.app X)) := isIso_map_unit adj X
    have hι0 : (a ⋙ L.ι).map (kernel.ι (adj.unit.app X)) = 0 := by
      apply (cancel_mono ((a ⋙ L.ι).map (adj.unit.app X))).mp
      rw [w, Limits.zero_comp]
    change IsZero ((a ⋙ L.ι).obj (kernel (adj.unit.app X)))
    rw [IsZero.iff_id_eq_zero]
    apply Fork.IsLimit.hom_ext hl
    rw [Category.id_comp, Limits.zero_comp, KernelFork.ι_ofι, hι0]
  refine ⟨hSerre, hKerUnit, fun Y => ⟨fun hY => ?_, fun hcl => ?_⟩⟩
  · refine ⟨fun X hX f => hom_eq_zero_of_S_L adj hX hY f, ?_⟩
    intro E X u p _ _ hup hX
    have hRu := isLimit_map_kernel adj u p hup (hK p)
    have hRp0 : (a ⋙ L.ι).map p = 0 := hX.eq_of_tgt _ 0
    have : IsIso ((a ⋙ L.ι).map u) := isIso_of_isKernelOf_zero _ _ hRu hRp0
    have : IsIso (adj.unit.app Y) := isIso_unit_of_L adj hY
    refine ⟨⟨adj.unit.app E ≫ inv ((a ⋙ L.ι).map u) ≫ inv (adj.unit.app Y), ?_⟩⟩
    rw [← Category.assoc, ← Category.assoc, unit_nat adj u, Category.assoc, Category.assoc,
      ← Category.assoc ((a ⋙ L.ι).map u), IsIso.hom_inv_id, Category.id_comp, IsIso.hom_inv_id]
  · have hkerY : ReflectorKernel L a (kernel (adj.unit.app Y)) := hKerUnit Y
    have hι0 : kernel.ι (adj.unit.app Y) = 0 :=
      hcl.1 (kernel (adj.unit.app Y)) hkerY (kernel.ι (adj.unit.app Y))
    have : Mono (adj.unit.app Y) := by
      refine ⟨fun {Z} g₁ g₂ h => ?_⟩
      rw [← sub_eq_zero]
      have hsub : (g₁ - g₂) ≫ adj.unit.app Y = 0 := by
        rw [Preadditive.sub_comp, h, sub_self]
      have hfac := kernel.lift_ι (adj.unit.app Y) (g₁ - g₂) hsub
      rw [hι0, Limits.comp_zero] at hfac
      exact hfac.symm
    have hkern : IsKernelOf (adj.unit.app Y) (cokernel.π (adj.unit.app Y)) :=
      ⟨cokernel.condition _, ⟨Abelian.monoIsKernelOfCokernel
        (CokernelCofork.ofπ (cokernel.π (adj.unit.app Y)) (cokernel.condition _))
        (cokernelIsCokernel _)⟩⟩
    obtain ⟨⟨r, hr⟩⟩ := hcl.2 (adj.unit.app Y) (cokernel.π (adj.unit.app Y))
      inferInstance inferInstance hkern (S_cokernel_unit adj Y)
    have h2 : r ≫ adj.unit.app Y = 𝟙 ((a ⋙ L.ι).obj Y) := by
      apply unit_ext adj (a.obj Y).property
      rw [← Category.assoc, hr]
      dsimp
      rw [Category.id_comp, Category.comp_id]
    have : IsIso (adj.unit.app Y) := ⟨r, hr, h2⟩
    exact L_of_isIso_unit adj

end ForwardDirection

section BackwardDirection

variable {C : Type u} [Category.{v} C] [Abelian C]
  {L : ObjectProperty C} [L.IsClosedUnderIsomorphisms]
  {a : C ⥤ L.FullSubcategory} (adj : a ⊣ L.ι)

include adj

lemma mono_map_of_minimal
    (hSub : ∀ {A B : C} (f : A ⟶ B), Mono f →
      ReflectorKernel L a B → ReflectorKernel L a A)
    (hKerUnit : ∀ X : C, ReflectorKernel L a (kernel (adj.unit.app X)))
    {X₁ X₂ : C} (u : X₁ ⟶ X₂) [Mono u] : Mono ((a ⋙ L.ι).map u) := by
  let K := kernel ((a ⋙ L.ι).map u)
  let k : K ⟶ (a ⋙ L.ι).obj X₁ := kernel.ι ((a ⋙ L.ι).map u)
  have hLK : L K := L_kernel adj ((a ⋙ L.ι).map u) (a.obj X₁).property (a.obj X₂).property
  let P := pullback k (adj.unit.app X₁)
  let p₁ : P ⟶ K := pullback.fst k (adj.unit.app X₁)
  let p₂ : P ⟶ X₁ := pullback.snd k (adj.unit.app X₁)
  have hp2_mono : Mono p₂ := pullback.snd_of_mono
  have hp2u_zero : (p₂ ≫ u) ≫ adj.unit.app X₂ = 0 := by
    rw [Category.assoc, unit_nat adj u, ← Category.assoc, ← pullback.condition,
      Category.assoc, kernel.condition, Limits.comp_zero]
  let j : P ⟶ kernel (adj.unit.app X₂) := kernel.lift (adj.unit.app X₂) (p₂ ≫ u) hp2u_zero
  have hj_mono : Mono j := by
    have : Mono (p₂ ≫ u) := mono_comp p₂ u
    exact mono_of_mono_fac (kernel.lift_ι (adj.unit.app X₂) (p₂ ≫ u) hp2u_zero)
  have hSP : ReflectorKernel L a P := hSub j hj_mono (hKerUnit X₂)
  have hp1_zero : p₁ = 0 := hom_eq_zero_of_S_L adj hSP hLK p₁
  have hkcok_mono : Mono (k ≫ cokernel.π (adj.unit.app X₁)) := by
    refine ⟨fun {Z} g₁ g₂ h => ?_⟩
    rw [← sub_eq_zero]
    let z : Z ⟶ K := g₁ - g₂
    have hz : z ≫ k ≫ cokernel.π (adj.unit.app X₁) = 0 := by
      dsimp [z]
      rw [Preadditive.sub_comp, h, sub_self]
    have hzk : (z ≫ k) ≫ cokernel.π (adj.unit.app X₁) = 0 := by
      simpa [Category.assoc] using hz
    have h_im_cok : image.ι (adj.unit.app X₁) ≫ cokernel.π (adj.unit.app X₁) = 0 := by
      apply (cancel_epi (factorThruImage (adj.unit.app X₁))).mp
      rw [← Category.assoc, image.fac, cokernel.condition, Limits.comp_zero]
    let d1 := cokernel.desc (image.ι (adj.unit.app X₁)) (cokernel.π (adj.unit.app X₁)) h_im_cok
    have h_eta_cok : adj.unit.app X₁ ≫ cokernel.π (image.ι (adj.unit.app X₁)) = 0 := by
      calc adj.unit.app X₁ ≫ cokernel.π (image.ι (adj.unit.app X₁))
          = (factorThruImage (adj.unit.app X₁) ≫ image.ι (adj.unit.app X₁)) ≫
              cokernel.π (image.ι (adj.unit.app X₁)) := by rw [image.fac]
        _ = factorThruImage (adj.unit.app X₁) ≫
              (image.ι (adj.unit.app X₁) ≫ cokernel.π (image.ι (adj.unit.app X₁))) :=
            Category.assoc _ _ _
        _ = 0 := by rw [cokernel.condition, Limits.comp_zero]
    let d2 := cokernel.desc (adj.unit.app X₁) (cokernel.π (image.ι (adj.unit.app X₁))) h_eta_cok
    have hd12 : d1 ≫ d2 = 𝟙 _ := by
      apply coequalizer.hom_ext
      simp [d1, d2]
    have hzk_im : (z ≫ k) ≫ cokernel.π (image.ι (adj.unit.app X₁)) = 0 := by
      have h1 : (z ≫ k) ≫ cokernel.π (image.ι (adj.unit.app X₁)) ≫ d1 ≫ d2 = 0 := by
        rw [← Category.assoc (cokernel.π _), cokernel.π_desc, ← Category.assoc, hzk,
          Limits.zero_comp]
      simpa [hd12] using h1
    let z' : Z ⟶ image (adj.unit.app X₁) := Abelian.monoLift (image.ι (adj.unit.app X₁)) (z ≫ k) hzk_im
    have hz' : z' ≫ image.ι (adj.unit.app X₁) = z ≫ k :=
      Abelian.monoLift_comp (image.ι (adj.unit.app X₁)) (z ≫ k) hzk_im
    let W := pullback z' (factorThruImage (adj.unit.app X₁))
    let e : W ⟶ Z := pullback.fst z' (factorThruImage (adj.unit.app X₁))
    let w : W ⟶ X₁ := pullback.snd z' (factorThruImage (adj.unit.app X₁))
    have : Epi e := Abelian.epi_pullback_of_epi_g z' (factorThruImage (adj.unit.app X₁))
    have hcomm : (e ≫ z) ≫ k = w ≫ adj.unit.app X₁ := by
      rw [Category.assoc, ← hz', ← Category.assoc, pullback.condition, Category.assoc, image.fac]
    let t : W ⟶ P := pullback.lift (e ≫ z) w hcomm
    have ht : t ≫ p₁ = e ≫ z := pullback.lift_fst _ _ _
    rw [hp1_zero, Limits.comp_zero] at ht
    exact (cancel_epi e).mp (ht.symm.trans (Limits.comp_zero).symm)
  have hSK : ReflectorKernel L a K := hSub _ hkcok_mono (S_cokernel_unit adj X₁)
  have hk0 : k = 0 := hom_eq_zero_of_S_L adj hSK (a.obj X₁).property k
  refine ⟨fun {Z} g₁ g₂ h => ?_⟩
  rw [← sub_eq_zero]
  have hsub : (g₁ - g₂) ≫ (a ⋙ L.ι).map u = 0 := by
    rw [Preadditive.sub_comp, h, sub_self]
  have hfac : kernel.lift ((a ⋙ L.ι).map u) (g₁ - g₂) hsub ≫ k = g₁ - g₂ :=
    kernel.lift_ι ((a ⋙ L.ι).map u) (g₁ - g₂) hsub
  rw [hk0, Limits.comp_zero] at hfac
  exact hfac.symm

lemma preserves_kernels_of_minimal
    (hSub : ∀ {A B : C} (f : A ⟶ B), Mono f →
      ReflectorKernel L a B → ReflectorKernel L a A)
    (hKerUnit : ∀ X : C, ReflectorKernel L a (kernel (adj.unit.app X)))
    (hInj : ∀ Y : C, L Y → ∀ {E X : C} (u : Y ⟶ E) (p : E ⟶ X),
      Mono u → Epi p → IsKernelOf u p → ReflectorKernel L a X → Nonempty (SplitMono u))
    {X Y : C} (f : X ⟶ Y) : PreservesLimit (parallelPair f 0) (a ⋙ L.ι) := by
  let p : X ⟶ image f := factorThruImage f
  let m : image f ⟶ Y := image.ι f
  have hpm : p ≫ m = f := image.fac f
  have : Mono ((a ⋙ L.ι).map m) := mono_map_of_minimal adj hSub hKerUnit m
  have : Mono ((a ⋙ L.ι).map (kernel.ι f)) := mono_map_of_minimal adj hSub hKerUnit (kernel.ι f)
  let M := kernel ((a ⋙ L.ι).map f)
  let ιM : M ⟶ (a ⋙ L.ι).obj X := kernel.ι ((a ⋙ L.ι).map f)
  have hLM : L M := L_kernel adj ((a ⋙ L.ι).map f) (a.obj X).property (a.obj Y).property
  have hιMp : ιM ≫ (a ⋙ L.ι).map p = 0 := by
    apply (cancel_mono ((a ⋙ L.ι).map m)).mp
    rw [Category.assoc, ← Functor.map_comp, hpm, kernel.condition, Limits.zero_comp]
  have hRk_zero : (a ⋙ L.ι).map (kernel.ι f) ≫ (a ⋙ L.ι).map f = 0 := by
    rw [← Functor.map_comp, kernel.condition, reflector_map_zero adj]
  let t : (a ⋙ L.ι).obj (kernel f) ⟶ M := kernel.lift ((a ⋙ L.ι).map f) _ hRk_zero
  have ht_fac : t ≫ ιM = (a ⋙ L.ι).map (kernel.ι f) := kernel.lift_ι _ _ _
  have : Mono t := mono_of_mono_fac ht_fac
  let Q := cokernel t
  let w : M ⟶ Q := cokernel.π t
  let C' := cokernel ((a ⋙ L.ι).map (kernel.ι f))
  let q : (a ⋙ L.ι).obj X ⟶ C' := cokernel.π ((a ⋙ L.ι).map (kernel.ι f))
  have ht_ιMq : t ≫ (ιM ≫ q) = 0 := by
    rw [← Category.assoc, ht_fac, cokernel.condition]
  let j : Q ⟶ C' := cokernel.desc t (ιM ≫ q) ht_ιMq
  have hj_mono : Mono j := by
    refine ⟨fun {Z} g₁ g₂ h => ?_⟩
    rw [← sub_eq_zero]
    let z : Z ⟶ Q := g₁ - g₂
    have hz : z ≫ j = 0 := by
      dsimp [z]
      rw [Preadditive.sub_comp, h, sub_self]
    let W := pullback z w
    let e : W ⟶ Z := pullback.fst z w
    let mW : W ⟶ M := pullback.snd z w
    have : Epi e := Abelian.epi_pullback_of_epi_g z w
    have hmW_q : (mW ≫ ιM) ≫ q = 0 := by
      rw [Category.assoc, ← cokernel.π_desc t (ιM ≫ q) ht_ιMq, ← Category.assoc,
        ← pullback.condition, Category.assoc, hz, Limits.comp_zero]
    let uW : W ⟶ (a ⋙ L.ι).obj (kernel f) :=
      Abelian.monoLift ((a ⋙ L.ι).map (kernel.ι f)) (mW ≫ ιM) hmW_q
    have huW : uW ≫ t = mW := by
      apply (cancel_mono ιM).mp
      rw [Category.assoc, ht_fac]
      exact Abelian.monoLift_comp ((a ⋙ L.ι).map (kernel.ι f)) (mW ≫ ιM) hmW_q
    have hez : e ≫ z = 0 := by
      have hp : e ≫ z = mW ≫ w := pullback.condition
      rw [hp, ← huW, Category.assoc, cokernel.condition, Limits.comp_zero]
    exact (cancel_epi e).mp (hez.trans (Limits.comp_zero).symm)
  have hRkp : (a ⋙ L.ι).map (kernel.ι f) ≫ (a ⋙ L.ι).map p = 0 := by
    rw [← ht_fac, Category.assoc, hιMp, Limits.comp_zero]
  let r : C' ⟶ (a ⋙ L.ι).obj (image f) := cokernel.desc _ ((a ⋙ L.ι).map p) hRkp
  have hjr : j ≫ r = 0 := by
    apply (cancel_epi w).mp
    rw [← Category.assoc, cokernel.π_desc, Category.assoc, cokernel.π_desc, hιMp, Limits.comp_zero]
  have hkf_p : kernel.ι f ≫ p = 0 := by
    apply (cancel_mono m).mp
    rw [Category.assoc, hpm, kernel.condition, Limits.zero_comp]
  have hker_p : IsLimit (KernelFork.ofι (kernel.ι f) hkf_p) := by
    refine KernelFork.IsLimit.ofι _ _ (fun {T} s hs => kernel.lift f s (by
      rw [← hpm, ← Category.assoc, hs, Limits.zero_comp])) ?_ ?_
    · intro T s hs
      exact kernel.lift_ι f s _
    · intro T s _ l hl
      exact (cancel_mono (kernel.ι f)).mp (hl.trans (kernel.lift_ι f s _).symm)
  have hcok_p : IsColimit (CokernelCofork.ofπ p hkf_p) :=
    Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι f) hkf_p) hker_p
  have hxq_zero : kernel.ι f ≫ (adj.unit.app X ≫ q ≫ adj.unit.app C') = 0 := by
    rw [← Category.assoc, unit_nat adj (kernel.ι f), Category.assoc,
      ← Category.assoc ((a ⋙ L.ι).map (kernel.ι f)) q, cokernel.condition, Limits.zero_comp,
      Limits.comp_zero]
  let s₀ : image f ⟶ (a ⋙ L.ι).obj C' :=
    hcok_p.desc (CokernelCofork.ofπ (adj.unit.app X ≫ q ≫ adj.unit.app C') hxq_zero)
  have hs₀ : p ≫ s₀ = adj.unit.app X ≫ q ≫ adj.unit.app C' :=
    hcok_p.fac (CokernelCofork.ofπ _ hxq_zero) WalkingParallelPair.one
  obtain ⟨s, hs⟩ := unit_factor adj (a.obj C').property s₀
  have : IsIso (adj.unit.app ((a ⋙ L.ι).obj (image f))) :=
    isIso_unit_of_L adj (a.obj (image f)).property
  let s' : (a ⋙ L.ι).obj ((a ⋙ L.ι).obj (image f)) ⟶ (a ⋙ L.ι).obj C' :=
    inv (adj.unit.app ((a ⋙ L.ι).obj (image f))) ≫ s
  have hRr_s' : (a ⋙ L.ι).map r ≫ s' = 𝟙 ((a ⋙ L.ι).obj C') := by
    apply unit_ext adj (a.obj C').property
    rw [Category.comp_id]
    apply (cancel_epi q).mp
    apply unit_ext adj (a.obj C').property
    change adj.unit.app X ≫ q ≫ adj.unit.app C' ≫ (a ⋙ L.ι).map r ≫
        inv (adj.unit.app ((a ⋙ L.ι).obj (image f))) ≫ s =
      adj.unit.app X ≫ q ≫ adj.unit.app C'
    rw [← Category.assoc (adj.unit.app C'), ← unit_nat adj r, Category.assoc r,
      ← Category.assoc (adj.unit.app ((a ⋙ L.ι).obj (image f))), IsIso.hom_inv_id,
      Category.id_comp, ← Category.assoc q r, cokernel.π_desc, ← Category.assoc (adj.unit.app X),
      ← unit_nat adj p, Category.assoc p, hs, hs₀]
  have : Mono ((a ⋙ L.ι).map r) := mono_of_mono_fac hRr_s'
  have : Mono ((a ⋙ L.ι).map j) := mono_map_of_minimal adj hSub hKerUnit j
  have hSQ : ReflectorKernel L a Q := by
    change IsZero ((a ⋙ L.ι).obj Q)
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono ((a ⋙ L.ι).map j)).mp
    apply (cancel_mono ((a ⋙ L.ι).map r)).mp
    rw [Category.id_comp, Limits.zero_comp, Limits.zero_comp, ← Functor.map_comp, hjr,
      reflector_map_zero adj]
  have hkern_t : IsKernelOf t w :=
    ⟨cokernel.condition t, ⟨Abelian.monoIsKernelOfCokernel
      (CokernelCofork.ofπ w (cokernel.condition t)) (cokernelIsCokernel t)⟩⟩
  obtain ⟨⟨ret, hret⟩⟩ := hInj ((a ⋙ L.ι).obj (kernel f)) (a.obj (kernel f)).property
    t w inferInstance inferInstance hkern_t hSQ
  have hsec_zero : t ≫ (𝟙 M - ret ≫ t) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hret, Category.id_comp, sub_self]
  let sec : Q ⟶ M := cokernel.desc t (𝟙 M - ret ≫ t) hsec_zero
  have hsec0 : sec = 0 := hom_eq_zero_of_S_L adj hSQ hLM sec
  have hret_t : ret ≫ t = 𝟙 M := by
    have h1 : cokernel.π t ≫ sec = 𝟙 M - ret ≫ t := cokernel.π_desc t (𝟙 M - ret ≫ t) hsec_zero
    rw [hsec0, Limits.comp_zero] at h1
    exact (sub_eq_zero.mp h1.symm).symm
  have : IsIso t := ⟨ret, hret, hret_t⟩
  refine preservesLimit_of_preserves_limit_cone (limit.isLimit (parallelPair f 0)) ?_
  let e_diag : parallelPair ((a ⋙ L.ι).map f) 0 ≅ parallelPair f 0 ⋙ (a ⋙ L.ι) :=
    parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp)
      (by dsimp; rw [Category.comp_id, Category.id_comp]; exact (reflector_map_zero adj X Y).symm)
  have hlim_t : IsLimit (KernelFork.ofι ((a ⋙ L.ι).map (kernel.ι f)) hRk_zero) :=
    IsLimit.ofIsoLimit (kernelIsKernel ((a ⋙ L.ι).map f))
      (Fork.ext (asIso t).symm (by dsimp; rw [IsIso.inv_comp_eq]; exact ht_fac.symm))
  refine IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv e_diag _).symm hlim_t)
    (Cone.ext (Iso.refl _) ?_)
  rintro ⟨_ | _⟩
  · change (a ⋙ L.ι).map (kernel.ι f) ≫ 𝟙 _ = 𝟙 _ ≫ (a ⋙ L.ι).map (kernel.ι f)
    rw [Category.comp_id, Category.id_comp]
  · change ((a ⋙ L.ι).map (kernel.ι f) ≫ (a ⋙ L.ι).map f) ≫ 𝟙 _ =
      𝟙 _ ≫ (a ⋙ L.ι).map (limit.π (parallelPair f 0) WalkingParallelPair.one)
    rw [Category.comp_id, Category.id_comp, ← Functor.map_comp]
    congr 1
    exact limit.w (parallelPair f 0) WalkingParallelPairHom.left

end BackwardDirection

section Orthogonality

variable {C : Type u} [Category.{v} C] [Abelian C]
  {L : ObjectProperty C} [L.IsClosedUnderIsomorphisms]
  {a : C ⥤ L.FullSubcategory} (adj : a ⊣ L.ι)

include adj

lemma orthogonality_iff
    (hK : ∀ {X Y : C} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) (a ⋙ L.ι))
    (Y : C) :
    L Y ↔ ∀ {A B : C} (f : A ⟶ B),
      ReflectorKernel L a (kernel f) → ReflectorKernel L a (cokernel f) →
      Function.Bijective (fun g : B ⟶ Y => f ≫ g) := by
  have hfwd := forward_direction adj hK
  constructor
  · intro hY A B f hker hcok
    have hRf_iso : IsIso ((a ⋙ L.ι).map f) := by
      let p : A ⟶ image f := factorThruImage f
      let m : image f ⟶ B := image.ι f
      have hpm : p ≫ m = f := image.fac f
      have hkf_p : kernel.ι f ≫ p = 0 := by
        apply (cancel_mono m).mp
        rw [Category.assoc, hpm, kernel.condition, Limits.zero_comp]
      have hker_p : IsKernelOf (kernel.ι f) p := by
        refine ⟨hkf_p, ⟨KernelFork.IsLimit.ofι _ _ (fun {T} s hs => kernel.lift f s (by
          rw [← hpm, ← Category.assoc, hs, Limits.zero_comp])) ?_ ?_⟩⟩
        · intro T s hs
          exact kernel.lift_ι f s _
        · intro T s _ l hl
          exact (cancel_mono (kernel.ι f)).mp (hl.trans (kernel.lift_ι f s _).symm)
      have : Mono ((a ⋙ L.ι).map m) := mono_map_of_preserves_kernels adj hK m
      have : Mono ((a ⋙ L.ι).map p) := by
        obtain ⟨w, ⟨hl⟩⟩ := isLimit_map_kernel adj (kernel.ι f) p hker_p (hK p)
        have hι0 : (a ⋙ L.ι).map (kernel.ι f) = 0 := hker.eq_of_src _ 0
        refine ⟨fun {Z} g₁ g₂ h => ?_⟩
        rw [← sub_eq_zero]
        have hsub : (g₁ - g₂) ≫ (a ⋙ L.ι).map p = 0 := by
          rw [Preadditive.sub_comp, h, sub_self]
        let l : Z ⟶ (a ⋙ L.ι).obj (kernel f) := hl.lift (KernelFork.ofι (g₁ - g₂) hsub)
        have hfac : l ≫ (a ⋙ L.ι).map (kernel.ι f) = g₁ - g₂ :=
          hl.fac (KernelFork.ofι (g₁ - g₂) hsub) WalkingParallelPair.zero
        rw [hι0, Limits.comp_zero] at hfac
        exact hfac.symm
      have : Mono ((a ⋙ L.ι).map f) := by
        rw [← hpm, Functor.map_comp]
        exact mono_comp _ _
      have hRf_cok_zero : ReflectorKernel L a (cokernel ((a ⋙ L.ι).map f)) := by
        change IsZero ((a ⋙ L.ι).obj (cokernel ((a ⋙ L.ι).map f)))
        rw [IsZero.iff_id_eq_zero]
        apply unit_ext adj (a.obj _).property
        rw [Category.comp_id, Limits.comp_zero]
        apply (cancel_epi (cokernel.π ((a ⋙ L.ι).map f))).mp
        rw [Limits.comp_zero]
        apply unit_ext adj (a.obj _).property
        rw [Limits.comp_zero]
        let d : cokernel f ⟶ (a ⋙ L.ι).obj (cokernel ((a ⋙ L.ι).map f)) :=
          cokernel.desc f (adj.unit.app B ≫ cokernel.π ((a ⋙ L.ι).map f) ≫
            adj.unit.app (cokernel ((a ⋙ L.ι).map f))) (by
              rw [← Category.assoc, unit_nat adj f,
                Category.assoc, ← Category.assoc ((a ⋙ L.ι).map f), cokernel.condition,
                Limits.zero_comp, Limits.comp_zero])
        have hcomp : adj.unit.app B ≫ cokernel.π ((a ⋙ L.ι).map f) ≫
            adj.unit.app (cokernel ((a ⋙ L.ι).map f)) = cokernel.π f ≫ d := by
          rw [cokernel.π_desc]
        rw [hcomp, hom_eq_zero_of_S_L adj hcok (a.obj _).property d, Limits.comp_zero]
      have hkern_Rf : IsKernelOf ((a ⋙ L.ι).map f) (cokernel.π ((a ⋙ L.ι).map f)) :=
        ⟨cokernel.condition _, ⟨Abelian.monoIsKernelOfCokernel
          (CokernelCofork.ofπ (cokernel.π ((a ⋙ L.ι).map f)) (cokernel.condition _))
          (cokernelIsCokernel _)⟩⟩
      obtain ⟨⟨ret, hret⟩⟩ := (hfwd.2.2 _ |>.mp (a.obj A).property).2
        ((a ⋙ L.ι).map f) (cokernel.π ((a ⋙ L.ι).map f))
        inferInstance inferInstance hkern_Rf hRf_cok_zero
      have hsec_zero : (a ⋙ L.ι).map f ≫ (𝟙 _ - ret ≫ (a ⋙ L.ι).map f) = 0 := by
        rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hret]
        dsimp
        rw [Category.id_comp, sub_self]
      let sec : cokernel ((a ⋙ L.ι).map f) ⟶ (a ⋙ L.ι).obj B :=
        cokernel.desc _ (𝟙 _ - ret ≫ (a ⋙ L.ι).map f) hsec_zero
      have hsec0 : sec = 0 := hom_eq_zero_of_S_L adj hRf_cok_zero (a.obj B).property sec
      have hret_f : ret ≫ (a ⋙ L.ι).map f = 𝟙 _ := by
        have h1 : cokernel.π ((a ⋙ L.ι).map f) ≫ sec = 𝟙 _ - ret ≫ (a ⋙ L.ι).map f :=
          cokernel.π_desc ((a ⋙ L.ι).map f) (𝟙 _ - ret ≫ (a ⋙ L.ι).map f) hsec_zero
        rw [hsec0, Limits.comp_zero] at h1
        exact (sub_eq_zero.mp h1.symm).symm
      exact ⟨ret, hret, hret_f⟩
    constructor
    · intro g₁ g₂ hg
      dsimp at hg
      obtain ⟨h₁, hh₁⟩ := unit_factor adj hY g₁
      obtain ⟨h₂, hh₂⟩ := unit_factor adj hY g₂
      rw [← hh₁, ← hh₂]
      congr 1
      apply (cancel_epi ((a ⋙ L.ι).map f)).mp
      apply unit_ext adj hY
      rw [← Category.assoc, ← Category.assoc, ← unit_nat adj f, Category.assoc, Category.assoc,
        hh₁, hh₂, hg]
    · intro g
      obtain ⟨h, hh⟩ := unit_factor adj hY g
      refine ⟨adj.unit.app B ≫ inv ((a ⋙ L.ι).map f) ≫ h, ?_⟩
      change f ≫ adj.unit.app B ≫ inv ((a ⋙ L.ι).map f) ≫ h = g
      rw [← Category.assoc, unit_nat adj f, Category.assoc, ← Category.assoc ((a ⋙ L.ι).map f),
        IsIso.hom_inv_id, Category.id_comp, hh]
  · intro horth
    have hbij := horth (adj.unit.app Y) (hfwd.2.1 Y) (S_cokernel_unit adj Y)
    obtain ⟨r, hr⟩ := hbij.2 (𝟙 Y)
    dsimp at hr
    have h2 : r ≫ adj.unit.app Y = 𝟙 ((a ⋙ L.ι).obj Y) := by
      apply unit_ext adj (a.obj Y).property
      rw [← Category.assoc, hr]
      dsimp
      rw [Category.id_comp, Category.comp_id]
    have : IsIso (adj.unit.app Y) := ⟨r, hr, h2⟩
    exact L_of_isIso_unit adj

end Orthogonality

end OMA.S_mo_317153

theorem OMA.solution : type_of% @OMA.S_mo_317153.main := by
  intro C _ _ L _ a adj
  refine ⟨⟨OMA.S_mo_317153.forward_direction adj, ?_⟩,
    ⟨fun hK => ?_, fun ⟨hSub, hKer, hInj⟩ _ _ f =>
      OMA.S_mo_317153.preserves_kernels_of_minimal adj hSub hKer hInj f⟩,
    OMA.S_mo_317153.orthogonality_iff adj⟩
  · rintro ⟨hSerre, hKer, hCl⟩ X Y f
    exact OMA.S_mo_317153.preserves_kernels_of_minimal adj hSerre.1 hKer
      (fun Z hZ => (hCl Z).mp hZ |>.2) f
  · have h := OMA.S_mo_317153.forward_direction adj hK
    exact ⟨h.1.1, h.2.1, fun Z hZ => (h.2.2 Z).mp hZ |>.2⟩
