import OMAStatements.S_mo_341880
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-
Crux. For every Noetherian scheme X, every n : ℕ such that
X.nilradical ^ n = ⊥, and every finitely presented O_X-module M,
the nth iterate of M ↦ kernel (M ⟶ i_* i^* M) is zero. Here
i : X_red ⟶ X is the closed immersion defined by the nilradical
and the map is the unit of the pullback-pushforward adjunction.

On every affine open U of X, the nth iterate admits a monomorphism
to M whose image on sections lies in I(U)^n Γ(U, M), for every
n : ℕ, where I is the nilradical ideal sheaf of X.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry ZeroObject

universe u v

namespace OMA.S_mo_341880

private theorem nilradical_pow_eq_bot (X : Scheme.{u}) [IsNoetherian X] :
    ∃ n : ℕ, X.nilradical ^ n = ⊥ := by
  classical
  let cover := X.affineCover.finiteSubcover
  have affine (i : cover.I₀) : IsAffine (cover.X i) := by
    exact Scheme.isAffine_affineCover X (X.affineCover.idx i.1)
  let U (i : cover.I₀) : X.affineOpens :=
    letI := affine i
    ⟨(cover.f i).opensRange, isAffineOpen_opensRange _⟩
  have nilpotent (i : cover.I₀) : IsNilpotent (X.nilradical.ideal (U i)) := by
    letI := IsLocallyNoetherian.component_noetherian (U i)
    exact IsNoetherianRing.isNilpotent_nilradical Γ(X, (U i).1)
  choose n hn using nilpotent
  refine ⟨Finset.univ.sup n, Scheme.IdealSheafData.ext_of_iSup_eq_top U
    cover.iSup_opensRange ?_⟩
  intro i
  simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.ideal_bot]
  exact pow_eq_zero_of_le (Finset.le_sup (f := n) (Finset.mem_univ i)) (hn i)

private def generator {X : Scheme.{u}} (M : CoherentSheaf X) : G₀ X :=
  QuotientAddGroup.mk' (relations X) (FreeAbelianGroup.of M)

private theorem generator_exact {X : Scheme.{u}} (S : ShortComplex X.Modules)
    (hS : S.ShortExact) (h₁ h₂ h₃ : _) :
    generator ⟨S.X₂, h₂⟩ = generator ⟨S.X₁, h₁⟩ + generator ⟨S.X₃, h₃⟩ := by
  apply sub_eq_zero.mp
  simp only [generator, ← map_add, ← map_sub, ← AddMonoidHom.mem_ker,
    QuotientAddGroup.ker_mk']
  exact AddSubgroup.subset_closure ⟨S, h₁, h₂, h₃, hS, rfl⟩

private def liftG₀ {X : Scheme.{u}} {A : Type v} [AddCommGroup A]
    (f : CoherentSheaf X → A)
    (hf : ∀ (S : ShortComplex X.Modules) (_ : S.ShortExact) (h₁ h₂ h₃ : _),
      f ⟨S.X₂, h₂⟩ = f ⟨S.X₁, h₁⟩ + f ⟨S.X₃, h₃⟩) : G₀ X →+ A :=
  QuotientAddGroup.lift (relations X) (FreeAbelianGroup.lift f) <| by
    apply (AddSubgroup.closure_le _).mpr
    rintro r ⟨S, h₁, h₂, h₃, hS, rfl⟩
    change (FreeAbelianGroup.lift f) (_ - (_ + _)) = 0
    rw [map_sub, map_add]
    simp only [FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact hf S hS h₁ h₂ h₃

private theorem liftG₀_generator {X : Scheme.{u}} {A : Type v} [AddCommGroup A]
    (f : CoherentSheaf X → A) (hf) (M : CoherentSheaf X) :
    liftG₀ f hf (generator M) = f M := by
  change (FreeAbelianGroup.lift f) (FreeAbelianGroup.of M) = f M
  exact FreeAbelianGroup.lift_apply_of f M

private theorem hom_ext_generator {X : Scheme.{u}} {A : Type v} [AddCommGroup A]
    {f g : G₀ X →+ A} (h : ∀ M, f (generator M) = g (generator M)) : f = g := by
  apply DFunLike.ext
  intro q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (relations X) q
  exact DFunLike.congr_fun (FreeAbelianGroup.lift_ext
    (f.comp (QuotientAddGroup.mk' _)) (g.comp (QuotientAddGroup.mk' _)) h) a

private def ExactTriple {X : Scheme.{u}} (A B C : CoherentSheaf X) : Prop :=
  ∃ (f : A.1 ⟶ B.1) (g : B.1 ⟶ C.1) (w : f ≫ g = 0),
    (ShortComplex.mk f g w).ShortExact

private theorem exactTriple_of_iso {X : Scheme.{u}} {A B C A' B' C' : CoherentSheaf X}
    (h : ExactTriple A B C) (e₁ : A.1 ≅ A'.1) (e₂ : B.1 ≅ B'.1) (e₃ : C.1 ≅ C'.1) :
    ExactTriple A' B' C' := by
  obtain ⟨f, g, w, he⟩ := h
  let f' := e₁.inv ≫ f ≫ e₂.hom
  let g' := e₂.inv ≫ g ≫ e₃.hom
  have w' : f' ≫ g' = 0 := by simp [f', g', reassoc_of% w]
  exact ⟨f', g', w', ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk e₁ e₂ e₃ (by simp [f']) (by simp [g'])) he⟩

private theorem generator_add {X : Scheme.{u}} {A B C : CoherentSheaf X}
    (h : ExactTriple A B C) : generator B = generator A + generator C := by
  obtain ⟨f, g, w, hex⟩ := h
  exact generator_exact (ShortComplex.mk f g w) hex A.2 B.2 C.2

private abbrev FP {X : Scheme.{u}} (M : X.Modules) :=
  SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) M

private theorem fp_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (h : FP M) : FP N :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e h

private def CoherentKernelsCokernels (X : Scheme.{u}) : Prop :=
  ∀ {A B : CoherentSheaf X} (f : A.1 ⟶ B.1), FP (kernel f) ∧ FP (cokernel f)

private theorem fp_image {X : Scheme.{u}} (hX : CoherentKernelsCokernels X)
    {A B : CoherentSheaf X} (f : A.1 ⟶ B.1) : FP (image f) := by
  let Q : CoherentSheaf X := ⟨cokernel f, (hX f).2⟩
  have h := (hX (A := B) (B := Q) (cokernel.π f)).1
  exact fp_of_iso (Abelian.imageIsoImage f) h

private theorem exactTriple_image_right {X : Scheme.{u}} {A B C Q : CoherentSheaf X}
    (f : A.1 ⟶ B.1) (g : B.1 ⟶ C.1) (w : f ≫ g = 0)
    (he : (ShortComplex.mk f g w).Exact) [Mono f] (e : image g ≅ Q.1) :
    ExactTriple A B Q := by
  let w' := comp_factorThruImage_eq_zero w
  have hs := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk f (factorThruImage g) w') he.isColimitImage
  let I : CoherentSheaf X := ⟨image g, fp_of_iso e.symm Q.2⟩
  have hi : ExactTriple A B I := ⟨f, factorThruImage g, w', .mk' hs ‹_› inferInstance⟩
  exact exactTriple_of_iso hi (Iso.refl _) (Iso.refl _) e

private theorem exactTriple_image_left {X : Scheme.{u}} {A B C I : CoherentSheaf X}
    (f : A.1 ⟶ B.1) (g : B.1 ⟶ C.1) (w : f ≫ g = 0)
    (he : (ShortComplex.mk f g w).Exact) [Epi g] (e : image f ≅ I.1) :
    ExactTriple I B C := by
  let w' := image_ι_comp_eq_zero w
  have hs := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (image.ι f) g w') he.isLimitImage'
  let J : CoherentSheaf X := ⟨image f, fp_of_iso e.symm I.2⟩
  have hi : ExactTriple J B C := ⟨image.ι f, g, w', .mk' hs inferInstance ‹_›⟩
  exact exactTriple_of_iso hi e (Iso.refl _) (Iso.refl _)

private theorem induced_filtration_step {X : Scheme.{u}} (hX : CoherentKernelsCokernels X)
    {B' Q A B C : CoherentSheaf X} (h₁ : ExactTriple B' B Q) (h₂ : ExactTriple A B C) :
    ∃ A' C' QA QC, ExactTriple A' B' C' ∧ ExactTriple A' A QA ∧
      ExactTriple C' C QC ∧ ExactTriple QA Q QC := by
  obtain ⟨i, p, w₁, he₁⟩ := h₁
  obtain ⟨f, g, w₂, he₂⟩ := h₂
  haveI : Mono i := he₁.mono_f
  haveI : Epi g := he₂.epi_g
  let A' : CoherentSheaf X := ⟨kernel (i ≫ g), (hX (i ≫ g)).1⟩
  let C' : CoherentSheaf X := ⟨image (i ≫ g), fp_image hX (i ≫ g)⟩
  let QC : CoherentSheaf X := ⟨cokernel (i ≫ g), (hX (i ≫ g)).2⟩
  let K : CoherentSheaf X := ⟨kernel g, (hX g).1⟩
  let L : CoherentSheaf X := ⟨cokernel i, (hX i).2⟩
  let eK : K.1 ≅ A.1 := (kernelIsKernel g).conePointUniqueUpToIso he₂.fIsKernel
  let eL : L.1 ≅ Q.1 := (cokernelIsCokernel i).coconePointUniqueUpToIso he₁.gIsCokernel
  let t := kernelCokernelCompSequence i g
  have ht := kernelCokernelCompSequence_exact i g
  let l : A'.1 ⟶ K.1 := t.map' 1 2
  let m : K.1 ⟶ L.1 := t.map' 2 3
  let r : L.1 ⟶ QC.1 := t.map' 3 4
  let QA : CoherentSheaf X := ⟨image m, fp_image hX m⟩
  haveI : Mono l := by
    have hh : l ≫ kernel.ι g = kernel.ι (i ≫ g) ≫ i := by
      change kernel.map (i ≫ g) g i (𝟙 _) (by simp) ≫ kernel.ι g = _
      simp [kernel.map]
    exact mono_of_mono_fac hh
  haveI : Epi r := by
    have hh : cokernel.π i ≫ r = g ≫ cokernel.π (i ≫ g) := by
      change cokernel.π i ≫ cokernel.map i (i ≫ g) (𝟙 _) g (by simp) = _
      simp [cokernel.map]
    exact epi_of_epi_fac hh
  refine ⟨A', C', QA, QC, ?_, ?_, ?_, ?_⟩
  · exact exactTriple_image_right (kernel.ι (i ≫ g)) (i ≫ g) (by simp)
      (ShortComplex.exact_kernel _) (Iso.refl _)
  · apply exactTriple_of_iso (A := A') (B := K) (C := QA) _ (Iso.refl _) eK (Iso.refl _)
    exact exactTriple_image_right l m (ht.sc 1).zero (ht.exact 1) (Iso.refl _)
  · exact exactTriple_image_left (i ≫ g) (cokernel.π (i ≫ g)) (by simp)
      (ShortComplex.exact_cokernel _) (Iso.refl _)
  · apply exactTriple_of_iso (A := QA) (B := L) (C := QC) _ (Iso.refl _) eL (Iso.refl _)
    exact exactTriple_image_left m r (ht.sc 2).zero (ht.exact 2) (Iso.refl _)

private structure Devissage (X : Scheme.{u}) where
  piece : CoherentSheaf X → Prop
  weight : CoherentSheaf X → G₀ X.nilradical.subscheme
  piecesOfExact {A B C} : ExactTriple A B C → piece B → piece A ∧ piece C
  weightExact {A B C} : ExactTriple A B C → piece A → piece B → piece C →
    weight B = weight A + weight C
  inducedStep {B' Q A B C} : ExactTriple B' B Q → ExactTriple A B C → piece Q →
    ∃ A' C' QA QC, ExactTriple A' B' C' ∧ ExactTriple A' A QA ∧
      ExactTriple C' C QC ∧ ExactTriple QA Q QC

private inductive Filtration {X : Scheme.{u}} (D : Devissage X) :
    CoherentSheaf X → G₀ X.nilradical.subscheme → Prop
  | piece {M} : D.piece M → Filtration D M (D.weight M)
  | step {K M Q w} : ExactTriple K M Q → Filtration D K w → D.piece Q →
      Filtration D M (w + D.weight Q)

private theorem filtration_cut {X : Scheme.{u}} {D : Devissage X}
    {A B C : CoherentSheaf X} {b : G₀ X.nilradical.subscheme}
    (hB : Filtration D B b) (h : ExactTriple A B C) :
    ∃ a c, Filtration D A a ∧ Filtration D C c ∧ b = a + c := by
  induction hB generalizing A C with
  | piece hP =>
    obtain ⟨hA, hC⟩ := D.piecesOfExact h hP
    exact ⟨_, _, .piece hA, .piece hC, D.weightExact h hA hP hC⟩
  | step hstep _ hQ ih =>
    obtain ⟨A', C', QA, QC, h', hA, hC, hQ'⟩ := D.inducedStep hstep h hQ
    obtain ⟨hQA, hQC⟩ := D.piecesOfExact hQ' hQ
    obtain ⟨a, c, ha, hc, hw⟩ := ih h'
    refine ⟨_, _, .step hA ha hQA, .step hC hc hQC, ?_⟩
    rw [hw, D.weightExact hQ' hQA hQ hQC]
    ac_rfl

private theorem filtration_piece_weight {X : Scheme.{u}} {D : Devissage X}
    {M : CoherentSheaf X} {w : G₀ X.nilradical.subscheme}
    (h : Filtration D M w) (hM : D.piece M) : w = D.weight M := by
  induction h with
  | piece => rfl
  | step he _ hQ ih =>
    have hK := (D.piecesOfExact he hM).1
    rw [ih hK, D.weightExact he hK hM hQ]

private theorem filtration_weight_unique {X : Scheme.{u}} {D : Devissage X}
    {M : CoherentSheaf X} {a b : G₀ X.nilradical.subscheme}
    (ha : Filtration D M a) (hb : Filtration D M b) : a = b := by
  induction hb generalizing a with
  | piece hP => exact filtration_piece_weight ha hP
  | step hstep _ hQ ih =>
    obtain ⟨k, q, hk, hq, hw⟩ := filtration_cut ha hstep
    rw [hw, ih hk, filtration_piece_weight hq hQ]

private noncomputable def filtration_inverse {X : Scheme.{u}} (D : Devissage X)
    (hD : ∀ M, ∃ w, Filtration D M w) : G₀ X →+ G₀ X.nilradical.subscheme :=
  liftG₀ (fun M ↦ (hD M).choose) fun S hS h₁ h₂ h₃ ↦ by
    let A : CoherentSheaf X := ⟨S.X₁, h₁⟩
    let B : CoherentSheaf X := ⟨S.X₂, h₂⟩
    let C : CoherentSheaf X := ⟨S.X₃, h₃⟩
    have he : ExactTriple A B C := ⟨S.f, S.g, S.zero, hS⟩
    obtain ⟨a, c, ha, hc, hw⟩ := filtration_cut (hD B).choose_spec he
    exact hw.trans (congrArg₂ (· + ·)
      (filtration_weight_unique ha (hD A).choose_spec)
      (filtration_weight_unique hc (hD C).choose_spec))

private theorem filtration_inverse_generator {X : Scheme.{u}} (D : Devissage X)
    (hD : ∀ M, ∃ w, Filtration D M w) {M : CoherentSheaf X} {w : G₀ X.nilradical.subscheme}
    (h : Filtration D M w) : filtration_inverse D hD (generator M) = w := by
  unfold filtration_inverse
  rw [liftG₀_generator]
  exact filtration_weight_unique (hD M).choose_spec h

private theorem push_filtration {X : Scheme.{u}} (D : Devissage X)
    (push : G₀ X.nilradical.subscheme →+ G₀ X)
    (hpush : ∀ M, D.piece M → push (D.weight M) = generator M)
    {M : CoherentSheaf X} {w : G₀ X.nilradical.subscheme} (h : Filtration D M w) :
    push w = generator M := by
  induction h with
  | piece hM => exact hpush _ hM
  | step he _ hQ ih => rw [map_add, ih, hpush _ hQ, generator_add he]

private noncomputable def equivalence_of_filtrations {X : Scheme.{u}} (D : Devissage X)
    (hD : ∀ M, ∃ w, Filtration D M w)
    (push : G₀ X.nilradical.subscheme →+ G₀ X)
    (hpush : ∀ M, D.piece M → push (D.weight M) = generator M)
    (hp : ∀ N : CoherentSheaf X.nilradical.subscheme,
      ∃ M, D.piece M ∧ D.weight M = generator N) :
    G₀ X ≃+ G₀ X.nilradical.subscheme := by
  let inv := filtration_inverse D hD
  have le : push.comp inv = AddMonoidHom.id _ := by
    apply hom_ext_generator
    intro M
    change push (filtration_inverse D hD (generator M)) = generator M
    rw [filtration_inverse_generator D hD (hD M).choose_spec]
    exact push_filtration D push hpush (hD M).choose_spec
  have ri : inv.comp push = AddMonoidHom.id _ := by
    apply hom_ext_generator
    intro N
    obtain ⟨M, hM, hw⟩ := hp N
    change filtration_inverse D hD (push (generator N)) = generator N
    rw [← hw, hpush M hM]
    exact filtration_inverse_generator D hD (.piece hM)
  exact
    { inv with
      invFun := push
      left_inv := fun z ↦ DFunLike.congr_fun le z
      right_inv := fun z ↦ DFunLike.congr_fun ri z }

private theorem generator_iso {X : Scheme.{u}} (hX : CoherentKernelsCokernels X)
    {A B : CoherentSheaf X} (e : A.1 ≅ B.1) : generator A = generator B := by
  let Z : CoherentSheaf X :=
    ⟨0, fp_of_iso (kernel.ofMono (𝟙 A.1)) (hX (A := A) (B := A) (𝟙 A.1)).1⟩
  let S := ShortComplex.mk (0 : Z.1 ⟶ A.1) (𝟙 A.1) (by simp)
  have he : ExactTriple Z A A :=
    ⟨S.f, S.g, S.zero, .mk' ((S.exact_iff_mono rfl).mpr inferInstance)
      ((isZero_zero X.Modules).isInitial.mono_from _) inferInstance⟩
  have he' := exactTriple_of_iso he (Iso.refl _) (Iso.refl _) e
  exact add_left_cancel ((generator_add he).symm.trans (generator_add he'))

private noncomputable abbrev redPush (X : Scheme.{u}) :=
  Scheme.Modules.pushforward X.nilradical.subschemeι

private noncomputable abbrev redPull (X : Scheme.{u}) :=
  Scheme.Modules.pullback X.nilradical.subschemeι

private noncomputable abbrev redAdj (X : Scheme.{u}) :=
  Scheme.Modules.pullbackPushforwardAdjunction X.nilradical.subschemeι

private def RedPiece {X : Scheme.{u}} (M : CoherentSheaf X) : Prop :=
  ∃ N : CoherentSheaf X.nilradical.subscheme, Nonempty ((redPush X).obj N.1 ≅ M.1)

private noncomputable def redWeight {X : Scheme.{u}} (M : CoherentSheaf X) :
    G₀ X.nilradical.subscheme := by
  classical
  exact if h : RedPiece M then generator h.choose else 0

private theorem redWeight_eq {X : Scheme.{u}} [(redPush X).Full] [(redPush X).Faithful]
    (hY : CoherentKernelsCokernels X.nilradical.subscheme)
    {M : CoherentSheaf X} {N : CoherentSheaf X.nilradical.subscheme}
    (e : (redPush X).obj N.1 ≅ M.1) : redWeight M = generator N := by
  have h : RedPiece M := ⟨N, ⟨e⟩⟩
  have ep := h.choose_spec.some
  unfold redWeight
  rw [dif_pos h]
  exact generator_iso hY ((redPush X).preimageIso (ep.trans e.symm))

private theorem reflect_triple {X : Scheme.{u}} [(redPush X).Full] [(redPush X).Faithful]
    {A B C : CoherentSheaf X} {A' B' C' : CoherentSheaf X.nilradical.subscheme}
    (h : ExactTriple A B C) (eA : (redPush X).obj A'.1 ≅ A.1)
    (eB : (redPush X).obj B'.1 ≅ B.1) (eC : (redPush X).obj C'.1 ≅ C.1) :
    ExactTriple A' B' C' := by
  let F := redPush X
  obtain ⟨f, g, w, he⟩ := h
  let f' := F.preimage (eA.hom ≫ f ≫ eB.inv)
  let g' := F.preimage (eB.hom ≫ g ≫ eC.inv)
  have hf : F.map f' = eA.hom ≫ f ≫ eB.inv := F.map_preimage _
  have hg : F.map g' = eB.hom ≫ g ≫ eC.inv := F.map_preimage _
  have w' : f' ≫ g' = 0 := by
    apply F.map_injective
    rw [F.map_comp, hf, hg, F.map_zero]
    simp [reassoc_of% w]
  refine ⟨f', g', w', ShortExact.reflects_shortExact_of_faithful F ?_⟩
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk eA eB eC
      (by change eA.hom ≫ f = F.map f' ≫ eB.hom; rw [hf]; simp)
      (by change eB.hom ≫ g = F.map g' ≫ eC.hom; rw [hg]; simp)).symm he

private theorem redPiece_of_unit_iso {X : Scheme.{u}}
    (hp : ∀ M : CoherentSheaf X, FP ((redPull X).obj M.1)) {M : CoherentSheaf X}
    (h : IsIso ((redAdj X).unit.app M.1)) : RedPiece M :=
  ⟨⟨_, hp M⟩, ⟨(asIso ((redAdj X).unit.app M.1)).symm⟩⟩

private theorem unit_iso_of_redPiece {X : Scheme.{u}}
    [(redPush X).Full] [(redPush X).Faithful]
    {M : CoherentSheaf X} (h : RedPiece M) : IsIso ((redAdj X).unit.app M.1) := by
  obtain ⟨N, ⟨e⟩⟩ := h
  exact (redAdj X).isIso_unit_app_of_iso e.symm

private theorem redPiecesOfExact {X : Scheme.{u}}
    [(redPush X).Full] [(redPush X).Faithful] [PreservesFiniteColimits (redPush X)]
    (hp : ∀ M : CoherentSheaf X, FP ((redPull X).obj M.1))
    (hunit : ∀ M : CoherentSheaf X, Epi ((redAdj X).unit.app M.1))
    {A B C : CoherentSheaf X} (he : ExactTriple A B C) (hB : RedPiece B) :
    RedPiece A ∧ RedPiece C := by
  obtain ⟨f, g, w, he⟩ := he
  let adj := redAdj X
  haveI : Mono f := he.mono_f
  haveI : IsIso (adj.unit.app B.1) := unit_iso_of_redPiece hB
  haveI : Epi (adj.unit.app A.1) := hunit A
  haveI : Mono (adj.unit.app A.1) := mono_of_mono_fac (adj.unit.naturality f).symm
  haveI : IsIso (adj.unit.app A.1) := isIso_of_mono_of_epi _
  refine ⟨redPiece_of_unit_iso hp inferInstance, ?_⟩
  let F := redPull X ⋙ redPush X
  let e₀ : cokernel f ≅ C.1 :=
    (cokernelIsCokernel f).coconePointUniqueUpToIso he.gIsCokernel
  let e₁ : cokernel f ≅ cokernel (F.map f) :=
    cokernel.mapIso f (F.map f) (asIso (adj.unit.app A.1)) (asIso (adj.unit.app B.1))
      (adj.unit.naturality f)
  let e : (redPush X).obj ((redPull X).obj C.1) ≅ C.1 :=
    (F.mapIso e₀).symm ≪≫ PreservesCokernel.iso F f ≪≫ e₁.symm ≪≫ e₀
  exact ⟨⟨_, hp C⟩, ⟨e⟩⟩

private noncomputable def reductionDevissage (X : Scheme.{u})
    [(redPush X).Full] [(redPush X).Faithful] [PreservesFiniteColimits (redPush X)]
    (hX : CoherentKernelsCokernels X)
    (hY : CoherentKernelsCokernels X.nilradical.subscheme)
    (hp : ∀ M : CoherentSheaf X, FP ((redPull X).obj M.1))
    (hunit : ∀ M : CoherentSheaf X, Epi ((redAdj X).unit.app M.1)) :
    Devissage X where
  piece := RedPiece
  weight := redWeight
  piecesOfExact := redPiecesOfExact hp hunit
  weightExact h hA hB hC := by
    obtain ⟨A', ⟨eA⟩⟩ := hA
    obtain ⟨B', ⟨eB⟩⟩ := hB
    obtain ⟨C', ⟨eC⟩⟩ := hC
    rw [redWeight_eq hY eA, redWeight_eq hY eB, redWeight_eq hY eC]
    exact generator_add (reflect_triple h eA eB eC)
  inducedStep h₁ h₂ _ := induced_filtration_step hX h₁ h₂

private noncomputable def redKernel (X : Scheme.{u}) (M : X.Modules) : X.Modules :=
  kernel ((redAdj X).unit.app M)

private theorem filtration_of_zero_iterate {X : Scheme.{u}}
    [(redPush X).Full] [(redPush X).Faithful] [PreservesFiniteColimits (redPush X)]
    (hX : CoherentKernelsCokernels X)
    (hY : CoherentKernelsCokernels X.nilradical.subscheme)
    (hp : ∀ M : CoherentSheaf X, FP ((redPull X).obj M.1))
    (hf : ∀ N : CoherentSheaf X.nilradical.subscheme, FP ((redPush X).obj N.1))
    (hunit : ∀ M : CoherentSheaf X, Epi ((redAdj X).unit.app M.1))
    (n : ℕ) (M : CoherentSheaf X) (h : IsZero ((redKernel X)^[n] M.1)) :
    ∃ w, Filtration (reductionDevissage X hX hY hp hunit) M w := by
  induction n generalizing M with
  | zero =>
    change IsZero M.1 at h
    have hF := (redPush X).map_isZero ((redPull X).map_isZero h)
    have hM := redPiece_of_unit_iso hp (h.isIso hF ((redAdj X).unit.app M.1))
    exact ⟨_, .piece hM⟩
  | succ n ih =>
    let N : CoherentSheaf X.nilradical.subscheme := ⟨(redPull X).obj M.1, hp M⟩
    let Q : CoherentSheaf X := ⟨(redPush X).obj N.1, hf N⟩
    let p : M.1 ⟶ Q.1 := (redAdj X).unit.app M.1
    let K : CoherentSheaf X := ⟨kernel p, (hX p).1⟩
    rw [Function.iterate_succ_apply] at h
    obtain ⟨w, hw⟩ := ih K h
    have hQ : RedPiece Q := ⟨N, ⟨Iso.refl _⟩⟩
    have he : ExactTriple K M Q :=
      ⟨kernel.ι p, p, kernel.condition p, .mk' (ShortComplex.exact_kernel p)
        inferInstance (hunit M)⟩
    exact ⟨_, .step he hw hQ⟩

private noncomputable def reductionEquivalence (X : Scheme.{u})
    [(redPush X).Full] [(redPush X).Faithful] [PreservesFiniteColimits (redPush X)]
    (hX : CoherentKernelsCokernels X)
    (hY : CoherentKernelsCokernels X.nilradical.subscheme)
    (hp : ∀ M : CoherentSheaf X, FP ((redPull X).obj M.1))
    (hf : ∀ N : CoherentSheaf X.nilradical.subscheme, FP ((redPush X).obj N.1))
    (hunit : ∀ M : CoherentSheaf X, Epi ((redAdj X).unit.app M.1))
    (hn : ∃ n : ℕ, ∀ M : CoherentSheaf X, IsZero ((redKernel X)^[n] M.1)) :
    G₀ X ≃+ G₀ X.nilradical.subscheme := by
  let D := reductionDevissage X hX hY hp hunit
  let push := liftG₀ (fun N : CoherentSheaf X.nilradical.subscheme ↦
    generator ⟨(redPush X).obj N.1, hf N⟩) fun S hS h₁ h₂ h₃ ↦
      generator_exact _ (hS.map_of_exact (redPush X)) (hf ⟨S.X₁, h₁⟩)
        (hf ⟨S.X₂, h₂⟩) (hf ⟨S.X₃, h₃⟩)
  refine equivalence_of_filtrations D (fun M ↦
    filtration_of_zero_iterate hX hY hp hf hunit hn.choose M (hn.choose_spec M)) push ?_ ?_
  · intro M hM
    obtain ⟨N, ⟨e⟩⟩ := hM
    change push (redWeight M) = generator M
    rw [redWeight_eq hY e]
    exact (liftG₀_generator _ _ N).trans (generator_iso hX e)
  · intro N
    let M : CoherentSheaf X := ⟨(redPush X).obj N.1, hf N⟩
    exact ⟨M, ⟨N, ⟨Iso.refl _⟩⟩, redWeight_eq hY (Iso.refl M.1)⟩

private noncomputable def reductionHomeomorph (X : Scheme.{u}) :
    X.nilradical.subscheme ≃ₜ X :=
  X.nilradical.subschemeι.isEmbedding.toHomeomorphOfSurjective
    (Set.range_eq_univ.mp (by rw [X.nilradical.range_subschemeι, X.support_nilradical]; rfl))

private theorem reduction_noetherian (X : Scheme.{u}) [IsNoetherian X] :
    IsNoetherian X.nilradical.subscheme where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian X.nilradical.subschemeι
  toCompactSpace := (reductionHomeomorph X).symm.compactSpace

private theorem reduction_locally_surjective (X : Scheme.{u}) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      X.nilradical.subschemeι.toRingCatSheafHom.hom := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).2
  intro U t x hx
  obtain ⟨V, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    X.isBasis_affineOpens hx
  refine ⟨V, hVU, ?_, hxV⟩
  exact X.nilradical.subschemeι_app_surjective ⟨V, hV⟩ _

section
open Opposite TopCat TopologicalSpace

private theorem basic_tilde_map_eq {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (r : R) :
    ((modulesSpecToSheaf.map (tilde.map f)).1.app (.op (PrimeSpectrum.basicOpen r))).hom =
      IsLocalizedModule.map (.powers r) (tilde.toOpen M (PrimeSpectrum.basicOpen r)).hom
        (tilde.toOpen N (PrimeSpectrum.basicOpen r)).hom f.hom := by
  apply IsLocalizedModule.linearMap_ext (.powers r) (tilde.toOpen M (PrimeSpectrum.basicOpen r)).hom
    (tilde.toOpen N (PrimeSpectrum.basicOpen r)).hom
  ext m
  simpa only [LinearMap.comp_apply, ModuleCat.hom_comp, IsLocalizedModule.map_apply] using
    congrArg (fun g : M ⟶ _ ↦ g.hom m) (tilde.toOpen_map_app f (PrimeSpectrum.basicOpen r))

private theorem tilde_preservesKernels (R : CommRingCat.{u}) {M N : ModuleCat.{u} R}
    (f : M ⟶ N) : PreservesLimit (parallelPair f 0) (tilde.functor R) := by
  let F : ModuleCat.{u} R ⥤ (Spec (.of R)).Modules := tilde.functor R
  let T := modulesSpecToSheaf (R := R)
  let h := kernelComparison f F
  letI : IsIso (T.map h) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis PrimeSpectrum.isBasis_basic_opens
    intro r
    let U := PrimeSpectrum.basicOpen r
    let E : (Spec (.of R)).Modules ⥤ ModuleCat.{u} Γ(Spec (.of R), U) :=
      SheafOfModules.evaluation.{u} (Spec (.of R)).ringCatSheaf (.op U)
    letI : E.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
    have ex : Function.Exact (kernel.ι f).hom f.hom := by
      rw [← ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
        (ShortComplex.mk (kernel.ι f) f (kernel.condition f))]
      exact ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)
    have el := IsLocalizedModule.map_exact (.powers r) (tilde.toOpen (kernel f) U).hom
      (tilde.toOpen M U).hom (tilde.toOpen N U).hom (kernel.ι f).hom f.hom ex
    have inj := IsLocalizedModule.map_injective (.powers r) (tilde.toOpen (kernel f) U).hom
      (tilde.toOpen M U).hom (kernel.ι f).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
    rw [← basic_tilde_map_eq, ← basic_tilde_map_eq] at el
    rw [← basic_tilde_map_eq] at inj
    let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
    let C := (S.map F).map E
    have he : C.Exact := by
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      exact el
    letI : Mono C.f := (ModuleCat.mono_iff_injective _).mpr inj
    letI : PreservesFiniteLimits E := SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _
    let l := isLimitOfHasKernelOfPreservesLimit E (F.map f)
    let e := IsLimit.conePointUniqueUpToIso he.fIsKernel l
    have hm : E.map h = e.hom := by
      apply Fork.IsLimit.hom_ext l
      have eq := IsLimit.conePointUniqueUpToIso_hom_comp he.fIsKernel l WalkingParallelPair.zero
      change E.map h ≫ E.map (kernel.ι (F.map f)) = e.hom ≫ E.map (kernel.ι (F.map f))
      exact (E.map_comp _ _).symm.trans ((congrArg E.map (kernelComparison_comp_ι f F)).trans eq.symm)
    have hE : IsIso (E.map h) := hm ▸ inferInstanceAs (IsIso e.hom)
    rw [ConcreteCategory.isIso_iff_bijective] at hE ⊢
    exact hE
  letI : IsIso h := isIso_of_reflects_iso _ T
  exact PreservesKernel.of_iso_comparison F f

private theorem finite_global_presentation_of_tilde {R : CommRingCat.{u}}
    [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ P : (tilde M).Presentation, P.IsFinite := by
  obtain ⟨s, hs, hs'⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := R) (M := M))
  letI : Finite s := hs.to_subtype
  obtain ⟨t, ht, ht'⟩ := Submodule.fg_def.mp
    (IsNoetherian.noetherian (R := R) (LinearMap.ker (Finsupp.linearCombination R ((↑) : s → M))))
  let P := presentationTilde M s hs' t ht'
  refine ⟨P, ?_⟩
  constructor <;> constructor
  · change Finite s
    exact hs.to_subtype
  · change Finite t
    exact ht.to_subtype

set_option maxHeartbeats 900000 in
private theorem finite_tilde_of_global_presentation {R : CommRingCat.{u}}
    {M : (Spec (.of R)).Modules} (P : M.Presentation) (hP : P.IsFinite) :
    ∃ N : ModuleCat.{u} R, Module.Finite R N ∧ Nonempty (tilde N ≅ M) := by
  let F : ModuleCat.{u} R ⥤ (Spec (.of R)).Modules := tilde.functor R
  let g := F.preimage <| (tildeFinsupp _).hom ≫ P.relations.π ≫ kernel.ι P.generators.π ≫ (tildeFinsupp _).inv
  let e : cokernel (F.map g) ≅ cokernel (P.relations.π ≫ kernel.ι P.generators.π) :=
    cokernel.mapIso _ _ (tildeFinsupp _) (tildeFinsupp _) (by
      dsimp only [g]
      rw [F.map_preimage]
      have he :
          (kernel.ι P.generators.π ≫ (tildeFinsupp P.generators.I).inv) ≫
            (tildeFinsupp P.generators.I).hom = kernel.ι P.generators.π :=
        (Category.assoc _ _ _).trans
          ((congrArg (kernel.ι P.generators.π ≫ ·) (tildeFinsupp P.generators.I).inv_hom_id).trans
            (Category.comp_id _))
      exact (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) he))))
  letI : P.IsFinite := hP
  letI : Finite P.generators.I := (hP.isFiniteType_generators).finite
  have hfin : Module.Finite R (cokernel g : ModuleCat R) :=
    Module.Finite.of_surjective (cokernel.π g).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  exact ⟨cokernel g, hfin, ⟨PreservesCokernel.iso F g ≪≫ e ≪≫
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) P.isColimit⟩⟩

private theorem finite_restrict_presentation {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] {M : X.Modules} (P : M.Presentation) (hP : P.IsFinite) :
    ∃ Q : (M.restrict f).Presentation, Q.IsFinite := by
  refine ⟨M.presentationRestrict f P, ?_⟩
  constructor <;> constructor
  · exact hP.isFiniteType_generators.finite
  · exact hP.isFiniteType_relations.finite

private theorem finite_restrict_of_local_presentation {X Y : Scheme.{u}}
    {M : X.Modules} {W : X.Opens} (P : (M.over W).Presentation) (hP : P.IsFinite)
    (f : Y ⟶ W.toScheme) [IsOpenImmersion f] :
    ∃ Q : (M.restrict (f ≫ W.ι)).Presentation, Q.IsFinite := by
  let F := (Scheme.Modules.overEquiv W).functor ⋙ Scheme.Modules.restrictFunctor f
  have hF : PreservesColimitsOfSize.{u, u} F := by
    dsimp only [F]
    letI : PreservesColimitsOfSize.{u, u} (Scheme.Modules.overEquiv W).functor :=
      Adjunction.isEquivalence_preservesColimits _
    letI : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor f) :=
      Adjunction.leftAdjoint_preservesColimits (Scheme.Modules.restrictAdjunction f)
    exact comp_preservesColimits _ _

  let e := (Scheme.Modules.restrictFunctor f).mapIso
    ((Scheme.Modules.overFunctorEquiv W).app M) ≪≫
    ((Scheme.Modules.restrictFunctorComp f W.ι).app M).symm
  let e₀ := (Scheme.Modules.restrictFunctor f).mapIso
    (W.sheafOfModulesEquivOverUnit X.ringCatSheaf) ≪≫ Scheme.Modules.restrictUnitIso f
  let Q : (F.obj (M.over W)).Presentation := by
    exact @SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ P F hF e₀.symm
  refine ⟨@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ e.hom (Iso.isIso_hom e) Q, ?_⟩
  constructor <;> constructor
  · exact hP.isFiniteType_generators.finite
  · exact hP.isFiniteType_relations.finite

private theorem finite_presentation_affine_of_le {X : Scheme.{u}} {M : X.Modules}
    {U W : X.Opens} (hU : IsAffineOpen U) (hUW : U ≤ W)
    (P : (M.over W).Presentation) (hP : P.IsFinite) :
    ∃ Q : (M.restrict hU.fromSpec).Presentation, Q.IsFinite := by
  let f := hU.isoSpec.inv ≫ X.homOfLE hUW
  have hf : f ≫ W.ι = hU.fromSpec := by
    dsimp only [f]
    rw [Category.assoc, Scheme.homOfLE_ι]
    rfl
  obtain ⟨Q, hQ⟩ := finite_restrict_of_local_presentation P hP f
  let e : M.restrict (f ≫ W.ι) ≅ M.restrict hU.fromSpec :=
    (Scheme.Modules.restrictFunctorCongr hf).app M
  refine ⟨@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ e.hom (Iso.isIso_hom e) Q, ?_⟩
  constructor <;> constructor
  · exact hQ.isFiniteType_generators.finite
  · exact hQ.isFiniteType_relations.finite

set_option maxRecDepth 1800 in
private theorem finite_presentation_of_affine_spec_cover {X : Scheme.{u}} (M : X.Modules)
    (H : ∀ x : X, ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
      ∃ P : (M.restrict hU.fromSpec).Presentation, P.IsFinite) :
    FP M := by
  classical
  choose U hU hx P hP using H
  let Q (x : X) : (M.over (U x)).Presentation := by
    let g := (hU x).isoSpec.hom
    let F := Scheme.Modules.restrictFunctor g ⋙ (Scheme.Modules.overEquiv (U x)).inverse
    have hF : PreservesColimitsOfSize.{u, u} F := by
      dsimp only [F]
      letI : PreservesColimitsOfSize.{u, u} (Scheme.Modules.overEquiv (U x)).inverse :=
        Adjunction.isEquivalence_preservesColimits _
      letI : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor g) :=
        Adjunction.leftAdjoint_preservesColimits (Scheme.Modules.restrictAdjunction g)
      exact comp_preservesColimits _ _

    have hg : g ≫ (hU x).fromSpec = (U x).ι := by
      dsimp only [g, IsAffineOpen.fromSpec]
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    let e := (Scheme.Modules.overEquiv (U x)).inverse.mapIso
      (((Scheme.Modules.restrictFunctorComp g (hU x).fromSpec).app M).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr hg).app M ≪≫
        ((Scheme.Modules.overFunctorEquiv _).app M).symm) ≪≫
      ((Scheme.Modules.overEquiv (U x)).unitIso.app (M.over (U x))).symm
    let e₀ := (Scheme.Modules.overEquiv (U x)).inverse.mapIso (Scheme.Modules.restrictUnitIso g) ≪≫
      (U x).sheafOfModulesEquivOverInverseUnit X.ringCatSheaf
    let Q : (F.obj (M.restrict (hU x).fromSpec)).Presentation := by
      exact @SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ (P x) F hF e₀.symm
    exact @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ e.hom (Iso.isIso_hom e) Q
  let data : SheafOfModules.QuasicoherentData.{u, u, u, u} (R := X.ringCatSheaf) M :=
    { I := X, X := U, coversTop := (Opens.coversTop_iff _ _).mpr (by
        ext x
        exact ⟨fun _ ↦ trivial, fun _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩⟩), presentation := Q }
  constructor
  refine ⟨data, ?_⟩
  constructor
  intro x
  change (Q x).IsFinite
  dsimp only [Q]
  constructor <;> constructor
  · change Finite (P x).generators.I
    exact (hP x).isFiniteType_generators.finite
  · change Finite (P x).relations.I
    exact (hP x).isFiniteType_relations.finite

set_option maxRecDepth 1800 in
private theorem finite_kernel_cokernel_spec {R : CommRingCat.{u}} [IsNoetherianRing R]
    {A B : (Spec (.of R)).Modules} (f : A ⟶ B)
    (hA : ∃ P : A.Presentation, P.IsFinite) (hB : ∃ P : B.Presentation, P.IsFinite) :
    (∃ P : (kernel f).Presentation, P.IsFinite) ∧
      (∃ P : (cokernel f).Presentation, P.IsFinite) := by
  obtain ⟨PA, hPA⟩ := hA
  obtain ⟨PB, hPB⟩ := hB
  obtain ⟨MA, hMA, ⟨eA⟩⟩ := finite_tilde_of_global_presentation PA hPA
  obtain ⟨MB, hMB, ⟨eB⟩⟩ := finite_tilde_of_global_presentation PB hPB
  let F : ModuleCat.{u} R ⥤ (Spec (.of R)).Modules := tilde.functor R
  let g := F.preimage (eA.hom ≫ f ≫ eB.inv)
  have hg : F.map g ≫ eB.hom = eA.hom ≫ f := by
    dsimp only [g]
    rw [F.map_preimage]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) eB.inv_hom_id).trans (Category.comp_id _))))
  letI := tilde_preservesKernels R g
  have hK : Module.Finite R (kernel g : ModuleCat R) :=
    Module.Finite.of_injective (kernel.ι g).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have hC : Module.Finite R (cokernel g : ModuleCat R) :=
    Module.Finite.of_surjective (cokernel.π g).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  obtain ⟨PK, hPK⟩ := finite_global_presentation_of_tilde (kernel g)
  obtain ⟨PC, hPC⟩ := finite_global_presentation_of_tilde (cokernel g)
  let eK := PreservesKernel.iso F g ≪≫ kernel.mapIso _ _ eA eB hg
  let eC := PreservesCokernel.iso F g ≪≫ cokernel.mapIso _ _ eA eB hg
  refine ⟨⟨@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ eK.hom (Iso.isIso_hom eK) PK, ?_⟩, ⟨@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ eC.hom (Iso.isIso_hom eC) PC, ?_⟩⟩
  · constructor <;> constructor
    · exact hPK.isFiniteType_generators.finite
    · exact hPK.isFiniteType_relations.finite
  · constructor <;> constructor
    · exact hPC.isFiniteType_generators.finite
    · exact hPC.isFiniteType_relations.finite

private theorem restrict_preservesFiniteLimits {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] : PreservesFiniteLimits (Scheme.Modules.restrictFunctor f) := by
  let F := Scheme.Modules.restrictFunctor f
  let T := Scheme.Modules.toPresheaf Y
  let W := (Functor.whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ Ab).obj f.opensFunctor.op
  have hFT : PreservesFiniteLimits (F ⋙ T) := by
    change PreservesFiniteLimits (Scheme.Modules.toPresheaf X ⋙ W)
    letI : PreservesLimitsOfSize.{0, 0} W := whiskeringLeft_preservesLimits _
    exact comp_preservesFiniteLimits _ _
  letI := hFT
  exact preservesFiniteLimits_of_reflects_of_preserves F T

set_option maxRecDepth 1800 in
private theorem coherent_kernels_cokernels (X : Scheme.{u}) [IsLocallyNoetherian X] :
    CoherentKernelsCokernels X := by
  intro A' B' f
  let A := A'.1
  let B := B'.1
  have hA : FP A := A'.2
  have hB : FP B := B'.2
  obtain ⟨qA, hqA⟩ := hA.exists_quasicoherentData
  obtain ⟨qB, hqB⟩ := hB.exists_quasicoherentData
  have H (x : X) : ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
      (∃ P : ((kernel f : X.Modules).restrict hU.fromSpec).Presentation, P.IsFinite) ∧
      (∃ P : ((cokernel f : X.Modules).restrict hU.fromSpec).Presentation, P.IsFinite) := by
    have point {M : X.Modules} (q : SheafOfModules.QuasicoherentData.{u, u, u, u}
        (R := X.ringCatSheaf) M) : ∃ i, x ∈ q.X i := by
      have hx : x ∈ iSup q.X := by
        rw [(Opens.coversTop_iff _ _).mp q.coversTop]
        exact trivial
      exact Opens.mem_iSup.mp hx
    obtain ⟨i, hi⟩ := point qA
    obtain ⟨j, hj⟩ := point qB
    obtain ⟨U, hU, hx, hle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ qA.X i ⊓ qB.X j from ⟨hi, hj⟩)
    letI := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    letI : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    let F : X.Modules ⥤ (Spec Γ(X, U)).Modules := Scheme.Modules.restrictFunctor hU.fromSpec
    letI : PreservesFiniteLimits F := restrict_preservesFiniteLimits hU.fromSpec
    obtain ⟨⟨PK, hPK⟩, ⟨PC, hPC⟩⟩ := finite_kernel_cokernel_spec (F.map f)
      (finite_presentation_affine_of_le hU (hle.trans inf_le_left)
        (qA.presentation i) (hqA.isFinite_presentation i))
      (finite_presentation_affine_of_le hU (hle.trans inf_le_right)
        (qB.presentation j) (hqB.isFinite_presentation j))
    let eK := PreservesKernel.iso F f
    let eC := PreservesCokernel.iso F f
    refine ⟨U, hU, hx, ⟨@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ eK.inv (Iso.isIso_inv eK) PK, ?_⟩, ⟨@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ eC.inv (Iso.isIso_inv eC) PC, ?_⟩⟩
    · constructor <;> constructor
      · exact hPK.isFiniteType_generators.finite
      · exact hPK.isFiniteType_relations.finite
    · constructor <;> constructor
      · exact hPC.isFiniteType_generators.finite
      · exact hPC.isFiniteType_relations.finite
  exact ⟨finite_presentation_of_affine_spec_cover _ (fun x ↦ by
      obtain ⟨U, hU, hmem, hk, _⟩ := H x
      exact ⟨U, hU, hmem, hk⟩),
    finite_presentation_of_affine_spec_cover _ (fun x ↦ by
      obtain ⟨U, hU, hmem, _, hc⟩ := H x
      exact ⟨U, hU, hmem, hc⟩)⟩

end

private noncomputable def reductionTopIso (X : Scheme.{u}) :
    X.nilradical.subscheme.toTopCat ≅ X.toTopCat :=
  TopCat.isoOfHomeo (reductionHomeomorph X)

private theorem reductionTopIso_hom (X : Scheme.{u}) :
    (reductionTopIso X).hom = X.nilradical.subschemeι.base := by
  ext x
  rfl

private theorem reduction_opens_isEquivalence (X : Scheme.{u}) :
    (TopologicalSpace.Opens.map X.nilradical.subschemeι.base).IsEquivalence := by
  rw [← reductionTopIso_hom]
  exact (TopologicalSpace.Opens.mapMapIso (reductionTopIso X)).isEquivalence_functor

private theorem reduction_opens_surjective (X : Scheme.{u}) :
    Function.Surjective (TopologicalSpace.Opens.map X.nilradical.subschemeι.base).op.obj := by
  let F := TopologicalSpace.Opens.map X.nilradical.subschemeι.base
  letI : F.IsEquivalence := reduction_opens_isEquivalence X
  intro U
  let e := F.objObjPreimageIso U.unop
  exact ⟨Opposite.op (F.objPreimage U.unop), congrArg Opposite.op
    (le_antisymm (leOfHom e.hom) (leOfHom e.inv))⟩

private noncomputable def reduction_fully_faithful (X : Scheme.{u}) :
    (redPush X).FullyFaithful := by
  let Y := X.nilradical.subscheme
  let i := X.nilradical.subschemeι
  let F := TopologicalSpace.Opens.map i.base
  letI : F.IsEquivalence := reduction_opens_isEquivalence X
  let W := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj F.op
  let α := i.toRingCatSheafHom.hom
  letI : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α :=
    reduction_locally_surjective X
  let P := PresheafOfModules.pushforward₀ F Y.ringCatSheaf.obj
  let convert {M N : Y.Modules} (g : (redPush X).obj M ⟶ (redPush X).obj N) :
      P.obj M.val ⟶ P.obj N.val :=
    (PresheafOfModules.restrictHomEquivOfIsLocallySurjective α
      ((F.sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj
          ⟨_, N.isSheaf⟩).property).symm
        g.val
  have hconvert {M N : Y.Modules} (g : (redPush X).obj M ⟶ (redPush X).obj N) :
      (PresheafOfModules.restrictScalars α).map (convert g) = g.val := by
    exact (PresheafOfModules.restrictHomEquivOfIsLocallySurjective α
      ((F.sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj
          ⟨_, N.isSheaf⟩).property).apply_symm_apply g.val
  let pre {M N : Y.Modules} (g : (redPush X).obj M ⟶ (redPush X).obj N) : M ⟶ N := by
    let g₀ := convert g
    let φ : M.val.presheaf ⟶ N.val.presheaf :=
      W.preimage ((PresheafOfModules.toPresheaf _).map g₀)
    have hφ : W.map φ = (PresheafOfModules.toPresheaf _).map g₀ := W.map_preimage _
    have happ (U) (m : M.val.obj (F.op.obj U)) : φ.app (F.op.obj U) m = g₀.app U m := by
      change (W.map φ).app U m = g₀.app U m
      rw [hφ]
      rfl
    exact ⟨PresheafOfModules.homMk φ fun U r m ↦ by
      obtain ⟨V, rfl⟩ := reduction_opens_surjective X U
      rw [happ, happ]
      exact (g₀.app V).hom.map_smul r m⟩
  refine { preimage := pre, map_preimage := ?_, preimage_map := ?_ }
  · intro M N g
    apply (SheafOfModules.forget _).map_injective
    have hp : P.map (pre g).val = convert g := by
      apply (PresheafOfModules.toPresheaf _).map_injective
      change W.map (W.preimage (X := M.val.presheaf) (Y := N.val.presheaf)
        ((PresheafOfModules.toPresheaf _).map (convert g))) = _
      exact W.map_preimage _
    change (PresheafOfModules.restrictScalars α).map (P.map (pre g).val) = g.val
    rw [hp, hconvert]
  · intro M N f
    apply (SheafOfModules.toSheaf _).map_injective
    apply (sheafToPresheaf _ _).map_injective
    apply W.map_injective
    change W.map (W.preimage (X := M.val.presheaf) (Y := N.val.presheaf)
      ((PresheafOfModules.toPresheaf _).map (convert ((redPush X).map f)))) =
        (PresheafOfModules.toPresheaf _).map (P.map f.val)
    refine (W.map_preimage (X := M.val.presheaf) (Y := N.val.presheaf) _).trans ?_
    apply congrArg (PresheafOfModules.toPresheaf _).map
    exact (PresheafOfModules.restrictHomEquivOfIsLocallySurjective α
      ((F.sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj
        ⟨_, N.isSheaf⟩).property).injective (hconvert ((redPush X).map f))

private theorem toSheaf_preserves_finite_colimits (X : Scheme.{u}) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) := by
  let R := X.ringCatSheaf
  let Q := PresheafOfModules.sheafification.{u} (R := R) (𝟙 R.obj)
  let T := SheafOfModules.toSheaf.{u} R
  haveI : PreservesFiniteColimits (Q ⋙ T) :=
    preservesFiniteColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
  let a : Q ⊣ SheafOfModules.forget.{u} R :=
    PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  let e : SheafOfModules.forget.{u} R ⋙ Q ≅ 𝟭 _ := asIso a.counit
  constructor
  intro J _ _
  constructor
  intro K
  let L := K ⋙ SheafOfModules.forget.{u} R
  haveI : PreservesColimit (L ⋙ Q) T := preservesColimit_of_preserves_colimit_cocone
    (isColimitOfPreserves Q (colimit.isColimit L))
    (isColimitOfPreserves (Q ⋙ T) (colimit.isColimit L))
  exact preservesColimit_of_iso_diagram T
    ((Functor.associator K _ Q) ≪≫ Functor.isoWhiskerLeft K e ≪≫ K.rightUnitor)

private theorem reduction_abPush_isEquivalence (X : Scheme.{u}) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} X.nilradical.subschemeι.base).IsEquivalence := by
  rw [← reductionTopIso_hom]
  let e := TopologicalSpace.Opens.mapMapIso (reductionTopIso X)
  let J := Opens.grothendieckTopology X
  let K := Opens.grothendieckTopology X.nilradical.subscheme
  let A := AddCommGrpCat.{u}
  letI : e.functor.IsContinuous J K := by
    change (TopologicalSpace.Opens.map (reductionTopIso X).hom).IsContinuous
      (Opens.grothendieckTopology X.toTopCat) (Opens.grothendieckTopology
        X.nilradical.subscheme.toTopCat)
    infer_instance
  letI : e.inverse.IsContinuous K J := by
    change (TopologicalSpace.Opens.map (reductionTopIso X).inv).IsContinuous
      (Opens.grothendieckTopology X.nilradical.subscheme.toTopCat)
        (Opens.grothendieckTopology X.toTopCat)
    infer_instance
  let E := CategoryTheory.Equivalence.mk
    (e.functor.sheafPushforwardContinuous A J K) (e.inverse.sheafPushforwardContinuous A K J)
    ((Functor.sheafPushforwardContinuousComp' e.counitIso A K J K) ≪≫
      Functor.sheafPushforwardContinuousId A K).symm
    ((Functor.sheafPushforwardContinuousComp' e.unitIso.symm A J K J) ≪≫
      Functor.sheafPushforwardContinuousId A J)
  exact E.isEquivalence_functor

private theorem reduction_push_preserves_finite_colimits (X : Scheme.{u}) :
    PreservesFiniteColimits (redPush X) := by
  letI : PreservesFiniteColimits (SheafOfModules.toSheaf.{u}
      X.nilradical.subscheme.ringCatSheaf) := toSheaf_preserves_finite_colimits _
  let A := TopCat.Sheaf.pushforward AddCommGrpCat.{u} X.nilradical.subschemeι.base
  letI : A.IsEquivalence := reduction_abPush_isEquivalence X
  letI : PreservesColimitsOfSize.{0, 0} A := Adjunction.isEquivalence_preservesColimits A
  have hA : PreservesFiniteColimits A := PreservesColimitsOfSize.preservesFiniteColimits A
  let T := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  haveI : PreservesFiniteColimits T := toSheaf_preserves_finite_colimits X
  have hcomp : PreservesFiniteColimits (redPush X ⋙ T) := by
    change PreservesFiniteColimits
      (SheafOfModules.toSheaf.{u} X.nilradical.subscheme.ringCatSheaf ⋙ A)
    exact @comp_preservesFiniteColimits _ _ _ _ _ _
      (SheafOfModules.toSheaf.{u} _) A (toSheaf_preserves_finite_colimits _) hA
  have hT : ReflectsFiniteColimits T :=
    reflectsFiniteColimitsOfReflectsIsomorphisms T
  exact @preservesFiniteColimits_of_reflects_of_preserves _ _ _ _ _ _ (redPush X) T hcomp hT

private noncomputable def pullbackUnitIso {Y X : Scheme.{u}} (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit X.ringCatSheaf) ≅
      SheafOfModules.unit Y.ringCatSheaf := by
  let F := TopologicalSpace.Opens.map f.base
  haveI : PreservesLimit (Functor.empty.{0} X.Opens) F :=
    preservesTerminal_of_iso F
      ((F.mapIso (terminalIsoIsTerminal (isTerminalTop (α := X.Opens)))) ≪≫
        (terminalIsoIsTerminal (isTerminalTop (α := Y.Opens))).symm)
  letI : F.Final := inferInstance
  letI : (SheafOfModules.pushforward.{u} (F := F) f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  let a := SheafOfModules.pullbackObjUnitToUnit (F := F) f.toRingCatSheafHom
  have ha : IsIso a := by
    dsimp only [a]
    rw [isIso_iff_coyoneda_map_bijective]
    intro M
    rw [← ((SheafOfModules.pullbackPushforwardAdjunction.{u} (F := F)
      f.toRingCatSheafHom).homEquiv _ _).bijective.of_comp_iff',
      ← (SheafOfModules.unitHomEquiv _).bijective.of_comp_iff']
    convert! (SheafOfModules.bijective_pushforwardSections (F := F)
      f.toRingCatSheafHom M).comp (SheafOfModules.unitHomEquiv _).bijective
    ext g : 1
    dsimp
    refine Eq.trans (congrArg _ ?_) (SheafOfModules.pushforwardSections_unitHomEquiv _ g).symm
    simp only [Adjunction.homEquiv_naturality_right]
    exact congrArg (· ≫ _) (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit (F := F) f.toRingCatSheafHom)
  exact @asIso _ _ _ _ a ha

private theorem finitePresentation_pullback {Y X : Scheme.{u}} (f : Y ⟶ X)
    (M : CoherentSheaf X) : FP ((Scheme.Modules.pullback f).obj M.1) := by
  obtain ⟨q, hq⟩ := M.2.exists_quasicoherentData
  letI : q.IsFinitePresentation := hq
  let V (i : q.I) := f ⁻¹ᵁ q.X i
  let N := (Scheme.Modules.pullback f).obj M.1
  have hV : (Opens.grothendieckTopology Y).CoversTop V := by
    exact (Opens.coversTop_iff _ V).mpr
      (f.iSup_preimage_eq_top ((Opens.coversTop_iff _ q.X).mp q.coversTop))
  let P (i : q.I) : (N.over (V i)).Presentation := by
    let U : X.Opens := q.X i
    let g := morphismRestrict f U
    let E := Scheme.Modules.overEquiv U
    let E' := Scheme.Modules.overEquiv (V i)
    let H := E.functor ⋙ Scheme.Modules.pullback g ⋙ E'.inverse
    let e : H.obj (M.1.over U) ≅ N.over (V i) :=
      E'.inverse.mapIso
        ((Scheme.Modules.pullback g).mapIso ((Scheme.Modules.overFunctorEquiv U).app M.1) ≪≫
          (Scheme.Modules.pullback g).mapIso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M.1) ≪≫
          (Scheme.Modules.pullbackComp g U.ι).app M.1 ≪≫
          (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U)).app M.1 ≪≫
          ((Scheme.Modules.pullbackComp (V i).ι f).app M.1).symm ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback (V i).ι).app N).symm ≪≫
          ((Scheme.Modules.overFunctorEquiv (V i)).app N).symm) ≪≫
        (E'.unitIso.app _).symm
    let η : H.obj (SheafOfModules.unit _) ≅ SheafOfModules.unit _ :=
      E'.inverse.mapIso
        ((Scheme.Modules.pullback g).mapIso (U.sheafOfModulesEquivOverUnit X.ringCatSheaf) ≪≫
          pullbackUnitIso g) ≪≫ (V i).sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf
    exact ((q.presentation i).map H η.symm).ofIsIso e.hom
  let q' : SheafOfModules.QuasicoherentData.{u, u, u, u} (R := Y.ringCatSheaf) N :=
    { I := q.I, X := V, coversTop := hV, presentation := P }
  constructor
  refine ⟨q', ?_⟩
  constructor
  intro i
  constructor <;> constructor
  · change Finite (q.presentation i).generators.I
    exact (hq.isFinite_presentation i).isFiniteType_generators.finite
  · change Finite (q.presentation i).relations.I
    exact (hq.isFinite_presentation i).isFiniteType_relations.finite

private theorem reduction_pull_fp {X : Scheme.{u}} (M : CoherentSheaf X) :
    FP ((redPull X).obj M.1) :=
  finitePresentation_pullback _ M

section
open Scheme.Modules Opposite TopCat

private noncomputable def pushSquare {X Y A B : Scheme.{u}}
    (i : Y ⟶ X) (f : A ⟶ X) (g : B ⟶ Y) (j : B ⟶ A)
    (h : g ≫ i = j ≫ f) :
    pushforward g ⋙ pushforward i ≅ pushforward j ⋙ pushforward f :=
  pushforwardComp g i ≪≫ pushforwardCongr h ≪≫ (pushforwardComp j f).symm

private noncomputable def restrictPushMap {X Y A B : Scheme.{u}}
    (i : Y ⟶ X) (f : A ⟶ X) (g : B ⟶ Y) (j : B ⟶ A)
    [IsOpenImmersion f] [IsOpenImmersion g] (h : g ≫ i = j ≫ f) :
    pushforward i ⋙ restrictFunctor f ⟶ restrictFunctor g ⋙ pushforward j :=
  { app := fun M ↦
    (restrictFunctor f).map ((pushforward i).map ((restrictAdjunction g).unit.app M)) ≫
    (restrictFunctor f).map ((pushSquare i f g j h).hom.app ((restrictFunctor g).obj M)) ≫
    (restrictAdjunction f).counit.app ((pushforward j).obj ((restrictFunctor g).obj M))
    naturality := by
      intro M N k
      have h₁ : k ≫ (restrictAdjunction g).unit.app N =
          (restrictAdjunction g).unit.app M ≫
            (pushforward g).map ((restrictFunctor g).map k) :=
        (restrictAdjunction g).unit.naturality k
      have h₂ := (pushSquare i f g j h).hom.naturality ((restrictFunctor g).map k)
      have h₃ : (restrictFunctor f).map
            ((pushforward f).map ((pushforward j).map ((restrictFunctor g).map k))) ≫
          (restrictAdjunction f).counit.app ((pushforward j).obj ((restrictFunctor g).obj N)) =
          (restrictAdjunction f).counit.app ((pushforward j).obj ((restrictFunctor g).obj M)) ≫
            (pushforward j).map ((restrictFunctor g).map k) :=
        (restrictAdjunction f).counit.naturality ((pushforward j).map ((restrictFunctor g).map k))
      dsimp only [Functor.comp_map] at h₂
      simp only [Functor.comp_map, Category.assoc]
      rw [← Functor.map_comp_assoc, ← Functor.map_comp, h₁, Functor.map_comp, Functor.map_comp]
      simp only [Functor.map_comp, Category.assoc]
      slice_lhs 2 3 => rw [← Functor.map_comp, h₂, Functor.map_comp]
      simp only [Functor.map_comp, Category.assoc, h₃] }

private theorem restrictPushMap_isIso {X Y A B : Scheme.{u}}
    (i : Y ⟶ X) (f : A ⟶ X) (g : B ⟶ Y) (j : B ⟶ A)
    [IsOpenImmersion f] [IsOpenImmersion g] (h : g ≫ i = j ≫ f)
    (H : ∀ U : A.Opens, g ''ᵁ (j ⁻¹ᵁ U) = i ⁻¹ᵁ (f ''ᵁ U)) :
    IsIso (restrictPushMap i f g j h) := by
  letI (M : Y.Modules) : IsIso ((restrictPushMap i f g j h).app M) := by
    let k := (restrictFunctor f).map ((pushforward i).map ((restrictAdjunction g).unit.app M))
    have hk : IsIso k := by
      apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
      intro U
      let V := f ''ᵁ U
      let V' := i ⁻¹ᵁ V
      have he : g ''ᵁ (g ⁻¹ᵁ V') = V' := by
        have eq : g ⁻¹ᵁ V' = j ⁻¹ᵁ U := by
          change g ⁻¹ᵁ (i ⁻¹ᵁ (f ''ᵁ U)) = _
          rw [← Scheme.Hom.comp_preimage, h, Scheme.Hom.comp_preimage, f.preimage_image_eq]
        rw [eq, H]
      have eq : homOfLE (g.image_preimage_le V') = eqToHom he := Subsingleton.elim _ _
      change IsIso (M.presheaf.map (homOfLE (g.image_preimage_le V')).op)
      rw [eq]
      exact Functor.map_isIso _ _
    letI : IsIso k := hk
    change IsIso (k ≫
      (restrictFunctor f).map ((pushSquare i f g j h).hom.app ((restrictFunctor g).obj M)) ≫
      (restrictAdjunction f).counit.app ((pushforward j).obj ((restrictFunctor g).obj M)))
    exact IsIso.comp_isIso
  exact NatIso.isIso_of_isIso_app _

private noncomputable def spec_global_push_iso {R S : CommRingCat.{u}} (α : R ⟶ S) :
    pushforward (Spec.map α) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars α.hom := by
  let E := TopCat.Sheaf.forget (ModuleCat R) (Spec R).toTopCat ⋙
    (CategoryTheory.evaluation _ _).obj (op ⊤)
  exact Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso α) E

private theorem affine_reduction_square {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    let i := X.nilradical.subschemeι
    let hV := hU.preimage i
    hV.fromSpec ≫ i = Spec.map (i.app U) ≫ hU.fromSpec := by
  dsimp only
  rw [Scheme.Hom.app_eq_appLE]
  exact (hU.SpecMap_appLE_fromSpec X.nilradical.subschemeι
    (hU.preimage X.nilradical.subschemeι) le_rfl).symm

private theorem affine_reduction_square_image {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    let i := X.nilradical.subschemeι
    let hV := hU.preimage i
    ∀ W : (Spec Γ(X, U)).Opens,
      hV.fromSpec ''ᵁ (Spec.map (i.app U) ⁻¹ᵁ W) = i ⁻¹ᵁ (hU.fromSpec ''ᵁ W) := by
  intro i hV W
  let f := hU.fromSpec
  let g := hV.fromSpec
  let j := Spec.map (i.app U)
  have hs (a : (Spec Γ(X.nilradical.subscheme, i ⁻¹ᵁ U))) : i (g a) = f (j a) :=
    congrArg (fun m : Spec Γ(X.nilradical.subscheme, i ⁻¹ᵁ U) ⟶ X ↦ m a)
      (affine_reduction_square hU)
  ext y
  change (∃ z, j z ∈ W ∧ g z = y) ↔ ∃ z, z ∈ W ∧ f z = i y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨j z, hz, (hs z).symm⟩
  · rintro ⟨z, hz, hz'⟩
    have hy : y ∈ g.opensRange := by
      rw [hV.opensRange_fromSpec]
      show i y ∈ U
      rw [← hU.opensRange_fromSpec]
      exact ⟨z, hz'⟩
    obtain ⟨w, rfl⟩ := hy
    have hw : j w = z := f.isOpenEmbedding.injective ((hs w).symm.trans hz'.symm)
    exact ⟨w, hw ▸ hz, rfl⟩

end

section
open Scheme.Modules Opposite TopCat TopologicalSpace

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 2000 in
private theorem reduction_push_fp {X : Scheme.{u}} [IsNoetherian X]
    (M : CoherentSheaf X.nilradical.subscheme) : FP ((redPush X).obj M.1) := by
  let Y := X.nilradical.subscheme
  let i := X.nilradical.subschemeι
  obtain ⟨q, hq⟩ := M.2.exists_quasicoherentData
  apply finite_presentation_of_affine_spec_cover
  intro x
  let y := (reductionHomeomorph X).symm x
  have hy : i y = x := (reductionHomeomorph X).apply_symm_apply x
  have hm : y ∈ iSup q.X := by
    rw [(Opens.coversTop_iff _ _).mp q.coversTop]
    exact trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hm
  let W : X.Opens := (Opens.map (reductionTopIso X).inv).obj (q.X k)
  have hx : x ∈ W := hk
  obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  let V : Y.Opens := i ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage i
  have hVW : V ≤ q.X k := by
    intro z hz
    have hw := hUW hz
    change (reductionHomeomorph X).symm (i z) ∈ q.X k at hw
    exact (reductionHomeomorph X).symm_apply_apply z ▸ hw
  letI : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  letI : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let N := M.1.restrict hV.fromSpec
  obtain ⟨P, hP⟩ := finite_presentation_affine_of_le hV hVW
    (q.presentation k) (hq.isFinite_presentation k)
  obtain ⟨A, hA, ⟨eA⟩⟩ := finite_tilde_of_global_presentation (R := Γ(Y, V)) P hP
  let α := i.app U
  let N' := (pushforward (Spec.map α)).obj N
  let B := (moduleSpecΓFunctor (R := Γ(Y, V))).obj N
  let eB : A ≅ B := tilde.isoTop A ≪≫ (moduleSpecΓFunctor (R := Γ(Y, V))).mapIso eA
  letI : Module.Finite Γ(Y, V) A := hA
  have hB : Module.Finite Γ(Y, V) B :=
    Module.Finite.of_surjective eB.hom.hom
      ((ConcreteCategory.isIso_iff_bijective _).mp (Iso.isIso_hom eB)).surjective
  let D := (ModuleCat.restrictScalars α.hom).obj B
  letI : Module Γ(Y, V) D := B.isModule
  letI : Module.Finite Γ(Y, V) D := hB
  letI : Algebra Γ(X, U) Γ(Y, V) := α.hom.toAlgebra
  letI : Module.Finite Γ(X, U) Γ(Y, V) :=
    RingHom.Finite.of_surjective α.hom (X.nilradical.subschemeι_app_surjective ⟨U, hU⟩)
  letI : IsScalarTower Γ(X, U) Γ(Y, V) D := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI : Module.Finite Γ(X, U) D := Module.Finite.trans Γ(Y, V) D
  let C := (moduleSpecΓFunctor (R := Γ(X, U))).obj N'
  let eD : C ≅ D := (spec_global_push_iso α).app N
  letI : Module.Finite Γ(X, U) C :=
    Module.Finite.of_surjective eD.inv.hom
      ((ConcreteCategory.isIso_iff_bijective _).mp (Iso.isIso_inv eD)).surjective
  letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨Q, hQ⟩ := finite_global_presentation_of_tilde C
  have hN : IsIso N.fromTildeΓ := isIso_fromTildeΓ_of_presentation N P
  have hN' : IsIso N'.fromTildeΓ :=
    @isIso_fromTildeΓ_pushforward Γ(X, U) Γ(Y, V) α N hN
  let t := restrictPushMap i hU.fromSpec hV.fromSpec (Spec.map α) (affine_reduction_square hU)
  letI : IsIso t := restrictPushMap_isIso i hU.fromSpec hV.fromSpec (Spec.map α)
    (affine_reduction_square hU) (affine_reduction_square_image hU)
  let e : tilde C ≅ ((redPush X).obj M.1).restrict hU.fromSpec :=
    (@asIso _ _ _ _ N'.fromTildeΓ hN') ≪≫ (asIso (t.app M.1)).symm
  refine ⟨U, hU, hxU, ⟨@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ e.hom
    (Iso.isIso_hom e) Q, ?_⟩⟩
  constructor <;> constructor
  · exact hQ.isFiniteType_generators.finite
  · exact hQ.isFiniteType_relations.finite

end

private theorem mates_unit
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {L : C ⥤ D} {R : D ⥤ C} {L' : D ⥤ F} {R' : F ⥤ D}
    {P : C ⥤ E} {Q : E ⥤ C} {P' : E ⥤ F} {Q' : F ⥤ E}
    (a : L ⊣ R) (b : L' ⊣ R') (c : P ⊣ Q) (d : P' ⊣ Q')
    (k : R' ⋙ R ≅ Q' ⋙ Q) (M : C) :
    ∃ e : P'.obj (P.obj M) ≅ L'.obj (L.obj M),
      d.unit.app (P.obj M) ≫ Q'.map e.hom =
        P.map (a.unit.app M) ≫ P.map (R.map (b.unit.app (L.obj M))) ≫
          P.map (k.hom.app (L'.obj (L.obj M))) ≫
          c.counit.app (Q'.obj (L'.obj (L.obj M))) := by
  let e := (conjugateIsoEquiv (a.comp b) (c.comp d)).symm k
  refine ⟨e.app M, ?_⟩
  have he : (conjugateEquiv (a.comp b) (c.comp d)).symm k.hom = e.hom := rfl
  have H := unit_conjugateEquiv_symm (a.comp b) (c.comp d) k.hom M
  rw [he] at H
  apply (c.homEquiv M _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  let A := L'.obj (L.obj M)
  let q := Q'.obj A
  let p : M ⟶ Q.obj q :=
    a.unit.app M ≫ R.map (b.unit.app (L.obj M)) ≫ k.hom.app A
  calc
    _ = p := by
      simpa only [p, A, Adjunction.comp_unit_app, Functor.comp_map, Functor.map_comp,
        Category.assoc, Iso.app_hom, q, Functor.comp_obj, Functor.id_obj] using H.symm
    _ = p ≫ c.unit.app (Q.obj q) ≫ Q.map (c.counit.app q) := by
      rw [c.right_triangle_components, Category.comp_id]
    _ = _ := by
      have hn : p ≫ c.unit.app (Q.obj q) = c.unit.app M ≫ Q.map (P.map p) :=
        c.unit.naturality p
      rw [← Category.assoc, hn, Category.assoc, ← Q.map_comp]
      simp only [p, q, A, Functor.map_comp, Functor.comp_map, Functor.comp_obj,
        Functor.id_map, Functor.id_obj, Category.assoc]

private theorem mates_composite_unit
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {L : C ⥤ D} {R : D ⥤ C} {L' : D ⥤ F} {R' : F ⥤ D}
    {P : C ⥤ E} {Q : E ⥤ C} {P' : E ⥤ F} {Q' : F ⥤ E}
    (a : L ⊣ R) (b : L' ⊣ R') (c : P ⊣ Q) (d : P' ⊣ Q')
    (k : R' ⋙ R ≅ Q' ⋙ Q) (M : C) [IsIso (a.unit.app M)] :
    ∃ e : L'.obj (L.obj M) ≅ P'.obj (P.obj M),
      R.map (b.unit.app (L.obj M)) ≫ k.hom.app (L'.obj (L.obj M)) ≫
          Q.map (Q'.map e.hom) =
        (asIso (a.unit.app M)).inv ≫ c.unit.app M ≫
          Q.map (d.unit.app (P.obj M)) := by
  let e := (conjugateIsoEquiv (a.comp b) (c.comp d)).symm k
  refine ⟨(e.app M).symm, ?_⟩
  have he : (conjugateEquiv (a.comp b) (c.comp d)).symm k.hom = e.hom := rfl
  have H := unit_conjugateEquiv_symm (a.comp b) (c.comp d) k.hom M
  rw [he] at H
  apply (cancel_epi (a.unit.app M)).mp
  let G := Q' ⋙ Q
  calc
    _ = ((a.comp b).unit.app M ≫ k.hom.app (L'.obj (L.obj M))) ≫
        G.map (e.inv.app M) := by
      simp only [Adjunction.comp_unit_app, G, Functor.comp_map, Category.assoc, Iso.app_inv,
        Iso.symm_hom]
    _ = (c.comp d).unit.app M := by
      rw [show (a.comp b).unit.app M ≫ k.hom.app (L'.obj (L.obj M)) = _ from H, Category.assoc]
      change (c.comp d).unit.app M ≫ G.map (e.hom.app M) ≫ G.map (e.inv.app M) = _
      rw [← G.map_comp, Iso.hom_inv_id_app, G.map_id]
      exact Category.comp_id _
    _ = _ := by
      rw [← Category.assoc, asIso_inv, IsIso.hom_inv_id, Category.id_comp]
      exact Adjunction.comp_unit_app c d M

section
open scoped TensorProduct

private theorem extend_unit_quotient {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (M : ModuleCat.{u} R) :
    Function.Surjective ((ModuleCat.extendRestrictScalarsAdj f).unit.app M) ∧
      LinearMap.ker ((ModuleCat.extendRestrictScalarsAdj f).unit.app M).hom =
        RingHom.ker f • (⊤ : Submodule R M) := by
  letI : Algebra R S := f.toAlgebra
  let q := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hf
  let e := TensorProduct.congr q.symm.toLinearEquiv (LinearEquiv.refl R M) ≪≫ₗ
    TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f)
  have he (m : M) :
      e (((ModuleCat.extendRestrictScalarsAdj f).unit.app M) m) = Submodule.Quotient.mk m := by
    rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
    change TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f)
      (q.symm 1 ⊗ₜ[R] m) = _
    rw [map_one]
    exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (RingHom.ker f) m
  refine ⟨fun y ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (e y)
    exact ⟨m, e.injective ((he m).trans hm)⟩
  · ext m
    rw [LinearMap.mem_ker]
    change ((ModuleCat.extendRestrictScalarsAdj f).unit.app M) m = 0 ↔ _
    constructor
    · intro hm
      exact (Submodule.Quotient.mk_eq_zero _).mp ((he m).symm.trans (hm ▸ e.map_zero))
    · intro hm
      exact e.injective ((he m).trans (((Submodule.Quotient.mk_eq_zero _).mpr hm).trans e.map_zero.symm))

end

section
open Scheme.Modules Opposite TopCat

set_option maxHeartbeats 900000 in
private theorem spec_unit_compare {R S : CommRingCat.{u}} (α : R ⟶ S)
    (N : (Spec R).Modules) [N.IsQuasicoherent] :
    let A := (moduleSpecΓFunctor (R := R)).obj N
    let f := (moduleSpecΓFunctor (R := R)).map
      ((pullbackPushforwardAdjunction (Spec.map α)).unit.app N)
    let q := (ModuleCat.extendRestrictScalarsAdj α.hom).unit.app A
    ∃ e : _ ≅ _, f ≫ e.hom = q := by
  let E := moduleSpecΓFunctor (R := R)
  let A := E.obj N
  let d := pullbackPushforwardAdjunction (Spec.map α)
  let b := ModuleCat.extendRestrictScalarsAdj α.hom
  let a := tilde.adjunction (R := R)
  let c := tilde.adjunction (R := S)
  let k := spec_global_push_iso α
  let G := moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars α.hom
  have hN : IsIso N.fromTildeΓ := @Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent R N inferInstance
  let eN : (tilde.functor R).obj A ≅ N := @asIso _ _ _ _ N.fromTildeΓ hN
  obtain ⟨e, h⟩ := mates_composite_unit a d b c k A
  let e₁ := E.mapIso ((pushforward (Spec.map α)).mapIso ((Scheme.Modules.pullback (Spec.map α)).mapIso eN))
  let e₂ := (ModuleCat.restrictScalars α.hom).mapIso (asIso (c.unit.app ((ModuleCat.extendScalars α.hom).obj A)))
  refine ⟨e₁.symm ≪≫ k.app _ ≪≫ G.mapIso e ≪≫ e₂.symm, ?_⟩
  have hn : E.map (d.unit.app N) ≫ e₁.inv =
      E.map eN.inv ≫ E.map (d.unit.app ((tilde.functor R).obj A)) := by
    have hn := congrArg E.map (d.unit.naturality eN.inv).symm
    simpa only [Functor.map_comp, Functor.comp_map, Functor.id_map, e₁, Functor.mapIso_inv,
      Functor.comp_obj, Functor.id_obj] using hn
  have he : E.map eN.inv = a.unit.app A := by
    apply (cancel_mono (E.map eN.hom)).mp
    rw [← E.map_comp, eN.inv_hom_id, E.map_id]
    exact (a.right_triangle_components N).symm
  let f := E.map (d.unit.app ((tilde.functor R).obj A))
  let k₀ := k.hom.app ((Scheme.Modules.pullback (Spec.map α)).obj ((tilde.functor R).obj A))
  have hh : f ≫ k₀ ≫ G.map e.hom =
      (asIso (a.unit.app A)).inv ≫ b.unit.app A ≫ e₂.hom := h
  change E.map (d.unit.app N) ≫ (e₁.symm ≪≫ k.app _ ≪≫ G.mapIso e ≪≫ e₂.symm).hom = b.unit.app A
  calc
    _ = a.unit.app A ≫ (f ≫ k₀ ≫ G.map e.hom) ≫ e₂.inv := by
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
      rw [← Category.assoc (E.map (d.unit.app N)), hn, he]
      rfl
    _ = _ := by
      rw [hh]
      simp only [Category.assoc, e₂.hom_inv_id, Category.comp_id]
      rw [← Category.assoc (a.unit.app A), asIso_inv, IsIso.hom_inv_id, Category.id_comp]
      exact Category.comp_id _

private theorem unit_surjective_ker_of_compare {R : Type u} [CommRing R]
    {A B C : ModuleCat.{u} R} {f : A ⟶ B} {g : A ⟶ C}
    (e : B ≅ C) (h : f ≫ e.hom = g) :
    (Function.Surjective f ↔ Function.Surjective g) ∧
      LinearMap.ker f.hom = LinearMap.ker g.hom := by
  have hh (x : A) : e.hom (f x) = g x := by
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
  have hb := (ConcreteCategory.isIso_iff_bijective e.hom).mp (Iso.isIso_hom e)
  constructor
  · constructor
    · intro hf y
      obtain ⟨z, rfl⟩ := hb.surjective y
      obtain ⟨x, rfl⟩ := hf z
      exact ⟨x, (hh x).symm⟩
    · intro hg y
      obtain ⟨x, hx⟩ := hg (e.hom y)
      exact ⟨x, hb.injective ((hh x).trans hx)⟩
  · ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change f x = 0 ↔ g x = 0
    rw [← hh, ← e.hom.hom.map_zero]
    exact hb.injective.eq_iff.symm

private theorem spec_unit_quotient {R S : CommRingCat.{u}} (α : R ⟶ S)
    (hα : Function.Surjective α) (N : (Spec R).Modules) [N.IsQuasicoherent] :
    let E := moduleSpecΓFunctor (R := R)
    let f := E.map ((pullbackPushforwardAdjunction (Spec.map α)).unit.app N)
    Function.Surjective f ∧
      LinearMap.ker f.hom = RingHom.ker α.hom • (⊤ : Submodule R (E.obj N)) := by
  obtain ⟨e, h⟩ := spec_unit_compare α N
  obtain ⟨hs, hk⟩ := unit_surjective_ker_of_compare e h
  obtain ⟨H, K⟩ := extend_unit_quotient α.hom hα ((moduleSpecΓFunctor (R := R)).obj N)
  exact ⟨hs.mpr H, hk.trans K⟩

end

section
open Scheme.Modules Opposite TopCat

private noncomputable def chartEval {X : Scheme.{u}} (U : X.affineOpens) :
    X.Modules ⥤ ModuleCat.{u} Γ(X, U.1) :=
  letI := U.2.isOpenImmersion_fromSpec
  restrictFunctor U.2.fromSpec ⋙ moduleSpecΓFunctor

private theorem chartEval_preservesFiniteLimits {X : Scheme.{u}} (U : X.affineOpens) :
    PreservesFiniteLimits (chartEval U) := by
  letI := U.2.isOpenImmersion_fromSpec
  letI := restrict_preservesFiniteLimits U.2.fromSpec
  letI : (moduleSpecΓFunctor (R := Γ(X, U.1))).IsRightAdjoint :=
    (tilde.adjunction (R := Γ(X, U.1))).isRightAdjoint
  exact comp_preservesFiniteLimits _ _

private theorem chart_image_top {X : Scheme.{u}} (U : X.affineOpens) :
    letI := U.2.isOpenImmersion_fromSpec
    U.2.fromSpec ''ᵁ ⊤ = U.1 := by
  rw [Scheme.Hom.image_top_eq_opensRange, U.2.opensRange_fromSpec]

private noncomputable def chartSectionsIso {X : Scheme.{u}} (U : X.affineOpens)
    (M : X.Modules) :
    (forget₂ (ModuleCat.{u} Γ(X, U.1)) AddCommGrpCat.{u}).obj ((chartEval U).obj M) ≅
      Γ(M, U.1) := by
  letI := U.2.isOpenImmersion_fromSpec
  exact M.presheaf.mapIso (eqToIso (chart_image_top U)).op.symm

private theorem chartEval_surjective {X : Scheme.{u}} (U : X.affineOpens)
    {M N : X.Modules} (f : M ⟶ N)
    (hf : Function.Surjective ((chartEval U).map f)) : Function.Surjective (f.app U.1) := by
  letI := U.2.isOpenImmersion_fromSpec
  let e := chartSectionsIso U M
  let e' := chartSectionsIso U N
  intro y
  obtain ⟨x, hx⟩ := hf (e'.inv y)
  refine ⟨e.hom x, ?_⟩
  let F := forget₂ (ModuleCat.{u} Γ(X, U.1)) AddCommGrpCat.{u}
  have hn : F.map ((chartEval U).map f) ≫ e'.hom = e.hom ≫ f.app U.1 :=
    (f.mapPresheaf.naturality (eqToIso (chart_image_top U)).op.inv).symm
  have hn' : f.app U.1 (e.hom x) = e'.hom (((chartEval U).map f) x) := by
    change (e.hom ≫ f.app U.1) x = (F.map ((chartEval U).map f) ≫ e'.hom) x
    rw [hn]
  rw [hn', hx]
  exact e'.inv_hom_id_apply y

set_option maxHeartbeats 900000 in
private theorem reduction_chart_unit {X : Scheme.{u}} (U : X.affineOpens)
    (M : CoherentSheaf X) :
    let E := chartEval U
    let p := E.map ((redAdj X).unit.app M.1)
    Function.Surjective p ∧
      LinearMap.ker p.hom = X.nilradical.ideal U • (⊤ : Submodule Γ(X, U.1) (E.obj M.1)) := by
  let i := X.nilradical.subschemeι
  let hV := U.2.preimage i
  let f := U.2.fromSpec
  let g := hV.fromSpec
  let α := i.app U.1
  let j := Spec.map α
  letI : IsOpenImmersion f := U.2.isOpenImmersion_fromSpec
  letI : IsOpenImmersion g := hV.isOpenImmersion_fromSpec
  let h : g ≫ i = j ≫ f := affine_reduction_square U.2
  let R := restrictFunctor f
  let N := R.obj M.1
  let E := moduleSpecΓFunctor (R := Γ(X, U.1))
  let D := pullbackPushforwardAdjunction j
  obtain ⟨e, he⟩ := mates_unit (redAdj X) (restrictAdjunction g)
    (restrictAdjunction f) D (pushSquare i f g j h) M.1
  let t := restrictPushMap i f g j h
  letI : IsIso t := restrictPushMap_isIso i f g j h (affine_reduction_square_image U.2)
  let T := asIso (t.app ((redPull X).obj M.1))
  let K := (pushforward j).mapIso e
  have he' : D.unit.app N ≫ K.hom = R.map ((redAdj X).unit.app M.1) ≫ T.hom := by
    simpa only [T, t, asIso_hom, K, Functor.mapIso_hom, restrictPushMap, Category.assoc] using he
  have hk : R.map ((redAdj X).unit.app M.1) ≫ (T ≪≫ K.symm).hom = D.unit.app N := by
    apply (cancel_mono K.hom).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, K.inv_hom_id, Category.comp_id]
    exact he'.symm
  have hh : E.map (R.map ((redAdj X).unit.app M.1)) ≫ (E.mapIso (T ≪≫ K.symm)).hom =
      E.map (D.unit.app N) := by
    rw [Functor.mapIso_hom, ← E.map_comp, hk]
  obtain ⟨hs, hker⟩ := unit_surjective_ker_of_compare (E.mapIso (T ≪≫ K.symm)) hh
  obtain ⟨q, _⟩ := M.2.exists_quasicoherentData
  letI : M.1.IsQuasicoherent := q.isQuasicoherent
  letI : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f M.1
  obtain ⟨hq, hq'⟩ := spec_unit_quotient α (X.nilradical.subschemeι_app_surjective U) N
  refine ⟨hs.mpr hq, hker.trans (hq'.trans ?_)⟩
  exact congrArg (fun I : Ideal Γ(X, U.1) ↦ I • (⊤ : Submodule Γ(X, U.1) (E.obj N)))
    (X.nilradical.ker_subschemeι_app U)

end

section
open Opposite TopCat TopologicalSpace

private theorem reduction_unit_epi {X : Scheme.{u}} (M : CoherentSheaf X) :
    Epi ((redAdj X).unit.app M.1) := by
  let T := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  let f := (redAdj X).unit.app M.1
  have he : Epi (T.map f) := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi (T.map f)).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff (T.map f).hom).mpr
    intro W t x hx
    obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    exact ⟨U, hUW, chartEval_surjective ⟨U, hU⟩ f (reduction_chart_unit ⟨U, hU⟩ M).1 _, hxU⟩
  letI : T.ReflectsEpimorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).ReflectsEpimorphisms
  exact T.epi_of_epi_map he

private theorem reduction_kernel_fp {X : Scheme.{u}} [IsNoetherian X] (M : CoherentSheaf X) :
    FP (redKernel X M.1) := by
  let N : CoherentSheaf X.nilradical.subscheme := ⟨_, reduction_pull_fp M⟩
  let P : CoherentSheaf X := ⟨_, reduction_push_fp N⟩
  exact (coherent_kernels_cokernels X (A := M) (B := P) ((redAdj X).unit.app M.1)).1

private theorem reduction_kernel_range {X : Scheme.{u}} (U : X.affineOpens)
    (M : CoherentSheaf X) :
    let E := chartEval U
    LinearMap.range (E.map (kernel.ι ((redAdj X).unit.app M.1))).hom ≤
      X.nilradical.ideal U • (⊤ : Submodule Γ(X, U.1) (E.obj M.1)) := by
  let E := chartEval U
  letI : E.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  let f := (redAdj X).unit.app M.1
  have h : E.map (kernel.ι f) ≫ E.map f = 0 := by
    rw [← E.map_comp, kernel.condition, E.map_zero]
  change LinearMap.range (E.map (kernel.ι f)).hom ≤ _
  rw [← (reduction_chart_unit U M).2]
  rintro _ ⟨m, rfl⟩
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) m

private theorem iterate_kernel_range {X : Scheme.{u}} [IsNoetherian X] (U : X.affineOpens)
    (n : ℕ) (M : CoherentSheaf X) :
    let E := chartEval U
    ∃ f : (redKernel X)^[n] M.1 ⟶ M.1, Mono f ∧
      LinearMap.range (E.map f).hom ≤
        (X.nilradical.ideal U) ^ n • (⊤ : Submodule Γ(X, U.1) (E.obj M.1)) := by
  let E := chartEval U
  let I := X.nilradical.ideal U
  induction n generalizing M with
  | zero =>
    change ∃ f : M.1 ⟶ M.1, Mono f ∧ _
    exact ⟨𝟙 M.1, inferInstance, by rw [pow_zero, one_smul]; exact le_top⟩
  | succ n ih =>
    dsimp only
    rw [Function.iterate_succ_apply]
    let N : CoherentSheaf X := ⟨_, reduction_kernel_fp M⟩
    obtain ⟨f, hf, hle⟩ := ih N
    letI := hf
    let g : N.1 ⟶ M.1 := kernel.ι ((redAdj X).unit.app M.1)
    letI : Mono g := by change Mono (kernel.ι ((redAdj X).unit.app M.1)); infer_instance
    refine ⟨f ≫ g, mono_comp f g, ?_⟩
    change LinearMap.range (E.map (f ≫ g)).hom ≤ _
    rw [E.map_comp, ModuleCat.hom_comp, LinearMap.range_comp]
    exact (Submodule.map_mono hle).trans (by
      let ℓ := (E.map g).hom
      change (I ^ n • (⊤ : Submodule Γ(X, U.1) (E.obj N.1))).map ℓ ≤
        I ^ (n + 1) • (⊤ : Submodule Γ(X, U.1) (E.obj M.1))
      exact (Submodule.map_smul'' (I ^ n) ⊤ ℓ).le.trans (by
        rw [pow_succ, Submodule.mul_smul, ← LinearMap.range_eq_map]
        exact Submodule.smul_mono le_rfl (reduction_kernel_range U M)))

private theorem reduction_kernel_iterate_isZero {X : Scheme.{u}} [IsNoetherian X]
    (n : ℕ) (h : X.nilradical ^ n = ⊥) (M : CoherentSheaf X) :
    IsZero ((redKernel X)^[n] M.1) := by
  let Z := (redKernel X)^[n] M.1
  let T := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  let φ : (0 : X.Modules) ⟶ Z := 0
  have hT : IsIso (T.map φ) := by
    have hb : Opens.IsBasis (Set.range (fun V : X.affineOpens ↦ V.1)) := by
      rw [Subtype.range_coe_subtype]
      exact X.isBasis_affineOpens
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    intro U
    obtain ⟨f, hf, hle⟩ := iterate_kernel_range U n M
    letI : Mono f := hf
    let E := chartEval U
    letI : PreservesFiniteLimits E := chartEval_preservesFiniteLimits U
    have hi : (X.nilradical.ideal U) ^ n = ⊥ := by
      have hh := congrArg (fun I : X.IdealSheafData ↦ I.ideal U) h
      simpa only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply] using hh
    have hf₀ : (E.map f).hom = 0 := by
      rw [← LinearMap.range_eq_bot]
      exact le_antisymm (hle.trans (by rw [hi, Submodule.bot_smul])) bot_le
    have hZ : Subsingleton (E.obj Z) := by
      have inj := (ModuleCat.mono_iff_injective (E.map f)).mp inferInstance
      exact ⟨fun a b ↦ inj (by change (E.map f).hom a = (E.map f).hom b; rw [hf₀]; rfl)⟩
    have hZ' : Subsingleton Γ(Z, U.1) := by
      let e := chartSectionsIso U Z
      have inj := (ConcreteCategory.isIso_iff_bijective e.inv).mp (Iso.isIso_inv e)
      exact ⟨fun a b ↦ inj.injective ((@Subsingleton.elim (E.obj Z) hZ) _ _)⟩
    let E' := SheafOfModules.evaluation.{u} X.ringCatSheaf (Opposite.op U.1)
    letI : PreservesFiniteLimits E' := SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _
    letI : E'.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
    have hO : Subsingleton (E'.obj (0 : X.Modules)) :=
      ModuleCat.isZero_iff_subsingleton.mp (E'.map_isZero (isZero_zero _))
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨fun _ _ _ ↦ hO.elim _ _, fun x ↦ ⟨0, hZ'.elim _ _⟩⟩
  have hreflect : T.ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).ReflectsIsomorphisms
  have hφ : IsIso φ := @isIso_of_reflects_iso _ _ _ _ _ _ φ T hT hreflect
  exact (isZero_zero X.Modules).of_iso (@asIso _ _ _ _ φ hφ).symm

end

end OMA.S_mo_341880

open OMA.S_mo_341880

theorem OMA.solution : type_of% @OMA.S_mo_341880.main := by
  intro X _
  letI := reduction_noetherian X
  letI := (reduction_fully_faithful X).full
  letI := (reduction_fully_faithful X).faithful
  letI := reduction_push_preserves_finite_colimits X
  obtain ⟨n, hn⟩ := nilradical_pow_eq_bot X
  exact ⟨reductionEquivalence X (coherent_kernels_cokernels X)
    (coherent_kernels_cokernels X.nilradical.subscheme) reduction_pull_fp reduction_push_fp
    reduction_unit_epi ⟨n, reduction_kernel_iterate_isZero n hn⟩⟩
