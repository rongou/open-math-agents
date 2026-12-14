import OMAStatements.S_mo_480282
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

open CategoryTheory Category Limits OMA.S_mo_480282

namespace OMA.P_mo_480282

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞]

/-! ### 1. Sequential diagrams `ℕ ⥤ 𝒞` -/

private abbrev stepHom (n : ℕ) : n ⟶ n + 1 := homOfLE (Nat.le_succ n)

private def seqMap (obj : ℕ → 𝒞) (step : ∀ n, obj n ⟶ obj (n + 1)) :
    ∀ {m n : ℕ}, m ≤ n → (obj m ⟶ obj n)
  | _, 0, h => eqToHom (congrArg obj (Nat.le_zero.mp h))
  | m, n + 1, h =>
      if hm : m = n + 1 then eqToHom (congrArg obj hm)
      else seqMap obj step (Nat.le_of_lt_succ (lt_of_le_of_ne h hm)) ≫ step n

private lemma seqMap_refl (obj : ℕ → 𝒞) (step : ∀ n, obj n ⟶ obj (n + 1)) (m : ℕ) :
    seqMap obj step (le_refl m) = 𝟙 (obj m) := by
  cases m with
  | zero => simp [seqMap]
  | succ n => simp [seqMap]

private lemma seqMap_step_right (obj : ℕ → 𝒞) (step : ∀ n, obj n ⟶ obj (n + 1))
    {m n : ℕ} (h : m ≤ n) :
    seqMap obj step (h.trans (Nat.le_succ n)) = seqMap obj step h ≫ step n := by
  have hne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [seqMap, hne]

private lemma seqMap_succ (obj : ℕ → 𝒞) (step : ∀ n, obj n ⟶ obj (n + 1)) (n : ℕ) :
    seqMap obj step (Nat.le_succ n) = step n := by
  simpa [seqMap_refl] using seqMap_step_right obj step (le_refl n)

private lemma seqMap_comp (obj : ℕ → 𝒞) (step : ∀ n, obj n ⟶ obj (n + 1))
    {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    seqMap obj step h₁ ≫ seqMap obj step h₂ = seqMap obj step (h₁.trans h₂) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp h₂
    obtain rfl : k = 0 := Nat.le_zero.mp h₁
    simp [seqMap_refl]
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm
      simp [seqMap_refl]
    · have hm' : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h₂ hm)
      rw [seqMap_step_right obj step hm', ← assoc, ih hm', ← seqMap_step_right obj step (h₁.trans hm')]

private def seqFunctor (obj : ℕ → 𝒞) (step : ∀ n, obj n ⟶ obj (n + 1)) : ℕ ⥤ 𝒞 where
  obj := obj
  map f := seqMap obj step (leOfHom f)
  map_id m := seqMap_refl obj step m
  map_comp f g := (seqMap_comp obj step (leOfHom f) (leOfHom g)).symm

private lemma seqFunctor_map_succ (obj : ℕ → 𝒞) (step : ∀ n, obj n ⟶ obj (n + 1)) (n : ℕ) :
    (seqFunctor obj step).map (stepHom n) = step n :=
  seqMap_succ obj step n

private def seqNatTrans {X Y : ℕ ⥤ 𝒞} (app : ∀ n, X.obj n ⟶ Y.obj n)
    (hstep : ∀ n, X.map (stepHom n) ≫ app (n + 1) = app n ≫ Y.map (stepHom n)) :
    X ⟶ Y where
  app := app
  naturality {m n} f := by
    have h : m ≤ n := leOfHom f
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp h
      have hf : f = 𝟙 0 := Subsingleton.elim _ _
      subst hf; simp
    | succ n ih =>
      by_cases hm : m = n + 1
      · subst hm
        have hf : f = 𝟙 (n + 1) := Subsingleton.elim _ _
        subst hf; simp
      · have hm' : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h hm)
        have hf : f = homOfLE hm' ≫ stepHom n := Subsingleton.elim _ _
        rw [hf, X.map_comp, Y.map_comp, assoc, hstep n, ← assoc, ih (homOfLE hm') hm', assoc]

/-! ### 2. Basic CofibrationCategory & Pushout Helpers -/

private lemma C_of_iso_comp (K : CofibrationCategory 𝒞) {X Y Z : 𝒞}
    (e : X ≅ Y) {f : Y ⟶ Z} (hf : K.C f) : K.C (e.hom ≫ f) :=
  K.C_comp (K.iso_mem_C e.hom) hf

private lemma C_of_comp_iso (K : CofibrationCategory 𝒞) {X Y Z : 𝒞}
    {f : X ⟶ Y} (e : Y ≅ Z) (hf : K.C f) : K.C (f ≫ e.hom) :=
  K.C_comp hf (K.iso_mem_C e.hom)

private lemma W_of_comp_iso (K : CofibrationCategory 𝒞) {X Y Z : 𝒞}
    {f : X ⟶ Y} (e : Y ≅ Z) (hf : K.W f) : K.W (f ≫ e.hom) :=
  K.W_two_out_of_three.comp_mem _ _ hf (K.iso_mem_W e.hom)

private lemma isPushout_desc_C_iff (K : CofibrationCategory 𝒞)
    {X Y Z P₁ P₂ W : 𝒞} {f : X ⟶ Y} {g : X ⟶ Z}
    {inl₁ : Y ⟶ P₁} {inr₁ : Z ⟶ P₁} {inl₂ : Y ⟶ P₂} {inr₂ : Z ⟶ P₂}
    (hpo₁ : IsPushout f g inl₁ inr₁) (hpo₂ : IsPushout f g inl₂ inr₂)
    {h : Y ⟶ W} {k : Z ⟶ W} (w : f ≫ h = g ≫ k) :
    K.C (hpo₁.desc h k w) ↔ K.C (hpo₂.desc h k w) := by
  let e : P₁ ≅ P₂ := hpo₁.isoIsPushout Y Z hpo₂
  have h1 : e.hom ≫ hpo₂.desc h k w = hpo₁.desc h k w := by
    apply hpo₁.hom_ext
    · rw [← assoc, hpo₁.inl_isoIsPushout_hom, hpo₂.inl_desc, hpo₁.inl_desc]
    · rw [← assoc, hpo₁.inr_isoIsPushout_hom, hpo₂.inr_desc, hpo₁.inr_desc]
  have h2 : e.inv ≫ hpo₁.desc h k w = hpo₂.desc h k w := by
    rw [← h1, ← assoc, e.inv_hom_id, id_comp]
  exact ⟨fun hc => h2 ▸ C_of_iso_comp K e.symm hc, fun hc => h1 ▸ C_of_iso_comp K e hc⟩

private lemma reedyC_of_exists (K : CofibrationCategory 𝒞) {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y)
    (h0 : K.C (α.app 0))
    (hstep : ∀ n : ℕ, ∃ (P : 𝒞) (inl : Y.obj n ⟶ P) (inr : X.obj (n + 1) ⟶ P)
      (hpo : IsPushout (α.app n) (X.map (stepHom n)) inl inr),
      K.C (hpo.desc (Y.map (stepHom n)) (α.app (n + 1)) (α.naturality (stepHom n)).symm)) :
    reedyC K α := by
  refine ⟨h0, fun n P inl inr hpo => ?_⟩
  rcases hstep n with ⟨P', inl', inr', hpo', hc⟩
  exact (isPushout_desc_C_iff K hpo' hpo (α.naturality (stepHom n)).symm).mp hc

/-- Every Reedy cofibration is a levelwise cofibration. -/
private lemma reedyC_levelwise (K : CofibrationCategory 𝒞) {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y)
    (hα : reedyC K α) : ∀ n : ℕ, K.C (α.app n) := by
  intro n
  induction n with
  | zero => exact hα.1
  | succ n ih =>
    have : HasPushout (α.app n) (X.map (stepHom n)) :=
      K.hasPushout_of_C (X.map (stepHom n)) ih
    have hpo := IsPushout.of_hasPushout (α.app n) (X.map (stepHom n))
    have hinr : K.C (pushout.inr (α.app n) (X.map (stepHom n))) := K.C_pushout hpo ih
    have hlatch := hα.2 n _ _ _ hpo
    have hcomp : pushout.inr (α.app n) (X.map (stepHom n)) ≫
        hpo.desc (Y.map (stepHom n)) (α.app (n + 1)) (α.naturality (stepHom n)).symm =
        α.app (n + 1) := hpo.inr_desc _ _ _
    rw [← hcomp]
    exact K.C_comp hinr hlatch

/-- For a Reedy acyclic cofibration, every latching map at `n + 1` is also a weak equivalence. -/
private lemma reedyCW_latching (K : CofibrationCategory 𝒞) {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y)
    (hC : reedyC K α) (hW : reedyW K α)
    (n : ℕ) {P : 𝒞} {inl : Y.obj n ⟶ P} {inr : X.obj (n + 1) ⟶ P}
    (hpo : IsPushout (α.app n) (X.map (stepHom n)) inl inr) :
    K.W (hpo.desc (Y.map (stepHom n)) (α.app (n + 1)) (α.naturality (stepHom n)).symm) := by
  have hCn : K.C (α.app n) := reedyC_levelwise K α hC n
  have hWinr : K.W inr := K.CW_pushout hpo hCn (hW n)
  have hcomp : inr ≫ hpo.desc (Y.map (stepHom n)) (α.app (n + 1))
      (α.naturality (stepHom n)).symm = α.app (n + 1) := hpo.inr_desc _ _ _
  exact K.W_two_out_of_three.of_precomp _ _ hWinr (hcomp.symm ▸ hW (n + 1))

/-! ### 3. Initial Diagrams & Reedy Cofibrancy -/

private noncomputable def initialDiagram (K : CofibrationCategory 𝒞) : ℕ ⥤ 𝒞 :=
  (Functor.const ℕ).obj (@initial 𝒞 _ K.hasInitial)

private noncomputable def isInitial_initialDiagram (K : CofibrationCategory 𝒞) :
    IsInitial (initialDiagram K) := by
  haveI : HasInitial 𝒞 := K.hasInitial
  exact IsInitial.ofUniqueHom
    (fun X =>
      { app := fun n => initial.to (X.obj n)
        naturality := fun _ _ _ => initial.hom_ext _ _ })
    (fun X m => by
      ext n
      exact initial.hom_ext _ _)

private noncomputable def isInitial_eval (K : CofibrationCategory 𝒞) {I : ℕ ⥤ 𝒞}
    (hI : IsInitial I) (n : ℕ) : IsInitial (I.obj n) := by
  haveI : HasInitial 𝒞 := K.hasInitial
  let e : I ≅ initialDiagram K := hI.uniqueUpToIso (isInitial_initialDiagram K)
  exact IsInitial.ofIso initialIsInitial (e.app n).symm

private lemma isReedyCofibrant_iff_initial (K : CofibrationCategory 𝒞)
    (I : ℕ ⥤ 𝒞) (hI : IsInitial I) (X : ℕ ⥤ 𝒞) :
    isReedyCofibrant K X ↔ reedyC K (hI.to X) := by
  have : HasInitial 𝒞 := K.hasInitial
  have h0 : K.C ((hI.to X).app 0) := by
    let e : ⊥_ 𝒞 ≅ I.obj 0 := initialIsInitial.uniqueUpToIso (isInitial_eval K hI 0)
    have hcomm : e.hom ≫ (hI.to X).app 0 = initial.to (X.obj 0) := initial.hom_ext _ _
    have hinv : e.inv ≫ initial.to (X.obj 0) = (hI.to X).app 0 := by
      rw [← hcomm, ← assoc, e.inv_hom_id, id_comp]
    rw [← hinv]
    exact C_of_iso_comp K e.symm (K.initial_C (X.obj 0))
  have hiso : ∀ n : ℕ, IsIso (I.map (stepHom n)) := fun n => by
    let e : I.obj n ≅ I.obj (n + 1) :=
      (isInitial_eval K hI n).uniqueUpToIso (isInitial_eval K hI (n + 1))
    have heq : I.map (stepHom n) = e.hom := (isInitial_eval K hI n).hom_ext _ _
    rw [heq]
    infer_instance
  have hpo : ∀ n : ℕ, IsPushout ((hI.to X).app n) (I.map (stepHom n))
      (𝟙 (X.obj n)) (@inv _ _ _ _ (I.map (stepHom n)) (hiso n) ≫ (hI.to X).app n) := fun n => by
    have : IsIso (I.map (stepHom n)) := hiso n
    refine IsPushout.of_vert_isIso
      ⟨by simp only [comp_id, IsIso.hom_inv_id_assoc]⟩
  have hdesc : ∀ n : ℕ,
      (hpo n).desc (X.map (stepHom n)) ((hI.to X).app (n + 1))
        ((hI.to X).naturality (stepHom n)).symm = X.map (stepHom n) := fun n => by
    have := (hpo n).inl_desc (X.map (stepHom n)) ((hI.to X).app (n + 1))
      ((hI.to X).naturality (stepHom n)).symm
    simpa only [id_comp] using this
  constructor
  · intro hX
    apply reedyC_of_exists K (hI.to X) h0
    intro n
    exact ⟨X.obj n, 𝟙 (X.obj n), @inv _ _ _ _ (I.map (stepHom n)) (hiso n) ≫ (hI.to X).app n,
      hpo n, (hdesc n).symm ▸ hX n⟩
  · intro hC n
    rw [← hdesc n]
    exact hC.2 n _ _ _ (hpo n)

/-! ### 4. Reedy Isomorphisms, 2-out-of-3, and Composition -/

private lemma reedyW_iso (K : CofibrationCategory 𝒞) {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) [IsIso α] :
    reedyW K α :=
  fun n => K.iso_mem_W (α.app n)

private lemma reedyW_two_out_of_three (K : CofibrationCategory 𝒞) :
    (reedyW K).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg n := K.W_two_out_of_three.comp_mem _ _ (hf n) (hg n)
  of_precomp _ _ hf hfg n := K.W_two_out_of_three.of_precomp _ _ (hf n) (hfg n)
  of_postcomp _ _ hg hfg n := K.W_two_out_of_three.of_postcomp _ _ (hg n) (hfg n)

private lemma reedyC_iso (K : CofibrationCategory 𝒞) {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) [IsIso α] :
    reedyC K α := by
  refine ⟨K.iso_mem_C (α.app 0), fun n P inl inr hpo => ?_⟩
  have hpo' : IsPushout (α.app n) (X.map (stepHom n))
      (inv (α.app n) ≫ X.map (stepHom n)) (𝟙 (X.obj (n + 1))) :=
    IsPushout.of_horiz_isIso ⟨by simp⟩
  have hdesc' : hpo'.desc (Y.map (stepHom n)) (α.app (n + 1))
      (α.naturality (stepHom n)).symm = α.app (n + 1) := by
    have := hpo'.inr_desc (Y.map (stepHom n)) (α.app (n + 1))
      (α.naturality (stepHom n)).symm
    simpa only [id_comp] using this
  exact (isPushout_desc_C_iff K hpo' hpo (α.naturality (stepHom n)).symm).mp
    (hdesc'.symm ▸ K.iso_mem_C (α.app (n + 1)))

private lemma reedyC_comp (K : CofibrationCategory 𝒞) {X Y Z : ℕ ⥤ 𝒞}
    {α : X ⟶ Y} {β : Y ⟶ Z} (hα : reedyC K α) (hβ : reedyC K β) :
    reedyC K (α ≫ β) := by
  apply reedyC_of_exists K (α ≫ β) (K.C_comp hα.1 hβ.1)
  intro n
  have hCαn : K.C (α.app n) := reedyC_levelwise K α hα n
  have hCβn : K.C (β.app n) := reedyC_levelwise K β hβ n
  have : HasPushout (α.app n) (X.map (stepHom n)) := K.hasPushout_of_C _ hCαn
  let P₁ := pushout (α.app n) (X.map (stepHom n))
  let inl₁ : Y.obj n ⟶ P₁ := pushout.inl _ _
  let inr₁ : X.obj (n + 1) ⟶ P₁ := pushout.inr _ _
  have hpo₁ : IsPushout (α.app n) (X.map (stepHom n)) inl₁ inr₁ :=
    IsPushout.of_hasPushout _ _
  let ℓ₁ : P₁ ⟶ Y.obj (n + 1) :=
    hpo₁.desc (Y.map (stepHom n)) (α.app (n + 1)) (α.naturality (stepHom n)).symm
  have hCℓ₁ : K.C ℓ₁ := hα.2 n P₁ inl₁ inr₁ hpo₁
  have : HasPushout (β.app n) inl₁ := K.hasPushout_of_C inl₁ hCβn
  let P := pushout (β.app n) inl₁
  let inl₂ : Z.obj n ⟶ P := pushout.inl _ _
  let inr₂ : P₁ ⟶ P := pushout.inr _ _
  have hpo₂ : IsPushout (β.app n) inl₁ inl₂ inr₂ := IsPushout.of_hasPushout _ _
  have hpo_tot : IsPushout ((α ≫ β).app n) (X.map (stepHom n)) inl₂ (inr₁ ≫ inr₂) :=
    hpo₁.paste_horiz hpo₂
  have : HasPushout ℓ₁ inr₂ := K.hasPushout_of_C inr₂ hCℓ₁
  let P₂ := pushout ℓ₁ inr₂
  let j₁ : Y.obj (n + 1) ⟶ P₂ := pushout.inl _ _
  let j₂ : P ⟶ P₂ := pushout.inr _ _
  have hpo₃ : IsPushout ℓ₁ inr₂ j₁ j₂ := IsPushout.of_hasPushout _ _
  have hCj₂ : K.C j₂ := K.C_pushout hpo₃ hCℓ₁
  have hpo_Y : IsPushout (β.app n) (Y.map (stepHom n)) (inl₂ ≫ j₂) j₁ := by
    have hpaste := hpo₂.paste_vert hpo₃.flip
    rwa [hpo₁.inl_desc] at hpaste
  let ℓ₂ : P₂ ⟶ Z.obj (n + 1) :=
    hpo_Y.desc (Z.map (stepHom n)) (β.app (n + 1)) (β.naturality (stepHom n)).symm
  have hCℓ₂ : K.C ℓ₂ := hβ.2 n P₂ (inl₂ ≫ j₂) j₁ hpo_Y
  have hfac : j₂ ≫ ℓ₂ =
      hpo_tot.desc (Z.map (stepHom n)) ((α ≫ β).app (n + 1))
        ((α ≫ β).naturality (stepHom n)).symm := by
    apply hpo_tot.hom_ext
    · rw [← assoc, hpo_Y.inl_desc, hpo_tot.inl_desc]
    · rw [hpo_tot.inr_desc, assoc, ← assoc inr₂, ← hpo₃.w, assoc, hpo_Y.inr_desc,
        ← assoc, hpo₁.inr_desc]
      rfl
  exact ⟨P, inl₂, inr₁ ≫ inr₂, hpo_tot, hfac ▸ K.C_comp hCj₂ hCℓ₂⟩

/-! ### 5. Levelwise Pushouts in `ℕ ⥤ 𝒞` and Reedy Pushout Stability -/

private noncomputable def levelwisePushoutObj (K : CofibrationCategory 𝒞)
    {X Y Z : ℕ ⥤ 𝒞} (α : X ⟶ Y) (β : X ⟶ Z) (hα : reedyC K α) : ℕ ⥤ 𝒞 :=
  letI : ∀ n, HasPushout (α.app n) (β.app n) :=
    fun n => K.hasPushout_of_C (β.app n) (reedyC_levelwise K α hα n)
  seqFunctor
    (fun n => pushout (α.app n) (β.app n))
    (fun n => pushout.desc
      (Y.map (stepHom n) ≫ pushout.inl (α.app (n + 1)) (β.app (n + 1)))
      (Z.map (stepHom n) ≫ pushout.inr (α.app (n + 1)) (β.app (n + 1)))
      (by
        rw [← assoc, ← α.naturality (stepHom n), assoc, pushout.condition,
          ← assoc, β.naturality (stepHom n), assoc]))

private lemma levelwisePushoutObj_inl_naturality (K : CofibrationCategory 𝒞)
    {X Y Z : ℕ ⥤ 𝒞} (α : X ⟶ Y) (β : X ⟶ Z) (hα : reedyC K α) (n : ℕ) :
    letI : ∀ k, HasPushout (α.app k) (β.app k) :=
      fun k => K.hasPushout_of_C (β.app k) (reedyC_levelwise K α hα k)
    Y.map (stepHom n) ≫ pushout.inl (α.app (n + 1)) (β.app (n + 1)) =
      pushout.inl (α.app n) (β.app n) ≫ (levelwisePushoutObj K α β hα).map (stepHom n) := by
  let : ∀ k, HasPushout (α.app k) (β.app k) :=
    fun k => K.hasPushout_of_C (β.app k) (reedyC_levelwise K α hα k)
  dsimp only [levelwisePushoutObj]
  rw [seqFunctor_map_succ]
  exact (pushout.inl_desc _ _ _).symm

private lemma levelwisePushoutObj_inr_naturality (K : CofibrationCategory 𝒞)
    {X Y Z : ℕ ⥤ 𝒞} (α : X ⟶ Y) (β : X ⟶ Z) (hα : reedyC K α) (n : ℕ) :
    letI : ∀ k, HasPushout (α.app k) (β.app k) :=
      fun k => K.hasPushout_of_C (β.app k) (reedyC_levelwise K α hα k)
    Z.map (stepHom n) ≫ pushout.inr (α.app (n + 1)) (β.app (n + 1)) =
      pushout.inr (α.app n) (β.app n) ≫ (levelwisePushoutObj K α β hα).map (stepHom n) := by
  let : ∀ k, HasPushout (α.app k) (β.app k) :=
    fun k => K.hasPushout_of_C (β.app k) (reedyC_levelwise K α hα k)
  dsimp only [levelwisePushoutObj]
  rw [seqFunctor_map_succ]
  exact (pushout.inr_desc _ _ _).symm

private lemma levelwisePushoutObj_desc_naturality (K : CofibrationCategory 𝒞)
    {X Y Z W : ℕ ⥤ 𝒞} (α : X ⟶ Y) (β : X ⟶ Z) (hα : reedyC K α)
    (h : Y ⟶ W) (k : Z ⟶ W) (w : α ≫ h = β ≫ k) (n : ℕ) :
    letI : ∀ m, HasPushout (α.app m) (β.app m) :=
      fun m => K.hasPushout_of_C (β.app m) (reedyC_levelwise K α hα m)
    (levelwisePushoutObj K α β hα).map (stepHom n) ≫
        pushout.desc (h.app (n + 1)) (k.app (n + 1)) (congrArg (fun t => t.app (n + 1)) w) =
      pushout.desc (h.app n) (k.app n) (congrArg (fun t => t.app n) w) ≫ W.map (stepHom n) := by
  let : ∀ m, HasPushout (α.app m) (β.app m) :=
    fun m => K.hasPushout_of_C (β.app m) (reedyC_levelwise K α hα m)
  dsimp only [levelwisePushoutObj]
  rw [seqFunctor_map_succ]
  change pushout.desc _ _ _ ≫ pushout.desc _ _ _ = pushout.desc _ _ _ ≫ W.map (stepHom n)
  apply pushout.hom_ext
  · rw [pushout.inl_desc_assoc, assoc]
    exact (congrArg (Y.map (stepHom n) ≫ ·)
        (pushout.inl_desc (h.app (n + 1)) (k.app (n + 1))
          (congrArg (fun t => t.app (n + 1)) w))).trans
      ((h.naturality (stepHom n)).trans
        (pushout.inl_desc_assoc (h.app n) (k.app n)
          (congrArg (fun t => t.app n) w) (W.map (stepHom n))).symm)
  · rw [pushout.inr_desc_assoc, assoc]
    exact (congrArg (Z.map (stepHom n) ≫ ·)
        (pushout.inr_desc (h.app (n + 1)) (k.app (n + 1))
          (congrArg (fun t => t.app (n + 1)) w))).trans
      ((k.naturality (stepHom n)).trans
        (pushout.inr_desc_assoc (h.app n) (k.app n)
          (congrArg (fun t => t.app n) w) (W.map (stepHom n))).symm)

private lemma reedy_hasPushout (K : CofibrationCategory 𝒞)
    {X Y Z : ℕ ⥤ 𝒞} {α : X ⟶ Y} (β : X ⟶ Z) (hα : reedyC K α) :
    HasPushout α β := by
  let : ∀ n, HasPushout (α.app n) (β.app n) :=
    fun n => K.hasPushout_of_C (β.app n) (reedyC_levelwise K α hα n)
  let P := levelwisePushoutObj K α β hα
  let inl : Y ⟶ P := seqNatTrans (fun n => pushout.inl (α.app n) (β.app n))
    (levelwisePushoutObj_inl_naturality K α β hα)
  let inr : Z ⟶ P := seqNatTrans (fun n => pushout.inr (α.app n) (β.app n))
    (levelwisePushoutObj_inr_naturality K α β hα)
  have hcond : α ≫ inl = β ≫ inr := by
    ext n
    exact pushout.condition
  refine ⟨⟨⟨PushoutCocone.mk inl inr hcond, PushoutCocone.IsColimit.mk hcond
    (fun s => seqNatTrans
      (fun n => pushout.desc (s.inl.app n) (s.inr.app n) (congrArg (fun t => t.app n) s.condition))
      (levelwisePushoutObj_desc_naturality K α β hα s.inl s.inr s.condition))
    (fun s => by ext n; exact pushout.inl_desc _ _ _)
    (fun s => by ext n; exact pushout.inr_desc _ _ _)
    (fun s m hm1 hm2 => by
      ext n
      apply pushout.hom_ext
      · exact (congrArg (fun t => t.app n) hm1).trans
          (pushout.inl_desc (s.inl.app n) (s.inr.app n)
            (congrArg (fun t => t.app n) s.condition)).symm
      · exact (congrArg (fun t => t.app n) hm2).trans
          (pushout.inr_desc (s.inl.app n) (s.inr.app n)
            (congrArg (fun t => t.app n) s.condition)).symm)⟩⟩⟩

private lemma isPushout_eval (K : CofibrationCategory 𝒞)
    {X Y Z P : ℕ ⥤ 𝒞} {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P}
    (hpo : IsPushout α β inl inr) (hα : reedyC K α) (n : ℕ) :
    IsPushout (α.app n) (β.app n) (inl.app n) (inr.app n) := by
  let : ∀ k, HasPushout (α.app k) (β.app k) :=
    fun k => K.hasPushout_of_C (β.app k) (reedyC_levelwise K α hα k)
  let P₀ := levelwisePushoutObj K α β hα
  let inl₀ : Y ⟶ P₀ := seqNatTrans (fun k => pushout.inl (α.app k) (β.app k))
    (levelwisePushoutObj_inl_naturality K α β hα)
  let inr₀ : Z ⟶ P₀ := seqNatTrans (fun k => pushout.inr (α.app k) (β.app k))
    (levelwisePushoutObj_inr_naturality K α β hα)
  have hcond₀ : α ≫ inl₀ = β ≫ inr₀ := by ext k; exact pushout.condition
  have hpo₀ : IsPushout α β inl₀ inr₀ :=
    ⟨⟨hcond₀⟩, ⟨PushoutCocone.IsColimit.mk hcond₀
      (fun s => seqNatTrans
        (fun k => pushout.desc (s.inl.app k) (s.inr.app k)
          (congrArg (fun t => t.app k) s.condition))
        (levelwisePushoutObj_desc_naturality K α β hα s.inl s.inr s.condition))
      (fun s => by ext k; exact pushout.inl_desc _ _ _)
      (fun s => by ext k; exact pushout.inr_desc _ _ _)
      (fun s m hm1 hm2 => by
        ext k
        apply pushout.hom_ext
        · exact (congrArg (fun t => t.app k) hm1).trans
            (pushout.inl_desc (s.inl.app k) (s.inr.app k)
              (congrArg (fun t => t.app k) s.condition)).symm
        · exact (congrArg (fun t => t.app k) hm2).trans
            (pushout.inr_desc (s.inl.app k) (s.inr.app k)
              (congrArg (fun t => t.app k) s.condition)).symm)⟩⟩
  let e : P₀ ≅ P := hpo₀.isoIsPushout Y Z hpo
  have hinl : inl₀.app n ≫ e.hom.app n = inl.app n :=
    congrArg (fun t => t.app n) (hpo₀.inl_isoIsPushout_hom Y Z hpo)
  have hinr : inr₀.app n ≫ e.hom.app n = inr.app n :=
    congrArg (fun t => t.app n) (hpo₀.inr_isoIsPushout_hom Y Z hpo)
  have hbase : IsPushout (α.app n) (β.app n) (inl₀.app n) (inr₀.app n) :=
    IsPushout.of_hasPushout (α.app n) (β.app n)
  exact hbase.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (e.app n)
    (by simp) (by simp) (by simpa using hinl) (by simpa using hinr)

private lemma reedyC_pushout (K : CofibrationCategory 𝒞)
    {X Y Z P : ℕ ⥤ 𝒞} {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P}
    (hpo : IsPushout α β inl inr) (hα : reedyC K α) : reedyC K inr := by
  have hpo_n := fun n => isPushout_eval K hpo hα n
  apply reedyC_of_exists K inr (K.C_pushout (hpo_n 0) hα.1)
  intro n
  have hCαn : K.C (α.app n) := reedyC_levelwise K α hα n
  have hCinrn : K.C (inr.app n) := K.C_pushout (hpo_n n) hCαn
  have : HasPushout (α.app n) (X.map (stepHom n)) := K.hasPushout_of_C _ hCαn
  let Q₁ := pushout (α.app n) (X.map (stepHom n))
  let qinl₁ : Y.obj n ⟶ Q₁ := pushout.inl _ _
  let qinr₁ : X.obj (n + 1) ⟶ Q₁ := pushout.inr _ _
  have hQ₁ : IsPushout (α.app n) (X.map (stepHom n)) qinl₁ qinr₁ :=
    IsPushout.of_hasPushout _ _
  let ℓ₁ : Q₁ ⟶ Y.obj (n + 1) :=
    hQ₁.desc (Y.map (stepHom n)) (α.app (n + 1)) (α.naturality (stepHom n)).symm
  have hCℓ₁ : K.C ℓ₁ := hα.2 n Q₁ qinl₁ qinr₁ hQ₁
  have : HasPushout (inr.app n) (Z.map (stepHom n)) := K.hasPushout_of_C _ hCinrn
  let Q₂ := pushout (inr.app n) (Z.map (stepHom n))
  let qinl₂ : P.obj n ⟶ Q₂ := pushout.inl _ _
  let qinr₂ : Z.obj (n + 1) ⟶ Q₂ := pushout.inr _ _
  have hQ₂ : IsPushout (inr.app n) (Z.map (stepHom n)) qinl₂ qinr₂ :=
    IsPushout.of_hasPushout _ _
  let ℓ₂ : Q₂ ⟶ P.obj (n + 1) :=
    hQ₂.desc (P.map (stepHom n)) (inr.app (n + 1)) (inr.naturality (stepHom n)).symm
  let φ : Q₁ ⟶ Q₂ := hQ₁.desc (inl.app n ≫ qinl₂) (β.app (n + 1) ≫ qinr₂) (by
    rw [← assoc, (hpo_n n).w, assoc, hQ₂.w, ← assoc, ← β.naturality (stepHom n), assoc])
  have hQ_paste : IsPushout ℓ₁ φ (inl.app (n + 1)) ℓ₂ := by
    have hcomm : ℓ₁ ≫ inl.app (n + 1) = φ ≫ ℓ₂ := by
      apply hQ₁.hom_ext
      · rw [← assoc, hQ₁.inl_desc, inl.naturality (stepHom n), ← assoc, hQ₁.inl_desc,
          assoc, hQ₂.inl_desc]
      · rw [← assoc, hQ₁.inr_desc, (hpo_n (n + 1)).w, ← assoc, hQ₁.inr_desc,
          assoc, hQ₂.inr_desc]
    have hdesc_w : ∀ s : PushoutCocone ℓ₁ φ,
        α.app (n + 1) ≫ s.inl = β.app (n + 1) ≫ qinr₂ ≫ s.inr := fun s => by
      have h1 := congrArg (qinr₁ ≫ ·) s.condition
      rw [← assoc, hQ₁.inr_desc, ← assoc, hQ₁.inr_desc, assoc] at h1
      exact h1
    refine ⟨⟨hcomm⟩, ⟨PushoutCocone.IsColimit.mk hcomm
      (fun s => (hpo_n (n + 1)).desc s.inl (qinr₂ ≫ s.inr) (hdesc_w s))
      (fun s => (hpo_n (n + 1)).inl_desc _ _ _)
      (fun s => by
        apply hQ₂.hom_ext
        · apply (hpo_n n).hom_ext
          · have h1 := congrArg (qinl₁ ≫ ·) s.condition
            rw [← assoc, hQ₁.inl_desc, ← assoc, hQ₁.inl_desc, assoc] at h1
            calc inl.app n ≫ qinl₂ ≫ ℓ₂ ≫ (hpo_n (n + 1)).desc s.inl (qinr₂ ≫ s.inr) (hdesc_w s)
                = inl.app n ≫ (qinl₂ ≫ ℓ₂) ≫
                    (hpo_n (n + 1)).desc s.inl (qinr₂ ≫ s.inr) (hdesc_w s) := by
                    simp only [assoc]
              _ = (inl.app n ≫ P.map (stepHom n)) ≫
                    (hpo_n (n + 1)).desc s.inl (qinr₂ ≫ s.inr) (hdesc_w s) := by
                    rw [hQ₂.inl_desc, assoc]
              _ = Y.map (stepHom n) ≫ inl.app (n + 1) ≫
                    (hpo_n (n + 1)).desc s.inl (qinr₂ ≫ s.inr) (hdesc_w s) := by
                    rw [← inl.naturality (stepHom n), assoc]
              _ = Y.map (stepHom n) ≫ s.inl := by rw [(hpo_n (n + 1)).inl_desc]
              _ = inl.app n ≫ qinl₂ ≫ s.inr := h1
          · calc inr.app n ≫ qinl₂ ≫ ℓ₂ ≫ (hpo_n (n + 1)).desc s.inl (qinr₂ ≫ s.inr) (hdesc_w s)
                = inr.app n ≫ (qinl₂ ≫ ℓ₂) ≫
                    (hpo_n (n + 1)).desc s.inl (qinr₂ ≫ s.inr) (hdesc_w s) := by
                    simp only [assoc]
              _ = (inr.app n ≫ P.map (stepHom n)) ≫
                    (hpo_n (n + 1)).desc s.inl (qinr₂ ≫ s.inr) (hdesc_w s) := by
                    rw [hQ₂.inl_desc, assoc]
              _ = Z.map (stepHom n) ≫ inr.app (n + 1) ≫
                    (hpo_n (n + 1)).desc s.inl (qinr₂ ≫ s.inr) (hdesc_w s) := by
                    rw [← inr.naturality (stepHom n), assoc]
              _ = (Z.map (stepHom n) ≫ qinr₂) ≫ s.inr := by
                    rw [(hpo_n (n + 1)).inr_desc, assoc]
              _ = inr.app n ≫ qinl₂ ≫ s.inr := by rw [← hQ₂.w, assoc]
        · rw [← assoc, hQ₂.inr_desc, (hpo_n (n + 1)).inr_desc])
      (fun s m hm1 hm2 => by
        apply (hpo_n (n + 1)).hom_ext
        · rw [(hpo_n (n + 1)).inl_desc]; exact hm1
        · rw [(hpo_n (n + 1)).inr_desc, ← hQ₂.inr_desc (P.map (stepHom n)) (inr.app (n + 1))
            (inr.naturality (stepHom n)).symm, assoc, hm2])⟩⟩
  exact ⟨Q₂, qinl₂, qinr₂, hQ₂, K.C_pushout hQ_paste hCℓ₁⟩

private lemma reedyCW_pushout (K : CofibrationCategory 𝒞)
    {X Y Z P : ℕ ⥤ 𝒞} {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P}
    (hpo : IsPushout α β inl inr) (hC : reedyC K α) (hW : reedyW K α) : reedyW K inr :=
  fun n => K.CW_pushout (isPushout_eval K hpo hC n) (reedyC_levelwise K α hC n) (hW n)

/-! ### 6. Inductive Reedy Factorization -/

private structure FactorStep (K : CofibrationCategory 𝒞) {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) (n : ℕ) where
  Z : 𝒞
  i : X.obj n ⟶ Z
  p : Z ⟶ Y.obj n
  hC : K.C i
  hW : K.W p
  hfac : i ≫ p = α.app n

private noncomputable def factorData (K : CofibrationCategory 𝒞) {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) :
    ∀ n : ℕ, FactorStep K α n
  | 0 =>
    let h := K.factor (α.app 0)
    ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.choose_spec.2.1,
      h.choose_spec.choose_spec.choose_spec.2.2⟩
  | n + 1 =>
    let prev := factorData K α n
    letI : HasPushout prev.i (X.map (stepHom n)) := K.hasPushout_of_C _ prev.hC
    let q : pushout prev.i (X.map (stepHom n)) ⟶ Y.obj (n + 1) :=
      pushout.desc (prev.p ≫ Y.map (stepHom n)) (α.app (n + 1)) (by
        rw [← assoc, prev.hfac, α.naturality (stepHom n)])
    let h := K.factor q
    let Z' := h.choose
    let j : pushout prev.i (X.map (stepHom n)) ⟶ Z' := h.choose_spec.choose
    let p' : Z' ⟶ Y.obj (n + 1) := h.choose_spec.choose_spec.choose
    let hjC : K.C j := h.choose_spec.choose_spec.choose_spec.1
    let hpW : K.W p' := h.choose_spec.choose_spec.choose_spec.2.1
    let hqfac : j ≫ p' = q := h.choose_spec.choose_spec.choose_spec.2.2
    let hinrC : K.C (pushout.inr prev.i (X.map (stepHom n))) :=
      K.C_pushout (IsPushout.of_hasPushout _ _) prev.hC
    ⟨Z', pushout.inr prev.i (X.map (stepHom n)) ≫ j, p', K.C_comp hinrC hjC, hpW, by
      rw [assoc, hqfac, pushout.inr_desc]⟩

private lemma reedy_factor_strong (K : CofibrationCategory 𝒞) {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) :
    ∃ (Z : ℕ ⥤ 𝒞) (i : X ⟶ Z) (p : Z ⟶ Y),
      reedyC K i ∧ reedyW K p ∧ i ≫ p = α ∧
      (isReedyCofibrant K X → isReedyCofibrant K Z) := by
  let d := factorData K α
  let stepZ : ∀ n : ℕ, (d n).Z ⟶ (d (n + 1)).Z := fun n =>
    letI : HasPushout (d n).i (X.map (stepHom n)) := K.hasPushout_of_C _ (d n).hC
    let q : pushout (d n).i (X.map (stepHom n)) ⟶ Y.obj (n + 1) :=
      pushout.desc ((d n).p ≫ Y.map (stepHom n)) (α.app (n + 1)) (by
        rw [← assoc, (d n).hfac, α.naturality (stepHom n)])
    pushout.inl (d n).i (X.map (stepHom n)) ≫ (K.factor q).choose_spec.choose
  let Z : ℕ ⥤ 𝒞 := seqFunctor (fun n => (d n).Z) stepZ
  let i : X ⟶ Z := seqNatTrans (fun n => (d n).i) (fun n => by
    rw [seqFunctor_map_succ]
    let : HasPushout (d n).i (X.map (stepHom n)) := K.hasPushout_of_C _ (d n).hC
    let q : pushout (d n).i (X.map (stepHom n)) ⟶ Y.obj (n + 1) :=
      pushout.desc ((d n).p ≫ Y.map (stepHom n)) (α.app (n + 1)) (by
        rw [← assoc, (d n).hfac, α.naturality (stepHom n)])
    change X.map (stepHom n) ≫ pushout.inr (d n).i (X.map (stepHom n)) ≫
        (K.factor q).choose_spec.choose =
      (d n).i ≫ pushout.inl (d n).i (X.map (stepHom n)) ≫
        (K.factor q).choose_spec.choose
    rw [← assoc, ← pushout.condition, assoc])
  let p : Z ⟶ Y := seqNatTrans (fun n => (d n).p) (fun n => by
    rw [seqFunctor_map_succ]
    let : HasPushout (d n).i (X.map (stepHom n)) := K.hasPushout_of_C _ (d n).hC
    let q : pushout (d n).i (X.map (stepHom n)) ⟶ Y.obj (n + 1) :=
      pushout.desc ((d n).p ≫ Y.map (stepHom n)) (α.app (n + 1)) (by
        rw [← assoc, (d n).hfac, α.naturality (stepHom n)])
    change (pushout.inl (d n).i (X.map (stepHom n)) ≫ (K.factor q).choose_spec.choose) ≫
        (K.factor q).choose_spec.choose_spec.choose = (d n).p ≫ Y.map (stepHom n)
    rw [assoc, (K.factor q).choose_spec.choose_spec.choose_spec.2.2, pushout.inl_desc])
  have hiC : reedyC K i := by
    apply reedyC_of_exists K i (d 0).hC
    intro n
    let : HasPushout (d n).i (X.map (stepHom n)) := K.hasPushout_of_C _ (d n).hC
    let q : pushout (d n).i (X.map (stepHom n)) ⟶ Y.obj (n + 1) :=
      pushout.desc ((d n).p ≫ Y.map (stepHom n)) (α.app (n + 1)) (by
        rw [← assoc, (d n).hfac, α.naturality (stepHom n)])
    have hpo : IsPushout (i.app n) (X.map (stepHom n))
        (pushout.inl (d n).i (X.map (stepHom n))) (pushout.inr (d n).i (X.map (stepHom n))) :=
      IsPushout.of_hasPushout (d n).i (X.map (stepHom n))
    have hdesc : hpo.desc (Z.map (stepHom n)) (i.app (n + 1)) (i.naturality (stepHom n)).symm =
        (K.factor q).choose_spec.choose := by
      apply hpo.hom_ext
      · rw [hpo.inl_desc, seqFunctor_map_succ]; rfl
      · rw [hpo.inr_desc]; rfl
    exact ⟨_, _, _, hpo, hdesc.symm ▸ (K.factor q).choose_spec.choose_spec.choose_spec.1⟩
  have hpW : reedyW K p := fun n => (d n).hW
  have hfac : i ≫ p = α := by
    ext n
    exact (d n).hfac
  have hcof : isReedyCofibrant K X → isReedyCofibrant K Z := fun hX n => by
    rw [seqFunctor_map_succ]
    let : HasPushout (d n).i (X.map (stepHom n)) := K.hasPushout_of_C _ (d n).hC
    let q : pushout (d n).i (X.map (stepHom n)) ⟶ Y.obj (n + 1) :=
      pushout.desc ((d n).p ≫ Y.map (stepHom n)) (α.app (n + 1)) (by
        rw [← assoc, (d n).hfac, α.naturality (stepHom n)])
    have hinlC : K.C (pushout.inl (d n).i (X.map (stepHom n))) :=
      K.C_pushout (IsPushout.of_hasPushout (d n).i (X.map (stepHom n))).flip (hX n)
    exact K.C_comp hinlC (K.factor q).choose_spec.choose_spec.choose_spec.1
  exact ⟨Z, i, p, hiC, hpW, hfac, hcof⟩

/-! ### 7. Cofibration Category Structure on Reedy Cofibrant Diagrams -/

private lemma isReedyCofibrant_pushout (K : CofibrationCategory 𝒞)
    {X Y Z P : ℕ ⥤ 𝒞} {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P}
    (hpo : IsPushout α β inl inr) (hα : reedyC K α) (hZ : isReedyCofibrant K Z) :
    isReedyCofibrant K P := by
  intro n
  have hinrC : reedyC K inr := reedyC_pushout K hpo hα
  have hCinrn : K.C (inr.app n) := reedyC_levelwise K inr hinrC n
  have : HasPushout (inr.app n) (Z.map (stepHom n)) := K.hasPushout_of_C _ hCinrn
  have hQ : IsPushout (inr.app n) (Z.map (stepHom n))
      (pushout.inl (inr.app n) (Z.map (stepHom n)))
      (pushout.inr (inr.app n) (Z.map (stepHom n))) :=
    IsPushout.of_hasPushout _ _
  have hinlQ : K.C (pushout.inl (inr.app n) (Z.map (stepHom n))) :=
    K.C_pushout hQ.flip (hZ n)
  have hlatch : K.C (hQ.desc (P.map (stepHom n)) (inr.app (n + 1))
      (inr.naturality (stepHom n)).symm) := hinrC.2 n _ _ _ hQ
  have hcomp : pushout.inl (inr.app n) (Z.map (stepHom n)) ≫
      hQ.desc (P.map (stepHom n)) (inr.app (n + 1)) (inr.naturality (stepHom n)).symm =
      P.map (stepHom n) := hQ.inl_desc _ _ _
  rw [← hcomp]
  exact K.C_comp hinlQ hlatch

private lemma fullSub_hom_ext {P : ObjectProperty (ℕ ⥤ 𝒞)} {X Y : P.FullSubcategory}
    {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

private lemma reedyCofibrant_cofibrationCategory (K : CofibrationCategory 𝒞) :
    ∃ K_reedy : CofibrationCategory (isReedyCofibrant K).FullSubcategory,
      (∀ {X Y : (isReedyCofibrant K).FullSubcategory} (α : X ⟶ Y),
        K_reedy.W α ↔ reedyW K α.hom) ∧
      (∀ {X Y : (isReedyCofibrant K).FullSubcategory} (α : X ⟶ Y),
        K_reedy.C α ↔ reedyC K α.hom) := by
  have : HasInitial 𝒞 := K.hasInitial
  let I₀ : (isReedyCofibrant K).FullSubcategory :=
    ⟨initialDiagram K, fun _ => K.iso_mem_C (𝟙 _)⟩
  have hI₀ : IsInitial I₀ := IsInitial.ofUniqueHom
    (fun X => ⟨(isInitial_initialDiagram K).to X.obj⟩)
    (fun X m => fullSub_hom_ext
      ((isInitial_initialDiagram K).hom_ext _ _))
  have hInit : HasInitial (isReedyCofibrant K).FullSubcategory := hI₀.hasInitial
  refine ⟨
    { W := fun _ _ α => reedyW K α.hom
      C := fun _ _ α => reedyC K α.hom
      iso_mem_W := fun {X Y} α _ => by
        have : IsIso α.hom := (isReedyCofibrant K).ι.map_isIso α
        exact reedyW_iso K α.hom
      iso_mem_C := fun {X Y} α _ => by
        have : IsIso α.hom := (isReedyCofibrant K).ι.map_isIso α
        exact reedyC_iso K α.hom
      W_two_out_of_three :=
        { comp_mem := fun f g hf hg => (reedyW_two_out_of_three K).comp_mem f.hom g.hom hf hg
          of_precomp := fun f g hf hfg => (reedyW_two_out_of_three K).of_precomp f.hom g.hom hf hfg
          of_postcomp := fun f g hg hfg => (reedyW_two_out_of_three K).of_postcomp f.hom g.hom hg hfg }
      C_comp := fun hf hg => reedyC_comp K hf hg
      hasInitial := hInit
      initial_C := fun X => by
        let e : (@initial _ _ hInit) ≅ I₀ :=
          (@initialIsInitial _ _ hInit).uniqueUpToIso hI₀
        have heq : (@initial.to _ _ hInit X).hom =
            e.hom.hom ≫ (isInitial_initialDiagram K).to X.obj := by
          have h1 : (@initial.to _ _ hInit X) = e.hom ≫ hI₀.to X :=
            (@initialIsInitial _ _ hInit).hom_ext _ _
          have h2 : (hI₀.to X).hom = (isInitial_initialDiagram K).to X.obj :=
            (isInitial_initialDiagram K).hom_ext _ _
          rw [← h2]
          exact congrArg (·.hom) h1
        rw [heq]
        have : IsIso e.hom.hom := (isReedyCofibrant K).ι.map_isIso e.hom
        exact reedyC_comp K (reedyC_iso K e.hom.hom)
          ((isReedyCofibrant_iff_initial K _ (isInitial_initialDiagram K) X.obj).mp X.property)
      hasPushout_of_C := fun {X Y Z} {α} β hα => by
        have : HasPushout α.hom β.hom := reedy_hasPushout K β.hom hα
        let hpo := IsPushout.of_hasPushout α.hom β.hom
        let P : (isReedyCofibrant K).FullSubcategory :=
          ⟨pushout α.hom β.hom, isReedyCofibrant_pushout K hpo hα Z.property⟩
        let inl : Y ⟶ P := ⟨pushout.inl α.hom β.hom⟩
        let inr : Z ⟶ P := ⟨pushout.inr α.hom β.hom⟩
        have hcond : α ≫ inl = β ≫ inr :=
          fullSub_hom_ext pushout.condition
        exact ⟨⟨⟨PushoutCocone.mk inl inr hcond, PushoutCocone.IsColimit.mk hcond
          (fun s => ⟨pushout.desc s.inl.hom s.inr.hom
            (congrArg (·.hom) s.condition)⟩)
          (fun s => fullSub_hom_ext (pushout.inl_desc _ _ _))
          (fun s => fullSub_hom_ext (pushout.inr_desc _ _ _))
          (fun s m hm1 hm2 => fullSub_hom_ext (by
            apply pushout.hom_ext
            · rw [pushout.inl_desc]; exact congrArg (·.hom) hm1
            · rw [pushout.inr_desc]; exact congrArg (·.hom) hm2))⟩⟩⟩
      C_pushout := fun {X Y Z P} {α β inl inr} hpo hα => by
        have : HasPushout α.hom β.hom := reedy_hasPushout K β.hom hα
        let hpo₀ := IsPushout.of_hasPushout α.hom β.hom
        let P₀ : (isReedyCofibrant K).FullSubcategory :=
          ⟨pushout α.hom β.hom, isReedyCofibrant_pushout K hpo₀ hα Z.property⟩
        let inl₀ : Y ⟶ P₀ := ⟨pushout.inl α.hom β.hom⟩
        let inr₀ : Z ⟶ P₀ := ⟨pushout.inr α.hom β.hom⟩
        have hcond₀ : α ≫ inl₀ = β ≫ inr₀ :=
          fullSub_hom_ext pushout.condition
        have hpo₀_sub : IsPushout α β inl₀ inr₀ :=
          ⟨⟨hcond₀⟩, ⟨PushoutCocone.IsColimit.mk hcond₀
            (fun s => ⟨pushout.desc s.inl.hom s.inr.hom
              (congrArg (·.hom) s.condition)⟩)
            (fun s => fullSub_hom_ext (pushout.inl_desc _ _ _))
            (fun s => fullSub_hom_ext (pushout.inr_desc _ _ _))
            (fun s m hm1 hm2 => fullSub_hom_ext (by
              apply pushout.hom_ext
              · rw [pushout.inl_desc]; exact congrArg (·.hom) hm1
              · rw [pushout.inr_desc]; exact congrArg (·.hom) hm2))⟩⟩
        let e : P₀ ≅ P := hpo₀_sub.isoIsPushout Y Z hpo
        have hinr : inr₀.hom ≫ e.hom.hom = inr.hom :=
          congrArg (·.hom) (hpo₀_sub.inr_isoIsPushout_hom Y Z hpo)
        have : IsIso e.hom.hom := (isReedyCofibrant K).ι.map_isIso e.hom
        rw [← hinr]
        exact reedyC_comp K (reedyC_pushout K hpo₀ hα) (reedyC_iso K e.hom.hom)
      CW_pushout := fun {X Y Z P} {α β inl inr} hpo hα hW => by
        have : HasPushout α.hom β.hom := reedy_hasPushout K β.hom hα
        let hpo₀ := IsPushout.of_hasPushout α.hom β.hom
        let P₀ : (isReedyCofibrant K).FullSubcategory :=
          ⟨pushout α.hom β.hom, isReedyCofibrant_pushout K hpo₀ hα Z.property⟩
        let inl₀ : Y ⟶ P₀ := ⟨pushout.inl α.hom β.hom⟩
        let inr₀ : Z ⟶ P₀ := ⟨pushout.inr α.hom β.hom⟩
        have hcond₀ : α ≫ inl₀ = β ≫ inr₀ :=
          fullSub_hom_ext pushout.condition
        have hpo₀_sub : IsPushout α β inl₀ inr₀ :=
          ⟨⟨hcond₀⟩, ⟨PushoutCocone.IsColimit.mk hcond₀
            (fun s => ⟨pushout.desc s.inl.hom s.inr.hom
              (congrArg (·.hom) s.condition)⟩)
            (fun s => fullSub_hom_ext (pushout.inl_desc _ _ _))
            (fun s => fullSub_hom_ext (pushout.inr_desc _ _ _))
            (fun s m hm1 hm2 => fullSub_hom_ext (by
              apply pushout.hom_ext
              · rw [pushout.inl_desc]; exact congrArg (·.hom) hm1
              · rw [pushout.inr_desc]; exact congrArg (·.hom) hm2))⟩⟩
        let e : P₀ ≅ P := hpo₀_sub.isoIsPushout Y Z hpo
        have hinr : inr₀.hom ≫ e.hom.hom = inr.hom :=
          congrArg (·.hom) (hpo₀_sub.inr_isoIsPushout_hom Y Z hpo)
        have : IsIso e.hom.hom := (isReedyCofibrant K).ι.map_isIso e.hom
        rw [← hinr]
        exact (reedyW_two_out_of_three K).comp_mem _ _
          (reedyCW_pushout K hpo₀ hα hW) (reedyW_iso K e.hom.hom)
      factor := fun {X Y} α => by
        rcases reedy_factor_strong K α.hom with ⟨Z, i, p, hiC, hpW, hfac, hcof⟩
        exact ⟨⟨Z, hcof X.property⟩, ⟨i⟩, ⟨p⟩, hiC, hpW,
          fullSub_hom_ext hfac⟩ },
    fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-! ### 8. Colimit Exactness (Telescoping Sequence) & Ken Brown's Lemma -/

private lemma colim_preserves_reedy (K : CofibrationCategory 𝒞) [HasColimitsOfShape ℕ 𝒞]
    {P : MorphismProperty 𝒞}
    (hP_pushout : ∀ {A B C D : 𝒞} {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D},
      IsPushout f g inl inr → K.C f → P f → P inr)
    (hP_comp_iso : ∀ {A B C : 𝒞} {f : A ⟶ B} (e : B ≅ C), P f → P (f ≫ e.hom))
    (hP_seq : ClosedUnderSeqColim P)
    {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) (hα : reedyC K α)
    (hP0 : P (α.app 0))
    (hPlatch : ∀ (n : ℕ) (Q : 𝒞) (inl : Y.obj n ⟶ Q) (inr : X.obj (n + 1) ⟶ Q)
      (hpo : IsPushout (α.app n) (X.map (stepHom n)) inl inr),
      P (hpo.desc (Y.map (stepHom n)) (α.app (n + 1)) (α.naturality (stepHom n)).symm)) :
    P (colim.map α) := by
  let : ∀ n : ℕ, HasPushout (α.app n) (colimit.ι X n) :=
    fun n => K.hasPushout_of_C (colimit.ι X n) (reedyC_levelwise K α hα n)
  let objT : ℕ → 𝒞
    | 0 => colimit X
    | n + 1 => pushout (α.app n) (colimit.ι X n)
  have hstepT_w : ∀ n : ℕ,
      α.app n ≫ Y.map (stepHom n) ≫ pushout.inl (α.app (n + 1)) (colimit.ι X (n + 1)) =
        colimit.ι X n ≫ pushout.inr (α.app (n + 1)) (colimit.ι X (n + 1)) := fun n => by
    rw [← assoc, ← α.naturality (stepHom n), assoc, pushout.condition, ← assoc, colimit.w X (stepHom n)]
  let stepT : ∀ n : ℕ, objT n ⟶ objT (n + 1)
    | 0 => pushout.inr (α.app 0) (colimit.ι X 0)
    | n + 1 => pushout.desc
        (Y.map (stepHom n) ≫ pushout.inl (α.app (n + 1)) (colimit.ι X (n + 1)))
        (pushout.inr (α.app (n + 1)) (colimit.ι X (n + 1))) (hstepT_w n)
  let T : ℕ ⥤ 𝒞 := seqFunctor objT stepT
  have hTstep : ∀ n : ℕ, P (T.map (stepHom n)) := fun n => by
    rw [seqFunctor_map_succ]
    cases n with
    | zero =>
      exact hP_pushout (IsPushout.of_hasPushout (α.app 0) (colimit.ι X 0)) hα.1 hP0
    | succ n =>
      have hCαn : K.C (α.app n) := reedyC_levelwise K α hα n
      have : HasPushout (α.app n) (X.map (stepHom n)) := K.hasPushout_of_C _ hCαn
      let Q := pushout (α.app n) (X.map (stepHom n))
      let qinl : Y.obj n ⟶ Q := pushout.inl _ _
      let qinr : X.obj (n + 1) ⟶ Q := pushout.inr _ _
      have hQ : IsPushout (α.app n) (X.map (stepHom n)) qinl qinr :=
        IsPushout.of_hasPushout _ _
      let ℓ : Q ⟶ Y.obj (n + 1) :=
        hQ.desc (Y.map (stepHom n)) (α.app (n + 1)) (α.naturality (stepHom n)).symm
      let φ : Q ⟶ objT (n + 1) := hQ.desc
        (pushout.inl (α.app n) (colimit.ι X n))
        (colimit.ι X (n + 1) ≫ pushout.inr (α.app n) (colimit.ι X n))
        (by rw [pushout.condition, ← assoc, colimit.w X (stepHom n)])
      have hcomm : ℓ ≫ pushout.inl (α.app (n + 1)) (colimit.ι X (n + 1)) =
          φ ≫ stepT (n + 1) := by
        apply hQ.hom_ext
        · rw [← assoc, hQ.inl_desc, ← assoc, hQ.inl_desc, pushout.inl_desc]
        · rw [← assoc, hQ.inr_desc, pushout.condition, ← assoc, hQ.inr_desc,
            assoc, pushout.inr_desc]
      have hpo_step : IsPushout ℓ φ (pushout.inl (α.app (n + 1)) (colimit.ι X (n + 1)))
          (stepT (n + 1)) := by
        refine ⟨⟨hcomm⟩, ⟨PushoutCocone.IsColimit.mk hcomm
          (fun s => pushout.desc s.inl (pushout.inr (α.app n) (colimit.ι X n) ≫ s.inr) (by
            have h1 := congrArg (qinr ≫ ·) s.condition
            rw [← assoc, hQ.inr_desc, ← assoc, hQ.inr_desc, assoc] at h1
            exact h1))
          (fun s => pushout.inl_desc _ _ _)
          (fun s => by
            apply pushout.hom_ext
            · have h1 := congrArg (qinl ≫ ·) s.condition
              rw [← assoc, hQ.inl_desc, ← assoc, hQ.inl_desc] at h1
              rw [pushout.inl_desc_assoc, assoc, pushout.inl_desc, h1]
            · rw [pushout.inr_desc_assoc, pushout.inr_desc])
          (fun s m hm1 hm2 => by
            apply pushout.hom_ext
            · rw [pushout.inl_desc]; exact hm1
            · rw [pushout.inr_desc, ← pushout.inr_desc
                (Y.map (stepHom n) ≫ pushout.inl (α.app (n + 1)) (colimit.ι X (n + 1)))
                (pushout.inr (α.app (n + 1)) (colimit.ι X (n + 1))) (hstepT_w n), assoc, hm2])⟩⟩
      exact hP_pushout hpo_step (hα.2 n Q qinl qinr hQ) (hPlatch n Q qinl qinr hQ)
  have hPι : P (colimit.ι T 0) := hP_seq T hTstep
  let coconeT_app : ∀ n : ℕ, objT n ⟶ colimit Y
    | 0 => colim.map α
    | n + 1 => pushout.desc (colimit.ι Y n) (colim.map α) (by simp)
  let cT : Cocone T :=
    { pt := colimit Y
      ι := seqNatTrans coconeT_app (fun n => by
        rw [seqFunctor_map_succ]
        cases n with
        | zero =>
          change pushout.inr (α.app 0) (colimit.ι X 0) ≫
              pushout.desc (colimit.ι Y 0) (colim.map α) _ = colim.map α ≫ 𝟙 _
          rw [pushout.inr_desc, comp_id]
        | succ n =>
          change stepT (n + 1) ≫ pushout.desc (colimit.ι Y (n + 1)) (colim.map α) _ =
            pushout.desc (colimit.ι Y n) (colim.map α) _ ≫ 𝟙 _
          rw [comp_id]
          apply pushout.hom_ext
          · rw [pushout.inl_desc_assoc, assoc, pushout.inl_desc, colimit.w Y (stepHom n),
              pushout.inl_desc]
          · rw [pushout.inr_desc_assoc, pushout.inr_desc, pushout.inr_desc]) }
  let appT (s : Cocone T) (k : ℕ) : objT k ⟶ s.pt := s.ι.app k
  have hnat_s : ∀ (s : Cocone T) (k : ℕ), stepT k ≫ appT s (k + 1) = appT s k :=
    fun s k => by
      have h := s.ι.naturality (stepHom k)
      change T.map (stepHom k) ≫ appT s (k + 1) = appT s k ≫ 𝟙 s.pt at h
      rw [seqFunctor_map_succ, comp_id] at h
      exact h
  let sY : Cocone T → Cocone Y := fun s =>
    { pt := s.pt
      ι := seqNatTrans
        (fun n => pushout.inl (α.app n) (colimit.ι X n) ≫ appT s (n + 1))
        (fun n => by
          change Y.map (stepHom n) ≫ pushout.inl (α.app (n + 1)) (colimit.ι X (n + 1)) ≫
              appT s (n + 2) =
            (pushout.inl (α.app n) (colimit.ι X n) ≫ appT s (n + 1)) ≫ 𝟙 s.pt
          rw [comp_id, ← assoc, ← pushout.inl_desc
            (Y.map (stepHom n) ≫ pushout.inl (α.app (n + 1)) (colimit.ι X (n + 1)))
            (pushout.inr (α.app (n + 1)) (colimit.ι X (n + 1))) (hstepT_w n), assoc]
          exact congrArg (pushout.inl (α.app n) (colimit.ι X n) ≫ ·) (hnat_s s (n + 1))) }
  have hcT : IsColimit cT :=
    { desc := fun s => colimit.desc Y (sY s)
      fac := fun s n => by
        have hstep0 : ∀ k : ℕ,
            pushout.inr (α.app k) (colimit.ι X k) ≫ appT s (k + 1) = appT s 0 := fun k => by
          induction k with
          | zero => exact hnat_s s 0
          | succ k ih =>
            calc pushout.inr (α.app (k + 1)) (colimit.ι X (k + 1)) ≫ appT s (k + 2)
                = (pushout.inr (α.app k) (colimit.ι X k) ≫ stepT (k + 1)) ≫ appT s (k + 2) := by
                  rw [pushout.inr_desc]
              _ = pushout.inr (α.app k) (colimit.ι X k) ≫ (stepT (k + 1) ≫ appT s (k + 2)) :=
                  assoc _ _ _
              _ = pushout.inr (α.app k) (colimit.ι X k) ≫ appT s (k + 1) :=
                  congrArg (pushout.inr (α.app k) (colimit.ι X k) ≫ ·) (hnat_s s (k + 1))
              _ = appT s 0 := ih
        have h0 : colim.map α ≫ colimit.desc Y (sY s) = appT s 0 := by
          apply colimit.hom_ext
          intro k
          change colimit.ι X k ≫ colimMap α ≫ colimit.desc Y (sY s) = colimit.ι X k ≫ appT s 0
          rw [ι_colimMap_assoc, colimit.ι_desc]
          change α.app k ≫ pushout.inl (α.app k) (colimit.ι X k) ≫ appT s (k + 1) =
            colimit.ι X k ≫ appT s 0
          rw [← assoc, pushout.condition, assoc, hstep0 k]
        cases n with
        | zero => exact h0
        | succ k =>
          change pushout.desc (colimit.ι Y k) (colim.map α) _ ≫ colimit.desc Y (sY s) =
            appT s (k + 1)
          apply pushout.hom_ext
          · rw [pushout.inl_desc_assoc, colimit.ι_desc]; rfl
          · rw [pushout.inr_desc_assoc, h0, hstep0 k]
      uniq := fun s m hm => by
        apply colimit.hom_ext
        intro k
        rw [colimit.ι_desc]
        have h := congrArg (pushout.inl (α.app k) (colimit.ι X k) ≫ ·) (hm (k + 1))
        change pushout.inl (α.app k) (colimit.ι X k) ≫
            pushout.desc (colimit.ι Y k) (colim.map α) _ ≫ m =
          pushout.inl (α.app k) (colimit.ι X k) ≫ appT s (k + 1) at h
        rw [pushout.inl_desc_assoc] at h
        exact h }
  let e : colimit T ≅ colimit Y := colimit.isoColimitCocone ⟨cT, hcT⟩
  have hcolim : colimit.ι T 0 ≫ e.hom = colim.map α :=
    colimit.isoColimitCocone_ι_hom ⟨cT, hcT⟩ 0
  rw [← hcolim]
  exact hP_comp_iso e hPι

private lemma colim_preserves_reedyC (K : CofibrationCategory 𝒞) [HasColimitsOfShape ℕ 𝒞]
    (hC_seq : ClosedUnderSeqColim K.C) {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y) (hα : reedyC K α) :
    K.C (colim.map α) :=
  colim_preserves_reedy K (fun hpo hCf _ => K.C_pushout hpo hCf)
    (fun e hf => C_of_comp_iso K e hf) hC_seq α hα hα.1 (fun n Q inl inr hpo => hα.2 n Q inl inr hpo)

private lemma colim_preserves_reedyCW (K : CofibrationCategory 𝒞) [HasColimitsOfShape ℕ 𝒞]
    (hCW_seq : ClosedUnderSeqColim (K.C ⊓ K.W)) {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y)
    (hC : reedyC K α) (hW : reedyW K α) :
    K.C (colim.map α) ∧ K.W (colim.map α) :=
  colim_preserves_reedy K
    (fun hpo hCf hCWf => ⟨K.C_pushout hpo hCf, K.CW_pushout hpo hCf hCWf.2⟩)
    (fun e hf => ⟨C_of_comp_iso K e hf.1, W_of_comp_iso K e hf.2⟩)
    hCW_seq α hC ⟨hC.1, hW 0⟩
    (fun n Q inl inr hpo => ⟨hC.2 n Q inl inr hpo, reedyCW_latching K α hC hW n hpo⟩)

/-- Ken Brown's Lemma for `colim : (ℕ ⥤ 𝒞) ⥤ 𝒞`: preserves all levelwise weak equivalences
between Reedy cofibrant diagrams. -/
private lemma colim_kenBrown (K : CofibrationCategory 𝒞) [HasColimitsOfShape ℕ 𝒞]
    (hCW_seq : ClosedUnderSeqColim (K.C ⊓ K.W))
    {X Y : ℕ ⥤ 𝒞} (hX : isReedyCofibrant K X) (hY : isReedyCofibrant K Y)
    (α : X ⟶ Y) (hW : reedyW K α) :
    K.W (colim.map α) := by
  let I := initialDiagram K
  have hI : IsInitial I := isInitial_initialDiagram K
  have hIX : reedyC K (hI.to X) := (isReedyCofibrant_iff_initial K I hI X).mp hX
  have hIY : reedyC K (hI.to Y) := (isReedyCofibrant_iff_initial K I hI Y).mp hY
  have : HasPushout (hI.to X) (hI.to Y) := reedy_hasPushout K (hI.to Y) hIX
  let hpo := IsPushout.of_hasPushout (hI.to X) (hI.to Y)
  let inl : X ⟶ pushout (hI.to X) (hI.to Y) := pushout.inl _ _
  let inr : Y ⟶ pushout (hI.to X) (hI.to Y) := pushout.inr _ _
  have hinlC : reedyC K inl := reedyC_pushout K hpo.flip hIY
  have hinrC : reedyC K inr := reedyC_pushout K hpo hIX
  let fold : pushout (hI.to X) (hI.to Y) ⟶ Y :=
    pushout.desc α (𝟙 Y) (hI.hom_ext _ _)
  rcases reedy_factor_strong K fold with ⟨Z, i, p, hiC, hpW, hfac, _⟩
  have h1C : reedyC K (inl ≫ i) := reedyC_comp K hinlC hiC
  have h2C : reedyC K (inr ≫ i) := reedyC_comp K hinrC hiC
  have h1fac : (inl ≫ i) ≫ p = α := by rw [assoc, hfac, pushout.inl_desc]
  have h2fac : (inr ≫ i) ≫ p = 𝟙 Y := by rw [assoc, hfac, pushout.inr_desc]
  have h1W : reedyW K (inl ≫ i) :=
    (reedyW_two_out_of_three K).of_postcomp _ _ hpW (h1fac.symm ▸ hW)
  have h2W : reedyW K (inr ≫ i) :=
    (reedyW_two_out_of_three K).of_postcomp _ _ hpW (h2fac.symm ▸ reedyW_iso K (𝟙 Y))
  have hc1W : K.W (colim.map (inl ≫ i)) := (colim_preserves_reedyCW K hCW_seq _ h1C h1W).2
  have hc2W : K.W (colim.map (inr ≫ i)) := (colim_preserves_reedyCW K hCW_seq _ h2C h2W).2
  have hcpW : K.W (colim.map p) := by
    have hcomp : colim.map (inr ≫ i) ≫ colim.map p = 𝟙 (colim.obj Y) := by
      rw [← colim.map_comp, h2fac, colim.map_id]
    exact K.W_two_out_of_three.of_precomp _ _ hc2W (hcomp.symm ▸ K.iso_mem_W (𝟙 _))
  have hαeq : colim.map (inl ≫ i) ≫ colim.map p = colim.map α := by
    rw [← colim.map_comp, h1fac]
  rw [← hαeq]
  exact K.W_two_out_of_three.comp_mem _ _ hc1W hcpW

end OMA.P_mo_480282

theorem OMA.solution : type_of% @OMA.S_mo_480282.main :=
  ⟨fun K =>
    ⟨fun α hα => OMA.P_mo_480282.reedyC_levelwise K α hα,
     fun I hI X => OMA.P_mo_480282.isReedyCofibrant_iff_initial K I hI X,
     OMA.P_mo_480282.reedyCofibrant_cofibrationCategory K⟩,
   fun K =>
    ⟨fun β hα => OMA.P_mo_480282.reedy_hasPushout K β hα,
     fun hpo hα => OMA.P_mo_480282.reedyC_pushout K hpo hα,
     fun hpo hC hW => OMA.P_mo_480282.reedyCW_pushout K hpo hC hW,
     fun α =>
       let ⟨Z, i, p, hiC, hpW, hfac, _⟩ := OMA.P_mo_480282.reedy_factor_strong K α
       ⟨Z, i, p, hiC, hpW, hfac⟩⟩,
   fun K _ hC_seq hCW_seq =>
    ⟨inferInstance,
     fun α hα => OMA.P_mo_480282.colim_preserves_reedyC K hC_seq α hα,
     fun α hC hW => OMA.P_mo_480282.colim_preserves_reedyCW K hCW_seq α hC hW,
     fun α hX hY hW => OMA.P_mo_480282.colim_kenBrown K hCW_seq hX hY α hW⟩⟩
