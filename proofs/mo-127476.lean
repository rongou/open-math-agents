import OMAStatements.S_mo_127476

/- Crux. For every universe u and every C : Type (u + 1) with Category.{u} C,
   MonoidalCategory C and HasColimits C, assume that for every Y : C both
   tensorLeft Y and tensorRight Y preserve small colimits. For every X : C
   there exist T : Mon C and i : X ⟶ T.X such that for every B : Mon C and
   every f : X ⟶ B.X there exists a unique h : T ⟶ B with i ≫ h.hom = f.
   The word of length zero is the tensor unit. Multiplication recurses on
   the length of the left word, prepending one letter in each step. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonObj Classical

universe u

namespace OMA.ExteriorConstruction

open OMA.S_mo_127476

noncomputable section

variable {C : Type (u+1)} [Category.{u} C] [MonoidalCategory C]

section Words
variable [HasColimits C]
variable [∀ Y : C, PreservesColimits (tensorLeft Y)]
variable [∀ Y : C, PreservesColimits (tensorRight Y)]

private local instance smallLeft (Y : C) : PreservesColimitsOfSize.{0,0} (tensorLeft Y) :=
  preservesSmallestColimits_of_preservesColimits _

private local instance smallRight (Y : C) : PreservesColimitsOfSize.{0,0} (tensorRight Y) :=
  preservesSmallestColimits_of_preservesColimits _

private abbrev word (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n+1 => X ⊗ word X n

private abbrev words (X : C) := ∐ word X
private abbrev letter (X : C) (n : ℕ) : word X n ⟶ words X := Sigma.ι (word X) n

private def wordsCocone (X : C) (F : C ⥤ C) {A : C}
    (a : ∀ n, F.obj (word X n) ⟶ A) : Cocone (Discrete.functor (word X) ⋙ F) where
  pt := A
  ι.app j := a j.as
  ι.naturality i j p := by
    have e : i = j := Discrete.ext (Discrete.eq_of_hom p)
    subst j
    simp [Subsingleton.elim p (𝟙 i)]

private def wordsDesc (X : C) (F : C ⥤ C)
    [PreservesColimit (Discrete.functor (word X)) F] {A : C}
    (a : ∀ n, F.obj (word X n) ⟶ A) : F.obj (words X) ⟶ A :=
  (isColimitOfPreserves F (colimit.isColimit (Discrete.functor (word X)))).desc
    (wordsCocone X F a)

private theorem wordsDesc_fac (X : C) (F : C ⥤ C)
    [PreservesColimit (Discrete.functor (word X)) F] {A : C}
    (a : ∀ n, F.obj (word X n) ⟶ A) (n : ℕ) :
    F.map (letter X n) ≫ wordsDesc X F a = a n :=
  (isColimitOfPreserves F (colimit.isColimit (Discrete.functor (word X)))).fac
    (wordsCocone X F a) ⟨n⟩

private theorem words_ext (X : C) (F : C ⥤ C)
    [PreservesColimit (Discrete.functor (word X)) F] {A : C}
    {f g : F.obj (words X) ⟶ A}
    (h : ∀ n, F.map (letter X n) ≫ f = F.map (letter X n) ≫ g) : f = g :=
  (isColimitOfPreserves F (colimit.isColimit (Discrete.functor (word X)))).hom_ext
    (fun ⟨n⟩ => h n)

private def prepend (X : C) : X ⊗ words X ⟶ words X :=
  wordsDesc X (tensorLeft X) (fun n => letter X (n+1))

private theorem prepend_fac (X : C) (n : ℕ) :
    (X ◁ letter X n) ≫ prepend X = letter X (n+1) :=
  wordsDesc_fac X (tensorLeft X) _ n

private def wordMul (X : C) : ∀ n, word X n ⊗ words X ⟶ words X
  | 0 => (λ_ (words X)).hom
  | n+1 => (α_ X (word X n) (words X)).hom ≫ (X ◁ wordMul X n) ≫ prepend X

private def wordsMul (X : C) : words X ⊗ words X ⟶ words X :=
  wordsDesc X (tensorRight (words X)) (wordMul X)

private theorem wordsMul_fac (X : C) (n : ℕ) :
    (letter X n ▷ words X) ≫ wordsMul X = wordMul X n :=
  wordsDesc_fac X (tensorRight (words X)) _ n

private theorem prepend_mul (X : C) :
    (prepend X ▷ words X) ≫ wordsMul X =
      (α_ X (words X) (words X)).hom ≫ (X ◁ wordsMul X) ≫ prepend X := by
  apply words_ext X (tensorLeft X ⋙ tensorRight (words X))
  intro n
  change ((X ◁ letter X n) ▷ words X) ≫ (prepend X ▷ words X) ≫ wordsMul X =
    ((X ◁ letter X n) ▷ words X) ≫ (α_ X (words X) (words X)).hom ≫
      (X ◁ wordsMul X) ≫ prepend X
  rw [← comp_whiskerRight_assoc, prepend_fac]
  rw [wordsMul_fac X (n+1)]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, wordsMul_fac]
  rfl

private theorem wordMul_unit (X : C) (n : ℕ) :
    (word X n ◁ letter X 0) ≫ wordMul X n = (ρ_ (word X n)).hom ≫ letter X n := by
  induction n with
  | zero =>
    change (𝟙_ C ◁ letter X 0) ≫ (λ_ (words X)).hom = _
    rw [leftUnitor_naturality]
    congr 1
    monoidal_coherence
  | succ n ih =>
    change ((X ⊗ word X n) ◁ letter X 0) ≫ (α_ X _ _).hom ≫
      (X ◁ wordMul X n) ≫ prepend X = (ρ_ (X ⊗ word X n)).hom ≫ _
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ih]
    change _ = _
    rw [whiskerLeft_comp, Category.assoc, prepend_fac]
    rw [rightUnitor_tensor_hom_assoc]

private theorem wordMul_assoc (X : C) (n : ℕ) :
    (wordMul X n ▷ words X) ≫ wordsMul X =
      (α_ (word X n) (words X) (words X)).hom ≫
        (word X n ◁ wordsMul X) ≫ wordMul X n := by
  induction n with
  | zero =>
    change ((λ_ (words X)).hom ▷ words X) ≫ wordsMul X =
      _ ≫ (𝟙_ C ◁ wordsMul X) ≫ (λ_ (words X)).hom
    rw [leftUnitor_naturality]
    monoidal
  | succ n ih =>
    change (((α_ X (word X n) (words X)).hom ≫ (X ◁ wordMul X n) ≫
      prepend X) ▷ words X) ≫ wordsMul X =
      (α_ (X ⊗ word X n) (words X) (words X)).hom ≫
      ((X ⊗ word X n) ◁ wordsMul X) ≫
      (α_ X (word X n) (words X)).hom ≫ (X ◁ wordMul X n) ≫ prepend X
    simp only [comp_whiskerRight, Category.assoc]
    rw [prepend_mul, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ih]
    rw [associator_naturality_right_assoc]
    simp only [whiskerLeft_comp, Category.assoc]
    monoidal

private def freeMon (X : C) : Mon C where
  X := words X
  mon.one := letter X 0
  mon.mul := wordsMul X
  mon.one_mul := wordsMul_fac X 0
  mon.mul_one := by
    apply words_ext X (tensorRight (𝟙_ C))
    intro n
    change (letter X n ▷ 𝟙_ C) ≫ (words X ◁ letter X 0) ≫ wordsMul X =
      (letter X n ▷ 𝟙_ C) ≫ (ρ_ (words X)).hom
    rw [← whisker_exchange_assoc, wordsMul_fac, wordMul_unit, rightUnitor_naturality]
  mon.mul_assoc := by
    apply words_ext X (tensorRight (words X) ⋙ tensorRight (words X))
    intro n
    change ((letter X n ▷ words X) ▷ words X) ≫ _ = _
    change ((letter X n ▷ words X) ▷ words X) ≫ (wordsMul X ▷ words X) ≫ wordsMul X =
      ((letter X n ▷ words X) ▷ words X) ≫ (α_ _ _ _).hom ≫
        (words X ◁ wordsMul X) ≫ wordsMul X
    rw [← comp_whiskerRight_assoc, wordsMul_fac, wordMul_assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, wordsMul_fac]

private def freeGen (X : C) : X ⟶ (freeMon X).X :=
  (ρ_ X).inv ≫ letter X 1

private def wordMap {X : C} (B : Mon C) (f : X ⟶ B.X) :
    ∀ n, word X n ⟶ B.X
  | 0 => η[B.X]
  | n+1 => (f ⊗ₘ wordMap B f n) ≫ μ[B.X]

private def wordsMap {X : C} (B : Mon C) (f : X ⟶ B.X) : words X ⟶ B.X :=
  Limits.Sigma.desc (wordMap B f)

private theorem wordsMap_fac {X : C} (B : Mon C) (f : X ⟶ B.X) (n : ℕ) :
    letter X n ≫ wordsMap B f = wordMap B f n := Limits.Sigma.ι_desc _ _

private theorem prepend_map {X : C} (B : Mon C) (f : X ⟶ B.X) :
    prepend X ≫ wordsMap B f = (f ⊗ₘ wordsMap B f) ≫ μ[B.X] := by
  apply words_ext X (tensorLeft X)
  intro n
  change (X ◁ letter X n) ≫ prepend X ≫ wordsMap B f =
    (X ◁ letter X n) ≫ (f ⊗ₘ wordsMap B f) ≫ μ[B.X]
  rw [← Category.assoc, prepend_fac, wordsMap_fac, wordMap,
    whiskerLeft_comp_tensorHom_assoc, wordsMap_fac]

private theorem wordMul_map {X : C} (B : Mon C) (f : X ⟶ B.X) (n : ℕ) :
    wordMul X n ≫ wordsMap B f = (wordMap B f n ⊗ₘ wordsMap B f) ≫ μ[B.X] := by
  induction n with
  | zero =>
    exact (MonObj.one_mul_hom (wordsMap B f)).symm
  | succ n ih =>
    change ((α_ X (word X n) (words X)).hom ≫ (X ◁ wordMul X n) ≫ prepend X) ≫
        wordsMap B f = (((f ⊗ₘ wordMap B f n) ≫ μ[B.X]) ⊗ₘ wordsMap B f) ≫ μ[B.X]
    simp only [Category.assoc, prepend_map, whiskerLeft_comp_tensorHom_assoc, ih]
    symm
    rw [← tensorHom_comp_whiskerRight_assoc, MonObj.mul_assoc,
      associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]

private def freeDesc {X : C} (B : Mon C) (f : X ⟶ B.X) : freeMon X ⟶ B where
  hom := wordsMap B f
  isMonHom_hom.one_hom := wordsMap_fac B f 0
  isMonHom_hom.mul_hom := by
    apply words_ext X (tensorRight (words X))
    intro n
    change (letter X n ▷ words X) ≫ wordsMul X ≫ wordsMap B f =
      (letter X n ▷ words X) ≫ (wordsMap B f ⊗ₘ wordsMap B f) ≫ μ[B.X]
    rw [← Category.assoc, wordsMul_fac, wordMul_map, whiskerRight_comp_tensorHom_assoc,
      wordsMap_fac]

private theorem freeDesc_fac {X : C} (B : Mon C) (f : X ⟶ B.X) :
    freeGen X ≫ (freeDesc B f).hom = f := by
  change ((ρ_ X).inv ≫ letter X 1) ≫ wordsMap B f = f
  rw [Category.assoc, wordsMap_fac]
  change (ρ_ X).inv ≫ (f ⊗ₘ η[B.X]) ≫ μ[B.X] = f
  rw [MonObj.mul_one_hom]
  simp

private theorem free_hom_ext {X : C} {B : Mon C} {h k : freeMon X ⟶ B}
    (w : freeGen X ≫ h.hom = freeGen X ≫ k.hom) : h = k := by
  apply Mon.Hom.ext'
  apply Limits.Sigma.hom_ext (f := word X)
  intro n
  change letter X n ≫ h.hom = letter X n ≫ k.hom
  induction n with
  | zero => exact (IsMonHom.one_hom h.hom).trans (IsMonHom.one_hom k.hom).symm
  | succ n ih =>
    have hp : (freeGen X ⊗ₘ letter X n) ≫ wordsMul X = letter X (n+1) := by
      change (((ρ_ X).inv ≫ letter X 1) ⊗ₘ letter X n) ≫ wordsMul X = _
      rw [tensorHom_def'_assoc, comp_whiskerRight, Category.assoc, wordsMul_fac X 1]
      change (X ◁ letter X n) ≫ (ρ_ X).inv ▷ words X ≫
        (α_ X (𝟙_ C) (words X)).hom ≫ (X ◁ (λ_ (words X)).hom) ≫ prepend X = _
      rw [← prepend_fac X n]
      monoidal
    have comp (l : freeMon X ⟶ B) :
        letter X (n+1) ≫ l.hom =
          ((freeGen X ≫ l.hom) ⊗ₘ (letter X n ≫ l.hom)) ≫ μ[B.X] := by
      rw [← hp]
      erw [Category.assoc]
      change _ ≫ μ[(freeMon X).X] ≫ l.hom = _
      rw [IsMonHom.mul_hom]
      erw [tensorHom_comp_tensorHom_assoc]
    rw [comp h, comp k, w, ih]

end Words

section Quotient

variable [HasColimits C]
variable [∀ Y : C, PreservesColimits (tensorLeft Y)]
variable [∀ Y : C, PreservesColimits (tensorRight Y)]

private abbrev quotientObj {A B : Mon C} (f g : A ⟶ B) := coequalizer f.hom g.hom
private abbrev quotientπ {A B : Mon C} (f g : A ⟶ B) := coequalizer.π f.hom g.hom

private def mapCoeqDesc {A B W : C} (f g : A ⟶ B) (F : C ⥤ C)
    [PreservesColimit (parallelPair f g) F]
    (k : F.obj B ⟶ W) (hk : F.map f ≫ k = F.map g ≫ k) :
    F.obj (coequalizer f g) ⟶ W :=
  (PreservesCoequalizer.iso F f g).inv ≫ coequalizer.desc k hk

private theorem mapCoeqDesc_fac {A B W : C} (f g : A ⟶ B) (F : C ⥤ C)
    [PreservesColimit (parallelPair f g) F]
    (k : F.obj B ⟶ W) (hk : F.map f ≫ k = F.map g ≫ k) :
    F.map (coequalizer.π f g) ≫ mapCoeqDesc f g F k hk = k :=
  map_π_preserves_coequalizer_inv_desc F f g k hk

variable {A B : Mon C} (f g : A ⟶ B) (r : B ⟶ A)
    (rf : r ≫ f = 𝟙 B) (rg : r ≫ g = 𝟙 B)

private theorem quotient_square :
    (f.hom ⊗ₘ f.hom) ≫ μ[B.X] ≫ quotientπ f g =
      (g.hom ⊗ₘ g.hom) ≫ μ[B.X] ≫ quotientπ f g := by
  rw [← IsMonHom.mul_hom_assoc, ← IsMonHom.mul_hom_assoc, coequalizer.condition]

include rf rg in
private theorem quotient_left :
    (f.hom ▷ B.X) ≫ μ[B.X] ≫ quotientπ f g =
      (g.hom ▷ B.X) ≫ μ[B.X] ≫ quotientπ f g := by
  have hf : r.hom ≫ f.hom = 𝟙 B.X := congrArg Mon.Hom.hom rf
  have hg : r.hom ≫ g.hom = 𝟙 B.X := congrArg Mon.Hom.hom rg
  have h := congrArg (fun k => (A.X ◁ r.hom) ≫ k) (quotient_square f g)
  simpa only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, hf, hg,
    tensorHom_id] using h

include rf rg in
private theorem quotient_right :
    (B.X ◁ f.hom) ≫ μ[B.X] ≫ quotientπ f g =
      (B.X ◁ g.hom) ≫ μ[B.X] ≫ quotientπ f g := by
  have hf : r.hom ≫ f.hom = 𝟙 B.X := congrArg Mon.Hom.hom rf
  have hg : r.hom ≫ g.hom = 𝟙 B.X := congrArg Mon.Hom.hom rg
  have h := congrArg (fun k => (r.hom ▷ A.X) ≫ k) (quotient_square f g)
  simpa only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, hf, hg,
    id_tensorHom] using h

private def quotientMulAux : quotientObj f g ⊗ B.X ⟶ quotientObj f g :=
  mapCoeqDesc f.hom g.hom (tensorRight B.X) (μ[B.X] ≫ quotientπ f g)
    (quotient_left f g r rf rg)

private theorem quotientMulAux_fac :
    (quotientπ f g ▷ B.X) ≫ quotientMulAux f g r rf rg = μ[B.X] ≫ quotientπ f g :=
  mapCoeqDesc_fac f.hom g.hom (tensorRight B.X) _ _

private def quotientMul : quotientObj f g ⊗ quotientObj f g ⟶ quotientObj f g :=
  mapCoeqDesc f.hom g.hom (tensorLeft (quotientObj f g)) (quotientMulAux f g r rf rg)
    (by
      change (quotientObj f g ◁ f.hom) ≫ _ = (quotientObj f g ◁ g.hom) ≫ _
      haveI : Epi (quotientπ f g ▷ A.X) := map_π_epi (tensorRight A.X) _ _
      apply (cancel_epi (quotientπ f g ▷ A.X)).1
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, quotientMulAux_fac]
      exact quotient_right f g r rf rg)

private theorem quotientMul_fac :
    (quotientπ f g ⊗ₘ quotientπ f g) ≫ quotientMul f g r rf rg = μ[B.X] ≫ quotientπ f g := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  have h : (quotientObj f g ◁ quotientπ f g) ≫ quotientMul f g r rf rg =
      quotientMulAux f g r rf rg :=
    mapCoeqDesc_fac f.hom g.hom (tensorLeft (quotientObj f g)) _ _
  exact (congrArg (fun k => (quotientπ f g ▷ B.X) ≫ k) h).trans
    (quotientMulAux_fac f g r rf rg)

private theorem quotient_epi₂ : Epi (quotientπ f g ⊗ₘ quotientπ f g) := by
  rw [MonoidalCategory.tensorHom_def]
  haveI : Epi (quotientπ f g ▷ B.X) := map_π_epi (tensorRight B.X) _ _
  haveI : Epi (quotientObj f g ◁ quotientπ f g) := map_π_epi (tensorLeft _) _ _
  infer_instance

private theorem quotient_epi₃ :
    Epi ((quotientπ f g ⊗ₘ quotientπ f g) ⊗ₘ quotientπ f g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, comp_whiskerRight]
  haveI : Epi ((quotientπ f g ▷ B.X) ▷ B.X) :=
    map_π_epi (tensorRight B.X ⋙ tensorRight B.X) _ _
  haveI : Epi ((quotientObj f g ◁ quotientπ f g) ▷ B.X) :=
    map_π_epi (tensorLeft (quotientObj f g) ⋙ tensorRight B.X) _ _
  haveI : Epi ((quotientObj f g ⊗ quotientObj f g) ◁ quotientπ f g) :=
    map_π_epi (tensorLeft _) _ _
  infer_instance

private def quotientMon : Mon C where
  X := quotientObj f g
  mon.one := η[B.X] ≫ quotientπ f g
  mon.mul := quotientMul f g r rf rg
  mon.one_mul := by
    haveI : Epi (𝟙_ C ◁ quotientπ f g) := map_π_epi (tensorLeft (𝟙_ C)) _ _
    apply (cancel_epi (𝟙_ C ◁ quotientπ f g)).1
    change (𝟙_ C ◁ quotientπ f g) ≫ ((η[B.X] ≫ quotientπ f g) ▷ _) ≫
      quotientMul f g r rf rg = _
    rw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc,
      ← tensorHom_def'_assoc, quotientMul_fac, MonObj.one_mul_assoc, leftUnitor_naturality]
  mon.mul_one := by
    haveI : Epi (quotientπ f g ▷ 𝟙_ C) := map_π_epi (tensorRight (𝟙_ C)) _ _
    apply (cancel_epi (quotientπ f g ▷ 𝟙_ C)).1
    change (quotientπ f g ▷ 𝟙_ C) ≫ (_ ◁ (η[B.X] ≫ quotientπ f g)) ≫
      quotientMul f g r rf rg = _
    rw [whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
      ← MonoidalCategory.tensorHom_def_assoc, quotientMul_fac, MonObj.mul_one_assoc,
      rightUnitor_naturality]
  mon.mul_assoc := by
    let q := quotientπ f g
    let m := quotientMul f g r rf rg
    letI := quotient_epi₃ f g
    apply (cancel_epi ((q ⊗ₘ q) ⊗ₘ q)).1
    change ((q ⊗ₘ q) ⊗ₘ q) ≫ (m ▷ _) ≫ m =
      ((q ⊗ₘ q) ⊗ₘ q) ≫ (α_ _ _ _).hom ≫ (_ ◁ m) ≫ m
    calc
      _ = (μ[B.X] ▷ B.X) ≫ μ[B.X] ≫ q := by
        rw [tensorHom_comp_whiskerRight_assoc]
        dsimp only [m]
        rw [quotientMul_fac, ← whiskerRight_comp_tensorHom_assoc, quotientMul_fac]
      _ = _ := by
        rw [MonObj.mul_assoc_assoc, associator_naturality_assoc,
          tensorHom_comp_whiskerLeft_assoc]
        dsimp only [m]
        rw [quotientMul_fac, ← whiskerLeft_comp_tensorHom_assoc, quotientMul_fac]

private def quotientHom : B ⟶ quotientMon f g r rf rg where
  hom := quotientπ f g
  isMonHom_hom.one_hom := rfl
  isMonHom_hom.mul_hom := (quotientMul_fac f g r rf rg).symm

private def quotientDesc {D : Mon C} (h : B ⟶ D) (w : f ≫ h = g ≫ h) :
    quotientMon f g r rf rg ⟶ D where
  hom := coequalizer.desc h.hom (congrArg Mon.Hom.hom w)
  isMonHom_hom.one_hom := by
    change (η[B.X] ≫ quotientπ f g) ≫ coequalizer.desc h.hom
      (congrArg Mon.Hom.hom w) = η[D.X]
    rw [Category.assoc]
    erw [coequalizer.π_desc]
    exact IsMonHom.one_hom h.hom
  isMonHom_hom.mul_hom := by
    letI := quotient_epi₂ f g
    apply (cancel_epi (quotientπ f g ⊗ₘ quotientπ f g)).1
    change (quotientπ f g ⊗ₘ quotientπ f g) ≫ quotientMul f g r rf rg ≫ _ =
      (quotientπ f g ⊗ₘ quotientπ f g) ≫ (_ ⊗ₘ _) ≫ _
    rw [← Category.assoc (quotientπ f g ⊗ₘ quotientπ f g), quotientMul_fac,
      Category.assoc, tensorHom_comp_tensorHom_assoc]
    erw [coequalizer.π_desc]
    exact IsMonHom.mul_hom h.hom

private theorem quotientDesc_fac {D : Mon C} (h : B ⟶ D) (w : f ≫ h = g ≫ h) :
    quotientHom f g r rf rg ≫ quotientDesc f g r rf rg h w = h :=
  Mon.Hom.ext' (coequalizer.π_desc _ _)

end Quotient

section Relations
variable [SymmetricCategory C]

private abbrev product {X : C} {B : Mon C} (i : X ⟶ B.X) :=
  (i ⊗ₘ i) ≫ μ[B.X]

private def sign (s : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : Y ⟶ Y :=
  (λ_ Y).inv ≫ (s ▷ Y) ≫ (λ_ Y).hom

private theorem product_post {X : C} {A B : Mon C} (i : X ⟶ A.X) (h : A ⟶ B) :
    product (B := B) (i ≫ h.hom) = product (B := A) i ≫ h.hom := by
  simp only [product, ← tensorHom_comp_tensorHom_assoc, Category.assoc, IsMonHom.mul_hom]

private theorem sign_natural (s : 𝟙_ C ⟶ 𝟙_ C) {Y Z : C} (f : Y ⟶ Z) :
    sign s Y ≫ f = f ≫ sign s Z := by
  simp only [sign, Category.assoc, ← leftUnitor_naturality,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

private theorem laws_pre {X Y : C} {B : Mon C} {i : Y ⟶ B.X}
    {s z : 𝟙_ C ⟶ 𝟙_ C} (h : GeneratorLaws s z B i) (f : X ⟶ Y) :
    GeneratorLaws s z B (f ≫ i) := by
  change (β_ Y Y).hom ≫ product (B := B) i = product (B := B) i ≫ sign s B.X ∧ _ at h
  constructor
  · change (β_ X X).hom ≫ product (B := B) (f ≫ i) =
      product (B := B) (f ≫ i) ≫ sign s B.X
    simp only [product, ← tensorHom_comp_tensorHom_assoc, Category.assoc]
    rw [← BraidedCategory.braiding_naturality_assoc]
    exact congrArg (fun k => (f ⊗ₘ f) ≫ k) (by simpa only [product, Category.assoc] using h.1)
  · intro x
    simpa only [Category.assoc, ← tensorHom_comp_tensorHom_assoc] using h.2 (x ≫ f)

variable [HasColimits C]

private abbrev pointSources (X : C) := ∐ (fun _ : 𝟙_ C ⟶ X => 𝟙_ C)
private abbrev relationSource (X : C) := (X ⊗ X) ⨿ pointSources X

private def relationLeft {X : C} {B : Mon C} (i : X ⟶ B.X) :
    relationSource X ⟶ B.X :=
  coprod.desc ((β_ X X).hom ≫ product (B := B) i)
    (Limits.Sigma.desc (fun x : 𝟙_ C ⟶ X =>
      (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ x) ≫ product (B := B) i))

private def relationRight (s z : 𝟙_ C ⟶ 𝟙_ C) {X : C} {B : Mon C} (i : X ⟶ B.X) :
    relationSource X ⟶ B.X :=
  coprod.desc (product (B := B) i ≫ sign s B.X)
    (Limits.Sigma.desc (fun x : 𝟙_ C ⟶ X => z ≫ x ≫ i))

private theorem laws_iff (s z : 𝟙_ C ⟶ 𝟙_ C) {X : C} {B : Mon C} (i : X ⟶ B.X) :
    GeneratorLaws s z B i ↔
      relationLeft (B := B) i = relationRight s z (B := B) i := by
  constructor
  · intro h
    apply coprod.hom_ext
    · simp only [relationLeft, relationRight, coprod.inl_desc]
      exact h.1
    · rw [relationLeft, relationRight, coprod.inr_desc, coprod.inr_desc]
      apply Limits.Sigma.hom_ext
      intro x
      simpa only [Limits.Sigma.ι_desc] using h.2 x
  · intro h
    constructor
    · have e := congrArg (fun k => coprod.inl ≫ k) h
      simp only [relationLeft, relationRight, coprod.inl_desc] at e
      exact e
    · intro x
      have e := congrArg (fun k =>
        Limits.Sigma.ι (fun _ : 𝟙_ C ⟶ X => 𝟙_ C) x ≫ coprod.inr ≫ k) h
      simpa only [relationLeft, relationRight, coprod.inr_desc, Limits.Sigma.ι_desc] using e

private theorem relationLeft_post {X : C} {A B : Mon C} (i : X ⟶ A.X) (h : A ⟶ B) :
    relationLeft (B := B) (i ≫ h.hom) = relationLeft (B := A) i ≫ h.hom := by
  apply coprod.hom_ext
  · simp only [relationLeft, coprod.inl_desc, coprod.inl_desc_assoc, product_post, Category.assoc]
  · simp only [relationLeft, coprod.inr_desc, coprod.inr_desc_assoc]
    apply Limits.Sigma.hom_ext
    intro x
    simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc, product_post, Category.assoc]

private theorem relationRight_post (s z : 𝟙_ C ⟶ 𝟙_ C)
    {X : C} {A B : Mon C} (i : X ⟶ A.X) (h : A ⟶ B) :
    relationRight s z (B := B) (i ≫ h.hom) =
      relationRight s z (B := A) i ≫ h.hom := by
  apply coprod.hom_ext
  · simp only [relationRight, coprod.inl_desc, coprod.inl_desc_assoc, product_post,
      Category.assoc, sign_natural]
  · simp only [relationRight, coprod.inr_desc, coprod.inr_desc_assoc]
    apply Limits.Sigma.hom_ext
    intro x
    simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc, Category.assoc]

end Relations

section Universal
variable [SymmetricCategory C]
variable (s z : 𝟙_ C ⟶ 𝟙_ C)

private structure UniversalAt (X : C) where
  obj : Mon C
  gen : X ⟶ obj.X
  laws : GeneratorLaws s z obj gen
  lift : ∀ (B : Mon C) (f : X ⟶ B.X), GeneratorLaws s z B f →
    ∃! h : obj ⟶ B, gen ≫ h.hom = f

private theorem UniversalAt.hom_ext {X : C} (A : UniversalAt s z X) {B : Mon C}
    {f g : A.obj ⟶ B} (h : A.gen ≫ f.hom = A.gen ≫ g.hom)
    (hL : GeneratorLaws s z B (A.gen ≫ g.hom)) : f = g := by
  obtain ⟨k, _, hk⟩ := A.lift B (A.gen ≫ g.hom) hL
  exact (hk f h).trans (hk g rfl).symm

private def UniversalAt.map {X : C} (A : UniversalAt s z X) {B : Mon C}
    (f : X ⟶ B.X) (hf : GeneratorLaws s z B f) : A.obj ⟶ B :=
  (A.lift B f hf).choose

private theorem UniversalAt.fac {X : C} (A : UniversalAt s z X) {B : Mon C}
    (f : X ⟶ B.X) (hf : GeneratorLaws s z B f) : A.gen ≫ (A.map s z f hf).hom = f :=
  (A.lift B f hf).choose_spec.1

variable [HasColimits C]
variable [∀ Y : C, PreservesColimits (tensorLeft Y)]
variable [∀ Y : C, PreservesColimits (tensorRight Y)]

set_option maxHeartbeats 1500000 in
private def presented (X : C) : UniversalAt s z X := by
  let T := freeMon X
  let i := freeGen X
  let Y := X ⨿ relationSource X
  let L := relationLeft (B := T) i
  let R := relationRight s z (B := T) i
  let a : freeMon Y ⟶ T := freeDesc T (coprod.desc i L)
  let b : freeMon Y ⟶ T := freeDesc T (coprod.desc i R)
  let r : T ⟶ freeMon Y := freeDesc (freeMon Y) (coprod.inl ≫ freeGen Y)
  have ha : r ≫ a = 𝟙 T := by
    apply free_hom_ext
    change i ≫ r.hom ≫ a.hom = i ≫ 𝟙 T.X
    rw [← Category.assoc, freeDesc_fac]
    change (coprod.inl ≫ freeGen Y) ≫ a.hom = _
    rw [Category.assoc, freeDesc_fac, coprod.inl_desc, Category.comp_id]
  have hb : r ≫ b = 𝟙 T := by
    apply free_hom_ext
    change i ≫ r.hom ≫ b.hom = i ≫ 𝟙 T.X
    rw [← Category.assoc, freeDesc_fac]
    change (coprod.inl ≫ freeGen Y) ≫ b.hom = _
    rw [Category.assoc, freeDesc_fac, coprod.inl_desc, Category.comp_id]
  let Q := quotientMon a b r ha hb
  let q := quotientHom a b r ha hb
  have hL : L = coprod.inr ≫ freeGen Y ≫ a.hom := by
    rw [freeDesc_fac, coprod.inr_desc]
  have hR : R = coprod.inr ≫ freeGen Y ≫ b.hom := by
    rw [freeDesc_fac, coprod.inr_desc]
  refine ⟨Q, i ≫ q.hom, ?_, ?_⟩
  · apply (laws_iff s z _).2
    rw [relationLeft_post, relationRight_post]
    change L ≫ q.hom = R ≫ q.hom
    rw [hL, hR]
    change (coprod.inr ≫ freeGen Y ≫ a.hom) ≫ quotientπ a b =
      (coprod.inr ≫ freeGen Y ≫ b.hom) ≫ quotientπ a b
    simpa only [Category.assoc] using
      congrArg (fun k => coprod.inr ≫ freeGen Y ≫ k) (coequalizer.condition a.hom b.hom)
  · intro B f hf
    let k : T ⟶ B := freeDesc B f
    have hk : i ≫ k.hom = f := freeDesc_fac B f
    have hrel := (laws_iff s z f).1 hf
    rw [← hk, relationLeft_post, relationRight_post] at hrel
    have hab : a ≫ k = b ≫ k := by
      apply free_hom_ext
      change freeGen Y ≫ a.hom ≫ k.hom = freeGen Y ≫ b.hom ≫ k.hom
      rw [← Category.assoc, ← Category.assoc, show freeGen Y ≫ a.hom = coprod.desc i L from
        freeDesc_fac T _, show freeGen Y ≫ b.hom = coprod.desc i R from freeDesc_fac T _]
      apply coprod.hom_ext
      · simp only [coprod.inl_desc_assoc]
      · simpa only [coprod.inr_desc_assoc] using hrel
    let h := quotientDesc a b r ha hb k hab
    have hq : q ≫ h = k := quotientDesc_fac a b r ha hb k hab
    refine ⟨h, ?_, ?_⟩
    · simpa only [Category.assoc, Mon.comp_hom'] using
        (congrArg (fun l : T ⟶ B => i ≫ l.hom) hq).trans hk
    · intro h' hh'
      have e : q ≫ h' = q ≫ h := by
        apply free_hom_ext
        simpa only [Mon.comp_hom', ← Category.assoc] using hh'.trans
          (by simpa only [Mon.comp_hom', ← Category.assoc] using
            ((congrArg (fun l : T ⟶ B => i ≫ l.hom) hq).trans hk).symm)
      haveI : Epi q.hom := by
        change Epi (quotientπ a b)
        infer_instance
      exact Mon.Hom.ext' ((cancel_epi q.hom).1 (congrArg Mon.Hom.hom e))

private def exterior : ExteriorFunctor s z where
  F.obj X := (presented s z X).obj
  F.map {X Y} f := (presented s z X).map s z (f ≫ (presented s z Y).gen)
    (laws_pre (presented s z Y).laws f)
  F.map_id X := by
    apply (presented s z X).hom_ext s z
    · rw [UniversalAt.fac]
      simp
    · simpa using (presented s z X).laws
  F.map_comp {X Y Z} f g := by
    let a := presented s z X
    let b := presented s z Y
    let c := presented s z Z
    have h (f : X ⟶ Y) : a.gen ≫ (a.map s z (f ≫ b.gen) (laws_pre b.laws f)).hom =
        f ≫ b.gen := a.fac s z _ _
    have k : b.gen ≫ (b.map s z (g ≫ c.gen) (laws_pre c.laws g)).hom = g ≫ c.gen :=
      b.fac s z _ _
    apply a.hom_ext s z
    · change a.gen ≫ (a.map s z ((f ≫ g) ≫ c.gen) _).hom =
        a.gen ≫ (a.map s z (f ≫ b.gen) _).hom ≫ (b.map s z (g ≫ c.gen) _).hom
      rw [UniversalAt.fac, ← Category.assoc a.gen, h]
      simp only [Category.assoc, k]
    · change GeneratorLaws s z c.obj
        (a.gen ≫ (a.map s z (f ≫ b.gen) _).hom ≫ (b.map s z (g ≫ c.gen) _).hom)
      rw [← Category.assoc a.gen, h]
      simpa only [Category.assoc, k] using laws_pre c.laws (f ≫ g)
  gen.app X := (presented s z X).gen
  gen.naturality X Y f := by
    exact ((presented s z X).fac s z _ _).symm
  relations X := (presented s z X).laws
  universal X := (presented s z X).lift

end Universal

section Comparison

variable [SymmetricCategory C] {s z : 𝟙_ C ⟶ 𝟙_ C}

private theorem realizes_of_universal (E : ExteriorFunctor s z)
    {X : C} {A : Mon C} (i : X ⟶ A.X) (hi : GeneratorLaws s z A i)
    (hu : ∀ (B : Mon C) (f : X ⟶ B.X), GeneratorLaws s z B f →
      ∃! h : A ⟶ B, i ≫ h.hom = f) :
    Realizes E A i := by
  obtain ⟨f, hf, _⟩ := E.universal X A i hi
  obtain ⟨g, hg, _⟩ := hu (E.F.obj X) (E.gen.app X) (E.relations X)
  obtain ⟨k, _, hk⟩ := E.universal X (E.F.obj X) (E.gen.app X) (E.relations X)
  obtain ⟨l, _, hl⟩ := hu A i hi
  have hfg : f ≫ g = 𝟙 _ := by
    apply (hk (f ≫ g) _).trans (hk (𝟙 _) (by exact Category.comp_id _)).symm
    change (E.gen.app X : X ⟶ _) ≫ f.hom ≫ g.hom = _
    erw [← Category.assoc, hf]
    exact hg
  have hgf : g ≫ f = 𝟙 _ := by
    apply (hl (g ≫ f) _).trans (hl (𝟙 _) (by exact Category.comp_id _)).symm
    change i ≫ g.hom ≫ f.hom = _
    rw [← Category.assoc, hg]
    exact hf
  exact ⟨⟨f, g, hfg, hgf⟩, hf⟩

end Comparison

section Sets

private theorem typeScalars : ScalarLaws (C := Type u) (𝟙 _) (𝟙 _) := by
  refine ⟨by simp, fun t => ⟨?_, ?_⟩⟩ <;>
    apply ConcreteCategory.hom_ext <;> intro p <;> exact @Subsingleton.elim (PUnit : Type u) _ _ _

private def singletonGen (X : Type u) : X ⟶ (finitePowerSet X).X :=
  TypeCat.ofHom (fun x : X => ({x} : Finset X))

private theorem singletonLaws (X : Type u) :
    GeneratorLaws (𝟙 _) (𝟙 _) (finitePowerSet X) (singletonGen X) := by
  constructor
  · apply ConcreteCategory.hom_ext
    intro p
    change ({p.2} : Finset X) ∪ {p.1} = {p.1} ∪ {p.2}
    exact Finset.union_comm _ _
  · intro x
    apply ConcreteCategory.hom_ext
    intro p
    change ({x p} : Finset X) ∪ {x p} = {x p}
    exact Finset.union_self _

private def idempotentProduct {X N : Type u} [Monoid N] (f : X → N)
    (hc : ∀ a b, Commute (f a) (f b)) (s : Finset X) : N :=
  s.noncommProd f (fun a _ b _ _ => hc a b)

private theorem idempotentProduct_insert {X N : Type u} [Monoid N] (f : X → N)
    (hc : ∀ a b, Commute (f a) (f b)) (hi : ∀ a, f a * f a = f a)
    (a : X) (s : Finset X) :
    idempotentProduct f hc (insert a s) = f a * idempotentProduct f hc s := by
  have fresh (t : Finset X) (ht : a ∉ t) :
      idempotentProduct f hc (insert a t) = f a * idempotentProduct f hc t :=
    Finset.noncommProd_insert_of_notMem t a f _ ht
  by_cases ha : a ∈ s
  · have e := fresh (s.erase a) (Finset.notMem_erase a s)
    rw [Finset.insert_erase ha] at e
    rw [Finset.insert_eq_of_mem ha, e, ← mul_assoc, hi]
  · exact fresh s ha

private theorem idempotentProduct_empty {X N : Type u} [Monoid N] (f : X → N)
    (hc : ∀ a b, Commute (f a) (f b)) :
    idempotentProduct f hc ∅ = 1 := Finset.noncommProd_empty _ _

private theorem singletonUniversal (X : Type u) (B : Mon (Type u))
    (f : X ⟶ B.X) (hf : GeneratorLaws (𝟙 _) (𝟙 _) B f) :
    ∃! h : finitePowerSet X ⟶ B, singletonGen X ≫ h.hom = f := by
  letI : Monoid B.X := MonTypeEquivalenceMon.monMonoid B.X
  have hc (a b : X) : Commute (f a) (f b) := by
    have e := ConcreteCategory.congr_hom (CC := fun T : Type u => T) hf.1 (a, b)
    exact e.symm
  have hi (a : X) : f a * f a = f a := by
    have e := ConcreteCategory.congr_hom (CC := fun T : Type u => T)
      (hf.2 (TypeCat.ofHom (fun _ => a))) PUnit.unit
    exact e
  let p := idempotentProduct (fun a => f a) hc
  have pe : p ∅ = 1 := idempotentProduct_empty _ _
  have pins (a : X) (s : Finset X) : p (insert a s) = f a * p s :=
    idempotentProduct_insert _ _ hi a s
  have ps (a : X) : p {a} = f a := by
    have e : insert a (∅ : Finset X) = {a} := by simp
    rw [← e, pins, pe, mul_one]
  have pu (s t : Finset X) : p (s ∪ t) = p s * p t := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.empty_union, pe, one_mul]
    | insert a s ha ih => rw [Finset.insert_union, pins, pins, ih, mul_assoc]
  let h : finitePowerSet X ⟶ B :=
    { hom := TypeCat.ofHom p
      isMonHom_hom.one_hom := by
        apply ConcreteCategory.hom_ext
        exact fun _ => pe
      isMonHom_hom.mul_hom := by
        apply ConcreteCategory.hom_ext
        exact fun s => pu s.1 s.2 }
  refine ⟨h, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    exact ps
  · intro k hk
    have kg (a : X) : k.hom ({a} : Finset X) = f a :=
      ConcreteCategory.congr_hom (CC := fun T : Type u => T) hk a
    have ke : k.hom (∅ : Finset X) = 1 :=
      ConcreteCategory.congr_hom (CC := fun T : Type u => T) (IsMonHom.one_hom k.hom) PUnit.unit
    have ku (s t : Finset X) : k.hom (s ∪ t : Finset X) = k.hom s * k.hom t :=
      ConcreteCategory.congr_hom (CC := fun T : Type u => T) (IsMonHom.mul_hom k.hom) (s, t)
    apply Mon.Hom.ext'
    apply ConcreteCategory.hom_ext
    intro s
    change k.hom s = p s
    induction s using Finset.induction_on with
    | empty => exact ke.trans pe.symm
    | insert a s ha ih =>
      calc
        k.hom (insert a s : Finset X) = k.hom ({a} ∪ s : Finset X) := by rw [Finset.singleton_union]
        _ = f a * p s := by rw [ku, kg, ih]
        _ = p (insert a s) := (pins a s).symm

end Sets

section Modules

open scoped TensorProduct
open ModuleCat.MonoidalCategory

variable (R : Type u) [CommRing R]
variable (M : Type u) [AddCommGroup M] [Module R M]

private theorem moduleScalars : ScalarLaws (C := ModuleCat.{u} R) (-𝟙 _) 0 := by
  refine ⟨?_, fun t => ⟨?_, ?_⟩⟩ <;> simp

private abbrev extMon : Mon (ModuleCat.{u} R) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of R (ExteriorAlgebra R M))

private def extGen : ModuleCat.of R M ⟶ (extMon R M).X :=
  ModuleCat.ofHom (ExteriorAlgebra.ι R (M := M))

private theorem moduleProduct_tmul {X : ModuleCat.{u} R} {B : Mon (ModuleCat.{u} R)}
    (f : X ⟶ B.X) (x y : X) :
    ((f ⊗ₘ f) ≫ μ[B.X]) (x ⊗ₜ[R] y) = μ[B.X] (f x ⊗ₜ[R] f y) := by
  rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]

private theorem moduleSign (B : ModuleCat.{u} R) (b : B) :
    ((λ_ B).inv ≫ ((-𝟙 (𝟙_ (ModuleCat.{u} R))) ▷ B) ≫ (λ_ B).hom) b = -b := by
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  change (-(1 : R)) • b = -b
  simp

private theorem extLaws : GeneratorLaws (-𝟙 _) 0 (extMon R M) (extGen R M) := by
  constructor
  · apply ModuleCat.hom_ext
    refine TensorProduct.ext (LinearMap.ext₂ fun x y => ?_)
    change ((β_ (ModuleCat.of R M) (ModuleCat.of R M)).hom ≫
      (extGen R M ⊗ₘ extGen R M) ≫ μ[(extMon R M).X]) (x ⊗ₜ[R] y) =
      (((extGen R M ⊗ₘ extGen R M) ≫ μ[(extMon R M).X]) ≫
        ((λ_ _).inv ≫ ((-𝟙 (𝟙_ (ModuleCat.{u} R))) ▷ _) ≫ (λ_ _).hom)) (x ⊗ₜ[R] y)
    rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply, moduleProduct_tmul,
      ModuleCat.comp_apply, moduleSign, moduleProduct_tmul]
    change ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x =
      -(ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y)
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) y x)
  · intro p
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change ((λ_ (𝟙_ (ModuleCat.{u} R))).inv ≫ (p ⊗ₘ p) ≫
      (extGen R M ⊗ₘ extGen R M) ≫ μ[(extMon R M).X]) (1 : R) =
      ((0 : 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ (ModuleCat.{u} R)) ≫ p ≫ extGen R M) (1 : R)
    rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, moduleProduct_tmul]
    change ExteriorAlgebra.ι R (p.hom 1) * ExteriorAlgebra.ι R (p.hom 1) =
      ExteriorAlgebra.ι R (p.hom 0)
    rw [ExteriorAlgebra.ι_sq_zero, p.hom.map_zero, map_zero]

private theorem moduleSquare {B : Mon (ModuleCat.{u} R)}
    (f : ModuleCat.of R M ⟶ B.X) (h : GeneratorLaws (-𝟙 _) 0 B f) (x : M) :
    μ[B.X] (f x ⊗ₜ[R] f x) = 0 := by
  let p : 𝟙_ (ModuleCat.{u} R) ⟶ ModuleCat.of R M :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)
  have e := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (h.2 p)) (1 : R)
  change ((λ_ (𝟙_ (ModuleCat.{u} R))).inv ≫ (p ⊗ₘ p) ≫ (f ⊗ₘ f) ≫ μ[B.X]) (1 : R) =
    ((0 : 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ (ModuleCat.{u} R)) ≫ p ≫ f) (1 : R) at e
  rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, moduleProduct_tmul] at e
  change μ[B.X] (f (p.hom 1) ⊗ₜ[R] f (p.hom 1)) = f.hom (p.hom 0) at e
  have hp : p.hom (1 : R) = x := LinearMap.toSpanSingleton_apply_one R M x
  rw [hp, p.hom.map_zero, f.hom.map_zero] at e
  exact e

open scoped ModuleCat.MonModuleEquivalenceAlgebra in
private theorem extUniversal (B : Mon (ModuleCat.{u} R))
    (f : ModuleCat.of R M ⟶ B.X) (hf : GeneratorLaws (-𝟙 _) 0 B f) :
    ∃! h : extMon R M ⟶ B, extGen R M ≫ h.hom = f := by
  have sq (x : M) : f.hom x * f.hom x = 0 := moduleSquare R M f hf x
  let a : ExteriorAlgebra R M →ₐ[R] B.X := ExteriorAlgebra.lift R ⟨f.hom, sq⟩
  let h : extMon R M ⟶ B :=
    { hom := ModuleCat.ofHom a.toLinearMap
      isMonHom_hom.one_hom := by
        exact ModuleCat.hom_ext (LinearMap.ext a.commutes)
      isMonHom_hom.mul_hom := by
        apply ModuleCat.hom_ext
        exact TensorProduct.ext (LinearMap.ext₂ a.map_mul) }
  refine ⟨h, ?_, ?_⟩
  · exact ModuleCat.hom_ext (ExteriorAlgebra.ι_comp_lift R f.hom sq)
  · intro k hk
    let b : ExteriorAlgebra R M →ₐ[R] B.X :=
      { toFun := k.hom.hom
        map_one' := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
          (IsMonHom.one_hom k.hom)) (1 : R)
        map_mul' := fun x y => LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
          (IsMonHom.mul_hom k.hom)) (x ⊗ₜ[R] y)
        map_zero' := k.hom.hom.map_zero
        map_add' := k.hom.hom.map_add
        commutes' := fun r => LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
          (IsMonHom.one_hom k.hom)) r }
    have e : b = a := (ExteriorAlgebra.lift_unique R f.hom sq b).mp
      (ModuleCat.hom_ext_iff.mp hk)
    exact Mon.Hom.ext' (ModuleCat.hom_ext (congrArg AlgHom.toLinearMap e))

end Modules

end
end OMA.ExteriorConstruction

open OMA.S_mo_127476 OMA.ExteriorConstruction in
theorem OMA.solution : type_of% @OMA.S_mo_127476.main := by
  refine ⟨?_, ?_⟩
  · intro C _ _ _ _ _ _ s z _
    exact exterior s z
  · constructor
    · refine ⟨typeScalars, ?_⟩
      intro X
      exact realizes_of_universal _ (singletonGen X) (singletonLaws X) (singletonUniversal X)
    · intro R _
      refine ⟨moduleScalars R, ?_⟩
      intro M _ _
      exact realizes_of_universal _ (extGen R M) (extLaws R M) (extUniversal R M)
