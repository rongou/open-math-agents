import OMAStatements.S_mo_161909

/-
Crux. For every universe u, every category A with objects and morphisms in Type u
and all arrows invertible, every multiplicative morphism property W on A, every
x and y in A, every natural number n, and every n-simplex p of hammockHom W x y,
compose each row in A using the inverse of each leftward arrow. For every pair
of row indices i and j in [n], the resulting arrows from x to y are equal.
For every natural number m, every monotone map θ from [m] to [n], and every
i in [m], the composite of row i of the restriction of p along θ equals the
composite of row θ(i) of p. In particular, for every pair of vertices and
every edge between them, their row composites agree.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits OMA.S_mo_161909

namespace OMA.Mo161909

universe u

noncomputable section

section Collapse

variable {A : Type u} [Category.{u} A] [IsGroupoid A]
variable {W : MorphismProperty A} {m n : SimplexCategory}

private def columnToDiagram : Column W n ⥤q ((SimplexCategory.toCat.obj n) ⥤ A) where
  obj X := X.diagram
  map {X Y} e := by
    change ColumnArrow X Y at e
    cases e with
    | right f => exact f
    | left f _ =>
      letI : IsIso f := NatIso.isIso_of_isIso_app f
      exact inv f

private abbrev collapsePaths : Paths (Column W n) ⥤ ((SimplexCategory.toCat.obj n) ⥤ A) :=
  Paths.lift columnToDiagram

private theorem collapse_right {X Y : Column W n} (f : X.diagram ⟶ Y.diagram) :
    (collapsePaths (W := W) (n := n)).map (rightPath (X := X) (Y := Y) f) = f :=
  Paths.lift_toPath columnToDiagram (ColumnArrow.right f)

private theorem collapse_left {X Y : Column W n} (f : Y.diagram ⟶ X.diagram)
    (h : ∀ i, W (f.app i)) :
    letI : IsIso f := NatIso.isIso_of_isIso_app f
    (collapsePaths (W := W) (n := n)).map (leftPath (X := X) (Y := Y) f h) = inv f :=
  Paths.lift_toPath columnToDiagram (ColumnArrow.left f h)

variable [W.IsMultiplicative]

-- Composing columns in the functor category packages all row composites into one
-- natural transformation, including the inverse of every leftward column.
private def collapse : ColumnCategory W n ⥤ ((SimplexCategory.toCat.obj n) ⥤ A) :=
  CategoryTheory.Quotient.lift _ (collapsePaths (W := W) (n := n)) (by
    intro X Y p q hpq
    cases hpq with
    | rightId X =>
      exact (collapse_right (X := X) (Y := X) (𝟙 X.diagram)).trans
        ((collapsePaths (W := W) (n := n)).map_id ((Paths.of _).obj X)).symm
    | leftId X =>
      exact (collapse_left (X := X) (Y := X) (𝟙 X.diagram) _).trans
        (IsIso.inv_id.trans ((collapsePaths (W := W) (n := n)).map_id ((Paths.of _).obj X)).symm)
    | rightComp f g =>
      simp only [Functor.map_comp, collapse_right]
      rfl
    | @leftComp X Y Z f g hf hg =>
      have : IsIso f := NatIso.isIso_of_isIso_app f
      have : IsIso g := NatIso.isIso_of_isIso_app g
      rw [Functor.map_comp, collapse_left (X := X), collapse_left (X := Y)]
      exact (IsIso.inv_comp (f := g) (h := f)).symm.trans
        (collapse_left (X := X) (Y := Z) (g ≫ f) (fun i => W.comp_mem _ _ (hg i) (hf i))).symm)

private def precompose (θ : m ⟶ n) :
    ((SimplexCategory.toCat.obj n) ⥤ A) ⥤ ((SimplexCategory.toCat.obj m) ⥤ A) :=
  (Functor.whiskeringLeft _ _ _).obj (SimplexCategory.toCat.map θ).toFunctor

private theorem collapse_restrict (θ : m ⟶ n) :
    restrictHammocks (W := W) θ ⋙ collapse = collapse ⋙ precompose (A := A) θ := by
  apply CategoryTheory.Quotient.lift_unique'
  refine Paths.ext_functor rfl ?_
  intro X Y e
  change ColumnArrow X Y at e
  let R := restrictColumns (W := W) θ
  have h (a : ColumnArrow X Y) :
      (restrictPaths θ).map ((Paths.of _).map a) =
        (CategoryTheory.Quotient.functor (HammockRelation W m)).map ((Paths.of _).map (R.map a)) :=
    Paths.lift_toPath _ (show X ⟶ Y from a)
  change (collapse (W := W) (n := m)).map
    ((restrictPaths (W := W) θ).map ((Paths.of (Column W n)).map (show X ⟶ Y from e))) = _
  rw [h e]
  change _ = 𝟙 _ ≫
    (CategoryTheory.Quotient.functor (HammockRelation W n) ⋙
      collapse ⋙ precompose (A := A) θ).map ((Paths.of (Column W n)).map (show X ⟶ Y from e)) ≫
    𝟙 _
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  cases e with
  | right f =>
    change (collapsePaths (W := W)).map (rightPath
      (X := R.obj X) (Y := R.obj Y) ((precompose (A := A) θ).map f)) =
      (precompose (A := A) θ).map ((collapsePaths (W := W)).map (rightPath (X := X) (Y := Y) f))
    exact (collapse_right (X := R.obj X) (Y := R.obj Y) ((precompose (A := A) θ).map f)).trans
      (congrArg ((precompose (A := A) θ).map) (collapse_right (X := X) (Y := Y) f)).symm
  | left f hf =>
    have : IsIso f := NatIso.isIso_of_isIso_app f
    change (collapsePaths (W := W)).map (leftPath
      (X := R.obj X) (Y := R.obj Y) ((precompose (A := A) θ).map f) (fun i => hf _)) =
      (precompose (A := A) θ).map ((collapsePaths (W := W)).map (leftPath (X := X) (Y := Y) f hf))
    exact (collapse_left (X := R.obj X) (Y := R.obj Y) ((precompose (A := A) θ).map f)
      (fun i => hf _)).trans
      ((Functor.map_inv (precompose (A := A) θ) f).symm.trans
        (congrArg ((precompose (A := A) θ).map) (collapse_left (X := X) (Y := Y) f hf)).symm)

private def row {x y : A}
    (p : constantColumn W n x ⟶ constantColumn W n y)
    (i : SimplexCategory.toCat.obj n) : x ⟶ y :=
  ((collapse (W := W) (n := n)).map p).app i

private theorem row_restrict (θ : m ⟶ n) {x y : A}
    (p : constantColumn W n x ⟶ constantColumn W n y)
    (i : SimplexCategory.toCat.obj m) :
    row ((restrictHammocks θ).map p) i =
      row p ((SimplexCategory.toCat.map θ).toFunctor.obj i) := by
  have h := Functor.congr_hom (collapse_restrict (W := W) θ) p
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _ at h
  have h' : (restrictHammocks θ ⋙ collapse).map p = (collapse ⋙ precompose θ).map p := by
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact NatTrans.congr_app h' i

private theorem row_eq {x y : A} (p : constantColumn W n x ⟶ constantColumn W n y)
    (i j : SimplexCategory.toCat.obj n) : row p i = row p j := by
  have step (i j : SimplexCategory.toCat.obj n) (e : i ⟶ j) :
      row p i = row p j := by
    have h := ((collapse (W := W)).map p).naturality e
    change 𝟙 x ≫ row p j = row p i ≫ 𝟙 y at h
    simpa only [Category.id_comp, Category.comp_id] using h.symm
  let i' : Fin (n.len + 1) := i
  let j' : Fin (n.len + 1) := j
  rcases le_total i' j' with h | h
  · exact step i j (homOfLE (X := Fin (n.len + 1)) h)
  · exact (step j i (homOfLE (X := Fin (n.len + 1)) h)).symm

private def componentRow (x y : A) : (hammockHom W x y).π₀ → (x ⟶ y) :=
  SSet.π₀.lift (fun p => row p (0 : Fin 1)) (by
    intro p q e
    have hp := congrArg (fun t : (hammockHom W x y) _⦋0⦌ => row t (0 : Fin 1)) e.src_eq
    have hq := congrArg (fun t : (hammockHom W x y) _⦋0⦌ => row t (0 : Fin 1)) e.tgt_eq
    have hm : row ((restrictHammocks (SimplexCategory.δ 1)).map e.edge) (0 : Fin 1) =
        row ((restrictHammocks (SimplexCategory.δ 0)).map e.edge) (0 : Fin 1) := by
      exact (row_restrict (SimplexCategory.δ 1) e.edge (0 : Fin 1)).trans
        ((row_eq e.edge _ _).trans (row_restrict (SimplexCategory.δ 0) e.edge (0 : Fin 1)).symm)
    exact hp.symm.trans (hm.trans hq))

private def singleArrow {x y : A} (f : x ⟶ y) : (hammockHom W x y) _⦋0⦌ :=
  (CategoryTheory.Quotient.functor (HammockRelation W ⦋0⦌)).map
    (rightPath (X := (constantColumn W ⦋0⦌ x).as)
      (Y := (constantColumn W ⦋0⦌ y).as) ((CategoryTheory.Functor.const _).map f))

private theorem componentRow_single {x y : A} (f : x ⟶ y) :
    componentRow (W := W) x y (SSet.π₀.mk (singleArrow (W := W) f)) = f := by
  change ((collapsePaths (W := W) (n := ⦋0⦌)).map
    (rightPath (X := (constantColumn W ⦋0⦌ x).as)
      (Y := (constantColumn W ⦋0⦌ y).as) ((CategoryTheory.Functor.const _).map f))).app
        (0 : Fin 1) = f
  exact NatTrans.congr_app
    (collapse_right (X := (constantColumn W ⦋0⦌ x).as)
      (Y := (constantColumn W ⦋0⦌ y).as) ((CategoryTheory.Functor.const _).map f)) (0 : Fin 1)

end Collapse

section Components

variable {C D : SimplicialCategory.{u}}

private theorem component_surjective {x y : ForgetEnrichment SSet C} :
    Function.Surjective (component (C := C) (x := x) (y := y)) := by
  intro p
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective p
  let E := SSet.unitHomEquiv (x ⟶[SSet] y)
  exact ⟨ForgetEnrichment.homOf SSet (E.symm s),
    congrArg SSet.π₀.mk (E.apply_symm_apply s)⟩

private theorem component_precomp {x y z : ForgetEnrichment SSet C}
    (f : x ⟶ y) {g h : y ⟶ z} (e : component (C := C) g = component (C := C) h) :
    component (C := C) (f ≫ g) = component (C := C) (f ≫ h) := by
  let pre : (y ⟶[SSet] z) ⟶ (x ⟶[SSet] z) :=
    (λ_ (y ⟶[SSet] z)).inv ≫ (ForgetEnrichment.homTo SSet f ▷ (y ⟶[SSet] z)) ≫
      eComp SSet x y z
  exact congrArg (SSet.mapπ₀ pre) e

private theorem component_postcomp {x y z : ForgetEnrichment SSet C}
    (f : y ⟶ z) {g h : x ⟶ y} (e : component (C := C) g = component (C := C) h) :
    component (C := C) (g ≫ f) = component (C := C) (h ≫ f) := by
  let post : (x ⟶[SSet] y) ⟶ (x ⟶[SSet] z) :=
    (ρ_ (x ⟶[SSet] y)).inv ≫ ((x ⟶[SSet] y) ◁ ForgetEnrichment.homTo SSet f) ≫
      eComp SSet x y z
  exact congrArg (SSet.mapπ₀ post) e

private def UniqueEndComponent (C : SimplicialCategory.{u}) : Prop :=
  ∀ x : C, Subsingleton ((x ⟶[SSet] x).π₀)

private theorem uniqueEndComponent_leg (F : EnrichedFunctor SSet C D)
    (hF : DwyerKanEquivalence F) :
    UniqueEndComponent C ↔ UniqueEndComponent D := by
  constructor
  · intro hC y
    obtain ⟨x, f, g, _, hgf⟩ := hF.2 (ForgetEnrichment.of SSet y)
    have hImage : Subsingleton ((F.obj x ⟶[SSet] F.obj x).π₀) := by
      constructor
      intro a b
      obtain ⟨a, rfl⟩ := (hF.1 x x).1.surjective a
      obtain ⟨b, rfl⟩ := (hF.1 x x).1.surjective b
      exact congrArg (SSet.mapπ₀ (F.map x x)) ((hC x).elim a b)
    constructor
    intro a b
    obtain ⟨p, rfl⟩ := component_surjective (C := D) a
    obtain ⟨q, rfl⟩ := component_surjective (C := D) b
    have conjugate (r : ForgetEnrichment.of SSet y ⟶ ForgetEnrichment.of SSet y) :
        component (C := D) ((g ≫ (f ≫ r ≫ g)) ≫ f) = component (C := D) r := by
      calc
        component (C := D) ((g ≫ (f ≫ r ≫ g)) ≫ f) =
            component (C := D) ((g ≫ f) ≫ r ≫ (g ≫ f)) := by simp only [Category.assoc]
        _ = component (C := D) (𝟙 _ ≫ r ≫ (g ≫ f)) :=
          component_postcomp (C := D) (r ≫ (g ≫ f)) hgf
        _ = component (C := D) r := by
          rw [Category.id_comp]
          simpa only [Category.comp_id] using component_precomp (C := D) r hgf
    exact (conjugate p).symm.trans
      ((component_postcomp (C := D) f (component_precomp (C := D) g
        (hImage.elim (component (C := D) (f ≫ p ≫ g))
          (component (C := D) (f ≫ q ≫ g))))).trans (conjugate q))
  · intro hD x
    exact ⟨fun a b => (hF.1 x x).1.injective ((hD (F.obj x)).elim _ _)⟩

private theorem uniqueEndComponent_invariant (h : DwyerKanEquivalent C D) :
    UniqueEndComponent C ↔ UniqueEndComponent D := by
  induction h with
  | rel _ _ h =>
    obtain ⟨F, hF⟩ := h
    exact uniqueEndComponent_leg F hF
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Components


-- Zhen Lin’s example has one object and two 1-cells composed by XOR.
-- https://mathoverflow.net/questions/161909#comment413395_161909
-- Its hom-category has a unique 2-cell between every pair of 1-cells.
private def BitCell : Type u := ULift.{u} Bool

private def bitCell : Bool → BitCell.{u} := ULift.up

private def cellBit : BitCell.{u} → Bool := ULift.down

private instance : Category.{u} BitCell.{u} where
  Hom _ _ := PUnit.{u+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private instance (x y : BitCell.{u}) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton PUnit)

private def bitFunctor {D : Type*} [Category* D] (f : D → Bool) : D ⥤ BitCell.{u} where
  obj d := bitCell (f d)
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem bitFunctor_ext {D : Type*} [Category* D] {F G : D ⥤ BitCell.{u}}
    (h : ∀ d, F.obj d = G.obj d) : F = G :=
  CategoryTheory.Functor.ext h (fun _ _ _ => Subsingleton.elim _ _)

private abbrev bitEnrichment : EnrichedCategory Cat.{u,u} PUnit.{u+1} where
  Hom _ _ := Cat.of BitCell.{u}
  id _ := (bitFunctor (fun _ : Cat.chosenTerminal.{u,u} => false)).toCatHom
  comp _ _ _ := (bitFunctor (fun p : BitCell.{u} × BitCell.{u} =>
    cellBit p.1 ^^ cellBit p.2)).toCatHom
  id_comp _ _ := by
    apply Cat.Hom.ext
    apply bitFunctor_ext
    intro b
    change bitCell (false ^^ cellBit b) = b
    rw [Bool.false_xor]
    rfl
  comp_id _ _ := by
    apply Cat.Hom.ext
    apply bitFunctor_ext
    intro b
    change bitCell (cellBit b ^^ false) = b
    rw [Bool.xor_false]
    rfl
  assoc _ _ _ _ := by
    apply Cat.Hom.ext
    apply bitFunctor_ext
    intro p
    change bitCell ((cellBit p.1 ^^ cellBit p.2.1) ^^ cellBit p.2.2) =
      bitCell (cellBit p.1 ^^ (cellBit p.2.1 ^^ cellBit p.2.2))
    rw [Bool.xor_assoc]

private def bitTwo : TwoCategory.{u} := ⟨PUnit.{u+1}, bitEnrichment⟩

private def bitArrow {x y : Underlying bitTwo.{u}} (b : Bool) : x ⟶ y :=
  (bitFunctor (fun _ : Cat.chosenTerminal.{u,u} => b)).toCatHom

private def arrowBit {x y : Underlying bitTwo.{u}} (f : x ⟶ y) : Bool :=
  cellBit (underlyingCell bitTwo f)

private theorem arrowBit_bitArrow {x y : Underlying bitTwo.{u}} (b : Bool) :
    arrowBit (bitArrow (x := x) (y := y) b) = b := rfl

private theorem arrowBit_injective {x y : Underlying bitTwo.{u}} :
    Function.Injective (arrowBit (x := x) (y := y)) := by
  intro f g h
  apply Cat.Hom.ext
  apply Cat.fromChosenTerminalEquiv.injective
  exact congrArg bitCell h

private theorem arrowBit_id (x : Underlying bitTwo.{u}) :
    arrowBit (𝟙 x) = false := rfl

private theorem arrowBit_comp {x y z : Underlying bitTwo.{u}} (f : x ⟶ y) (g : y ⟶ z) :
    arrowBit (f ≫ g) = (arrowBit f ^^ arrowBit g) := rfl

private instance : IsGroupoid (Underlying bitTwo.{u}) where
  all_isIso {x y} f := by
    refine ⟨bitArrow (arrowBit f), ?_, ?_⟩
    · apply arrowBit_injective
      rw [arrowBit_comp, arrowBit_bitArrow, Bool.xor_self, arrowBit_id]
    · apply arrowBit_injective
      rw [arrowBit_comp, arrowBit_bitArrow, Bool.xor_self, arrowBit_id]

private def star : Underlying bitTwo.{u} := PUnit.unit

private theorem coreComponents (x y : coreNerve bitTwo.{u}) :
    Subsingleton ((x ⟶[SSet] y).π₀) := by
  change Subsingleton ((nerve (Core BitCell.{u})).π₀)
  constructor
  intro a b
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  let f : nerveEquiv a ⟶ nerveEquiv b :=
    ⟨{ hom := PUnit.unit, inv := PUnit.unit }⟩
  exact SSet.π₀.sound ((nerve.homEquiv (x := a) (y := b)).symm f)


private theorem hammockComponents :
    ¬ UniqueEndComponent (hammockLocalization bitTwo.{u}) := by
  intro h
  have hh := h star.{u}
  change Subsingleton ((hammockHom (equivalenceCells bitTwo) star.{u} star.{u}).π₀) at hh
  let p (b : Bool) := SSet.π₀.mk
    (singleArrow (W := equivalenceCells bitTwo) (bitArrow (x := star.{u}) (y := star.{u}) b))
  have hrow := congrArg (componentRow (W := equivalenceCells bitTwo) star.{u} star.{u})
    (hh.elim (p false) (p true))
  simp only [p, componentRow_single] at hrow
  exact Bool.noConfusion (congrArg arrowBit hrow)

end

end OMA.Mo161909

open OMA.Mo161909

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161909.main) := by
  intro h
  exact hammockComponents ((uniqueEndComponent_invariant (h bitTwo)).mpr
    (fun x => coreComponents x x))
