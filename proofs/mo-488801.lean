import OMAStatements.S_mo_488801

/- Crux. For every commutative ring R, every first-quadrant bicomplex D of
R-modules with commuting cochain differentials, and every i j : ℕ, form the
total complex with the vertical differential in column i multiplied by
(-1)^i. For the short exact sequence of total column strips [i+1,i+2),
[i,i+2), [i,i+1), the connecting map in degrees i+j and i+j+1 identifies
with H^j(D.X i) → H^j(D.X (i+1)) induced by the horizontal differential,
using the cycle and boundary identifications for the signed columns.
-/

open scoped ZeroObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject
open OMA.S_mo_488801

namespace OMA

noncomputable section

section

private abbrev K (p : ℕ) := ModuleCat (ZMod p)
private abbrev C (p : ℕ) := CochainComplex (K p) ℕ
private abbrev B (p : ℕ) := CochainComplex (C p) ℕ

variable {p n m : ℕ}

private abbrev G := Gamma p n m
private abbrev Q (s : ℕ) := levelQuotient p n m s

private abbrev vert (s : ℕ) : C p :=
  groupCohomology.inhomogeneousCochains (finiteFunctions (p := p) (n := n) (m := m) s)

private abbrev transV {s : ℕ} (q : Q (p := p) (n := n) (m := m) s) :
    vert (p := p) (n := n) (m := m) s ⟶ vert (p := p) (n := n) (m := m) s :=
  (groupCohomology.cochainsFunctor (ZMod p) (G (p := p) (n := n) (m := m))).map
    (translate q)

private lemma translate_one (s : ℕ) :
    translate (p := p) (n := n) (m := m) (s := s) 1 = 𝟙 _ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  ext f x
  simp

private lemma translate_mul {s : ℕ} (a b : Q (p := p) (n := n) (m := m) s) :
    translate (a * b) = translate b ≫ translate a := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  ext f x
  exact congrArg f (mul_assoc x a b).symm

private def vertRep (s j : ℕ) : Rep (ZMod p) (Q (p := p) (n := n) (m := m) s) :=
  Rep.of (X := (vert (p := p) (n := n) (m := m) s).X j) {
    toFun := fun q => ((transV q).f j).hom
    map_one' := by
      change (((groupCohomology.cochainsFunctor (ZMod p) (Gamma p n m)).map
        (translate (s := s) 1)).f j).hom = 1
      rw [translate_one, CategoryTheory.Functor.map_id]
      rfl
    map_mul' := by
      intro a b
      let F := groupCohomology.cochainsFunctor (ZMod p) (Gamma p n m)
      change ((F.map (translate (a * b))).f j).hom =
        ((F.map (translate a)).f j).hom * ((F.map (translate b)).f j).hom
      rw [translate_mul, Functor.map_comp]
      rfl }

private def vertDiff (s i j : ℕ) :
    vertRep (p := p) (n := n) (m := m) s i ⟶ vertRep s j :=
  Rep.ofHom {
    toLinearMap := ((vert (p := p) (n := n) (m := m) s).d i j).hom
    isIntertwining' := by
      intro g
      have h := congrArg ModuleCat.Hom.hom ((transV g).comm i j)
      exact h }

private def vertComplex (s : ℕ) :
    CochainComplex (Rep (ZMod p) (Q (p := p) (n := n) (m := m) s)) ℕ where
  X := vertRep s
  d := vertDiff s
  shape i j hij := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    exact congrArg ModuleCat.Hom.hom ((vert (p := p) (n := n) (m := m) s).shape i j hij)
  d_comp_d' i j l _ _ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    exact congrArg ModuleCat.Hom.hom ((vert (p := p) (n := n) (m := m) s).d_comp_d i j l)

private def double (s : ℕ) : B p :=
  let F := groupCohomology.cochainsFunctor (ZMod p) (Q (p := p) (n := n) (m := m) s)
  HomologicalComplex₂.flip ((F.mapHomologicalComplex (.up ℕ)).obj (vertComplex s))

private abbrev pullV (s : ℕ) :
    vert (p := p) (n := n) (m := m) s ⟶ vert (p := p) (n := n) (m := m) (s + 1) :=
  (groupCohomology.cochainsFunctor (ZMod p) (Gamma p n m)).map (pullFunctions s)

private lemma translate_pull {s : ℕ} (q : Q (p := p) (n := n) (m := m) (s + 1)) :
    translate (reduce p n m s q) ≫ pullFunctions s = pullFunctions s ≫ translate q := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  ext f x
  exact congrArg f (map_mul (reduce p n m s) x q).symm

private def pullVertRep (s j : ℕ) :
    Rep.res (reduce p n m s) (vertRep (p := p) (n := n) (m := m) s j) ⟶
      vertRep (s + 1) j :=
  Rep.ofHom {
    toLinearMap := ((pullV (p := p) (n := n) (m := m) s).f j).hom
    isIntertwining' := by
      intro q
      let F := groupCohomology.cochainsFunctor (ZMod p) (Gamma p n m)
      have h := congrArg F.map (translate_pull q)
      rw [Functor.map_comp, Functor.map_comp] at h
      exact congrArg (fun f => (f.f j).hom) h }

private def doubleMap (s : ℕ) :
    double (p := p) (n := n) (m := m) s ⟶ double (p := p) (n := n) (m := m) (s + 1) :=
  HomologicalComplex₂.homMk
    (fun ij => (groupCohomology.cochainsMap (reduce p n m s) (pullVertRep s ij.2)).f ij.1)
    (fun i i' j _ => (groupCohomology.cochainsMap (reduce p n m s) (pullVertRep s j)).comm i i')
    (by
      intro i j j' _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      funext x
      have h := (pullV (p := p) (n := n) (m := m) s).comm j j'
      exact congrArg (fun z => z (f (reduce p n m s ∘ x))) h)

private abbrev rowValues (p n m j : ℕ) := (Fin j → Gamma p n m) → ZMod p

private abbrev bottomRep (s j : ℕ) :=
  Rep.trivial (ZMod p) (⊥ : Subgroup (Q (p := p) (n := n) (m := m) s)) (rowValues p n m j)

private def rowCoindIso (s j : ℕ) : vertRep (p := p) (n := n) (m := m) s j ≅
    Rep.coind (⊥ : Subgroup (Q (p := p) (n := n) (m := m) s)).subtype
      (bottomRep (p := p) (n := n) (m := m) s j) where
  hom := Rep.ofHom {
    toLinearMap := {
      toFun := fun f => ⟨fun q x => f x q, by
        intro g q
        have hg : g.val = 1 := g.property
        simp [hg]⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    isIntertwining' := by intro q; ext f x y; rfl }
  inv := Rep.ofHom {
    toLinearMap := {
      toFun := fun f x q => f.val q x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    isIntertwining' := by intro q; ext f x y; rfl }
  hom_inv_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    ext f x y
    rfl
  inv_hom_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    ext f x y
    rfl

private theorem rowCohomology_succ (s j i : ℕ) :
    IsZero (groupCohomology (vertRep (p := p) (n := n) (m := m) s j) (i + 1)) := by
  let S := (⊥ : Subgroup (Q (p := p) (n := n) (m := m) s))
  let M := bottomRep (p := p) (n := n) (m := m) s j
  letI : Subsingleton S := ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  exact (isZero_groupCohomology_succ_of_subsingleton M i).of_iso
    (((groupCohomology.functor (ZMod p) _ (i + 1)).mapIso
      (rowCoindIso (p := p) (n := n) (m := m) s j)) ≪≫ groupCohomology.coindIso M (i + 1))

end

section


private def piModule (R : Type*) [CommRing R] (I : Type*) : ModuleCat R ⥤ ModuleCat R where
  obj M := ModuleCat.of R (I → M)
  map f := ModuleCat.ofHom (f.hom.compLeft I)
  map_id M := by ext; rfl
  map_comp f g := by ext; rfl

private instance piModule_additive (R : Type*) [CommRing R] (I : Type*) :
    (piModule R I).Additive where
  map_add := by intros; ext; rfl

private instance piModule_homology (R : Type*) [CommRing R] (I : Type*) :
    (piModule R I).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (fun S hS => by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (S.f.hom.compLeft I) = LinearMap.ker (S.g.hom.compLeft I)
    rw [LinearMap.range_compLeft, LinearMap.ker_compLeft, hS.moduleCat_range_eq_ker])

private def piEval (R : Type*) [CommRing R] {I : Type*} (x : I) : piModule R I ⟶ 𝟭 _ where
  app M := ModuleCat.ofHom (LinearMap.proj x)
  naturality _ _ _ := by ext; rfl

private abbrev colHomology {A : Type*} [Category A] [Abelian A] (j : ℕ) :
    CochainComplex (CochainComplex A ℕ) ℕ ⥤ CochainComplex A ℕ :=
  (HomologicalComplex.homologyFunctor A (.up ℕ) j).mapHomologicalComplex (.up ℕ)

variable {p n m : ℕ}

private abbrev levelH (s j : ℕ) : C p :=
  groupCohomology.inhomogeneousCochains (levelCoefficients (p := p) (n := n) (m := m) s j)

private abbrev coeffH (s j : ℕ) : K p := (vert (p := p) (n := n) (m := m) s).homology j

private abbrev colK (s i : ℕ) : C p := (double (p := p) (n := n) (m := m) s).X i

private abbrev colPi (s i : ℕ) := piModule (ZMod p) (Fin i → Q (p := p) (n := n) (m := m) s)

private def colEval (s i : ℕ) (x : Fin i → Q (p := p) (n := n) (m := m) s) :
    colK (p := p) (n := n) (m := m) s i ⟶ vert (p := p) (n := n) (m := m) s :=
  (NatTrans.mapHomologicalComplex (piEval (ZMod p) x) (.up ℕ)).app (vert s)

private def colHIso (s i j : ℕ) :
    (colK (p := p) (n := n) (m := m) s i).homology j ≅ (levelH (p := p) (n := n) (m := m) s j).X i :=
  ((vert (p := p) (n := n) (m := m) s).sc j).mapHomologyIso (colPi (p := p) (n := n) (m := m) s i)

private lemma evalHomologyMap {A : Type*} [Category A] [Abelian A]
    (S : ShortComplex A) (T : A ⥤ A) [T.PreservesZeroMorphisms]
    [T.PreservesHomology] (η : T ⟶ 𝟭 A) :
    (S.mapHomologyIso T).hom ≫ η.app S.homology = ShortComplex.homologyMap (S.mapNatTrans η) := by
  let I : A ⥤ A := 𝟭 A
  let h := S.leftHomologyData
  let k := h.map I
  have hc : k.cyclesIso.hom = h.cyclesIso.hom := by
    apply (cancel_mono h.i).1
    exact k.cyclesIso_hom_comp_i.trans h.cyclesIso_hom_comp_i.symm
  have eh : k.homologyIso.hom = h.homologyIso.hom := by
    apply (cancel_epi S.homologyπ).1
    exact k.homologyπ_comp_homologyIso_hom.trans
      ((congrArg (fun f => f ≫ h.π) hc).trans h.homologyπ_comp_homologyIso_hom.symm)
  have eI : (S.mapHomologyIso I).hom = 𝟙 S.homology := by
    rw [h.mapHomologyIso_eq (F := I)]
    change k.homologyIso.hom ≫ h.homologyIso.inv = 𝟙 S.homology
    exact (congrArg (fun f => f ≫ h.homologyIso.inv) eh).trans h.homologyIso.hom_inv_id
  have ei : (S.mapHomologyIso I).inv = 𝟙 S.homology := by
    have eq := (S.mapHomologyIso I).hom_inv_id
    erw [eI, Category.id_comp] at eq
    exact eq
  have e := ShortComplex.homologyMap_mapNatTrans S η
  erw [ei, Category.comp_id] at e
  exact e.symm

private lemma colHIso_eval (s i j : ℕ) (x : Fin i → Q (p := p) (n := n) (m := m) s) :
    (colHIso (p := p) (n := n) (m := m) s i j).hom ≫ (piEval (ZMod p) x).app (coeffH s j) =
    HomologicalComplex.homologyMap (colEval s i x) j :=
  evalHomologyMap ((vert (p := p) (n := n) (m := m) s).sc j) (colPi s i) (piEval (ZMod p) x)

private abbrev colEvalD (s i : ℕ) (x : Fin (i+1) → Q (p := p) (n := n) (m := m) s) :
    colK (p := p) (n := n) (m := m) s i ⟶ vert (p := p) (n := n) (m := m) s :=
  (double (p := p) (n := n) (m := m) s).d i (i+1) ≫ colEval s (i+1) x

private lemma colEvalD_eq (s i : ℕ) (x : Fin (i+1) → Q (p := p) (n := n) (m := m) s) :
    colEvalD s i x = (colEval s i (fun k => x k.succ) ≫ transV (x 0)) +
      ∑ k : Fin (i+1), ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
        colEval s i (Fin.contractNth k (· * ·) x) := by
  ext j : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change (groupCohomology.inhomogeneousCochains (vertRep s j)).d i (i+1) f x = _
  rw [groupCohomology.inhomogeneousCochains.d_def]
  erw [inhomogeneousCochains.d_hom_apply]
  let evalJ := HomologicalComplex.Hom.fAddMonoidHom
    (C₁ := colK (p := p) (n := n) (m := m) s i)
    (C₂ := vert (p := p) (n := n) (m := m) s) j
  change _ = (evalJ (_ + _)) f
  rw [map_add, map_sum]
  simp only [evalJ, HomologicalComplex.Hom.fAddMonoidHom_apply, ModuleCat.hom_add,
    ModuleCat.hom_sum, LinearMap.add_apply, LinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change _ = ModuleCat.Hom.hom ((((-1 : ℤ) ^ ((k : ℕ)+1)) •
    colEval s i (Fin.contractNth k (· * ·) x)).f j) f
  erw [HomologicalComplex.zsmul_f_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul (ZMod p)]
  simp
  rfl

end

section

variable {p n m : ℕ}

private lemma pi_hom_ext {R : Type*} [CommRing R] {I : Type*} {M N : ModuleCat R}
    {f g : M ⟶ (piModule R I).obj N}
    (h : ∀ x, f ≫ (piEval R x).app N = g ≫ (piEval R x).app N) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  funext x
  exact congrArg (fun a : M ⟶ N => a v) (h x)

private lemma levelHD_eval (s i j : ℕ) (x : Fin (i+1) → Q (p := p) (n := n) (m := m) s) :
    (levelH s j).d i (i+1) ≫ (piEval (ZMod p) x).app (coeffH s j) =
      (piEval (ZMod p) (fun k => x k.succ)).app (coeffH s j) ≫
        HomologicalComplex.homologyMap (transV (x 0)) j +
      ∑ k : Fin (i+1), ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
        (piEval (ZMod p) (Fin.contractNth k (· * ·) x)).app (coeffH s j) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change (levelH s j).d i (i+1) f x = _
  rw [groupCohomology.inhomogeneousCochains.d_def]
  erw [inhomogeneousCochains.d_hom_apply]
  erw [ModuleCat.hom_add, LinearMap.add_apply]
  congr 1
  erw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  erw [ModuleCat.hom_zsmul, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul (ZMod p)]
  simp
  rfl

private def levelComplexIso (s j : ℕ) :
    (colHomology (A := K p) j).obj (double (p := p) (n := n) (m := m) s) ≅
      levelH (p := p) (n := n) (m := m) s j :=
  HomologicalComplex.Hom.isoOfComponents (fun i => colHIso s i j) (by
    intro i k h
    change i + 1 = k at h
    subst k
    apply pi_hom_ext
    intro x
    symm
    simp only [Category.assoc]
    change HomologicalComplex.homologyMap ((double s).d i (i+1)) j ≫
        (colHIso s (i+1) j).hom ≫ (piEval (ZMod p) x).app (coeffH s j) =
      (colHIso s i j).hom ≫ (levelH s j).d i (i+1) ≫ (piEval (ZMod p) x).app (coeffH s j)
    erw [colHIso_eval, ← HomologicalComplex.homologyMap_comp]
    change HomologicalComplex.homologyMap (colEvalD s i x) j = _
    erw [colEvalD_eq s i x, levelHD_eval s i j x]
    let H := HomologicalComplex.homologyFunctor (K p) (.up ℕ) j
    change H.map (_ + _) = _
    rw [Functor.map_add, Functor.map_sum]
    erw [Preadditive.comp_add, Preadditive.comp_sum]
    congr 1
    · rw [Functor.map_comp]
      let y : Fin i → Q (p := p) (n := n) (m := m) s := fun k => x k.succ
      let v := HomologicalComplex.homologyMap (transV (x 0)) j
      exact (congrArg (fun f => f ≫ v) (colHIso_eval s i j y).symm).trans
        (Category.assoc _ _ _)
    · apply Finset.sum_congr rfl
      intro k _
      let z : ℤ := (-1) ^ ((k : ℕ) + 1)
      let y := Fin.contractNth k (· * ·) x
      change H.map (z • colEval s i y) =
        (colHIso s i j).hom ≫ (z • (piEval (ZMod p) y).app (coeffH s j))
      let v := (piEval (ZMod p) y).app (coeffH (p := p) (n := n) (m := m) s j)
      let u := (colHIso (p := p) (n := n) (m := m) s i j).hom
      have e : u ≫ v = H.map (colEval s i y) := colHIso_eval s i j y
      exact (H.map_zsmul (r := z) (f := colEval s i y)).trans
        ((congrArg (fun f => z • f) e.symm).trans (Preadditive.comp_zsmul u v z).symm))

private abbrev levelStep (s j : ℕ) :
    levelH (p := p) (n := n) (m := m) s j ⟶ levelH (p := p) (n := n) (m := m) (s+1) j :=
  groupCohomology.cochainsMap (reduce p n m s) (pullCoefficients s j)

private lemma levelComplexIso_step (s j : ℕ) :
    (colHomology (A := K p) j).map (doubleMap (p := p) (n := n) (m := m) s) ≫
        (levelComplexIso (p := p) (n := n) (m := m) (s+1) j).hom =
      (levelComplexIso (p := p) (n := n) (m := m) s j).hom ≫ levelStep s j := by
  ext i : 1
  apply pi_hom_ext
  intro x
  change HomologicalComplex.homologyMap ((doubleMap s).f i) j ≫
      (colHIso (s+1) i j).hom ≫ (piEval (ZMod p) x).app (coeffH (s+1) j) =
    (colHIso s i j).hom ≫ (levelStep s j).f i ≫ (piEval (ZMod p) x).app (coeffH (s+1) j)
  have hcol : (doubleMap s).f i ≫ colEval (s+1) i x =
      colEval s i (reduce p n m s ∘ x) ≫ pullV s := by
    ext k : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl
  have hlev : (levelStep s j).f i ≫ (piEval (ZMod p) x).app (coeffH (s+1) j) =
      (piEval (ZMod p) (reduce p n m s ∘ x)).app (coeffH s j) ≫
        HomologicalComplex.homologyMap (pullV s) j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl
  rw [colHIso_eval, ← HomologicalComplex.homologyMap_comp, hcol,
    HomologicalComplex.homologyMap_comp, hlev]
  exact (congrArg (fun a => a ≫ HomologicalComplex.homologyMap (pullV s) j)
    (colHIso_eval s i j (reduce p n m s ∘ x))).symm.trans (Category.assoc _ _ _)

private abbrev doubleDiagram (p n m : ℕ) : ℕ ⥤ B p :=
  Functor.ofSequence (fun s => doubleMap (p := p) (n := n) (m := m) s)

private abbrev termDiagram (p n m j : ℕ) : ℕ ⥤ C p :=
  Functor.ofSequence (fun s => levelStep (p := p) (n := n) (m := m) s j)

private def levelDiagramIso (p n m j : ℕ) :
    doubleDiagram p n m ⋙ colHomology j ≅ termDiagram p n m j := by
  let φ := NatTrans.ofSequence (F := doubleDiagram p n m ⋙ colHomology j)
    (G := termDiagram p n m j)
    (fun s => (levelComplexIso (p := p) (n := n) (m := m) s j).hom) (fun s => by
      simp only [Functor.comp_map, doubleDiagram, termDiagram, Functor.ofSequence_map_homOfLE_succ]
      exact levelComplexIso_step s j)
  letI (s : ℕ) : IsIso (φ.app s) := by
    change IsIso (levelComplexIso (p := p) (n := n) (m := m) s j).hom
    infer_instance
  letI : IsIso φ := NatIso.isIso_of_isIso_app φ
  exact asIso φ

end

section

variable {p n m : ℕ}

private abbrev trivialGamma (p n m : ℕ) :=
  Rep.trivial (ZMod p) (Gamma p n m) (ZMod p)

private def constFunctions (s : ℕ) :
    trivialGamma p n m ⟶ finiteFunctions (p := p) (n := n) (m := m) s :=
  Rep.ofHom {
    toLinearMap := {
      toFun := fun x _ => x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    isIntertwining' := by intro g; ext x q; rfl }

private abbrev baseComplex (p n m : ℕ) : C p :=
  groupCohomology.inhomogeneousCochains (trivialGamma p n m)

private def rowInvEquiv (s j : ℕ) :
    ((baseComplex p n m).X j) ≃ₗ[ZMod p]
      ((vertRep (p := p) (n := n) (m := m) s j).ρ.invariants) where
  toFun f := ⟨fun x _ => f x, by
    intro q
    funext x y
    rfl⟩
  invFun f x := f.val x 1
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv f := rfl
  right_inv f := by
    apply Subtype.ext
    funext x y
    have he := congrFun (congrFun (f.property y) x) 1
    change f.val x (1 * y) = f.val x 1 at he
    simpa using he.symm

private abbrev augmentation (s : ℕ) :
    baseComplex p n m ⟶ (double (p := p) (n := n) (m := m) s).X 0 :=
  let F := groupCohomology.cochainsFunctor (ZMod p) (Gamma p n m)
  F.map (constFunctions s) ≫ {
    f j := (groupCohomology.cochainsIso₀ (vertRep s j)).inv
    comm' j j' _ := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      funext x
      rfl }

private abbrev zeroIncl (L : C p) : L.homology 0 ⟶ L.X 0 :=
  (CochainComplex.isoHomologyπ₀ L).inv ≫ L.iCycles 0

private lemma zeroIncl_natural {L M : C p} (f : L ⟶ M) :
    HomologicalComplex.homologyMap f 0 ≫ zeroIncl M = zeroIncl L ≫ f.f 0 := by
  change HomologicalComplex.homologyMap f 0 ≫
    ((CochainComplex.isoHomologyπ₀ M).inv ≫ M.iCycles 0) = _
  erw [← Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality,
    Category.assoc, HomologicalComplex.cyclesMap_i]
  rfl

private abbrev rowCochain (s j : ℕ) : C p :=
  groupCohomology.inhomogeneousCochains (vertRep (p := p) (n := n) (m := m) s j)

private def rowCocycleIso (s j : ℕ) :
    (baseComplex p n m).X j ≅ (rowCochain (p := p) (n := n) (m := m) s j).cycles 0 :=
  (rowInvEquiv (p := p) (n := n) (m := m) s j).toModuleIso ≪≫
    (groupCohomology.cocyclesIso₀ (vertRep s j)).symm

private def rowZeroIso (s j : ℕ) :
    (baseComplex p n m).X j ≅ (rowCochain (p := p) (n := n) (m := m) s j).homology 0 :=
  rowCocycleIso s j ≪≫ CochainComplex.isoHomologyπ₀ _

private lemma rowCocycleIso_incl (s j : ℕ) :
    (rowCocycleIso (p := p) (n := n) (m := m) s j).hom ≫
      (rowCochain (p := p) (n := n) (m := m) s j).iCycles 0 = (augmentation s).f j := by
  let V := vertRep (p := p) (n := n) (m := m) s j
  change ((rowInvEquiv s j).toModuleIso.hom ≫ (groupCohomology.cocyclesIso₀ V).inv) ≫
    groupCohomology.iCocycles V 0 = _
  rw [Category.assoc, groupCohomology.cocyclesIso₀_inv_comp_iCocycles]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  rfl

private lemma isoHomologyπ₀_zeroIncl (L : C p) :
    (CochainComplex.isoHomologyπ₀ L).hom ≫ zeroIncl L = L.iCycles 0 :=
  Iso.hom_inv_id_assoc _ _

private lemma rowZeroIso_incl (s j : ℕ) :
    (rowZeroIso (p := p) (n := n) (m := m) s j).hom ≫
      zeroIncl (rowCochain (p := p) (n := n) (m := m) s j) = (augmentation s).f j := by
  let L := rowCochain (p := p) (n := n) (m := m) s j
  change ((rowCocycleIso s j).hom ≫ (CochainComplex.isoHomologyπ₀ L).hom) ≫ zeroIncl L = _
  rw [Category.assoc, isoHomologyπ₀_zeroIncl]
  exact rowCocycleIso_incl s j

private def rowComplexIso (s : ℕ) : baseComplex p n m ≅
    (colHomology (A := K p) 0).obj (HomologicalComplex₂.flip (double (p := p) (n := n) (m := m) s)) :=
  HomologicalComplex.Hom.isoOfComponents (fun j => rowZeroIso s j) (by
    intro j k hjk
    let L := rowCochain (p := p) (n := n) (m := m) s j
    let M := rowCochain (p := p) (n := n) (m := m) s k
    let f : L ⟶ M := (HomologicalComplex₂.flip (double (p := p) (n := n) (m := m) s)).d j k
    change (rowZeroIso s j).hom ≫ HomologicalComplex.homologyMap f 0 =
      (baseComplex p n m).d j k ≫ (rowZeroIso s k).hom
    apply (cancel_mono (zeroIncl M)).1
    let a := (rowZeroIso (p := p) (n := n) (m := m) s j).hom
    let b := (rowZeroIso (p := p) (n := n) (m := m) s k).hom
    let c := (baseComplex p n m).d j k
    change (a ≫ HomologicalComplex.homologyMap f 0) ≫ zeroIncl M = (c ≫ b) ≫ zeroIncl M
    erw [Category.assoc a, zeroIncl_natural (p := p) f,
      ← Category.assoc a (zeroIncl L), Category.assoc c b]
    change (a ≫ zeroIncl L) ≫ f.f 0 = c ≫ (b ≫ zeroIncl M)
    exact (congrArg (fun g => g ≫ f.f 0) (rowZeroIso_incl s j)).trans
      (((augmentation (p := p) (n := n) (m := m) s).comm j k).trans
        (congrArg (fun g => c ≫ g) (rowZeroIso_incl s k).symm)))



private abbrev flipBi (p : ℕ) : B p ⥤ B p :=
  HomologicalComplex₂.flipFunctor (K p) (.up ℕ) (.up ℕ)

private lemma rowComplexIso_step (s : ℕ) :
    (rowComplexIso (p := p) (n := n) (m := m) s).hom ≫
      (colHomology 0).map ((flipBi p).map (doubleMap s)) =
    (rowComplexIso (p := p) (n := n) (m := m) (s+1)).hom := by
  ext j : 1
  let L := rowCochain (p := p) (n := n) (m := m) s j
  let M := rowCochain (p := p) (n := n) (m := m) (s+1) j
  let f : L ⟶ M := ((flipBi p).map (doubleMap (p := p) (n := n) (m := m) s)).f j
  change (rowZeroIso s j).hom ≫ HomologicalComplex.homologyMap f 0 =
    (rowZeroIso (s+1) j).hom
  apply (cancel_mono (zeroIncl M)).1
  erw [Category.assoc, zeroIncl_natural (p := p) f, ← Category.assoc,
    rowZeroIso_incl (p := p) (n := n) (m := m) s j,
    rowZeroIso_incl (p := p) (n := n) (m := m) (s+1) j]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private def rowDiagramIso (p n m : ℕ) :
    (Functor.const ℕ).obj (baseComplex p n m) ≅
      (doubleDiagram p n m ⋙ flipBi p) ⋙ colHomology 0 := by
  let F := (doubleDiagram p n m ⋙ flipBi p) ⋙ colHomology 0
  let φ := NatTrans.ofSequence (F := (Functor.const ℕ).obj (baseComplex p n m)) (G := F)
    (fun s => (rowComplexIso (p := p) (n := n) (m := m) s).hom) (fun s => by
      simp only [Functor.const_obj_map, Category.id_comp, F, Functor.comp_map, doubleDiagram,
        Functor.ofSequence_map_homOfLE_succ]
      exact (rowComplexIso_step (p := p) (n := n) (m := m) s).symm)
  letI (s : ℕ) : IsIso (φ.app s) := by
    change IsIso (rowComplexIso (p := p) (n := n) (m := m) s).hom
    infer_instance
  letI : IsIso φ := NatIso.isIso_of_isIso_app φ
  exact asIso φ

end

private abbrev pageShape (r : ℤ) := ComplexShape.spectralSequenceNat (r, 1 - r)

private def columnCore : SpectralSequenceDataCore ℤ pageShape 1 where
  deg ij := (ij.1 : ℤ) + ij.2
  i₀ r ij _ := -(ij.1 : ℤ) - r
  i₁ ij := -(ij.1 : ℤ) - 1
  i₂ ij := -(ij.1 : ℤ)
  i₃ r ij _ := -(ij.1 : ℤ) + r - 1
  le₀₁ := by intros; omega
  le₁₂ := by intros; omega
  le₂₃ := by intros; omega
  hc := by
    intro r ij ij' h hr
    rcases h with ⟨h₁, h₂⟩
    omega
  hc₀₂ := by
    intro r ij ij' h hr
    rcases h with ⟨h₁, h₂⟩
    omega
  hc₁₃ := by
    intro r ij ij' h hr
    rcases h with ⟨h₁, h₂⟩
    omega
  antitone_i₀ := by intros; omega
  monotone_i₃ := by intros; omega
  i₀_prev := by
    intro r r' ij ij' h hrr' hr
    rcases h with ⟨h₁, h₂⟩
    omega
  i₃_next := by
    intro r r' ij ij' h hrr' hr
    rcases h with ⟨h₁, h₂⟩
    omega

private instance : columnCore.HasFirstPageComputation where
  hi₀₁ _ := rfl
  hi₂₃ ij := by change -(ij.1 : ℤ) = -(ij.1 : ℤ) + 1 - 1; omega

private theorem columnCore_hasSpectralSequence {A : Type*} [Category A] [Abelian A]
    (X : Abelian.SpectralObject A ℤ)
    (zeroHigh : ∀ (a b d : ℤ) (h : a ≤ b), d < -b →
      IsZero ((X.H d).obj (mk₁ (homOfLE h))))
    (zeroNonneg : ∀ (a b d : ℤ) (h : a ≤ b), 0 ≤ a →
      IsZero ((X.H d).obj (mk₁ (homOfLE h)))) :
    X.HasSpectralSequence columnCore := by
  constructor
  · intro r r' ij hpq d hd hrr' hr
    apply zeroHigh
    have h : (ij.2 : ℤ) + 1 < r := by
      by_contra! h
      apply hpq (((ij.1 : ℤ) + r).toNat, ((ij.2 : ℤ) + (1 - r)).toNat)
      change (ij.1 : ℤ) + r = _ ∧ (ij.2 : ℤ) + (1 - r) = _
      constructor <;> omega
    change d = (ij.1 : ℤ) + ij.2 + 1 at hd
    change d < - (-(ij.1 : ℤ) - r)
    omega
  · intro r r' ij hpq d hd hrr' hr
    apply zeroNonneg
    have h : (ij.1 : ℤ) < r := by
      by_contra! h
      apply hpq (((ij.1 : ℤ) - r).toNat, ((ij.2 : ℤ) + r - 1).toNat)
      change (_ : ℤ) + r = ij.1 ∧ (_ : ℤ) + (1 - r) = ij.2
      constructor <;> omega
    change 0 ≤ -(ij.1 : ℤ) + r - 1
    omega

private def skipFirstPage {A : Type*} [Category A] [Abelian A]
    (E : CohomologicalSpectralSequenceNat A 1) : E₂CohomologicalSpectralSequenceNat A where
  page r hr := E.page r (by omega)
  iso r r' ij hrr' hr := E.iso r r' ij hrr' (by omega)

section


variable {A : Type*} [Category A] [Abelian A] [HasColimitsOfShape ℕ A]
  [HasExactColimitsOfShape ℕ A]

private abbrev Co := CochainComplex A ℕ
private abbrev coEval (i : ℕ) : Co (A := A) ⥤ A := HomologicalComplex.eval A (.up ℕ) i

private def seqD (D : ℕ ⥤ Co (A := A)) (i j : ℕ) : D ⋙ coEval i ⟶ D ⋙ coEval j where
  app s := (D.obj s).d i j
  naturality s t f := (D.map f).comm i j

private def seqSC (D : ℕ ⥤ Co (A := A)) (j : ℕ) : ShortComplex (ℕ ⥤ A) :=
  let c := ComplexShape.up ℕ
  ShortComplex.mk (seqD D (c.prev j) j) (seqD D j (c.next j)) (by
    ext s
    exact (D.obj s).d_comp_d _ _ _)

private def seqH (D : ℕ ⥤ Co (A := A)) (j : ℕ) :
    (seqSC D j).homology ≅ D ⋙ HomologicalComplex.homologyFunctor A (.up ℕ) j :=
  NatIso.ofComponents (fun s => ((seqSC D j).mapHomologyIso ((evaluation ℕ A).obj s)).symm)
    (by
      intro s t f
      let S := seqSC D j
      let η := (evaluation ℕ A).map f
      change η.app S.homology ≫ (S.mapHomologyIso ((evaluation ℕ A).obj t)).inv =
        (S.mapHomologyIso ((evaluation ℕ A).obj s)).inv ≫ HomologicalComplex.homologyMap (D.map f) j
      rw [NatTrans.app_homology η S]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl)

private lemma colimitSeqD (D : ℕ ⥤ Co (A := A)) (i j : ℕ) :
    (preservesColimitIso (coEval i) D).inv ≫ (colimit D).d i j =
      colim.map (seqD D i j) ≫ (preservesColimitIso (coEval j) D).inv := by
  apply colimit.hom_ext
  intro s
  erw [ι_preservesColimitIso_inv_assoc, colimit.ι_map_assoc, ι_preservesColimitIso_inv]
  exact (colimit.ι D s).comm i j

private def colimSC (D : ℕ ⥤ Co (A := A)) (j : ℕ) :
    (seqSC D j).map colim ≅ (colimit D).sc j :=
  ShortComplex.isoMk (preservesColimitIso (coEval ((ComplexShape.up ℕ).prev j)) D).symm
    (preservesColimitIso (coEval j) D).symm
    (preservesColimitIso (coEval ((ComplexShape.up ℕ).next j)) D).symm
    (colimitSeqD D _ _) (colimitSeqD D _ _)

private def homologyColimitIso (D : ℕ ⥤ Co (A := A)) (j : ℕ) :
    (colimit D).homology j ≅ colimit (D ⋙ HomologicalComplex.homologyFunctor A (.up ℕ) j) :=
  (ShortComplex.homologyFunctor A).mapIso (colimSC D j).symm ≪≫
    (seqSC D j).mapHomologyIso colim ≪≫ colim.mapIso (seqH D j)

private def evalToColim (s : ℕ) : (evaluation ℕ A).obj s ⟶ colim where
  app F := colimit.ι F s
  naturality F G f := (colimit.ι_map f s).symm

private lemma homologyColimitIso_ι (D : ℕ ⥤ Co (A := A)) (s j : ℕ) :
    colimit.ι _ s ≫ (homologyColimitIso D j).inv =
      HomologicalComplex.homologyMap (colimit.ι D s) j := by
  have h := NatTrans.app_homology (evalToColim (A := A) s) (seqSC D j)
  change colimit.ι _ s = _ at h
  change colimit.ι _ s ≫
      ((colim.map (seqH D j).inv ≫ ((seqSC D j).mapHomologyIso colim).inv) ≫
        ShortComplex.homologyMap (colimSC D j).hom) =
      HomologicalComplex.homologyMap (colimit.ι D s) j
  erw [Category.assoc, colimit.ι_map_assoc]
  change ((seqSC D j).mapHomologyIso ((evaluation ℕ A).obj s)).hom ≫
    colimit.ι _ s ≫ ((seqSC D j).mapHomologyIso colim).inv ≫
    ShortComplex.homologyMap (colimSC D j).hom = _
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [← ShortComplex.homologyMap_comp]
  congr 1
  ext
  · exact ι_preservesColimitIso_inv (coEval ((ComplexShape.up ℕ).prev j)) D s
  · exact ι_preservesColimitIso_inv (coEval j) D s
  · exact ι_preservesColimitIso_inv (coEval ((ComplexShape.up ℕ).next j)) D s

private abbrev Co₂ := CochainComplex (Co (A := A)) ℕ

private abbrev columnH (j : ℕ) : Co₂ (A := A) ⥤ Co (A := A) :=
  (HomologicalComplex.homologyFunctor A (.up ℕ) j).mapHomologicalComplex (.up ℕ)

private def columnColimitMap (D : ℕ ⥤ Co₂ (A := A)) (j : ℕ) :
    colimit (D ⋙ columnH j) ⟶ (columnH j).obj (colimit D) :=
  colimit.desc _ ((columnH j).mapCocone (colimit.cocone D))

private def columnColimitComponent (D : ℕ ⥤ Co₂ (A := A)) (i j : ℕ) :
    (colimit (D ⋙ columnH j)).X i ≅ ((columnH j).obj (colimit D)).X i := by
  let ev := HomologicalComplex.eval (Co (A := A)) (.up ℕ) i
  let ev' := HomologicalComplex.eval A (.up ℕ) i
  let H := HomologicalComplex.homologyFunctor A (.up ℕ) j
  exact preservesColimitIso ev' (D ⋙ columnH j) ≪≫
    (homologyColimitIso (D ⋙ ev) j).symm ≪≫
    H.mapIso (preservesColimitIso ev D).symm

private lemma columnColimitComponent_hom (D : ℕ ⥤ Co₂ (A := A)) (i j : ℕ) :
    (columnColimitComponent D i j).hom = (columnColimitMap D j).f i := by
  let ev := HomologicalComplex.eval (Co (A := A)) (.up ℕ) i
  let ev' := HomologicalComplex.eval A (.up ℕ) i
  let H := HomologicalComplex.homologyFunctor A (.up ℕ) j
  have h (s : ℕ) :
      (colimit.ι (D ⋙ columnH j) s).f i ≫ (columnColimitComponent D i j).hom =
      (colimit.ι (D ⋙ columnH j) s).f i ≫ (columnColimitMap D j).f i := by
    change ev'.map (colimit.ι (D ⋙ columnH j) s) ≫
      (preservesColimitIso ev' (D ⋙ columnH j)).hom ≫
      (homologyColimitIso (D ⋙ ev) j).inv ≫
      H.map (preservesColimitIso ev D).inv = _
    rw [ι_preservesColimitIso_hom_assoc]
    change colimit.ι ((D ⋙ ev) ⋙ H) s ≫ (homologyColimitIso (D ⋙ ev) j).inv ≫
      H.map (preservesColimitIso ev D).inv = _
    erw [← Category.assoc, homologyColimitIso_ι]
    change H.map (colimit.ι (D ⋙ ev) s) ≫ H.map (preservesColimitIso ev D).inv =
      ((colimit.ι (D ⋙ columnH j) s) ≫ columnColimitMap D j).f i
    erw [← Functor.map_comp, ι_preservesColimitIso_inv]
    unfold columnColimitMap
    rw [colimit.ι_desc]
    rfl
  apply (cancel_epi (preservesColimitIso ev' (D ⋙ columnH j)).inv).1
  apply colimit.hom_ext
  intro s
  erw [ι_preservesColimitIso_inv_assoc, ι_preservesColimitIso_inv_assoc]
  exact h s

private def columnColimitIso (D : ℕ ⥤ Co₂ (A := A)) (j : ℕ) :
    colimit (D ⋙ columnH j) ≅ (columnH j).obj (colimit D) := by
  letI (i : ℕ) : IsIso ((columnColimitMap D j).f i) := by
    rw [← columnColimitComponent_hom]
    infer_instance
  letI := HomologicalComplex.Hom.isIso_of_components (columnColimitMap D j)
  exact asIso (columnColimitMap D j)


end

section


variable {A : Type*} [Category A] [Abelian A]

private abbrev Bi := CochainComplex (CochainComplex A ℕ) ℕ

private def winObj (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P] (i : ℕ) :
    CochainComplex A ℕ := if P i then D.X i else 0

private def winIso (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P] {i : ℕ}
    (h : P i) : winObj D P i ≅ D.X i := eqToIso (if_pos h)

private def winD (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P] (i : ℕ) :
    winObj D P i ⟶ winObj D P (i + 1) :=
  if hi : P i then
    if hj : P (i + 1) then (winIso D P hi).hom ≫ D.d i (i + 1) ≫ (winIso D P hj).inv
    else 0
  else 0

private abbrev window (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P] : Bi (A := A) :=
  CochainComplex.of (winObj D P) (winD D P) (by
    intro i
    by_cases h₀ : P i <;> by_cases h₁ : P (i + 1) <;>
      by_cases h₂ : P (i + 1 + 1) <;> simp [winD, h₀, h₁, h₂])

private def winMapObj (D : Bi (A := A)) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (i : ℕ) : winObj D P i ⟶ winObj D Q i :=
  if hp : P i then
    if hq : Q i then (winIso D P hp).hom ≫ (winIso D Q hq).inv else 0
  else 0

private def winMap (D : Bi (A := A)) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → Q (i + 1) → (P (i + 1) ↔ Q i)) : window D P ⟶ window D Q where
  f := winMapObj D P Q
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    simp only [window, CochainComplex.of_d]
    by_cases hp : P i <;> by_cases hq : Q (i + 1)
    · by_cases hpp : P (i + 1)
      · simp [winMapObj, winD, hp, hq, hpp, (h i hp hq).1 hpp]
      · simp [winMapObj, winD, hp, hq, hpp, mt (h i hp hq).2 hpp]
    · simp [winMapObj, winD, hp, hq]
    · simp [winMapObj, winD, hp, hq]
    · simp [winMapObj, winD, hp, hq]

private lemma winMap_id (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P] :
    winMap D P P (fun _ hi hj => iff_of_true hj hi) = 𝟙 _ := by
  ext i : 1
  by_cases h : P i
  · change winMapObj D P P i = 𝟙 (winObj D P i)
    simp [winMapObj, h]
  · apply IsZero.eq_of_src
    change IsZero (winObj D P i)
    simpa [winObj, h] using (isZero_zero (CochainComplex A ℕ))

private lemma winMap_comp (D : Bi (A := A)) (P Q R : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h₁ : ∀ i, P i → Q (i + 1) → (P (i + 1) ↔ Q i))
    (h₂ : ∀ i, Q i → R (i + 1) → (Q (i + 1) ↔ R i))
    (h₃ : ∀ i, P i → R (i + 1) → (P (i + 1) ↔ R i))
    (h : ∀ i, P i → R i → Q i) :
    winMap D P Q h₁ ≫ winMap D Q R h₂ = winMap D P R h₃ := by
  ext i : 1
  change winMapObj D P Q i ≫ winMapObj D Q R i = winMapObj D P R i
  by_cases hp : P i <;> by_cases hr : R i
  · simp [winMapObj, hp, hr, h i hp hr]
  · simp [winMapObj, hr]
  · simp [winMapObj, hp]
  · simp [winMapObj, hp]

private abbrev tail (a : ℤ) (i : ℕ) : Prop := -a ≤ (i : ℤ)

private def tailFunctor (D : Bi (A := A)) : ℤ ⥤ Bi (A := A) where
  obj a := window D (tail a)
  map {a b} f := winMap D (tail a) (tail b) (by
    have h := leOfHom f
    intro i hi _
    constructor <;> intro _ <;> change -a ≤ (i : ℤ) at hi <;>
      change -_ ≤ (_ : ℤ) <;> omega)
  map_id a := winMap_id D (tail a)
  map_comp {a b c} f g := (winMap_comp D (tail a) (tail b) (tail c) _ _ _
    (fun _ hi _ => by have h := leOfHom f; dsimp [tail] at hi ⊢; omega)).symm

local instance : ComplexShape.TensorSigns (.up ℕ) where
  ε' := MonoidHom.mk' (fun (i : ℕ) => (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p + 1 = q) := by change p + r + 1 = q + r; omega
  add_rel p q r (hpq : p + 1 = q) := by change r + p + 1 = r + q; omega
  ε'_succ := by
    rintro p _ rfl
    change (-1 : ℤˣ) ^ (p + 1) = -((-1 : ℤˣ) ^ p)
    rw [pow_succ, mul_neg, mul_one]

variable [HasCoproducts.{0} A]

private abbrev totNat : Bi (A := A) ⥤ CochainComplex A ℕ :=
  HomologicalComplex₂.totalFunctor A (.up ℕ) (.up ℕ) (.up ℕ)

private abbrev totInt : Bi (A := A) ⥤ CochainComplex A ℤ :=
  totNat ⋙ ComplexShape.embeddingUpNat.extendFunctor A

private abbrev tower (D : Bi (A := A)) : ℤ ⥤ CochainComplex A ℤ := tailFunctor D ⋙ totInt

private abbrev strip (a b : ℤ) (i : ℕ) : Prop := -b ≤ (i : ℤ) ∧ (i : ℤ) < -a

private lemma stripMapCond {f g : ComposableArrows ℤ 1} (u : f ⟶ g) (i : ℕ)
    (hi : strip (f.obj 0) (f.obj 1) i) (hj : strip (g.obj 0) (g.obj 1) (i + 1)) :
    strip (f.obj 0) (f.obj 1) (i + 1) ↔ strip (g.obj 0) (g.obj 1) i := by
  have h₀ := leOfHom (u.app 0)
  have h₁ := leOfHom (u.app 1)
  dsimp [strip] at hi hj ⊢
  push_cast
  omega

private def stripFunctor (D : Bi (A := A)) : ComposableArrows ℤ 1 ⥤ Bi (A := A) where
  obj f := window D (strip (f.obj 0) (f.obj 1))
  map {f g} u := winMap D (strip (f.obj 0) (f.obj 1)) (strip (g.obj 0) (g.obj 1)) (stripMapCond u)
  map_id f := winMap_id D _
  map_comp {f g h} u v := (winMap_comp D _ _ _ _ _ _ (fun i hi hj => by
    have h₀ := leOfHom (v.app 0)
    have h₁ := leOfHom (u.app 1)
    dsimp [strip] at hi hj ⊢
    omega)).symm

private def totWinMap (D : Bi (A := A)) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (d : ℕ) :
    ((totNat.obj (window D P)).X d) ⟶ ((totNat.obj (window D Q)).X d) :=
  HomologicalComplex₂.totalDesc (window D P) fun i j hij =>
    (winMapObj D P Q i).f j ≫ HomologicalComplex₂.ιTotal (window D Q) (.up ℕ) i j d hij

private lemma totWinMap_f (D : Bi (A := A)) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (d : ℕ) (h) :
    (totNat.map (winMap D P Q h)).f d = totWinMap D P Q d := by
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  rw [show totNat.map (winMap D P Q h) = HomologicalComplex₂.total.map (winMap D P Q h) (.up ℕ)
    from rfl]
  erw [HomologicalComplex₂.ιTotal_map] <;> rfl

private lemma totWinMap_comp (D : Bi (A := A)) (P Q R : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] (d : ℕ) :
    ∀ i j (hij : ComplexShape.π (.up ℕ) (.up ℕ) (.up ℕ) (i, j) = d),
      HomologicalComplex₂.ιTotal (window D P) (.up ℕ) i j d hij ≫
        totWinMap D P Q d ≫ totWinMap D Q R d =
      (winMapObj D P Q i ≫ winMapObj D Q R i).f j ≫
        HomologicalComplex₂.ιTotal (window D R) (.up ℕ) i j d hij := by
  intro i j hij
  erw [← Category.assoc]
  dsimp only [totWinMap]
  erw [HomologicalComplex₂.ι_totalDesc, Category.assoc, HomologicalComplex₂.ι_totalDesc,
    HomologicalComplex.comp_f, Category.assoc]
  rfl

private lemma totWinMap_zero_comp (D : Bi (A := A)) (P Q R : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] (d : ℕ)
    (disjoint : ∀ i, ¬ (P i ∧ R i)) :
    totWinMap D P Q d ≫ totWinMap D Q R d = 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro i j h
  erw [totWinMap_comp D P Q R d i j h]
  have he : ¬ P i ∨ ¬ R i := not_and_or.mp (disjoint i)
  rcases he with hp | hr
  · simp [winMapObj, hp]
    exact comp_zero.symm
  · simp [winMapObj, hr]
    exact comp_zero.symm

private lemma windowSplit (D : Bi (A := A)) (P Q R : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] (d : ℕ)
    (split : ∀ i, Q i ↔ (P i ∨ R i)) (disjoint : ∀ i, ¬ (P i ∧ R i))
    (w : totWinMap D P Q d ≫ totWinMap D Q R d = 0) :
    (ShortComplex.mk _ _ w).ShortExact := by
  refine ShortComplex.Splitting.shortExact {
    r := totWinMap D Q P d
    s := totWinMap D R Q d
    f_r := ?_
    s_g := ?_
    id := ?_ }
  · change totWinMap D P Q d ≫ totWinMap D Q P d = 𝟙 ((totNat.obj (window D P)).X d)
    apply HomologicalComplex₂.total.hom_ext
    intro i j h
    erw [totWinMap_comp D P Q P d i j h]
    erw [Category.comp_id]
    by_cases hp : P i
    · have hq := (split i).2 (Or.inl hp)
      simp [winMapObj, hp, hq] <;> rfl
    · apply IsZero.eq_of_src
      change IsZero ((winObj D P i).X j)
      simp only [winObj, if_neg hp]
      exact (HomologicalComplex.eval A (.up ℕ) j).map_isZero (isZero_zero _)
  · change totWinMap D R Q d ≫ totWinMap D Q R d = 𝟙 ((totNat.obj (window D R)).X d)
    apply HomologicalComplex₂.total.hom_ext
    intro i j h
    erw [totWinMap_comp D R Q R d i j h]
    erw [Category.comp_id]
    by_cases hr : R i
    · have hq := (split i).2 (Or.inr hr)
      simp [winMapObj, hr, hq] <;> rfl
    · apply IsZero.eq_of_src
      change IsZero ((winObj D R i).X j)
      simp only [winObj, if_neg hr]
      exact (HomologicalComplex.eval A (.up ℕ) j).map_isZero (isZero_zero _)
  · change totWinMap D Q P d ≫ totWinMap D P Q d +
      totWinMap D Q R d ≫ totWinMap D R Q d = 𝟙 ((totNat.obj (window D Q)).X d)
    apply HomologicalComplex₂.total.hom_ext
    intro i j h
    erw [Preadditive.comp_add, totWinMap_comp D Q P Q d i j h, totWinMap_comp D Q R Q d i j h]
    erw [Category.comp_id]
    by_cases hq : Q i
    · rcases (split i).1 hq with hp | hr
      · have hr : ¬ R i := fun hr => disjoint i ⟨hp, hr⟩
        have h₁ : winMapObj D Q P i ≫ winMapObj D P Q i = 𝟙 (winObj D Q i) := by
          simp [winMapObj, hp, hq]
        have h₂ : winMapObj D Q R i ≫ winMapObj D R Q i = 0 := by
          simp only [winMapObj, dif_neg hr, comp_zero]
        rw [h₁, h₂]
        simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, Category.id_comp,
          zero_comp]
        exact add_zero _
      · have hp : ¬ P i := fun hp => disjoint i ⟨hp, hr⟩
        have h₁ : winMapObj D Q P i ≫ winMapObj D P Q i = 0 := by
          simp only [winMapObj, dif_neg hp, comp_zero]
        have h₂ : winMapObj D Q R i ≫ winMapObj D R Q i = 𝟙 (winObj D Q i) := by
          simp [winMapObj, hr, hq]
        rw [h₁, h₂]
        simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, Category.id_comp,
          zero_comp]
        exact zero_add _
    · apply IsZero.eq_of_src
      change IsZero ((winObj D Q i).X j)
      simp only [winObj, if_neg hq]
      exact (HomologicalComplex.eval A (.up ℕ) j).map_isZero (isZero_zero _)

private lemma stripSplit (D : Bi (A := A)) (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) (d : ℕ)
    (w : totWinMap D (strip a b) (strip a c) d ≫ totWinMap D (strip a c) (strip b c) d = 0) :
    (ShortComplex.mk _ _ w).ShortExact := by
  apply windowSplit D _ _ _ d ?_ ?_ w
  · intro i
    dsimp [strip]
    omega
  · intro i
    dsimp [strip]
    omega


private abbrev strips (D : Bi (A := A)) := stripFunctor D ⋙ totNat

private lemma strips_map_f (D : Bi (A := A)) {S T : ComposableArrows ℤ 1} (u : S ⟶ T) (d : ℕ) :
    ((strips D).map u).f d = totWinMap D (strip (S.obj 0) (S.obj 1)) (strip (T.obj 0) (T.obj 1)) d :=
  totWinMap_f D _ _ d (stripMapCond u)

private abbrev leftArrow :=
  mapFunctorArrows ℤ 0 1 0 2 2

private abbrev rightArrow :=
  mapFunctorArrows ℤ 0 2 1 2 2

private def stripSES (D : Bi (A := A)) (T : ComposableArrows ℤ 2) :
    ShortComplex (CochainComplex A ℕ) :=
  ShortComplex.mk ((strips D).map (leftArrow.app T)) ((strips D).map (rightArrow.app T)) (by
    ext d : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, strips_map_f, strips_map_f]
    apply totWinMap_zero_comp
    intro i h
    exact (not_lt_of_ge h.1.1) h.2.2)

private lemma stripSES_exact (D : Bi (A := A)) (T : ComposableArrows ℤ 2) :
    (stripSES D T).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro d
  let S := (stripSES D T).map (HomologicalComplex.eval A (.up ℕ) d)
  have hf : S.f = totWinMap D (strip (T.obj 0) (T.obj 1)) (strip (T.obj 0) (T.obj 2)) d :=
    strips_map_f D (leftArrow.app T) d
  have hg : S.g = totWinMap D (strip (T.obj 0) (T.obj 2)) (strip (T.obj 1) (T.obj 2)) d :=
    strips_map_f D (rightArrow.app T) d
  change S.ShortExact
  have w := S.zero
  rw [hf, hg] at w
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using hf) (by simpa using hg))
    (stripSplit D _ _ _ (leOfHom (T.map' 0 1)) (leOfHom (T.map' 1 2)) d w)

private abbrev upExtension (A : Type*) [Category A] [Abelian A] :=
  ComplexShape.embeddingUpNat.extendFunctor A

private lemma extend_shortExact_nat (S : ShortComplex (CochainComplex A ℕ)) (h : S.ShortExact) :
    (S.map (upExtension A)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro d
  let e := ComplexShape.embeddingUpNat
  let E := (S.map (upExtension A)).map (HomologicalComplex.eval A (.up ℤ) d)
  change E.ShortExact
  by_cases hd : ∃ n, e.f n = d
  · obtain ⟨n, hn⟩ := hd
    let S' := S.map (HomologicalComplex.eval A (.up ℕ) n)
    refine ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S.X₁.extendXIso e hn) (S.X₂.extendXIso e hn)
        (S.X₃.extendXIso e hn) ?_ ?_ : E ≅ S').symm
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 h n)
    · change (S.X₁.extendXIso e hn).hom ≫ S.f.f n =
        (HomologicalComplex.extendMap S.f e).f d ≫ (S.X₂.extendXIso e hn).hom
      rw [HomologicalComplex.extendMap_f _ e hn]
      simp
    · change (S.X₂.extendXIso e hn).hom ≫ S.g.f n =
        (HomologicalComplex.extendMap S.g e).f d ≫ (S.X₃.extendXIso e hn).hom
      rw [HomologicalComplex.extendMap_f _ e hn]
      simp
  · have h₁ : IsZero E.X₁ := S.X₁.isZero_extend_X e d (fun n hn => hd ⟨n, hn⟩)
    have h₂ : IsZero E.X₂ := S.X₂.isZero_extend_X e d (fun n hn => hd ⟨n, hn⟩)
    have h₃ : IsZero E.X₃ := S.X₃.isZero_extend_X e d (fun n hn => hd ⟨n, hn⟩)
    exact {
      exact := ShortComplex.exact_of_isZero_X₂ E h₂
      mono_f := h₁.mono _
      epi_g := h₃.epi _ }

private def stripSESMap (D : Bi (A := A)) {S T : ComposableArrows ℤ 2} (u : S ⟶ T) :
    stripSES D S ⟶ stripSES D T where
  τ₁ := (strips D).map ((functorArrows ℤ 0 1 2).map u)
  τ₂ := (strips D).map ((functorArrows ℤ 0 2 2).map u)
  τ₃ := (strips D).map ((functorArrows ℤ 1 2 2).map u)
  comm₁₂ := by
    dsimp only [stripSES, ShortComplex.mk]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (strips D).map (leftArrow.naturality u)
  comm₂₃ := by
    dsimp only [stripSES, ShortComplex.mk]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (strips D).map (rightArrow.naturality u)

private def stripSpectralObject (D : Bi (A := A)) : Abelian.SpectralObject A ℤ where
  H d := strips D ⋙ upExtension A ⋙ HomologicalComplex.homologyFunctor A (.up ℤ) d
  δ' d e h := {
    app T := (extend_shortExact_nat _ (stripSES_exact D T)).δ d e h
    naturality S T u := (HomologicalComplex.HomologySequence.δ_naturality
      ((upExtension A).mapShortComplex.map (stripSESMap D u))
      (extend_shortExact_nat _ (stripSES_exact D S))
      (extend_shortExact_nat _ (stripSES_exact D T)) d e h).symm }
  exact₁' d e h T :=
    ((extend_shortExact_nat _ (stripSES_exact D T)).homology_exact₁ d e h).exact_toComposableArrows
  exact₂' d T :=
    ((extend_shortExact_nat _ (stripSES_exact D T)).homology_exact₂ d).exact_toComposableArrows
  exact₃' d e h T :=
    ((extend_shortExact_nat _ (stripSES_exact D T)).homology_exact₃ d e h).exact_toComposableArrows

private lemma isZero_window_totalX (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P]
    (d : ℕ) (hd : ∀ i ≤ d, ¬ P i) : IsZero ((totNat.obj (window D P)).X d) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex₂.total.hom_ext
  intro i j h
  change i + j = d at h
  apply IsZero.eq_of_src
  change IsZero ((winObj D P i).X j)
  simp only [winObj, if_neg (hd i (by omega))]
  exact (HomologicalComplex.eval A (.up ℕ) j).map_isZero (isZero_zero _)

private lemma isZero_window_totalIntX (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P]
    (d : ℤ) (hd : ∀ i : ℕ, (i : ℤ) ≤ d → ¬ P i) :
    IsZero ((totInt.obj (window D P)).X d) := by
  by_cases h : ∃ n, ComplexShape.embeddingUpNat.f n = d
  · obtain ⟨n, hn⟩ := h
    refine (isZero_window_totalX D P n (fun i hi => hd i ?_)).of_iso
      ((totNat.obj (window D P)).extendXIso _ hn)
    change (n : ℤ) = d at hn
    omega
  · exact HomologicalComplex.isZero_extend_X _ _ _ (fun n hn => h ⟨n, hn⟩)

private lemma isZero_stripH (D : Bi (A := A)) (a b d : ℤ) (hab : a ≤ b)
    (h : ∀ i : ℕ, (i : ℤ) ≤ d → ¬ strip a b i) :
    IsZero (((stripSpectralObject D).H d).obj (mk₁ (homOfLE hab))) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    (isZero_window_totalIntX D (strip a b) d h)

private theorem stripHasSpectralSequence (D : Bi (A := A)) :
    (stripSpectralObject D).HasSpectralSequence columnCore :=
  columnCore_hasSpectralSequence _ (by
    intro a b d h hd
    apply isZero_stripH D a b d h
    intro i hi hn
    exact (not_le_of_gt (lt_of_le_of_lt hi hd)) hn.1)
  (by
    intro a b d h ha
    apply isZero_stripH D a b d h
    intro i hi hn
    have := hn.2
    omega)

private abbrev towerH (D : Bi (A := A)) (d : ℤ) :=
  tower D ⋙ HomologicalComplex.homologyFunctor A (.up ℤ) d

private def pageImageIso {A : Type*} [Category A] [Abelian A]
    (X : Abelian.SpectralObject A ℤ)
    {a b c d : ℤ} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (n : ℤ) :
    X.E f g h (n - 1) n (n + 1) (by omega) rfl ≅
      image ((X.H n).map (homMk₁ f h :
        mk₁ (f ≫ g) ⟶ mk₁ (g ≫ h))) := by
  let e := (X.cokernelSequenceE f g h (f ≫ g) rfl (n - 1) n (n + 1)).g
  let m := (X.kernelSequenceE f g h (g ≫ h) rfl (n - 1) n (n + 1)).f
  letI : Epi e := by dsimp only [e]; infer_instance
  letI hm : Mono m := by dsimp only [m]; infer_instance
  letI : StrongEpi e := strongEpi_of_epi e
  have hcomp : e ≫ m = (X.H n).map (homMk₁ f h :
        mk₁ (f ≫ g) ⟶ mk₁ (g ≫ h)) := by
    let hn : n - 1 + 1 = n := by omega
    change (X.toCycles f g (f ≫ g) rfl n ≫ X.πE f g h (n - 1) n (n + 1) hn rfl) ≫
        (X.ιE f g h (n - 1) n (n + 1) hn rfl ≫ X.fromOpcycles g h (g ≫ h) rfl n) = _
    simp only [Category.assoc, X.πE_ιE_assoc f g h (n - 1) n (n + 1) hn rfl,
      X.toCycles_i_assoc, X.p_fromOpcycles,
      ← Functor.map_comp]
    congr 1
  exact @CategoryTheory.Limits.image.isoStrongEpiMono _ _ _ _ _ _ _ e m hcomp
    (strongEpi_of_epi e) hm

private def compRangeQuotientIso {R : Type*} [CommRing R]
    {X Y Z : ModuleCat R} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Submodule R Y)
    (h : LinearMap.ker g.hom = U) :
    image (f ≫ g) ≅ ModuleCat.of R (LinearMap.range f.hom ⧸ U.comap (LinearMap.range f.hom).subtype) := by
  let φ := g.hom.comp (LinearMap.range f.hom).subtype
  have hk : LinearMap.ker φ = U.comap (LinearMap.range f.hom).subtype := by
    ext x
    change g.hom (x : Y) = 0 ↔ (x : Y) ∈ U
    rw [← h, LinearMap.mem_ker]
  have hr : LinearMap.range φ = LinearMap.range (f ≫ g).hom := by
    ext z
    constructor
    · rintro ⟨⟨y, x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨f.hom x, ⟨x, rfl⟩⟩, rfl⟩
  exact ModuleCat.imageIsoRange _ ≪≫
    ((LinearEquiv.ofEq _ _ hr.symm).trans
      (φ.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hk))).toModuleIso

private lemma tailMapCond {a b : ℤ} (hab : a ≤ b) (i : ℕ)
    (hi : tail a i) (_ : tail b (i + 1)) : tail a (i + 1) ↔ tail b i := by
  dsimp [tail] at *
  omega

private lemma tailProjectionCond {a b : ℤ} (hab : a ≤ b) (i : ℕ)
    (hi : tail b i) (hj : strip a b (i + 1)) : tail b (i + 1) ↔ strip a b i := by
  dsimp [strip, tail] at *
  push_cast at *
  omega

private def tailProjection (D : Bi (A := A)) (a b : ℤ) (hab : a ≤ b) :
    (tailFunctor D).obj b ⟶ (stripFunctor D).obj (mk₁ (homOfLE hab)) :=
  winMap D (tail b) (strip a b) (tailProjectionCond hab)

private def tailSES (D : Bi (A := A)) (a b : ℤ) (hab : a ≤ b) :
    ShortComplex (CochainComplex A ℕ) :=
  ShortComplex.mk (totNat.map ((tailFunctor D).map (homOfLE hab)))
    (totNat.map (tailProjection D a b hab)) (by
      ext d : 1
      erw [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
        totWinMap_f D _ _ d (tailMapCond hab), totWinMap_f D _ _ d (tailProjectionCond hab)]
      apply totWinMap_zero_comp
      intro i hi
      exact (not_lt_of_ge hi.1) hi.2.2)

private lemma tailSES_exact (D : Bi (A := A)) (a b : ℤ) (hab : a ≤ b) :
    (tailSES D a b hab).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro d
  let S := (tailSES D a b hab).map (HomologicalComplex.eval A (.up ℕ) d)
  have hf : S.f = totWinMap D (tail a) (tail b) d := totWinMap_f D _ _ d (tailMapCond hab)
  have hg : S.g = totWinMap D (tail b) (strip a b) d := totWinMap_f D _ _ d (tailProjectionCond hab)
  change S.ShortExact
  have w := S.zero
  rw [hf, hg] at w
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using hf) (by simpa using hg))
    (windowSplit D (tail a) (tail b) (strip a b) d
      (fun i => by dsimp [tail, strip]; omega)
      (fun i => by dsimp [tail, strip]; omega) w)

private abbrev projectionH (D : Bi (A := A)) (a b : ℤ) (hab : a ≤ b) (d : ℤ) :=
  HomologicalComplex.homologyMap (totInt.map (tailProjection D a b hab)) d

private lemma projectionH_isIso (D : Bi (A := A)) (a b : ℤ) (hab : a ≤ b)
    (d : ℤ) (hd : d + 1 < -a) : IsIso (projectionH D a b hab d) := by
  let S := (tailSES D a b hab).map (upExtension A)
  have hS : S.ShortExact := extend_shortExact_nat _ (tailSES_exact D a b hab)
  have hz (e : ℤ) (he : e < -a) : IsZero (S.X₁.homology e) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _
      (isZero_window_totalIntX D (tail a) e (fun i hi h => by dsimp [tail] at h; omega))
  let g := projectionH D a b hab d
  haveI hm : Mono g := (hS.homology_exact₂ d).mono_g
    ((hz d (by omega)).eq_of_src _ _)
  haveI he : Epi g := (hS.homology_exact₃ d (d + 1) rfl).epi_f
    ((hz (d + 1) hd).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi g

private lemma windowMap_isIso (D : Bi (A := A)) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (h)
    (he : ∀ i, P i ↔ Q i) : IsIso (winMap D P Q h) := by
  have h' : ∀ i, Q i → P (i + 1) → (Q (i + 1) ↔ P i) :=
    fun i hi hj => iff_of_true ((he _).mp hj) ((he _).mpr hi)
  refine ⟨⟨winMap D Q P h', ?_, ?_⟩⟩
  · rw [winMap_comp D P Q P h h' (fun _ hi hj => iff_of_true hj hi) (fun i hi _ => (he i).mp hi), winMap_id]
  · rw [winMap_comp D Q P Q h' h (fun _ hi hj => iff_of_true hj hi) (fun i hi _ => (he i).mpr hi), winMap_id]


private abbrev stripSequence (D : Bi (A := A)) : CohomologicalSpectralSequenceNat A 1 :=
  letI := stripHasSpectralSequence D
  (stripSpectralObject D).spectralSequence columnCore

private def colAt (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P]
    {i : ℕ} (h : P i) (j d : ℕ) (hij : i + j = d) :
    (D.X i).X j ⟶ (totNat.obj (window D P)).X d :=
  (winIso D P h).inv.f j ≫ HomologicalComplex₂.ιTotal (window D P) (.up ℕ) i j d hij

private lemma colAt_map (D : Bi (A := A)) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] {i : ℕ} (hp : P i) (hq : Q i)
    (j d : ℕ) (hij : i + j = d) :
    colAt D P hp j d hij ≫ totWinMap D P Q d = colAt D Q hq j d hij := by
  unfold colAt totWinMap
  erw [Category.assoc, HomologicalComplex₂.ι_totalDesc, ← Category.assoc,
    ← HomologicalComplex.comp_f]
  have h : (winIso D P hp).inv ≫ winMapObj D P Q i = (winIso D Q hq).inv := by
    simp [winMapObj, hp, hq]
  rw [h]

private lemma colAt_d_hv (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P]
    {i : ℕ} (hi : P i) (hi' : P (i + 1)) (j : ℕ) :
    colAt D P hi j (i + j) rfl ≫ (totNat.obj (window D P)).d (i + j) (i + j + 1) =
      (D.d i (i + 1)).f j ≫ colAt D P hi' j (i + j + 1) (by omega) +
      ComplexShape.ε₂ (.up ℕ) (.up ℕ) (.up ℕ) (i, j) •
        ((D.X i).d j (j + 1) ≫ colAt D P hi (j + 1) (i + j + 1) (by omega)) := by
  change _ ≫ (HomologicalComplex₂.D₁ (window D P) (.up ℕ) _ _ + HomologicalComplex₂.D₂ (window D P) (.up ℕ) _ _) = _
  dsimp only [colAt]
  erw [Preadditive.comp_add, Category.assoc, Category.assoc, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂]
  erw [HomologicalComplex₂.d₁_eq (window D P) (.up ℕ) (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl)
    j (i + j + 1) (by change i + 1 + j = _; omega)]
  erw [HomologicalComplex₂.d₂_eq (window D P) (.up ℕ) i (show (ComplexShape.up ℕ).Rel j (j + 1) from rfl)
    (i + j + 1) (by change i + (j + 1) = _; omega)]
  congr 1
  · change _ ≫ ((1 : ℤˣ) • _) = _
    erw [one_smul, ← Category.assoc]
    erw [show (window D P).d i (i + 1) = winD D P i from CochainComplex.of_d _ _ i]
    erw [← HomologicalComplex.comp_f]
    have h : (winIso D P hi).inv ≫ winD D P i = D.d i (i + 1) ≫ (winIso D P hi').inv := by
      simp [winD, hi, hi']
    erw [h, HomologicalComplex.comp_f, Category.assoc]
  · erw [Linear.comp_units_smul, ← Category.assoc, (winIso D P hi).inv.comm j (j + 1),
      Category.assoc]

private lemma colAt_d_v (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P]
    {i : ℕ} (hi : P i) (hi' : ¬ P (i + 1)) (j : ℕ) :
    colAt D P hi j (i + j) rfl ≫ (totNat.obj (window D P)).d (i + j) (i + j + 1) =
      ComplexShape.ε₂ (.up ℕ) (.up ℕ) (.up ℕ) (i, j) •
        ((D.X i).d j (j + 1) ≫ colAt D P hi (j + 1) (i + j + 1) (by omega)) := by
  change _ ≫ (HomologicalComplex₂.D₁ (window D P) (.up ℕ) _ _ + HomologicalComplex₂.D₂ (window D P) (.up ℕ) _ _) = _
  dsimp only [colAt]
  erw [Preadditive.comp_add, Category.assoc, Category.assoc, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂]
  erw [HomologicalComplex₂.d₁_eq (window D P) (.up ℕ) (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl)
    j (i + j + 1) (by change i + 1 + j = _; omega)]
  erw [HomologicalComplex₂.d₂_eq (window D P) (.up ℕ) i (show (ComplexShape.up ℕ).Rel j (j + 1) from rfl)
    (i + j + 1) (by change i + (j + 1) = _; omega)]
  have hd : (window D P).d i (i + 1) = 0 := by
    erw [show (window D P).d i (i + 1) = winD D P i from CochainComplex.of_d _ _ i]
    simp [winD, hi, hi']
  erw [hd, HomologicalComplex.zero_f, zero_comp, smul_zero, comp_zero, zero_add]
  erw [Linear.comp_units_smul, ← Category.assoc, (winIso D P hi).inv.comm j (j + 1),
    Category.assoc]

private def colAtIso (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P]
    {i : ℕ} (hi : P i) (only : ∀ k, P k → k = i) (j : ℕ) :
    (D.X i).X j ≅ (totNat.obj (window D P)).X (i + j) where
  hom := colAt D P hi j (i + j) rfl
  inv := HomologicalComplex₂.totalDesc (window D P) fun k l h =>
    if hk : k = i then by
      subst k
      have hl : l = j := by change i + l = i + j at h; omega
      subst l
      exact (winIso D P hi).hom.f j
    else 0
  hom_inv_id := by
    dsimp only [colAt]
    erw [Category.assoc, HomologicalComplex₂.ι_totalDesc, dif_pos rfl]
    exact congrArg (fun f : D.X i ⟶ D.X i => f.f j) (winIso D P hi).inv_hom_id
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro k l h
    erw [← Category.assoc, HomologicalComplex₂.ι_totalDesc, Category.comp_id]
    by_cases hk : k = i
    · subst k
      have hl : l = j := by change i + l = i + j at h; omega
      subst l
      simp only [dif_pos rfl, dite_true, colAt]
      erw [← Category.assoc, ← HomologicalComplex.comp_f,
        Iso.hom_inv_id, HomologicalComplex.id_f, Category.id_comp]
    · apply IsZero.eq_of_src
      change IsZero ((winObj D P k).X l)
      simp only [winObj, if_neg (fun h => hk (only k h))]
      exact (HomologicalComplex.eval A (.up ℕ) l).map_isZero (isZero_zero _)

private def colAtInt (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P]
    {i : ℕ} (hi : P i) (j : ℕ) (d : ℤ) (h : ((i + j : ℕ) : ℤ) = d) :
    (D.X i).X j ⟶ (totInt.obj (window D P)).X d :=
  colAt D P hi j (i + j) rfl ≫
    ((totNat.obj (window D P)).extendXIso ComplexShape.embeddingUpNat h).inv

private lemma colAtInt_isIso (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P]
    {i : ℕ} (hi : P i) (only : ∀ k, P k → k = i) (j : ℕ) (d : ℤ)
    (h : ((i + j : ℕ) : ℤ) = d) : IsIso (colAtInt D P hi j d h) := by
  change IsIso ((colAtIso D P hi only j).hom ≫
    ((totNat.obj (window D P)).extendXIso ComplexShape.embeddingUpNat h).inv)
  infer_instance

private lemma colAtInt_v (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P]
    {i : ℕ} (hi : P i) (hi' : ¬ P (i + 1)) (j : ℕ) (d e : ℤ)
    (hd : ((i + j : ℕ) : ℤ) = d) (he : ((i + (j + 1) : ℕ) : ℤ) = e) :
    colAtInt D P hi j d hd ≫ (totInt.obj (window D P)).d d e =
      ComplexShape.ε₂ (.up ℕ) (.up ℕ) (.up ℕ) (i, j) •
        ((D.X i).d j (j + 1) ≫ colAtInt D P hi (j + 1) e he) := by
  change _ ≫ ((totNat.obj (window D P)).extend ComplexShape.embeddingUpNat).d d e = _
  rw [HomologicalComplex.extend_d_eq _ _ hd he]
  dsimp only [colAtInt]
  erw [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← Category.assoc, colAt_d_v D P hi hi' j, Linear.units_smul_comp, Category.assoc]
  rfl

private abbrev singleStrip (D : Bi (A := A)) (i : ℕ) :=
  totInt.obj (window D (strip (-(↑(i + 1) : ℤ)) (-(i : ℤ))))

private lemma singleStrip_mem (i : ℕ) : strip (-(↑(i + 1) : ℤ)) (-(i : ℤ)) i := by
  dsimp [strip]; omega

private lemma singleStrip_only (i k : ℕ) (h : strip (-(↑(i + 1) : ℤ)) (-(i : ℤ)) k) :
    k = i := by dsimp [strip] at h; omega

private abbrev singleAt (D : Bi (A := A)) (i j : ℕ) (d : ℤ)
    (h : ((i + j : ℕ) : ℤ) = d) :=
  colAtInt D _ (singleStrip_mem i) j d h

private instance singleAt_isIso (D : Bi (A := A)) (i j : ℕ) (d : ℤ)
    (h : ((i + j : ℕ) : ℤ) = d) : IsIso (singleAt D i j d h) :=
  colAtInt_isIso D _ _ (singleStrip_only i) j d h

private abbrev colSign (i j : ℕ) := ComplexShape.ε₂ (.up ℕ) (.up ℕ) (.up ℕ) (i, j)

private lemma singleAt_d (D : Bi (A := A)) (i j : ℕ) (d e : ℤ)
    (hd : ((i + j : ℕ) : ℤ) = d) (he : ((i + (j + 1) : ℕ) : ℤ) = e) :
    singleAt D i j d hd ≫ (singleStrip D i).d d e =
      colSign i j • ((D.X i).d j (j + 1) ≫ singleAt D i (j + 1) e he) :=
  colAtInt_v D _ (singleStrip_mem i) (fun h => by have := singleStrip_only i _ h; omega)
    j d e hd he

private def singletonSCMap' (D : Bi (A := A)) (i j : ℕ) :
    (D.X i).sc' (j - 1) j (j + 1) ⟶
      (singleStrip D i).sc' ((i : ℤ) + j - 1) ((i : ℤ) + j) ((i : ℤ) + j + 1) where
  τ₁ := match j with
    | 0 => 0
    | j + 1 => (colSign i j)⁻¹ • singleAt D i j _ (by push_cast; omega)
  τ₂ := singleAt D i j _ (Int.natCast_add _ _)
  τ₃ := colSign i j • singleAt D i (j + 1) _ (by push_cast; omega)
  comm₁₂ := by
    cases j with
    | zero =>
      change 0 ≫ _ = (D.X i).d 0 0 ≫ _
      erw [(D.X i).shape 0 0 (by decide), zero_comp, zero_comp]
    | succ j =>
      change ((colSign i j)⁻¹ • singleAt D i j _ _) ≫ (singleStrip D i).d _ _ =
        (D.X i).d j (j + 1) ≫ singleAt D i (j + 1) _ _
      erw [Linear.units_smul_comp, singleAt_d, smul_smul, inv_mul_cancel, one_smul]
  comm₂₃ := by
    change singleAt D i j _ _ ≫ (singleStrip D i).d _ _ =
      (D.X i).d j (j + 1) ≫ (colSign i j • singleAt D i (j + 1) _ _)
    erw [singleAt_d, Linear.comp_units_smul]

private abbrev sourceScIso (D : Bi (A := A)) (i j : ℕ) :=
  (D.X i).isoSc' (j-1) j (j+1)
    (by cases j with
        | zero => exact CochainComplex.prev_nat_zero
        | succ j => exact CochainComplex.prev_nat_succ j) (CochainComplex.next ℕ j)

private abbrev targetScIso (D : Bi (A := A)) (i j : ℕ) :=
  (singleStrip D i).isoSc' ((i : ℤ) + j - 1) ((i : ℤ) + j) ((i : ℤ) + j + 1)
    (CochainComplex.prev ℤ _) (CochainComplex.next ℤ _)

private abbrev singletonSCMap (D : Bi (A := A)) (i j : ℕ) :
    (D.X i).sc j ⟶ (singleStrip D i).sc ((i : ℤ) + j) :=
  (sourceScIso D i j).hom ≫ singletonSCMap' D i j ≫ (targetScIso D i j).inv

private lemma singletonSCMap_τ₂ (D : Bi (A := A)) (i j : ℕ) :
    (singletonSCMap D i j).τ₂ = singleAt D i j _ (Int.natCast_add _ _) := by
  change 𝟙 _ ≫ singleAt D i j _ _ ≫ 𝟙 _ = _
  simp

private lemma isIso_units_smul {U V : A} (u : ℤˣ) (f : U ⟶ V) [IsIso f] :
    IsIso (u • f) := by
  refine ⟨⟨u⁻¹ • inv f, ?_, ?_⟩⟩
  · rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, mul_inv_cancel,
      one_smul, IsIso.hom_inv_id]
  · rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, inv_mul_cancel,
      one_smul, IsIso.inv_hom_id]

private def singletonHIso (D : Bi (A := A)) (i j : ℕ) :
    (D.X i).homology j ≅ (singleStrip D i).homology ((i : ℤ) + j) := by
  let φ := singletonSCMap' D i j
  have h₁ : Epi φ.τ₁ := by
    cases j with
    | zero =>
      apply IsZero.epi
      apply isZero_window_totalIntX
      intro k hk hm
      have he := singleStrip_only i k hm
      omega
    | succ j =>
      change Epi ((colSign i j)⁻¹ • singleAt D i j _ _)
      letI := isIso_units_smul (colSign i j)⁻¹
        (singleAt D i j ((i : ℤ) + ↑(j + 1) - 1) (by push_cast; omega))
      infer_instance
  have h₂ : IsIso φ.τ₂ := singleAt_isIso _ _ _ _ _
  have h₃ : Mono φ.τ₃ := by
    change Mono (colSign i j • singleAt D i (j + 1) _ _)
    letI := isIso_units_smul (colSign i j)
      (singleAt D i (j + 1) ((i : ℤ) + j + 1) (by push_cast; omega))
    infer_instance
  letI hφ : IsIso (ShortComplex.homologyMap φ) :=
    ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' φ h₁ h₂ h₃
  let F := ShortComplex.homologyFunctor A
  change (F.obj _) ≅ (F.obj _)
  exact F.mapIso (sourceScIso D i j) ≪≫ asIso (F.map φ) ≪≫
    (F.mapIso (targetScIso D i j)).symm

private lemma singletonHIso_hom (D : Bi (A := A)) (i j : ℕ) :
    (singletonHIso D i j).hom = ShortComplex.homologyMap (singletonSCMap D i j) := by
  let F := ShortComplex.homologyFunctor A
  change F.map (sourceScIso D i j).hom ≫ F.map (singletonSCMap' D i j) ≫
    F.map (targetScIso D i j).inv = F.map (singletonSCMap D i j)
  rw [Functor.map_comp, Functor.map_comp]

private lemma colAtInt_map (D : Bi (A := A)) {S T : ComposableArrows ℤ 1} (u : S ⟶ T)
    {i : ℕ} (hs : strip (S.obj 0) (S.obj 1) i) (ht : strip (T.obj 0) (T.obj 1) i)
    (j : ℕ) (d : ℤ) (h : ((i + j : ℕ) : ℤ) = d) :
    colAtInt D _ hs j d h ≫ ((upExtension A).map ((strips D).map u)).f d =
      colAtInt D _ ht j d h := by
  change _ ≫ (HomologicalComplex.extendMap ((strips D).map u) _).f d = _
  rw [HomologicalComplex.extendMap_f _ _ h]
  dsimp only [colAtInt]
  erw [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← Category.assoc, strips_map_f, colAt_map D _ _ hs ht]
  rfl

private lemma colAtInt_hv (D : Bi (A := A)) (P : ℕ → Prop) [DecidablePred P]
    {i : ℕ} (hi : P i) (hi' : P (i + 1)) (j : ℕ) (d e : ℤ)
    (hd : ((i + j : ℕ) : ℤ) = d) (he : ((((i + 1) + j : ℕ)) : ℤ) = e)
    (he' : ((i + (j + 1) : ℕ) : ℤ) = e) :
    colAtInt D P hi j d hd ≫ (totInt.obj (window D P)).d d e =
      (D.d i (i + 1)).f j ≫ colAtInt D P hi' j e he +
      colSign i j • ((D.X i).d j (j + 1) ≫ colAtInt D P hi (j + 1) e he') := by
  change _ ≫ ((totNat.obj (window D P)).extend ComplexShape.embeddingUpNat).d d e = _
  rw [HomologicalComplex.extend_d_eq _ _ hd he']
  dsimp only [colAtInt]
  erw [Category.assoc, Iso.inv_hom_id_assoc]
  have transport {k l t : ℕ} (hk : P k) (ht : k + l = t)
      (he : (t : ℤ) = e) :
      colAt D P hk l t ht ≫
          ((totNat.obj (window D P)).extendXIso ComplexShape.embeddingUpNat he).inv =
        colAtInt D P hk l e (by rw [ht]; exact he) := by
    subst t
    rfl
  let K := totNat.obj (window D P)
  let u := (K.extendXIso ComplexShape.embeddingUpNat he').inv
  change colAt D P hi j (i+j) rfl ≫ K.d (i+j) (i+j+1) ≫ u = _
  rw [← Category.assoc, colAt_d_hv D P hi hi' j, Preadditive.add_comp,
    Linear.units_smul_comp, Category.assoc, Category.assoc]
  exact congrArg₂ (· + ·)
    (congrArg ((D.d i (i + 1)).f j ≫ ·) (transport hi' (show i + 1 + j = i + j + 1 by omega) he'))
    rfl

private abbrev adjacentArrow₁ (i : ℕ) :
    -(↑(i + 1 + 1) : ℤ) ⟶ -(↑(i + 1) : ℤ) := homOfLE (by push_cast; omega)

private abbrev adjacentArrow₂ (i : ℕ) :
    -(↑(i + 1) : ℤ) ⟶ -(i : ℤ) := homOfLE (by push_cast; omega)

private abbrev adjacentSES {R : Type*} [CommRing R] (D : Bi (A := ModuleCat R)) (i : ℕ) :=
  (stripSES D (mk₂ (adjacentArrow₁ i) (adjacentArrow₂ i))).map (upExtension (ModuleCat R))

private abbrev adjacentExact {R : Type*} [CommRing R]
    (D : Bi (A := ModuleCat R)) (i : ℕ) : (adjacentSES D i).ShortExact :=
  extend_shortExact_nat _ (stripSES_exact D _)

private abbrev adjacentδ {R : Type*} [CommRing R]
    (D : Bi (A := ModuleCat R)) (i j : ℕ) :
    (singleStrip D i).homology ((i : ℤ) + j) ⟶
      (singleStrip D (i + 1)).homology ((↑(i + 1) : ℤ) + j) :=
  (stripSpectralObject D).δ (adjacentArrow₁ i) (adjacentArrow₂ i) _ _ (by push_cast; omega)


private def wholeWindowIso (D : Bi (A := A)) : window D (tail 0) ≅ D :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => winIso D (tail 0) (by dsimp [tail]; omega)) (by
      intro i k h
      change i + 1 = k at h
      subst k
      have hi : tail 0 i := by dsimp [tail]; omega
      have hj : tail 0 (i+1) := by dsimp [tail]; omega
      simp only [window, CochainComplex.of_d]
      simp only [winD, dif_pos hi, dif_pos hj, Category.assoc, Iso.inv_hom_id,
        Category.comp_id])

private def natFlipSigns : TotalComplexShapeSymmetry (.up ℕ) (.up ℕ) (.up ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    rintro p _ rfl q
    change (-1 : ℤˣ) ^ (p*q) * 1 = (-1 : ℤˣ) ^ q * (-1 : ℤˣ) ^ ((p+1)*q)
    rw [Nat.add_mul, Nat.one_mul, pow_add, ← mul_assoc, mul_comm ((-1 : ℤˣ) ^ q),
      mul_assoc, Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    change (-1 : ℤˣ) ^ (p*q) * (-1 : ℤˣ) ^ p = 1 * (-1 : ℤˣ) ^ (p*(q+1))
    rw [Nat.mul_add, Nat.mul_one, pow_add, one_mul]

private def towerFlipIso (D : Bi (A := A)) (d : ℕ) :
    (towerH D d).obj 0 ≅ (towerH (HomologicalComplex₂.flip D) d).obj 0 := by
  letI := natFlipSigns
  let e : totNat.obj (HomologicalComplex₂.flip D) ≅ totNat.obj D :=
    HomologicalComplex₂.totalFlipIso D (.up ℕ)
  exact (HomologicalComplex.homologyFunctor A (.up ℤ) d).mapIso
    (totInt.mapIso (wholeWindowIso D) ≪≫ (upExtension A).mapIso e.symm ≪≫
      (totInt.mapIso (wholeWindowIso (HomologicalComplex₂.flip D))).symm)


section

variable {R : Type*} [CommRing R]

private abbrev totalH (D : Bi (A := ModuleCat R)) (d : ℕ) := (towerH D d).obj 0

private def filtration (D : Bi (A := ModuleCat R)) (d i : ℕ) :
    Submodule R (totalH D d) :=
  LinearMap.range ((towerH D d).map (homOfLE (show -(i : ℤ) ≤ 0 by omega))).hom

private lemma filtration_antitone (D : Bi (A := ModuleCat R)) (d : ℕ) :
    Antitone (filtration D d) := by
  intro i j hij
  let f : -(j : ℤ) ⟶ -(i : ℤ) := homOfLE (by omega)
  let g : -(i : ℤ) ⟶ (0 : ℤ) := homOfLE (by omega)
  change LinearMap.range ((towerH D d).map (f ≫ g)).hom ≤
    LinearMap.range ((towerH D d).map g).hom
  rw [Functor.map_comp, ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range _ _

private lemma filtration_zero (D : Bi (A := ModuleCat R)) (d : ℕ) :
    filtration D d 0 = ⊤ := by
  change LinearMap.range ((towerH D d).map (𝟙 (0 : ℤ))).hom = ⊤
  rw [(towerH D (d : ℤ)).map_id, ModuleCat.hom_id, LinearMap.range_id]

private lemma filtration_succ (D : Bi (A := ModuleCat R)) (d : ℕ) :
    filtration D d (d + 1) = ⊥ := by
  have h : IsZero ((towerH D d).obj (-(↑(d + 1) : ℤ))) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _
      (isZero_window_totalIntX D (tail (-(↑(d + 1) : ℤ))) d (by
        intro i hi
        dsimp [tail]
        omega))
  unfold filtration
  have hz : (towerH D (d : ℤ)).map (homOfLE (show -(↑(d + 1) : ℤ) ≤ 0 by omega)) = 0 :=
    h.eq_of_src _ _
  rw [hz, ModuleCat.hom_zero, LinearMap.range_zero]





private def intervalMap {a b c d : ℤ} (f : a ⟶ b) (g : c ⟶ d) (u : a ⟶ c) (v : b ⟶ d) :
    mk₁ f ⟶ mk₁ g :=
  homMk₁ (F := mk₁ f) (G := mk₁ g) u v (Subsingleton.elim _ _)

set_option maxHeartbeats 800000 in
private def stableImageFiltration
    (D : Bi (A := ModuleCat R)) (i j : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hi : (i : ℤ) < r) (hj : (j : ℤ) + 1 < r) :
    ((skipFirstPage (stripSequence D)).page r hr).X (i, j) ≅
      ModuleCat.of R (filtration D (i + j) i ⧸
        (filtration D (i + j) (i + 1)).comap (filtration D (i + j) i).subtype) := by
  let a : ℤ := -(i : ℤ) - r
  let b : ℤ := -(↑(i + 1) : ℤ)
  let c : ℤ := -(i : ℤ)
  let e : ℤ := -(i : ℤ) + r - 1
  let d : ℤ := (↑(i + j) : ℤ)
  let f : a ⟶ b := homOfLE (by dsimp [a,b]; push_cast; omega)
  let g : b ⟶ c := homOfLE (by dsimp [b,c]; push_cast; omega)
  let h : c ⟶ e := homOfLE (by dsimp [c,e]; omega)
  let t : c ⟶ (0 : ℤ) := homOfLE (by dsimp [c]; omega)
  let s : (0 : ℤ) ⟶ e := homOfLE (by dsimp [e]; omega)
  let T (q : ℤ) : ModuleCat R := (towerH D d).obj q
  let S (l u : ℤ) : ModuleCat R := (totInt.obj (window D (strip l u))).homology d
  let P : T c ⟶ T 0 := (towerH D d).map t
  let Q : T 0 ⟶ S b 0 := projectionH D b 0 (by dsimp [b]; omega) d
  let U : T c ⟶ S a c := projectionH D a c (leOfHom (f ≫ g)) d
  let J : Bi (A := ModuleCat R) ⥤ ModuleCat R :=
    totInt ⋙ HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) d
  let v : mk₁ (g ≫ t) ⟶ mk₁ (g ≫ h) := intervalMap (g ≫ t) (g ≫ h) (𝟙 b) s
  let vv : window D (strip b 0) ⟶ window D (strip b e) :=
    winMap D (strip b 0) (strip b e) (stripMapCond v)
  let V : S b 0 ⟶ S b e := J.map vv
  let u : mk₁ (f ≫ g) ⟶ mk₁ (g ≫ h) := intervalMap (f ≫ g) (g ≫ h) f h
  let ww : window D (strip a c) ⟶ window D (strip b e) :=
    winMap D (strip a c) (strip b e) (stripMapCond u)
  let W : S a c ⟶ S b e := J.map ww
  haveI hU : IsIso U := projectionH_isIso D a c _ d (by dsimp [a,d]; push_cast; omega)
  haveI hV : IsIso V := by
    haveI : IsIso vv := windowMap_isIso D (strip b 0) (strip b e) (stripMapCond v) (by
      intro k
      change strip b 0 k ↔ strip b e k
      dsimp [strip, e]
      omega)
    exact Functor.map_isIso J vv
  let up := tailProjection D a c (leOfHom (f ≫ g))
  let pp := (tailFunctor D).map t
  let qp := tailProjection D b 0 (by dsimp [b]; omega)
  have fac₀ : up ≫ ww = (pp ≫ qp) ≫ vv := by
    change winMap D (tail c) (strip a c) (tailProjectionCond (leOfHom (f ≫ g))) ≫
        winMap D (strip a c) (strip b e) (stripMapCond u) =
      (winMap D (tail c) (tail 0) (tailMapCond (leOfHom t)) ≫
        winMap D (tail 0) (strip b 0) (tailProjectionCond (by dsimp [b]; omega))) ≫
        winMap D (strip b 0) (strip b e) (stripMapCond v)
    ext k : 1
    change winMapObj D (tail c) (strip a c) k ≫ winMapObj D (strip a c) (strip b e) k =
      (winMapObj D (tail c) (tail 0) k ≫ winMapObj D (tail 0) (strip b 0) k) ≫
        winMapObj D (strip b 0) (strip b e) k
    by_cases hc : tail c k <;> by_cases he : strip b e k
    · have h0 : tail 0 k := by dsimp [tail]; omega
      have hb0 : strip b 0 k := ⟨h0, he.2⟩
      have hac : strip a c k := ⟨hc, by
        have hk : (k : ℤ) < (↑(i + 1) : ℤ) := by simpa [b] using he.2
        change (k : ℤ) < -a
        dsimp [a]
        push_cast at hk
        omega⟩
      simp only [winMapObj, dif_pos hc, dif_pos he, dif_pos h0, dif_pos hb0, dif_pos hac, Category.assoc, Iso.inv_hom_id_assoc]
    · simp [winMapObj, he]
    · simp [winMapObj, hc]
    · simp [winMapObj, hc]
  have fac : U ≫ W = (P ≫ Q) ≫ V := by
    change J.map up ≫ J.map ww = (J.map pp ≫ J.map qp) ≫ J.map vv
    exact (J.map_comp up ww).symm.trans ((congrArg (fun k => J.map k) fac₀).trans
      ((J.map_comp (pp ≫ qp) vv).trans (congrArg (fun k => k ≫ J.map vv) (J.map_comp pp qp))))
  have kerQ : LinearMap.ker Q.hom = filtration D (i + j) (i + 1) := by
    let hS := extend_shortExact_nat _ (tailSES_exact D b 0 (leOfHom (g ≫ t)))
    have hQ := (hS.homology_exact₂ d).moduleCat_range_eq_ker
    exact hQ.symm
  letI := stripHasSpectralSequence D
  refine (stripSpectralObject D).spectralSequencePageXIso columnCore r (by omega)
    (i,j) a b c e rfl (by change b = -(i : ℤ) - 1; dsimp [b]; push_cast; omega)
    rfl rfl (d-1) d (d+1) (Int.natCast_add i j) ≪≫
    pageImageIso (stripSpectralObject D) f g h d ≪≫ ?_
  refine (asIso (image.preComp U W)).symm ≪≫ image.eqToIso fac ≪≫
    (image.compIso (P ≫ Q) V).symm ≪≫ compRangeQuotientIso P Q _ kerQ

private def transportedFiltration (D : Bi (A := ModuleCat R)) {T : ModuleCat R} {d : ℕ}
    (e : totalH D d ≅ T) (i : ℕ) : Submodule R T :=
  (filtration D d i).map e.hom.hom

private lemma transportedFiltration_antitone (D : Bi (A := ModuleCat R))
    {T : ModuleCat R} {d : ℕ} (e : totalH D d ≅ T) :
    Antitone (transportedFiltration D e) :=
  fun _ _ hij => Submodule.map_mono (filtration_antitone D d hij)

private lemma transportedFiltration_bounds (D : Bi (A := ModuleCat R))
    {T : ModuleCat R} {d : ℕ} (e : totalH D d ≅ T) :
    transportedFiltration D e 0 = ⊤ ∧ transportedFiltration D e (d + 1) = ⊥ := by
  unfold transportedFiltration
  rw [filtration_zero, filtration_succ, Submodule.map_bot, Submodule.map_top]
  exact ⟨LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective e.hom).1 inferInstance), rfl⟩


private def transportedQuotientIso (D : Bi (A := ModuleCat R))
    {T : ModuleCat R} {d : ℕ} (e : totalH D d ≅ T) (i : ℕ) :
    ModuleCat.of R (filtration D d i ⧸
      (filtration D d (i + 1)).comap (filtration D d i).subtype) ≅
    ModuleCat.of R (transportedFiltration D e i ⧸
      (transportedFiltration D e (i + 1)).comap (transportedFiltration D e i).subtype) := by
  let U := filtration D d i
  let V := filtration D d (i + 1)
  let f := e.hom.hom
  have hf : Function.Injective f := (ModuleCat.mono_iff_injective e.hom).1 inferInstance
  let l := Submodule.equivMapOfInjective f hf U
  have h : (V.comap U.subtype).map l.toLinearMap =
      (V.map f).comap (U.map f).subtype := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · intro hz
      let x := l.symm z
      obtain ⟨y, hy, hzf⟩ := Submodule.mem_map.1 hz
      have he : f (x : totalH D d) = f y := by
        change (l x : T) = f y
        exact (congrArg Subtype.val (l.apply_symm_apply z)).trans hzf.symm
      exact ⟨x, show (x : totalH D d) ∈ V from by rw [hf he]; exact hy, l.apply_symm_apply z⟩
  exact (Submodule.Quotient.equiv _ _ l h).toModuleIso


end
end

section

variable {R : Type*} [CommRing R]

private abbrev cocycleClass (S : ShortComplex (ModuleCat R)) (x : S.X₂) (hx : S.g x = 0) :
    S.homology := S.homologyπ (S.cyclesMk x hx)

private lemma class_map {S T : ShortComplex (ModuleCat R)} (f : S ⟶ T)
    (x : S.X₂) (hx : S.g x = 0) (hy : T.g (f.τ₂ x) = 0) :
    ShortComplex.homologyMap f (cocycleClass S x hx) = cocycleClass T (f.τ₂ x) hy := by
  have h : ShortComplex.cyclesMap f (S.cyclesMk x hx) = T.cyclesMk (f.τ₂ x) hy := by
    apply (ModuleCat.mono_iff_injective T.iCycles).1 inferInstance
    change (ShortComplex.cyclesMap f ≫ T.iCycles) (S.cyclesMk x hx) = _
    rw [ShortComplex.cyclesMap_i]
    change f.τ₂ (S.iCycles (S.cyclesMk x hx)) = _
    have hS : S.iCycles (S.cyclesMk x hx) = x := S.i_cyclesMk x hx
    have hT : T.iCycles (T.cyclesMk (f.τ₂ x) hy) = f.τ₂ x := T.i_cyclesMk _ hy
    rw [hS, hT]
  change (S.homologyπ ≫ ShortComplex.homologyMap f) (S.cyclesMk x hx) = _
  rw [ShortComplex.homologyπ_naturality]
  exact congrArg (fun z => T.homologyπ z) h

private lemma cycles_map_zero {S T : ShortComplex (ModuleCat R)} (f : S ⟶ T)
    (x : S.X₂) (hx : S.g x = 0) : T.g (f.τ₂ x) = 0 := by
  change (f.τ₂ ≫ T.g) x = 0
  erw [f.comm₂₃]
  exact (congrArg (fun z => f.τ₃ z) hx).trans (LinearMap.map_zero _)

private lemma class_surj (S : ShortComplex (ModuleCat R)) (q : S.homology) :
    ∃ x hx, cocycleClass S x hx = q := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance q
  have hz : S.g (S.iCycles z) = 0 := by
    change (S.iCycles ≫ S.g) z = 0
    simp
  refine ⟨S.iCycles z, hz, congrArg (fun z => S.homologyπ z) ?_⟩
  apply (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
  exact S.i_cyclesMk _ _

private lemma singletonδ (D : Bi (A := ModuleCat R)) (i j : ℕ) :
    (singletonHIso D i j).hom ≫ adjacentδ D i j =
      HomologicalComplex.homologyMap (D.d i (i + 1)) j ≫
        (singletonHIso D (i + 1) j).hom := by
  let S := adjacentSES D i
  let n : ℤ := (i : ℤ) + j
  let e : ℤ := (↑(i + 1) : ℤ) + j
  have hn : ((i + j : ℕ) : ℤ) = n := by simp [n]
  have he : ((i + 1 + j : ℕ) : ℤ) = e := by simp [e]
  have hve : ((i + (j + 1) : ℕ) : ℤ) = e := by dsimp [e]; push_cast; omega
  have hne : n + 1 = e := by dsimp [n, e]; push_cast; omega
  let P := strip (-(↑(i + 1 + 1) : ℤ)) (-(i : ℤ))
  have hp : P i := by dsimp [P, strip]; push_cast; omega
  have hp' : P (i + 1) := by dsimp [P, strip]; push_cast; omega
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨x, hx, rfl⟩ := class_surj ((D.X i).sc j) q
  let y := (D.d i (i + 1)).f j x
  have hy : ((D.X (i + 1)).sc j).g y = 0 := by
    change (((D.d i (i + 1)).f j) ≫ (D.X (i + 1)).d j ((ComplexShape.up ℕ).next j)) x = 0
    have hx' : (D.X i).d j ((ComplexShape.up ℕ).next j) x = 0 := hx
    erw [(D.d i (i + 1)).comm]
    exact (congrArg (fun z => (D.d i (i + 1)).f ((ComplexShape.up ℕ).next j) z) hx').trans
      (LinearMap.map_zero _)
  have hxv : (D.X i).d j (j + 1) x = 0 := by
    have h : (D.X i).d j ((ComplexShape.up ℕ).next j) x = 0 := hx
    rw [CochainComplex.next] at h
    exact h
  let x₃ := singleAt D i j n hn x
  let x₂ := colAtInt D P hp j n hn x
  let x₁ := singleAt D (i + 1) j e he y
  have hx₃ : S.X₃.d n e x₃ = 0 := by
    change (singleAt D i j n hn ≫ (singleStrip D i).d n e) x = 0
    rw [singleAt_d D i j n e hn hve]
    change (colSign i j • ((D.X i).d j (j + 1) ≫ _)) x = 0
    change ((colSign i j : ℤˣ) • ((D.X i).d j (j + 1) ≫ _)) x = 0
    have hv : ((D.X i).d j (j + 1) ≫ singleAt D i (j + 1) e hve) x = 0 := by
      change singleAt D i (j + 1) e hve ((D.X i).d j (j + 1) x) = 0
      rw [hxv]
      exact LinearMap.map_zero _
    change ((colSign i j : ℤˣ) : ℤ) •
      ((D.X i).d j (j + 1) ≫ singleAt D i (j + 1) e hve) x = 0
    rw [hv, smul_zero]
  have hx₂ : S.g.f n x₂ = x₃ := by
    change (colAtInt D P hp j n hn ≫ _) x = _
    exact congrArg (fun f => f x)
      (colAtInt_map D (rightArrow.app (mk₂ (adjacentArrow₁ i) (adjacentArrow₂ i)))
        hp (singleStrip_mem i) j n hn)
  have hx₁ : S.f.f e x₁ = S.X₂.d n e x₂ := by
    change (singleAt D (i + 1) j e he ≫ _) y =
      (colAtInt D P hp j n hn ≫ (totInt.obj (window D P)).d n e) x
    rw [colAtInt_hv D P hp hp' j n e hn he hve]
    have h := colAtInt_map D (leftArrow.app (mk₂ (adjacentArrow₁ i) (adjacentArrow₂ i)))
      (singleStrip_mem (i + 1)) hp' j e he
    have h' : singleAt D (i + 1) j e he ≫ S.f.f e = colAtInt D P hp' j e he := h
    erw [h']
    change colAtInt D P hp' j e he y =
      colAtInt D P hp' j e he y +
        ((colSign i j : ℤˣ) : ℤ) • colAtInt D P hp (j + 1) e hve ((D.X i).d j (j + 1) x)
    rw [hxv, show colAtInt D P hp (j + 1) e hve 0 = 0 from LinearMap.map_zero _,
      smul_zero, add_zero]
  have hδ := (adjacentExact D i).δ_apply n e hne x₃ hx₃ x₂ hx₂ x₁ hx₁
    ((ComplexShape.up ℤ).next e) rfl
  have hnext : (ComplexShape.up ℤ).next n = e := (ComplexShape.up ℤ).next_eq' hne
  have class_eq {K : CochainComplex (ModuleCat R) ℤ} {k l : ℤ}
      (w : (ComplexShape.up ℤ).next k = l) (z : K.X k) (hz : K.d k l z = 0) :
      K.homologyπ k (K.cyclesMk z l w hz) = cocycleClass (K.sc k) z (by subst l; exact hz) := by
    subst l
    rfl
  change adjacentδ D i j (S.X₃.homologyπ n (S.X₃.cyclesMk x₃ e hnext hx₃)) =
    S.X₁.homologyπ e (S.X₁.cyclesMk x₁ _ rfl _) at hδ
  have hh₃ := class_eq hnext x₃ hx₃
  have hx₁zero : S.X₁.d e ((ComplexShape.up ℤ).next e) x₁ = 0 := by
    change (singleAt D (i + 1) j e he ≫ (singleStrip D (i + 1)).d e _) y = 0
    rw [singleAt_d D (i + 1) j e _ he (by rw [CochainComplex.next]; dsimp [e]; push_cast; omega)]
    have hyv : (D.X (i + 1)).d j (j + 1) y = 0 := by
      have h : (D.X (i + 1)).d j ((ComplexShape.up ℕ).next j) y = 0 := hy
      rw [CochainComplex.next] at h
      exact h
    change ((colSign (i + 1) j : ℤˣ) : ℤ) •
      singleAt D (i + 1) (j + 1) _ _ ((D.X (i + 1)).d j (j + 1) y) = 0
    rw [hyv, show singleAt D (i + 1) (j + 1) _ _ 0 = 0 from LinearMap.map_zero _, smul_zero]
  have hh₁ := class_eq (K := S.X₁) (k := e) rfl x₁ hx₁zero
  have hδ' := hδ
  change adjacentδ D i j (S.X₃.homologyπ n (S.X₃.cyclesMk x₃ e hnext hx₃)) =
    S.X₁.homologyπ e (S.X₁.cyclesMk x₁ _ rfl _) at hδ'
  erw [hh₃, hh₁] at hδ' 
  rw [singletonHIso_hom, singletonHIso_hom]
  change adjacentδ D i j (ShortComplex.homologyMap (singletonSCMap D i j) _) =
    ShortComplex.homologyMap (singletonSCMap D (i + 1) j)
      (ShortComplex.homologyMap (HomologicalComplex.shortComplexFunctor _ _ j |>.map
        (D.d i (i + 1))) _)
  let f := singletonSCMap D i j
  let g := singletonSCMap D (i + 1) j
  let h := (HomologicalComplex.shortComplexFunctor (ModuleCat R) (.up ℕ) j).map
    (D.d i (i + 1))
  have hf := class_map f x hx (cycles_map_zero f x hx)
  have hg := class_map g y hy (cycles_map_zero g y hy)
  have hh := class_map h x hx hy
  erw [hf, hh, hg]
  have class_congr {T : ShortComplex (ModuleCat R)} {a b : T.X₂}
      (hab : a = b) (ha : T.g a = 0) (hb : T.g b = 0) :
      cocycleClass T a ha = cocycleClass T b hb := by subst b; rfl
  have hleft :
      cocycleClass ((singleStrip D i).sc n) (f.τ₂ x) (cycles_map_zero f x hx) =
        cocycleClass ((singleStrip D i).sc n) x₃ (by
          change (singleStrip D i).d n ((ComplexShape.up ℤ).next n) x₃ = 0
          rw [hnext]
          exact hx₃) := by
    apply class_congr
    exact congrArg (fun f => f x) (singletonSCMap_τ₂ D i j)
  have hright :
      cocycleClass ((singleStrip D (i + 1)).sc e) (g.τ₂ y) (cycles_map_zero g y hy) =
        cocycleClass ((singleStrip D (i + 1)).sc e) x₁ hx₁zero := by
    apply class_congr
    exact congrArg (fun f => f y) (singletonSCMap_τ₂ D (i + 1) j)
  exact (congrArg (fun z => adjacentδ D i j z) hleft).trans (hδ'.trans hright.symm)

end

section

variable {R : Type*} [CommRing R]

private def firstColumnIso (D : Bi (A := ModuleCat R)) (i j : ℕ) :
    ((stripSequence D).page 1).X (i, j) ≅ (singleStrip D i).homology ((i : ℤ) + j) := by
  letI := stripHasSpectralSequence D
  exact (stripSpectralObject D).spectralSequenceFirstPageXIso columnCore
    (i, j) (-(↑(i + 1) : ℤ)) (-(i : ℤ)) (by
      change -(↑(i + 1) : ℤ) = -(i : ℤ) - 1
      push_cast
      omega) rfl ((i : ℤ) + j) rfl

private lemma firstColumnD (D : Bi (A := ModuleCat R)) (i j : ℕ) :
    ((stripSequence D).page 1).d (i, j) (i + 1, j) =
      (firstColumnIso D i j).hom ≫ adjacentδ D i j ≫ (firstColumnIso D (i + 1) j).inv := by
  letI := stripHasSpectralSequence D
  exact (stripSpectralObject D).spectralSequence_first_page_d_eq columnCore
    (i, j) (i + 1, j) (by constructor <;> simp)
    _ _ _ (by change -(↑(i + 1 + 1) : ℤ) = -(↑(i + 1) : ℤ) - 1; push_cast; omega)
    (by change -(↑(i + 1) : ℤ) = -(i : ℤ) - 1; push_cast; omega)
    rfl ((i : ℤ) + j) ((↑(i + 1) : ℤ) + j) rfl (by push_cast; omega)

private abbrev firstColHIso (D : Bi (A := ModuleCat R)) (i j : ℕ) :
    ((colHomology j).obj D).X i ≅ ((stripSequence D).page 1).X (i,j) :=
  singletonHIso D i j ≪≫ (firstColumnIso D i j).symm

private lemma firstColHIso_d (D : Bi (A := ModuleCat R)) (i j : ℕ) :
    (firstColHIso D i j).hom ≫ ((stripSequence D).page 1).d (i,j) (i+1,j) =
      ((colHomology j).obj D).d i (i+1) ≫ (firstColHIso D (i+1) j).hom := by
  change ((singletonHIso D i j).hom ≫ (firstColumnIso D i j).inv) ≫ _ =
    HomologicalComplex.homologyMap (D.d i (i+1)) j ≫
      (singletonHIso D (i+1) j).hom ≫ (firstColumnIso D (i+1) j).inv
  rw [firstColumnD, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, singletonδ, Category.assoc]

set_option maxHeartbeats 800000 in
private def firstColSCIso (D : Bi (A := ModuleCat R)) (i j : ℕ) :
    ((colHomology j).obj D).sc i ≅ ((stripSequence D).page 1).sc (i,j) := by
  let L := (colHomology j).obj D
  let M := (stripSequence D).page 1
  have h₁ : (pageShape 1).prev (i,j) = (i-1,j) := by
    cases i with
    | zero =>
      apply ComplexShape.prev_eq_self
      intro hk
      have hh := hk.1
      change (((pageShape 1).prev (0,j)).1 : ℤ) + 1 = 0 at hh
      omega
    | succ i => exact (pageShape 1).prev_eq' (by constructor <;> simp)
  have h₂ : (pageShape 1).next (i,j) = (i+1,j) :=
    (pageShape 1).next_eq' (by constructor <;> simp)
  have h₀ : (ComplexShape.up ℕ).prev i = i-1 := by
    cases i with
    | zero => exact CochainComplex.prev_nat_zero
    | succ i => exact CochainComplex.prev_nat_succ i
  refine L.isoSc' _ _ _ h₀ (CochainComplex.next ℕ i) ≪≫
    ShortComplex.isoMk (S₂ := M.sc' (i-1,j) (i,j) (i+1,j))
      (firstColHIso D (i-1) j) (firstColHIso D i j)
      (firstColHIso D (i+1) j) ?_ ?_ ≪≫
    (M.isoSc' _ _ _ h₁ h₂).symm
  · cases i with
    | zero =>
      change _ ≫ M.d (0,j) (0,j) = L.d 0 0 ≫ _
      rw [M.shape (0,j) (0,j), L.shape 0 0, comp_zero, zero_comp]
      · decide
      · intro h
        exact Int.one_ne_zero (by simpa using h.1)
    | succ i => exact firstColHIso_d D i j
  · exact firstColHIso_d D i j

private def secondPageIso (D : Bi (A := ModuleCat R)) (i j : ℕ) :
    ((skipFirstPage (stripSequence D)).page 2).X (i,j) ≅ ((colHomology j).obj D).homology i :=
  ((stripSequence D).iso 1 2 (i,j) rfl).symm ≪≫
    (ShortComplex.homologyFunctor _).mapIso (firstColSCIso D i j).symm

end


section

variable {R : Type*} [CommRing R]

private lemma pageX_eq_of_index_eq (D : Bi (A := ModuleCat R)) {r s : ℤ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (h : r = s) (x : ℕ × ℕ) :
    ((stripSequence D).page r hr).X x = ((stripSequence D).page s hs).X x := by
  subst s
  rfl

private lemma positiveRowZero (D : Bi (A := ModuleCat R))
    (h : ∀ j i : ℕ, 0 < j → IsZero ((D.X i).homology j)) (k : ℕ) :
    ∀ i j : ℕ, 0 < j → IsZero (((stripSequence D).page (2 + (k : ℤ)) (by omega)).X (i,j)) := by
  induction k with
  | zero =>
    intro i j hj
    exact (secondPageIso D i j).isZero_iff.mpr
      (ShortComplex.isZero_homology_of_isZero_X₂ _ (h j i hj))
  | succ k ih =>
    intro i j hj
    let E := stripSequence D
    let r : ℤ := 2 + (k : ℤ)
    let e := E.iso r (r+1) (i,j) rfl (by dsimp [r]; omega)
    have hz := e.isZero_iff.mp (ShortComplex.isZero_homology_of_isZero_X₂ _ (ih i j hj))
    have he : (2 : ℤ) + (↑(k+1) : ℤ) = r+1 := by dsimp [r]; push_cast; omega
    rw [pageX_eq_of_index_eq D (by omega) (by dsimp [r]; omega) he (i,j)]
    exact hz

private def bottomRowIso (D : Bi (A := ModuleCat R))
    (h : ∀ j i : ℕ, 0 < j → IsZero ((D.X i).homology j)) (i k : ℕ) :
    ((stripSequence D).page (2 + (k : ℤ)) (by omega)).X (i,0) ≅
      ((colHomology 0).obj D).homology i := by
  induction k with
  | zero => exact secondPageIso D i 0
  | succ k ih =>
    let E := stripSequence D
    let r : ℤ := 2 + (k : ℤ)
    let L := E.page r (by dsimp [r]; omega)
    let S := L.sc (i,0)
    have hf : S.f = 0 := by
      let q := (pageShape r).prev (i,0)
      change L.d q (i,0) = 0
      by_cases hq : (pageShape r).Rel q (i,0)
      · have hj : 0 < q.2 := by
          have hp := hq.2
          change (q.2 : ℤ) + (1 - r) = 0 at hp
          dsimp [r] at hp
          omega
        exact (positiveRowZero D h k q.1 q.2 hj).eq_of_src _ _
      · exact L.shape q (i,0) hq
    have hg : S.g = 0 := by
      apply L.shape
      intro hq
      have hp := hq.2
      change (0 : ℤ) + (1 - r) = _ at hp
      dsimp [r] at hp
      omega
    let e := E.iso r (r+1) (i,0) rfl (by dsimp [r]; omega)
    let e' := e.symm ≪≫ (ShortComplex.LeftHomologyData.ofZeros S hf hg).homologyIso ≪≫ ih
    have he : (2 : ℤ) + (↑(k+1) : ℤ) = r+1 := by dsimp [r]; push_cast; omega
    rw [pageX_eq_of_index_eq D (by omega) (by dsimp [r]; omega) he (i,0)]
    exact e'

private lemma filtration_eq_of_graded_zero (D : Bi (A := ModuleCat R)) (d i : ℕ)
    (h : IsZero (ModuleCat.of R (filtration D d i ⧸
      (filtration D d (i+1)).comap (filtration D d i).subtype))) :
    filtration D d i = filtration D d (i+1) := by
  apply le_antisymm _ (filtration_antitone D d (Nat.le_succ i))
  intro x hx
  let U := (filtration D d (i+1)).comap (filtration D d i).subtype
  change (⟨x, hx⟩ : filtration D d i) ∈ U
  apply (Submodule.Quotient.mk_eq_zero U).mp
  let f := ModuleCat.ofHom U.mkQ
  have hf : f = 0 := h.eq_of_tgt _ _
  exact congrArg (fun g : ModuleCat.of R (filtration D d i) ⟶ ModuleCat.of R (_ ⧸ U) =>
    g (⟨x, hx⟩ : filtration D d i)) hf

private def singleRowTotalIso (D : Bi (A := ModuleCat R))
    (h : ∀ j i : ℕ, 0 < j → IsZero ((D.X i).homology j)) (d : ℕ) :
    totalH D d ≅ ((colHomology 0).obj D).homology d := by
  let r : ℤ := 2 + (d : ℤ)
  have htop : ∀ i ≤ d, filtration D d i = ⊤ := by
    intro i
    induction i with
    | zero => intro _; exact filtration_zero D d
    | succ i ih =>
      intro hi
      let j := d-i
      have hd : i+j = d := by dsimp [j]; omega
      let e := stableImageFiltration D i j r (by dsimp [r]; omega)
        (by dsimp [r]; omega) (by dsimp [r, j]; omega)
      have hz := e.isZero_iff.mp (positiveRowZero D h d i j (by dsimp [j]; omega))
      rw [hd] at hz
      exact (filtration_eq_of_graded_zero D d i hz).symm.trans (ih (by omega))
  let e := stableImageFiltration D d 0 r (by dsimp [r]; omega)
    (by dsimp [r]; omega) (by dsimp [r]; omega)
  let U := filtration D d d
  let V := (filtration D d (d+1)).comap U.subtype
  have hv : V = ⊥ := by
    change (filtration D d (d+1)).comap U.subtype = ⊥
    rw [filtration_succ]
    ext x
    change x.val = 0 ↔ x = 0
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let e' : ModuleCat.of R (U ⧸ V) ≅ totalH D d :=
    ((Submodule.quotEquivOfEqBot V hv).trans
      ((LinearEquiv.ofEq _ _ (htop d le_rfl)).trans Submodule.topEquiv)).toModuleIso
  exact e'.symm ≪≫ e.symm ≪≫ bottomRowIso D h d d

end


private abbrev completedDouble (p n m : ℕ) : B p :=
  colimit (doubleDiagram p n m)

private abbrev rowDiagram (p n m : ℕ) := doubleDiagram p n m ⋙ flipBi p

private def flippedColimitIso (p n m : ℕ) :
    HomologicalComplex₂.flip (completedDouble p n m) ≅ colimit (rowDiagram p n m) := by
  letI : (flipBi p).IsEquivalence :=
    (HomologicalComplex₂.flipEquivalence (K p) (.up ℕ) (.up ℕ)).isEquivalence_functor
  exact preservesColimitIso (flipBi p) (doubleDiagram p n m)

private def completedRowsZeroIso (p n m : ℕ) :
    (colHomology 0).obj (HomologicalComplex₂.flip (completedDouble p n m)) ≅ baseComplex p n m :=
  (colHomology 0).mapIso (flippedColimitIso p n m) ≪≫
    (columnColimitIso (rowDiagram p n m) 0).symm ≪≫
    colim.mapIso (rowDiagramIso p n m).symm ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone ℕ _)

private lemma completedRowsAcyclic (p n m : ℕ) (i j : ℕ) (hi : 0 < i) :
    IsZero (((HomologicalComplex₂.flip (completedDouble p n m)).X j).homology i) := by
  let ev := HomologicalComplex.eval (C p) (.up ℕ) j
  let E := rowDiagram p n m ⋙ ev
  let H := HomologicalComplex.homologyFunctor (K p) (.up ℕ) i
  let e : (((HomologicalComplex₂.flip (completedDouble p n m)).X j).homology i) ≅
      colimit (E ⋙ H) :=
    H.mapIso (ev.mapIso (flippedColimitIso p n m) ≪≫
      preservesColimitIso ev (rowDiagram p n m)) ≪≫ homologyColimitIso E i
  apply e.isZero_iff.mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  apply colimit.hom_ext
  intro s
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  exact (rowCohomology_succ (p := p) (n := n) (m := m) s j k).eq_of_src _ _

private def abutmentIso (p n m d : ℕ) :
    totalH (completedDouble p n m) d ≅ abutment p n m d :=
  towerFlipIso _ d ≪≫ singleRowTotalIso _ (completedRowsAcyclic p n m) d ≪≫
    (HomologicalComplex.homologyFunctor _ (.up ℕ) d).mapIso (completedRowsZeroIso p n m)

private def continuousTermIso (p n m i j : ℕ) :
    ((colHomology j).obj (completedDouble p n m)).homology i ≅
      continuousCohomologyTerm p n m i j :=
  (HomologicalComplex.homologyFunctor _ (.up ℕ) i).mapIso
    ((columnColimitIso (doubleDiagram p n m) j).symm ≪≫ colim.mapIso (levelDiagramIso p n m j))

end
end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_488801.main := by
  intro p n m hp
  let D := completedDouble p n m
  refine ⟨skipFirstPage (stripSequence D),
    fun i j => ⟨secondPageIso D i j ≪≫ continuousTermIso p n m i j⟩, ?_⟩
  let e (d : ℕ) := abutmentIso p n m d
  exact ⟨fun d => transportedFiltration D (e d),
    fun d => transportedFiltration_antitone D (e d),
    fun d => transportedFiltration_bounds D (e d),
    fun i j r hr hi hj => ⟨stableImageFiltration D i j r hr hi hj ≪≫
      transportedQuotientIso D (e (i+j)) i⟩⟩
