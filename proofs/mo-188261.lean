import OMAStatements.S_mo_188261

namespace OMA.Mo188261

open CategoryTheory CategoryTheory.Limits Opposite Simplicial MonoidalCategory
open OMA.S_mo_188261

universe u

variable {C : Type u} [SmallCategory C]

private def act (F : C ⥤ Type u) {c : C} (x : F.obj c) :
    Under c ⥤ F.Elements where
  obj a := ⟨a.right, F.map a.hom x⟩
  map {a b} f := ⟨f.right, by rw [← F.map_comp_apply, Under.w]⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

private lemma elemHomHEq {F : C ⥤ Type u} {a b a' b' : F.Elements}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
    (h : HEq f.val g.val) : HEq f g := by
  subst a'
  subst b'
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

private lemma act_change {F G : C ⥤ Type u} (φ : F ⟶ G) {c : C} (x : F.obj c) :
    act F x ⋙ φ.mapElements = act G (φ.app c x) := by
  have H (a : Under c) : (act F x ⋙ φ.mapElements).obj a =
      (act G (φ.app c x)).obj a := by
    exact congrArg (fun y => (⟨a.right, y⟩ : G.Elements)) (φ.naturality_apply a.hom x)
  apply Functor.hext H
  intro a b f
  apply elemHomHEq (H a) (H b)
  rfl

private lemma act_base (F : C ⥤ Type u) {c d : C} (g : c ⟶ d) (x : F.obj c) :
    Under.map g ⋙ act F x = act F (F.map g x) := by
  have H (a : Under d) : (Under.map g ⋙ act F x).obj a =
      (act F (F.map g x)).obj a := by
    exact congrArg (fun y => (⟨a.right, y⟩ : F.Elements)) (F.map_comp_apply g a.hom x)
  apply Functor.hext H
  intro a b f
  apply elemHomHEq (H a) (H b)
  rfl

private def root {n : ℕ} (v : ComposableArrows C n) :
    ComposableArrows (Under (v.obj 0)) n :=
  Under.lift v
    { app i := v.map (homOfLE (Fin.zero_le i))
      naturality i j f := by
        change 𝟙 _ ≫ v.map (homOfLE _) = v.map (homOfLE _) ≫ v.map f
        rw [Category.id_comp, ← v.map_comp]
        rfl }

private lemma root_act {F : C ⥤ Type u} {n : ℕ}
    (w : ComposableArrows F.Elements n) :
    root (w ⋙ CategoryOfElements.π F) ⋙ act F (w.obj 0).snd = w := by
  have H (i : Fin (n + 1)) :
      (root (w ⋙ CategoryOfElements.π F) ⋙ act F (w.obj 0).snd).obj i = w.obj i := by
    exact congrArg (fun y => (⟨(w.obj i).fst, y⟩ : F.Elements))
      (w.map (homOfLE (Fin.zero_le i))).property
  apply Functor.hext H
  intro i j f
  apply elemHomHEq (H i) (H j)
  rfl

private lemma underMk_eta {c : C} (a : Under c) : Under.mk a.hom = a := by
  obtain ⟨⟨⟩, r, h⟩ := a
  rfl

private lemma underHomHEq {c : C} {a b a' b' : Under c}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
    (h : HEq f.right g.right) : HEq f g := by
  subst a'
  subst b'
  exact heq_of_eq (Under.UnderMorphism.ext (eq_of_heq h))

private lemma root_under {n : ℕ} {c : C} (v : ComposableArrows (Under c) n) :
    root (v ⋙ Under.forget c) ⋙ Under.map (v.obj 0).hom = v := by
  have H (i : Fin (n + 1)) :
      (root (v ⋙ Under.forget c) ⋙ Under.map (v.obj 0).hom).obj i = v.obj i := by
    exact (congrArg Under.mk (Under.w (v.map (homOfLE (Fin.zero_le i))))).trans
      (underMk_eta (v.obj i))
  apply Functor.hext H
  intro i j f
  apply underHomHEq (H i) (H j)
  rfl

private abbrev D (X : C ⥤ SSet.{u}) := diagonal (grothendieckNerves X)
private noncomputable abbrev H (X : C ⥤ SSet.{u}) := coend (homotopyColimitKernel X)
private noncomputable abbrev K (X : C ⥤ SSet.{u}) := homotopyColimitKernel X

private def send (X : C ⥤ SSet.{u}) (c : C) :
    ((K X).obj (op c)).obj c ⟶ D X where
  app n := ↾fun p => p.1 ⋙ act (X.flip.obj n) p.2
  naturality n m f := by
    ext p
    obtain ⟨v, x⟩ := p
    let T := (SimplexCategory.toCat.map f.unop).toFunctor
    change v.whiskerLeft T ⋙ act (X.flip.obj m) ((X.flip.map f).app c x) =
      ComposableArrows.whiskerLeft ((v ⋙ act (X.flip.obj n) x) ⋙ (X.flip.map f).mapElements) T
    exact (congrArg (fun L => v.whiskerLeft T ⋙ L) (act_change (X.flip.map f) x)).symm

private lemma send_condition (X : C ⥤ SSet.{u}) {c d : C} (g : c ⟶ d) :
    ((K X).map g.op).app c ≫ send X c = ((K X).obj (op d)).map g ≫ send X d := by
  apply NatTrans.ext
  funext n
  ext p
  obtain ⟨v, x⟩ := p
  change (v ⋙ Under.map g) ⋙ act (X.flip.obj n) x =
    v ⋙ act (X.flip.obj n) ((X.flip.obj n).map g x)
  exact congrArg (fun L => v ⋙ L) (act_base (X.flip.obj n) g x)

private noncomputable def compare (X : C ⥤ SSet.{u}) : H X ⟶ D X :=
  coend.desc (send X) (fun _ _ g => send_condition X g)

private lemma compare_ι (X : C ⥤ SSet.{u}) (c : C) :
    coend.ι (K X) c ≫ compare X = send X c :=
  coend.ι_desc _ _ c

private lemma compare_ι_apply (X : C ⥤ SSet.{u}) (c : C) (n : simplexIndex)
    (p : (((K X).obj (op c)).obj c).obj n) :
    (compare X).app n ((coend.ι (K X) c).app n p) = (send X c).app n p :=
  congrArg (fun t => t.app n p) (compare_ι X c)

private lemma gen_condition (X : C ⥤ SSet.{u}) {c d : C} (g : c ⟶ d)
    (n : simplexIndex) (v : ComposableArrows (Under d) n.unop.len) (x : (X.flip.obj n).obj c) :
    (coend.ι (K X) c).app n (v ⋙ Under.map g, x) =
      (coend.ι (K X) d).app n (v, (X.flip.obj n).map g x) := by
  let p : (((K X).obj (op d)).obj c).obj n := (v, x)
  exact congrArg (fun t => t.app n p) (coend.condition (K X) g)

private noncomputable def recover (X : C ⥤ SSet.{u}) (n : simplexIndex)
    (w : (D X).obj n) : (H X).obj n :=
  let v : ComposableArrows (X.flip.obj n).Elements n.unop.len := w
  (coend.ι (K X) (v.obj 0).fst).app n
    (root (v ⋙ CategoryOfElements.π (X.flip.obj n)), (v.obj 0).snd)

private lemma compare_recover (X : C ⥤ SSet.{u}) (n : simplexIndex) :
    Function.RightInverse (recover X n) ((compare X).app n) := by
  intro w
  let v : ComposableArrows (X.flip.obj n).Elements n.unop.len := w
  change (compare X).app n ((coend.ι (K X) (v.obj 0).fst).app n
    (root (v ⋙ CategoryOfElements.π (X.flip.obj n)), (v.obj 0).snd)) = w
  exact (compare_ι_apply X (v.obj 0).fst n
    (root (v ⋙ CategoryOfElements.π (X.flip.obj n)), (v.obj 0).snd)).trans (root_act v)

private lemma recover_generator (X : C ⥤ SSet.{u}) (n : simplexIndex) (c : C)
    (p : (((K X).obj (op c)).obj c).obj n) :
    recover X n ((compare X).app n ((coend.ι (K X) c).app n p)) =
      (coend.ι (K X) c).app n p := by
  rw [compare_ι_apply]
  obtain ⟨v, x⟩ := p
  change (coend.ι (K X) (v.obj 0).right).app n
    (root (v ⋙ Under.forget c), (X.flip.obj n).map (v.obj 0).hom x) =
      (coend.ι (K X) c).app n (v, x)
  exact (gen_condition X (v.obj 0).hom n (root (v ⋙ Under.forget c)) x).symm.trans
    (congrArg (fun z : ComposableArrows (Under c) n.unop.len =>
      (coend.ι (K X) c).app n (z, x)) (root_under v))

private lemma generators (X : C ⥤ SSet.{u}) (n : simplexIndex) (x : (H X).obj n) :
    ∃ c p, (coend.ι (K X) c).app n p = x := by
  let F := (multispanIndexCoend (K X)).multispan
  let E := SSet.evaluation.obj n
  obtain ⟨j, p, hp⟩ :=
    Types.jointly_surjective_of_isColimit (isColimitOfPreserves E (colimit.isColimit F)) x
  cases j with
  | left a =>
    let f : WalkingMultispan.left a ⟶ WalkingMultispan.right _ := WalkingMultispan.Hom.fst a
    refine ⟨_, (F.map f).app n p, ?_⟩
    exact (congrArg (fun t => t.app n p) (colimit.w F f)).trans hp
  | right a => exact ⟨a, p, hp⟩

private noncomputable instance compareIsIso (X : C ⥤ SSet.{u}) : IsIso (compare X) := by
  have : ∀ n, IsIso ((compare X).app n) := by
    intro n
    apply (isIso_iff_bijective _).mpr
    refine ⟨?_, (compare_recover X n).surjective⟩
    apply Function.LeftInverse.injective (g := recover X n)
    intro x
    obtain ⟨c, p, rfl⟩ := generators X n x
    exact recover_generator X n c p
  exact NatIso.isIso_of_isIso_app _

private abbrev Z (X : C ⥤ SSet.{u}) := (grothendieckNerves X).obj (op ⦋0⦌)

private lemma vertex_map (X : C ⥤ SSet.{u}) {n m : simplexIndex} (f : n ⟶ m) :
    (grothendieckNerves (vertices X)).map f = 𝟙 (Z X) := by
  let E := Functor.elementsFunctor (C := C) ⋙ nerveFunctor
  have h : (vertices X).flip.map f = 𝟙 (X.flip.obj (op ⦋0⦌)) := rfl
  exact (congrArg (fun t => E.map t) h).trans (E.map_id _)

private lemma vertex_diag_map (X : C ⥤ SSet.{u}) {n m : simplexIndex} (f : n ⟶ m) :
    (D (vertices X)).map f = (Z X).map f :=
  (congrArg (fun t : Z X ⟶ Z X => t.app n ≫ (Z X).map f) (vertex_map X f)).trans
    (Category.id_comp _)

private def vertexIso (X : C ⥤ SSet.{u}) : D (vertices X) ≅ Z X :=
  NatIso.ofComponents (fun n => Iso.refl ((Z X).obj n)) (by
    intro n m f
    change (D (vertices X)).map f ≫ 𝟙 _ = 𝟙 _ ≫ (Z X).map f
    exact (Category.comp_id _).trans ((vertex_diag_map X f).trans (Category.id_comp _).symm))

private lemma map_ι {X Y : C ⥤ SSet.{u}} (f : X ⟶ Y) (c : C) :
    coend.ι (K X) c ≫ homotopyColimitMap f =
    ((curriedTensor SSet.{u}).obj (underNerves.obj (op c))).map (f.app c) ≫ coend.ι (K Y) c :=
  coend.ι_map _ c

private lemma send_vertex (X : C ⥤ SSet.{u}) (c : C) :
    ((curriedTensor SSet.{u}).obj (underNerves.obj (op c))).map ((includeVertices X).app c) ≫
        send X c =
      (send (vertices X) c ≫ (vertexIso X).hom) ≫ diagonalComparison X := by
  apply NatTrans.ext
  funext n
  ext p
  obtain ⟨v, x⟩ := p
  let φ := X.flip.map (fromZero n)
  change v ⋙ act (X.flip.obj n) (φ.app c x) =
    (v ⋙ act (X.flip.obj (op ⦋0⦌)) x) ⋙ φ.mapElements
  exact (congrArg (fun L => v ⋙ L) (act_change φ x)).symm

private lemma comparison_square (X : C ⥤ SSet.{u}) :
    homotopyColimitMap (includeVertices X) ≫ compare X =
      (compare (vertices X) ≫ (vertexIso X).hom) ≫ diagonalComparison X := by
  apply coend.hom_ext
  intro c
  let i := coend.ι (K (vertices X)) c
  let j := coend.ι (K X) c
  let f : H (vertices X) ⟶ H X := homotopyColimitMap (includeVertices X)
  let g : ((K (vertices X)).obj (op c)).obj c ⟶ ((K X).obj (op c)).obj c :=
    ((curriedTensor SSet.{u}).obj (underNerves.obj (op c))).map ((includeVertices X).app c)
  have e : i ≫ f = g ≫ j := map_ι (includeVertices X) c
  have q : g ≫ send X c =
      (send (vertices X) c ≫ (vertexIso X).hom) ≫ diagonalComparison X :=
    send_vertex X c
  have l : i ≫ (f ≫ compare X) = g ≫ send X c := by
    rw [← Category.assoc, e, Category.assoc, compare_ι]
  have r : i ≫ (compare (vertices X) ≫ (vertexIso X).hom) ≫ diagonalComparison X =
      (send (vertices X) c ≫ (vertexIso X).hom) ≫ diagonalComparison X := by
    simp only [← Category.assoc, compare_ι, i]
  exact l.trans (q.trans r.symm)

private lemma path_comp {A B D : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    pathComponentsMap (f ≫ g) = pathComponentsMap g ∘ pathComponentsMap f := by
  funext p
  exact ZerothHomotopy.rec (fun _ => rfl) p

private lemma path_id (A : TopCat.{u}) : pathComponentsMap (𝟙 A) = id := by
  funext p
  exact ZerothHomotopy.rec (fun _ => rfl) p

private lemma based_comp {A B D : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ D) (n : ℕ) (x : A) :
    basedHomotopyGroupMap (f ≫ g) n x =
      basedHomotopyGroupMap g n (f x) ∘ basedHomotopyGroupMap f n x := by
  funext p
  exact Quotient.inductionOn p (fun _ => rfl)

private lemma based_id (A : TopCat.{u}) (n : ℕ) (x : A) :
    basedHomotopyGroupMap (𝟙 A) n x = id := by
  funext p
  exact Quotient.inductionOn p (fun _ => rfl)

private lemma based_id_bijective (A : TopCat.{u}) (f : A ⟶ A) (hf : f = 𝟙 A)
    (n : ℕ) (x : A) : Function.Bijective (basedHomotopyGroupMap f n x) := by
  subst f
  rw [based_id]
  exact Function.bijective_id

private lemma path_iso {A B : TopCat.{u}} (e : A ≅ B) :
    Function.Bijective (pathComponentsMap e.hom) := by
  constructor
  · apply Function.Injective.of_comp (f := pathComponentsMap e.inv)
    rw [← path_comp, e.hom_inv_id, path_id]
    exact Function.injective_id
  · apply Function.Surjective.of_comp (g := pathComponentsMap e.inv)
    rw [← path_comp, e.inv_hom_id, path_id]
    exact Function.surjective_id

private lemma based_iso {A B : TopCat.{u}} (e : A ≅ B) (n : ℕ) (x : A) :
    Function.Bijective (basedHomotopyGroupMap e.hom n x) := by
  constructor
  · have h := (based_id_bijective A _ e.hom_inv_id n x).injective
    rw [based_comp] at h
    exact h.of_comp
  · have h := (based_id_bijective B _ e.inv_hom_id n (e.hom x)).surjective
    rw [based_comp] at h
    have hx : e.inv (e.hom x) = x := congrArg (fun t : A ⟶ A => t x) e.hom_inv_id
    exact hx ▸ h.of_comp

private def Weak {A B : TopCat.{u}} (f : A ⟶ B) : Prop :=
  Function.Bijective (pathComponentsMap f) ∧
    ∀ (n : ℕ) (_ : 0 < n) (x : A), Function.Bijective (basedHomotopyGroupMap f n x)

private lemma weak_map_comp {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    isWeakEquivalence (f ≫ g) ↔ Weak (SSet.toTop.map f ≫ SSet.toTop.map g) :=
  Iff.of_eq (congrArg Weak (SSet.toTop.map_comp f g))

private lemma weak_post {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) [IsIso g] :
    isWeakEquivalence (f ≫ g) ↔ isWeakEquivalence f := by
  let e := SSet.toTop.mapIso (asIso g)
  refine (weak_map_comp f g).trans ?_
  change Weak (SSet.toTop.map f ≫ SSet.toTop.map g) ↔ Weak (SSet.toTop.map f)
  unfold Weak
  simp only [path_comp, based_comp]
  exact and_congr
    ((path_iso e).of_comp_iff' _)
    (forall_congr' (fun n => forall_congr' (fun _ => forall_congr' (fun x =>
      (based_iso e n (SSet.toTop.map f x)).of_comp_iff' _))))

private lemma weak_pre {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) [IsIso f] :
    isWeakEquivalence (f ≫ g) ↔ isWeakEquivalence g := by
  let e := SSet.toTop.mapIso (asIso f)
  refine (weak_map_comp f g).trans ?_
  change Weak (SSet.toTop.map f ≫ SSet.toTop.map g) ↔ Weak (SSet.toTop.map g)
  unfold Weak
  simp only [path_comp, based_comp]
  refine and_congr (Function.Bijective.of_comp_iff _ (path_iso e)) ?_
  constructor
  · intro h n hn y
    let x := e.inv y
    have hxy : e.hom x = y := congrArg (fun t : SSet.toTop.obj B ⟶ SSet.toTop.obj B => t y)
      e.inv_hom_id
    exact hxy ▸ (Function.Bijective.of_comp_iff _ (based_iso e n x)).mp (h n hn x)
  · intro h n hn x
    exact (h n hn (e.hom x)).comp (based_iso e n x)

end OMA.Mo188261

open CategoryTheory
open OMA.S_mo_188261 OMA.Mo188261

theorem OMA.solution : type_of% @OMA.S_mo_188261.main := by
  intro C hC X _
  let f : H (vertices X) ⟶ H X := homotopyColimitMap (includeVertices X)
  let g := diagonalComparison X
  let a := compare (vertices X) ≫ (vertexIso X).hom
  let b := compare X
  have h : f ≫ b = a ≫ g := comparison_square X
  exact (weak_post f b).symm.trans
    ((Iff.of_eq (congrArg (fun t : H (vertices X) ⟶ D X => isWeakEquivalence t) h)).trans
      (weak_pre a g))
