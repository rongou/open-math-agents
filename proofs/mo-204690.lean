import OMAStatements.S_mo_204690
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves

/-!
Crux (DHKS, colimit part of the virtually cofibrant diagram theorem):
For every pair of model categories M and N with small limits and colimits
and both model-category functorial factorizations, every small category I,
and every left Quillen functor F : M ⥤ N, there are classes GM of I-diagrams
in M and GN of I-diagrams in N, endofunctors RM and RN of the respective
diagram categories, and natural transformations rM : RM ⟶ 𝟭 _ and
rN : RN ⟶ 𝟭 _. For each C ∈ {M,N}, every I-diagram X and every i : I,
RC X is in GC and (rC.app X).app i is a weak equivalence. For all diagrams
A,B in GC and every pointwise weak equivalence f : A ⟶ B, colim.map f
is a weak equivalence. For each A in GC and every i : I, A.obj i and colimit A are cofibrant. For
every A in GM, A ⋙ F is in GN.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite
open OMA.S_mo_204690

universe w u₁ u₂ v u

private abbrev diagramWeak (I : Type w) (C : Type u) [SmallCategory I]
    [Category.{v} C] [ModelCategory C] :=
  (weakEquivalences C).functorCategory I

private structure ColimitDeformation (I : Type w) (C : Type u) [SmallCategory I]
    [Category.{v} C] [ModelCategory C] [HasColimitsOfShape I C] where
  good : (I ⥤ C) → Prop
  replace : (I ⥤ C) ⥤ (I ⥤ C)
  comparison : replace ⟶ 𝟭 _
  good_replace (X : I ⥤ C) : good (replace.obj X)
  comparison_weak (X : I ⥤ C) : diagramWeak I C (comparison.app X)
  colim_weak {A B : I ⥤ C} (hA : good A) (hB : good B)
    (f : A ⟶ B) (hf : diagramWeak I C f) : WeakEquivalence (colim.map f)
  obj_cofibrant [HasInitial C] {X : I ⥤ C} (hX : good X) (i : I) : IsCofibrant (X.obj i)
  colim_cofibrant [HasInitial C] {X : I ⥤ C} (hX : good X) :
    IsCofibrant (colimit X)


private lemma leftQuillen_map_weak {M : Type u₁} {N : Type u₂}
    [Category.{w} M] [Category.{w} N] [ModelCategory M] [ModelCategory N]
    [HasFiniteColimits M] (F : M ⥤ N) (hF : IsLeftQuillen F)
    {A B : M} [IsCofibrant A] [IsCofibrant B] (f : A ⟶ B)
    [WeakEquivalence f] : WeakEquivalence (F.map f) := by
  let factor := (Classical.choice (inferInstance : Nonempty (CofibrantBrownFactorization f)))
  have trivial_map {X Y : M} (g : X ⟶ Y) [Cofibration g] [WeakEquivalence g] :
      WeakEquivalence (F.map g) :=
    ((mem_trivialCofibrations_iff _).1 (hF.2.2 g
      ((mem_trivialCofibrations_iff _).2 ⟨inferInstance, inferInstance⟩))).2
  have hi : Cofibration factor.i := (cofibration_iff _).2 factor.hi
  haveI : WeakEquivalence (F.map factor.s) := trivial_map factor.s
  haveI : WeakEquivalence (F.map factor.p) :=
    weakEquivalence_of_precomp_of_fac (by rw [← F.map_comp, factor.s_p, F.map_id])
  haveI : WeakEquivalence (F.map factor.i) := trivial_map factor.i
  rw [← factor.fac, F.map_comp]
  infer_instance


private structure Fat (I : Type w) [SmallCategory I] where
  fst : ℕ
  snd : ComposableArrows Iᵒᵖ fst


namespace Fat

variable {I : Type w} [SmallCategory I]

private abbrev degree (x : Fat I) := x.1

private def reindex {m n : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) : Fin (m+1) ⥤ Fin (n+1) :=
  e.toOrderHom.monotone.functor

private abbrev hom (x y : Fat I) :=
  ULift.{w} { e : Fin (x.degree+1) ↪o Fin (y.degree+1) // (reindex e) ⋙ y.2 = x.2 }

private lemma whisker_id (x : Fat I) : reindex (RelEmbedding.refl _) ⋙ x.2 = x.2 := by
  apply CategoryTheory.Functor.ext
  · intro i j f
    have h : (reindex (RelEmbedding.refl (fun a b : Fin (x.degree+1) => a ≤ b))).map f = f :=
      Subsingleton.elim _ _
    change x.2.map ((reindex (RelEmbedding.refl (fun a b : Fin (x.degree+1) => a ≤ b))).map f) =
      eqToHom (rfl : x.2.obj i = x.2.obj i) ≫ x.2.map f ≫
        eqToHom (rfl : x.2.obj j = x.2.obj j)
    rw [h]
    simp <;> rfl

private instance : SmallCategory (Fat I) where
  Hom := hom
  id x := ⟨⟨RelEmbedding.refl _, whisker_id x⟩⟩
  comp {x y z} f g :=
    ⟨⟨f.down.val.trans g.down.val, by
      have h : reindex (f.down.val.trans g.down.val) = reindex f.down.val ⋙ reindex g.down.val := rfl
      rw [h, Functor.assoc, g.down.property, f.down.property]⟩⟩
  id_comp _ := by apply ULift.ext; apply Subtype.ext; rfl
  comp_id _ := by apply ULift.ext; apply Subtype.ext; rfl
  assoc _ _ _ := by apply ULift.ext; apply Subtype.ext; rfl

private theorem degree_le {x y : Fat I} (f : x ⟶ y) : x.degree ≤ y.degree := by
  have h := Fintype.card_le_of_injective (f.down.val : Fin _ → Fin _) f.down.val.injective
  simp only [Fintype.card_fin] at h
  omega

private theorem embedding_refl {n : ℕ} (e : Fin n ↪o Fin n) : e = RelEmbedding.refl _ := by
  apply DFunLike.ext
  intro i
  exact DFunLike.congr_fun (OrderHom.eq_id_of_injective e.toOrderHom e.injective) i

private theorem eq_of_degree_le {x y : Fat I} (f : x ⟶ y) (h : y.degree ≤ x.degree) :
    x = y := by
  obtain ⟨m,A⟩ := x
  obtain ⟨n,B⟩ := y
  have eq : m = n := le_antisymm (degree_le f) h
  subst n
  have hf : f.down.val = RelEmbedding.refl _ := embedding_refl _
  have hxy := f.down.property
  rw [hf] at hxy
  change reindex (RelEmbedding.refl _) ⋙ B = A at hxy
  have he : B = A := (whisker_id (⟨m,B⟩ : Fat I)).symm.trans hxy
  subst B
  rfl

private theorem eq_id {x : Fat I} (f : x ⟶ x) : f = 𝟙 x :=
  by apply ULift.ext; apply Subtype.ext; exact embedding_refl _

private lemma obj_eq {x y : Fat I} (f : x ⟶ y) (a : Fin (x.degree+1)) :
    y.2.obj (f.down.val a) = x.2.obj a :=
  congrArg (fun k : ComposableArrows Iᵒᵖ x.degree => k.obj a) f.down.property

private lemma map_eq {x y : Fat I} (f : x ⟶ y) {a b : Fin (x.degree+1)} (h : a ≤ b) :
    y.2.map (homOfLE (f.down.val.monotone h)) ≫ eqToHom (obj_eq f b) =
      eqToHom (obj_eq f a) ≫ x.2.map (homOfLE h) := by
  let t : reindex f.down.val ⋙ y.2 ⟶ x.2 := eqToHom f.down.property
  have ht (i : Fin (x.degree+1)) : t.app i = eqToHom (obj_eq f i) := by
    exact eqToHom_app f.down.property i
  have nat := t.naturality (homOfLE h)
  rw [ht, ht] at nat
  exact nat

private def endpoint : Fat I ⥤ I where
  obj x := x.2.left.unop
  map {x y} f :=
    (y.2.map (homOfLE (Fin.zero_le (f.down.val 0))) ≫ eqToHom (obj_eq f 0)).unop
  map_id x := by
    apply Quiver.Hom.op_inj
    change x.2.map (homOfLE (Fin.zero_le (0 : Fin (x.degree+1)))) ≫
      eqToHom (show x.2.obj 0 = x.2.obj 0 from rfl) = 𝟙 _
    rw [show (homOfLE (Fin.zero_le (0 : Fin (x.degree+1)))) =
      𝟙 (0 : Fin (x.degree+1)) from Subsingleton.elim _ _, x.2.map_id]
    simp
  map_comp {x y z} f g := by
    apply Quiver.Hom.op_inj
    change z.2.map _ ≫ _ = (z.2.map _ ≫ eqToHom (obj_eq g 0)) ≫
      (y.2.map _ ≫ eqToHom (obj_eq f 0))
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (obj_eq g 0)), ← map_eq g (Fin.zero_le (f.down.val 0))]
    simp only [Category.assoc, ← z.2.map_comp, eqToHom_trans]
    rw [← Category.assoc, ← z.2.map_comp]
    rfl

private def vertex (i : I) : Fat I :=
  ⟨0, (Functor.const (Fin (0+1))).obj (op i)⟩

private theorem vertex_endpoint (i : I) : endpoint.obj (vertex i) = i := rfl

end Fat

namespace Fat

variable {I : Type w} [SmallCategory I]

private abbrev Over (i : I) := CostructuredArrow (endpoint : Fat I ⥤ I) i

private abbrev overVertex (i : I) : Over i :=
  CostructuredArrow.mk (S := endpoint) (Y := vertex i) (𝟙 i)

private def insertEmb {m n : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) :
    Fin (m+2) ↪o Fin (n+2) :=
  OrderEmbedding.ofStrictMono (Fin.cases 0 (fun x => (e x).succ)) (by
    intro a
    refine Fin.cases ?_ (fun a' => ?_) a
    · intro b
      refine Fin.cases ?_ (fun b' _ => Fin.succ_pos _) b
      exact fun h => (lt_irrefl 0 h).elim
    · intro b
      refine Fin.cases ?_ (fun b' h => ?_) b
      · exact fun h => (Fin.not_lt_zero _ h).elim
      · exact Fin.succ_lt_succ_iff.2 (e.strictMono (Fin.succ_lt_succ_iff.1 h)))

private abbrev appendObj {i : I} (a : Over i) : Fat I :=
  ⟨a.left.1+1, a.left.2.precomp a.hom.op⟩

private lemma append_map_zero_succ {i : I} (a : Over i) (x : Fin (a.left.1+1)) :
    (appendObj a).2.map (homOfLE (Fin.zero_le x.succ)) =
      a.hom.op ≫ a.left.2.map (homOfLE (Fin.zero_le x)) := by
  have h₁ : (0 : Fin (a.left.1+2)) ≤ (0 : Fin (a.left.1+1)).succ := Fin.zero_le _
  have h₂ : (0 : Fin (a.left.1+1)).succ ≤ x.succ := Fin.succ_le_succ_iff.2 (Fin.zero_le _)
  change (a.left.2.precomp a.hom.op).map (homOfLE (Fin.zero_le x.succ)) = _
  rw [← homOfLE_comp h₁ h₂, CategoryTheory.Functor.map_comp]
  rfl

private lemma insert_reindex {i : I} {a b : Over i} (f : a ⟶ b) :
    reindex (insertEmb f.left.down.val) ⋙ (appendObj b).2 = (appendObj a).2 := by
  have h : (show ComposableArrows Iᵒᵖ (a.left.1+1) from
      reindex (insertEmb f.left.down.val) ⋙ (appendObj b).2).δ₀ =
      (appendObj a).2.δ₀ := f.left.down.property
  refine ComposableArrows.ext_succ (F := reindex (insertEmb f.left.down.val) ⋙ (appendObj b).2)
    (G := (appendObj a).2) rfl h ?_
  have hw := congrArg Quiver.Hom.op (CostructuredArrow.w f)
  change b.hom.op ≫ (b.left.2.map (homOfLE (Fin.zero_le (f.left.down.val 0))) ≫
    eqToHom (obj_eq f.left 0)) = a.hom.op at hw
  change (appendObj b).2.map (homOfLE (Fin.zero_le (f.left.down.val 0).succ)) =
    𝟙 _ ≫ a.hom.op ≫ eqToHom (Functor.congr_obj h.symm 0)
  rw [append_map_zero_succ, Category.id_comp, ← hw]
  erw [Category.assoc (b.hom.op), Category.assoc (b.left.2.map _), eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  rfl

private def appendMap {i : I} {a b : Over i} (f : a ⟶ b) : appendObj a ⟶ appendObj b :=
  ⟨⟨insertEmb f.left.down.val, insert_reindex f⟩⟩

private lemma hom_ext {a b : Fat I} (f g : a ⟶ b)
    (h : ∀ k, f.down.val k = g.down.val k) : f = g := by
  apply ULift.ext
  apply Subtype.ext
  exact DFunLike.ext _ _ h

private lemma endpoint_appendMap {i : I} {a b : Over i} (f : a ⟶ b) :
    endpoint.map (appendMap f) = 𝟙 i := by
  apply Quiver.Hom.op_inj
  have h : homOfLE (Fin.zero_le (0 : Fin (b.left.1+2))) = 𝟙 _ := Subsingleton.elim _ _
  change (appendObj b).2.map (homOfLE (Fin.zero_le (0 : Fin (b.left.1+2)))) ≫
    eqToHom (rfl : op i = op i) = 𝟙 (op i)
  erw [h, CategoryTheory.Functor.map_id, eqToHom_refl, Category.id_comp]
  rfl

private def appendOver (i : I) : Over i ⥤ Over i where
  obj a := CostructuredArrow.mk (S := endpoint) (Y := appendObj a) (𝟙 i)
  map f := CostructuredArrow.homMk (appendMap f) (by
    change endpoint.map (appendMap f) ≫ 𝟙 i = 𝟙 i
    rw [endpoint_appendMap]
    exact Category.id_comp _)
  map_id a := by
    ext1
    apply hom_ext
    intro k
    exact Fin.cases rfl (fun _ => rfl) k
  map_comp f g := by
    ext1
    apply hom_ext
    intro k
    exact Fin.cases rfl (fun _ => rfl) k

private def shiftFace {i : I} (a : Over i) : a.left ⟶ appendObj a :=
  ⟨⟨Fin.succOrderEmb _, rfl⟩⟩

private lemma endpoint_shiftFace {i : I} (a : Over i) : endpoint.map (shiftFace a) = a.hom := by
  apply Quiver.Hom.op_inj
  change a.hom.op ≫ 𝟙 _ = a.hom.op
  exact Category.comp_id _

private def firstEmb (n : ℕ) : Fin 1 ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono (fun _ => 0) (by intro a b h; exact (lt_irrefl _ ((Subsingleton.elim a b) ▸ h)).elim)

private def firstFace {i : I} (a : Over i) : vertex i ⟶ appendObj a :=
  ⟨⟨firstEmb _, ComposableArrows.ext₀ rfl⟩⟩

private lemma endpoint_firstFace {i : I} (a : Over i) :
    endpoint.map (firstFace a) = 𝟙 i := by
  apply Quiver.Hom.op_inj
  have h : homOfLE (Fin.zero_le (0 : Fin (a.left.1+2))) = 𝟙 _ := Subsingleton.elim _ _
  change (appendObj a).2.map (homOfLE (Fin.zero_le (0 : Fin (a.left.1+2)))) ≫
    eqToHom (rfl : op i = op i) = 𝟙 (op i)
  erw [h, CategoryTheory.Functor.map_id, eqToHom_refl, Category.id_comp]
  rfl

private def oldFace (i : I) : 𝟭 (Over i) ⟶ appendOver i where
  app a := CostructuredArrow.homMk (shiftFace a) (by
    change endpoint.map (shiftFace a) ≫ 𝟙 i = a.hom
    rw [endpoint_shiftFace]
    exact Category.comp_id _)
  naturality _ _ _ := by
    ext1
    apply hom_ext
    intro k
    rfl

private def newFace (i : I) : (Functor.const (Over i)).obj (overVertex i) ⟶ appendOver i where
  app a := CostructuredArrow.homMk (firstFace a) (by
    change endpoint.map (firstFace a) ≫ 𝟙 i = 𝟙 i
    rw [endpoint_firstFace]
    exact Category.id_comp _)
  naturality _ _ _ := by
    ext1
    apply hom_ext
    intro k
    rfl

end Fat

namespace Fat

variable {I : Type w} [SmallCategory I]

private structure Fiber (i : I) where
  str : Fat I
  end_eq : endpoint.obj str = i

private abbrev FiberHom {i : I} (a b : Fiber i) :=
  { f : a.str ⟶ b.str // f.down.val 0 = 0 }

private instance {i : I} : SmallCategory (Fiber i) where
  Hom := FiberHom
  id a := ⟨𝟙 a.str, rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    change g.val.down.val (f.val.down.val 0) = 0
    rw [f.property, g.property]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

private def fiberInclusion (i : I) : Fiber i ⥤ Fat I where
  obj := Fiber.str
  map f := f.1

private def fiberVertex (i : I) : Fiber i := ⟨vertex i, rfl⟩

private def fiberVertex_initial (i : I) : IsInitial (fiberVertex i) :=
  IsInitial.ofUniqueHom (fun a => ⟨⟨⟨firstEmb _, by
    apply ComposableArrows.ext₀
    change a.str.2.left = op i
    exact congrArg op a.end_eq⟩⟩, rfl⟩)
    (fun a f => by
      apply Subtype.ext
      apply hom_ext
      intro k
      have hk : k = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
      rw [hk]
      exact f.property)

private theorem endpoint_zero_comp {i : I} {a b : Fiber i} (f : a ⟶ b) :
    endpoint.map f.1 ≫ eqToHom b.end_eq = eqToHom a.end_eq := by
  apply Quiver.Hom.op_inj
  have eq : ∀ (k : Fin (b.str.degree+1)) (e : k = 0) (q : b.str.2.obj k = a.str.2.obj 0),
      (eqToHom b.end_eq).op ≫
          (b.str.2.map (homOfLE (Fin.zero_le k)) ≫ eqToHom q) =
        (eqToHom a.end_eq).op := by
    intro k e q
    subst k
    have h : homOfLE (Fin.zero_le (0 : Fin (b.str.degree+1))) = 𝟙 _ := Subsingleton.elim _ _
    have hm := (congrArg b.str.2.map h).trans (b.str.2.map_id _)
    have hv := congrArg (fun g : b.str.2.left ⟶ b.str.2.left =>
      (eqToHom b.end_eq).op ≫ g ≫ eqToHom q) hm
    refine hv.trans ?_
    change (eqToHom b.end_eq).op ≫
      ((𝟙 b.str.2.left : b.str.2.left ⟶ b.str.2.left) ≫ eqToHom q) =
      (eqToHom a.end_eq).op
    erw [Category.id_comp, eqToHom_op, eqToHom_op, eqToHom_trans]
    rfl
  exact eq _ f.property (obj_eq f.1 0)

private def fiberOver (i : I) : Fiber i ⥤ Over i where
  obj a := CostructuredArrow.mk (S := endpoint) (Y := a.str) (eqToHom a.end_eq)
  map f := CostructuredArrow.homMk f.1 (endpoint_zero_comp f)
  map_id _ := CostructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ rfl

private def appendFiber (i : I) : Over i ⥤ Fiber i where
  obj a := ⟨appendObj a, rfl⟩
  map f := ⟨appendMap f, rfl⟩
  map_id a := by
    apply Subtype.ext
    apply hom_ext
    intro k
    exact Fin.cases rfl (fun _ => rfl) k
  map_comp f g := by
    apply Subtype.ext
    apply hom_ext
    intro k
    exact Fin.cases rfl (fun _ => rfl) k

end Fat

namespace Fat

variable {I : Type w} [SmallCategory I]

private abbrev RootIndex (i : I) (x : Fat I) :=
  Sum (PLift (endpoint.obj x = i)) (endpoint.obj x ⟶ i)

private def rootOver (i : I) (x : Fat I) (h : endpoint.obj x ⟶ i) : Over i :=
  CostructuredArrow.mk (S := endpoint) (Y := x) h

private def fiberRoot (i : I) (x : Fat I) :
    RootIndex i x → StructuredArrow x (fiberInclusion i)
  | .inl e => StructuredArrow.mk (T := fiberInclusion i) (Y := ⟨x, e.down⟩)
      (show x ⟶ (fiberInclusion i).obj ⟨x, e.down⟩ from by exact 𝟙 x)
  | .inr h => StructuredArrow.mk (Y := (appendFiber i).obj (rootOver i x h))
      (shiftFace (rootOver i x h))

private def extendEmb {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) (h : f 0 ≠ 0) :
    Fin (m+2) ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono (Fin.cases 0 f) (by
    intro a
    refine Fin.cases ?_ (fun a' => ?_) a
    · intro b
      refine Fin.cases (fun hb => (lt_irrefl 0 hb).elim) (fun b' _ => ?_) b
      exact (Fin.pos_iff_ne_zero.2 h).trans_le (f.monotone (Fin.zero_le _))
    · intro b
      refine Fin.cases (fun hb => (Fin.not_lt_zero _ hb).elim) (fun b' hb => ?_) b
      exact f.strictMono (Fin.succ_lt_succ_iff.1 hb))

private lemma extend_reindex {i : I} {x : Fat I} {a : Fiber i}
    (f : x ⟶ a.str) (h : f.down.val 0 ≠ 0) :
    reindex (extendEmb f.down.val h) ⋙ a.str.2 =
      (appendObj (rootOver i x (endpoint.map f ≫ eqToHom a.end_eq))).2 := by
  let a' := rootOver i x (endpoint.map f ≫ eqToHom a.end_eq)
  have e : (show ComposableArrows Iᵒᵖ (x.1+1) from
      reindex (extendEmb f.down.val h) ⋙ a.str.2).δ₀ = (appendObj a').2.δ₀ :=
    f.down.property
  have h₀ : a.str.2.left = op i := congrArg op a.end_eq
  refine ComposableArrows.ext_succ (F := reindex (extendEmb f.down.val h) ⋙ a.str.2)
    (G := (appendObj a').2) h₀ e ?_
  change a.str.2.map (homOfLE (Fin.zero_le (f.down.val 0))) =
    eqToHom h₀ ≫ (endpoint.map f ≫ eqToHom a.end_eq).op ≫
      eqToHom (Functor.congr_obj e.symm 0)
  rw [CategoryTheory.op_comp]
  change a.str.2.map (homOfLE (Fin.zero_le (f.down.val 0))) =
    eqToHom h₀ ≫ ((eqToHom a.end_eq).op ≫
      (a.str.2.map (homOfLE (Fin.zero_le (f.down.val 0))) ≫ eqToHom (obj_eq f 0))) ≫
      eqToHom (Functor.congr_obj e.symm 0)
  have hl : eqToHom h₀ ≫ (eqToHom a.end_eq).op = 𝟙 a.str.2.left := by
    erw [eqToHom_op, eqToHom_trans, eqToHom_refl]
  have hr : eqToHom (obj_eq f 0) ≫ eqToHom (Functor.congr_obj e.symm 0) =
      𝟙 (a.str.2.obj (f.down.val 0)) := by
    erw [eqToHom_trans, eqToHom_refl]
  erw [← Category.assoc (eqToHom a.end_eq).op, Category.assoc
    ((eqToHom a.end_eq).op ≫ a.str.2.map _), Category.assoc, hr, Category.comp_id,
    ← Category.assoc, hl, Category.id_comp]
  rfl

private def extendFace {i : I} {x : Fat I} {a : Fiber i}
    (f : x ⟶ a.str) (h : f.down.val 0 ≠ 0) :
    (appendFiber i).obj (rootOver i x (endpoint.map f ≫ eqToHom a.end_eq)) ⟶ a :=
  ⟨⟨⟨extendEmb f.down.val h, extend_reindex f h⟩⟩, rfl⟩

private lemma hit_eq {i : I} {x : Fat I} {a : Fiber i} (f : x ⟶ a.str)
    (h : f.down.val 0 = 0) : endpoint.obj x = i :=
  (congrArg (fun t : Iᵒᵖ => t.unop) ((obj_eq f 0).symm.trans (congrArg a.str.2.obj h))).trans a.end_eq

private def rootFactor {i : I} {x : Fat I} (a : StructuredArrow x (fiberInclusion i)) :
    Σ r : RootIndex i x, fiberRoot i x r ⟶ a := by
  classical
  by_cases h : a.hom.down.val 0 = 0
  · refine ⟨.inl ⟨hit_eq a.hom h⟩, StructuredArrow.homMk ⟨a.hom, h⟩ ?_⟩
    change 𝟙 x ≫ a.hom = a.hom
    exact Category.id_comp a.hom
  · refine ⟨.inr (endpoint.map a.hom ≫ eqToHom a.right.end_eq),
      StructuredArrow.homMk (extendFace a.hom h) ?_⟩
    apply hom_ext
    intro k
    rfl

private lemma rootFactor_index {i : I} {x : Fat I} (a : StructuredArrow x (fiberInclusion i))
    (r : RootIndex i x) (g : fiberRoot i x r ⟶ a) :
    r = (rootFactor a).1 := by
  classical
  have he := StructuredArrow.w g
  cases r with
  | inl e =>
    change 𝟙 x ≫ g.right.1 = a.hom at he
    erw [Category.id_comp] at he
    have h : a.hom.down.val 0 = 0 := he ▸ g.right.property
    simp [rootFactor, h]
  | inr t =>
    change shiftFace (rootOver i x t) ≫ g.right.1 = a.hom at he
    have h : a.hom.down.val 0 ≠ 0 := by
      intro h
      have e : g.right.1.down.val (0 : Fin (x.1+1)).succ =
          g.right.1.down.val 0 := by
        have eq := congrArg (fun f : x ⟶ a.right.str => f.down.val 0) he
        exact eq.trans (h.trans g.right.property.symm)
      have q := g.right.1.down.val.injective e
      exact Fin.succ_ne_zero _ q
    have ht : t = endpoint.map a.hom ≫ eqToHom a.right.end_eq := by
      erw [← he, endpoint.map_comp, Category.assoc, endpoint_zero_comp, endpoint_shiftFace]
      exact (Category.comp_id _).symm
    simp [rootFactor, h, ht]

private lemma rootFactor_hom_unique {i : I} {x : Fat I} (a : StructuredArrow x (fiberInclusion i))
    (r : RootIndex i x) (g h : fiberRoot i x r ⟶ a) : g = h := by
  have e := (StructuredArrow.w g).trans (StructuredArrow.w h).symm
  apply StructuredArrow.hom_ext
  apply Subtype.ext
  cases r with
  | inl e' =>
    change 𝟙 x ≫ g.right.1 = 𝟙 x ≫ h.right.1 at e
    exact (Category.id_comp g.right.1).symm.trans (e.trans (Category.id_comp h.right.1))
  | inr t =>
    apply hom_ext
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · exact g.right.property.trans h.right.property.symm
    · change shiftFace (rootOver i x t) ≫ g.right.1 =
        shiftFace (rootOver i x t) ≫ h.right.1 at e
      exact congrArg (fun f : x ⟶ a.right.str => f.down.val k) e

private lemma fiberRoots {i : I} {x : Fat I} (a : StructuredArrow x (fiberInclusion i)) :
    Nonempty (Unique (Σ r : RootIndex i x, fiberRoot i x r ⟶ a)) := by
  refine ⟨⟨⟨rootFactor a⟩, ?_⟩⟩
  intro p
  obtain ⟨r,g⟩ := p
  cases he : rootFactor a with
  | mk r' g' =>
    have e := rootFactor_index a r g
    rw [he] at e
    change r = r' at e
    subst r'
    exact congrArg (fun g => (⟨r,g⟩ : Σ r : RootIndex i x, fiberRoot i x r ⟶ a))
      (rootFactor_hom_unique _ _ _ _)

end Fat


section

variable {J : Type w} [SmallCategory J]
variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
variable {K : Type w} (a : K → J)

private abbrev FreeIndex (j : J) := Σ k : K, a k ⟶ j

private noncomputable abbrev free (V : K → C) : J ⥤ C where
  obj j := ∐ fun k : FreeIndex a j => V k.1
  map {i j} f := Sigma.desc fun k => Sigma.ι (fun l : FreeIndex a j => V l.1) ⟨k.1, k.2 ≫ f⟩
  map_id i := by apply Sigma.hom_ext; intro k; rcases k with ⟨k,g⟩; simp; congr 1; simp
  map_comp f g := by
    apply Sigma.hom_ext
    intro k
    rcases k with ⟨k,h⟩
    simp
    congr 1
    simp [Category.assoc]

private noncomputable abbrev freeDesc {V : K → C} {X : J ⥤ C}
    (r : ∀ k, V k ⟶ X.obj (a k)) : free a V ⟶ X where
  app j := Sigma.desc fun k : FreeIndex a j => r k.1 ≫ X.map k.2
  naturality i j f := by
    apply Sigma.hom_ext
    intro k
    rcases k with ⟨k,g⟩
    simp [free, Category.assoc]

private noncomputable abbrev freeMap {V W : K → C} (i : ∀ k, V k ⟶ W k) :
    free a V ⟶ free a W where
  app j := Limits.Sigma.map fun k : FreeIndex a j => i k.1
  naturality x y f := by
    apply Sigma.hom_ext
    intro k
    simp [free]

private lemma free_ext {V : K → C} {X : J ⥤ C} {r s : free a V ⟶ X}
    (h : ∀ k : K, Sigma.ι (fun l : FreeIndex a (a k) => V l.1) ⟨k, 𝟙 _⟩ ≫
      r.app (a k) = Sigma.ι (fun l : FreeIndex a (a k) => V l.1) ⟨k, 𝟙 _⟩ ≫ s.app (a k)) :
    r = s := by
  apply NatTrans.ext
  funext j
  apply Sigma.hom_ext
  rintro ⟨k,g⟩
  have eq (t : free a V ⟶ X) :
      Sigma.ι (fun l : FreeIndex a j => V l.1) ⟨k,g⟩ ≫ t.app j =
      (Sigma.ι (fun l : FreeIndex a (a k) => V l.1) ⟨k, 𝟙 _⟩ ≫ t.app (a k)) ≫ X.map g := by
    rw [Category.assoc, ← t.naturality]
    change _ = _ ≫ (Sigma.desc _) ≫ _
    rw [Sigma.ι_desc_assoc]
    let m (h : a k ⟶ j) : V k ⟶ X.obj j :=
      (show V k ⟶ (free a V).obj j from
        Sigma.ι (fun l : FreeIndex a j => V l.1) ⟨k,h⟩) ≫ t.app j
    exact (congrArg m (Category.id_comp g)).symm
  rw [eq r, eq s, h k]

private lemma freeMap_llp {V W : K → C} (i : ∀ k, V k ⟶ W k)
    {A B : J ⥤ C} (g : A ⟶ B) (h : ∀ k, HasLiftingProperty (i k) (g.app (a k))) :
    HasLiftingProperty (freeMap a i) g := by
  constructor
  intro r s sq
  let sq' (k : K) : CommSq
      (Sigma.ι (fun l : FreeIndex a (a k) => V l.1) ⟨k, 𝟙 _⟩ ≫ r.app (a k)) (i k)
      (g.app (a k))
      (Sigma.ι (fun l : FreeIndex a (a k) => W l.1) ⟨k, 𝟙 _⟩ ≫ s.app (a k)) :=
    ⟨by
      have eq := NatTrans.congr_app sq.w (a k)
      dsimp only [NatTrans.comp_app] at eq
      simp only [Category.assoc]
      rw [eq]
      change _ ≫ (Limits.Sigma.map (fun l : FreeIndex a (a k) => i l.1)) ≫ _ = _
      rw [Sigma.ι_map_assoc]⟩
  let l (k : K) := letI := h k; (sq' k).lift
  refine ⟨⟨freeDesc a l, ?_, ?_⟩⟩
  · apply free_ext a
    intro k
    rw [NatTrans.comp_app]
    change _ ≫ (Limits.Sigma.map (fun e : FreeIndex a (a k) => i e.1)) ≫
      (Sigma.desc fun e : FreeIndex a (a k) => l e.1 ≫ A.map e.2) = _
    rw [Sigma.ι_map_assoc, Sigma.ι_desc]
    change i k ≫ (l k ≫ A.map (𝟙 _)) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (letI := h k; (sq' k).fac_left)
  · apply free_ext a
    intro k
    change _ ≫ (Sigma.desc _) ≫ _ = _
    rw [Sigma.ι_desc_assoc]
    change (l k ≫ A.map (𝟙 _)) ≫ g.app (a k) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (letI := h k; (sq' k).fac_right)

private lemma free_zero_iso {V W : K → C} (i : ∀ k, V k ⟶ W k)
    (j : J) [IsEmpty (FreeIndex a j)] : IsIso ((freeMap a i).app j) := by
  refine ⟨⟨Sigma.desc (fun l : FreeIndex a j => isEmptyElim l), ?_, ?_⟩⟩ <;>
    (apply Sigma.hom_ext; intro l; exact isEmptyElim l)

private lemma free_singleton_iso (V : K → C) (j : J)
    (k : FreeIndex a j) [Subsingleton (FreeIndex a j)] :
    IsIso (Sigma.ι (fun l : FreeIndex a j => V l.1) k) := by
  let r : (free a V).obj j ⟶ V k.1 :=
    Sigma.desc fun l => eqToHom (congrArg (fun e : FreeIndex a j => V e.1) (Subsingleton.elim l k))
  refine ⟨⟨r, ?_, ?_⟩⟩
  · simp [r]
  · apply Sigma.hom_ext
    intro l
    obtain rfl : l = k := Subsingleton.elim _ _
    simp [r]

end

section

variable {J : Type w} [SmallCategory J]
variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
variable {K : Type w} (a : K → J)
variable {P Q : MorphismProperty C} {X Y : J ⥤ C} (f : X ⟶ Y)
variable (d : ∀ k, P.MapFactorizationData Q (f.app (a k)))

private noncomputable abbrev attachTop := freeDesc a (fun _ => 𝟙 _) (X := X)
private noncomputable abbrev attachLeft := freeMap a (fun k => (d k).i)
private noncomputable abbrev attachBottom := freeDesc a (fun k => (d k).p) (X := Y)

private lemma attachSquare :
    attachTop a (X := X) ≫ f = attachLeft a f d ≫ attachBottom a f d := by
  apply free_ext a
  intro k
  simp only [NatTrans.comp_app, Category.assoc]
  change _ ≫ (Sigma.desc fun l : FreeIndex a (a k) => 𝟙 _ ≫ X.map l.2) ≫ _ =
    _ ≫ (Limits.Sigma.map (fun l : FreeIndex a (a k) => (d l.1).i)) ≫
      (Sigma.desc fun l : FreeIndex a (a k) => (d l.1).p ≫ Y.map l.2)
  rw [Sigma.ι_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_desc]
  change (𝟙 _ ≫ X.map (𝟙 _)) ≫ f.app (a k) = (d k).i ≫ (d k).p ≫ Y.map (𝟙 _)
  simp [(d k).fac]

private noncomputable abbrev attachment : J ⥤ C := pushout (attachTop a (X := X)) (attachLeft a f d)

private noncomputable abbrev attachmentIn : X ⟶ attachment a f d := pushout.inl _ _
private noncomputable abbrev attachmentOut : attachment a f d ⟶ Y :=
  pushout.desc f (attachBottom a f d) (attachSquare a f d)

private lemma attachment_fac : attachmentIn a f d ≫ attachmentOut a f d = f := by
  exact pushout.inl_desc _ _ _
  
private lemma attachment_llp (h : P ≤ Q.llp) :
    (Q.functorCategory J).llp (attachmentIn a f d) := by
  intro A B g hg
  haveI : HasLiftingProperty (attachLeft a f d) g :=
    freeMap_llp a _ g fun k => h _ (d k).hi _ (hg (a k))
  change HasLiftingProperty (pushout.inl (attachTop a (X := X)) (attachLeft a f d)) g
  infer_instance

private lemma attachment_iso (j : J) [IsEmpty (FreeIndex a j)] :
    IsIso ((attachmentIn a f d).app j) := by
  haveI := free_zero_iso a (fun k => (d k).i) j
  exact ((IsPushout.of_hasPushout (attachTop a (X := X)) (attachLeft a f d)).app j).isIso_inl_of_isIso

private lemma attachment_mem [Q.RespectsIso] (k : K)
    [Subsingleton (FreeIndex a (a k))] :
    Q ((attachmentOut a f d).app (a k)) := by
  let i := Sigma.ι (fun l : FreeIndex a (a k) => X.obj (a l.1)) ⟨k, 𝟙 _⟩
  haveI : IsIso i := free_singleton_iso a (fun l => X.obj (a l)) (a k) ⟨k, 𝟙 _⟩
  have eq : i ≫ (attachTop a (X := X)).app (a k) = 𝟙 _ := by
    change _ ≫ (Sigma.desc _) = _
    rw [Sigma.ι_desc]
    change 𝟙 _ ≫ X.map (𝟙 _) = 𝟙 _
    simp
  haveI : IsIso ((attachTop a (X := X)).app (a k)) := IsIso.of_isIso_fac_left eq
  let j := Sigma.ι (fun l : FreeIndex a (a k) => (d l.1).Z) ⟨k, 𝟙 _⟩
  haveI : IsIso j := free_singleton_iso a (fun l => (d l).Z) (a k) ⟨k, 𝟙 _⟩
  let b := (pushout.inr (attachTop a (X := X)) (attachLeft a f d)).app (a k)
  haveI : IsIso b :=
    ((IsPushout.of_hasPushout (attachTop a (X := X)) (attachLeft a f d)).app (a k)).isIso_inr_of_isIso
  have e : (j ≫ b) ≫ (attachmentOut a f d).app (a k) = (d k).p := by
    have h := NatTrans.congr_app (pushout.inr_desc f (attachBottom a f d) (attachSquare a f d)) (a k)
    change b ≫ (attachmentOut a f d).app (a k) = (attachBottom a f d).app (a k) at h
    rw [Category.assoc, h]
    change _ ≫ (Sigma.desc _) = _
    rw [Sigma.ι_desc]
    change (d k).p ≫ Y.map (𝟙 _) = (d k).p
    simp
  exact ((Q.cancel_left_of_respectsIso (j ≫ b) _).1 (e.symm ▸ (d k).hp))

end

section
variable {J : Type w} [SmallCategory J]
variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
variable {K : Type w} (a : K → J)

private lemma freeDesc_naturality {V W : K → C} {X Y : J ⥤ C}
    (m : ∀ k, V k ⟶ W k) (r : ∀ k, V k ⟶ X.obj (a k))
    (s : ∀ k, W k ⟶ Y.obj (a k)) (f : X ⟶ Y)
    (h : ∀ k, r k ≫ f.app (a k) = m k ≫ s k) :
    freeDesc a r ≫ f = freeMap a m ≫ freeDesc a s := by
  apply free_ext a
  intro k
  simp only [NatTrans.comp_app, Category.assoc]
  change _ ≫ (Sigma.desc fun l : FreeIndex a (a k) => r l.1 ≫ X.map l.2) ≫ _ =
    _ ≫ (Limits.Sigma.map (fun l : FreeIndex a (a k) => m l.1)) ≫
      (Sigma.desc fun l : FreeIndex a (a k) => s l.1 ≫ Y.map l.2)
  rw [Sigma.ι_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_desc]
  change (r k ≫ X.map (𝟙 _)) ≫ f.app (a k) = m k ≫ s k ≫ Y.map (𝟙 _)
  simpa using! h k

private lemma freeMap_comp {V W U : K → C} (m : ∀ k, V k ⟶ W k) (n : ∀ k, W k ⟶ U k) :
    freeMap a m ≫ freeMap a n = freeMap a (fun k => m k ≫ n k) := by
  apply NatTrans.ext
  funext j
  apply Sigma.hom_ext
  intro k
  change _ ≫ (Limits.Sigma.map (fun l : FreeIndex a j => m l.1)) ≫
    (Limits.Sigma.map (fun l : FreeIndex a j => n l.1)) =
      _ ≫ (Limits.Sigma.map (fun l : FreeIndex a j => m l.1 ≫ n l.1))
  rw [Sigma.ι_map_assoc, Sigma.ι_map, Sigma.ι_map]
  simp [Category.assoc]

private lemma freeMap_id (V : K → C) :
    freeMap a (fun k => 𝟙 (V k)) = 𝟙 (free a V) := by
  apply NatTrans.ext
  funext j
  apply Sigma.hom_ext
  intro k
  change _ ≫ (Limits.Sigma.map (fun l : FreeIndex a j => 𝟙 (V l.1))) = _ ≫ 𝟙 _
  rw [Sigma.ι_map, Category.id_comp, Category.comp_id]

variable {P Q : MorphismProperty C}
variable (D : P.FunctorialFactorizationData Q)
variable {f g : Arrow (J ⥤ C)} (t : f ⟶ g)

private noncomputable abbrev factors (f : Arrow (J ⥤ C)) (k : K) :=
  D.factorizationData (f.hom.app (a k))

private abbrev atGenerator (k : K) : Arrow.mk (f.hom.app (a k)) ⟶ Arrow.mk (g.hom.app (a k)) :=
  Arrow.homMk (t.left.app (a k)) (t.right.app (a k)) (NatTrans.congr_app t.w (a k))

private noncomputable abbrev stageMap :
    attachment a f.hom (factors a D f) ⟶ attachment a g.hom (factors a D g) :=
  pushout.map _ _ _ _ t.left
    (freeMap a fun k => D.mapZ (atGenerator a t k)) (freeMap a fun k => t.left.app (a k))
    (freeDesc_naturality a _ _ _ _ (by intro k; simp))
    (by
      rw [freeMap_comp, freeMap_comp]
      congr 1
      funext k
      exact D.i_mapZ (atGenerator a t k))

private lemma stageMap_out :
    stageMap a D t ≫ attachmentOut a g.hom (factors a D g) =
      attachmentOut a f.hom (factors a D f) ≫ t.right := by
  apply pushout.hom_ext
  · dsimp only [stageMap, attachmentOut, pushout.map]
    erw [pushout.inl_desc_assoc, Category.assoc t.left, pushout.inl_desc, pushout.inl_desc_assoc]
    exact t.w
  · simp only [stageMap, attachmentOut, pushout.map, pushout.inr_desc_assoc, pushout.inr_desc, Category.assoc]
    exact (freeDesc_naturality a _ _ _ _ (fun k => (D.mapZ_p (atGenerator a t k)).symm)).symm

private noncomputable abbrev stage : Arrow (J ⥤ C) ⥤ Arrow (J ⥤ C) where
  obj f := Arrow.mk (attachmentOut a f.hom (factors a D f))
  map t := Arrow.homMk (stageMap a D t) t.right (stageMap_out a D t)
  map_id f := by
    apply Arrow.hom_ext
    · change stageMap a D (𝟙 f) = 𝟙 _
      have hz (k : K) : atGenerator a (𝟙 f) k = 𝟙 _ := by apply Arrow.hom_ext <;> rfl
      apply pushout.hom_ext
      · dsimp only [stageMap, pushout.map]
        erw [pushout.inl_desc, Category.id_comp, Category.comp_id]
      · simp [stageMap, hz, freeMap_id, attachment, pushout.map]
    · rfl
  map_comp t s := by
    apply Arrow.hom_ext
    · change stageMap a D (t ≫ s) = stageMap a D t ≫ stageMap a D s
      have hz (k : K) : atGenerator a (t ≫ s) k =
          atGenerator a t k ≫ atGenerator a s k := by apply Arrow.hom_ext <;> rfl
      dsimp only [stageMap]
      erw [pushout.map_comp]
      simp only [hz, MorphismProperty.FunctorialFactorizationData.mapZ_comp, ← freeMap_comp a]
      rfl
    · rfl

private noncomputable abbrev stageUnit : 𝟭 _ ⟶ stage a D where
  app f := Arrow.homMk (attachmentIn a f.hom (factors a D f)) (𝟙 _)
    (by
      change attachmentIn a f.hom (factors a D f) ≫ attachmentOut a f.hom (factors a D f) =
        f.hom ≫ 𝟙 _
      rw [Category.comp_id, attachment_fac])
  naturality f g t := by
    apply Arrow.hom_ext
    · change t.left ≫ attachmentIn a g.hom (factors a D g) =
        attachmentIn a f.hom (factors a D f) ≫ stageMap a D t
      dsimp only [attachmentIn, stageMap, pushout.map]
      erw [pushout.inl_desc]
    · change t.right ≫ 𝟙 _ = 𝟙 _ ≫ t.right
      simp

end

section
variable {J : Type w} [SmallCategory J]
variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
variable {P Q : MorphismProperty C} (D : P.FunctorialFactorizationData Q)
variable (degree : J → ℕ)

private abbrev gradeInclusion (n : ℕ) : { j : J // degree j = n } → J := Subtype.val

private noncomputable abbrev stages : ℕ → Arrow (J ⥤ C) ⥤ Arrow (J ⥤ C)
  | 0 => 𝟭 _
  | n+1 => stages n ⋙ stage (gradeInclusion degree n) D

private noncomputable abbrev gradedStep (n : ℕ) :
    stages D degree n ⟶ stages D degree (n+1) :=
  Functor.whiskerLeft (stages D degree n) (stageUnit (gradeInclusion degree n) D)

private lemma stage_right_obj (n : ℕ) (f : Arrow (J ⥤ C)) :
    ((stages D degree n).obj f).right = f.right := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private noncomputable abbrev leftSequence : ℕ ⥤ (Arrow (J ⥤ C) ⥤ (J ⥤ C)) :=
  Functor.ofSequence (fun n => Functor.whiskerRight (gradedStep D degree n) Arrow.leftFunc)

private noncomputable abbrev rightSequence : ℕ ⥤ (Arrow (J ⥤ C) ⥤ (J ⥤ C)) :=
  Functor.ofSequence (fun n => Functor.whiskerRight (gradedStep D degree n) Arrow.rightFunc)

private noncomputable abbrev stageRight (n : ℕ) :
    (rightSequence D degree).obj n ≅ (Arrow.rightFunc : Arrow (J ⥤ C) ⥤ _) :=
  match n with
  | 0 => Functor.leftUnitor _
  | n+1 => show stages D degree n ⋙ stage (gradeInclusion degree n) D ⋙ Arrow.rightFunc ≅ _ from
      stageRight n

private lemma stageRight_succ (n : ℕ) (f : Arrow (J ⥤ C)) :
    (stageRight D degree (n+1)).hom.app f = (stageRight D degree n).hom.app f := rfl

private noncomputable abbrev stageComparison (n : ℕ) :
    (leftSequence D degree).obj n ⟶ Arrow.rightFunc :=
  Functor.whiskerLeft (stages D degree n) Arrow.leftToRight ≫ (stageRight D degree n).hom

private lemma stageComparison_succ (n : ℕ) :
    (leftSequence D degree).map (homOfLE (Nat.le_add_right n 1)) ≫
      stageComparison D degree (n+1) = stageComparison D degree n := by
  unfold leftSequence
  rw [Functor.ofSequence_map_homOfLE_succ]
  apply NatTrans.ext
  funext f
  change attachmentIn (gradeInclusion degree n) _ _ ≫
    attachmentOut (gradeInclusion degree n) _ _ ≫ (stageRight D degree (n+1)).hom.app f =
    ((stages D degree n).obj f).hom ≫ (stageRight D degree n).hom.app f
  erw [stageRight_succ, ← Category.assoc, attachment_fac] <;> rfl

private noncomputable abbrev gradedCocone : Cocone (leftSequence D degree) where
  pt := Arrow.rightFunc
  ι := NatTrans.ofSequence (stageComparison D degree) (by
    intro n
    rw [stageComparison_succ]
    exact (Category.comp_id _).symm)

variable (le_degree : ∀ ⦃i j : J⦄, (i ⟶ j) → degree i ≤ degree j)
variable (eq_of_deg : ∀ ⦃i j : J⦄, (i ⟶ j) → degree i = degree j → i = j)
variable (hom_id : ∀ (i : J) (f : i ⟶ i), f = 𝟙 i)

include le_degree in
private lemma gradedStep_iso (n : ℕ) (f : Arrow (J ⥤ C)) (j : J) (h : degree j < n) :
    IsIso (((gradedStep D degree n).app f).left.app j) := by
  letI : IsEmpty (FreeIndex (gradeInclusion degree n) j) := ⟨fun ⟨i,g⟩ =>
    (Nat.not_lt_of_ge ((i.2 ▸ le_degree g) : n ≤ degree j)) h⟩
  apply attachment_iso (gradeInclusion degree n)

include eq_of_deg hom_id in
private lemma stage_mem [Q.RespectsIso] (f : Arrow (J ⥤ C)) (j : J) :
    Q (((stages D degree (degree j + 1)).obj f).hom.app j) := by
  let n := degree j
  let a := gradeInclusion degree n
  let j' : { i : J // degree i = n } := ⟨j, rfl⟩
  letI : Subsingleton (FreeIndex a j) := ⟨by
    rintro ⟨i,g⟩ ⟨k,h⟩
    have ei : i.1 = j := eq_of_deg g i.2
    have ek : k.1 = j := eq_of_deg h k.2
    obtain rfl : i = j' := Subtype.ext ei
    obtain rfl : k = j' := Subtype.ext ek
    rw [show g = h from (hom_id j g).trans (hom_id j h).symm]⟩
  exact attachment_mem a _ _ j'

private noncomputable abbrev sequenceAt (f : Arrow (J ⥤ C)) : ℕ ⥤ (J ⥤ C) :=
  leftSequence D degree ⋙ (evaluation _ _).obj f

private lemma leftSequence_at_succ (n : ℕ) (f : Arrow (J ⥤ C)) :
    (sequenceAt D degree f).map (homOfLE (Nat.le_add_right n 1)) =
      ((gradedStep D degree n).app f).left := by
  change ((leftSequence D degree).map _).app f = _
  unfold leftSequence
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

include le_degree in
private lemma sequenceAt_eventually (f : Arrow (J ⥤ C)) (j : J) :
    (sequenceAt D degree f ⋙ (evaluation _ _).obj j).IsEventuallyConstantFrom (degree j + 1) := by
  let n := degree j + 1
  change ∀ ⦃k : ℕ⦄ (t : n ⟶ k),
    IsIso (((sequenceAt D degree f).map t).app j)
  suffices H : ∀ k (h : n ≤ k),
      IsIso (((sequenceAt D degree f).map (homOfLE h)).app j) by
    intro k t
    exact H k (leOfHom t)
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    change IsIso (((sequenceAt D degree f).map (𝟙 n)).app j)
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  | succ k hk ih =>
    rw [← homOfLE_comp hk (Nat.le_add_right k 1), Functor.map_comp, NatTrans.comp_app,
      leftSequence_at_succ]
    letI := ih
    have hstep := gradedStep_iso D degree le_degree k f j (by omega)
    exact ((@asIso _ _ _ _ _ ih) ≪≫ (@asIso _ _ _ _ _ hstep)).isIso_hom

local instance : HasColimitsOfShape ℕ C :=
  letI : HasColimitsOfSize.{0,0} C := hasColimitsOfSizeShrink.{0,0} C
  inferInstance

private noncomputable abbrev gradedZ : Arrow (J ⥤ C) ⥤ (J ⥤ C) :=
  colimit (leftSequence D degree)

private noncomputable abbrev gradedI : Arrow.leftFunc ⟶ gradedZ D degree :=
  (Functor.leftUnitor _).inv ≫ colimit.ι (leftSequence D degree) 0

private noncomputable abbrev gradedP : gradedZ D degree ⟶ Arrow.rightFunc :=
  colimit.desc _ (gradedCocone D degree)

private lemma gradedFac : gradedI D degree ≫ gradedP D degree = Arrow.leftToRight := by
  dsimp only [gradedI, gradedP]
  erw [Category.assoc, colimit.ι_desc]
  ext f j
  change 𝟙 _ ≫ f.hom.app j ≫ 𝟙 _ = f.hom.app j
  simp

private lemma gradedI_llp (h : P ≤ Q.llp) (f : Arrow (J ⥤ C)) :
    (Q.functorCategory J).llp ((gradedI D degree).app f) := by
  let W := (Q.functorCategory J).llp
  apply W.transfiniteCompositionsOfShape_le ℕ
  refine ⟨{
    F := sequenceAt D degree f
    isoBot := Iso.refl _
    incl := ((evaluation _ _).obj f).mapCocone (colimit.cocone (leftSequence D degree)) |>.ι
    isColimit := isColimitOfPreserves ((evaluation _ _).obj f) (colimit.isColimit _)
    fac := by
      change 𝟙 (((leftSequence D degree).obj 0).obj f) ≫
        (colimit.ι (leftSequence D degree) 0).app f =
        (𝟙 _ ≫ (colimit.ι (leftSequence D degree) 0).app f)
      rfl
    map_mem := ?_ }⟩
  intro n _
  change W ((sequenceAt D degree f).map (homOfLE (Nat.le_add_right n 1)))
  rw [leftSequence_at_succ]
  exact attachment_llp (gradeInclusion degree n) _ _ h

include le_degree eq_of_deg hom_id in
private lemma gradedP_mem [Q.RespectsIso] (f : Arrow (J ⥤ C)) :
    Q.functorCategory J ((gradedP D degree).app f) := by
  intro j
  let G : (Arrow (J ⥤ C) ⥤ J ⥤ C) ⥤ C :=
    (evaluation _ _).obj f ⋙ (evaluation _ _).obj j
  let n := degree j + 1
  let c := G.mapCocone (colimit.cocone (leftSequence D degree))
  have hc : IsColimit c := isColimitOfPreserves G (colimit.isColimit _)
  haveI : IsIso (c.ι.app n) := (sequenceAt_eventually D degree le_degree f j).isIso_ι_of_isColimit hc
  apply (Q.cancel_left_of_respectsIso (c.ι.app n) _).1
  have e : c.ι.app n ≫ ((gradedP D degree).app f).app j =
      ((stageComparison D degree n).app f).app j := by
    exact NatTrans.congr_app (NatTrans.congr_app
      (colimit.ι_desc (gradedCocone D degree) n) f) j
  rw [e]
  change Q (((stages D degree n).obj f).hom.app j ≫
    ((stageRight D degree n).hom.app f).app j)
  let E := (stageRight D degree n).app f
  haveI hE : IsIso (E.hom.app j) := ((evaluation J C).obj j).map_isIso E.hom
  exact (Q.cancel_right_of_respectsIso _ (E.hom.app j)).2 (stage_mem D degree eq_of_deg hom_id f j)

include le_degree eq_of_deg hom_id in
private noncomputable abbrev gradedFactorization [Q.RespectsIso] (h : P ≤ Q.llp) :
    ((Q.functorCategory J).llp).FunctorialFactorizationData (Q.functorCategory J) where
  Z := gradedZ D degree
  i := gradedI D degree
  p := gradedP D degree
  fac := gradedFac D degree
  hi := gradedI_llp D degree h
  hp := gradedP_mem D degree le_degree eq_of_deg hom_id

end

private abbrev diaWeak (J : Type w) (C : Type u) [SmallCategory J]
    [Category.{w} C] [ModelCategory C] := (weakEquivalences C).functorCategory J

private abbrev diaTrivFib (J : Type w) (C : Type u) [SmallCategory J]
    [Category.{w} C] [ModelCategory C] := (trivialFibrations C).functorCategory J

private abbrev projCof (J : Type w) (C : Type u) [SmallCategory J]
    [Category.{w} C] [ModelCategory C] := (diaTrivFib J C).llp

private abbrev projCofObj {J : Type w} {C : Type u} [SmallCategory J]
    [Category.{w} C] [ModelCategory C] [HasInitial C] (B : J ⥤ C) :=
  projCof J C (initial.to B)

private lemma adj_llp {A B : Type*} [Category* A] [Category* B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
    {P : MorphismProperty A} {Q : MorphismProperty B} (h : Q ≤ P.inverseImage R)
    {X Y : A} {f : X ⟶ Y} (hf : P.llp f) : Q.llp (L.map f) := by
  intro S T g hg
  exact (adj.hasLiftingProperty_iff f g).2 (hf _ (h _ hg))

private lemma adj_initial_llp {A B : Type*} [Category* A] [Category* B]
    [HasInitial A] [HasInitial B] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
    {P : MorphismProperty A} {Q : MorphismProperty B} (h : Q ≤ P.inverseImage R)
    {X : A} (hf : P.llp (initial.to X)) : Q.llp (initial.to (L.obj X)) := by
  haveI : L.IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
  let e := initialIsInitial.uniqueUpToIso (initialIsInitial.isInitialObj L (⊥_ A))
  have eq : initial.to (L.obj X) = e.hom ≫ L.map (initial.to X) := by
    apply initialIsInitial.hom_ext
  rw [eq]
  exact ((Q.llp).cancel_left_of_respectsIso _ _).2 (adj_llp adj h hf)

section

variable {J I : Type w} [SmallCategory J] [SmallCategory I]
variable {C : Type u} [Category.{w} C] [ModelCategory C]
  [HasLimitsOfSize.{w,w} C] [HasColimitsOfSize.{w,w} C]

private abbrev diaFib := (fibrations C).functorCategory J
private abbrev projTrivCof := (diaFib (J := J) (C := C)).llp

private lemma eval_rlp (P : MorphismProperty C) (j : J)
    {X Y : C} {g : X ⟶ Y} (hg : P.rlp g) :
    (P.rlp).functorCategory J ((evaluationRightAdjoint C j).map g) := by
  intro i A B f hf
  let g' : (k : i ⟶ j) → (fun _ : i ⟶ j => X) k ⟶ (fun _ : i ⟶ j => Y) k := fun _ => g
  have h : HasLiftingProperty f (Limits.Pi.map g') :=
    @CategoryTheory.instHasLiftingPropertyMap C _ (i ⟶ j)
      (fun _ => X) (fun _ => Y) _ _ g' A B f (fun _ => hg f hf)
  have e : ((evaluationRightAdjoint C j).map g).app i = Limits.Pi.map g' := by
    change Pi.lift (fun k : i ⟶ j => Pi.π (fun _ : i ⟶ j => X) k ≫ g) = _
    apply Pi.hom_ext
    intro k
    simp [g']
  exact e.symm ▸ h

private lemma proj_eval (P : MorphismProperty C) (j : J)
    {X Y : J ⥤ C} {f : X ⟶ Y} (hf : ((P.rlp).functorCategory J).llp f) :
    P.rlp.llp (f.app j) :=
  adj_llp (evaluationAdjunctionLeft C j) (P := P.rlp.functorCategory J) (Q := P.rlp)
    (fun _ _ _ hg => eval_rlp P j hg) hf

private lemma projObj_eval {X : J ⥤ C} (hX : projCofObj X) (j : J) :
    IsCofibrant (X.obj j) := by
  apply (isCofibrant_iff _).2
  rw [cofibration_iff, ← MorphismProperty.llp_eq_of_wfs (cofibrations C) (trivialFibrations C)]
  apply adj_initial_llp (evaluationAdjunctionLeft C j) (P := diaTrivFib J C)
  · have e := MorphismProperty.rlp_eq_of_wfs (cofibrations C) (trivialFibrations C)
    simpa only [diaTrivFib, ← e] using
      (show (cofibrations C).rlp ≤ ((cofibrations C).rlp.functorCategory J).inverseImage
        (evaluationRightAdjoint C j) from fun _ _ _ hg => eval_rlp (cofibrations C) j hg)
  · exact hX

private lemma proj_lan (p : J ⥤ I) {A B : J ⥤ C} {f : A ⟶ B}
    (hf : projCof J C f) : projCof I C (p.lan.map f) :=
  adj_llp (p.lanAdjunction C) (P := diaTrivFib J C) (Q := diaTrivFib I C) (fun _ _ _ h j => h (p.obj j)) hf

private lemma projObj_lan (p : J ⥤ I) {A : J ⥤ C} (hA : projCofObj A) :
    projCofObj (p.lan.obj A) :=
  adj_initial_llp (p.lanAdjunction C) (P := diaTrivFib J C) (Q := diaTrivFib I C) (fun _ _ _ h j => h (p.obj j)) hA

private lemma projObj_colim {A : J ⥤ C} (hA : projCofObj A) :
    IsCofibrant (colimit A) := by
  apply (isCofibrant_iff _).2
  rw [cofibration_iff, ← MorphismProperty.llp_eq_of_wfs (cofibrations C) (trivialFibrations C)]
  exact adj_initial_llp colimConstAdj (P := diaTrivFib J C) (Q := trivialFibrations C) (fun _ _ _ h _ => h) hA

private lemma projTriv_weak : projTrivCof (J := J) (C := C) ≤ diaWeak J C := by
  intro X Y f h j
  have eq := MorphismProperty.rlp_eq_of_wfs (trivialCofibrations C) (fibrations C)
  have eq' := MorphismProperty.llp_eq_of_wfs (trivialCofibrations C) (fibrations C)
  have hf : (((trivialCofibrations C).rlp).functorCategory J).llp f := eq.symm ▸ h
  have h' := proj_eval (trivialCofibrations C) j hf
  rw [eq, eq'] at h'
  exact h'.2

private lemma projTriv_of_weak [(projTrivCof (J := J) (C := C)).HasFactorization (diaFib (J := J) (C := C))]
    {A B : J ⥤ C} {f : A ⟶ B} (hf : projCof J C f) (hw : diaWeak J C f) :
    projTrivCof (J := J) (C := C) f := by
  let d := MorphismProperty.factorizationData (projTrivCof (J := J) (C := C))
    (diaFib (J := J) (C := C)) f
  have h : diaTrivFib J C d.p := by
    intro j
    refine ⟨d.hp j, ?_⟩
    haveI : WeakEquivalence (d.i.app j) := ⟨projTriv_weak _ d.hi j⟩
    haveI : WeakEquivalence (f.app j) := ⟨hw j⟩
    exact (weakEquivalence_of_precomp_of_fac (NatTrans.congr_app d.fac j)).mem
  haveI := hf _ h
  exact (projTrivCof (J := J) (C := C)).of_retract
    (RetractArrow.ofLeftLiftingProperty d.fac) d.hi

private lemma projTriv_colim {A B : J ⥤ C} {f : A ⟶ B}
    (hf : projTrivCof (J := J) (C := C) f) : WeakEquivalence (colim.map f) := by
  have h := adj_llp (colimConstAdj (J := J) (C := C)) (P := diaFib (J := J) (C := C))
    (Q := fibrations C) (fun _ _ _ h _ => h) hf
  rw [MorphismProperty.llp_eq_of_wfs (trivialCofibrations C) (fibrations C)] at h
  exact ⟨h.2⟩

private lemma coprod_inl_proj {A B : J ⥤ C} (hB : projCofObj B) :
    projCof J C (coprod.inl : A ⟶ A ⨿ B) := by
  let s := IsPushout.of_hasBinaryCoproduct' A B
  exact (projCof J C).of_isPushout s hB

private lemma coprod_inr_proj {A B : J ⥤ C} (hA : projCofObj A) :
    projCof J C (coprod.inr : B ⟶ A ⨿ B) := by
  let s := IsPushout.of_hasBinaryCoproduct' A B
  exact (projCof J C).of_isPushout s.flip hA

private lemma proj_colimWeak
    [(projCof J C).HasFactorization (diaTrivFib J C)]
    [(projTrivCof (J := J) (C := C)).HasFactorization (diaFib (J := J) (C := C))]
    {A B : J ⥤ C} (hA : projCofObj A) (hB : projCofObj B)
    (f : A ⟶ B) (hf : diaWeak J C f) : WeakEquivalence (colim.map f) := by
  let d := MorphismProperty.factorizationData (projCof J C) (diaTrivFib J C)
    (coprod.desc f (𝟙 B))
  let i := coprod.inl ≫ d.i
  let s := coprod.inr ≫ d.i
  have hi : projCof J C i := (projCof J C).comp_mem _ _ (coprod_inl_proj hB) d.hi
  have hs : projCof J C s := (projCof J C).comp_mem _ _ (coprod_inr_proj hA) d.hi
  have ei : i ≫ d.p = f := by erw [show i = coprod.inl ≫ d.i from rfl, Category.assoc, d.fac, coprod.inl_desc]
  have es : s ≫ d.p = 𝟙 _ := by erw [show s = coprod.inr ≫ d.i from rfl, Category.assoc, d.fac, coprod.inr_desc]
  have hwi : diaWeak J C i := by
    intro j
    haveI : WeakEquivalence (f.app j) := ⟨hf j⟩
    haveI : WeakEquivalence (d.p.app j) := ⟨(d.hp j).2⟩
    exact (weakEquivalence_of_postcomp_of_fac (NatTrans.congr_app ei j)).mem
  have hws : diaWeak J C s := by
    intro j
    haveI : WeakEquivalence (d.p.app j) := ⟨(d.hp j).2⟩
    exact (weakEquivalence_of_postcomp_of_fac (NatTrans.congr_app es j)).mem
  haveI := projTriv_colim (projTriv_of_weak hs hws)
  haveI : WeakEquivalence (colim.map d.p) :=
    weakEquivalence_of_precomp_of_fac (by rw [← CategoryTheory.Functor.map_comp, es, CategoryTheory.Functor.map_id])
  haveI := projTriv_colim (projTriv_of_weak hi hwi)
  rw [← ei, CategoryTheory.Functor.map_comp]
  infer_instance

end

section

variable {J I : Type w} [SmallCategory J] [SmallCategory I]
variable {C : Type u} [Category.{w} C] [ModelCategory C]
  [HasLimitsOfSize.{w,w} C] [HasColimitsOfSize.{w,w} C]
variable (p : J ⥤ I)

private abbrev terminalWeak (B : J ⥤ C) : Prop :=
  ∀ ⦃a b : J⦄ (f : a ⟶ b), IsIso (p.map f) → WeakEquivalence (B.map f)

private lemma diaTrivFib_le_diaWeak : diaTrivFib J C ≤ diaWeak J C :=
  fun _ _ _ h j => (h j).2

private lemma projCofObj_of_projCof {A B : J ⥤ C} (hA : projCofObj A)
    {f : A ⟶ B} (hf : projCof J C f) : projCofObj B := by
  simpa using! (projCof J C).comp_mem _ _ hA hf

private lemma terminalWeak_of_comparison {B : J ⥤ C} {X : I ⥤ C}
    (r : B ⟶ p ⋙ X) (hr : diaWeak J C r) : terminalWeak p B := by
  intro a b f h
  letI := h
  haveI : WeakEquivalence (r.app a) := ⟨hr a⟩
  haveI : WeakEquivalence (r.app b) := ⟨hr b⟩
  haveI : WeakEquivalence ((p ⋙ X).map f) :=
    (inferInstance : WeakEquivalence (X.map (p.map f)))
  exact weakEquivalence_of_postcomp_of_fac (r.naturality f)

private lemma lan_colimWeak [ (projCof J C).HasFactorization (diaTrivFib J C)]
    (hunit : ∀ B : J ⥤ C, projCofObj B → terminalWeak p B →
      diaWeak J C (p.lanUnit.app B))
    (hcol : ∀ {A B : J ⥤ C}, projCofObj A → projCofObj B →
      ∀ f : A ⟶ B, diaWeak J C f → WeakEquivalence (colim.map f))
    {A B : J ⥤ C} (ha : projCofObj A) (hb : projCofObj B)
    (hAa : terminalWeak p A) (hBb : terminalWeak p B)
    (f : p.lan.obj A ⟶ p.lan.obj B) (hf : diaWeak I C f) :
    WeakEquivalence (colim.map f) := by
  let f' : A ⟶ p ⋙ p.lan.obj B := p.lanUnit.app A ≫ ((Functor.whiskeringLeft J I C).obj p).map f
  have hf' : diaWeak J C f' := by
    intro j
    exact (weakEquivalences C).comp_mem _ _ (hunit A ha hAa j) (hf (p.obj j))
  let d := MorphismProperty.factorizationData (projCof J C) (diaTrivFib J C) f'
  have hZ : projCofObj d.Z := projCofObj_of_projCof ha d.hi
  have hp : diaWeak J C d.p := diaTrivFib_le_diaWeak d.p d.hp
  have hi : diaWeak J C d.i := by
    intro j
    haveI : WeakEquivalence (d.p.app j) := ⟨hp j⟩
    haveI : WeakEquivalence (f'.app j) := ⟨hf' j⟩
    exact (weakEquivalence_of_postcomp_of_fac (NatTrans.congr_app d.fac j)).mem
  let uB := p.lanUnit.app B
  letI := hb d.p d.hp
  let sq : CommSq (initial.to d.Z) (initial.to B) d.p uB := ⟨by simp⟩
  let l := sq.lift
  have hl : diaWeak J C l := by
    intro j
    haveI : WeakEquivalence (d.p.app j) := ⟨hp j⟩
    haveI : WeakEquivalence (uB.app j) := ⟨hunit B hb hBb j⟩
    exact (weakEquivalence_of_postcomp_of_fac (NatTrans.congr_app sq.fac_right j)).mem
  let adj := p.lanAdjunction C
  let a := (adj.homEquiv d.Z (p.lan.obj B)).symm d.p
  have eqA : p.lan.map d.i ≫ a = f := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply, d.fac]
    have h := adj.homEquiv_naturality_right (𝟙 (p.lan.obj A)) f
    rw [Category.id_comp, adj.homEquiv_id] at h
    simpa only [f', adj, p.lanAdjunction_unit] using! h.symm
  have eqB : p.lan.map l ≫ a = 𝟙 _ := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
    change l ≫ d.p = _
    rw [show l ≫ d.p = uB from sq.fac_right]
    simpa only [uB, adj, p.lanAdjunction_unit] using! (adj.homEquiv_id B).symm
  have lanweak {A' B' : J ⥤ C} (g : A' ⟶ B')
      (h : WeakEquivalence (colim.map g)) : WeakEquivalence (colim.map (p.lan.map g)) := by
    let e := p.lanCompColimIso (H := C)
    apply (weakEquivalence_iff _).2
    refine ((weakEquivalences C).arrow_mk_iso_iff
      (Arrow.isoMk (e.app A') (e.app B') (e.hom.naturality g).symm)).2 h.mem
  haveI := lanweak d.i (hcol ha hZ _ hi)
  haveI := lanweak l (hcol hb hZ _ hl)
  have eq : colim.map (p.lan.map l) ≫ colim.map a = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, eqB, CategoryTheory.Functor.map_id]
  haveI : WeakEquivalence (colim.map a) := weakEquivalence_of_precomp_of_fac eq
  rw [← eqA, CategoryTheory.Functor.map_comp]
  infer_instance

private abbrev lanGood (X : I ⥤ C) : Prop :=
  ∃ B : J ⥤ C, projCofObj B ∧ terminalWeak p B ∧ Nonempty (p.lan.obj B ≅ X)

private lemma lanGood_colimWeak
    [(projCof J C).HasFactorization (diaTrivFib J C)]
    (hunit : ∀ B : J ⥤ C, projCofObj B → terminalWeak p B →
      diaWeak J C (p.lanUnit.app B))
    (hcol : ∀ {A B : J ⥤ C}, projCofObj A → projCofObj B →
      ∀ f : A ⟶ B, diaWeak J C f → WeakEquivalence (colim.map f))
    {X Y : I ⥤ C} (hX : lanGood p X) (hY : lanGood p Y)
    (f : X ⟶ Y) (hf : diaWeak I C f) : WeakEquivalence (colim.map f) := by
  obtain ⟨A, ha, hAa, ⟨eA⟩⟩ := hX
  obtain ⟨B, hb, hBb, ⟨eB⟩⟩ := hY
  let g := eA.hom ≫ f ≫ eB.inv
  have hg : diaWeak I C g := by
    intro i
    haveI : WeakEquivalence (f.app i) := ⟨hf i⟩
    exact (show WeakEquivalence (eA.hom.app i ≫ f.app i ≫ eB.inv.app i) from inferInstance).mem
  have hw := lan_colimWeak p hunit hcol ha hb hAa hBb g hg
  apply (weakEquivalence_iff _).2
  exact ((weakEquivalences C).arrow_mk_iso_iff
    (Arrow.isoMk (colim.mapIso eA) (colim.mapIso eB) (by
      change colim.map eA.hom ≫ colim.map f = colim.map g ≫ colim.map eB.hom
      have h : g ≫ eB.hom = eA.hom ≫ f := by simp [g]
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]))).1 hw.mem

private noncomputable def lanDeformation
    [(projCof J C).HasFactorization (diaTrivFib J C)]
    (cover : ∀ i : I, ∃ j : J, p.obj j = i)
    (S : (J ⥤ C) ⥤ (J ⥤ C)) (r : S ⟶ 𝟭 _)
    (hS : ∀ X, projCofObj (S.obj X)) (hr : ∀ X, diaWeak J C (r.app X))
    (hunit : ∀ B : J ⥤ C, projCofObj B → terminalWeak p B →
      diaWeak J C (p.lanUnit.app B))
    (hcol : ∀ {A B : J ⥤ C}, projCofObj A → projCofObj B →
      ∀ f : A ⟶ B, diaWeak J C f → WeakEquivalence (colim.map f))
    (hpObj : ∀ B : J ⥤ C, projCofObj B → ∀ i, IsCofibrant ((p.lan.obj B).obj i))
    (hpCol : ∀ B : J ⥤ C, projCofObj B → IsCofibrant (colimit (p.lan.obj B))) :
    ColimitDeformation I C where
  good := lanGood p
  replace := (Functor.whiskeringLeft J I C).obj p ⋙ S ⋙ p.lan
  comparison := Functor.whiskerRight
      (Functor.whiskerLeft ((Functor.whiskeringLeft J I C).obj p) r) p.lan ≫
        (p.lanAdjunction C).counit
  good_replace X := ⟨S.obj (p ⋙ X), hS _, terminalWeak_of_comparison p (r.app _) (hr _),
    ⟨Iso.refl _⟩⟩
  comparison_weak X i := by
    obtain ⟨j, rfl⟩ := cover i
    let B := S.obj (p ⋙ X)
    let a := p.lan.map (r.app (p ⋙ X)) ≫ (p.lanAdjunction C).counit.app X
    have he : (p.lanUnit.app B).app j ≫ a.app (p.obj j) = (r.app (p ⋙ X)).app j := by
      have hn := NatTrans.congr_app (p.lanUnit.naturality (r.app (p ⋙ X))) j
      change (r.app (p ⋙ X)).app j ≫ (p.lanUnit.app (p ⋙ X)).app j =
        (p.lanUnit.app B).app j ≫ (p.lan.map (r.app (p ⋙ X))).app (p.obj j) at hn
      change (p.lanUnit.app B).app j ≫
        ((p.lan.map (r.app (p ⋙ X))).app (p.obj j) ≫ ((p.lanAdjunction C).counit.app X).app
          (p.obj j)) = _
      rw [← Category.assoc, ← hn, Category.assoc,
        p.lanUnit_app_app_lanAdjunction_counit_app_app, Category.comp_id]
    haveI : WeakEquivalence ((p.lanUnit.app B).app j) :=
      ⟨hunit B (hS _) (terminalWeak_of_comparison p (r.app _) (hr _)) j⟩
    haveI : WeakEquivalence ((r.app (p ⋙ X)).app j) := ⟨hr _ j⟩
    exact (weakEquivalence_of_precomp_of_fac he).mem
  colim_weak := lanGood_colimWeak p hunit hcol
  obj_cofibrant := by
    intro _ X h i
    obtain ⟨B, hB, _, ⟨e⟩⟩ := h
    haveI := hpObj B hB i
    rw [isCofibrant_iff, show initial.to (X.obj i) = initial.to _ ≫ (e.app i).hom by simp]
    infer_instance
  colim_cofibrant := by
    intro _ X h
    obtain ⟨B, hB, _, ⟨e⟩⟩ := h
    let iso : colimit (p.lan.obj B) ≅ colimit X := colim.mapIso e
    haveI : IsCofibrant (colimit (p.lan.obj B)) := hpCol B hB
    haveI : Cofibration (initial.to (colimit (p.lan.obj B))) := (isCofibrant_iff _).1 inferInstance
    rw [isCofibrant_iff, show initial.to (colimit X) = initial.to _ ≫ iso.hom by simp]
    infer_instance

end


section

variable {J K : Type w} [SmallCategory J] [SmallCategory K]
variable {C : Type u} [Category.{w} C] [HasLimitsOfSize.{w,w} C]

private lemma roots_limit_lifting {L : Type w} [SmallCategory L] {R : Type w}
    (r : R → L) (hr : ∀ a : L, Nonempty (Unique (Σ x : R, r x ⟶ a)))
    {X Y : L ⥤ C} (g : X ⟶ Y) {V W : C} (p : V ⟶ W)
    (h : ∀ x, HasLiftingProperty p (g.app (r x))) :
    HasLiftingProperty p (lim.map g) where
  sq_hasLift {t b} sq := by
    letI uniq (a : L) : Unique (Σ x : R, r x ⟶ a) := (hr a).some
    let q (a : L) : Σ x : R, r x ⟶ a := default
    let s (x : R) : CommSq (t ≫ limit.π X (r x)) p (g.app (r x))
        (b ≫ limit.π Y (r x)) := ⟨by
      rw [Category.assoc, ← limMap_π, ← Category.assoc]
      exact (congrArg (fun f => f ≫ limit.π Y (r x)) sq.w).trans (Category.assoc _ _ _)⟩
    letI (x : R) : HasLiftingProperty p (g.app (r x)) := h x
    let z (x : R) := (s x).lift
    let c : Cone X :=
      ⟨W, {
        app a := z (q a).1 ≫ X.map (q a).2
        naturality := by
          intro a a' f
          have e : (⟨(q a).1, (q a).2 ≫ f⟩ : Σ x : R, r x ⟶ a') = q a' :=
            Subsingleton.elim _ _
          have he := congrArg (fun k : Σ x : R, r x ⟶ a' => z k.1 ≫ X.map k.2) e
          change 𝟙 W ≫ (z (q a').1 ≫ X.map (q a').2) = (z (q a).1 ≫ X.map (q a).2) ≫ X.map f
          simpa only [Category.id_comp, CategoryTheory.Functor.map_comp,
            Category.assoc] using he.symm }⟩
    refine ⟨⟨⟨limit.lift X c, ?_, ?_⟩⟩⟩
    · apply limit.hom_ext
      intro a
      rw [Category.assoc, limit.lift_π, ← Category.assoc]
      change (p ≫ z (q a).1) ≫ X.map (q a).2 = t ≫ limit.π X a
      rw [show p ≫ z (q a).1 = t ≫ limit.π X (r (q a).1) from (s _).fac_left,
        Category.assoc, limit.w]
    · apply limit.hom_ext
      intro a
      change (limit.lift X c ≫ limMap g) ≫ limit.π Y a = _
      rw [Category.assoc, limMap_π, ← Category.assoc, limit.lift_π]
      change (z (q a).1 ≫ X.map (q a).2) ≫ g.app a = b ≫ limit.π Y a
      rw [Category.assoc, g.naturality, ← Category.assoc,
        show z (q a).1 ≫ g.app (r (q a).1) = b ≫ limit.π Y (r (q a).1) from (s _).fac_right,
        Category.assoc, limit.w]

private lemma ran_map_comparison (k : K ⥤ J) {X Y : K ⥤ C} (g : X ⟶ Y) (a : J) :
    (k.ran.map g).app a ≫ (k.ranObjObjIsoLimit Y a).hom =
      (k.ranObjObjIsoLimit X a).hom ≫ lim.map (Functor.whiskerLeft (StructuredArrow.proj a k) g) := by
  apply limit.hom_ext
  intro b
  change ((k.ran.map g).app a ≫ (k.ranObjObjIsoLimit Y a).hom) ≫ limit.π _ b =
    ((k.ranObjObjIsoLimit X a).hom ≫ limMap (Functor.whiskerLeft (StructuredArrow.proj a k) g)) ≫
      limit.π _ b
  erw [Category.assoc, k.ranObjObjIsoLimit_hom_π, ← Category.assoc, ← (k.ran.map g).naturality b.hom,
    Category.assoc, Category.assoc, limMap_π]
  erw [← Category.assoc (k.ranObjObjIsoLimit X a).hom, k.ranObjObjIsoLimit_hom_π, Category.assoc]
  congr 1
  exact NatTrans.congr_app (k.ranCounit.naturality g) b.right

private lemma ran_preserves_pointwise_rlp
    (k : K ⥤ J) (R : J → Type w) (r : ∀ a, R a → StructuredArrow a k)
    (hr : ∀ a b, Nonempty (Unique (Σ x : R a, r a x ⟶ b)))
    (P : MorphismProperty C) :
    (P.rlp.functorCategory K) ≤ (P.rlp.functorCategory J).inverseImage k.ran := by
  intro X Y g hg a
  have h : P.rlp (lim.map (Functor.whiskerLeft (StructuredArrow.proj a k) g)) := by
    intro V W p hp
    exact roots_limit_lifting (r a) (hr a) _ p (fun x => hg (r a x).right _ hp)
  exact (P.rlp.arrow_mk_iso_iff (Arrow.isoMk (k.ranObjObjIsoLimit X a)
    (k.ranObjObjIsoLimit Y a) (ran_map_comparison k g a).symm)).2 h
end

section

variable {J : Type w} [SmallCategory J]
variable {C : Type u} [Category.{w} C] [ModelCategory C]
  [HasLimitsOfSize.{w,w} C] [HasColimitsOfSize.{w,w} C]

private lemma const_projObj {e : J} (he : IsInitial e) (x : C)
    [IsCofibrant x] : projCofObj ((Functor.const J).obj x) := by
  let adj : (Functor.const J : C ⥤ J ⥤ C) ⊣ (evaluation J C).obj e :=
    Adjunction.mkOfHomEquiv {
      homEquiv := fun X Y => {
        toFun := fun f => f.app e
        invFun := fun f => {
          app j := f ≫ Y.map (he.to j)
          naturality := by
            intro a b g
            change 𝟙 _ ≫ _ = _
            have eq : he.to a ≫ g = he.to b := he.hom_ext _ _
            simp only [Category.id_comp, Category.assoc, ← Y.map_comp, eq] }
        left_inv := by
          intro f
          ext j
          simpa using! (f.naturality (he.to j)).symm
        right_inv := by
          intro f
          have e := he.hom_ext (he.to e) (𝟙 e)
          simp [e] }
      homEquiv_naturality_left_symm := by intros; ext; simp
      homEquiv_naturality_right := by intros; rfl }
  apply adj_initial_llp adj (P := trivialFibrations C) (Q := diaTrivFib J C)
    (fun _ _ _ h => h e)
  rw [MorphismProperty.llp_eq_of_wfs (cofibrations C) (trivialFibrations C)]
  exact (cofibration_iff _).1 ((isCofibrant_iff _).1 ‹IsCofibrant x›)

private lemma weak_initial_leg {e : J} (he : IsInitial e)
    [(projCof J C).HasFactorization (diaTrivFib J C)]
    [(projTrivCof (J := J) (C := C)).HasFactorization (diaFib (J := J) (C := C))]
    (B : J ⥤ C) (hB : projCofObj B)
    (hW : ∀ ⦃x y : J⦄ (f : x ⟶ y), WeakEquivalence (B.map f)) :
    WeakEquivalence (colimit.ι B e) := by
  let x := B.obj e
  let D := (Functor.const J).obj x
  let j : D ⟶ B := {
    app k := B.map (he.to k)
    naturality := by
      intro a b f
      change 𝟙 _ ≫ _ = _
      have q := he.hom_ext (he.to a ≫ f) (he.to b)
      rw [Category.id_comp, ← B.map_comp, q] }
  haveI : IsCofibrant x := projObj_eval hB e
  haveI := proj_colimWeak (const_projObj he x) hB j (fun k => (hW (he.to k)).mem)
  haveI : IsConnected J := isConnected_of_isInitial J he
  let E := (isColimitConstCocone J x).coconePointUniqueUpToIso (colimit.isColimit D)
  have eq₁ : E.hom = colimit.ι D e := by
    have h := (isColimitConstCocone J x).fac (colimit.cocone D) e
    change 𝟙 x ≫ E.hom = _ at h
    exact (Category.id_comp E.hom).symm.trans h
  have eq : E.hom ≫ colim.map j = colimit.ι B e := by
    erw [eq₁, colimit.ι_map]
    change B.map (he.to e) ≫ _ = _
    have h := he.hom_ext (he.to e) (𝟙 e)
    rw [h, B.map_id, Category.id_comp]
  haveI heIso : IsIso E.hom := E.isIso_hom
  have hw : WeakEquivalence (E.hom ≫ colim.map j) := inferInstance
  exact eq ▸ hw

end

section

variable {I : Type w} [SmallCategory I]
variable {C : Type u} [Category.{w} C] [ModelCategory C]
  [HasLimitsOfSize.{w,w} C] [HasColimitsOfSize.{w,w} C]

private noncomputable def fiberFactor (i : I) {P Q : MorphismProperty C}
    [P.HasFunctorialFactorization Q] [Q.RespectsIso] (h : P ≤ Q.llp) :
    ((Q.functorCategory (Fat.Fiber i)).llp).FunctorialFactorizationData
      (Q.functorCategory (Fat.Fiber i)) :=
  gradedFactorization (MorphismProperty.functorialFactorizationData P Q)
    (fun a : Fat.Fiber i => a.str.1)
    (fun {_ _} f => Fat.degree_le f.1)
    (fun {a b} f h => by
      have e := Fat.eq_of_degree_le f.1 h.ge
      cases a
      cases b
      cases e
      rfl)
    (fun _ f => Subtype.ext (Fat.eq_id f.1)) h

local instance (i : I) [(cofibrations C).HasFunctorialFactorization (trivialFibrations C)] :
    (projCof (Fat.Fiber i) C).HasFunctorialFactorization (diaTrivFib (Fat.Fiber i) C) :=
  ⟨⟨fiberFactor i (MorphismProperty.llp_eq_of_wfs (cofibrations C) (trivialFibrations C)).ge⟩⟩

local instance (i : I) [(trivialCofibrations C).HasFunctorialFactorization (fibrations C)] :
    (projTrivCof (J := Fat.Fiber i) (C := C)).HasFunctorialFactorization
      (diaFib (J := Fat.Fiber i) (C := C)) :=
  ⟨⟨fiberFactor i (MorphismProperty.llp_eq_of_wfs (trivialCofibrations C) (fibrations C)).ge⟩⟩

private lemma fiber_restrict_cof (i : I) {B : Fat I ⥤ C} (hB : projCofObj B) :
    projCofObj (Fat.fiberInclusion i ⋙ B) := by
  let k := Fat.fiberInclusion i
  apply adj_initial_llp (k.ranAdjunction C) (P := diaTrivFib (Fat I) C)
    (Q := diaTrivFib (Fat.Fiber i) C) _ hB
  have h := ran_preserves_pointwise_rlp k (Fat.RootIndex i) (Fat.fiberRoot i)
    (fun _ a => Fat.fiberRoots a) (cofibrations C)
  rw [MorphismProperty.rlp_eq_of_wfs (cofibrations C) (trivialFibrations C)] at h
  exact h

private lemma weak_over_vertex
    [(cofibrations C).HasFunctorialFactorization (trivialFibrations C)]
    [(trivialCofibrations C).HasFunctorialFactorization (fibrations C)]
    (B : Fat I ⥤ C) (hB : projCofObj B) (hW : terminalWeak Fat.endpoint B) (i : I) :
    WeakEquivalence (colimit.ι (CostructuredArrow.proj Fat.endpoint i ⋙ B) (Fat.overVertex i)) := by
  let k := Fat.fiberInclusion i
  let e := Fat.fiberVertex i
  let D := CostructuredArrow.proj Fat.endpoint i ⋙ B
  let E := k ⋙ B
  let g : colimit E ⟶ colimit D := colimit.pre D (Fat.fiberOver i)
  let c : Cocone D := {
    pt := colimit E
    ι := {
      app a := B.map (Fat.shiftFace a) ≫ colimit.ι E ((Fat.appendFiber i).obj a)
      naturality := by
        intro a b f
        have q := congrArg (fun h : a ⟶ (Fat.appendOver i).obj b => h.left)
          ((Fat.oldFace i).naturality f)
        change f.left ≫ Fat.shiftFace b = Fat.shiftFace a ≫ Fat.appendMap f at q
        change B.map f.left ≫ B.map (Fat.shiftFace b) ≫ _ = _
        erw [← Category.assoc, ← B.map_comp, q, B.map_comp, Category.assoc]
        rw [show B.map (Fat.appendMap f) ≫ colimit.ι E ((Fat.appendFiber i).obj b) =
          colimit.ι E ((Fat.appendFiber i).obj a) from colimit.w E ((Fat.appendFiber i).map f)]
        exact (Category.comp_id _).symm } }
  let s : colimit D ⟶ colimit E := colimit.desc D c
  have hsg : s ≫ g = 𝟙 _ := by
    apply colimit.hom_ext
    intro a
    rw [colimit.ι_desc_assoc, Category.comp_id]
    change (B.map (Fat.shiftFace a) ≫ colimit.ι E ((Fat.appendFiber i).obj a)) ≫ g = _
    erw [Category.assoc]
    erw [show colimit.ι E ((Fat.appendFiber i).obj a) ≫ g =
      colimit.ι D ((Fat.appendOver i).obj a) from colimit.ι_pre D (Fat.fiberOver i) _]
    exact colimit.w D ((Fat.oldFace i).app a)
  have hE (a b : Fat.Fiber i) (f : a ⟶ b) : WeakEquivalence (E.map f) := by
    apply hW
    have eq := Fat.endpoint_zero_comp f
    let q := eqToIso a.end_eq
    let r := eqToIso b.end_eq
    haveI : IsIso r.hom := r.isIso_hom
    haveI : IsIso q.hom := q.isIso_hom
    exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ r.isIso_hom q.isIso_hom eq
  have heE := weak_initial_leg (Fat.fiberVertex_initial i) E (fiber_restrict_cof i hB) hE
  let d := Fat.overVertex i
  haveI hnew : WeakEquivalence (B.map (Fat.firstFace d)) :=
    hW _ (by rw [Fat.endpoint_firstFace]; exact (Iso.refl i).isIso_hom)
  haveI hold : WeakEquivalence (B.map (Fat.shiftFace d)) :=
    hW _ (by rw [Fat.endpoint_shiftFace]; exact (Iso.refl i).isIso_hom)
  have eq₁ : B.map (Fat.firstFace d) ≫ colimit.ι E ((Fat.appendFiber i).obj d) =
      colimit.ι E e := colimit.w E (show e ⟶ (Fat.appendFiber i).obj d from ⟨Fat.firstFace d, rfl⟩)
  haveI : WeakEquivalence (colimit.ι E ((Fat.appendFiber i).obj d)) :=
    ⟨(weakEquivalences C).of_precomp _ _ hnew.mem (eq₁.symm ▸ heE.mem)⟩
  have hw : WeakEquivalence (colimit.ι D d ≫ s) := by
    rw [colimit.ι_desc]
    change WeakEquivalence (B.map (Fat.shiftFace d) ≫ colimit.ι E ((Fat.appendFiber i).obj d))
    exact ⟨(weakEquivalences C).comp_mem _ _ hold.mem
      (show WeakEquivalence (colimit.ι E ((Fat.appendFiber i).obj d)) from inferInstance).mem⟩
  have hs' : RetractArrow (colimit.ι D d) (colimit.ι D d ≫ s) := {
    i := Arrow.homMk (𝟙 _) s (Category.id_comp _)
    r := Arrow.homMk (𝟙 _) g (by
      change 𝟙 _ ≫ colimit.ι D d = (colimit.ι D d ≫ s) ≫ g
      rw [Category.id_comp, Category.assoc, hsg, Category.comp_id])
    retract := by ext <;> simp [hsg] }
  exact ⟨(weakEquivalences C).of_retract hs' hw.mem⟩

private theorem fat_lan_unit
    [(cofibrations C).HasFunctorialFactorization (trivialFibrations C)]
    [(trivialCofibrations C).HasFunctorialFactorization (fibrations C)]
    (B : Fat I ⥤ C) (hB : projCofObj B) (hW : terminalWeak Fat.endpoint B) :
    diaWeak (Fat I) C (Fat.endpoint.lanUnit.app B) := by
  intro x
  let i := Fat.endpoint.obj x
  let D := CostructuredArrow.proj Fat.endpoint i ⋙ B
  let a := CostructuredArrow.mk (S := Fat.endpoint) (Y := x) (𝟙 i)
  let b := (Fat.appendOver i).obj a
  have hv := weak_over_vertex B hB hW i
  haveI hnew : WeakEquivalence (B.map (Fat.firstFace a)) :=
    hW _ (by rw [Fat.endpoint_firstFace]; exact (Iso.refl i).isIso_hom)
  haveI hold : WeakEquivalence (B.map (Fat.shiftFace a)) :=
    hW _ (by rw [Fat.endpoint_shiftFace]; exact (Iso.refl i).isIso_hom)
  have hn : B.map (Fat.firstFace a) ≫ colimit.ι D b =
      colimit.ι D (Fat.overVertex i) := colimit.w D ((Fat.newFace i).app a)
  have hb : WeakEquivalence (colimit.ι D b) :=
    ⟨(weakEquivalences C).of_precomp _ _ hnew.mem (hn.symm ▸ hv.mem)⟩
  have ho : B.map (Fat.shiftFace a) ≫ colimit.ι D b =
      colimit.ι D a := colimit.w D ((Fat.oldFace i).app a)
  have ha : WeakEquivalence (colimit.ι D a) :=
    ⟨ho ▸ (weakEquivalences C).comp_mem _ _ hold.mem hb.mem⟩
  have h := Fat.endpoint.leftKanExtensionUnit_leftKanExtensionObjIsoColimit_hom B x
  change (Fat.endpoint.lanUnit.app B).app x ≫ (Fat.endpoint.leftKanExtensionObjIsoColimit B i).hom =
    colimit.ι D a at h
  let is := Fat.endpoint.leftKanExtensionObjIsoColimit B i
  have hIso := (weakEquivalences C).of_isIso is.hom
  exact (weakEquivalences C).of_postcomp _ _ hIso (h.symm ▸ ha.mem)

end

section

variable {I : Type w} [SmallCategory I]
variable {C : Type u} [Category.{w} C] [ModelCategory C]
  [HasLimitsOfSize.{w,w} C] [HasColimitsOfSize.{w,w} C]

private noncomputable def fatFactor {P Q : MorphismProperty C} [P.HasFunctorialFactorization Q]
    [Q.RespectsIso] (h : P ≤ Q.llp) :
    ((Q.functorCategory (Fat I)).llp).FunctorialFactorizationData (Q.functorCategory (Fat I)) :=
  gradedFactorization (MorphismProperty.functorialFactorizationData P Q) Fat.degree
    (fun {_ _} f => Fat.degree_le f) (fun {_ _} f e => Fat.eq_of_degree_le f e.ge) (fun _ f => Fat.eq_id f) h

local instance [(cofibrations C).HasFunctorialFactorization (trivialFibrations C)] :
    (projCof (Fat I) C).HasFunctorialFactorization (diaTrivFib (Fat I) C) :=
  ⟨⟨fatFactor (I := I) (MorphismProperty.llp_eq_of_wfs
    (cofibrations C) (trivialFibrations C)).ge⟩⟩

local instance [(trivialCofibrations C).HasFunctorialFactorization (fibrations C)] :
    (projTrivCof (J := Fat I) (C := C)).HasFunctorialFactorization
      (diaFib (J := Fat I) (C := C)) :=
  ⟨⟨fatFactor (I := I) (MorphismProperty.llp_eq_of_wfs
    (trivialCofibrations C) (fibrations C)).ge⟩⟩

private noncomputable def initialArrow (D : Type*) [Category* D] [HasInitial D] :
    D ⥤ Arrow D where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (by simp)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

private noncomputable abbrev fatReplacementFactor
    [(cofibrations C).HasFunctorialFactorization (trivialFibrations C)] :=
  MorphismProperty.functorialFactorizationData (projCof (Fat I) C) (diaTrivFib (Fat I) C)

private noncomputable def fatReplacement
    [(cofibrations C).HasFunctorialFactorization (trivialFibrations C)] :
    (Fat I ⥤ C) ⥤ (Fat I ⥤ C) :=
  initialArrow _ ⋙ (fatReplacementFactor (I := I) (C := C)).Z

private noncomputable def fatComparison
    [(cofibrations C).HasFunctorialFactorization (trivialFibrations C)] :
    fatReplacement (I := I) (C := C) ⟶ 𝟭 _ :=
  Functor.whiskerLeft (initialArrow _) (fatReplacementFactor (I := I) (C := C)).p

private noncomputable def fatDeformation
    [(cofibrations C).HasFunctorialFactorization (trivialFibrations C)]
    [(trivialCofibrations C).HasFunctorialFactorization (fibrations C)] :
    ColimitDeformation I C :=
  lanDeformation Fat.endpoint
    (fun i => ⟨Fat.vertex i, Fat.vertex_endpoint i⟩)
    fatReplacement fatComparison
    (fun X => by
      have h := (fatReplacementFactor (I := I) (C := C)).hi ((initialArrow _).obj X)
      have e : (fatReplacementFactor (I := I) (C := C)).i.app ((initialArrow _).obj X) =
          initial.to (fatReplacement.obj X) := initialIsInitial.hom_ext _ _
      rw [e] at h
      exact h)
    (fun X j => ((fatReplacementFactor (I := I) (C := C)).hp
      ((initialArrow _).obj X) j).2)
    fat_lan_unit proj_colimWeak
    (fun _ h => projObj_eval (projObj_lan Fat.endpoint h))
    (fun _ h => projObj_colim (projObj_lan Fat.endpoint h))

end

private lemma projObj_postcomp {J : Type w} [SmallCategory J]
    {M : Type u₁} {N : Type u₂} [Category.{w} M] [Category.{w} N]
    [ModelCategory M] [ModelCategory N] [HasColimitsOfSize.{w,w} M] [HasColimitsOfSize.{w,w} N]
    (F : M ⥤ N) (hF : IsLeftQuillen F) {A : J ⥤ M} (hA : projCofObj A) :
    projCofObj (A ⋙ F) := by
  letI := hF.1
  let adj := Adjunction.ofIsLeftAdjoint F
  apply adj_initial_llp (adj.whiskerRight J) (P := diaTrivFib J M) (Q := diaTrivFib J N) _ hA
  intro X Y g hg j
  change trivialFibrations M (F.rightAdjoint.map (g.app j))
  rw [← MorphismProperty.rlp_eq_of_wfs (cofibrations M) (trivialFibrations M)]
  intro S T f hf
  apply (adj.hasLiftingProperty_iff f (g.app j)).1
  have h := hg j
  rw [← MorphismProperty.rlp_eq_of_wfs (cofibrations N) (trivialFibrations N)] at h
  exact h _ (hF.2.1 f hf)

private theorem compatibleDeformations
    {M : Type u₁} {N : Type u₂} [Category.{w} M] [Category.{w} N]
    [ModelCategory M] [ModelCategory N]
    [HasLimitsOfSize.{w, w} M] [HasColimitsOfSize.{w, w} M]
    [HasLimitsOfSize.{w, w} N] [HasColimitsOfSize.{w, w} N]
    [(cofibrations M).HasFunctorialFactorization (trivialFibrations M)]
    [(trivialCofibrations M).HasFunctorialFactorization (fibrations M)]
    [(cofibrations N).HasFunctorialFactorization (trivialFibrations N)]
    [(trivialCofibrations N).HasFunctorialFactorization (fibrations N)]
    (F : M ⥤ N) (hF : IsLeftQuillen F) (I : Type w) [SmallCategory I] :
    ∃ (RM : ColimitDeformation I M) (RN : ColimitDeformation I N),
      ∀ (A : I ⥤ M), RM.good A → RN.good (A ⋙ F) := by
  refine ⟨fatDeformation, fatDeformation, ?_⟩
  intro X hX
  obtain ⟨A, hA, hW, ⟨e⟩⟩ := hX
  letI := hF.1
  refine ⟨A ⋙ F, projObj_postcomp F hF hA, ?_, ?_⟩
  · intro a b f hf
    haveI := projObj_eval hA a
    haveI := projObj_eval hA b
    haveI := hW f hf
    exact leftQuillen_map_weak F hF (A.map f)
  · haveI : F.PreservesLeftKanExtensions (Fat.endpoint : Fat I ⥤ I) := fun B => by
      letI : F.PreservesPointwiseLeftKanExtension B Fat.endpoint := fun i => inferInstance
      infer_instance
    exact ⟨((F.lanCompIsoOfPreserves (Fat.endpoint : Fat I ⥤ I)).app A).symm ≪≫ Functor.isoWhiskerRight e F⟩

private theorem postcompZigzagIso {A C D : Type*} [Category* A] [Category* C]
    [Category* D] (W : MorphismProperty C) (L : C ⥤ D) (hL : W.IsInvertedBy L)
    {U V : A ⥤ C} (h : WeakZigzag (W.functorCategory A) U V) :
    Nonempty (U ⋙ L ≅ V ⋙ L) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨t, ht⟩ := h
    let k := Functor.whiskerRight t L
    haveI : IsIso k := (NatTrans.isIso_iff_isIso_app k).2 fun X => hL (t.app X) (ht X)
    exact ⟨asIso k⟩
  | refl X => exact ⟨Iso.refl _⟩
  | symm _ _ _ h => exact ⟨h.some.symm⟩
  | trans _ _ _ _ _ h₁ h₂ => exact ⟨h₁.some ≪≫ h₂.some⟩

private noncomputable def localizedTerminal {C : Type*} [Category* C]
    (W : MorphismProperty C) (T : C) (hT : IsHomotopicallyTerminal W T) :
    IsTerminal (W.Q.obj T) := by
  classical
  let U := hT.choose
  let V := hT.choose_spec.choose
  let t := hT.choose_spec.choose_spec.choose
  have ht := hT.choose_spec.choose_spec.choose_spec
  let e := (postcompZigzagIso W W.Q W.Q_inverts ht.1).some
  let e' := (postcompZigzagIso W W.Q W.Q_inverts ht.2.1).some
  let S := W.Q.obj T
  let K : W.Localization ⥤ W.Localization := (Functor.const _).obj S
  let k : W.Q ⟶ (Functor.const C).obj S :=
    (Functor.leftUnitor W.Q).inv ≫ e.hom ≫ Functor.whiskerRight t W.Q ≫
      e'.hom ≫ (Functor.constComp C T W.Q).hom
  letI : Localization.Lifting W.Q W W.Q (𝟭 _) := ⟨Functor.rightUnitor _⟩
  letI : Localization.Lifting W.Q W ((Functor.const C).obj S) K := ⟨Iso.refl _⟩
  let ε : 𝟭 W.Localization ⟶ K :=
    Localization.liftNatTrans W.Q W _ _ _ _ k
  haveI : IsIso (k.app T) := by
    haveI := W.Q_inverts (t.app T) ht.2.2
    dsimp [k]
    infer_instance
  haveI : IsIso (ε.app S) := by
    change IsIso ((Localization.liftNatTrans W.Q W _ _ (𝟭 _) K k).app (W.Q.obj T))
    rw [Localization.liftNatTrans_app]
    infer_instance
  refine IsTerminal.ofUniqueHom (fun Y => ε.app Y ≫ inv (ε.app S)) ?_
  intro Y f
  have eq : f ≫ ε.app S = ε.app Y := by
    simpa [K] using! ε.naturality f
  rw [← eq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private lemma localization_reflects_weak
    {C : Type*} [Category* C] [ModelCategory C] {H : Type*} [Category* H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {X Y : C} (f : X ⟶ Y) (hf : IsIso (L.map f)) : WeakEquivalence f := by
  have invWeak {A B : C} (g : A ⟶ B) [WeakEquivalence g] : IsIso (L.map g) :=
    Localization.inverts L (weakEquivalences C) g ((weakEquivalence_iff _).1 inferInstance)
  wlog hX : IsCofibrant X ∧ IsCofibrant Y generalizing X Y with ih
  · obtain ⟨X', _, p, _, _⟩ := CofibrantObject.HoCat.exists_resolution X
    obtain ⟨Y', _, q, _, _⟩ := CofibrantObject.HoCat.exists_resolution Y
    have sq : CommSq (initial.to Y') (initial.to X') q (p ≫ f) := ⟨by simp⟩
    let g := sq.lift
    have eq : g ≫ q = p ≫ f := sq.fac_right
    haveI := invWeak p
    haveI := invWeak q
    haveI : IsIso (L.map g) := by
      haveI : IsIso (L.map g ≫ L.map q) := by
        rw [← L.map_comp, eq, L.map_comp]
        infer_instance
      exact IsIso.of_isIso_comp_right (L.map g) (L.map q)
    haveI := ih g inferInstance ⟨inferInstance, inferInstance⟩
    exact weakEquivalence_of_precomp_of_fac eq.symm
  letI := hX.1
  letI := hX.2
  wlog hY : IsFibrant X ∧ IsFibrant Y generalizing X Y with ih
  · let p := FibrantObject.HoCat.iResolutionObj X
    let q := FibrantObject.HoCat.iResolutionObj Y
    have sq : CommSq (f ≫ q) p (terminal.from _) (terminal.from _) := ⟨by simp⟩
    let g := sq.lift
    have eq : p ≫ g = f ≫ q := sq.fac_left
    haveI := invWeak p
    haveI := invWeak q
    haveI : IsIso (L.map g) := by
      haveI : IsIso (L.map p ≫ L.map g) := by
        rw [← L.map_comp, eq, L.map_comp]
        infer_instance
      exact IsIso.of_isIso_comp_left (L.map p) (L.map g)
    haveI := isCofibrant_of_cofibration p
    haveI := isCofibrant_of_cofibration q
    haveI := ih g inferInstance ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩
    exact weakEquivalence_of_postcomp_of_fac eq.symm
  letI := hY.1
  letI := hY.2
  let d := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f
  haveI : Cofibration d.i := (cofibration_iff _).2 d.hi
  haveI : Fibration d.p := ((mem_trivialFibrations_iff _).1 d.hp).1
  haveI : WeakEquivalence d.p := ((mem_trivialFibrations_iff _).1 d.hp).2
  haveI := isCofibrant_of_cofibration d.i
  haveI := isFibrant_of_fibration d.p
  haveI := invWeak d.p
  haveI : IsIso (L.map d.i) := by
    haveI : IsIso (L.map d.i ≫ L.map d.p) := by
      rw [← L.map_comp, d.fac]
      exact hf
    exact IsIso.of_isIso_comp_right (L.map d.i) (L.map d.p)
  obtain ⟨r, hr⟩ := map_surjective_of_isLocalization L d.Z X (inv (L.map d.i))
  have e : RightHomotopyRel (d.i ≫ r) (𝟙 X) :=
    (RightHomotopyRel.iff_map_eq L _ _).2 (by simp [hr])
  obtain ⟨P, _, ⟨h⟩⟩ := e.exists_good_pathObject
  obtain ⟨r', h', hh'⟩ := h.homotopy_extension d.i r
  have er : d.i ≫ r' = 𝟙 X := by
    rw [← h'.h₁, ← Category.assoc, hh', h.h₁]
  have er' : L.map r' = inv (L.map d.i) :=
    ((RightHomotopyRel.iff_map_eq L _ _).1 h'.rightHomotopyRel).symm.trans hr
  have e' : RightHomotopyRel (r' ≫ d.i) (𝟙 d.Z) :=
    (RightHomotopyRel.iff_map_eq L _ _).2 (by simp [er'])
  obtain ⟨P', ⟨h''⟩⟩ := e'
  haveI : WeakEquivalence (r' ≫ d.i) := (h''.weakEquivalence_iff P').2 inferInstance
  let retract : RetractArrow d.i (r' ≫ d.i) :=
    { i := Arrow.homMk d.i (𝟙 _) (by simp [← Category.assoc, er])
      r := Arrow.homMk r' (𝟙 _) (by simp)
      retract := by ext <;> simp [er] }
  haveI : WeakEquivalence d.i := (weakEquivalence_iff _).2
    ((weakEquivalences C).of_retract retract ((weakEquivalence_iff _).1 inferInstance))
  rw [← d.fac]
  infer_instance

private lemma homotopyColimitComparison
    {I : Type w} [SmallCategory I] {C : Type u} [Category.{v} C] [ModelCategory C]
    [HasColimitsOfShape I C] (R : ColimitDeformation I C) (H : HomotopyColimit I C)
    {X : I ⥤ C} (hX : R.good X) : WeakEquivalence (H.comparison.app X) := by
  let W := diagramWeak I C
  let W' := weakEquivalences C
  let K : (I ⥤ C) ⥤ C := colim
  let P := HomotopicalOver W W' K
  let S := P.FullSubcategory
  let WS := (W'.functorCategory (I ⥤ C)).inverseImage (P.ι ⋙ Over.forget K)
  have wr {A B : I ⥤ C} (f : A ⟶ B) (hf : W f) : W (R.replace.map f) := by
    intro i
    haveI := (weakEquivalence_iff (f.app i)).2 (hf i)
    haveI := (weakEquivalence_iff ((R.comparison.app A).app i)).2 (R.comparison_weak A i)
    haveI := (weakEquivalence_iff ((R.comparison.app B).app i)).2 (R.comparison_weak B i)
    have eq := NatTrans.congr_app (R.comparison.naturality f) i
    change (R.replace.map f).app i ≫ (R.comparison.app B).app i =
      (R.comparison.app A).app i ≫ f.app i at eq
    exact (weakEquivalence_iff _).1 (weakEquivalence_of_postcomp_of_fac eq)
  let β : R.replace ⋙ K ⟶ K := Functor.whiskerRight R.comparison K ≫
    (Functor.leftUnitor K).hom
  have hβ (A : I ⥤ C) (hA : R.good A) : WeakEquivalence (β.app A) := by
    change WeakEquivalence (colim.map (R.comparison.app A) ≫ 𝟙 _)
    rw [Category.comp_id]
    exact R.colim_weak (R.good_replace _) hA _ (R.comparison_weak _)
  let T : S := ⟨Over.mk H.comparison, H.isLeftApproximation.1⟩
  let B : S := ⟨Over.mk β, fun A A' f hf =>
    (weakEquivalence_iff _).1
      (R.colim_weak (R.good_replace A) (R.good_replace A') _ (wr f hf))⟩
  let D : S ⥤ S :=
    { obj := fun A =>
        ⟨Over.mk (Functor.whiskerLeft R.replace A.obj.hom ≫ β),
          fun _ _ f hf => A.property _ (wr f hf)⟩
      map := fun {U V} f => P.homMk (Over.homMk (Functor.whiskerLeft R.replace f.hom.left) (by
        ext A
        have eq := NatTrans.congr_app (Over.w f.hom) (R.replace.obj A)
        change (f.hom.left.app (R.replace.obj A) ≫ _) =
          _ at eq
        change f.hom.left.app (R.replace.obj A) ≫
          (V.obj.hom.app (R.replace.obj A) ≫ β.app A) =
            U.obj.hom.app (R.replace.obj A) ≫ β.app A
        rw [← Category.assoc, eq]))
      map_id := by
        intro A
        apply P.hom_ext
        apply (Over.forget _).map_injective
        ext Y
        rfl
      map_comp := by
        intro A A' A'' f g
        apply P.hom_ext
        apply (Over.forget _).map_injective
        ext Y
        rfl }
  let v : D ⟶ 𝟭 S :=
    { app := fun A => P.homMk (Over.homMk (Functor.whiskerRight R.comparison A.obj.left ≫
        (Functor.leftUnitor _).hom) (by
          ext Y
          change (A.obj.left.map (R.comparison.app Y) ≫ 𝟙 _) ≫ A.obj.hom.app Y =
            A.obj.hom.app (R.replace.obj Y) ≫ (K.map (R.comparison.app Y) ≫ 𝟙 _)
          rw [Category.comp_id, Category.comp_id]
          exact A.obj.hom.naturality (R.comparison.app Y)))
      naturality := by
        intro A A' f
        apply P.hom_ext
        apply (Over.forget _).map_injective
        ext Y
        change f.hom.left.app (R.replace.obj Y) ≫
            ( _ ≫ 𝟙 _) = (_ ≫ 𝟙 _) ≫ f.hom.left.app Y
        rw [Category.comp_id, Category.comp_id]
        exact (f.hom.left.naturality (R.comparison.app Y)).symm }
  let g : D ⟶ (Functor.const S).obj B :=
    { app := fun A => P.homMk (Over.homMk (Functor.whiskerLeft R.replace A.obj.hom) rfl)
      naturality := by
        intro A A' f
        apply P.hom_ext
        apply (Over.forget _).map_injective
        ext Y
        change f.hom.left.app (R.replace.obj Y) ≫ _ = _ ≫ 𝟙 _
        rw [Category.comp_id]
        exact NatTrans.congr_app (Over.w f.hom) (R.replace.obj Y) }
  have hv : (WS.functorCategory S) v := by
    intro A Y
    change W' (A.obj.left.map (R.comparison.app Y) ≫ 𝟙 _)
    simpa using! A.property _ (R.comparison_weak Y)
  have hg : WS (g.app B) := fun Y =>
    (weakEquivalence_iff _).1 (hβ _ (R.good_replace Y))
  have hB : IsHomotopicallyTerminal WS B :=
    ⟨D, (Functor.const S).obj B, g, .symm _ _ (.rel _ _ ⟨v, hv⟩), .refl _, hg⟩
  have hT : IsHomotopicallyTerminal WS T := H.isLeftApproximation.choose_spec
  let L := W'.Q
  let E : S ⥤ Over (L.obj (colimit X)) :=
    { obj := fun A => Over.mk (L.map (A.obj.hom.app X))
      map := fun f => Over.homMk (L.map (f.hom.left.app X)) (by
        change L.map (f.hom.left.app X) ≫ L.map _ = L.map _
        rw [← L.map_comp]
        exact L.congr_map (NatTrans.congr_app (Over.w f.hom) X))
      map_id := by intro A; apply (Over.forget _).map_injective; exact L.map_id _
      map_comp := by intro A A' A'' f g; apply (Over.forget _).map_injective; exact L.map_comp _ _ }
  have hE : WS.IsInvertedBy E := by
    intro A B f hf
    letI : IsIso ((Over.forget _).map (E.map f)) :=
      W'.Q_inverts (f.hom.left.app X) (hf X)
    exact isIso_of_reflects_iso (E.map f) (Over.forget _)
  let E' := Localization.lift E hE WS.Q
  let e := (localizedTerminal WS T hT).uniqueUpToIso (localizedTerminal WS B hB)
  let e' : E.obj T ≅ E.obj B :=
    ((Localization.fac E hE WS.Q).app T).symm ≪≫ E'.mapIso e ≪≫
      (Localization.fac E hE WS.Q).app B
  haveI : IsIso e'.hom.left := (Over.forget _).map_isIso e'.hom
  haveI : IsIso (L.map (β.app X)) :=
    W'.Q_inverts _ ((weakEquivalence_iff _).1 (hβ X hX))
  have eq : e'.hom.left ≫ L.map (β.app X) = L.map (H.comparison.app X) := Over.w e'.hom
  apply localization_reflects_weak L
  rw [← eq]
  infer_instance

private lemma replacement_map_weak {M : Type u₁} [Category.{w} M] [ModelCategory M]
    (Q : CofibrantReplacement M) {A B : M} (f : A ⟶ B) [WeakEquivalence f] :
    WeakEquivalence (Q.functor.map f) := by
  haveI := Q.weakEquivalence A
  haveI := Q.weakEquivalence B
  have fac : Q.functor.map f ≫ Q.comparison.app B = Q.comparison.app A ≫ f :=
    Q.comparison.naturality f
  exact weakEquivalence_of_postcomp_of_fac fac

private lemma precompose_hocolim_iff
    {I : Type w} [SmallCategory I] {C : Type u} [Category.{v} C] [ModelCategory C]
    [HasColimitsOfShape I C] (H : HomotopyColimit I C)
    {A B : I ⥤ C} (f : A ⟶ B) (hf : diagramWeak I C f) (s : Cocone B) :
    IsHomotopyColimitCocone H ((Cocone.precompose f).obj s) ↔
      IsHomotopyColimitCocone H s := by
  haveI : WeakEquivalence (H.functor.map f) :=
    (weakEquivalence_iff _).2 (H.isLeftApproximation.1 f hf)
  have eqDesc : colim.map f ≫ colimit.desc B s =
      colimit.desc A ((Cocone.precompose f).obj s) := by
    apply colimit.hom_ext
    intro i
    simp
  unfold IsHomotopyColimitCocone
  rw [← eqDesc, ← Category.assoc, ← H.comparison.naturality f, Category.assoc]
  exact weakEquivalence_precomp_iff _ _

private lemma mapCocone_precompose
    {I : Type*} [Category* I] {M : Type*} [Category* M] {N : Type*} [Category* N]
    (F : M ⥤ N) {A B : I ⥤ M} (f : A ⟶ B) (s : Cocone B) :
    F.mapCocone ((Cocone.precompose f).obj s) =
      (Cocone.precompose (Functor.whiskerRight f F)).obj (F.mapCocone s) := by
  cases s with
  | mk pt ι =>
    apply congrArg (Cocone.mk (F.obj pt))
    ext i
    exact F.map_comp _ _

private lemma mapCocone_comp
    {I : Type*} [Category* I] {M : Type*} [Category* M] {N : Type*} [Category* N]
    {P : Type*} [Category* P] (F : M ⥤ N) (G : N ⥤ P) {A : I ⥤ M} (s : Cocone A) :
    G.mapCocone (F.mapCocone s) = (F ⋙ G).mapCocone s := by
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_204690.main := by
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ F hF Q I _ HM HN X s hs
  obtain ⟨RM, RN, hGood⟩ := compatibleDeformations F hF I
  letI : F.IsLeftAdjoint := hF.1
  let G := Q.functor ⋙ F
  have hG {A B : I ⥤ M} (f : A ⟶ B) (hf : diagramWeak I M f) :
      diagramWeak I N (Functor.whiskerRight f G) := by
    intro i
    haveI : WeakEquivalence (f.app i) := (weakEquivalence_iff _).2 (hf i)
    haveI : IsCofibrant (Q.functor.obj (A.obj i)) := Q.cofibrant _
    haveI : IsCofibrant (Q.functor.obj (B.obj i)) := Q.cofibrant _
    haveI := replacement_map_weak Q (f.app i)
    exact (weakEquivalence_iff _).1 (leftQuillen_map_weak F hF (Q.functor.map (f.app i)))
  have step {Y : I ⥤ M} (hY : RM.good Y) (t : Cocone Y)
      (ht : IsHomotopyColimitCocone HM t) : IsHomotopyColimitCocone HN (G.mapCocone t) := by
    let qY : Y ⋙ Q.functor ⟶ Y :=
      Functor.whiskerLeft Y Q.comparison ≫ (Functor.rightUnitor Y).hom
    let Z := RM.replace.obj (Y ⋙ Q.functor)
    let r : Z ⟶ Y ⋙ Q.functor := RM.comparison.app (Y ⋙ Q.functor)
    let u : Cocone Z := (Cocone.precompose r).obj (Q.functor.mapCocone t)
    have hr : diagramWeak I M r := RM.comparison_weak _
    have hZ : RM.good Z := RM.good_replace _
    have hcomp : diagramWeak I M (r ≫ qY) := by
      intro i
      haveI : WeakEquivalence (r.app i) := (weakEquivalence_iff _).2 (hr i)
      haveI := Q.weakEquivalence (Y.obj i)
      simpa [qY, ← weakEquivalence_iff] using
        (show WeakEquivalence (r.app i ≫ Q.comparison.app (Y.obj i)) from inferInstance)
    haveI := homotopyColimitComparison RM HM hY
    change WeakEquivalence (HM.comparison.app Y ≫ colimit.desc Y t) at ht
    haveI := ht
    haveI := weakEquivalence_of_precomp (HM.comparison.app Y) (colimit.desc Y t)
    haveI := RM.colim_weak hZ hY (r ≫ qY) hcomp
    have fac : colimit.desc Z u ≫ Q.comparison.app t.pt =
        colim.map (r ≫ qY) ≫ colimit.desc Y t := by
      apply colimit.hom_ext
      intro i
      simp only [CategoryTheory.Category.assoc, colimit.ι_desc_assoc, colimit.ι_map_assoc,
        colimit.ι_desc]
      change (r.app i ≫ Q.functor.map (t.ι.app i)) ≫ Q.comparison.app t.pt =
        (r.app i ≫ qY.app i) ≫ t.ι.app i
      simp [qY, Category.assoc, Q.comparison.naturality (t.ι.app i)]
    haveI := Q.weakEquivalence t.pt
    haveI : WeakEquivalence (colimit.desc Z u) := weakEquivalence_of_postcomp_of_fac fac
    haveI : IsCofibrant (colimit Z) := RM.colim_cofibrant hZ
    haveI : IsCofibrant u.pt := Q.cofibrant _
    haveI := leftQuillen_map_weak F hF (colimit.desc Z u)
    haveI := homotopyColimitComparison RN HN (hGood Z hZ)
    have eqDesc : colimit.desc (Z ⋙ F) (F.mapCocone u) =
        colimit.post Z F ≫ F.map (colimit.desc Z u) := by
      apply colimit.hom_ext
      intro i
      simp [← F.map_comp]
    have hz : IsHomotopyColimitCocone HN (F.mapCocone u) := by
      unfold IsHomotopyColimitCocone
      rw [eqDesc]
      infer_instance
    apply (precompose_hocolim_iff HN (Functor.whiskerRight r F) ?_ (G.mapCocone t)).1
    · simpa [u, G, mapCocone_precompose, mapCocone_comp] using! hz
    · intro i
      haveI : WeakEquivalence (r.app i) := (weakEquivalence_iff _).2 (hr i)
      haveI : IsCofibrant (Z.obj i) := RM.obj_cofibrant hZ i
      haveI : IsCofibrant ((Y ⋙ Q.functor).obj i) := Q.cofibrant _
      exact (weakEquivalence_iff _).1
        (leftQuillen_map_weak F hF (r.app i))
  let f := RM.comparison.app X
  have hs' := (precompose_hocolim_iff HM f (RM.comparison_weak X) s).2 hs
  have hs'' := step (RM.good_replace X) _ hs'
  apply (precompose_hocolim_iff HN _ (hG f (RM.comparison_weak X)) _).1
  rwa [← mapCocone_precompose G f s]
