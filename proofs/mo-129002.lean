import OMAStatements.S_mo_129002
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Complete
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.AlgebraicTopology.RelativeCellComplex.AttachCells
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-
Crux (finite Kan fibration extension, in every universe u).
  ∀ {S T : SSet.{u}} [S.Finite] [T.Finite] (c : S ⟶ T), SSet.anodyneExtensions c →
    ∀ {P : SSet.{u}} (p : P ⟶ S), SSet.modelCategoryQuillen.J.rlp p →
      ∃ (Q : SSet.{u}) (q : Q ⟶ T) (i : P ⟶ Q),
        SSet.modelCategoryQuillen.J.rlp q ∧ IsPullback i p q c

The local Whitehead argument uses this to extend a pulled back fibration
across a finite witness for a local lifting problem.
-/

namespace OMA.LocalProjective
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite HomotopicalAlgebra MorphismProperty
open CategoryTheory.SmallObject
open OMA.S_mo_129002
universe u v v' w w' k t

noncomputable def simplicialAdjunction {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) : sheafification J ⊣ inclusion J :=
  (Functor.flipping (C := Cᵒᵖ) (D := SimplexCategoryᵒᵖ) (E := Type u)).toAdjunction.comp
    ((sheafificationAdjunction J (Type u)).whiskerRight SimplexCategoryᵒᵖ)

private lemma unit_degree {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (P : SimplicialPresheaf C)
    (n : SimplexCategoryᵒᵖ) :
    ((flipFunctor _ _ _).map ((simplicialAdjunction J).unit.app P)).app n =
      toSheafify J (P.flip.obj n) := by
  ext X x
  rfl

private lemma covers_finset {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {X : C} {I : Type v} (s : Finset I)
    (R : I → Sieve X) (hR : ∀ i, R i ∈ J X) : s.inf R ∈ J X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using J.top_mem X
  | insert i s hi ih =>
    rw [Finset.inf_insert]
    exact J.intersection_covering (hR i) ih

private lemma boundary_maps_locally_equal {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n, Presheaf.IsLocallyInjective J (((flipFunctor _ _ _).map p).app n))
    {Y : C} {n : ℕ} (a b : ((SSet.boundary.{u} n : SSet.{u})) ⟶ P.obj (op Y))
    (hab : a ≫ p.app (op Y) = b ≫ p.app (op Y)) :
    ∃ R : Sieve Y, R ∈ J Y ∧ ∀ {Z : C} (g : Z ⟶ Y), R g →
      a ≫ P.map g.op = b ≫ P.map g.op := by
  classical
  cases n with
  | zero =>
    refine ⟨⊤, J.top_mem _, fun {_} _ _ => SSet.boundary.hom_ext₀⟩
  | succ n =>
    let α (j : Fin (n + 2)) := SSet.yonedaEquiv (SSet.boundary.ι j ≫ a)
    let β (j : Fin (n + 2)) := SSet.yonedaEquiv (SSet.boundary.ι j ≫ b)
    let R (j : Fin (n + 2)) : Sieve Y :=
      Presheaf.equalizerSieve (F := P.flip.obj (op (SimplexCategory.mk n))) (α j) (β j)
    have hR (j : Fin (n + 2)) : R j ∈ J Y := by
      letI := hp (op (SimplexCategory.mk n))
      apply Presheaf.equalizerSieve_mem J (((flipFunctor _ _ _).map p).app _)
      have h := congrArg (fun t => SSet.yonedaEquiv (SSet.boundary.ι j ≫ t)) hab
      simpa only [← Category.assoc, SSet.yonedaEquiv_comp] using! h
    refine ⟨Finset.univ.inf R, covers_finset J _ R hR, ?_⟩
    intro Z g hg
    apply SSet.boundary.hom_ext
    intro j
    have hj : R j g :=
      (Finset.inf_le (f := R) (Finset.mem_univ j) : Finset.univ.inf R ≤ R j) _ hg
    apply SSet.yonedaEquiv.injective
    simpa only [Category.assoc, SSet.yonedaEquiv_comp] using! hj

private lemma locallyLifts_of_degreewise {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hi : ∀ n, Presheaf.IsLocallyInjective J (((flipFunctor _ _ _).map p).app n))
    (hs : ∀ n, Presheaf.IsLocallySurjective J (((flipFunctor _ _ _).map p).app n))
    (n : ℕ) : locallyLifts J (SSet.boundary.{u} n).ι p := by
  intro X a b sq
  let m := op (SimplexCategory.mk n)
  let f := ((flipFunctor _ _ _).map p).app m
  let s : Q.flip.obj m |>.obj (op X) := SSet.yonedaEquiv b
  letI : Presheaf.IsLocallySurjective J f := hs m
  let S := Presheaf.imageSieve f s
  have hS : S ∈ J X := Presheaf.imageSieve_mem J f s
  have hLocal {Y : C} (g : Y ⟶ X) (hg : S g) :
      ∃ R : Sieve Y, R ∈ J Y ∧ ∀ {Z : C} (h : Z ⟶ Y), R h →
        ∃ l : SSet.stdSimplex.obj (SimplexCategory.mk n) ⟶ P.obj (op Z),
          (SSet.boundary n).ι ≫ l = a ≫ P.map (h ≫ g).op ∧
          l ≫ p.app (op Z) = b ≫ Q.map (h ≫ g).op := by
    obtain ⟨t, ht⟩ := hg
    let l : SSet.stdSimplex.obj (SimplexCategory.mk n) ⟶ P.obj (op Y) :=
      SSet.yonedaEquiv.symm t
    have hl : l ≫ p.app (op Y) = b ≫ Q.map g.op := by
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, l] using! ht
    have ha : ((SSet.boundary n).ι ≫ l) ≫ p.app (op Y) =
        (a ≫ P.map g.op) ≫ p.app (op Y) := by
      simp only [Category.assoc, hl, p.naturality, reassoc_of% sq.w]
    obtain ⟨R, hR, hLift⟩ :=
      boundary_maps_locally_equal J p hi _ _ ha
    refine ⟨R, hR, fun {Z} h hh => ⟨l ≫ P.map h.op, ?_, ?_⟩⟩
    · simpa only [op_comp, Q.map_comp, P.map_comp, Category.assoc] using hLift h hh
    · rw [Category.assoc, p.naturality, ← Category.assoc, hl, Category.assoc,
        op_comp, Q.map_comp]
  choose R hR hL using @hLocal
  refine ⟨Sieve.bind S (fun {_ _} hg => R _ hg),
    J.bind_covering hS (fun {_ _} hg => hR _ hg), ?_⟩
  rintro Z _ ⟨Y, h, g, hg, hh, rfl⟩
  exact hL g hg h hh

private lemma unit_locallyLifts {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (P : SimplicialPresheaf C) (n : ℕ) :
    locallyLifts J (SSet.boundary.{u} n).ι ((simplicialAdjunction J).unit.app P) := by
  apply locallyLifts_of_degreewise
  · intro m
    rw [unit_degree]
    exact Presheaf.isLocallyInjective_toSheafify' J (P.flip.obj m)
  · intro m
    rw [unit_degree]
    exact Presheaf.isLocallySurjective_toSheafify' J (P.flip.obj m)


private lemma representable_refinement {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {F G B : Cᵒᵖ ⥤ Type u} (p : F ⟶ G) (f : B ⟶ G)
    [Presheaf.IsLocallySurjective J p] :
    ∃ (I : Type u) (X : I → C) (q : (∐ fun i => yoneda.obj (X i)) ⟶ B)
      (l : (∐ fun i => yoneda.obj (X i)) ⟶ F),
      Presheaf.IsLocallySurjective J q ∧ l ≫ p = q ≫ f := by
  let I := Σ (U V : C) (s : B.obj (op U)) (g : V ⟶ U),
    {t : F.obj (op V) // p.app (op V) t = G.map g.op (f.app (op U) s)}
  let X : I → C := fun i => i.2.1
  let A := fun i : I => yoneda.obj (X i)
  let qi (i : I) : A i ⟶ B := yonedaEquiv.symm (B.map i.2.2.2.1.op i.2.2.1)
  let li (i : I) : A i ⟶ F := yonedaEquiv.symm i.2.2.2.2.1
  let q := Sigma.desc qi
  let l := Sigma.desc li
  refine ⟨I, X, q, l, ⟨?_⟩, ?_⟩
  · intro U s
    apply J.superset_covering _ (Presheaf.imageSieve_mem J p (f.app (op U) s))
    intro V g hg
    obtain ⟨t, ht⟩ := hg
    let i : I := ⟨U, V, s, g, t, ht⟩
    use yonedaEquiv (Sigma.ι A i)
    change q.app (op V) (yonedaEquiv (Sigma.ι A i)) = B.map g.op s
    rw [← yonedaEquiv_comp, Sigma.ι_desc]
    exact yonedaEquiv.apply_symm_apply _
  · apply Sigma.hom_ext
    intro i
    simp only [q, l, Sigma.ι_desc_assoc]
    apply yonedaEquiv.injective
    simp only [qi, li, yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact i.2.2.2.2.2.trans (f.naturality_apply i.2.2.2.1.op i.2.2.1).symm


private def representableTensor {C : Type u} [SmallCategory C] (X : C) :
    SSet.{u} ⥤ SimplicialPresheaf C where
  obj A :=
    { obj := fun Y =>
        { obj := fun n => (Y.unop ⟶ X) × A.obj n
          map := fun f => ↾fun a => (a.1, A.map f a.2)
          map_id := by
            intro n
            ext a
            · rfl
            · change A.map (𝟙 n) a.2 = a.2
              simp
          map_comp := by
            intro n m k f g
            ext a
            · rfl
            · change A.map (f ≫ g) a.2 = A.map g (A.map f a.2)
              rw [A.map_comp]
              rfl }
      map := fun f =>
        { app := fun _ => ↾fun a => (f.unop ≫ a.1, a.2)
          naturality := by intros; rfl }
      map_id := by intros; ext n a <;> first | rfl | simp
      map_comp := by intros; ext n a <;> first | rfl | simp [Category.assoc] }
  map f :=
    { app := fun _ =>
        { app := fun n => ↾fun a => (a.1, f.app n a.2)
          naturality := by
            intro n m g
            ext a
            · rfl
            · exact f.naturality_apply g a.2 }
      naturality := by intros; rfl }
  map_id := by intros; rfl
  map_comp := by intros; rfl

private def representableTensorAdjunction {C : Type u} [SmallCategory C] (X : C) :
    representableTensor X ⊣ (evaluation Cᵒᵖ SSet.{u}).obj (op X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A P =>
        { toFun := fun f =>
            { app := fun n => ↾fun a => (f.app (op X)).app n (𝟙 X, a)
              naturality := by
                intro n m g
                ext a
                have h := NatTrans.naturality_apply (f.app (op X)) g
                  (show (((representableTensor X).obj A).obj (op X)).obj n from (𝟙 X, a))
                exact h }
          invFun := fun f =>
            { app := fun Y =>
                { app := fun n => ↾fun a => (P.map a.1.op).app n (f.app n a.2)
                  naturality := by
                    intro n m g
                    ext a
                    change (P.map a.1.op).app m (f.app m (A.map g a.2)) =
                      (P.obj Y).map g ((P.map a.1.op).app n (f.app n a.2))
                    have h : f.app m (A.map g a.2) =
                        (P.obj (op X)).map g (f.app n a.2) := f.naturality_apply g a.2
                    rw [h]
                    exact (P.map a.1.op).naturality_apply g _ }
              naturality := by
                intro Y Z g
                ext n a
                change (P.map (g.unop ≫ a.1).op).app n (f.app n a.2) =
                  (P.map g).app n ((P.map a.1.op).app n (f.app n a.2))
                simp only [op_comp, Functor.map_comp, NatTrans.comp_app, types_comp_apply]
                rfl }
          left_inv := by
            intro f
            ext Y n a
            have h := congrArg
              (fun q : ((representableTensor X).obj A).obj (op X) ⟶ P.obj Y =>
                q.app n (show (((representableTensor X).obj A).obj (op X)).obj n
                  from (𝟙 X, a.2))) (f.naturality a.1.op)
            change (f.app Y).app n (a.1 ≫ 𝟙 X, a.2) =
              (P.map a.1.op).app n ((f.app (op X)).app n (𝟙 X, a.2)) at h
            rw [Category.comp_id] at h
            exact h.symm
          right_inv := by
            intro f
            ext n a
            change (P.map (𝟙 X).op).app n (f.app n a) = f.app n a
            simp }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }


private structure LocalCell {C : Type u} [SmallCategory C] {A B : SSet.{u}}
    (i : A ⟶ B) {U P Q : SimplicialPresheaf C} (e : U ⟶ P) (p : P ⟶ Q) where
  site : C
  boundary : A ⟶ U.obj (op site)
  target : B ⟶ Q.obj (op site)
  exists_filler : ∃ l : B ⟶ P.obj (op site),
    i ≫ l = boundary ≫ e.app (op site) ∧ l ≫ p.app (op site) = target

private noncomputable def LocalCell.filler {C : Type u} [SmallCategory C] {A B : SSet.{u}}
    {i : A ⟶ B} {U P Q : SimplicialPresheaf C} {e : U ⟶ P} {p : P ⟶ Q}
    (c : LocalCell i e p) : B ⟶ P.obj (op c.site) :=
  c.exists_filler.choose

private lemma attach_local_lifts {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {A B : SSet.{u}} (i : A ⟶ B)
    {U P Q : SimplicialPresheaf C} (e : U ⟶ P) (p : P ⟶ Q)
    (hp : locallyLifts J i p) :
    ∃ (V : SimplicialPresheaf C) (m : U ⟶ V) (f : V ⟶ P), m ≫ f = e ∧
      ∃ c : AttachCells.{u} (fun X : C => (representableTensor X).map i) m,
        Nonempty (c.ι ≃ LocalCell i e p) ∧
      ∀ (X : C) (a : A ⟶ U.obj (op X)) (b : B ⟶ Q.obj (op X)),
        CommSq a i ((e ≫ p).app (op X)) b →
        ∃ R : Sieve X, R ∈ J X ∧
          ∀ ⦃Y : C⦄ (g : Y ⟶ X), R g →
            ∃ l : B ⟶ V.obj (op Y),
              i ≫ l = a ≫ U.map g.op ≫ m.app (op Y) ∧
              l ≫ (f ≫ p).app (op Y) = b ≫ Q.map g.op := by
  let I := LocalCell i e p
  let F (j : I) := representableTensor j.site
  let adj (j : I) := representableTensorAdjunction j.site
  let D (j : I) := (F j).obj A
  let E (j : I) := (F j).obj B
  let bnd (j : I) : D j ⟶ U := ((adj j).homEquiv _ _).symm j.boundary
  let fill (j : I) : E j ⟶ P := ((adj j).homEquiv _ _).symm j.filler
  let g₀ : (∐ D) ⟶ U := Sigma.desc bnd
  let g₁ : (∐ D) ⟶ (∐ E) := Sigma.desc (fun j => (F j).map i ≫ Sigma.ι E j)
  let V := pushout g₀ g₁
  let m : U ⟶ V := pushout.inl g₀ g₁
  let q : (∐ E) ⟶ P := Sigma.desc fill
  have h : g₀ ≫ e = g₁ ≫ q := by
    apply Sigma.hom_ext
    intro j
    simp only [g₀, g₁, q, Sigma.ι_desc_assoc, Category.assoc]
    rw [Sigma.ι_desc]
    apply ((adj j).homEquiv A P).injective
    rw [(adj j).homEquiv_naturality_left, (adj j).homEquiv_naturality_right]
    change ((adj j).homEquiv A U (bnd j)) ≫ e.app (op j.site) =
      i ≫ ((adj j).homEquiv B P (fill j))
    simpa only [bnd, fill, Equiv.apply_symm_apply] using
      (show i ≫ j.filler = j.boundary ≫ e.app (op j.site) from j.exists_filler.choose_spec.1).symm
  let f : V ⟶ P := pushout.desc e q h
  have hmf : m ≫ f = e := pushout.inl_desc _ _ _
  let c : AttachCells.{u} (fun X : C => (representableTensor X).map i) m :=
    {
      ι := I
      π := LocalCell.site
      cofan₁ := Cofan.mk _ (Sigma.ι D)
      cofan₂ := Cofan.mk _ (Sigma.ι E)
      isColimit₁ := coproductIsCoproduct D
      isColimit₂ := coproductIsCoproduct E
      m := g₁
      hm := fun j => Sigma.ι_desc _ j
      g₁ := g₀
      g₂ := pushout.inr g₀ g₁
      isPushout := IsPushout.of_hasPushout g₀ g₁ }
  refine ⟨V, m, f, hmf, c, ⟨Equiv.refl _⟩, fun X a b sq => ?_⟩
  have sq' : CommSq (a ≫ e.app (op X)) i (p.app (op X)) b := ⟨by
    simpa only [Category.assoc, NatTrans.comp_app] using sq.w⟩
  obtain ⟨R, hR, lR⟩ := hp X (a ≫ e.app (op X)) b sq'
  refine ⟨R, hR, fun Y g hg => ?_⟩
  obtain ⟨l, hl, hr⟩ := lR g hg
  let j : I := ⟨Y, a ≫ U.map g.op, b ≫ Q.map g.op, ⟨l, by
    simpa only [Category.assoc, e.naturality g.op] using hl, hr⟩⟩
  let k : E j ⟶ V := Sigma.ι E j ≫ pushout.inr g₀ g₁
  have hk₁ : (F j).map i ≫ k = bnd j ≫ m := by
    change (F j).map i ≫ Sigma.ι E j ≫ pushout.inr g₀ g₁ = bnd j ≫ pushout.inl g₀ g₁
    calc
      _ = Sigma.ι D j ≫ g₁ ≫ pushout.inr g₀ g₁ :=
        (Sigma.ι_desc_assoc _ _ _).symm
      _ = Sigma.ι D j ≫ g₀ ≫ pushout.inl g₀ g₁ :=
        congrArg (Sigma.ι D j ≫ ·) pushout.condition.symm
      _ = _ := Sigma.ι_desc_assoc _ _ _
  have hk₂ : k ≫ f = fill j := by
    dsimp only [k, f]
    rw [Category.assoc, pushout.inr_desc]
    exact Sigma.ι_desc _ _
  refine ⟨(adj j).homEquiv B V k, ?_, ?_⟩
  · rw [← (adj j).homEquiv_naturality_left, hk₁, (adj j).homEquiv_naturality_right]
    exact congrArg (· ≫ m.app (op Y)) (((adj j).homEquiv A U).apply_symm_apply j.boundary)
  · change (adj j).homEquiv B V k ≫ (evaluation _ _ |>.obj (op j.site)).map (f ≫ p) =
      b ≫ Q.map g.op
    rw [← (adj j).homEquiv_naturality_right, ← Category.assoc, hk₂,
      (adj j).homEquiv_naturality_right]
    change ((adj j).homEquiv B P (fill j)) ≫ p.app (op Y) = _
    simpa only [fill, Equiv.apply_symm_apply] using
      (show j.filler ≫ p.app (op Y) = b ≫ Q.map g.op from j.exists_filler.choose_spec.2)


private def PointwiseBound {C : Type u} [SmallCategory C] (κ : Cardinal.{u})
    (P : SimplicialPresheaf C) : Prop :=
  ∀ (X : C) (d : SimplexCategoryᵒᵖ), Cardinal.mk ((P.obj (op X)).obj d) ≤ κ

private lemma cardinal_sigma_bound {I : Type u} (F : I → Type u) {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hI : Cardinal.mk I ≤ κ)
    (hF : ∀ i, Cardinal.mk (F i) ≤ κ) : Cardinal.mk (Σ i, F i) ≤ κ := by
  classical
  let T := Quotient.out κ
  have h (i : I) : Nonempty (F i ↪ T) :=
    (Cardinal.le_def _ _).mp (by simpa only [T, Cardinal.mk_out] using hF i)
  let f (i : I) := (h i).some
  refine (Cardinal.mk_le_of_injective (f := fun (x : Σ i, F i) => (x.1, f x.1 x.2)) ?_).trans ?_
  · rintro ⟨i, x⟩ ⟨j, y⟩ e
    have hij : i = j := congrArg Prod.fst e
    subst j
    exact congrArg (Sigma.mk i) ((f i).injective (congrArg Prod.snd e))
  · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le hκ hI (by simp only [T, Cardinal.mk_out, le_rfl])

private lemma cardinal_finite_bound {A : Type u} [Finite A] {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) : Cardinal.mk A ≤ κ :=
  Cardinal.mk_le_aleph0.trans hκ

private lemma cardinal_finite_arrow_bound {A B : Type u} [Finite A] {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hB : Cardinal.mk B ≤ κ) : Cardinal.mk (A → B) ≤ κ := by
  classical
  letI := Fintype.ofFinite A
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fintype A,
    Cardinal.power_natCast]
  exact (pow_le_pow_left' hB _).trans (Cardinal.power_nat_le hκ)

private lemma cardinal_boundary_hom_bound (n : ℕ) (Y : SSet.{u}) {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hY : ∀ d, Cardinal.mk (Y.obj d) ≤ κ) :
    Cardinal.mk ((SSet.boundary.{u} n : SSet.{u}) ⟶ Y) ≤ κ := by
  cases n with
  | zero =>
    refine (Cardinal.mk_le_of_injective
      (f := fun _ => (PUnit.unit : PUnit.{u + 1})) ?_).trans ?_
    · intro f g _
      exact SSet.boundary.hom_ext₀
    · exact cardinal_finite_bound hκ
  | succ n =>
    let F (a : (SSet.boundary.{u} (n + 1) : SSet.{u}) ⟶ Y)
        (j : ULift.{u} (Fin (n + 2))) := SSet.yonedaEquiv (SSet.boundary.ι j.down ≫ a)
    refine (Cardinal.mk_le_of_injective (f := F) ?_).trans
      (cardinal_finite_arrow_bound hκ (hY (op (SimplexCategory.mk n))))
    intro f g hfg
    apply SSet.boundary.hom_ext
    intro j
    exact SSet.yonedaEquiv.injective (congrFun hfg (ULift.up j))

private lemma localCell_cardinal_bound {C : Type u} [SmallCategory C]
    {U P Q : SimplicialPresheaf C} (e : U ⟶ P) (p : P ⟶ Q) (n : ℕ)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) (hC : Cardinal.mk C ≤ κ)
    (hU : PointwiseBound κ U) (hQ : PointwiseBound κ Q) :
    Cardinal.mk (LocalCell (SSet.boundary.{u} n).ι e p) ≤ κ := by
  let F (X : C) := ((SSet.boundary.{u} n : SSet.{u}) ⟶ U.obj (op X)) ×
    (SSet.stdSimplex.{u}.obj (SimplexCategory.mk n) ⟶ Q.obj (op X))
  refine (Cardinal.mk_le_of_injective (f := fun
    (j : LocalCell (SSet.boundary.{u} n).ι e p) => (⟨j.site, j.boundary, j.target⟩ : Σ X, F X))
    ?_).trans (cardinal_sigma_bound F hκ hC ?_)
  · rintro ⟨X, a, b, ha⟩ ⟨Y, a', b', ha'⟩ h
    cases h
    rfl
  · intro X
    change Cardinal.mk (_ × _) ≤ _
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le hκ (cardinal_boundary_hom_bound n _ hκ (hU X))
      ((Cardinal.mk_congr SSet.yonedaEquiv).le.trans (hQ X _))

private lemma pointwiseBound_initial {C : Type u} [SmallCategory C] (κ : Cardinal.{u}) :
    PointwiseBound κ (⊥_ (SimplicialPresheaf C)) := by
  intro X d
  let H := (evaluation Cᵒᵖ SSet.{u}).obj (op X) ⋙
    (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  let h := IsInitial.isInitialObj H _ (initialIsInitial (C := SimplicialPresheaf C))
  letI : IsEmpty (H.obj (⊥_ (SimplicialPresheaf C))) :=
    Function.isEmpty (h.to PEmpty)
  change Cardinal.mk (H.obj (⊥_ (SimplicialPresheaf C))) ≤ κ
  rw [Cardinal.mk_eq_zero]
  exact zero_le

private lemma boundary_isIso_below (m n : ℕ) (h : m < n) :
    IsIso ((SSet.boundary.{u} n).ι.app (op (SimplexCategory.mk m))) := by
  rw [CategoryTheory.isIso_iff_bijective]
  refine ⟨Subtype.val_injective, ?_⟩
  intro a
  refine ⟨⟨a, ?_⟩, rfl⟩
  change a ∈ (SSet.boundary.{u} n).obj (op (SimplexCategory.mk m))
  rw [SSet.boundary_obj_eq_univ m n h]
  exact Set.mem_univ _



private lemma isIso_map_attachCells
    {D : Type v} [Category.{w} D] {E : Type v'} [Category.{w'} E]
    {α : Type t} {A B : α → D} {g : ∀ a, A a ⟶ B a} {X Y : D} {f : X ⟶ Y}
    (c : AttachCells.{k} g f) (H : D ⥤ E)
    [PreservesColimitsOfShape (Discrete c.ι) H] [PreservesColimitsOfShape WalkingSpan H]
    (h : ∀ i, IsIso (H.map (g (c.π i)))) : IsIso (H.map f) := by
  let e : Discrete.functor (fun i => A (c.π i)) ⋙ H ≅ Discrete.functor (fun i => B (c.π i)) ⋙ H :=
    Discrete.natIso (fun ⟨i⟩ => letI := h i; asIso (H.map (g (c.π i))))
  let h₁ := isColimitOfPreserves H c.isColimit₁
  let h₂ := (IsColimit.precomposeHomEquiv e (H.mapCocone c.cofan₂)).symm
    (isColimitOfPreserves H c.isColimit₂)
  let a := h₁.coconePointUniqueUpToIso h₂
  have he : H.map c.m = a.hom := by
    apply h₁.hom_ext
    rintro ⟨i⟩
    have hm := congrArg H.map (c.hm i)
    simp only [Functor.map_comp] at hm
    have ha := h₁.comp_coconePointUniqueUpToIso_hom h₂ (Discrete.mk i)
    change H.map (c.cofan₁.inj i) ≫ a.hom =
      H.map (g (c.π i)) ≫ H.map (c.cofan₂.inj i) at ha
    exact hm.trans ha.symm
  letI : IsIso (H.map c.m) := he ▸ inferInstanceAs (IsIso a.hom)
  exact (c.isPushout.map H).isIso_inl_of_isIso



noncomputable section
private abbrev degreeEval (C : Type u) [SmallCategory C] (d : SimplexCategoryᵒᵖ) :
    SimplicialPresheaf C ⥤ (Cᵒᵖ ⥤ Type u) :=
  flipFunctor _ _ _ ⋙ (evaluation _ _).obj d

private def degreeCellInclusion {C : Type u} [SmallCategory C]
    (X : C) (A : SSet.{u}) (d : SimplexCategoryᵒᵖ) (a : A.obj d) :
    yoneda.obj X ⟶ (degreeEval C d).obj ((representableTensor X).obj A) where
  app _ := ↾fun g => (g, a)
  naturality := by intros; rfl

private def degreeCellCofan {C : Type u} [SmallCategory C]
    (X : C) (A : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    Cofan (fun _ : A.obj d => yoneda.obj X) :=
  Cofan.mk _ (degreeCellInclusion X A d)

private def degreeCellCofan_colimit {C : Type u} [SmallCategory C]
    (X : C) (A : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    IsColimit (degreeCellCofan X A d) := by
  refine Cofan.IsColimit.mk _ (fun s => {
    app := fun Y => ↾fun a => (s.inj a.2).app Y a.1
    naturality := ?_ }) ?_ ?_
  · intro Y Z f
    ext a
    exact (s.inj a.2).naturality_apply f a.1
  · intro s a
    ext Y g
    rfl
  · intro s q hq
    ext Y a
    exact congrArg (fun t : yoneda.obj X ⟶ s.pt => t.app Y a.1) (hq a.2)

private lemma degreeCellInclusion_map {C : Type u} [SmallCategory C]
    (X : C) {A B : SSet.{u}} (i : A ⟶ B) (d : SimplexCategoryᵒᵖ) (a : A.obj d) :
    degreeCellInclusion X A d a ≫ (degreeEval C d).map ((representableTensor X).map i) =
      degreeCellInclusion X B d (i.app d a) := by
  ext Y g
  rfl

private def coproductSumCofan {D : Type v} [Category.{w} D]
    {I : Type u} {K : Type u} (F : I ⊕ K → D)
    [HasCoproduct F] [HasCoproduct (F ∘ Sum.inl)] [HasCoproduct (F ∘ Sum.inr)] :
    IsColimit (BinaryCofan.mk (P := ∐ F)
      (Sigma.desc (f := F ∘ Sum.inl) fun i => Sigma.ι F (.inl i))
      (Sigma.desc (f := F ∘ Sum.inr) fun k => Sigma.ι F (.inr k))) := by
  refine BinaryCofan.isColimitMk (fun s => Sigma.desc (f := F) (fun
    | .inl i => Sigma.ι (F ∘ Sum.inl) i ≫ s.inl
    | .inr k => Sigma.ι (F ∘ Sum.inr) k ≫ s.inr)) ?_ ?_ ?_
  · intro s
    apply Sigma.hom_ext
    intro i
    simp
  · intro s
    apply Sigma.hom_ext
    intro k
    simp
  · intro s q hl hr
    apply Sigma.hom_ext
    intro j
    cases j with
    | inl i =>
      simpa only [Sigma.ι_desc, Category.assoc, Sigma.ι_desc_assoc] using
        congrArg (Sigma.ι (F ∘ Sum.inl) i ≫ ·) hl
    | inr k =>
      simpa only [Sigma.ι_desc, Category.assoc, Sigma.ι_desc_assoc] using
        congrArg (Sigma.ι (F ∘ Sum.inr) k ≫ ·) hr

private def coproductSumIso {D : Type v} [Category.{w} D] [HasBinaryCoproducts D]
    {I K : Type u} (F : I ⊕ K → D)
    [HasCoproduct F] [HasCoproduct (F ∘ Sum.inl)] [HasCoproduct (F ∘ Sum.inr)] :
    (∐ (F ∘ Sum.inl)) ⨿ (∐ (F ∘ Sum.inr)) ≅ ∐ F :=
  (coprodIsCoprod _ _).coconePointUniqueUpToIso (coproductSumCofan F)

private lemma pushout_complement {D : Type v} [Category.{w} D] [HasBinaryCoproducts D]
    {A B X Y : D} (K : D) {f : A ⟶ X} {g : A ⟶ B} {m : X ⟶ Y} {j : B ⟶ Y}
    (h : IsPushout f g m j) (e : A ⨿ K ≅ B) (he : coprod.inl ≫ e.hom = g) :
    ∃ e' : Y ≅ X ⨿ K, m ≫ e'.hom = coprod.inl := by
  let v : B ⟶ X ⨿ K := e.inv ≫ coprod.map f (𝟙 K)
  have hv : g ≫ v = f ≫ coprod.inl := by
    simp [v, ← he]
  let x : Y ⟶ X ⨿ K := h.desc coprod.inl v hv.symm
  let y : X ⨿ K ⟶ Y := coprod.desc m (coprod.inr ≫ e.hom ≫ j)
  have hx₁ : m ≫ x = coprod.inl := h.inl_desc _ _ _
  have hx₂ : j ≫ x = v := h.inr_desc _ _ _
  have hy₁ : coprod.inl ≫ y = m := coprod.inl_desc _ _
  have hy₂ : coprod.inr ≫ y = coprod.inr ≫ e.hom ≫ j := coprod.inr_desc _ _
  have hy : v ≫ y = j := by
    dsimp only [v]
    rw [Category.assoc, Iso.inv_comp_eq]
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, hy₁, reassoc_of% he, h.w]
    · rw [coprod.inr_map_assoc, Category.id_comp, hy₂]
  refine ⟨⟨x, y, ?_, ?_⟩, hx₁⟩
  · apply h.hom_ext
    · rw [← Category.assoc, hx₁, hy₁, Category.comp_id]
    · rw [← Category.assoc, hx₂, hy, Category.comp_id]
  · apply coprod.hom_ext
    · rw [← Category.assoc, hy₁, hx₁, Category.comp_id]
    · rw [← Category.assoc, hy₂, Category.assoc, Category.assoc, hx₂]
      simp [v]
private def degreeCellCoproduct {C : Type u} [SmallCategory C]
    {I : Type u} (X : I → C) (A : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (c : Cofan (fun i => (representableTensor (X i)).obj A)) (hc : IsColimit c) :
    IsColimit (Cofan.mk ((degreeEval C d).obj c.pt)
      (f := fun z : I × A.obj d => yoneda.obj (X z.1))
      (fun z => degreeCellInclusion (X z.1) A d z.2 ≫ (degreeEval C d).map (c.inj z.1))) := by
  letI : (flipFunctor Cᵒᵖ SimplexCategoryᵒᵖ (Type u)).IsEquivalence :=
    inferInstanceAs (Functor.flipping (C := Cᵒᵖ) (D := SimplexCategoryᵒᵖ)
      (E := Type u)).functor.IsEquivalence
  let H := degreeEval C d
  let c' := Cofan.mk (H.obj c.pt) (fun i => H.map (c.inj i))
  let hc' : IsColimit c' :=
    (Cofan.isColimitMapCoconeEquiv H _ c) (isColimitOfPreserves H hc)
  let hc'' := c'.isColimitTrans hc' (fun j => degreeCellInclusion (X j) A d)
    (fun j => degreeCellCofan_colimit (X j) A d)
  exact (Cofan.isColimitEquivOfEquiv (Equiv.sigmaEquivProd I (A.obj d)).symm _).toFun hc''

private abbrev degreewiseFree {C : Type u} [SmallCategory C] (U : SimplicialPresheaf C) :=
  ∀ d, ∃ (I : Type u) (X : I → C),
    Nonempty (U.flip.obj d ≅ ∐ fun i => yoneda.obj (X i))

private lemma degreewiseFree_initial {C : Type u} [SmallCategory C] :
    degreewiseFree (⊥_ (SimplicialPresheaf C)) := by
  intro d
  letI : (flipFunctor Cᵒᵖ SimplexCategoryᵒᵖ (Type u)).IsEquivalence :=
    inferInstanceAs (Functor.flipping (C := Cᵒᵖ) (D := SimplexCategoryᵒᵖ)
      (E := Type u)).functor.IsEquivalence
  let X : PEmpty.{u+1} → C := fun i => i.elim
  refine ⟨PEmpty.{u+1}, X, ⟨?_⟩⟩
  let h : IsInitial ((degreeEval C d).obj (⊥_ (SimplicialPresheaf C))) :=
    IsInitial.isInitialObj (degreeEval C d) _ initialIsInitial
  let c := coproductIsCoproduct (fun i => yoneda.obj (X i))
  let h' : IsInitial (∐ fun i => yoneda.obj (X i)) :=
    IsInitial.ofUniqueHom (fun Y => c.desc (Cofan.mk Y (fun i => i.elim))) (by
      intro Y f
      exact c.hom_ext (fun j => j.as.elim))
  exact h.uniqueUpToIso h'

private lemma degreeAttachComplement {C : Type u} [SmallCategory C]
    {U V : SimplicialPresheaf C} {f : U ⟶ V} (n : ℕ)
    (c : AttachCells.{u} (fun X : C => (representableTensor X).map (SSet.boundary.{u} n).ι) f)
    (d : SimplexCategoryᵒᵖ) :
    ∃ (K : Type u) (Y : K → C)
      (e : V.flip.obj d ≅ U.flip.obj d ⨿ ∐ fun k => yoneda.obj (Y k)),
      (degreeEval C d).map f ≫ e.hom = coprod.inl ∧
      Cardinal.mk K ≤ Cardinal.mk c.ι *
        Cardinal.mk ((SSet.stdSimplex.{u}.obj (SimplexCategory.mk n)).obj d) := by
  classical
  let A : SSet.{u} := (SSet.boundary.{u} n : SSet.{u})
  let B : SSet.{u} := SSet.stdSimplex.obj (SimplexCategory.mk n)
  let H := degreeEval C d
  letI : (flipFunctor Cᵒᵖ SimplexCategoryᵒᵖ (Type u)).IsEquivalence :=
    inferInstanceAs (Functor.flipping (C := Cᵒᵖ) (D := SimplexCategoryᵒᵖ)
      (E := Type u)).functor.IsEquivalence
  let L := c.ι × A.obj d
  let K := c.ι × {s : B.obj d // s ∉ (SSet.boundary.{u} n).obj d}
  let e₀ : L ⊕ K ≃ c.ι × B.obj d :=
    (Equiv.prodSumDistrib c.ι _ _).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.Set.sumCompl ((SSet.boundary.{u} n).obj d)))
  let F (a : L ⊕ K) := yoneda.obj (c.π (e₀ a).1)
  let hc₁ := degreeCellCoproduct c.π A d c.cofan₁ c.isColimit₁
  let hc₂ := degreeCellCoproduct c.π B d c.cofan₂ c.isColimit₂
  let hc₂' := (Cofan.isColimitEquivOfEquiv e₀ _).toFun hc₂
  let e₁ := (coproductIsCoproduct (F ∘ Sum.inl)).coconePointUniqueUpToIso hc₁
  let e₂ := (coproductIsCoproduct F).coconePointUniqueUpToIso hc₂'
  let Z := ∐ (F ∘ Sum.inr)
  let e := coprod.mapIso e₁.symm (Iso.refl Z) ≪≫ coproductSumIso F ≪≫ e₂
  have he : coprod.inl ≫ e.hom = H.map c.m := by
    change coprod.inl ≫ coprod.map e₁.inv (𝟙 Z) ≫
      (coproductSumIso F).hom ≫ e₂.hom = H.map c.m
    rw [coprod.inl_map_assoc, Iso.inv_comp_eq]
    apply Sigma.hom_ext
    rintro ⟨i, a⟩
    have he₁ := IsColimit.comp_coconePointUniqueUpToIso_hom
      (coproductIsCoproduct (F ∘ Sum.inl)) hc₁ (Discrete.mk (i, a))
    have he₂ := IsColimit.comp_coconePointUniqueUpToIso_hom
      (coproductIsCoproduct F) hc₂' (Discrete.mk (Sum.inl (i, a)))
    have hsum := IsColimit.comp_coconePointUniqueUpToIso_hom
      (coprodIsCoprod (∐ (F ∘ Sum.inl)) Z) (coproductSumCofan F) (Discrete.mk WalkingPair.left)
    change coprod.inl ≫ (coproductSumIso F).hom =
      Sigma.desc (f := F ∘ Sum.inl) (fun j => Sigma.ι F (.inl j)) at hsum
    change Sigma.ι (F ∘ Sum.inl) (i, a) ≫ e₁.hom =
      degreeCellInclusion (c.π i) A d a ≫ H.map (c.cofan₁.inj i) at he₁
    change Sigma.ι F (.inl (i, a)) ≫ e₂.hom =
      degreeCellInclusion (c.π i) B d ((SSet.boundary.{u} n).ι.app d a) ≫
        H.map (c.cofan₂.inj i) at he₂
    have hleft :
        Sigma.ι (F ∘ Sum.inl) (i, a) ≫ coprod.inl ≫ (coproductSumIso F).hom ≫ e₂.hom =
          Sigma.ι F (.inl (i, a)) ≫ e₂.hom := by
      simpa only [Category.assoc, Sigma.ι_desc_assoc] using
        congrArg (fun q => Sigma.ι (F ∘ Sum.inl) (i, a) ≫ q ≫ e₂.hom) hsum
    erw [hleft, he₂, ← Category.assoc, he₁, Category.assoc,
      ← Functor.map_comp, c.hm i, Functor.map_comp, ← Category.assoc,
      degreeCellInclusion_map] <;> rfl
  obtain ⟨e', he'⟩ := pushout_complement Z (c.isPushout.map H) e he
  refine ⟨K, fun k => c.π k.1, e', he', ?_⟩
  rw [← Cardinal.lift_id (Cardinal.mk c.ι), ← Cardinal.lift_id (Cardinal.mk (B.obj d)),
    ← Cardinal.mk_prod]
  exact Cardinal.mk_le_of_injective
    (f := fun k : K => (k.1, k.2.val))
    (fun a b h => Prod.ext (congrArg (fun x : c.ι × B.obj d => x.1) h) (Subtype.ext (congrArg (fun x : c.ι × B.obj d => x.2) h)))

private lemma degreewiseFree_attach {C : Type u} [SmallCategory C]
    {U V : SimplicialPresheaf C} {f : U ⟶ V} (n : ℕ)
    (c : AttachCells.{u} (fun X : C => (representableTensor X).map (SSet.boundary.{u} n).ι) f)
    (hU : degreewiseFree U) : degreewiseFree V := by
  intro d
  obtain ⟨K, Z, e', he', _⟩ := degreeAttachComplement n c d
  obtain ⟨I, X, ⟨eU⟩⟩ := hU d
  let Y : I ⊕ K → C := Sum.elim X Z
  exact ⟨I ⊕ K, Y, ⟨e' ≪≫ coprod.mapIso eU (Iso.refl _) ≪≫
    coproductSumIso (fun j => yoneda.obj (Y j))⟩⟩

private lemma pointwiseBound_attach {C : Type u} [SmallCategory C]
    {U V : SimplicialPresheaf C} {f : U ⟶ V} (n : ℕ)
    (c : AttachCells.{u} (fun X : C => (representableTensor X).map (SSet.boundary.{u} n).ι) f)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hC : ∀ X Y : C, Cardinal.mk (X ⟶ Y) ≤ κ)
    (hc : Cardinal.mk c.ι ≤ κ) (hU : PointwiseBound κ U) :
    PointwiseBound κ V := by
  intro X d
  obtain ⟨K, Y, e, _, hK⟩ := degreeAttachComplement n c d
  let H := (evaluation Cᵒᵖ (Type u)).obj (op X)
  let A (i : K) := yoneda.obj (Y i)
  let e' := H.mapIso e ≪≫ (PreservesColimitPair.iso H _ _).symm ≪≫
    coprod.mapIso (Iso.refl _) (PreservesCoproduct.iso H A ≪≫ CategoryTheory.Limits.Types.coproductIso _) ≪≫
    CategoryTheory.Limits.Types.binaryCoproductIso _ _
  change Cardinal.mk (H.obj (V.flip.obj d)) ≤ κ
  rw [Cardinal.mk_congr e'.toEquiv, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  apply Cardinal.add_le_of_le hκ (hU X d)
  apply cardinal_sigma_bound _ hκ _ (fun i => hC X (Y i))
  apply hK.trans
  exact Cardinal.mul_le_of_le hκ hc (cardinal_finite_bound hκ)

private lemma sequence_map_property {D : Type v} [Category.{w} D]
    (F : ℕ ⥤ D) (W : MorphismProperty D) [W.IsMultiplicative] (k : ℕ)
    (h : ∀ n, k ≤ n → W (F.map (homOfLE (Nat.le_add_right n 1))))
    {i j : ℕ} (hi : k ≤ i) (f : i ⟶ j) : W (F.map f) := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  subst j
  induction l with
  | zero =>
    have hf : f = 𝟙 _ := Subsingleton.elim _ _
    rw [hf, F.map_id i]
    exact W.id_mem _
  | succ l ih =>
    let a : i ⟶ i + l := homOfLE (Nat.le_add_right i l)
    let b : i + l ⟶ i + l + 1 := homOfLE (Nat.le_add_right (i + l) 1)
    have hf : f = a ≫ b := Subsingleton.elim _ _
    rw [hf, Functor.map_comp]
    exact W.comp_mem _ _ (ih a) (h _ (hi.trans (Nat.le_add_right i l)))

private lemma sequence_stabilizes {D : Type v} [Category.{w} D]
    (F : ℕ ⥤ D) (k : ℕ) {c : Cocone F} (hc : IsColimit c)
    (h : ∀ n, k ≤ n → IsIso (F.map (homOfLE (Nat.le_add_right n 1)))) :
    IsIso (c.ι.app k) := by
  have iso {j : ℕ} (b : k ⟶ j) : IsIso (F.map b) :=
    sequence_map_property F (MorphismProperty.isomorphisms D) k h (le_refl _) b
  let a (j : ℕ) : j ⟶ max j k := homOfLE (le_max_left _ _)
  let b (j : ℕ) : k ⟶ max j k := homOfLE (le_max_right _ _)
  letI (j : ℕ) : IsIso (F.map (b j)) := iso (b j)
  let s (j : ℕ) : F.obj j ⟶ F.obj k := F.map (a j) ≫ inv (F.map (b j))
  have hs (j : ℕ) : s j ≫ c.ι.app k = c.ι.app j := by
    dsimp only [s]
    rw [Category.assoc, ← c.w (b j), IsIso.inv_hom_id_assoc, c.w (a j)]
  let c' : Cocone F := Cocone.mk (F.obj k) {
    app := s
    naturality := by
      intro i j f
      change F.map f ≫ s j = s i ≫ 𝟙 _
      rw [Category.comp_id]
      let g : max i k ⟶ max j k := homOfLE (max_le_max_right k (leOfHom f))
      have ha : a i ≫ g = f ≫ a j := Subsingleton.elim _ _
      have hb : b i ≫ g = b j := Subsingleton.elim _ _
      apply (cancel_mono (F.map (b j))).1
      dsimp only [s]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rw [← Functor.map_comp, ← ha, Functor.map_comp, ← hb, Functor.map_comp,
        IsIso.inv_hom_id_assoc] }
  refine ⟨⟨hc.desc c', ?_, ?_⟩⟩
  · rw [hc.fac c' k]
    change F.map (a k) ≫ inv (F.map (b k)) = 𝟙 _
    rw [show a k = b k from Subsingleton.elim _ _, IsIso.hom_inv_id]
  · apply hc.hom_ext
    intro i
    rw [IsColimit.fac_assoc]
    change s i ≫ c.ι.app k = c.ι.app i ≫ 𝟙 c.pt
    exact (hs i).trans (Category.comp_id (c.ι.app i)).symm

private lemma sequence_colimit_mono {F : ℕ ⥤ Type u} {c : Cocone F} (hc : IsColimit c)
    (h : ∀ n, Mono (F.map (homOfLE (Nat.le_add_right n 1)))) (i : ℕ) :
    Mono (c.ι.app i) := by
  rw [CategoryTheory.mono_iff_injective]
  intro x y he
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc x y).mp he
  letI : Mono (F.map f) :=
    sequence_map_property F (MorphismProperty.monomorphisms (Type u)) 0 (fun n _ => h n)
      (Nat.zero_le _) f
  exact (CategoryTheory.mono_iff_injective _).mp inferInstance hf

private lemma degree_attach_isIso {C : Type u} [SmallCategory C]
    {U V : SimplicialPresheaf C} {f : U ⟶ V} {m n : ℕ}
    (c : AttachCells.{u} (fun X : C => (representableTensor X).map (SSet.boundary.{u} n).ι) f)
    (hmn : m < n) : IsIso ((degreeEval C (op (SimplexCategory.mk m))).map f) := by
  letI : (flipFunctor Cᵒᵖ SimplexCategoryᵒᵖ (Type u)).IsEquivalence :=
    inferInstanceAs (Functor.flipping (C := Cᵒᵖ) (D := SimplexCategoryᵒᵖ)
      (E := Type u)).functor.IsEquivalence
  apply isIso_map_attachCells c
  intro i
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro X
  rw [CategoryTheory.isIso_iff_bijective]
  let d := op (SimplexCategory.mk m)
  let b := (SSet.boundary.{u} n).ι.app d
  have hb : Function.Bijective b :=
    (CategoryTheory.isIso_iff_bijective b).mp (boundary_isIso_below m n hmn)
  exact Function.bijective_id.prodMap hb

private lemma degree_attach_mono {C : Type u} [SmallCategory C]
    {U V : SimplicialPresheaf C} {f : U ⟶ V} (n : ℕ)
    (c : AttachCells.{u} (fun X : C => (representableTensor X).map (SSet.boundary.{u} n).ι) f)
    (d : SimplexCategoryᵒᵖ) (X : Cᵒᵖ) : Mono ((f.app X).app d) := by
  obtain ⟨K, Y, e, he, _⟩ := degreeAttachComplement n c d
  let G := (evaluation Cᵒᵖ (Type u)).obj X
  let Z := ∐ fun k => yoneda.obj (Y k)
  letI : Mono (G.map (coprod.inl : U.flip.obj d ⟶ U.flip.obj d ⨿ Z)) :=
    MonoCoprod.binaryCofan_inl _ (isColimitOfHasBinaryCoproductOfPreservesColimit G _ _)
  have hm := congrArg G.map he
  rw [G.map_comp] at hm
  change (f.app X).app d ≫ G.map e.hom = _ at hm
  exact mono_of_mono_fac hm

private lemma factor_boundary {n : ℕ} {U V : SSet.{u}} (q : U ⟶ V) [Mono q]
    (hq : ∀ m < n, IsIso (q.app (op (SimplexCategory.mk m))))
    (a : (SSet.boundary.{u} n : SSet.{u}) ⟶ V) :
    ∃ a' : (SSet.boundary.{u} n : SSet.{u}) ⟶ U, a' ≫ q = a := by
  let B := SSet.Subcomplex.range q
  have h : SSet.Subcomplex.range a ≤ B := by
    apply (SSet.Subcomplex.preimage_eq_top_iff B a).mp
    apply (SSet.Subcomplex.eq_top_iff_of_hasDimensionLT _ n).mpr
    intro m hm x hx
    letI := hq m hm
    refine ⟨inv (q.app _) (a.app _ x), ?_⟩
    simpa only [types_comp_apply, types_id_apply] using
      ConcreteCategory.congr_hom (IsIso.inv_hom_id (q.app (op (SimplexCategory.mk m))))
        (a.app _ x)
  refine ⟨B.lift a h ≫ inv (SSet.Subcomplex.toRange q), ?_⟩
  calc
    _ = (B.lift a h ≫ inv (SSet.Subcomplex.toRange q)) ≫
        (SSet.Subcomplex.toRange q ≫ B.ι) := by rw [SSet.Subcomplex.toRange_ι]
    _ = a := by simp only [Category.assoc, IsIso.inv_hom_id_assoc, SSet.Subcomplex.lift_ι]

private structure ResolutionStep {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) (J : GrothendieckTopology C)
    (n : ℕ) (U : Over P) where
  next : Over P
  transition : U ⟶ next
  cells : AttachCells.{u} (fun X : C => (representableTensor X).map (SSet.boundary.{u} n).ι)
    transition.left
  cellIndex : Nonempty (cells.ι ≃ LocalCell (SSet.boundary.{u} n).ι U.hom p)
  lifts :
    ∀ (X : C) (a : (SSet.boundary.{u} n : SSet.{u}) ⟶ U.left.obj (op X))
      (b : SSet.stdSimplex.obj (SimplexCategory.mk n) ⟶ Q.obj (op X)),
      CommSq a (SSet.boundary.{u} n).ι ((U.hom ≫ p).app (op X)) b →
      ∃ R : Sieve X, R ∈ J X ∧
        ∀ ⦃Y : C⦄ (g : Y ⟶ X), R g →
          ∃ l : SSet.stdSimplex.obj (SimplexCategory.mk n) ⟶ next.left.obj (op Y),
            (SSet.boundary.{u} n).ι ≫ l =
              a ≫ U.left.map g.op ≫ transition.left.app (op Y) ∧
            l ≫ (next.hom ≫ p).app (op Y) = b ≫ Q.map g.op

private def resolutionStep {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) (J : GrothendieckTopology C)
    (n : ℕ) (hp : locallyLifts J (SSet.boundary.{u} n).ι p) (U : Over P) :
    ResolutionStep p J n U := Classical.choice <| by
  obtain ⟨V, m, f, hf, hc, he, hl⟩ := attach_local_lifts J _ U.hom p hp
  exact ⟨⟨Over.mk f, Over.homMk m hf, hc, he, hl⟩⟩

private lemma resolve_local_trivial_fibration {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p) :
    ∃ (V : SimplicialPresheaf C) (f : V ⟶ P),
      projectiveCofibrations C (initial.to V) ∧
      degreewiseFree V ∧ (∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι (f ≫ p)) ∧
      ∀ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ → Cardinal.mk C ≤ κ →
        (∀ X Y : C, Cardinal.mk (X ⟶ Y) ≤ κ) → PointwiseBound κ Q → PointwiseBound κ V := by
  letI : (flipFunctor Cᵒᵖ SimplexCategoryᵒᵖ (Type u)).IsEquivalence :=
    inferInstanceAs (Functor.flipping (C := Cᵒᵖ) (D := SimplexCategoryᵒᵖ)
      (E := Type u)).functor.IsEquivalence
  let U : ℕ → Over P := Nat.rec (Over.mk (initial.to P))
    (fun n U => (resolutionStep p J n (hp n) U).next)
  let step (n : ℕ) := resolutionStep p J n (hp n) (U n)
  let m (n : ℕ) : (U n).left ⟶ (U (n + 1)).left := (step n).transition.left
  let D : ℕ ⥤ SimplicialPresheaf C := Functor.ofSequence m
  let t : D ⟶ (Functor.const ℕ).obj P :=
    NatTrans.ofSequence (fun n => (U n).hom) (by
      intro n
      rw [Functor.ofSequence_map_homOfLE_succ]
      change m n ≫ (U (n + 1)).hom = (U n).hom ≫ 𝟙 P
      simpa only [Category.comp_id] using Over.w (step n).transition)
  let V := colimit D
  let f : V ⟶ P := colimit.desc D (Cocone.mk P t)
  have hf (n : ℕ) : colimit.ι D n ≫ f = (U n).hom := colimit.ι_desc _ _
  have hfree (n : ℕ) : degreewiseFree (U n).left := by
    induction n with
    | zero => exact degreewiseFree_initial
    | succ n ih => exact degreewiseFree_attach n (step n).cells ih
  have hiso (d k : ℕ) (hdk : d < k) :
      IsIso ((degreeEval C (op (SimplexCategory.mk d))).map (colimit.ι D k)) := by
    let H := degreeEval C (op (SimplexCategory.mk d))
    apply sequence_stabilizes (D ⋙ H) k (isColimitOfPreserves H (colimit.isColimit D))
    intro n hn
    change IsIso (H.map ((Functor.ofSequence m).map _))
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact degree_attach_isIso (step n).cells (hdk.trans_le hn)
  have hmono (n : ℕ) (X : Cᵒᵖ) : Mono ((colimit.ι D n).app X) := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
    intro d
    let E := (evaluation Cᵒᵖ SSet.{u}).obj X ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
    apply sequence_colimit_mono (isColimitOfPreserves E (colimit.isColimit D)) _ n
    intro j
    change Mono (E.map ((Functor.ofSequence m).map _))
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact degree_attach_mono j (step j).cells d X
  refine ⟨V, f, ?_, ?_, ?_, ?_⟩
  · let W := projectiveCofibrations C
    have hstep (n : ℕ) : W (m n) := by
      let I := MorphismProperty.ofHoms
        (fun X : C => (representableTensor X).map (SSet.boundary.{u} n).ι)
      have hI : I ≤ W := by
        rintro A B _ ⟨X⟩ U' V' q hq
        exact (representableTensorAdjunction X).hasLiftingProperty_iff _ q |>.mpr
          (hq X _ ⟨n⟩)
      exact pushouts_le _ ((pushouts_monotone
        (le_trans (coproducts_monotone hI) W.coproducts_le)) _
        (step n).cells.pushouts_coproducts)
    apply W.transfiniteCompositionsOfShape_le ℕ
    have h₀ : initial.to V = colimit.ι D 0 := initialIsInitial.hom_ext _ _
    exact ⟨{
      F := D
      isoBot := Iso.refl _
      incl := (colimit.cocone D).ι
      isColimit := colimit.isColimit D
      fac := (Category.id_comp (colimit.ι D 0)).trans h₀.symm
      map_mem := fun j _ => by
        change W ((Functor.ofSequence m).map (homOfLE (Nat.le_add_right j 1)))
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact hstep j }⟩
  · intro d
    obtain ⟨⟨d⟩⟩ := d
    obtain ⟨I, X, ⟨e⟩⟩ := hfree (d + 1) (op (SimplexCategory.mk d))
    letI := hiso d (d + 1) (Nat.lt_succ_self d)
    exact ⟨I, X, ⟨(asIso ((degreeEval C (op (SimplexCategory.mk d))).map
      (colimit.ι D (d + 1)))).symm ≪≫ e⟩⟩
  · intro n X a b sq
    letI := hmono n (op X)
    obtain ⟨a', ha'⟩ := factor_boundary ((colimit.ι D n).app (op X))
      (fun d hd => by
        letI := hiso d n hd
        exact inferInstanceAs (IsIso (((degreeEval C (op (SimplexCategory.mk d))).map
          (colimit.ι D n)).app (op X)))) a
    have hfa (k : ℕ) (Y : Cᵒᵖ) :
        (colimit.ι D k).app Y ≫ (f ≫ p).app Y = ((U k).hom ≫ p).app Y := by
      change (colimit.ι D k).app Y ≫ (f.app Y ≫ p.app Y) = (U k).hom.app Y ≫ p.app Y
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun q : D.obj k ⟶ P => q.app Y ≫ p.app Y) (hf k))
    have sq' : CommSq a' (SSet.boundary.{u} n).ι (((U n).hom ≫ p).app (op X)) b :=
      ⟨by rw [← hfa, ← Category.assoc, ha']; exact sq.w⟩
    obtain ⟨R, hR, hl⟩ := (step n).lifts X a' b sq'
    refine ⟨R, hR, fun Y g hg => ?_⟩
    obtain ⟨l, hl₁, hl₂⟩ := hl g hg
    refine ⟨l ≫ (colimit.ι D (n + 1)).app (op Y), ?_, ?_⟩
    · erw [← Category.assoc (SSet.boundary.{u} n).ι l ((colimit.ι D (n + 1)).app (op Y)), hl₁]
      have hw : (m n).app (op Y) ≫ (colimit.ι D (n + 1)).app (op Y) =
          (colimit.ι D n).app (op Y) := by
        have h := colimit.w D (homOfLE (Nat.le_add_right n 1))
        change (Functor.ofSequence m).map _ ≫ _ = _ at h
        rw [Functor.ofSequence_map_homOfLE_succ] at h
        exact congrArg (fun q : (U n).left ⟶ V => q.app (op Y)) h
      change (a' ≫ (U n).left.map g.op ≫ (m n).app (op Y)) ≫
        (colimit.ι D (n + 1)).app (op Y) = _
      have hn : (U n).left.map g.op ≫ (colimit.ι D n).app (op Y) =
          (colimit.ι D n).app (op X) ≫ V.map g.op := (colimit.ι D n).naturality g.op
      calc
        _ = a' ≫ (U n).left.map g.op ≫
            (m n).app (op Y) ≫ (colimit.ι D (n + 1)).app (op Y) :=
          (Category.assoc a' _ _).trans (congrArg (a' ≫ ·) (Category.assoc _ _ _))
        _ = a' ≫ (colimit.ι D n).app (op X) ≫ V.map g.op :=
          congrArg (a' ≫ ·)
            ((congrArg ((U n).left.map g.op ≫ ·) hw).trans hn)
        _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ V.map g.op) ha')
    · erw [Category.assoc l ((colimit.ι D (n + 1)).app (op Y)) ((f ≫ p).app (op Y)), hfa]
      exact hl₂

  · intro κ hκ hC hhC hQ X d
    have hU (n : ℕ) : PointwiseBound κ (U n).left := by
      induction n with
      | zero => exact pointwiseBound_initial κ
      | succ n ih =>
        obtain ⟨e⟩ := (step n).cellIndex
        exact pointwiseBound_attach n (step n).cells hκ hhC
          ((Cardinal.mk_congr e).le.trans (localCell_cardinal_bound _ _ n hκ hC ih hQ)) ih
    obtain ⟨⟨d⟩⟩ := d
    let H := (evaluation Cᵒᵖ (Type u)).obj (op X)
    letI := hiso d (d + 1) (Nat.lt_succ_self d)
    let e := H.mapIso (asIso ((degreeEval C (op (SimplexCategory.mk d))).map
      (colimit.ι D (d + 1))))
    exact (Cardinal.mk_congr e.toEquiv).symm.le.trans (hU (d + 1) X _)

private lemma locallyLifts_pullback {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q T : SimplicialPresheaf C}
    (p : P ⟶ Q) (g : T ⟶ Q) {A B : SSet.{u}} (i : A ⟶ B)
    (hp : locallyLifts J i p) :
    locallyLifts J i (pullback.snd p g) := by
  intro X a b sq
  let x := pullback.fst p g
  let y := pullback.snd p g
  let pb (Y : Cᵒᵖ) :=
    (IsPullback.of_hasPullback p g).map ((evaluation Cᵒᵖ SSet.{u}).obj Y)
  have hw : a ≫ x.app (op X) ≫ p.app (op X) = i ≫ b ≫ g.app (op X) := by
    have hpb : x.app (op X) ≫ p.app (op X) = y.app (op X) ≫ g.app (op X) :=
      (pb (op X)).w
    rw [hpb, ← Category.assoc, sq.w, Category.assoc]
  obtain ⟨R, hR, h⟩ := hp X (a ≫ x.app (op X)) (b ≫ g.app (op X)) ⟨by
    simpa only [Category.assoc] using hw⟩
  refine ⟨R, hR, fun Y j hj => ?_⟩
  obtain ⟨l, h₁, h₂⟩ := h j hj
  have hl : l ≫ p.app (op Y) = (b ≫ T.map j.op) ≫ g.app (op Y) := by
    rw [h₂, Category.assoc, ← g.naturality, Category.assoc]
  let z := (pb (op Y)).lift l (b ≫ T.map j.op) hl
  refine ⟨z, ?_, (pb (op Y)).lift_snd _ _ _⟩
  apply (pb (op Y)).hom_ext
  · rw [Category.assoc, IsPullback.lift_fst]
    change i ≫ l = (a ≫ (pullback p g).map j.op) ≫ x.app (op Y)
    rw [Category.assoc, x.naturality]
    exact h₁
  · rw [Category.assoc, IsPullback.lift_snd]
    change i ≫ b ≫ T.map j.op = (a ≫ (pullback p g).map j.op) ≫ y.app (op Y)
    rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, y.naturality]

private lemma hypercover_refinement {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p) (X : C)
    (q : yoneda.obj X ⋙ SimplicialObject.const (Type u) ⟶ Q) :
    ∃ (V : SimplicialPresheaf C) (v : V ⟶ yoneda.obj X ⋙ SimplicialObject.const (Type u))
      (l : V ⟶ P), hypercovers J v ∧ projectiveCofibrations C (initial.to V) ∧
      l ≫ p = v ≫ q ∧
      ∀ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ → Cardinal.mk C ≤ κ →
        (∀ Y Z : C, Cardinal.mk (Y ⟶ Z) ≤ κ) → PointwiseBound κ V := by
  obtain ⟨V, e, hc, hV, he, hb⟩ := resolve_local_trivial_fibration J (pullback.snd p q)
    (fun n => locallyLifts_pullback J p q _ (hp n))
  exact ⟨V, e ≫ pullback.snd p q, e ≫ pullback.fst p q,
    ⟨⟨X, ⟨Iso.refl _⟩⟩, hV, he⟩, hc, by simp only [Category.assoc, pullback.condition],
    fun κ hκ hC hhC => hb κ hκ hC hhC (fun Y _ => hhC Y X)⟩

end

private structure PresheafCode (D T : Type u) [SmallCategory D] where
  support : D → Set T
  map : ∀ {X Y : D}, (X ⟶ Y) → support X → support Y
  map_id : ∀ X : D, map (𝟙 X) = id
  map_comp : ∀ {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = map g ∘ map f

private def PresheafCode.realize {D T : Type u} [SmallCategory D]
    (K : PresheafCode D T) : D ⥤ Type u where
  obj X := K.support X
  map f := ↾(K.map f)
  map_id X := by ext x; exact congrArg Subtype.val (congrFun (K.map_id X) x)
  map_comp f g := by ext x; exact congrArg Subtype.val (congrFun (K.map_comp f g) x)

private lemma exists_presheafCode {D : Type u} [SmallCategory D] (F : D ⥤ Type u)
    (κ : Cardinal.{u}) (hF : ∀ X, Cardinal.mk (F.obj X) ≤ κ) :
    ∃ K : PresheafCode D (Quotient.out κ), Nonempty (K.realize ≅ F) := by
  classical
  let T := Quotient.out κ
  have h (X : D) : Nonempty (F.obj X ↪ T) :=
    (Cardinal.le_def _ _).mp (by simpa only [T, Cardinal.mk_out] using hF X)
  let f (X : D) := (h X).some
  let e (X : D) := Equiv.ofInjective (f X) (f X).injective
  let K : PresheafCode D T :=
    { support := fun X => Set.range (f X)
      map := fun {X Y} g x => e Y (F.map g ((e X).symm x))
      map_id := by
        intro X
        funext x
        rw [F.map_id]
        exact (e X).apply_symm_apply x
      map_comp := by
        intro X Y Z g k
        funext x
        rw [F.map_comp]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        rfl }
  refine ⟨K, ⟨NatIso.ofComponents (fun X => (e X).symm.toIso) ?_⟩⟩
  intro X Y g
  ext x
  exact (e Y).symm_apply_apply _

private lemma locallyLifts_precomp_iso {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P P' Q : SimplicialPresheaf C} (e : P' ≅ P) (p : P ⟶ Q)
    {A B : SSet.{u}} (i : A ⟶ B) (hp : locallyLifts J i p) :
    locallyLifts J i (e.hom ≫ p) := by
  intro X a b sq
  have hs : CommSq (a ≫ e.hom.app (op X)) i (p.app (op X)) b :=
    ⟨by simpa only [Category.assoc, NatTrans.comp_app] using sq.w⟩
  obtain ⟨R, hR, h⟩ := hp X _ b hs
  refine ⟨R, hR, fun Y g hg => ?_⟩
  obtain ⟨l, hl, hr⟩ := h g hg
  refine ⟨l ≫ e.inv.app (op Y), ?_, ?_⟩
  · rw [← Category.assoc, hl, Category.assoc, Category.assoc, ← e.hom.naturality_assoc]
    simp
  · simpa only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc] using hr

private lemma hypercover_precomp_iso {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P P' Q : SimplicialPresheaf C} (e : P' ≅ P) (p : P ⟶ Q)
    (hp : hypercovers J p) : hypercovers J (e.hom ≫ p) := by
  refine ⟨hp.1, ?_, fun n => locallyLifts_precomp_iso J e p _ (hp.2.2 n)⟩
  intro d
  obtain ⟨I, X, ⟨f⟩⟩ := hp.2.1 d
  exact ⟨I, X, ⟨((flipFunctor _ _ _).mapIso e).app d ≪≫ f⟩⟩

private noncomputable abbrev siteCardinal (C : Type u) [SmallCategory C] : Cardinal.{u} :=
  max Cardinal.aleph0 (Cardinal.mk (Arrow C))

private lemma siteCardinal_obj (C : Type u) [SmallCategory C] :
    Cardinal.mk C ≤ siteCardinal C :=
  (Cardinal.mk_le_of_injective (f := fun X : C => Arrow.mk (𝟙 X))
    (fun _ _ h => congrArg Arrow.left h)).trans (le_max_right _ _)

private lemma siteCardinal_hom {C : Type u} [SmallCategory C] (X Y : C) :
    Cardinal.mk (X ⟶ Y) ≤ siteCardinal C :=
  (Cardinal.mk_le_of_injective (f := fun f : X ⟶ Y => CategoryTheory.Arrow.mk f)
    (CategoryTheory.Arrow.mk_injective X Y)).trans (le_max_right _ _)

private abbrev BoundedPresheafCode (C : Type u) [SmallCategory C] :=
  PresheafCode (Cᵒᵖ × SimplexCategoryᵒᵖ) (Quotient.out (siteCardinal C))

private abbrev BoundedPresheafCode.presheaf {C : Type u} [SmallCategory C]
    (K : BoundedPresheafCode C) : SimplicialPresheaf C :=
  Functor.currying.inverse.obj K.realize

private lemma exists_boundedPresheafCode {C : Type u} [SmallCategory C]
    (V : SimplicialPresheaf C) (hV : PointwiseBound (siteCardinal C) V) :
    ∃ K : BoundedPresheafCode C, Nonempty (K.presheaf ≅ V) := by
  let e : SimplicialPresheaf C ≌ (Cᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u) := Functor.currying
  obtain ⟨K, ⟨f⟩⟩ := exists_presheafCode (e.functor.obj V) (siteCardinal C)
    (fun X => hV (unop X.1) X.2)
  exact ⟨K, ⟨e.inverse.mapIso f ≪≫ (e.unitIso.app V).symm⟩⟩

private abbrev BoundedHypercover {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) : Type u :=
  Σ (K : BoundedPresheafCode C) (X : C),
    {v : K.presheaf ⟶ yoneda.obj X ⋙ SimplicialObject.const (Type u) // hypercovers J v}

private lemma exists_boundedHypercover_refinement {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p)
    (X : C) (q : yoneda.obj X ⋙ SimplicialObject.const (Type u) ⟶ Q) :
    ∃ (j : BoundedHypercover J) (eX : j.2.1 = X) (l : j.1.presheaf ⟶ P),
      l ≫ p = j.2.2.1 ≫ eqToHom (congrArg
        (fun Y : C => yoneda.obj Y ⋙ SimplicialObject.const (Type u)) eX) ≫ q := by
  obtain ⟨V, v, l, hv, _, hl, hb⟩ := hypercover_refinement J p hp X q
  obtain ⟨K, ⟨e⟩⟩ := exists_boundedPresheafCode V
    (hb _ (le_max_left _ _) (siteCardinal_obj C) siteCardinal_hom)
  exact ⟨⟨K, X, e.hom ≫ v, hypercover_precomp_iso J e v hv⟩, rfl, e.hom ≫ l, by
    simp only [eqToHom_refl, Category.id_comp, Category.assoc, hl]⟩

private lemma locallyLifts_comp {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    {A B D : SSet.{u}} (i : A ⟶ B) (j : B ⟶ D)
    (hi : locallyLifts J i p) (hj : locallyLifts J j p) :
    locallyLifts J (i ≫ j) p := by
  classical
  intro X a b sq
  have sqi : CommSq a i (p.app (op X)) (j ≫ b) :=
    ⟨by simpa only [Category.assoc] using sq.w⟩
  obtain ⟨R, hR, h⟩ := hi X a (j ≫ b) sqi
  let l {Y : C} {g : Y ⟶ X} (hg : R g) := (h g hg).choose
  have ext {Y : C} {g : Y ⟶ X} (hg : R g) :
      i ≫ l hg = a ≫ P.map g.op := (h g hg).choose_spec.1
  have sqj {Y : C} {g : Y ⟶ X} (hg : R g) :
      CommSq (l hg) j (p.app (op Y)) (b ≫ Q.map g.op) :=
    ⟨(h g hg).choose_spec.2.trans (Category.assoc j b (Q.map g.op))⟩
  let result {Y : C} {g : Y ⟶ X} (hg : R g) := hj Y (l hg) _ (sqj hg)
  let S : ∀ ⦃Y : C⦄ ⦃g : Y ⟶ X⦄, R g → Sieve Y := fun _ _ hg => (result hg).choose
  refine ⟨Sieve.bind R S, J.bind_covering hR (fun _ _ hg => (result hg).choose_spec.1), ?_⟩
  rintro Z _ ⟨Y, k, g, hg, hk, rfl⟩
  obtain ⟨m, hm, hm'⟩ := (result hg).choose_spec.2 k hk
  refine ⟨m, ?_, ?_⟩
  · rw [Category.assoc, hm, ← Category.assoc, ext hg, Category.assoc]
    rw [op_comp, Functor.map_comp]
  · rw [hm', op_comp, Functor.map_comp, Category.assoc]

private lemma locallyLifts_skeletonStep {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    {A B : SSet.{u}} (i : A ⟶ B) [B.Finite] (n : ℕ)
    (hp : locallyLifts J (SSet.boundary.{u} n).ι p) :
    locallyLifts J (SSet.relativeCellComplexOfMono.r i n) p := by
  classical
  intro X a b₀ sq
  open SSet.relativeCellComplexOfMono in
  have core : ∃ R : Sieve X, R ∈ J X ∧
      ∀ ⦃Y : C⦄ (g : Y ⟶ X), R g →
        ∃ f : (SSet.skeletonOfMono i (n + 1) : SSet.{u}) ⟶ P.obj (op Y),
          r i n ≫ f = a ≫ P.map g.op ∧
          f ≫ p.app (op Y) = b₀ ≫ Q.map g.op := by
    let I := Cell i n
    letI : Finite I := Finite.of_injective (f := fun c : I => c.simplex)
      (fun _ _ e => Cell.ext e)
    letI : Fintype I := Fintype.ofFinite I
    have hc (c : I) :
        CommSq (c.ιSigmaBoundary ≫ t i n ≫ a) (SSet.boundary.{u} n).ι
          (p.app (op X)) (c.ιSigmaStdSimplex ≫ b i n ≫ b₀) := by
      constructor
      simp only [Category.assoc, sq.w, ← w_assoc, ← c.ι_l_assoc]
    let h (c : I) := hp X _ _ (hc c)
    let R (c : I) := (h c).choose
    refine ⟨Finset.univ.inf R, covers_finset J _ R (fun c => (h c).choose_spec.1), ?_⟩
    intro Y g hg
    have hR (c : I) : R c g :=
      (Finset.inf_le (f := R) (Finset.mem_univ c)) _ hg
    let filler (c : I) := ((h c).choose_spec.2 g (hR c)).choose
    have hl (c : I) : (SSet.boundary.{u} n).ι ≫ filler c =
        (c.ιSigmaBoundary ≫ t i n ≫ a) ≫ P.map g.op :=
      ((h c).choose_spec.2 g (hR c)).choose_spec.1
    have hr (c : I) : filler c ≫ p.app (op Y) =
        (c.ιSigmaStdSimplex ≫ b i n ≫ b₀) ≫ Q.map g.op :=
      ((h c).choose_spec.2 g (hR c)).choose_spec.2
    let po := isPushout i n
    let k := Sigma.desc filler
    have he : t i n ≫ (a ≫ P.map g.op) = l i n ≫ k := by
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaBoundary ≫ _ = c.ιSigmaBoundary ≫ _
      calc
        _ = (c.ιSigmaBoundary ≫ t i n ≫ a) ≫ P.map g.op := by simp only [Category.assoc]
        _ = (SSet.boundary.{u} n).ι ≫ filler c := (hl c).symm
        _ = _ := by
          rw [c.ι_l_assoc]
          exact congrArg ((SSet.boundary.{u} n).ι ≫ ·) (Sigma.ι_desc filler c).symm
    let f := po.desc (a ≫ P.map g.op) k he
    refine ⟨f, po.inl_desc _ _ _, ?_⟩
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, Category.assoc, p.naturality,
        ← Category.assoc, sq.w, Category.assoc]
    · rw [← Category.assoc, po.inr_desc]
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaStdSimplex ≫ Sigma.desc filler ≫ _ = _
      rw [Sigma.ι_desc_assoc]
      simpa only [Category.assoc] using hr c
  exact core

private lemma locallyLifts_finite_mono {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] [B.Finite] :
    locallyLifts J i p := by
  let c := SSet.relativeCellComplexOfMono i
  let g (n : ℕ) : A ⟶ c.F.obj n :=
    c.isoBot.inv ≫ c.F.map (homOfLE (Nat.zero_le n))
  have hg (n : ℕ) : g n ≫ c.incl.app n = i := by
    have e : c.F.map (homOfLE (Nat.zero_le n)) ≫ c.incl.app n =
        c.incl.app 0 := (c.incl.naturality (homOfLE (Nat.zero_le n))).trans (Category.comp_id _)
    exact (Category.assoc _ _ _).trans ((congrArg (c.isoBot.inv ≫ ·) e).trans c.fac)
  have h (n : ℕ) : locallyLifts J (g n) p := by
    induction n with
    | zero =>
      have he : IsIso (g 0) := by
        change IsIso (c.isoBot.inv ≫ c.F.map (𝟙 0))
        have e : c.isoBot.inv ≫ c.F.map (𝟙 (0 : ℕ)) = c.isoBot.inv :=
          (congrArg (c.isoBot.inv ≫ ·) (c.F.map_id 0)).trans (Category.comp_id _)
        exact e.symm ▸ c.isoBot.isIso_inv
      intro X a b sq
      refine ⟨⊤, J.top_mem X, fun Y f _ => ⟨inv (g 0) ≫ a ≫ P.map f.op, ?_, ?_⟩⟩
      · rw [IsIso.hom_inv_id_assoc]
      · rw [Category.assoc, Category.assoc, p.naturality, ← Category.assoc a, sq.w]
        rw [Category.assoc (g 0) b]
        exact (Category.assoc (inv (g 0)) (g 0) _).symm.trans
          (congrArg (· ≫ b ≫ Q.map f.op) (IsIso.inv_hom_id (g 0))) |>.trans (Category.id_comp _)
    | succ n ih =>
      let j : c.F.obj n ⟶ c.F.obj (n + 1) := SSet.relativeCellComplexOfMono.r i n
      have e : g (n + 1) = g n ≫ j := by
        let a : (0 : ℕ) ⟶ n := homOfLE (Nat.zero_le n)
        let b : n ⟶ n + 1 := homOfLE (Nat.le_add_right n 1)
        change c.isoBot.inv ≫ c.F.map (a ≫ b) =
          (c.isoBot.inv ≫ c.F.map a) ≫ c.F.map b
        exact (congrArg (c.isoBot.inv ≫ ·) (c.F.map_comp a b)).trans
          (Category.assoc _ _ _).symm
      rw [e]
      exact locallyLifts_comp J p _ _ ih (locallyLifts_skeletonStep J p i n (hp n))
  obtain ⟨n, hn⟩ := B.hasDimensionLT_of_finite
  have ht : SSet.skeletonOfMono i n = ⊤ := by
    rw [← top_le_iff, SSet.Subcomplex.le_iff_contains_nonDegenerate]
    intro d x _
    apply (SSet.mem_skeletonOfMono_obj_iff_of_nonDegenerate i x n).mpr
    exact Or.inr (B.dim_lt_of_nonDegenerate x n)
  have hi : IsIso (c.incl.app n) := by
    change IsIso (SSet.Subcomplex.ι (SSet.skeletonOfMono i n))
    rw [ht]
    exact (SSet.Subcomplex.topIso B).isIso_hom
  intro X a b sq
  have sq' : CommSq a (g n) (p.app (op X)) (c.incl.app n ≫ b) :=
    ⟨by rw [← Category.assoc, hg]; exact sq.w⟩
  obtain ⟨R, hR, h'⟩ := h n X a _ sq'
  refine ⟨R, hR, fun Y f hf => ?_⟩
  obtain ⟨l, hl, hr⟩ := h' f hf
  refine ⟨inv (c.incl.app n) ≫ l, ?_, ?_⟩
  · calc
      _ = (g n ≫ c.incl.app n) ≫ inv (c.incl.app n) ≫ l :=
        congrArg (· ≫ inv (c.incl.app n) ≫ l) (hg n).symm
      _ = g n ≫ l := by simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      _ = _ := hl
  · calc
      _ = inv (c.incl.app n) ≫ ((c.incl.app n ≫ b) ≫ Q.map f.op) :=
        (Category.assoc _ _ _).trans (congrArg (inv (c.incl.app n) ≫ ·) hr)
      _ = _ := by simp only [Category.assoc, IsIso.inv_hom_id_assoc]

private lemma locallyLifts_boundary_pushoutProduct {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p) (m n : ℕ) :
    locallyLifts J
      (SSet.Subcomplex.unionProd (SSet.boundary.{u} m) (SSet.boundary.{u} n)).ι p :=
  locallyLifts_finite_mono J p hp _


private lemma locallyLifts_arrow_iso {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    {i j : Arrow SSet.{u}} (e : i ≅ j) (h : locallyLifts J i.hom p) :
    locallyLifts J j.hom p := by
  intro X a b sq
  have sq' : CommSq (e.hom.left ≫ a) i.hom (p.app (op X)) (e.hom.right ≫ b) :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, e.hom.w, Category.assoc]⟩
  obtain ⟨R, hR, hl⟩ := h X _ _ sq'
  refine ⟨R, hR, fun Y f hf => ?_⟩
  obtain ⟨l, hl₁, hl₂⟩ := hl f hf
  have hleft : e.inv.left ≫ e.hom.left = 𝟙 _ := (Arrow.leftFunc.mapIso e).inv_hom_id
  have hright : e.inv.right ≫ e.hom.right = 𝟙 _ := (Arrow.rightFunc.mapIso e).inv_hom_id
  refine ⟨e.inv.right ≫ l, ?_, ?_⟩
  · rw [← Category.assoc, ← e.inv.w, Category.assoc, hl₁]
    simp only [Category.assoc, Category.id_comp, ← Category.assoc e.inv.left, hleft]
  · rw [Category.assoc, hl₂]
    simp only [Category.assoc, Category.id_comp, ← Category.assoc e.inv.right, hright]

private lemma locallyLifts_leibnizPushout_boundary {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p) (m n : ℕ) :
    locallyLifts J
      (((MonoidalCategory.curriedTensor SSet.{u}).leibnizPushout.obj
        (Arrow.mk (SSet.boundary.{u} m).ι)).obj (Arrow.mk (SSet.boundary.{u} n).ι)).hom p :=
  locallyLifts_arrow_iso J p (SSet.Subcomplex.unionProd.ιIso _ _)
    (locallyLifts_boundary_pushoutProduct J p hp m n)

private def pointwiseArrow {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) : Cᵒᵖ ⥤ Arrow SSet.{u} where
  obj X := Arrow.mk (p.app X)
  map f := Arrow.homMk (P.map f) (Q.map f) (p.naturality f)
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

private noncomputable def cotensorGap {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) {A B : SSet.{u}} (i : A ⟶ B) :=
  whiskerLeft (pointwiseArrow p ⋙
    MonoidalClosed.internalHom.leibnizPullback.obj (op (Arrow.mk i))) Arrow.leftToRight

private lemma locallyLifts_cotensorGap {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p) (n m : ℕ) :
    locallyLifts J (SSet.boundary.{u} m).ι (cotensorGap p (SSet.boundary.{u} n).ι) := by
  let i := CategoryTheory.Arrow.mk (SSet.boundary.{u} n).ι
  let j := CategoryTheory.Arrow.mk (SSet.boundary.{u} m).ι
  let k := CategoryTheory.Arrow.mk (𝟙 j.right)
  let δ : j ⟶ k := Arrow.homMk j.hom (𝟙 _) (by simp [j, k])
  let F := (MonoidalCategory.curriedTensor SSet.{u}).leibnizPushout.obj i
  let G := MonoidalClosed.internalHom.leibnizPullback.obj (op i)
  let D := pointwiseArrow p
  let adj : F ⊣ G := (Functor.leibnizAdjunction _ _ MonoidalClosed.internalHomAdjunction₂).adj i
  have hδ : (F.map δ).right = 𝟙 _ := by
    change ((MonoidalCategory.curriedTensor SSet.{u}).obj i.right).map (𝟙 j.right) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  intro X a b sq
  let β : j ⟶ G.obj (D.obj (op X)) := Arrow.homMk a b sq.w
  let α := (adj.homEquiv j (D.obj (op X))).symm β
  have sq' : CommSq α.left (F.obj j).hom (p.app (op X)) α.right := ⟨α.w⟩
  obtain ⟨R, hR, h⟩ := locallyLifts_leibnizPushout_boundary J p hp n m X _ _ sq'
  refine ⟨R, hR, fun Y f hf => ?_⟩
  obtain ⟨l, hl, hr⟩ := h f hf
  let t := D.map f.op
  let liftArrow : F.obj k ⟶ D.obj (op Y) :=
    Arrow.homMk ((F.obj k).hom ≫ l) (α.right ≫ Q.map f.op)
      ((Category.assoc _ _ _).trans (congrArg ((F.obj k).hom ≫ ·) hr))
  have he : F.map δ ≫ liftArrow = α ≫ t := by
    apply CategoryTheory.Arrow.hom_ext
    · change (F.map δ).left ≫ (F.obj k).hom ≫ l = α.left ≫ P.map f.op
      calc
        _ = ((F.map δ).left ≫ (F.obj k).hom) ≫ l := (Category.assoc _ _ _).symm
        _ = ((F.obj j).hom ≫ (F.map δ).right) ≫ l := congrArg (· ≫ l) (F.map δ).w
        _ = _ := (congrArg (fun r => ((F.obj j).hom ≫ r) ≫ l) hδ).trans
          ((congrArg (· ≫ l) (Category.comp_id ((F.obj j).hom))).trans hl)
    · change (F.map δ).right ≫ (α.right ≫ Q.map f.op) = α.right ≫ Q.map f.op
      exact (congrArg (· ≫ (α.right ≫ Q.map f.op)) hδ).trans (Category.id_comp _)
  let lifted := adj.homEquiv k (D.obj (op Y)) liftArrow
  have e : δ ≫ lifted = β ≫ G.map t :=
    (adj.homEquiv_naturality_left δ liftArrow).symm.trans
      ((congrArg (adj.homEquiv j _) he).trans
        ((adj.homEquiv_naturality_right α t).trans
          (congrArg (· ≫ G.map t) ((adj.homEquiv j _).apply_symm_apply β))))
  refine ⟨lifted.left, congrArg (fun q => q.left) e, ?_⟩
  have er := congrArg (fun q => q.right) e
  change 𝟙 _ ≫ lifted.right = b ≫ (G.map t).right at er
  have ew : lifted.left ≫ (cotensorGap p (SSet.boundary.{u} n).ι).app (op Y) =
      𝟙 _ ≫ lifted.right := lifted.w
  exact ew.trans er


private lemma representable_identity_hypercover {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (X : C) :
    hypercovers J (𝟙 (yoneda.obj X ⋙ SimplicialObject.const (Type u))) := by
  refine ⟨⟨X, ⟨Iso.refl _⟩⟩, ?_, ?_⟩
  · intro n
    refine ⟨PUnit.{u+1}, fun _ => X, ⟨?_⟩⟩
    let h : (yoneda.obj X ⋙ SimplicialObject.const (Type u)).flip.obj n ≅ yoneda.obj X :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by intros; erw [Category.id_comp, Category.comp_id]; rfl)
    exact h ≪≫ (coproductUniqueIso (fun _ : PUnit.{u+1} => yoneda.obj X)).symm
  · intro n U a b sq
    refine ⟨⊤, J.top_mem U, fun V g hg => ⟨b ≫ (yoneda.obj X ⋙ SimplicialObject.const (Type u)).map g.op, ?_, ?_⟩⟩
    · have hw := sq.w
      rw [NatTrans.id_app, Category.comp_id] at hw
      rw [← Category.assoc, ← hw]
    · rw [NatTrans.id_app, Category.comp_id]

private lemma hypercover_weak {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {P Q : SimplicialPresheaf C}
    (p : P ⟶ Q) (hp : hypercovers J p) : modelWeak M p := by
  rw [hM.1]
  exact fun Z hZ => hZ.2 p hp


private lemma locallyLifts_filtered {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {A B : SSet.{u}} (i : A ⟶ B)
    [IsFinitelyPresentable.{u} A] [IsFinitelyPresentable.{u} B] :
    (show MorphismProperty (SimplicialPresheaf C) from
      fun _ _ p => locallyLifts J i p).IsStableUnderFilteredColimits.{u,u} where
  isStableUnderColimitsOfShape K _ _ := by
    constructor
    intro U V cU cV hcU hcV t ht p hp X a b sq
    let E := (evaluation Cᵒᵖ SSet.{u}).obj (op X)
    let dU := isColimitOfPreserves E hcU
    let dV := isColimitOfPreserves E hcV
    obtain ⟨r, ar, har⟩ := IsFinitelyPresentable.exists_hom_of_isColimit dU a
    obtain ⟨s, bs, hbs⟩ := IsFinitelyPresentable.exists_hom_of_isColimit dV b
    let j := IsFiltered.max r s
    let aj : A ⟶ (U.obj j).obj (op X) := ar ≫ (U.map (IsFiltered.leftToMax r s)).app (op X)
    let bj : B ⟶ (V.obj j).obj (op X) := bs ≫ (V.map (IsFiltered.rightToMax r s)).app (op X)
    have haj : aj ≫ (cU.ι.app j).app (op X) = a := by
      exact ((Category.assoc _ _ _).trans
        (congrArg (ar ≫ ·) (congrArg (fun f => f.app (op X))
          (cU.w (IsFiltered.leftToMax r s))))).trans har
    have hbj : bj ≫ (cV.ι.app j).app (op X) = b := by
      exact ((Category.assoc _ _ _).trans
        (congrArg (bs ≫ ·) (congrArg (fun f => f.app (op X))
          (cV.w (IsFiltered.rightToMax r s))))).trans hbs
    have hj : (aj ≫ (t.app j).app (op X)) ≫ (cV.ι.app j).app (op X) =
        (i ≫ bj) ≫ (cV.ι.app j).app (op X) := by
      calc
        _ = a ≫ p.app (op X) := by
          have h := congrArg (fun f => f.app (op X)) (hp j).symm
          change (t.app j).app (op X) ≫ (cV.ι.app j).app (op X) =
            (cU.ι.app j).app (op X) ≫ p.app (op X) at h
          rw [Category.assoc, h, ← Category.assoc, haj]
        _ = i ≫ b := sq.w
        _ = _ := by rw [Category.assoc, hbj]
    letI : Fact ((Cardinal.aleph0 : Cardinal.{u}).IsRegular) := Cardinal.fact_isRegular_aleph0
    letI : IsCardinalFiltered K (Cardinal.aleph0 : Cardinal.{u}) :=
      (isCardinalFiltered_aleph0_iff.{u} K).mpr inferInstance
    obtain ⟨k, f, hf⟩ := IsCardinalPresentable.exists_eq_of_isColimit'
      (Cardinal.aleph0 : Cardinal.{u}) dV (aj ≫ (t.app j).app (op X)) (i ≫ bj) hj
    let ak : A ⟶ (U.obj k).obj (op X) := aj ≫ (U.map f).app (op X)
    let bk : B ⟶ (V.obj k).obj (op X) := bj ≫ (V.map f).app (op X)
    have hs : CommSq ak i ((t.app k).app (op X)) bk := ⟨by
      have hn := congrArg (fun p => p.app (op X)) (t.naturality f)
      change (U.map f).app (op X) ≫ (t.app k).app (op X) =
        (t.app j).app (op X) ≫ (V.map f).app (op X) at hn
      change (aj ≫ (t.app j).app (op X)) ≫ (V.map f).app (op X) =
        (i ≫ bj) ≫ (V.map f).app (op X) at hf
      dsimp only [ak, bk]
      simpa only [Category.assoc, hn] using hf⟩
    have hak : ak ≫ (cU.ι.app k).app (op X) = a :=
      ((Category.assoc _ _ _).trans
        (congrArg (aj ≫ ·) (congrArg (fun f => f.app (op X)) (cU.w f)))).trans haj
    have hbk : bk ≫ (cV.ι.app k).app (op X) = b :=
      ((Category.assoc _ _ _).trans
        (congrArg (bj ≫ ·) (congrArg (fun f => f.app (op X)) (cV.w f)))).trans hbj
    obtain ⟨R, hR, h⟩ := ht k X ak bk hs
    refine ⟨R, hR, fun Y g hg => ?_⟩
    obtain ⟨l, hl, hr⟩ := h g hg
    refine ⟨l ≫ (cU.ι.app k).app (op Y), ?_, ?_⟩
    · calc
        _ = (i ≫ l) ≫ (cU.ι.app k).app (op Y) := (Category.assoc _ _ _).symm
        _ = (ak ≫ (U.obj k).map g.op) ≫ (cU.ι.app k).app (op Y) :=
          congrArg (· ≫ (cU.ι.app k).app (op Y)) hl
        _ = _ := by rw [Category.assoc, (cU.ι.app k).naturality, ← Category.assoc, hak]; rfl
    · have hf := congrArg (fun f => f.app (op Y)) (hp k).symm
      change (t.app k).app (op Y) ≫ (cV.ι.app k).app (op Y) =
        (cU.ι.app k).app (op Y) ≫ p.app (op Y) at hf
      calc
        _ = (l ≫ (t.app k).app (op Y)) ≫ (cV.ι.app k).app (op Y) := by
          rw [Category.assoc, ← hf, Category.assoc]
        _ = (bk ≫ (V.obj k).map g.op) ≫ (cV.ι.app k).app (op Y) :=
          congrArg (· ≫ (cV.ι.app k).app (op Y)) hr
        _ = _ := by rw [Category.assoc, (cV.ι.app k).naturality, ← Category.assoc, hbk]; rfl


section
variable {P : Type v} [Category.{w} P] {D : Type v'} [Category.{w'} D]
variable {F : P ⥤ D} {G : D ⥤ P} (adj : F ⊣ G) [G.Full] [G.Faithful]
variable {L R : MorphismProperty P} [IsWeakFactorizationSystem L R]
variable {Y : D}

noncomputable def stageFactor (X : Over Y) :=
  factorizationData L R (G.map X.hom)

noncomputable def nextStage (X : Over Y) : Over Y :=
  Over.mk ((adj.homEquiv _ _).symm ((stageFactor (L := L) (R := R) (G := G) X).p))

noncomputable def step (X : Over Y) : X ⟶ nextStage adj (L := L) (R := R) X :=
  Over.homMk (inv (adj.counit.app X.left) ≫ F.map (stageFactor (L := L) (R := R) (G := G) X).i) (by
    let d := stageFactor (L := L) (R := R) (G := G) X
    change (inv (adj.counit.app X.left) ≫ F.map d.i) ≫ (adj.homEquiv _ _).symm d.p = X.hom
    simp only [adj.homEquiv_counit, Category.assoc, ← F.map_comp_assoc, d.fac,
      adj.counit_naturality, IsIso.inv_hom_id_assoc])

private lemma step_left (X : Over Y) :
    G.map (step adj (L := L) (R := R) X).left =
      (stageFactor (L := L) (R := R) (G := G) X).i ≫
        adj.unit.app (stageFactor (L := L) (R := R) (G := G) X).Z := by
  let d := stageFactor (L := L) (R := R) (G := G) X
  change G.map (inv (adj.counit.app X.left) ≫ F.map d.i) = d.i ≫ adj.unit.app d.Z
  rw [G.map_comp, ← adj.unit_naturality]
  congr 1
  rw [← cancel_mono (G.map (adj.counit.app X.left)), ← G.map_comp,
    IsIso.inv_hom_id, G.map_id, adj.right_triangle_components]
  rfl

private lemma stage_mem (V : MorphismProperty D) [V.RespectsIso]
    (hV : ∀ ⦃A B : P⦄ (i : A ⟶ B), L i → V (F.map i)) (X : Over Y) :
    ((R.inverseImage G).llp ⊓ V) (step adj (L := L) (R := R) X).left := by
  let d := stageFactor (L := L) (R := R) (G := G) X
  have h : ((R.inverseImage G).llp ⊓ V) (F.map d.i) := by
    refine ⟨?_, hV _ d.hi⟩
    intro A B p hp
    exact (adj.hasLiftingProperty_iff _ _).mpr (hasLiftingProperty_of_wfs _ _ d.hi hp)
  exact RespectsIso.precomp ((R.inverseImage G).llp ⊓ V) _ _ h

variable (K : Type k) [LinearOrder K] [OrderBot K] [SuccOrder K] [WellFoundedLT K]
    [NoMaxOrder K] [HasColimitsOfSize.{k,k} D]

include adj in
private lemma transferFactorization
    (I : MorphismProperty P) (hI : I.rlp = R)
    (hSmall : ∀ ⦃A B : P⦄ (i : A ⟶ B), I i →
      ∀ {H : K ⥤ D} {c : Cocone H}, IsColimit c → ∀ a : A ⟶ G.obj c.pt,
        ∃ (j : K) (a' : A ⟶ G.obj (H.obj j)), a' ≫ G.map (c.ι.app j) = a)
    (V : MorphismProperty D) [V.RespectsIso] [V.IsStableUnderTransfiniteCompositionOfShape K]
    (hV : ∀ ⦃A B : P⦄ (i : A ⟶ B), L i → V (F.map i)) :
    HasFactorization ((R.inverseImage G).llp ⊓ V) (R.inverseImage G) := by
  constructor
  intro X Y f
  letI : HasColimitsOfSize.{k,k} (Over Y) := ⟨inferInstance⟩
  letI : PreservesWellOrderContinuousOfShape K (Over.forget Y) := ⟨fun j _ => inferInstance⟩
  let Φ : SuccStruct (Over Y) :=
    ⟨Over.mk f, nextStage adj (L := L) (R := R), step adj (L := L) (R := R)⟩
  let c := Φ.iterationCocone K
  let H := Φ.iterationFunctor K ⋙ Over.forget Y
  let i := (Φ.ιIteration K).left
  let p := (Φ.iteration K).hom
  have htc : ((R.inverseImage G).llp ⊓ V).TransfiniteCompositionOfShape K i := by
    let t := Φ.transfiniteCompositionOfShapeιIteration K
    refine ⟨t.toTransfiniteCompositionOfShape.map (Over.forget Y), ?_⟩
    intro j hj
    change ((R.inverseImage G).llp ⊓ V) (H.map (homOfLE (Order.le_succ j)))
    rw [show H.map (homOfLE (Order.le_succ j)) = _ from
      congrArg Over.Hom.left (Φ.iterationFunctor_map_succ j hj)]
    change ((R.inverseImage G).llp ⊓ V) ((Φ.toSucc _).left ≫
      (Φ.iterationFunctorObjSuccIso j hj).inv.left)
    haveI : IsIso (Φ.iterationFunctorObjSuccIso j hj).inv.left :=
      inferInstanceAs (IsIso ((Over.forget Y).map (Φ.iterationFunctorObjSuccIso j hj).inv))
    exact RespectsIso.postcomp ((R.inverseImage G).llp ⊓ V) _ _
      (stage_mem adj (R := R) V hV _)
  refine ⟨⟨(Φ.iteration K).left, i, p, Over.w _, ?_, ?_⟩⟩
  · exact ⟨MorphismProperty.IsStableUnderTransfiniteCompositionOfShape.le
        (W := (R.inverseImage G).llp) i ⟨htc.ofLE inf_le_left⟩,
      MorphismProperty.IsStableUnderTransfiniteCompositionOfShape.le
        (W := V) i ⟨htc.ofLE inf_le_right⟩⟩
  · change R (G.map p)
    rw [← hI]
    intro A B g hg
    constructor
    intro a b sq
    obtain ⟨j, a', ha'⟩ := hSmall g hg
      (isColimitOfPreserves (Over.forget Y) (Φ.isColimitIterationCocone K)) a
    let U := (Φ.iterationFunctor K).obj j
    let d := stageFactor (L := L) (R := R) (G := G) U
    have hw : G.map ((c.ι.app j).left) ≫ G.map p = G.map U.hom := by
      exact (G.map_comp (c.ι.app j).left p).symm.trans
        (congrArg G.map (Over.w (c.ι.app j)))
    have sq' : CommSq (a' ≫ d.i) g d.p b := ⟨by
      calc
        (a' ≫ d.i) ≫ d.p = a' ≫ G.map U.hom :=
          (Category.assoc a' d.i d.p).trans (congrArg (fun f => a' ≫ f) d.fac)
        _ = a ≫ G.map p :=
          (congrArg (a' ≫ ·) hw.symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.map p) ha'))
        _ = g ≫ b := sq.w⟩
    haveI : HasLiftingProperty g d.p := (show I.rlp d.p from hI.symm ▸ d.hp) g hg
    let e := (Φ.iterationFunctorObjSuccIso j (not_isMax j)).inv
    let h := e ≫ c.ι.app (Order.succ j)
    have h₁ : (step adj (L := L) (R := R) U).left ≫ h.left = (c.ι.app j).left := by
      have eq := c.w (homOfLE (Order.le_succ j))
      rw [Φ.iterationFunctor_map_succ j (not_isMax j)] at eq
      simpa only [h, e, Category.assoc, Over.comp_left] using congrArg Over.Hom.left eq
    have h₂ : adj.unit.app d.Z ≫ (G.map h.left ≫ G.map p) = d.p := by
      calc
        _ = adj.unit.app d.Z ≫ G.map (h.left ≫ p) :=
          congrArg (adj.unit.app d.Z ≫ ·) (G.map_comp h.left p).symm
        _ = adj.unit.app d.Z ≫ G.map (nextStage adj (L := L) (R := R) U).hom :=
          congrArg (fun f => adj.unit.app d.Z ≫ G.map f) (Over.w h)
        _ = d.p := by
          change adj.unit.app d.Z ≫ G.map ((adj.homEquiv _ _).symm d.p) = d.p
          exact (adj.homEquiv_unit d.Z Y ((adj.homEquiv d.Z Y).symm d.p)).symm.trans
            ((adj.homEquiv d.Z Y).apply_symm_apply d.p)
    have h₃ : d.i ≫ adj.unit.app d.Z ≫ G.map h.left = G.map (c.ι.app j).left := calc
      _ = (d.i ≫ adj.unit.app d.Z) ≫ G.map h.left := (Category.assoc _ _ _).symm
      _ = G.map (step adj (L := L) (R := R) U).left ≫ G.map h.left :=
        congrArg (· ≫ G.map h.left) (step_left adj (L := L) (R := R) U).symm
      _ = G.map (c.ι.app j).left :=
        (G.map_comp _ _).symm.trans (congrArg G.map h₁)
    refine ⟨⟨{ l := sq'.lift ≫ adj.unit.app d.Z ≫ G.map h.left,
                fac_left := ?_, fac_right := ?_ }⟩⟩
    · change g ≫ (sq'.lift ≫ adj.unit.app d.Z ≫ G.map h.left) = a
      change a' ≫ G.map (c.ι.app j).left = a at ha'
      have hs : g ≫ sq'.lift = a' ≫ d.i := sq'.fac_left
      exact (Category.assoc g sq'.lift (adj.unit.app d.Z ≫ G.map h.left)).symm.trans
        ((congrArg (· ≫ (adj.unit.app d.Z ≫ G.map h.left)) hs).trans
          ((Category.assoc a' d.i (adj.unit.app d.Z ≫ G.map h.left)).trans
            ((congrArg (a' ≫ ·) h₃).trans ha')))
    · change (sq'.lift ≫ adj.unit.app d.Z ≫ G.map h.left) ≫ G.map p = b
      calc
        _ = sq'.lift ≫ (adj.unit.app d.Z ≫ (G.map h.left ≫ G.map p)) := by
          simp only [Category.assoc]
        _ = b := (congrArg (sq'.lift ≫ ·) h₂).trans sq'.fac_right

end

section
variable {P : Type v} [Category.{w} P] {D : Type v'} [Category.{w'} D]
variable {F : P ⥤ D} {G : D ⥤ P} (adj : F ⊣ G) [G.Full] [G.Faithful]
variable {K : Type k} [SmallCategory K] [HasColimitsOfShape K P]

private lemma comparison_weak (W : MorphismProperty P) [W.RespectsIso]
    (hunit : ∀ X, W (adj.unit.app X)) {H : K ⥤ D} {c : Cocone H} (hc : IsColimit c) :
    W (colimit.desc (H ⋙ G) (G.mapCocone c)) := by
  letI : F.IsLeftAdjoint := adj.isLeftAdjoint
  let hc' := (IsColimit.precomposeHomEquiv
    (isoWhiskerLeft H (asIso adj.counit)) c).symm hc
  let hcol := isColimitOfPreserves F (colimit.isColimit (H ⋙ G))
  let e := hcol.coconePointUniqueUpToIso hc'
  have he : colimit.desc (H ⋙ G) (G.mapCocone c) = (adj.homEquiv _ _ e.hom) := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc]
    change G.map (c.ι.app j) = colimit.ι (H ⋙ G) j ≫ adj.homEquiv _ _ e.hom
    have he' := hcol.comp_coconePointUniqueUpToIso_hom hc' j
    change F.map (colimit.ι (H ⋙ G) j) ≫ e.hom = adj.counit.app _ ≫ c.ι.app j at he'
    calc
      _ = adj.homEquiv _ _ (adj.counit.app (H.obj j) ≫ c.ι.app j) := by
        have h₁ : adj.homEquiv (G.obj (H.obj j)) (H.obj j)
            (adj.counit.app (H.obj j)) = 𝟙 _ :=
          (congrArg (adj.homEquiv (G.obj (H.obj j)) (H.obj j))
            (adj.homEquiv_symm_id (H.obj j)).symm).trans ((adj.homEquiv _ _).apply_symm_apply _)
        exact ((adj.homEquiv_naturality_right _ _).trans
          ((congrArg (· ≫ G.map (c.ι.app j)) h₁).trans (Category.id_comp _))).symm
      _ = adj.homEquiv _ _ (F.map (colimit.ι (H ⋙ G) j) ≫ e.hom) :=
        congrArg (adj.homEquiv _ _) he'.symm
      _ = _ := adj.homEquiv_naturality_left _ _
  rw [he]
  change W (adj.unit.app (colimit (H ⋙ G)) ≫ G.map e.hom)
  exact RespectsIso.postcomp W _ _ (hunit _)

private lemma inverseImage_filtered (W : MorphismProperty P) [W.RespectsIso]
    [W.HasTwoOutOfThreeProperty] [HasColimitsOfSize.{k,k} P]
    [W.IsStableUnderFilteredColimits.{k,k}]
    (hunit : ∀ X, W (adj.unit.app X)) :
    (W.inverseImage G).IsStableUnderFilteredColimits.{k,k} where
  isStableUnderColimitsOfShape K _ _ := by
    constructor
    intro H₁ H₂ c₁ c₂ hc₁ hc₂ t ht f hf
    let d₁ := colimit.desc (H₁ ⋙ G) (G.mapCocone c₁)
    let d₂ := colimit.desc (H₂ ⋙ G) (G.mapCocone c₂)
    let g := colimMap (whiskerRight t G)
    have he : d₁ ≫ G.map f = g ≫ d₂ := by
      apply colimit.hom_ext
      intro j
      dsimp [d₁, d₂, g]
      simp only [ι_colimMap_assoc, colimit.ι_desc_assoc, colimit.ι_desc, Functor.mapCocone_ι_app,
        whiskerRight_app, ← G.map_comp, hf]
    have hg : W g := W.colimMap _ ht
    exact of_precomp W d₁ (G.map f) (comparison_weak adj W hunit hc₁)
      (by rw [he]; exact W.comp_mem _ _ hg (comparison_weak adj W hunit hc₂))

end

private abbrev transferredModel {P : Type v} [Category.{w} P] [ModelCategory P]
    {D : Type v'} [Category.{w'} D] [HasFiniteLimits D] [HasFiniteColimits D]
    (G : D ⥤ P)
    (h₁ : HasFactorization ((trivialFibrations P).inverseImage G).llp
      ((trivialFibrations P).inverseImage G))
    (h₂ : HasFactorization (((fibrations P).inverseImage G).llp ⊓
      (weakEquivalences P).inverseImage G) ((fibrations P).inverseImage G)) :
    ModelCategory D := by
  letI : CategoryWithFibrations D := ⟨(fibrations P).inverseImage G⟩
  letI : CategoryWithWeakEquivalences D := ⟨(weakEquivalences P).inverseImage G⟩
  letI : CategoryWithCofibrations D := ⟨(trivialFibrations D).llp⟩
  haveI : (weakEquivalences D).HasTwoOutOfThreeProperty :=
    inferInstanceAs (((weakEquivalences P).inverseImage G).HasTwoOutOfThreeProperty)
  letI : HasFactorization (cofibrations D) (trivialFibrations D) := h₁
  haveI : (trivialFibrations D).IsStableUnderRetracts :=
    inferInstanceAs (((trivialFibrations P).inverseImage G).IsStableUnderRetracts)
  haveI : (cofibrations D).IsStableUnderRetracts :=
    inferInstanceAs (((trivialFibrations D).llp).IsStableUnderRetracts)
  haveI : IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D) :=
    IsWeakFactorizationSystem.mk' _ _ (fun _ p hi hp => hi p hp)
  letI : HasFactorization ((fibrations D).llp ⊓ weakEquivalences D) (fibrations D) := h₂
  haveI : (weakEquivalences D).IsStableUnderRetracts :=
    inferInstanceAs (((weakEquivalences P).inverseImage G).IsStableUnderRetracts)
  haveI : (fibrations D).IsStableUnderRetracts :=
    inferInstanceAs (((fibrations P).inverseImage G).IsStableUnderRetracts)
  have heq : (fibrations D).llp = (fibrations D).llp ⊓ weakEquivalences D :=
    llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts
      (inf_le_left : (fibrations D).llp ⊓ weakEquivalences D ≤ (fibrations D).llp)
  have hle : (fibrations D).llp ≤ trivialCofibrations D := by
    intro A B i hi
    have hi' : ((fibrations D).llp ⊓ weakEquivalences D) i := heq ▸ hi
    exact ⟨antitone_llp (inf_le_left : trivialFibrations D ≤ fibrations D) _ hi, hi'.2⟩
  have hle' : trivialCofibrations D ≤ (fibrations D).llp := by
    intro A B i hi
    let d := factorizationData ((fibrations D).llp ⊓ weakEquivalences D) (fibrations D) i
    have hp : weakEquivalences D d.p :=
      of_precomp (weakEquivalences D) d.i d.p d.hi.2 (by rw [d.fac]; exact hi.2)
    haveI : HasLiftingProperty i d.p := hi.1 _ ⟨d.hp, hp⟩
    exact of_retract (P := (fibrations D).llp) (RetractArrow.ofLeftLiftingProperty d.fac) d.hi.1
  have hTC : trivialCofibrations D = (fibrations D).llp ⊓ weakEquivalences D :=
    (le_antisymm hle' hle).trans heq
  haveI : IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D) := by
    rw [hTC]
    exact IsWeakFactorizationSystem.mk' _ _ (fun _ p hi hp => hi.1 p hp)
  exact ModelCategory.mk' D

private lemma transferredModel_spec {P : Type v} [Category.{w} P] [M : ModelCategory P]
    {D : Type v'} [Category.{w'} D] [HasFiniteLimits D] [HasFiniteColimits D]
    (G : D ⥤ P)
    (h₁ : HasFactorization ((trivialFibrations P).inverseImage G).llp
      ((trivialFibrations P).inverseImage G))
    (h₂ : HasFactorization (((fibrations P).inverseImage G).llp ⊓
      (weakEquivalences P).inverseImage G) ((fibrations P).inverseImage G)) :
    modelWeak (transferredModel G h₁ h₂) = (modelWeak M).inverseImage G ∧
      modelFib (transferredModel G h₁ h₂) = (modelFib M).inverseImage G :=
  ⟨rfl, rfl⟩


private noncomputable def projectiveGenerator {C : Type u} [SmallCategory C] (X : C) (n : ℕ) :=
  (evaluationLeftAdjoint SSet.{u} (op X)).map (SSet.boundary.{u} n).ι

private noncomputable def projectiveGenerators (C : Type u) [SmallCategory C] :
    MorphismProperty (SimplicialPresheaf C) :=
  .ofHoms (fun (q : C × ℕ) => projectiveGenerator q.1 q.2)

private lemma projectiveGenerators_rlp {C : Type u} [SmallCategory C] :
    (projectiveGenerators C).rlp = projectiveTrivialFibrations C := by
  ext A B f
  constructor
  · intro hf X E D i hi
    cases hi with
    | mk n =>
      exact (evaluationAdjunctionRight SSet.{u} (op X)).hasLiftingProperty_iff _ f |>.mp
        (hf _ ⟨(X, n)⟩)
  · intro hf A B i hi
    rcases hi with ⟨⟨X, n⟩⟩
    exact (evaluationAdjunctionRight SSet.{u} (op X)).hasLiftingProperty_iff _ f |>.mpr
      (hf X _ ⟨n⟩)

private lemma projectiveGenerators_rlp_eq {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) :
    (projectiveGenerators C).rlp = @trivialFibrations _ _ M.categoryWithFibrations
      M.categoryWithWeakEquivalences := by
  letI := M
  change (projectiveGenerators C).rlp = trivialFibrations (SimplicialPresheaf C)
  rw [← cofibrations_rlp, show cofibrations (SimplicialPresheaf C) = _ from hM.2]
  simp only [projectiveCofibrations, ← projectiveGenerators_rlp, rlp_llp_rlp]


private lemma yoneda_presentable {C : Type u} [SmallCategory C]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : C) :
    IsCardinalPresentable (yoneda.obj X) κ := by
  let e : coyoneda.obj (op (yoneda.obj X)) ≅ (evaluation Cᵒᵖ (Type u)).obj (op X) :=
    NatIso.ofComponents (fun P => yonedaEquiv.toIso) (by
      intro P Q f
      ext p
      exact yonedaEquiv_comp p f)
  constructor
  intro K _ _
  exact preservesColimitsOfShape_of_natIso e.symm

private lemma presheaf_presentable {C : Type u} [SmallCategory C]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (P : Cᵒᵖ ⥤ Type u)
    (hP : HasCardinalLT (Arrow (CostructuredArrow yoneda P)) κ) :
    IsCardinalPresentable P κ := by
  letI (i : CostructuredArrow yoneda P) :
      IsCardinalPresentable ((CostructuredArrow.proj yoneda P ⋙ yoneda).obj i) κ :=
    yoneda_presentable κ i.left
  exact isCardinalPresentable_of_isColimit _ (Presheaf.isColimitTautologicalCocone P) κ hP

private def sieveInclusions {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    MorphismProperty (Cᵒᵖ ⥤ Type u) :=
  .ofHoms (fun q : Σ X, J.Cover X => (q.2.1.shrinkFunctor : Subfunctor _).ι)

private lemma sieveInclusions_isLocal {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) :
    (sieveInclusions J).isLocal = Presheaf.IsSheaf J (A := Type u) := by
  ext P
  rw [isSheaf_iff_isSheaf_of_type]
  constructor
  · intro h X S hS
    exact (Presieve.isSheafFor_iff_bijective_shrinkFunctor_ι_comp S P).mpr
      (h _ (show sieveInclusions J (S.shrinkFunctor.ι) from
        @MorphismProperty.ofHoms.mk _ _ (Σ X, J.Cover X) _ _ _ ⟨X, S, hS⟩))
  · intro h X Y f hf
    rcases hf with ⟨⟨Z, S, hS⟩⟩
    exact (Presieve.isSheafFor_iff_bijective_shrinkFunctor_ι_comp S P).mp
      (h _ hS)

private lemma sheaf_inclusion_accessible {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (κ : Cardinal.{u}) [Fact κ.IsRegular]
    (hκ : ∀ (q : Σ X, J.Cover X),
      HasCardinalLT (Arrow (CostructuredArrow yoneda q.2.1.shrinkFunctor.toFunctor)) κ ∧
      HasCardinalLT (Arrow (CostructuredArrow yoneda (shrinkYoneda.{u}.obj q.1))) κ) :
    (sheafToPresheaf J (Type u)).IsCardinalAccessible κ := by
  change (ObjectProperty.ι (Presheaf.IsSheaf J (A := Type u))).IsCardinalAccessible κ
  rw [← sieveInclusions_isLocal J]
  apply (sieveInclusions J).isCardinalAccessible_ι_isLocal κ
  intro X Y f hf
  rcases hf with ⟨q⟩
  exact ⟨presheaf_presentable κ _ (hκ q).1, presheaf_presentable κ _ (hκ q).2⟩

private lemma inclusion_preserves {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (κ : Cardinal.{u}) [Fact κ.IsRegular]
    [(sheafToPresheaf J (Type u)).IsCardinalAccessible κ]
    (K : Type u) [SmallCategory K] [IsCardinalFiltered K κ] :
    PreservesColimitsOfShape K (inclusion J) := by
  haveI := (sheafToPresheaf J (Type u)).preservesColimitsOfShape_of_isCardinalAccessible κ K
  letI : (flipFunctor SimplexCategoryᵒᵖ Cᵒᵖ (Type u)).IsEquivalence :=
    inferInstanceAs (Functor.flipping (C := SimplexCategoryᵒᵖ) (D := Cᵒᵖ) (E := Type u)).functor.IsEquivalence
  apply comp_preservesColimitsOfShape

private lemma presentable_generators_and_sieves {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {ι : Type u} (S : ι → SimplicialPresheaf C) :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular),
      (sheafToPresheaf J (Type u)).IsCardinalAccessible κ ∧
      ∀ i, IsCardinalPresentable (S i) κ := by
  let e : SimplicialPresheaf C ≌ ((C × SimplexCategory)ᵒᵖ ⥤ Type u) :=
    Functor.currying.trans
      (((Functor.whiskeringLeft _ _ (Type u)).obj (prodOpEquiv (C := C) (D := SimplexCategory)).functor).asEquivalence)
  let P : (ι ⊕ ((Σ X, J.Cover X) ⊕ C)) → Type u := Sum.elim
    (fun i => Arrow (CostructuredArrow yoneda (e.functor.obj (S i))))
    (Sum.elim (fun q => Arrow (CostructuredArrow yoneda q.2.1.shrinkFunctor.toFunctor))
      (fun X => Arrow (CostructuredArrow yoneda (shrinkYoneda.{u}.obj X))))
  obtain ⟨κ, hκ, hP⟩ := HasCardinalLT.exists_regular_cardinal_forall.{u} P
  letI : Fact κ.IsRegular := ⟨hκ⟩
  refine ⟨κ, inferInstance, sheaf_inclusion_accessible J κ
    (fun q => ⟨hP (.inr (.inl q)), hP (.inr (.inr q.1))⟩), fun i => ?_⟩
  exact (isCardinalPresentable_iff_of_isEquivalence (S i) κ e.functor).mp
    (presheaf_presentable κ _ (hP (.inl i)))

private lemma locallyLifts_bot_iff {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) {A B : SSet.{u}} (i : A ⟶ B) :
    locallyLifts (⊥ : GrothendieckTopology C) i p ↔
      ∀ X : C, HasLiftingProperty i (p.app (op X)) := by
  constructor
  · intro h X
    constructor
    intro a b sq
    obtain ⟨R, hR, hl⟩ := h X a b sq
    have hid : R (𝟙 X) := by rw [GrothendieckTopology.bot_covering.mp hR]; trivial
    obtain ⟨l, h₁, h₂⟩ := hl (𝟙 X) hid
    refine ⟨⟨l, ?_, ?_⟩⟩
    · simpa only [op_id, P.map_id, Category.comp_id] using h₁
    · simpa only [op_id, Q.map_id, Category.comp_id] using h₂
  · intro h X a b sq
    refine ⟨⊤, GrothendieckTopology.top_mem _ _, fun Y g _ => ?_⟩
    letI := h X
    refine ⟨sq.lift ≫ P.map g.op, ?_, ?_⟩
    · rw [← Category.assoc, sq.fac_left]
    · rw [Category.assoc, p.naturality, ← Category.assoc, sq.fac_right]

private lemma representable_local_trivial_weak {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {P : SimplicialPresheaf C} (X : C)
    (p : P ⟶ yoneda.obj X ⋙ SimplicialObject.const (Type u))
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p) :
    modelWeak M p := by
  letI := M
  obtain ⟨V, f, _, hV, hf, _⟩ := resolve_local_trivial_fibration (⊥ : GrothendieckTopology C)
    (𝟙 P) (fun n => (locallyLifts_bot_iff _ _).mpr (fun X => by infer_instance))
  have hfl (n : ℕ) (Y : C) :
      HasLiftingProperty (SSet.boundary.{u} n).ι (f.app (op Y)) := by
    have hn := hf n
    rw [Category.comp_id] at hn
    exact (locallyLifts_bot_iff _ _).mp hn Y
  have htf : projectiveTrivialFibrations C f := by
    show ∀ Y : C, SSet.modelCategoryQuillen.I.rlp (f.app (op Y))
    intro Y A B i hi
    cases hi with
    | mk n => exact hfl n Y
  have hwf : weakEquivalences (SimplicialPresheaf C) f :=
    (show trivialFibrations (SimplicialPresheaf C) f by
      rw [← projectiveGenerators_rlp_eq J M hM, projectiveGenerators_rlp]
      exact htf).2
  have hfp : hypercovers J (f ≫ p) := by
    refine ⟨⟨X, ⟨Iso.refl _⟩⟩, hV, ?_⟩
    intro n Y a b sq
    let i := (SSet.boundary.{u} n).ι
    have sq' : CommSq (a ≫ f.app (op Y)) i (p.app (op Y)) b := ⟨by
      simpa only [Category.assoc, NatTrans.comp_app] using sq.w⟩
    obtain ⟨R, hR, h⟩ := hp n Y _ _ sq'
    refine ⟨R, hR, fun Z g hg => ?_⟩
    obtain ⟨l, hl, hr⟩ := h g hg
    have sq'' : CommSq (a ≫ V.map g.op) i (f.app (op Z)) l := ⟨by
      simpa only [Category.assoc, f.naturality] using hl.symm⟩
    letI := hfl n Z
    exact ⟨sq''.lift, sq''.fac_left, by rw [NatTrans.comp_app, ← Category.assoc, sq''.fac_right, hr]⟩
  exact of_precomp (weakEquivalences (SimplicialPresheaf C)) f p hwf
    (hypercover_weak J M hM _ hfp)

private abbrev discreteRepresentable {C : Type u} [SmallCategory C] (X : C) :
    SimplicialPresheaf C := yoneda.obj X ⋙ SimplicialObject.const (Type u)

private def vertexHom {C : Type u} [SmallCategory C] (X : C) {P : SimplicialPresheaf C}
    (x : (P.obj (op X)).obj (op (SimplexCategory.mk 0))) :
    discreteRepresentable X ⟶ P where
  app Y :=
    { app := fun d => ↾fun f => (P.map f.op).app d
        ((P.obj (op X)).map (default : d.unop ⟶ SimplexCategory.mk 0).op x)
      naturality := by
        intro d e g
        ext f
        change (P.map f.op).app e
            ((P.obj (op X)).map (default : e.unop ⟶ SimplexCategory.mk 0).op x) =
          (P.obj Y).map g ((P.map f.op).app d
            ((P.obj (op X)).map (default : d.unop ⟶ SimplexCategory.mk 0).op x))
        rw [← (P.map f.op).naturality_apply]
        have hh : (default : e.unop ⟶ SimplexCategory.mk 0).op =
          (default : d.unop ⟶ SimplexCategory.mk 0).op ≫ g := Subsingleton.elim _ _
        rw [hh, Functor.map_comp, types_comp_apply] }
  naturality := by
    intro Y Z g
    ext d f
    change (P.map (g.unop ≫ f).op).app d
        ((P.obj (op X)).map (default : d.unop ⟶ SimplexCategory.mk 0).op x) =
      (P.map g).app d ((P.map f.op).app d
        ((P.obj (op X)).map (default : d.unop ⟶ SimplexCategory.mk 0).op x))
    rw [op_comp, Functor.map_comp, NatTrans.comp_app, types_comp_apply]
    rfl

private lemma vertexHom_at_id {C : Type u} [SmallCategory C] (X : C)
    {P : SimplicialPresheaf C} (x : (P.obj (op X)).obj (op (SimplexCategory.mk 0))) :
    ((vertexHom X x).app (op X)).app (op (SimplexCategory.mk 0)) (𝟙 X) = x := by
  change (P.map (𝟙 X).op).app _ ((P.obj (op X)).map
    (default : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 0).op x) = x
  rw [show (default : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 0) = 𝟙 _ from
    Subsingleton.elim _ _]
  simp

private lemma vertexHom_ext {C : Type u} [SmallCategory C] {X : C}
    {P : SimplicialPresheaf C} {f g : discreteRepresentable X ⟶ P}
    (h : (f.app (op X)).app (op (SimplexCategory.mk 0)) (𝟙 X) =
      (g.app (op X)).app (op (SimplexCategory.mk 0)) (𝟙 X)) : f = g := by
  ext Y d a
  have hx (b : discreteRepresentable X ⟶ P) :
      (b.app Y).app d a = (P.map a.op).app d ((P.obj (op X)).map
        (default : d.unop ⟶ SimplexCategory.mk 0).op
        ((b.app (op X)).app (op (SimplexCategory.mk 0)) (𝟙 X))) := by
    have t := congrArg (fun k => k.app d (𝟙 X)) (b.naturality a.op)
    change (b.app Y).app d (a ≫ 𝟙 X) = (P.map a.op).app d ((b.app (op X)).app d (𝟙 X)) at t
    rw [Category.comp_id] at t
    rw [t]
    congr 1
    exact (b.app (op X)).naturality_apply (default : d.unop ⟶ SimplexCategory.mk 0).op (𝟙 X)
  change (f.app Y).app d a = (g.app Y).app d a
  rw [hx f, hx g, h]

private lemma discreteRepresentable_projectiveCofibrant {C : Type u} [SmallCategory C]
    (X : C) : projectiveCofibrations C (initial.to (discreteRepresentable X)) := by
  intro P Q p hp
  constructor
  intro a b sq
  let d := op (SimplexCategory.mk 0)
  let x : (Q.obj (op X)).obj d := (b.app (op X)).app d (𝟙 X)
  let k : SSet.stdSimplex.{u}.obj (SimplexCategory.mk 0) ⟶ Q.obj (op X) :=
    SSet.yonedaEquiv.symm x
  let hi : IsInitial (SSet.boundary.{u} 0 : SSet.{u}) := by
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  let t : CommSq (hi.to (P.obj (op X))) (SSet.boundary.{u} 0).ι (p.app (op X)) k :=
    ⟨hi.hom_ext _ _⟩
  letI := hp X _ (SSet.modelCategoryQuillen.boundary_ι_mem_I 0)
  refine ⟨⟨vertexHom X (SSet.yonedaEquiv t.lift), initial.hom_ext _ _, ?_⟩⟩
  apply vertexHom_ext
  have ht := congrArg SSet.yonedaEquiv t.fac_right
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at ht
  change (p.app (op X)).app d (((vertexHom X (SSet.yonedaEquiv t.lift)).app
    (op X)).app d (𝟙 X)) = x
  rw [vertexHom_at_id]
  exact ht

private noncomputable def hypercoverFactor {C : Type u} [SmallCategory C]
    (M : ModelCategory (SimplicialPresheaf C)) (J : GrothendieckTopology C)
    (j : BoundedHypercover J) :=
  letI := M
  factorizationData (cofibrations (SimplicialPresheaf C))
    (trivialFibrations (SimplicialPresheaf C)) j.2.2.1

private lemma hypercoverFactor_trivialCofibration {C : Type u} [SmallCategory C]
    (M : ModelCategory (SimplicialPresheaf C)) (J : GrothendieckTopology C)
    (hM : IsLocalProjective J M) (j : BoundedHypercover J) :
    @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences
      _ _ (hypercoverFactor M J j).i := by
  letI := M
  let d := hypercoverFactor M J j
  refine ⟨d.hi, of_postcomp (weakEquivalences _) d.i d.p d.hp.2 ?_⟩
  rw [d.fac]
  exact hypercover_weak J M hM _ j.2.2.2

private lemma lift_sections_of_bounded_descent {C : Type u} [SmallCategory C]
    (M : ModelCategory (SimplicialPresheaf C)) (J : GrothendieckTopology C)
    (hM : IsLocalProjective J M)
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p)
    (hs : ∀ j : BoundedHypercover J, HasLiftingProperty (hypercoverFactor M J j).i p)
    (X : C) (q : discreteRepresentable X ⟶ Q) :
    ∃ l : discreteRepresentable X ⟶ P, l ≫ p = q := by
  letI := M
  obtain ⟨⟨K, Y, v, hv⟩, h, l, hl⟩ := exists_boundedHypercover_refinement J p hp X q
  change Y = X at h
  subst Y
  simp only [eqToHom_refl, Category.id_comp] at hl
  let j : BoundedHypercover J := ⟨K, X, v, hv⟩
  let d := hypercoverFactor M J j
  let s : CommSq l d.i p (d.p ≫ q) :=
    ⟨by rw [← Category.assoc, d.fac]; exact hl⟩
  letI : HasLiftingProperty d.i p := hs j
  have hc : cofibrations (SimplicialPresheaf C) (initial.to (discreteRepresentable X)) := by
    change modelCof M _
    rw [hM.2]
    exact discreteRepresentable_projectiveCofibrant X
  have hcof := hc
  rw [← llp_eq_of_wfs (cofibrations (SimplicialPresheaf C))
    (trivialFibrations (SimplicialPresheaf C))] at hcof
  let e : CommSq (initial.to d.Z) (initial.to (discreteRepresentable X)) d.p (𝟙 _) :=
    ⟨initial.hom_ext _ _⟩
  letI : HasLiftingProperty (initial.to (discreteRepresentable X)) d.p := hcof _ d.hp
  exact ⟨e.lift ≫ s.lift, by rw [Category.assoc, s.fac_right, ← Category.assoc, e.fac_right,
    Category.id_comp]⟩

private lemma surjective_vertices_of_bounded_descent {C : Type u} [SmallCategory C]
    (M : ModelCategory (SimplicialPresheaf C)) (J : GrothendieckTopology C)
    (hM : IsLocalProjective J M)
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p)
    (hs : ∀ j : BoundedHypercover J, HasLiftingProperty (hypercoverFactor M J j).i p)
    (X : C) : Function.Surjective ((p.app (op X)).app (op (SimplexCategory.mk 0))) := by
  intro x
  obtain ⟨l, hl⟩ := lift_sections_of_bounded_descent M J hM p hp hs X (vertexHom X x)
  exact ⟨(l.app (op X)).app (op (SimplexCategory.mk 0)) (𝟙 X),
    (congrArg (fun a => (a.app (op X)).app (op (SimplexCategory.mk 0)) (𝟙 X)) hl).trans
      (vertexHom_at_id X x)⟩

private lemma boundaryZero_hasLiftingProperty_of_surjective {P Q : SSet.{u}}
    (p : P ⟶ Q) (hp : Function.Surjective (p.app (op (SimplexCategory.mk 0)))) :
    HasLiftingProperty (SSet.boundary.{u} 0).ι p := by
  let h : IsInitial (SSet.boundary.{u} 0 : SSet.{u}) := by
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  constructor
  intro a b sq
  obtain ⟨x, hx⟩ := hp (SSet.yonedaEquiv b)
  refine ⟨⟨SSet.yonedaEquiv.symm x, h.hom_ext _ _, ?_⟩⟩
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hx

private lemma hasLiftingProperty_of_cotensorGap_surjective {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    {A B : SSet.{u}} (i : A ⟶ B) (X : C)
    (h : Function.Surjective (((cotensorGap p i).app (op X)).app (op (SimplexCategory.mk 0)))) :
    HasLiftingProperty i (p.app (op X)) := by
  let Z := CategoryTheory.Arrow.mk (p.app (op X))
  let I := CategoryTheory.Arrow.mk i
  let E := (SSet.boundary.{u} 0 : SSet.{u})
  let T := SSet.stdSimplex.{u}.obj (SimplexCategory.mk 0)
  let hE : IsInitial E := by
    dsimp only [E]
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  let e : E ⟶ T := (SSet.boundary.{u} 0).ι
  let G := (MonoidalCategory.curriedTensor SSet.{u}).leibnizPushout.obj I
  have hG : G.obj (CategoryTheory.Arrow.mk e) ≅ I := by
    have w : e = hE.to T := hE.hom_ext _ _
    rw [w]
    exact MonoidalCategory.Arrow.PushoutProduct.isInitialIsTerminalIso I hE
      SSet.stdSimplex.isTerminalObj₀
  have hl := boundaryZero_hasLiftingProperty_of_surjective ((cotensorGap p i).app (op X)) h
  exact (HasLiftingProperty.iff_of_arrow_iso_left hG (p.app (op X))).mp
    ((MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_iff
      (X := I) (Y := CategoryTheory.Arrow.mk e) (Z := Z)).mpr hl)

set_option maxHeartbeats 600000 in
private lemma projectiveTrivialFibration_of_bounded_descent {C : Type u} [SmallCategory C]
    (M : ModelCategory (SimplicialPresheaf C)) (J : GrothendieckTopology C)
    (hM : IsLocalProjective J M)
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p)
    (hs : ∀ (j : BoundedHypercover J) (n : ℕ),
      HasLiftingProperty (hypercoverFactor M J j).i (cotensorGap p (SSet.boundary.{u} n).ι)) :
    projectiveTrivialFibrations C p := by
  show ∀ (X : C), SSet.modelCategoryQuillen.I.rlp (p.app (op X))
  have hl (site : C) (n : ℕ) : HasLiftingProperty (SSet.boundary.{u} n).ι (p.app (op site)) :=
    hasLiftingProperty_of_cotensorGap_surjective _ _ site
      (surjective_vertices_of_bounded_descent M J hM (cotensorGap p (SSet.boundary.{u} n).ι)
        (locallyLifts_cotensorGap J p hp n) (fun j => hs j n) site)
  intro site A B i hi
  cases hi with
  | mk n => exact hl _ n

set_option maxHeartbeats 800000 in
private def tensorParameter {C : Type u} [SmallCategory C] :
    SSet.{u} ⥤ SimplicialPresheaf C ⥤ SimplicialPresheaf C :=
  MonoidalCategory.curriedTensor SSet.{u} ⋙ whiskeringRight Cᵒᵖ SSet.{u} SSet.{u}

private def homParameter {C : Type u} [SmallCategory C] :
    SSet.{u}ᵒᵖ ⥤ SimplicialPresheaf C ⥤ SimplicialPresheaf C :=
  MonoidalClosed.internalHom ⋙ whiskeringRight Cᵒᵖ SSet.{u} SSet.{u}

private def tensorParameterAdjunction {C : Type u} [SmallCategory C] :
    ParametrizedAdjunction (tensorParameter (C := C)) homParameter where
  adj K := (MonoidalClosed.internalHomAdjunction₂.adj K).whiskerRight Cᵒᵖ
  unit_whiskerRight_map f := by
    apply NatTrans.ext
    funext P
    apply NatTrans.ext
    funext X
    exact congrArg (fun z => z.app (P.obj X))
      (MonoidalClosed.internalHomAdjunction₂.unit_whiskerRight_map f)

private noncomputable def tensorPushout {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) {A B : SSet.{u}} (i : A ⟶ B) :
    Arrow (SimplicialPresheaf C) :=
  ((tensorParameter (C := C)).leibnizPushout.obj (Arrow.mk i)).obj (Arrow.mk p)

private lemma tensorPushout_hasLiftingProperty_iff {C : Type u} [SmallCategory C]
    {P Q U V : SimplicialPresheaf C} (g : U ⟶ V) (p : P ⟶ Q) {A B : SSet.{u}} (i : A ⟶ B) :
    HasLiftingProperty (tensorPushout g i).hom p ↔
      HasLiftingProperty g (cotensorGap p i) := by
  let pb := Functor.PullbackObjObj.ofHasPullback (homParameter (C := C)) i p
  let po := Functor.PushoutObjObj.ofHasPushout (tensorParameter (C := C)) i g
  have h := ParametrizedAdjunction.hasLiftingProperty_iff tensorParameterAdjunction po pb
  let F : SSet.{u}ᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u} := MonoidalClosed.internalHom
  let I := CategoryTheory.Arrow.mk i
  let D (Z : Cᵒᵖ) := Functor.PullbackObjObj.ofHasPullback F I.hom ((pointwiseArrow p).obj Z).hom
  let E (X : Cᵒᵖ) : pb.pt.obj X ≅ (D X).pt :=
    ((pb.isPullback.map ((evaluation Cᵒᵖ SSet.{u}).obj X))).isoIsPullback _ _ (D X).isPullback
  have ef (X : Cᵒᵖ) : (E X).hom ≫ (D X).fst = pb.fst.app X :=
    IsPullback.isoIsPullback_hom_fst ..
  have es (X : Cᵒᵖ) : (E X).hom ≫ (D X).snd = pb.snd.app X :=
    IsPullback.isoIsPullback_hom_snd ..
  let e : pb.pt ≅ (pointwiseArrow p ⋙ F.leibnizPullback.obj (op I)) ⋙ Arrow.rightFunc :=
    NatIso.ofComponents E (by
      intro X Y f
      let m := (pointwiseArrow p).map f
      change pb.pt.map f ≫ (E Y).hom =
        (E X).hom ≫ (Functor.PullbackObjObj.mapArrowRight (f₁ := I) (D X) (D Y) m).right
      have hf : (Functor.PullbackObjObj.mapArrowRight (f₁ := I) (D X) (D Y) m).right ≫
          (D Y).fst = (D X).fst ≫ (F.obj (op I.left)).map m.left := by
        exact (D Y).isPullback.lift_fst _ _ _
      have hs : (Functor.PullbackObjObj.mapArrowRight (f₁ := I) (D X) (D Y) m).right ≫
          (D Y).snd = (D X).snd ≫ (F.obj (op I.right)).map m.right := by
        exact (D Y).isPullback.lift_snd _ _ _
      apply (D Y).hom_ext
      · rw [Category.assoc, ef, Category.assoc, hf, ← Category.assoc, ef]
        exact pb.fst.naturality f
      · rw [Category.assoc, es, Category.assoc, hs, ← Category.assoc, es]
        exact pb.snd.naturality f)
  have he : CategoryTheory.Arrow.mk pb.π ≅ CategoryTheory.Arrow.mk (cotensorGap p i) :=
    CategoryTheory.Arrow.isoMk' _ _ (Iso.refl _) e (by
      apply NatTrans.ext
      funext X
      change 𝟙 _ ≫ (D X).π = pb.π.app X ≫ (E X).hom
      rw [Category.id_comp]
      have hAf : pb.π.app X ≫ pb.fst.app X = (F.map I.hom.op).app (P.obj X) :=
        NatTrans.congr_app pb.π_fst X
      have hAs : pb.π.app X ≫ pb.snd.app X = (F.obj (op I.right)).map (p.app X) :=
        NatTrans.congr_app pb.π_snd X
      apply (D X).hom_ext
      · have hf' :
          (pb.π.app X ≫ (E X).hom) ≫ (D X).fst = pb.π.app X ≫ pb.fst.app X :=
          (Category.assoc (obj := SSet.{u}) (pb.π.app X) (E X).hom (D X).fst).trans
            (congrArg (fun (k : pb.pt.obj X ⟶ _) => pb.π.app X ≫ k) (ef X))
        exact ((D X).π_fst.trans hAf.symm).trans hf'.symm
      · have hs' :
          (pb.π.app X ≫ (E X).hom) ≫ (D X).snd = pb.π.app X ≫ pb.snd.app X :=
          (Category.assoc (obj := SSet.{u}) (pb.π.app X) (E X).hom (D X).snd).trans
            (congrArg (fun (k : pb.pt.obj X ⟶ _) => pb.π.app X ≫ k) (es X))
        exact ((D X).π_snd.trans hAs.symm).trans hs'.symm)
  exact h.trans (HasLiftingProperty.iff_of_arrow_iso_right g he)

private lemma sset_leibnizPushout_mono {A B D E : SSet.{u}}
    (i : A ⟶ B) (j : D ⟶ E) [Mono i] [Mono j] :
    Mono (((MonoidalCategory.curriedTensor SSet.{u}).leibnizPushout.obj (CategoryTheory.Arrow.mk i)).obj (CategoryTheory.Arrow.mk j)).hom := by
  let S := SSet.Subcomplex.range i
  let T := SSet.Subcomplex.range j
  let ei : CategoryTheory.Arrow.mk i ≅ CategoryTheory.Arrow.mk S.ι :=
    Arrow.isoMk' _ _ (asIso (SSet.Subcomplex.toRange i)) (Iso.refl _)
      (by simpa [S] using (SSet.Subcomplex.toRange_ι i).symm)
  let ej : CategoryTheory.Arrow.mk j ≅ CategoryTheory.Arrow.mk T.ι :=
    Arrow.isoMk' _ _ (asIso (SSet.Subcomplex.toRange j)) (Iso.refl _)
      (by simpa [T] using (SSet.Subcomplex.toRange_ι j).symm)
  let F := (MonoidalCategory.curriedTensor SSet.{u}).leibnizPushout
  let e := ((F.mapIso ei).app (CategoryTheory.Arrow.mk j)) ≪≫ (F.obj (CategoryTheory.Arrow.mk S.ι)).mapIso ej
  exact ((monomorphisms SSet.{u}).arrow_mk_iso_iff
    (SSet.Subcomplex.unionProd.ιIso S T ≪≫ e.symm)).mp inferInstance

private lemma cotensorGap_projectiveTrivial_mono {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) (hp : projectiveTrivialFibrations C p)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    projectiveTrivialFibrations C (cotensorGap p i) := by
  show ∀ X : C, SSet.modelCategoryQuillen.I.rlp ((cotensorGap p i).app (op X))
  intro site D E j hj
  cases hj with
  | mk n =>
    let f := p.app (op site)
    let j := (SSet.boundary.{u} n).ι
    let t := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) i j
    let g := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i f
    change HasLiftingProperty j g.π
    apply (MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff t g).mp
    have hf := hp site
    rw [← SSet.rlp_monomorphisms] at hf
    exact hf _ (sset_leibnizPushout_mono i j)

private lemma cotensorGap_projectiveTrivial_anodyne {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ X : C, SSet.modelCategoryQuillen.J.rlp (p.app (op X)))
    {A B : SSet.{u}} (i : A ⟶ B) (hi : SSet.anodyneExtensions i) :
    projectiveTrivialFibrations C (cotensorGap p i) := by
  show ∀ X : C, SSet.modelCategoryQuillen.I.rlp ((cotensorGap p i).app (op X))
  intro site D E j hj
  cases hj with
  | mk n =>
    let f := p.app (op site)
    let j := (SSet.boundary.{u} n).ι
    let t := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) i j
    let g := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i f
    change HasLiftingProperty j g.π
    exact (MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff t g).mp
      (SSet.anodyneExtensions_pushoutObjObjι' t hi _ (hp site))

private lemma tensorPushout_projectiveCofibration {C : Type u} [SmallCategory C]
    {U V : SimplicialPresheaf C} (g : U ⟶ V) (hg : projectiveCofibrations C g)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    projectiveCofibrations C (tensorPushout g i).hom := by
  intro P Q p hp
  exact (tensorPushout_hasLiftingProperty_iff g p i).mpr
    (hg _ (cotensorGap_projectiveTrivial_mono p hp i))

private lemma tensorPushout_lifts_sectionwiseFibration {C : Type u} [SmallCategory C]
    {U V P Q : SimplicialPresheaf C} (g : U ⟶ V) (hg : projectiveCofibrations C g)
    (p : P ⟶ Q) (hp : ∀ X : C, SSet.modelCategoryQuillen.J.rlp (p.app (op X)))
    {A B : SSet.{u}} (i : A ⟶ B) (hi : SSet.anodyneExtensions i) :
    HasLiftingProperty (tensorPushout g i).hom p :=
  (tensorPushout_hasLiftingProperty_iff g p i).mpr
    (hg _ (cotensorGap_projectiveTrivial_anodyne p hp i hi))

private noncomputable def tensorBoundary {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) (n : ℕ) : Arrow (SimplicialPresheaf C) :=
  tensorPushout p (SSet.boundary.{u} n).ι

private lemma tensorBoundary_hasLiftingProperty_iff {C : Type u} [SmallCategory C]
    {P Q U V : SimplicialPresheaf C} (g : U ⟶ V) (p : P ⟶ Q) (n : ℕ) :
    HasLiftingProperty (tensorBoundary g n).hom p ↔
      HasLiftingProperty g (cotensorGap p (SSet.boundary.{u} n).ι) :=
  tensorPushout_hasLiftingProperty_iff g p _

private lemma tensorBoundary_projectiveCofibration {C : Type u} [SmallCategory C]
    {U V : SimplicialPresheaf C} (g : U ⟶ V) (hg : projectiveCofibrations C g) (n : ℕ) :
    projectiveCofibrations C (tensorBoundary g n).hom :=
  tensorPushout_projectiveCofibration g hg _

private lemma degreewiseFree_replacement {C : Type u} [SmallCategory C]
    (P : SimplicialPresheaf C) :
    ∃ (V : SimplicialPresheaf C) (f : V ⟶ P), degreewiseFree V ∧
      projectiveCofibrations C (initial.to V) ∧ projectiveTrivialFibrations C f := by
  obtain ⟨V, f, hc, hV, hf, _⟩ := resolve_local_trivial_fibration (⊥ : GrothendieckTopology C)
    (𝟙 P) (fun n => (locallyLifts_bot_iff _ _).mpr (fun X => by infer_instance))
  refine ⟨V, f, hV, hc, ?_⟩
  have hl (site : C) (n : ℕ) : HasLiftingProperty (SSet.boundary.{u} n).ι (f.app (op site)) := by
    have h := hf n
    rw [Category.comp_id] at h
    exact (locallyLifts_bot_iff _ _).mp h site
  show ∀ site : C, SSet.modelCategoryQuillen.I.rlp (f.app (op site))
  intro site A B i hi
  cases hi with
  | mk n => exact hl _ n

private lemma precomp_projectiveTrivial_locallyLifts {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P P' Q : SimplicialPresheaf C} (f : P' ⟶ P)
    (p : P ⟶ Q) (hf : projectiveTrivialFibrations C f) (n : ℕ)
    (hp : locallyLifts J (SSet.boundary.{u} n).ι p) :
    locallyLifts J (SSet.boundary.{u} n).ι (f ≫ p) := by
  intro Y a b sq
  let i := (SSet.boundary.{u} n).ι
  have sq' : CommSq (a ≫ f.app (op Y)) i (p.app (op Y)) b := ⟨by
    simpa only [Category.assoc, NatTrans.comp_app] using sq.w⟩
  obtain ⟨R, hR, h⟩ := hp Y _ _ sq'
  refine ⟨R, hR, fun Z g hg => ?_⟩
  obtain ⟨l, hl, hr⟩ := h g hg
  have sq'' : CommSq (a ≫ P'.map g.op) i (f.app (op Z)) l := ⟨by
    simpa only [Category.assoc, f.naturality] using hl.symm⟩
  letI : HasLiftingProperty i (f.app (op Z)) := hf Z _ ⟨n⟩
  exact ⟨sq''.lift, sq''.fac_left, by rw [NatTrans.comp_app, ← Category.assoc, sq''.fac_right, hr]⟩

private lemma projectiveTrivial_is_modelTrivial {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {P Q : SimplicialPresheaf C}
    (p : P ⟶ Q) (hp : projectiveTrivialFibrations C p) :
    @trivialFibrations _ _ M.categoryWithFibrations M.categoryWithWeakEquivalences _ _ p := by
  rw [← projectiveGenerators_rlp_eq J M hM, projectiveGenerators_rlp]
  exact hp

private lemma types_cofan_vanKampen {I : Type u} {A : I → Type u} {c : Cofan A}
    (hc : IsColimit c) : IsVanKampenColimit c := by
  intro D d α f hcomm _
  let e := Discrete.natIso (F := Discrete.functor (fun i => D.obj ⟨i⟩))
    (G := D) (fun _ => Iso.refl _)
  let d' : Cofan (fun j => D.obj ⟨j⟩) := Cofan.mk d.pt (fun j => d.ι.app ⟨j⟩)
  have ee : ((Cocone.precompose e.hom).obj d) ≅ d' :=
    Cocone.ext (Iso.refl _) (by
      rintro ⟨j⟩
      change (𝟙 _ ≫ d.ι.app ⟨j⟩) ≫ 𝟙 _ = d.ι.app ⟨j⟩
      simp)
  let E := (IsColimit.precomposeHomEquiv e d).symm.trans (IsColimit.equivIsoColimit ee)
  constructor
  · rintro ⟨hd⟩ ⟨i⟩
    have hd' : IsColimit d' := E hd
    rw [Types.isPullback_iff]
    refine ⟨(NatTrans.congr_app hcomm ⟨i⟩).symm, ?_, ?_⟩
    · rintro x y ⟨h, _⟩
      exact Cofan.inj_injective_of_isColimit hd' i h
    · intro x z hz
      obtain ⟨j, y, hy⟩ := Cofan.inj_jointly_surjective_of_isColimit hd' x
      have h : α.app ⟨j⟩ ≫ c.inj j = d'.inj j ≫ f :=
        NatTrans.congr_app hcomm ⟨j⟩
      have hn : c.inj j (α.app ⟨j⟩ y) = f (d'.inj j y) :=
        ConcreteCategory.congr_hom h y
      rw [hy, hz] at hn
      have hij := Cofan.eq_of_inj_apply_eq_of_isColimit hc _ _ hn
      subst j
      exact ⟨y, hy, Cofan.inj_injective_of_isColimit hc i hn⟩
  · intro hpb
    have hd' : Nonempty (IsColimit d') := by
      rw [Cofan.nonempty_isColimit_iff_bijective_fromSigma]
      constructor
      · rintro ⟨i, x⟩ ⟨j, y⟩ h
        change d'.inj i x = d'.inj j y at h
        have hi : f (d'.inj i x) = c.inj i (α.app ⟨i⟩ x) :=
          ConcreteCategory.congr_hom (hpb ⟨i⟩).w x
        have hj : f (d'.inj j y) = c.inj j (α.app ⟨j⟩ y) :=
          ConcreteCategory.congr_hom (hpb ⟨j⟩).w y
        rw [h, hj] at hi
        have hij := Cofan.eq_of_inj_apply_eq_of_isColimit hc _ _ hi.symm
        subst j
        have hxy : x = y := Types.ext_of_isPullback (hpb ⟨i⟩) h
          (Cofan.inj_injective_of_isColimit hc i hi.symm)
        subst y
        rfl
      · intro x
        obtain ⟨i, z, hz⟩ := Cofan.inj_jointly_surjective_of_isColimit hc (f x)
        obtain ⟨y, hy, _⟩ := Types.exists_of_isPullback (hpb ⟨i⟩) x z hz.symm
        exact ⟨⟨i, y⟩, hy⟩
    exact ⟨E.symm hd'.some⟩

private lemma cofan_toTypes_vanKampen {D : Type v} [Category.{w} D]
    {I : Type u} {A : I → (D ⥤ Type u)} {c : Cofan A}
    (hc : IsColimit c) : IsVanKampenColimit c := by
  apply isVanKampenColimit_of_evaluation
  intro d
  let E := (evaluation D (Type u)).obj d
  let e := Discrete.natIso (F := Discrete.functor (fun i => (A i).obj d))
    (G := Discrete.functor A ⋙ E) (fun i => Iso.refl _)
  let c' := (Cocone.precompose e.hom).obj (E.mapCocone c)
  have hc' : IsColimit c' := (IsColimit.precomposeHomEquiv e _).symm
    (isColimitOfPreserves E hc)
  exact (IsVanKampenColimit.precompose_isIso_iff e.hom).mp (types_cofan_vanKampen hc')

private noncomputable def pullbackCofan {D : Type v} [Category.{w} D] [HasPullbacks D]
    {I : Type u} {A : I → D} (c : Cofan A) {B : D} (p : B ⟶ c.pt) :
    Cofan (fun j => pullback p (c.inj j)) :=
  Cofan.mk B (fun j => pullback.fst p (c.inj j))

private lemma pullbackCofan_isColimit {D : Type v} [Category.{w} D] [HasPullbacks D]
    {I : Type u} {A : I → D} {c : Cofan A} (hc : IsVanKampenColimit c)
    {B : D} (p : B ⟶ c.pt) : Nonempty (IsColimit (pullbackCofan c p)) := by
  refine hc.isUniversal (pullbackCofan c p)
    (Discrete.natTrans (fun j => pullback.snd p (c.inj j.as))) p ?_ (.of_discrete _) ?_
  · ext ⟨j⟩
    exact (pullback.condition (f := p) (g := c.inj j)).symm
  · rintro ⟨j⟩
    exact IsPullback.of_hasPullback p (c.inj j)

private lemma cofan_rlp_mono {D : Type v} [Category.{w} D] [HasPullbacks D]
    {I : Type u} {P Q : I → D} (cP : Cofan P) (cQ : Cofan Q)
    (hcP : IsColimit cP) (hcQ : IsVanKampenColimit cQ)
    (p : ∀ j, P j ⟶ Q j) (f : cP.pt ⟶ cQ.pt)
    (h : ∀ j, cP.inj j ≫ f = p j ≫ cQ.inj j)
    (hVK : ∀ {T : I → D} {c : Cofan T}, IsColimit c → IsVanKampenColimit c)
    (hr : ∀ j, (monomorphisms D).rlp (p j)) : (monomorphisms D).rlp f := by
  have hp (j : I) : IsPullback (cP.inj j) (p j) f (cQ.inj j) := by
    apply (hcQ cP (Discrete.natTrans (fun j => p j.as)) f _ (.of_discrete _)).mp ⟨hcP⟩ ⟨j⟩
    ext ⟨k⟩
    exact (h k).symm
  intro A B i hi
  letI : Mono i := hi
  constructor
  intro a b sq
  let cB := pullbackCofan cQ b
  let hB := (pullbackCofan_isColimit hcQ b).some
  let bQ (j : I) := pullback.snd b (cQ.inj j)
  let bH (j : I) : IsPullback (cB.inj j) (bQ j) b (cQ.inj j) :=
    IsPullback.of_hasPullback _ _
  let AI (j : I) := pullback.fst i (cB.inj j)
  let BI (j : I) := pullback.snd i (cB.inj j)
  have hAI (j : I) : AI j ≫ i = BI j ≫ cB.inj j := pullback.condition
  let Aapp (j : I) := (hp j).lift (AI j ≫ a) (BI j ≫ bQ j) (by
    calc
      _ = AI j ≫ i ≫ b := by simp only [Category.assoc, sq.w]
      _ = (BI j ≫ cB.inj j) ≫ b :=
        (Category.assoc (AI j) i b).symm.trans (congrArg (fun k => k ≫ b) (hAI j))
      _ = BI j ≫ bQ j ≫ cQ.inj j :=
        (Category.assoc (BI j) _ b).trans (congrArg (fun k => BI j ≫ k) (bH j).w)
      _ = _ := (Category.assoc (BI j) (bQ j) _).symm)
  have sqj (j : I) : CommSq (Aapp j) (BI j) (p j) (bQ j) :=
    ⟨(hp j).lift_snd _ _ _⟩
  haveI (j : I) : HasLiftingProperty (BI j) (p j) :=
    hr j _ ((IsPullback.of_hasPullback i (cB.inj j)).mono_snd_of_mono)
  let L (j : I) := (sqj j).lift ≫ cP.inj j
  refine ⟨⟨hB.desc (Cofan.mk _ L), ?_, ?_⟩⟩
  · have hcB : IsVanKampenColimit cB :=
      hVK hB
    let hA := (pullbackCofan_isColimit hcB i).some
    apply hA.hom_ext
    rintro ⟨j⟩
    change AI j ≫ i ≫ hB.desc (Cofan.mk _ L) = AI j ≫ a
    have hh : cB.inj j ≫ hB.desc (Cofan.mk _ L) = L j :=
      hB.fac (Cofan.mk _ L) ⟨j⟩
    have hh' : AI j ≫ i = BI j ≫ cB.inj j := pullback.condition
    have hl : BI j ≫ L j = AI j ≫ a :=
      ((Category.assoc (BI j) (sqj j).lift (cP.inj j)).symm.trans
        (congrArg (fun t => t ≫ cP.inj j) ((sqj j).fac_left))).trans
          ((hp j).lift_fst _ _ _)
    exact (Category.assoc (AI j) i _).symm.trans
      ((congrArg (fun t => t ≫ hB.desc (Cofan.mk _ L)) hh').trans
        ((Category.assoc (BI j) (cB.inj j) _).trans
          ((congrArg (fun t => BI j ≫ t) hh).trans hl)))
  · apply hB.hom_ext
    rintro ⟨j⟩
    change cB.inj j ≫ hB.desc (Cofan.mk _ L) ≫ f = cB.inj j ≫ b
    have hh : cB.inj j ≫ hB.desc (Cofan.mk _ L) = L j :=
      hB.fac (Cofan.mk _ L) ⟨j⟩
    rw [← Category.assoc, hh]
    change ((sqj j).lift ≫ cP.inj j) ≫ f = cB.inj j ≫ b
    rw [Category.assoc, h, ← Category.assoc, (sqj j).fac_right, (bH j).w]

private lemma simplicialPresheaf_cofan_vanKampen {C : Type u} [SmallCategory C]
    {I : Type u} {A : I → SimplicialPresheaf C} {c : Cofan A}
    (hc : IsColimit c) : IsVanKampenColimit c := by
  apply isVanKampenColimit_of_evaluation
  intro d
  let E := (evaluation Cᵒᵖ SSet.{u}).obj d
  let e := Discrete.natIso (F := Discrete.functor (fun i => (A i).obj d))
    (G := Discrete.functor A ⋙ E) (fun _ => Iso.refl _)
  let c' := (Cocone.precompose e.hom).obj (E.mapCocone c)
  have hc' : IsColimit c' := (IsColimit.precomposeHomEquiv e _).symm
    (isColimitOfPreserves E hc)
  exact (IsVanKampenColimit.precompose_isIso_iff e.hom).mp (cofan_toTypes_vanKampen hc')

private lemma projectiveTrivial_sigma {C : Type u} [SmallCategory C]
    {I : Type u} {P Q : I → SimplicialPresheaf C} (p : ∀ j, P j ⟶ Q j)
    (hp : ∀ j, projectiveTrivialFibrations C (p j)) :
    projectiveTrivialFibrations C (Limits.Sigma.map p) := by
  intro X
  rw [← SSet.rlp_monomorphisms]
  let E := (evaluation Cᵒᵖ SSet.{u}).obj (op X)
  let cP : Cofan (fun j => E.obj (P j)) := Cofan.mk _ (fun j => E.map (Limits.Sigma.ι P j))
  let cQ : Cofan (fun j => E.obj (Q j)) := Cofan.mk _ (fun j => E.map (Limits.Sigma.ι Q j))
  let hP : IsColimit cP := (Cofan.isColimitMapCoconeEquiv E _ _)
    (isColimitOfPreserves E (coproductIsCoproduct P))
  let hQ : IsColimit cQ := (Cofan.isColimitMapCoconeEquiv E _ _)
    (isColimitOfPreserves E (coproductIsCoproduct Q))
  refine cofan_rlp_mono cP cQ hP (cofan_toTypes_vanKampen hQ)
    (fun j => E.map (p j)) (E.map (Limits.Sigma.map p)) (fun j => ?_)
    (fun hc => cofan_toTypes_vanKampen hc) (fun j => ?_)
  · change E.map (Limits.Sigma.ι P j) ≫ E.map (Limits.Sigma.map p) =
      E.map (p j) ≫ E.map (Limits.Sigma.ι Q j)
    rw [← E.map_comp, ← E.map_comp, Limits.Sigma.ι_map]
  · rw [SSet.rlp_monomorphisms]
    exact hp j X

private lemma modelWeak_sigma {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {I : Type u} {P Q : I → SimplicialPresheaf C}
    (p : ∀ j, P j ⟶ Q j) (hp : ∀ j, modelWeak M (p j)) :
    modelWeak M (Limits.Sigma.map p) := by
  letI := M
  let S := SimplicialPresheaf C
  let d (j : I) := factorizationData (trivialCofibrations S) (fibrations S) (p j)
  have htf (j : I) : trivialFibrations S (d j).p := by
    refine ⟨(d j).hp, of_precomp (weakEquivalences S) (d j).i (d j).p (d j).hi.2 ?_⟩
    rw [(d j).fac]
    exact hp j
  have htf' (j : I) : projectiveTrivialFibrations C (d j).p := by
    rw [← projectiveGenerators_rlp, projectiveGenerators_rlp_eq J M hM]
    exact htf j
  have hc : trivialCofibrations S (Limits.Sigma.map (fun j => (d j).i)) := by
    exact (trivialCofibrations S).colimitsOfShape_le _
      (colimitsOfShape_colimMap
        (Discrete.natTrans (F := Discrete.functor P)
          (G := Discrete.functor (fun j => (d j).Z)) (fun j => (d j.as).i))
        (fun j => (d j.as).hi))
  have hf := projectiveTrivial_is_modelTrivial J M hM _ (projectiveTrivial_sigma _ htf')
  have h : Limits.Sigma.map (fun j => (d j).i) ≫ Limits.Sigma.map (fun j => (d j).p) = Limits.Sigma.map p := by
    exact (Limits.Sigma.map_comp_map (fun j => (d j).i) (fun j => (d j).p)).trans
      (congrArg Limits.Sigma.map (funext (fun j => (d j).fac)))
  rw [← h]
  exact (weakEquivalences S).comp_mem _ _ hc.2 hf.2

private lemma discreteFree_local_trivial_weak {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {I : Type u} (X : I → C)
    {P : SimplicialPresheaf C} (p : P ⟶ ∐ fun j => discreteRepresentable (X j))
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p) :
    modelWeak M p := by
  letI := M
  let Q (j : I) := discreteRepresentable (X j)
  let c := Cofan.mk (∐ Q) (Limits.Sigma.ι Q)
  let T (j : I) := pullback p (Limits.Sigma.ι Q j)
  let t (j : I) : T j ⟶ Q j := pullback.snd p (Limits.Sigma.ι Q j)
  have ht (j : I) : modelWeak M (t j) :=
    representable_local_trivial_weak J M hM (X j) (t j) (fun n =>
      locallyLifts_pullback J p (Limits.Sigma.ι Q j) _ (hp n))
  let hc : IsColimit c := coproductIsCoproduct Q
  let hP := (pullbackCofan_isColimit (simplicialPresheaf_cofan_vanKampen hc) p).some
  let e := (coproductIsCoproduct T).coconePointUniqueUpToIso hP
  have he : e.hom ≫ p = Limits.Sigma.map t := by
    apply Limits.Sigma.hom_ext
    intro j
    have hh : Limits.Sigma.ι T j ≫ e.hom = pullback.fst p (Limits.Sigma.ι Q j) :=
      (coproductIsCoproduct T).fac _ ⟨j⟩
    exact (Category.assoc (Limits.Sigma.ι T j) e.hom p).symm.trans
      ((congrArg (fun k => k ≫ p) hh).trans
        ((pullback.condition (f := p) (g := Limits.Sigma.ι Q j)).trans
          (Limits.Sigma.ι_map t j).symm))
  have hwp := modelWeak_sigma J M hM t ht
  rw [← he] at hwp
  exact (MorphismProperty.cancel_left_of_respectsIso (weakEquivalences (SimplicialPresheaf C))
    e.hom p).mp hwp

private lemma mappingSpaceMap_comp {C : Type u} [SmallCategory C]
    {A B D : SimplicialPresheaf C} (f : A ⟶ B) (g : B ⟶ D) (Z : SimplicialPresheaf C) :
    mappingSpaceMap (f ≫ g) Z = mappingSpaceMap g Z ≫ mappingSpaceMap f Z := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change ((simplexTensor.map (f ≫ g)).app n.unop) ≫ x =
    ((simplexTensor.map f).app n.unop) ≫ ((simplexTensor.map g).app n.unop) ≫ x
  simp only [Functor.map_comp, NatTrans.comp_app]
  exact Category.assoc _ _ _

private lemma modelWeak_iff_cofibrant_mappingSpace {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {A B : SimplicialPresheaf C} (f : A ⟶ B)
    (hA : projectiveCofibrations C (initial.to A))
    (hB : projectiveCofibrations C (initial.to B)) :
    modelWeak M f ↔ ∀ Z, isHypercoverLocal J Z →
      IsIso (SSet.anodyneExtensions.{u}.Q.map (mappingSpaceMap f Z)) := by
  letI := M
  have hId (P : SimplicialPresheaf C) : projectiveTrivialFibrations C (𝟙 P) :=
    fun X => by
      rw [NatTrans.id_app]
      exact MorphismProperty.rlp_of_isIso _ _
  rw [hM.1]
  constructor
  · intro hf Z hZ
    exact hf Z hZ f (𝟙 A) (𝟙 B) hA hB (hId _) (hId _) ⟨by simp⟩
  · intro hf Z hZ U V g qU qV hU hV htU htV sq
    have hwU := (projectiveTrivial_is_modelTrivial J M hM qU htU).2
    have hwV := (projectiveTrivial_is_modelTrivial J M hM qV htV).2
    change modelWeak M qU at hwU
    change modelWeak M qV at hwV
    rw [hM.1] at hwU hwV
    have hQU := hwU Z hZ qU (𝟙 U) (𝟙 A) hU hA (hId _) (hId _) ⟨by simp⟩
    have hQV := hwV Z hZ qV (𝟙 V) (𝟙 B) hV hB (hId _) (hId _) ⟨by simp⟩
    let L := SSet.anodyneExtensions.{u}.Q
    have h : L.map (mappingSpaceMap qV Z) ≫ L.map (mappingSpaceMap g Z) =
        L.map (mappingSpaceMap f Z) ≫ L.map (mappingSpaceMap qU Z) := by
      rw [← L.map_comp, ← L.map_comp, ← mappingSpaceMap_comp, ← mappingSpaceMap_comp, sq.w]
    letI := hf Z hZ
    letI : IsIso (L.map (mappingSpaceMap qV Z)) := hQV
    letI : IsIso (L.map (mappingSpaceMap qU Z)) := hQU
    haveI : IsIso (L.map (mappingSpaceMap qV Z) ≫ L.map (mappingSpaceMap g Z)) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_left (L.map (mappingSpaceMap qV Z)) _

private lemma locallyLifts_finite_cotensor {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p)
    (K : SSet.{u}) [K.Finite] {A B : SSet.{u}} (i : A ⟶ B) [Mono i] [B.Finite] :
    locallyLifts J i ((homParameter.obj (op K)).map p) := by
  let adj := MonoidalClosed.internalHomAdjunction₂.adj K
  let F := (MonoidalCategory.curriedTensor SSet.{u}).obj K
  let G := MonoidalClosed.internalHom.obj (op K)
  haveI : Mono (F.map i) := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ (F.map i) ?_
    intro n
    rw [CategoryTheory.mono_iff_injective]
    intro x y h
    have hinj : Function.Injective (i.app n) :=
      (CategoryTheory.mono_iff_injective _).mp inferInstance
    change (x.1, i.app n x.2) = (y.1, i.app n y.2) at h
    have hfst : x.1 = y.1 := congrArg (fun z : K.obj n × B.obj n => z.1) h
    have hsnd : i.app n x.2 = i.app n y.2 := congrArg (fun z : K.obj n × B.obj n => z.2) h
    exact Prod.ext hfst (hinj hsnd)
  haveI : (F.obj B).Finite := by
    change (MonoidalCategory.tensorObj K B).Finite
    infer_instance
  intro X a b sq
  have hsq : a ≫ G.map (p.app (op X)) = i ≫ b := sq.w
  let a' := (adj.homEquiv A (P.obj (op X))).symm a
  let b' := (adj.homEquiv B (Q.obj (op X))).symm b
  have sq' : CommSq a' (F.map i) (p.app (op X)) b' := ⟨by
    exact (adj.homEquiv_naturality_right_symm a _).symm.trans
      ((congrArg ((adj.homEquiv A _).symm) hsq).trans
        (adj.homEquiv_naturality_left_symm i b))
    ⟩
  obtain ⟨R, hR, h⟩ := locallyLifts_finite_mono J p hp (F.map i) X a' b' sq'
  refine ⟨R, hR, fun Y f hf => ?_⟩
  obtain ⟨l, hl, hr⟩ := h f hf
  let e := adj.homEquiv B (P.obj (op Y)) l
  refine ⟨e, ?_, ?_⟩
  · change i ≫ e = a ≫ G.map (P.map f.op)
    apply (adj.homEquiv A (P.obj (op Y))).symm.injective
    exact (adj.homEquiv_naturality_left_symm i e).trans
      ((congrArg (fun k => F.map i ≫ k) ((adj.homEquiv B _).symm_apply_apply l)).trans
        (hl.trans (adj.homEquiv_naturality_right_symm a (P.map f.op)).symm))
  · change e ≫ G.map (p.app (op Y)) = b ≫ G.map (Q.map f.op)
    apply (adj.homEquiv B (Q.obj (op Y))).symm.injective
    exact (adj.homEquiv_naturality_right_symm e (p.app (op Y))).trans
      ((congrArg (fun k => k ≫ p.app (op Y)) ((adj.homEquiv B _).symm_apply_apply l)).trans
        (hr.trans (adj.homEquiv_naturality_right_symm b (Q.map f.op)).symm))

private abbrev discreteDegree {C : Type u} [SmallCategory C] (Q : SimplicialPresheaf C)
    (n : SimplexCategory) : SimplicialPresheaf C :=
  Q.flip.obj (op n) ⋙ SimplicialObject.const (Type u)

private noncomputable def evaluateDiscreteDegree {C : Type u} [SmallCategory C] (Q : SimplicialPresheaf C)
    (n : SimplexCategory) :
    (tensorParameter.obj (SSet.stdSimplex.obj n)).obj (discreteDegree Q n) ⟶ Q where
  app X :=
    { app m := ↾fun s => ((SSet.yonedaEquiv (n := n) (X := Q.obj X)).symm s.2).app m s.1
      naturality := by
        intro m l f
        apply ConcreteCategory.hom_ext
        intro s
        exact (NatTrans.naturality_apply ((SSet.yonedaEquiv (n := n) (X := Q.obj X)).symm s.2) f s.1) }
  naturality X Y f := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro s
    change ((SSet.yonedaEquiv (n := n) (X := Q.obj Y)).symm ((Q.map f).app (op n) s.2)).app m s.1 =
      (Q.map f).app m (((SSet.yonedaEquiv (n := n) (X := Q.obj X)).symm s.2).app m s.1)
    exact congrArg (fun k : SSet.stdSimplex.obj n ⟶ Q.obj Y => k.app m s.1)
      (SSet.yonedaEquiv_symm_comp (n := n) s.2 (Q.map f)).symm

private noncomputable def discreteDegreeToCotensor {C : Type u} [SmallCategory C]
    (Q : SimplicialPresheaf C) (n : SimplexCategory) :
    discreteDegree Q n ⟶ (homParameter.obj (op (SSet.stdSimplex.obj n))).obj Q :=
  ((tensorParameterAdjunction (C := C)).adj _).homEquiv _ _ (evaluateDiscreteDegree Q n)

private noncomputable def localLiftRow {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) (n : SimplexCategory) :=
  pullback.snd ((homParameter.obj (op (SSet.stdSimplex.obj n))).map p)
    (discreteDegreeToCotensor Q n)

private lemma locallyLifts_localLiftRow {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ m : ℕ, locallyLifts J (SSet.boundary.{u} m).ι p)
    (n : SimplexCategory) (m : ℕ) :
    locallyLifts J (SSet.boundary.{u} m).ι (localLiftRow p n) :=
  locallyLifts_pullback J _ _ _
    (locallyLifts_finite_cotensor J p hp (SSet.stdSimplex.obj n) _)


private lemma locallyLifts_postcomp_iso {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {P Q Q' : SimplicialPresheaf C} (p : P ⟶ Q) (e : Q ≅ Q')
    {A B : SSet.{u}} (i : A ⟶ B) (hp : locallyLifts J i p) :
    locallyLifts J i (p ≫ e.hom) := by
  intro X a b sq
  have hs : CommSq a i (p.app (op X)) (b ≫ e.inv.app (op X)) := ⟨by
    have h := congrArg (fun k => k ≫ e.inv.app (op X)) sq.w
    simpa only [NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using h⟩
  obtain ⟨R, hR, h⟩ := hp X a _ hs
  refine ⟨R, hR, fun Y g hg => ?_⟩
  obtain ⟨l, hl, hr⟩ := h g hg
  refine ⟨l, hl, ?_⟩
  change l ≫ p.app (op Y) ≫ e.hom.app (op Y) = b ≫ Q'.map g.op
  rw [← Category.assoc, hr, Category.assoc, Category.assoc, e.hom.naturality]
  simp

private lemma degreewiseFree_discreteDegree_iso {C : Type u} [SmallCategory C]
    (Q : SimplicialPresheaf C) (hQ : degreewiseFree Q) (n : SimplexCategory) :
    ∃ (I : Type u) (X : I → C),
      Nonempty (discreteDegree Q n ≅ ∐ fun j => discreteRepresentable (X j)) := by
  obtain ⟨I, X, ⟨e⟩⟩ := hQ (op n)
  let E := (whiskeringRight Cᵒᵖ (Type u) SSet.{u}).obj (SimplicialObject.const (Type u))
  exact ⟨I, X, ⟨E.mapIso e ≪≫ PreservesCoproduct.iso E (fun j => yoneda.obj (X j))⟩⟩

private lemma localLiftRow_weak {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hQ : degreewiseFree Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p)
    (n : SimplexCategory) : modelWeak M (localLiftRow p n) := by
  letI := M
  obtain ⟨I, X, ⟨e⟩⟩ := degreewiseFree_discreteDegree_iso Q hQ n
  have hw := discreteFree_local_trivial_weak J M hM X (localLiftRow p n ≫ e.hom) (fun m =>
    locallyLifts_postcomp_iso J _ e _ (locallyLifts_localLiftRow J p hp n m))
  exact (MorphismProperty.cancel_right_of_respectsIso (weakEquivalences (SimplicialPresheaf C))
    (localLiftRow p n) e.hom).mp hw

private abbrev discreteDegrees {C : Type u} [SmallCategory C] (Q : SimplicialPresheaf C) :
    SimplexCategoryᵒᵖ ⥤ SimplicialPresheaf C :=
  Q.flip ⋙ (whiskeringRight Cᵒᵖ (Type u) SSet.{u}).obj (SimplicialObject.const (Type u))

private abbrev cotensorSimplices {C : Type u} [SmallCategory C] (Q : SimplicialPresheaf C) :
    SimplexCategoryᵒᵖ ⥤ SimplicialPresheaf C :=
  SSet.stdSimplex.op ⋙ homParameter ⋙ (evaluation _ _).obj Q

private noncomputable def discreteDegreesToCotensors {C : Type u} [SmallCategory C]
    (Q : SimplicialPresheaf C) : discreteDegrees Q ⟶ cotensorSimplices Q where
  app n := discreteDegreeToCotensor Q n.unop
  naturality n l f := by
    let adj := tensorParameterAdjunction (C := C)
    let F := tensorParameter (C := C)
    let G := homParameter (C := C)
    let D := discreteDegrees Q
    let g := SSet.stdSimplex.map f.unop
    change D.map f ≫ adj.homEquiv (evaluateDiscreteDegree Q l.unop) =
      adj.homEquiv (evaluateDiscreteDegree Q n.unop) ≫ (G.map g.op).app Q
    rw [← adj.homEquiv_naturality_two, ← adj.homEquiv_naturality_one]
    apply congrArg adj.homEquiv
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro s
    change ((SSet.yonedaEquiv (n := l.unop) (X := Q.obj X)).symm
        ((Q.obj X).map f s.2)).app m s.1 =
      ((SSet.yonedaEquiv (n := n.unop) (X := Q.obj X)).symm s.2).app m (g.app m s.1)
    exact congrArg (fun k : SSet.stdSimplex.obj l.unop ⟶ Q.obj X => k.app m s.1)
      (SSet.yonedaEquiv_symm_naturality_left f.unop s.2).symm

private noncomputable def cotensorSimplicesMap {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) : cotensorSimplices P ⟶ cotensorSimplices Q :=
  whiskerLeft (SSet.stdSimplex.op ⋙ homParameter) ((evaluation _ _).map p)

private noncomputable def localLiftRows {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) :=
  pullback.snd (cotensorSimplicesMap p) (discreteDegreesToCotensors Q)

private lemma localLiftRows_app_weak {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hQ : degreewiseFree Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p)
    (n : SimplexCategoryᵒᵖ) : modelWeak M ((localLiftRows p).app n) := by
  letI := M
  let E := (evaluation SimplexCategoryᵒᵖ (SimplicialPresheaf C)).obj n
  let e := PreservesPullback.iso E (cotensorSimplicesMap p) (discreteDegreesToCotensors Q)
  have he : e.hom ≫ localLiftRow p n.unop = (localLiftRows p).app n :=
    PreservesPullback.iso_hom_snd E _ _
  rw [← he]
  exact (MorphismProperty.cancel_left_of_respectsIso (weakEquivalences (SimplicialPresheaf C))
    e.hom _).mpr (localLiftRow_weak J M hM p hQ hp n.unop)

private def simplicialDiagonal : (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} :=
  Functor.uncurry ⋙ (whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

private def presheafDiagonal {C : Type u} [SmallCategory C] :
    (SimplexCategoryᵒᵖ ⥤ SimplicialPresheaf C) ⥤ SimplicialPresheaf C :=
  flipFunctor _ _ _ ⋙ (whiskeringRight _ _ _).obj simplicialDiagonal

private def discreteDegrees_diagonalIso {C : Type u} [SmallCategory C]
    (Q : SimplicialPresheaf C) : presheafDiagonal.obj (discreteDegrees Q) ≅ Q :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun n => Iso.refl _) (by
    intro n m f
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp only [Category.comp_id, Category.id_comp]
    change (Q.obj X).map f ≫ 𝟙 _ = (Q.obj X).map f
    exact Category.comp_id _)) (by
    intro X Y f
    apply NatTrans.ext
    funext n
    change (Q.map f).app n ≫ 𝟙 _ = 𝟙 _ ≫ (Q.map f).app n
    rw [Category.comp_id, Category.id_comp])

-- The augmentation from the diagonal of the cotensor rows evaluates on
-- the simplex diagonal. The discrete rows supply a section over the target.
private abbrev Simplex (n : SimplexCategoryᵒᵖ) : SSet.{u} :=
  SSet.stdSimplex.obj n.unop

open MonoidalCategory

private abbrev rectangle {C : Type u} [SmallCategory C]
    (P : SimplicialPresheaf C) (X : Cᵒᵖ) (n m : SimplexCategoryᵒᵖ) :=
  Simplex n ⊗ Simplex m ⟶ P.obj X

private def cotensorEquiv {C : Type u} [SmallCategory C] (P : SimplicialPresheaf C)
    (X : Cᵒᵖ) (n m : SimplexCategoryᵒᵖ) :
    (((cotensorSimplices P).obj n).obj X).obj m ≃ rectangle P X n m :=
  (SSet.yonedaEquiv (n := m.unop)).symm.trans
    ((MonoidalClosed.internalHomAdjunction₂.adj (Simplex n)).homEquiv _ _).symm

private abbrev rectangleMap {n n' m m' : SimplexCategoryᵒᵖ} (a : n ⟶ n') (b : m ⟶ m') :
    Simplex n' ⊗ Simplex m' ⟶ Simplex n ⊗ Simplex m :=
  SSet.stdSimplex.map a.unop ⊗ₘ SSet.stdSimplex.map b.unop

set_option maxHeartbeats 800000 in
private lemma cotensorEquiv_inner {C : Type u} [SmallCategory C] (P : SimplicialPresheaf C)
    (X : Cᵒᵖ) (n : SimplexCategoryᵒᵖ) {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m')
    (q : (((cotensorSimplices P).obj n).obj X).obj m) :
    cotensorEquiv P X n m' ((((cotensorSimplices P).obj n).obj X).map a q) =
      rectangleMap (𝟙 n) a ≫ cotensorEquiv P X n m q := by
  change ((MonoidalClosed.internalHomAdjunction₂.adj (Simplex n)).homEquiv _ _).symm
      (SSet.yonedaEquiv.symm (_ : (((cotensorSimplices P).obj n).obj X).obj m')) = _
  have h := SSet.yonedaEquiv_symm_naturality_left a.unop
    (X := (ihom (Simplex n)).obj (P.obj X)) q
  have h' := (MonoidalClosed.internalHomAdjunction₂.adj (Simplex n)).homEquiv_naturality_left_symm
    (SSet.stdSimplex.map a.unop) (SSet.yonedaEquiv.symm q)
  have he : rectangleMap (𝟙 n) a =
      ((MonoidalCategory.curriedTensor _).obj (Simplex n)).map (SSet.stdSimplex.map a.unop) := by
    change SSet.stdSimplex.map (𝟙 n.unop) ⊗ₘ _ = _
    exact (congrArg (fun k : Simplex n ⟶ Simplex n =>
      k ⊗ₘ SSet.stdSimplex.map a.unop) (SSet.stdSimplex.map_id n.unop)).trans
        (id_tensorHom (Simplex n) (SSet.stdSimplex.map a.unop))
  rw [he]
  exact (congrArg _ h.symm).trans h' 

set_option maxHeartbeats 800000 in
private lemma cotensorEquiv_postcomp {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) (X : Cᵒᵖ) (n m : SimplexCategoryᵒᵖ)
    (q : (((cotensorSimplices P).obj n).obj X).obj m) :
    cotensorEquiv Q X n m ((((cotensorSimplicesMap p).app n).app X).app m q) =
      cotensorEquiv P X n m q ≫ p.app X := by
  change ((MonoidalClosed.internalHomAdjunction₂.adj (Simplex n)).homEquiv _ _).symm
      (SSet.yonedaEquiv.symm (((ihom (Simplex n)).map (p.app X)).app m q)) = _
  exact (congrArg _ (SSet.yonedaEquiv_symm_comp (n := m.unop) q _).symm).trans
    ((MonoidalClosed.internalHomAdjunction₂.adj (Simplex n)).homEquiv_naturality_right_symm _ _)

set_option maxHeartbeats 800000 in
private lemma cotensorEquiv_site {C : Type u} [SmallCategory C] (P : SimplicialPresheaf C)
    {X Y : Cᵒᵖ} (a : X ⟶ Y) (n m : SimplexCategoryᵒᵖ)
    (q : (((cotensorSimplices P).obj n).obj X).obj m) :
    cotensorEquiv P Y n m ((((cotensorSimplices P).obj n).map a).app m q) =
      cotensorEquiv P X n m q ≫ P.map a := by
  change ((MonoidalClosed.internalHomAdjunction₂.adj (Simplex n)).homEquiv _ _).symm
      (SSet.yonedaEquiv.symm (((ihom (Simplex n)).map (P.map a)).app m q)) = _
  exact (congrArg _ (SSet.yonedaEquiv_symm_comp (n := m.unop) q _).symm).trans
    ((MonoidalClosed.internalHomAdjunction₂.adj (Simplex n)).homEquiv_naturality_right_symm _ _)

set_option maxHeartbeats 800000 in
private lemma cotensorEquiv_outer {C : Type u} [SmallCategory C] (P : SimplicialPresheaf C)
    (X : Cᵒᵖ) {n n' : SimplexCategoryᵒᵖ} (a : n ⟶ n') (m : SimplexCategoryᵒᵖ)
    (q : (((cotensorSimplices P).obj n).obj X).obj m) :
    cotensorEquiv P X n' m ((((cotensorSimplices P).map a).app X).app m q) =
      rectangleMap a (𝟙 m) ≫ cotensorEquiv P X n m q := by
  let adj := MonoidalClosed.internalHomAdjunction₂ (C := SSet.{u})
  let f := SSet.stdSimplex.map a.unop
  let q' := cotensorEquiv P X n m q
  have he : rectangleMap a (𝟙 m) =
      ((MonoidalCategory.curriedTensor _).map f).app (Simplex m) := by
    change _ ⊗ₘ SSet.stdSimplex.map (𝟙 m.unop) = _
    exact (congrArg (fun k : Simplex m ⟶ Simplex m =>
      f ⊗ₘ k) (SSet.stdSimplex.map_id m.unop)).trans (tensorHom_id f (Simplex m))
  rw [he]
  change ((adj.adj (Simplex n')).homEquiv _ _).symm
      (SSet.yonedaEquiv.symm (((MonoidalClosed.internalHom.map f.op).app (P.obj X)).app m q)) = _
  apply ((adj.adj (Simplex n')).homEquiv (Simplex m) (P.obj X)).injective
  rw [Equiv.apply_symm_apply]
  have h := adj.homEquiv_naturality_one f q'
  change ((adj.adj (Simplex n')).homEquiv _ _)
      (((MonoidalCategory.curriedTensor _).map f).app (Simplex m) ≫ q') =
      ((adj.adj (Simplex n)).homEquiv _ _) q' ≫ _ at h
  rw [h]
  exact (SSet.yonedaEquiv_symm_comp (n := m.unop) q ((MonoidalClosed.internalHom.map f.op).app (P.obj X))).symm.trans
    (congrArg (fun k => k ≫ (MonoidalClosed.internalHom.map f.op).app (P.obj X))
      (((adj.adj (Simplex n)).homEquiv _ _).apply_symm_apply _).symm)

private def rectangleFirst (n m : SimplexCategoryᵒᵖ) :
    Simplex n ⊗ Simplex m ⟶ Simplex n where
  app k := ↾fun x => x.1
  naturality _ _ _ := rfl

private def rectangleDiagonal (n : SimplexCategoryᵒᵖ) :
    Simplex n ⟶ Simplex n ⊗ Simplex n where
  app k := ↾fun x => (x, x)
  naturality _ _ _ := rfl

private lemma rectangleDiagonal_naturality {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    SSet.stdSimplex.map f.unop ≫ rectangleDiagonal n =
      rectangleDiagonal m ≫ rectangleMap f f := by
  rfl

private lemma rectangleDiagonal_first (n : SimplexCategoryᵒᵖ) :
    rectangleDiagonal n ≫ rectangleFirst n n = 𝟙 _ := by
  rfl

set_option maxHeartbeats 800000 in
private lemma cotensorEquiv_discrete {C : Type u} [SmallCategory C]
    (Q : SimplicialPresheaf C) (X : Cᵒᵖ) (n m : SimplexCategoryᵒᵖ)
    (q : (Q.obj X).obj n) :
    cotensorEquiv Q X n m ((((discreteDegreesToCotensors Q).app n).app X).app m q) =
      rectangleFirst n m ≫ SSet.yonedaEquiv.symm q := by
  let adj := MonoidalClosed.internalHomAdjunction₂.adj (Simplex n)
  let i : Simplex m ⟶ ((discreteDegree Q n.unop).obj X) :=
    SSet.yonedaEquiv.symm q
  let d := (evaluateDiscreteDegree Q n.unop).app X
  have hd : ((discreteDegreesToCotensors Q).app n).app X = adj.homEquiv _ _ d := by
    rfl
  rw [hd]
  change (adj.homEquiv _ _).symm
    (SSet.yonedaEquiv.symm ((adj.homEquiv _ _ d).app m q)) = _
  rw [← SSet.yonedaEquiv_symm_comp (n := m.unop) q (adj.homEquiv _ _ d)]
  rw [adj.homEquiv_naturality_left_symm]
  have hd' := (adj.homEquiv ((discreteDegree Q n.unop).obj X) (Q.obj X)).symm_apply_apply d
  rw [hd']
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  change ((SSet.yonedaEquiv (n := n.unop) (X := Q.obj X)).symm (i.app k x.2)).app k x.1 =
    ((SSet.yonedaEquiv (n := n.unop) (X := Q.obj X)).symm q).app k x.1
  rfl

set_option maxHeartbeats 800000 in
private lemma cotensorEquiv_diagonal_map {C : Type u} [SmallCategory C]
    (P : SimplicialPresheaf C) (X : Cᵒᵖ) {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m)
    (q : (((cotensorSimplices P).obj n).obj X).obj n) :
    cotensorEquiv P X m m (((presheafDiagonal.obj (cotensorSimplices P)).obj X).map a q) =
      rectangleMap a a ≫ cotensorEquiv P X n n q := by
  change cotensorEquiv P X m m
    ((((cotensorSimplices P).obj m).obj X).map a
      ((((cotensorSimplices P).map a).app X).app n q)) = _
  rw [cotensorEquiv_inner, cotensorEquiv_outer, ← Category.assoc]
  congr 1


set_option maxHeartbeats 800000 in
private def cotensorDiagonalEvaluation {C : Type u} [SmallCategory C]
    (P : SimplicialPresheaf C) : presheafDiagonal.obj (cotensorSimplices P) ⟶ P where
  app X :=
    { app n := ↾fun q =>
        SSet.yonedaEquiv (rectangleDiagonal n ≫ cotensorEquiv P X n n q)
      naturality := by
        intro n m f
        apply ConcreteCategory.hom_ext
        intro q
        change SSet.yonedaEquiv (rectangleDiagonal m ≫ cotensorEquiv P X m m
          (((presheafDiagonal.obj (cotensorSimplices P)).obj X).map f q)) =
          (P.obj X).map f.unop.op (SSet.yonedaEquiv (rectangleDiagonal n ≫ cotensorEquiv P X n n q))
        apply (SSet.yonedaEquiv (n := m.unop)).symm.injective
        rw [Equiv.symm_apply_apply, (cotensorEquiv_diagonal_map P X f q), ← Category.assoc,
          ← rectangleDiagonal_naturality, Category.assoc]
        simpa only [Equiv.symm_apply_apply] using
          (SSet.yonedaEquiv_symm_naturality_left f.unop
            (SSet.yonedaEquiv (rectangleDiagonal n ≫ cotensorEquiv P X n n q))) }
  naturality X Y a := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro q
    change SSet.yonedaEquiv (rectangleDiagonal n ≫ cotensorEquiv P Y n n
      ((((cotensorSimplices P).obj n).map a).app n q)) =
      (P.map a).app n (SSet.yonedaEquiv (rectangleDiagonal n ≫ cotensorEquiv P X n n q))
    apply (SSet.yonedaEquiv (n := n.unop)).symm.injective
    rw [Equiv.symm_apply_apply, (cotensorEquiv_site P a n n q), ← Category.assoc]
    simpa only [Equiv.symm_apply_apply] using
      (SSet.yonedaEquiv_symm_comp (n := n.unop)
        (SSet.yonedaEquiv (rectangleDiagonal n ≫ cotensorEquiv P X n n q)) (P.map a))

set_option maxHeartbeats 800000 in
private lemma cotensorDiagonalEvaluation_naturality {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) :
    presheafDiagonal.map (cotensorSimplicesMap p) ≫ cotensorDiagonalEvaluation Q =
      cotensorDiagonalEvaluation P ≫ p := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro q
  change SSet.yonedaEquiv (rectangleDiagonal n ≫ cotensorEquiv Q X n n
    ((((cotensorSimplicesMap p).app n).app X).app n q)) =
    (p.app X).app n (SSet.yonedaEquiv (rectangleDiagonal n ≫ cotensorEquiv P X n n q))
  apply (SSet.yonedaEquiv (n := n.unop)).symm.injective
  rw [Equiv.symm_apply_apply, (cotensorEquiv_postcomp p X n n q), ← Category.assoc]
  simpa only [Equiv.symm_apply_apply] using
    (SSet.yonedaEquiv_symm_comp (n := n.unop)
      (SSet.yonedaEquiv (rectangleDiagonal n ≫ cotensorEquiv P X n n q)) (p.app X))

set_option maxHeartbeats 800000 in
private lemma cotensorDiagonalEvaluation_discrete {C : Type u} [SmallCategory C]
    (Q : SimplicialPresheaf C) :
    presheafDiagonal.map (discreteDegreesToCotensors Q) ≫ cotensorDiagonalEvaluation Q =
      (discreteDegrees_diagonalIso Q).hom := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro q
  change SSet.yonedaEquiv (rectangleDiagonal n ≫ cotensorEquiv Q X n n
    ((((discreteDegreesToCotensors Q).app n).app X).app n q)) = q
  rw [(cotensorEquiv_discrete Q X n n q), ← Category.assoc, rectangleDiagonal_first,
    Category.id_comp]
  exact (SSet.yonedaEquiv (n := n.unop) (X := Q.obj X)).apply_symm_apply q

private def discreteDegreesMap {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) : discreteDegrees P ⟶ discreteDegrees Q :=
  whiskerRight ((flipFunctor Cᵒᵖ SimplexCategoryᵒᵖ (Type u)).map p)
    ((whiskeringRight Cᵒᵖ (Type u) SSet.{u}).obj (SimplicialObject.const (Type u)))

set_option maxHeartbeats 800000 in
private lemma discreteDegreesToCotensors_naturality {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) :
    discreteDegreesToCotensors P ≫ cotensorSimplicesMap p =
      discreteDegreesMap p ≫ discreteDegreesToCotensors Q := by
  apply NatTrans.ext
  funext n
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro q
  apply (cotensorEquiv Q X n m).injective
  change cotensorEquiv Q X n m ((((cotensorSimplicesMap p).app n).app X).app m
      ((((discreteDegreesToCotensors P).app n).app X).app m q)) =
    cotensorEquiv Q X n m ((((discreteDegreesToCotensors Q).app n).app X).app m
      ((p.app X).app n q))
  rw [cotensorEquiv_postcomp, cotensorEquiv_discrete, cotensorEquiv_discrete, Category.assoc,
    SSet.yonedaEquiv_symm_comp (n := n.unop) q (p.app X)]

private noncomputable def localLiftRowsSection {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) :
    discreteDegrees P ⟶ pullback (cotensorSimplicesMap p) (discreteDegreesToCotensors Q) :=
  pullback.lift (discreteDegreesToCotensors P) (discreteDegreesMap p)
    (discreteDegreesToCotensors_naturality p)

set_option maxHeartbeats 800000 in
private lemma discreteDegrees_diagonalIso_naturality {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) :
    presheafDiagonal.map (discreteDegreesMap p) ≫ (discreteDegrees_diagonalIso Q).hom =
      (discreteDegrees_diagonalIso P).hom ≫ p := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext n
  change (p.app X).app n ≫ 𝟙 _ = 𝟙 _ ≫ (p.app X).app n
  rw [Category.comp_id, Category.id_comp]

set_option maxHeartbeats 800000 in
private noncomputable def localLiftRows_diagonalRetract {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) :
    RetractArrow p (presheafDiagonal.map (localLiftRows p)) := by
  let D := presheafDiagonal (C := C)
  let eP := discreteDegrees_diagonalIso P
  let eQ := discreteDegrees_diagonalIso Q
  let L := localLiftRowsSection p
  let r := pullback.fst (cotensorSimplicesMap p) (discreteDegreesToCotensors Q)
  have hL : L ≫ localLiftRows p = discreteDegreesMap p := pullback.lift_snd _ _ _
  have hL' : L ≫ r = discreteDegreesToCotensors P := pullback.lift_fst _ _ _
  have hr : r ≫ cotensorSimplicesMap p = localLiftRows p ≫ discreteDegreesToCotensors Q :=
    pullback.condition
  refine
    { i := Arrow.homMk (eP.inv ≫ D.map L) eQ.inv ?_
      r := Arrow.homMk (D.map r ≫ cotensorDiagonalEvaluation P) eQ.hom ?_
      retract := ?_ }
  · change (eP.inv ≫ D.map L) ≫ D.map (localLiftRows p) = p ≫ eQ.inv
    rw [Category.assoc, ← D.map_comp, hL, ← cancel_mono eQ.hom, Category.assoc,
      discreteDegrees_diagonalIso_naturality p]
    simp [Category.assoc, eP, eQ]
  · change (D.map r ≫ cotensorDiagonalEvaluation P) ≫ p = D.map (localLiftRows p) ≫ eQ.hom
    rw [Category.assoc, ← cotensorDiagonalEvaluation_naturality p, ← Category.assoc,
      ← D.map_comp, hr, D.map_comp, Category.assoc, cotensorDiagonalEvaluation_discrete]
  · apply Arrow.hom_ext
    · change (eP.inv ≫ D.map L) ≫ D.map r ≫ cotensorDiagonalEvaluation P = 𝟙 P
      rw [Category.assoc, ← Category.assoc (D.map L), ← D.map_comp, hL',
        cotensorDiagonalEvaluation_discrete]
      exact eP.inv_hom_id
    · exact eQ.inv_hom_id

private lemma fibration_generators_criterion {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M)
    {ι : Type u} {A B : ι → SimplicialPresheaf C} (g : ∀ j, A j ⟶ B j)
    (hg : ∀ j, modelCof M (g j) ∧ modelWeak M (g j))
    (ht : ∀ {P Q : SimplicialPresheaf C} (p : P ⟶ Q),
      (MorphismProperty.ofHoms g).rlp p → modelWeak M p → projectiveTrivialFibrations C p) :
    (MorphismProperty.ofHoms g).rlp = modelFib M := by
  letI := M
  let I := MorphismProperty.ofHoms g
  let T := trivialCofibrations (SimplicialPresheaf C)
  let F := fibrations (SimplicialPresheaf C)
  have hI : I ≤ T := by
    intro U V f hf
    cases hf with
    | mk j => exact hg j
  have hF : F ≤ I.rlp := by
    rw [← rlp_eq_of_wfs T F]
    exact antitone_rlp hI
  obtain ⟨κ, hκ, _, hA⟩ := presentable_generators_and_sieves J A
  letI := hκ
  letI : IsCardinalFiltered κ.ord.ToType κ := inferInstance
  letI : Nonempty κ.ord.ToType := IsCardinalFiltered.nonempty κ.ord.ToType κ
  letI : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
  letI : I.IsCardinalForSmallObjectArgument κ := {
    preservesColimit := by
      intro U V X Y f hf p c
      change (MorphismProperty.ofHoms g) f at hf
      rcases hf with ⟨j⟩
      letI := hA j
      letI := preservesColimitsOfShape_of_isCardinalPresentable (A j) κ κ.ord.ToType
      infer_instance }
  letI : HasFunctorialFactorization I.rlp.llp I.rlp :=
    CategoryTheory.SmallObject.hasFunctorialFactorization I κ
  have hT : T ≤ I.rlp.llp := by
    intro U V f hf
    let d := factorizationData I.rlp.llp I.rlp f
    have hi : T d.i := by
      rw [← llp_eq_of_wfs T F]
      exact antitone_llp hF _ d.hi
    have hf' : modelWeak M (d.i ≫ d.p) := d.fac.symm ▸ hf.2
    have hp : modelWeak M d.p := of_precomp (weakEquivalences (SimplicialPresheaf C))
      d.i d.p hi.2 hf'
    have hpf : F d.p := (projectiveTrivial_is_modelTrivial J M hM _ (ht _ d.hp hp)).1
    letI : HasLiftingProperty f d.p := hasLiftingProperty_of_wfs f d.p hf hpf
    exact I.rlp.llp.of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi
  apply le_antisymm _ hF
  rw [← rlp_eq_of_wfs T F, ← rlp_llp_rlp I]
  exact antitone_rlp hT

private lemma delta_one_anodyne (i : Fin 2) : SSet.anodyneExtensions.{u} (SSet.stdSimplex.δ i) := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have hi : i ≠ j := by fin_cases i <;> decide
  have hhorn : SSet.horn.{u} 1 j = SSet.stdSimplex.face {i}ᶜ := by
    rw [SSet.horn_eq_iSup]
    apply le_antisymm
    · apply iSup_le
      rintro ⟨k, hk⟩
      have : k = i := by
        have hkj : k ≠ j := by simpa using hk
        dsimp [j] at hkj
        fin_cases i <;> fin_cases k <;> first | rfl | exact False.elim (hkj rfl)
      subst k
      exact le_rfl
    · exact le_iSup_of_le ⟨i, by simpa using hi⟩ le_rfl
  have hδ := SSet.stdSimplex.range_δ.{u} i
  have h : SSet.anodyneExtensions (SSet.Subcomplex.range (SSet.stdSimplex.δ i)).ι := by
    rw [hδ, ← hhorn]
    exact SSet.anodyneExtensions.horn_ι j
  rw [← SSet.Subcomplex.toRange_ι (SSet.stdSimplex.δ i)]
  exact SSet.anodyneExtensions.comp_mem _ _
    (SSet.anodyneExtensions.of_isIso _) h

private def toZeroSimplex (X : SSet.{u}) : X ⟶ SSet.stdSimplex.obj (SimplexCategory.mk 0) where
  app n := ↾fun _ => SSet.stdSimplex.objEquiv.symm default

private noncomputable def intervalDomainIso (X : SSet.{u}) :
    X ≅ X ⊗ SSet.stdSimplex.obj (SimplexCategory.mk 0) :=
  { hom := CartesianMonoidalCategory.lift (𝟙 X) (toZeroSimplex X)
    inv := CartesianMonoidalCategory.fst X _
    hom_inv_id := rfl
    inv_hom_id := by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      change (x.1, SSet.stdSimplex.objEquiv.symm default) = x
      refine Prod.ext rfl ?_
      exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _) }

private lemma endpoint_zero_anodyne (X : SSet.{u}) : SSet.anodyneExtensions (SSet.ι₀ (X := X)) := by
  let e := intervalDomainIso X
  have h : SSet.ι₀ (X := X) = e.hom ≫ X ◁ SSet.stdSimplex.δ (1 : Fin 2) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change (x, SSet.stdSimplex.const.{u} 1 0 n) =
      (x, (SSet.stdSimplex.δ (1 : Fin 2)).app n
        (SSet.stdSimplex.objEquiv.symm default))
    rw [SSet.stdSimplex.δ_one_eq_const]
    rfl
  rw [h]
  exact SSet.anodyneExtensions.comp_mem _ _ (SSet.anodyneExtensions.of_isIso _)
    ((delta_one_anodyne (1 : Fin 2)).whiskerLeft X)

private lemma localized_interval_endpoints (X : SSet.{u}) :
    SSet.anodyneExtensions.Q.map (SSet.ι₀ (X := X)) =
      SSet.anodyneExtensions.Q.map (SSet.ι₁ (X := X)) := by
  let L := SSet.anodyneExtensions.{u}.Q
  haveI : IsIso (L.map (SSet.ι₀ (X := X))) := Localization.inverts L _ _ (endpoint_zero_anodyne X)
  let p := CartesianMonoidalCategory.fst X (SSet.stdSimplex.obj (SimplexCategory.mk 1))
  have h₀ : L.map SSet.ι₀ ≫ L.map p = 𝟙 (L.obj X) := by rw [← L.map_comp, SSet.ι₀_fst, L.map_id]
  have h₁ : L.map SSet.ι₁ ≫ L.map p = 𝟙 (L.obj X) := by rw [← L.map_comp, SSet.ι₁_fst, L.map_id]
  haveI : IsIso (L.map p) := isIso_of_hom_comp_eq_id (L.map SSet.ι₀) h₀
  exact (cancel_mono (L.map p)).mp (h₀.trans h₁.symm)


private def endpointCopies (X : SSet.{u}) : SSet.{u} where
  obj n := X.obj n × Bool
  map a := ↾fun x => ((X.map a) x.1, x.2)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    change ((X.map (𝟙 n)) x.1, x.2) = x
    exact Prod.ext (ConcreteCategory.congr_hom (X.map_id n) x.1) rfl
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro x
    simp only [Functor.map_comp]
    rfl

private def endpointCopy {X : SSet.{u}} (b : Bool) : X ⟶ endpointCopies X where
  app _ := ↾fun x => (x, b)

private def endpointInclusion (X : SSet.{u}) :
    endpointCopies X ⟶ X ⊗ SSet.stdSimplex.obj (SimplexCategory.mk 1) where
  app n := ↾fun x => (x.1, SSet.stdSimplex.const 1 (if x.2 then 1 else 0) n)
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | mk x b =>
      cases b <;> rfl

private lemma endpointInclusion_mono (X : SSet.{u}) : Mono (endpointInclusion X) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ (endpointInclusion X) ?_
  intro n
  rw [CategoryTheory.mono_iff_injective]
  rintro ⟨x, b⟩ ⟨y, c⟩ h
  change (x, SSet.stdSimplex.const 1 (if b then 1 else 0) n) =
    (y, SSet.stdSimplex.const 1 (if c then 1 else 0) n) at h
  have hxy := congrArg Prod.fst h
  have hbc := congrArg (fun z => SSet.stdSimplex.objEquiv z.2 0) h
  have hb : b = c := by
    cases b <;> cases c
    · rfl
    · change (0 : Fin 2) = 1 at hbc
      cases hbc
    · change (1 : Fin 2) = 0 at hbc
      cases hbc
    · rfl
  exact Prod.ext hxy hb

private def endpointMaps {X Y : SSet.{u}} (a b : X ⟶ Y) : endpointCopies X ⟶ Y where
  app n := ↾fun x => if x.2 then b.app n x.1 else a.app n x.1
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, r⟩
    cases r
    · exact ConcreteCategory.congr_hom (a.naturality f) x
    · exact ConcreteCategory.congr_hom (b.naturality f) x

private lemma localized_iso_of_rlp_boundaries {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SSet.modelCategoryQuillen.I.rlp f) :
    IsIso (SSet.anodyneExtensions.{u}.Q.map f) := by
  rw [← SSet.rlp_monomorphisms] at hf
  haveI : HasLiftingProperty (initial.to Y) f := hf _ inferInstance
  let sq : CommSq (initial.to X) (initial.to Y) f (𝟙 Y) := ⟨initialIsInitial.hom_ext _ _⟩
  let s := sq.lift
  have hs : s ≫ f = 𝟙 Y := sq.fac_right
  let L := SSet.anodyneExtensions.{u}.Q
  let π := CartesianMonoidalCategory.fst X (SSet.stdSimplex.obj (SimplexCategory.mk 1))
  let i := endpointInclusion X
  let a := endpointMaps (𝟙 X) (f ≫ s)
  have w : a ≫ f = i ≫ (π ≫ f) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, b⟩
    cases b
    · rfl
    · change (((f ≫ s) ≫ f).app n) x = f.app n x
      rw [Category.assoc, hs, Category.comp_id]
  haveI : HasLiftingProperty i f := hf _ (endpointInclusion_mono X)
  let hsq : CommSq a i f (π ≫ f) := ⟨w⟩
  let H := hsq.lift
  have hH : i ≫ H = a := hsq.fac_left
  have h₀ : SSet.ι₀ (X := X) ≫ H = 𝟙 X := by
    have ha : endpointCopy false ≫ a = 𝟙 X := rfl
    change (endpointCopy false ≫ i) ≫ H = 𝟙 X
    rw [Category.assoc, hH, ha]
  have h₁ : SSet.ι₁ (X := X) ≫ H = f ≫ s := by
    have ha : endpointCopy true ≫ a = f ≫ s := rfl
    change (endpointCopy true ≫ i) ≫ H = f ≫ s
    rw [Category.assoc, hH, ha]
  have he : L.map (𝟙 X) = L.map (f ≫ s) := by
    rw [← h₀, ← h₁, L.map_comp, L.map_comp, localized_interval_endpoints X]
  refine ⟨⟨L.map s, ?_, ?_⟩⟩
  · rw [← L.map_comp, ← he, L.map_id]
  · rw [← L.map_comp, hs, L.map_id]


private noncomputable abbrev constantTensorSimplex {C : Type u} [SmallCategory C]
    (A : SimplicialPresheaf C) {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m) :
    (simplexTensor.obj A).obj m.unop ⟶ (simplexTensor.obj A).obj n.unop :=
  (simplexTensor.obj A).map g.unop


private def simplexIdentity (n : SimplexCategoryᵒᵖ) :
    (SSet.stdSimplex.{u}.obj n.unop).obj n :=
  SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)

private noncomputable def mappingTensorToHom {C : Type u} [SmallCategory C]
    {K : SSet.{u}} {A Z : SimplicialPresheaf C} (f : K ⟶ mappingSpace A Z) :
    ((tensorParameter (C := C)).obj K).obj A ⟶ Z where
  app X :=
    { app n := ↾fun ka => ((f.app n ka.1).app X).app n (ka.2, simplexIdentity n)
      naturality n m g := by
        apply ConcreteCategory.hom_ext
        intro x
        change ((f.app m (K.map g x.1)).app X).app m
            ((A.obj X).map g x.2, simplexIdentity m) =
          (Z.obj X).map g (((f.app n x.1).app X).app n (x.2, simplexIdentity n))
        have hf : f.app m (K.map g x.1) =
            (constantTensorSimplex A g) ≫ f.app n x.1 :=
          ConcreteCategory.congr_hom (f.naturality g) x.1
        rw [hf]
        have h := ConcreteCategory.congr_hom
          (((f.app n x.1).app X).naturality g)
          ((x.2, simplexIdentity n) : (A.obj X).obj n × (SSet.stdSimplex.obj n.unop).obj n)
        have hi : (SSet.stdSimplex.map g.unop).app m (simplexIdentity m) =
            (SSet.stdSimplex.obj n.unop).map g (simplexIdentity n) :=
          congrArg (SSet.stdSimplex.objEquiv (m := m)).symm
            ((Category.id_comp g.unop).trans (Category.comp_id g.unop).symm)
        change ((f.app n x.1).app X).app m
          ((A.obj X).map g x.2, (SSet.stdSimplex.map g.unop).app m (simplexIdentity m)) = _
        exact (congrArg (fun t => ((f.app n x.1).app X).app m ((A.obj X).map g x.2, t)) hi).trans h }
  naturality X Y g := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((f.app n x.1).naturality g) n)
      ((x.2, simplexIdentity n) : (A.obj X).obj n × (SSet.stdSimplex.obj n.unop).obj n)

private noncomputable def mappingTensorFromHom {C : Type u} [SmallCategory C]
    {K : SSet.{u}} {A Z : SimplicialPresheaf C}
    (f : ((tensorParameter (C := C)).obj K).obj A ⟶ Z) :
    K ⟶ mappingSpace A Z where
  app n := ↾fun k =>
    { app X :=
        { app m := ↾fun a => (f.app X).app m
            (K.map (SSet.stdSimplex.objEquiv a.2).op k, a.1)
          naturality m m' g := by
            apply ConcreteCategory.hom_ext
            intro a
            let t := (SSet.stdSimplex.objEquiv a.2).op
            have h := ConcreteCategory.congr_hom ((f.app X).naturality g)
              ((K.map t k, a.1) : K.obj m × (A.obj X).obj m)
            change (f.app X).app m' (K.map g (K.map t k), (A.obj X).map g a.1) =
              (Z.obj X).map g ((f.app X).app m (K.map t k, a.1)) at h
            change (f.app X).app m' (K.map (t ≫ g) k, (A.obj X).map g a.1) =
              (Z.obj X).map g ((f.app X).app m (K.map t k, a.1))
            exact (congrArg (fun z => (f.app X).app m' (z, (A.obj X).map g a.1))
              (ConcreteCategory.congr_hom (K.map_comp t g) k)).trans h }
      naturality X Y g := by
        apply NatTrans.ext
        funext m
        apply ConcreteCategory.hom_ext
        intro a
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality g) m)
          ((K.map (SSet.stdSimplex.objEquiv a.2).op k, a.1) : K.obj m × (A.obj X).obj m) }
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro k
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    let t := (SSet.stdSimplex.objEquiv a.2).op
    change (f.app X).app d (K.map t (K.map g k), a.1) =
      (f.app X).app d (K.map (g ≫ t) k, a.1)
    exact congrArg (fun z => (f.app X).app d (z, a.1))
      (ConcreteCategory.congr_hom (K.map_comp g t) k).symm

private noncomputable def mappingTensorHomEquiv {C : Type u} [SmallCategory C]
    (K : SSet.{u}) (A Z : SimplicialPresheaf C) :
    (K ⟶ mappingSpace A Z) ≃
      (((tensorParameter (C := C)).obj K).obj A ⟶ Z) where
  toFun := mappingTensorToHom
  invFun := mappingTensorFromHom
  left_inv f := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro k
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro a
    let g : n ⟶ m := (SSet.stdSimplex.objEquiv a.2).op
    have h := ConcreteCategory.congr_hom (f.naturality g) k
    change ((f.app m (K.map g k)).app X).app m (a.1, simplexIdentity m) =
      ((f.app n k).app X).app m a
    change f.app m (K.map g k) = constantTensorSimplex A g ≫ f.app n k at h
    rw [h]
    change ((f.app n k).app X).app m
      (a.1, (SSet.stdSimplex.map g.unop).app m (simplexIdentity m)) =
      ((f.app n k).app X).app m (a.1, a.2)
    have ht : (SSet.stdSimplex.map g.unop).app m (simplexIdentity m) = a.2 :=
      (congrArg (SSet.stdSimplex.objEquiv (m := m)).symm (Category.id_comp g.unop)).trans
        (SSet.stdSimplex.objEquiv.symm_apply_apply a.2)
    exact congrArg (fun t => ((f.app n k).app X).app m (a.1, t)) ht
  right_inv f := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change (f.app X).app n
      (K.map (SSet.stdSimplex.objEquiv (simplexIdentity n)).op x.1, x.2) = _
    have h : (SSet.stdSimplex.objEquiv (simplexIdentity n)).op = 𝟙 n :=
      congrArg Quiver.Hom.op (SSet.stdSimplex.objEquiv.{u}.apply_symm_apply (𝟙 n.unop))
    rw [h]
    exact congrArg (fun y => (f.app X).app n (y, x.2))
      (ConcreteCategory.congr_hom (K.map_id n) x.1)


private lemma mappingTensorToHom_param {C : Type u} [SmallCategory C]
    {K L : SSet.{u}} (i : K ⟶ L) {A Z : SimplicialPresheaf C}
    (f : L ⟶ mappingSpace A Z) :
    mappingTensorToHom (i ≫ f) =
      ((tensorParameter (C := C)).map i).app A ≫ mappingTensorToHom f := by
  rfl

private lemma mappingTensorToHom_source {C : Type u} [SmallCategory C]
    {K : SSet.{u}} {A B Z : SimplicialPresheaf C}
    (g : A ⟶ B) (f : K ⟶ mappingSpace B Z) :
    mappingTensorToHom (f ≫ mappingSpaceMap g Z) =
      ((tensorParameter (C := C)).obj K).map g ≫ mappingTensorToHom f := by
  rfl

private lemma hasLiftingProperty_mappingSpaceMap {C : Type u} [SmallCategory C]
    {A B Z : SimplicialPresheaf C} (g : A ⟶ B)
    {K L : SSet.{u}} (i : K ⟶ L)
    (h : HasLiftingProperty (tensorPushout g i).hom (terminal.from Z)) :
    HasLiftingProperty i (mappingSpaceMap g Z) := by
  constructor
  intro a b sq
  let F := tensorParameter (C := C)
  let po := Functor.PushoutObjObj.ofHasPushout F i g
  let a' := mappingTensorToHom a
  let b' := mappingTensorToHom b
  have hw : (F.map i).app A ≫ b' = (F.obj K).map g ≫ a' := by
    rw [← mappingTensorToHom_param i b, ← mappingTensorToHom_source g a, sq.w]
  let ab := po.isPushout.desc b' a' hw
  haveI : HasLiftingProperty po.ι (terminal.from Z) := h
  let sc : CommSq ab po.ι (terminal.from Z) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let l := sc.lift
  have hl : po.ι ≫ l = ab := sc.fac_left
  refine ⟨⟨{ l := (mappingTensorHomEquiv L B Z).symm l
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · apply (mappingTensorHomEquiv K B Z).injective
    change mappingTensorToHom (i ≫ (mappingTensorHomEquiv L B Z).symm l) = a'
    rw [mappingTensorToHom_param]
    have he : mappingTensorToHom ((mappingTensorHomEquiv L B Z).symm l) = l :=
      (mappingTensorHomEquiv L B Z).apply_symm_apply l
    rw [he, ← po.inr_ι, Category.assoc, hl]
    exact po.isPushout.inr_desc _ _ _
  · apply (mappingTensorHomEquiv L A Z).injective
    change mappingTensorToHom ((mappingTensorHomEquiv L B Z).symm l ≫
      mappingSpaceMap g Z) = b'
    rw [mappingTensorToHom_source]
    have he : mappingTensorToHom ((mappingTensorHomEquiv L B Z).symm l) = l :=
      (mappingTensorHomEquiv L B Z).apply_symm_apply l
    rw [he, ← po.inl_ι, Category.assoc, hl]
    exact po.isPushout.inl_desc _ _ _

private lemma terminal_sectionwiseFibration {C : Type u} [SmallCategory C]
    (Z : SimplicialPresheaf C)
    (hZ : ∀ X : C, SSet.modelCategoryQuillen.J.rlp (terminal.from (Z.obj (op X)))) :
    ∀ X : C, SSet.modelCategoryQuillen.J.rlp ((terminal.from Z).app (op X)) := by
  intro X
  let E := (evaluation Cᵒᵖ SSet.{u}).obj (op X)
  let hT : IsTerminal (E.obj (⊤_ (SimplicialPresheaf C))) :=
    terminalIsTerminal.isTerminalObj E _
  let e := terminalIsTerminal.uniqueUpToIso hT
  have he : (terminal.from Z).app (op X) = terminal.from (Z.obj (op X)) ≫ e.hom :=
    hT.hom_ext _ _
  exact he ▸ (MorphismProperty.cancel_right_of_respectsIso
    (SSet.modelCategoryQuillen.J.rlp) (terminal.from (Z.obj (op X))) e.hom).mpr (hZ X)

private lemma mappingSpaceMap_sectionwiseKan {C : Type u} [SmallCategory C]
    {A B : SimplicialPresheaf C} (g : A ⟶ B) (hg : projectiveCofibrations C g)
    (Z : SimplicialPresheaf C) (hZ : ∀ X : C,
      SSet.modelCategoryQuillen.J.rlp (terminal.from (Z.obj (op X)))) :
    SSet.modelCategoryQuillen.J.rlp (mappingSpaceMap g Z) := by
  intro K L i hi
  apply hasLiftingProperty_mappingSpaceMap
  exact tensorPushout_lifts_sectionwiseFibration g hg _ (terminal_sectionwiseFibration Z hZ) _
    (MorphismProperty.le_llp_rlp SSet.modelCategoryQuillen.J i hi)

open scoped SSet.modelCategoryQuillen
private abbrev interval : SSet.{u} := SSet.stdSimplex.obj (SimplexCategory.mk 1)

private def cylinderRelation {X Z : SSet.{u}} (f g : X ⟶ Z) : Prop :=
  ∃ h : X ⊗ interval ⟶ Z, SSet.ι₀ ≫ h = f ∧ SSet.ι₁ ≫ h = g

private lemma cylinderRelation_precomp {X Y Z : SSet.{u}} (i : X ⟶ Y) {f g : Y ⟶ Z}
    (h : cylinderRelation f g) : cylinderRelation (i ≫ f) (i ≫ g) := by
  obtain ⟨H, h₀, h₁⟩ := h
  refine ⟨i ▷ interval ≫ H, ?_, ?_⟩
  · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, h₀]
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, h₁]

private lemma cylinderRelation_postcomp {X Y Z : SSet.{u}} (i : Y ⟶ Z) {f g : X ⟶ Y}
    (h : cylinderRelation f g) : cylinderRelation (f ≫ i) (g ≫ i) := by
  obtain ⟨H, h₀, h₁⟩ := h
  exact ⟨H ≫ i, by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁]⟩

private def endpointShape : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

private def endpointShapeι : endpointShape.{u} ⟶ interval where
  app n := ↾fun b => SSet.stdSimplex.const 1 (if b.down then 1 else 0) n
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro b
    rcases b with ⟨b⟩
    cases b <;> rfl

private lemma endpointShapeι_mono : Mono endpointShapeι.{u} := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
  intro n
  rw [CategoryTheory.mono_iff_injective]
  rintro ⟨b⟩ ⟨c⟩ h
  have h' := congrArg (fun z => SSet.stdSimplex.objEquiv z 0) h
  cases b <;> cases c
  · rfl
  · change (0 : Fin 2) = 1 at h'
    cases h'
  · change (1 : Fin 2) = 0 at h'
    cases h'
  · rfl

private lemma cylinderRelation_extend {X Y Z : SSet.{u}} (j : X ⟶ Y)
    (hj : SSet.anodyneExtensions j) [SSet.KanComplex Z] {a b : Y ⟶ Z}
    (h : cylinderRelation (j ≫ a) (j ≫ b)) : cylinderRelation a b := by
  obtain ⟨H, h₀, h₁⟩ := h
  let e := endpointShapeι.{u}
  letI : Mono e := endpointShapeι_mono
  let po := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor _) j e
  let ab : Y ⊗ endpointShape ⟶ Z :=
    { app := fun n => ↾fun (x : Y.obj n × ULift.{u} Bool) =>
        if x.2.down then b.app n x.1 else a.app n x.1
      naturality := by
        intro n m f
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨c⟩⟩
        cases c
        · exact ConcreteCategory.congr_hom (a.naturality f) x
        · exact ConcreteCategory.congr_hom (b.naturality f) x }
  have hw : (X ◁ e) ≫ H = (j ▷ endpointShape) ≫ ab := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨c⟩⟩
    cases c
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x
  let d := po.isPushout.desc ab H hw.symm
  haveI : HasLiftingProperty po.ι (terminal.from Z) :=
    (SSet.anodyneExtensions_pushoutObjObjι' po hj) _
      ((SSet.modelCategoryQuillen.fibration_iff _).mp inferInstance)
  let sq : CommSq d po.ι (terminal.from Z) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have hd : (Y ◁ e) ≫ sq.lift = ab := by
    change ((MonoidalCategory.curriedTensor SSet.{u}).obj Y).map e ≫ sq.lift = ab
    rw [← po.inl_ι, Category.assoc, sq.fac_left]
    exact po.isPushout.inl_desc _ _ _
  refine ⟨sq.lift, ?_, ?_⟩
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun k : Y ⊗ endpointShape ⟶ Z =>
      k.app n ((x, ULift.up false) : Y.obj n × ULift.{u} Bool)) hd
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun k : Y ⊗ endpointShape ⟶ Z =>
      k.app n ((x, ULift.up true) : Y.obj n × ULift.{u} Bool)) hd

private def cylinderClasses (Z : SSet.{u}) : SSet.{u}ᵒᵖ ⥤ Type u where
  obj X := Quot (cylinderRelation (X := X.unop) (Z := Z))
  map i := ↾Quot.map (fun f => i.unop ≫ f) (fun _ _ h => cylinderRelation_precomp i.unop h)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨f, rfl⟩ := Quot.exists_rep x
    exact congrArg (Quot.mk _) (Category.id_comp f)
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨f, rfl⟩ := Quot.exists_rep x
    exact congrArg (Quot.mk _) (Category.assoc j.unop i.unop f)

private lemma anodyne_cylinderClasses_inverts (Z : SSet.{u}) [SSet.KanComplex Z] :
    SSet.anodyneExtensions.{u}.op.IsInvertedBy (cylinderClasses Z) := by
  intro X Y i hi
  let j := i.unop
  have hj : SSet.anodyneExtensions j := hi
  let p := terminal.from Z
  have hp : SSet.modelCategoryQuillen.J.rlp p :=
    (SSet.modelCategoryQuillen.fibration_iff p).mp inferInstance
  haveI : HasLiftingProperty j p := hj p hp
  let sq (a : Y.unop ⟶ Z) : CommSq a j p (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let s (a : Y.unop ⟶ Z) : X.unop ⟶ Z := (sq a).lift
  have hs (a : Y.unop ⟶ Z) : j ≫ s a = a := (sq a).fac_left
  let r (x : (cylinderClasses Z).obj Y) : (cylinderClasses Z).obj X :=
    Quot.map s (fun a b hab => cylinderRelation_extend j hj (by rwa [hs, hs])) x
  rw [isIso_iff_bijective]
  refine ⟨(show Function.LeftInverse r ((cylinderClasses Z).map i) from ?_).injective, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    change Quot.mk _ (s (j ≫ a)) = Quot.mk _ a
    apply Quot.sound
    apply cylinderRelation_extend j hj
    rw [hs]
    exact ⟨CartesianMonoidalCategory.fst _ _ ≫ (j ≫ a),
      by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp],
      by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp]⟩
  · intro x
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    exact ⟨Quot.mk _ (s a), congrArg (Quot.mk _) (hs a)⟩

private lemma bijective_cylinderClasses_of_localized_iso {X Y Z : SSet.{u}}
    [SSet.KanComplex Z] (f : X ⟶ Y) (hf : IsIso (SSet.anodyneExtensions.Q.map f)) :
    Function.Bijective ((cylinderClasses Z).map f.op) := by
  let L := SSet.anodyneExtensions.{u}.Q.op
  let W := SSet.anodyneExtensions.{u}.op
  let F := cylinderClasses Z
  let G := Localization.lift F (anodyne_cylinderClasses_inverts Z) L
  let e : L ⋙ G ≅ F := Localization.fac F (anodyne_cylinderClasses_inverts Z) L
  letI := hf
  haveI : IsIso (L.map f.op) := inferInstanceAs (IsIso (SSet.anodyneExtensions.Q.map f).op)
  have h := e.hom.naturality f.op
  change G.map (L.map f.op) ≫ e.hom.app _ = e.hom.app _ ≫ F.map f.op at h
  haveI : IsIso (e.hom.app (op Y) ≫ F.map f.op) := by rw [← h]; infer_instance
  haveI : IsIso (F.map f.op) := IsIso.of_isIso_comp_left (e.hom.app (op Y)) _
  rw [← isIso_iff_bijective]
  infer_instance

private lemma cylinderClass_inverse {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) (hf : IsIso (SSet.anodyneExtensions.Q.map f)) :
    ∃ g : Y ⟶ X,
      Quot.mk (cylinderRelation (Z := X)) (f ≫ g) = Quot.mk _ (𝟙 X) ∧
      Quot.mk (cylinderRelation (Z := Y)) (g ≫ f) = Quot.mk _ (𝟙 Y) := by
  obtain ⟨x, hx⟩ := (bijective_cylinderClasses_of_localized_iso (Z := X) f hf).2 (Quot.mk _ (𝟙 X))
  obtain ⟨g, rfl⟩ := Quot.exists_rep x
  change Quot.mk _ (f ≫ g) = Quot.mk _ (𝟙 X) at hx
  refine ⟨g, hx, ?_⟩
  apply (bijective_cylinderClasses_of_localized_iso (Z := Y) f hf).1
  let h := Quot.map (fun a : X ⟶ X => a ≫ f)
    (fun _ _ h => cylinderRelation_postcomp f h)
  change Quot.mk _ (f ≫ g ≫ f) = Quot.mk _ (f ≫ 𝟙 Y)
  rw [← Category.assoc, Category.comp_id, ← Category.id_comp f]
  exact congrArg h hx

private lemma cylinderRelation_ihom (K : SSet.{u}) {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : cylinderRelation f g) :
    cylinderRelation ((ihom K).map f) ((ihom K).map g) := by
  obtain ⟨H, h₀, h₁⟩ := h
  let V := (ihom K).obj X
  let E := (ihom.ev K).app X
  let HH : K ⊗ (V ⊗ interval) ⟶ Y :=
    (α_ K V interval).inv ≫ E ▷ interval ≫ H
  have hh₀ : K ◁ SSet.ι₀ ≫ HH = E ≫ SSet.ι₀ ≫ H := by rfl
  have hh₁ : K ◁ SSet.ι₁ ≫ HH = E ≫ SSet.ι₁ ≫ H := by rfl
  refine ⟨MonoidalClosed.curry HH, ?_, ?_⟩
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_ihom_map, hh₀, h₀]
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_ihom_map, hh₁, h₁]

private lemma localized_iso_ihom (K : SSet.{u}) {X Y : SSet.{u}}
    [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y)
    (hf : IsIso (SSet.anodyneExtensions.Q.map f)) :
    IsIso (SSet.anodyneExtensions.Q.map ((ihom K).map f)) := by
  obtain ⟨g, hg₀, hg₁⟩ := cylinderClass_inverse f hf
  let L := SSet.anodyneExtensions.{u}.Q
  let F := ihom K ⋙ L
  let ev (U V : SSet.{u}) :
      Quot (cylinderRelation (X := U) (Z := V)) → (F.obj U ⟶ F.obj V) :=
    Quot.lift (fun a => F.map a) (fun a b h => by
      obtain ⟨H, h₀, h₁⟩ := cylinderRelation_ihom K h
      change L.map ((ihom K).map a) = L.map ((ihom K).map b)
      rw [← h₀, ← h₁, L.map_comp, L.map_comp, localized_interval_endpoints])
  have h₀ : F.map (f ≫ g) = F.map (𝟙 X) := congrArg (ev X X) hg₀
  have h₁ : F.map (g ≫ f) = F.map (𝟙 Y) := congrArg (ev Y Y) hg₁
  change IsIso (F.map f)
  exact ⟨⟨F.map g, by rw [← F.map_comp, h₀, F.map_id],
    by rw [← F.map_comp, h₁, F.map_id]⟩⟩

private noncomputable def mappingSpaceInitialIsTerminal {C : Type u} [SmallCategory C]
    (Z : SimplicialPresheaf C) : IsTerminal (mappingSpace (⊥_ (SimplicialPresheaf C)) Z) := by
  let G (K : SSet.{u}) := (tensorParameter (C := C)).obj K
  letI (K : SSet.{u}) : (G K).IsLeftAdjoint := ⟨_, ⟨tensorParameterAdjunction.adj K⟩⟩
  let h (K : SSet.{u}) := initialIsInitial.isInitialObj (G K) (⊥_ (SimplicialPresheaf C))
  refine IsTerminal.ofUniqueHom (fun K => (mappingTensorHomEquiv K _ Z).symm ((h K).to Z)) ?_
  intro K f
  apply (mappingTensorHomEquiv K _ Z).injective
  exact (h K).hom_ext _ _

private lemma mappingSpace_kan {C : Type u} [SmallCategory C] (A Z : SimplicialPresheaf C)
    (hA : projectiveCofibrations C (initial.to A))
    (hZ : ∀ X : C, SSet.modelCategoryQuillen.J.rlp (terminal.from (Z.obj (op X)))) :
    SSet.KanComplex (mappingSpace A Z) := by
  change Fibration (terminal.from (mappingSpace A Z))
  rw [SSet.modelCategoryQuillen.fibration_iff]
  let h := mappingSpaceInitialIsTerminal Z
  let e := h.uniqueUpToIso terminalIsTerminal
  have he : terminal.from (mappingSpace A Z) =
      mappingSpaceMap (initial.to A) Z ≫ e.hom := terminal.hom_ext _ _
  rw [he]
  exact (SSet.modelCategoryQuillen.J.rlp).comp_mem _ _
    (mappingSpaceMap_sectionwiseKan _ hA Z hZ) ((SSet.modelCategoryQuillen.J.rlp).of_isIso _)

private noncomputable def tensorReorder {C : Type u} [SmallCategory C]
    (K L : SSet.{u}) (A : SimplicialPresheaf C) :
    ((tensorParameter (C := C)).obj (K ⊗ L)).obj A ≅
      ((tensorParameter (C := C)).obj L).obj (((tensorParameter (C := C)).obj K).obj A) :=
  NatIso.ofComponents (fun X => (α_ K L (A.obj X)) ≪≫
    (β_ K (L ⊗ A.obj X)) ≪≫ (α_ L (A.obj X) K) ≪≫
    whiskerLeftIso L (β_ (A.obj X) K)) (by intros; rfl)

private noncomputable def mappingTensorIhomEquiv {C : Type u} [SmallCategory C]
    (K L : SSet.{u}) (A Z : SimplicialPresheaf C) :
    (L ⟶ mappingSpace (((tensorParameter (C := C)).obj K).obj A) Z) ≃
      (L ⟶ (ihom K).obj (mappingSpace A Z)) :=
  (mappingTensorHomEquiv L _ Z).trans
    (((tensorReorder K L A).symm.homCongr (Iso.refl Z)).trans
      ((mappingTensorHomEquiv (K ⊗ L) A Z).symm.trans
        ((ihom.adjunction K).homEquiv L (mappingSpace A Z))))

private lemma mappingTensorIhomEquiv_param {C : Type u} [SmallCategory C]
    (K : SSet.{u}) {L L' : SSet.{u}} (i : L ⟶ L') (A Z : SimplicialPresheaf C)
    (h : L' ⟶ mappingSpace (((tensorParameter (C := C)).obj K).obj A) Z) :
    mappingTensorIhomEquiv K L A Z (i ≫ h) = i ≫ mappingTensorIhomEquiv K L' A Z h := by
  let F := tensorParameter (C := C)
  change MonoidalClosed.curry ((mappingTensorHomEquiv (K ⊗ L) A Z).symm
    ((tensorReorder K L A).hom ≫ mappingTensorToHom (i ≫ h) ≫ 𝟙 Z)) =
    i ≫ MonoidalClosed.curry ((mappingTensorHomEquiv (K ⊗ L') A Z).symm
      ((tensorReorder K L' A).hom ≫ mappingTensorToHom h ≫ 𝟙 Z))
  rw [← MonoidalClosed.curry_natural_left]
  congr 1
  apply (mappingTensorHomEquiv (K ⊗ L) A Z).injective
  rw [Equiv.apply_symm_apply]
  change _ = mappingTensorToHom (_ ≫ _)
  rw [mappingTensorToHom_param]
  have he : mappingTensorToHom ((mappingTensorHomEquiv (K ⊗ L') A Z).symm
      ((tensorReorder K L' A).hom ≫ mappingTensorToHom h ≫ 𝟙 Z)) =
      (tensorReorder K L' A).hom ≫ mappingTensorToHom h ≫ 𝟙 Z :=
    (mappingTensorHomEquiv (K ⊗ L') A Z).apply_symm_apply _
  rw [mappingTensorToHom_param, he]
  simp only [Category.comp_id, ← Category.assoc]
  rfl

private lemma mappingTensorIhomEquiv_source {C : Type u} [SmallCategory C]
    (K L : SSet.{u}) {A B Z : SimplicialPresheaf C} (f : A ⟶ B)
    (h : L ⟶ mappingSpace (((tensorParameter (C := C)).obj K).obj B) Z) :
    mappingTensorIhomEquiv K L A Z
        (h ≫ mappingSpaceMap (((tensorParameter (C := C)).obj K).map f) Z) =
      mappingTensorIhomEquiv K L B Z h ≫ (ihom K).map (mappingSpaceMap f Z) := by
  let F := tensorParameter (C := C)
  change MonoidalClosed.curry ((mappingTensorHomEquiv (K ⊗ L) A Z).symm
    ((tensorReorder K L A).hom ≫ mappingTensorToHom
      (h ≫ mappingSpaceMap ((F.obj K).map f) Z) ≫ 𝟙 Z)) =
    MonoidalClosed.curry ((mappingTensorHomEquiv (K ⊗ L) B Z).symm
      ((tensorReorder K L B).hom ≫ mappingTensorToHom h ≫ 𝟙 Z)) ≫
        (ihom K).map (mappingSpaceMap f Z)
  rw [← MonoidalClosed.curry_natural_right]
  congr 1

private noncomputable def mappingTensorIhomIso {C : Type u} [SmallCategory C]
    (K : SSet.{u}) (A Z : SimplicialPresheaf C) :
    mappingSpace (((tensorParameter (C := C)).obj K).obj A) Z ≅
      (ihom K).obj (mappingSpace A Z) :=
  Yoneda.ext _ _ (fun {L} => mappingTensorIhomEquiv K L A Z)
    (fun {L} => (mappingTensorIhomEquiv K L A Z).symm)
    (fun f => Equiv.symm_apply_apply _ f)
    (fun f => Equiv.apply_symm_apply _ f)
    (fun i h => mappingTensorIhomEquiv_param K i A Z h)

private lemma mappingTensorIhomIso_naturality {C : Type u} [SmallCategory C]
    (K : SSet.{u}) {A B : SimplicialPresheaf C} (f : A ⟶ B) (Z : SimplicialPresheaf C) :
    mappingSpaceMap (((tensorParameter (C := C)).obj K).map f) Z ≫
      (mappingTensorIhomIso K A Z).hom =
      (mappingTensorIhomIso K B Z).hom ≫ (ihom K).map (mappingSpaceMap f Z) := by
  let T := mappingSpace (((tensorParameter (C := C)).obj K).obj B) Z
  have h (X : SimplicialPresheaf C) {L : SSet.{u}}
      (r : L ⟶ mappingSpace (((tensorParameter (C := C)).obj K).obj X) Z) :
      r ≫ (mappingTensorIhomIso K X Z).hom = mappingTensorIhomEquiv K L X Z r := by
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (Yoneda.fullyFaithful.map_preimage _) (op L)) r
  rw [h, ← Category.id_comp (mappingTensorIhomIso K B Z).hom, h]
  simpa only [Category.id_comp] using mappingTensorIhomEquiv_source K T f (𝟙 T)

private lemma tensor_projectiveCofibration {C : Type u} [SmallCategory C] (K : SSet.{u})
    {A B : SimplicialPresheaf C} (f : A ⟶ B) (hf : projectiveCofibrations C f) :
    projectiveCofibrations C (((tensorParameter (C := C)).obj K).map f) := by
  let F := tensorParameter (C := C)
  let j : ⊥_ SSet.{u} ⟶ K := initial.to K
  letI : Mono j := inferInstanceAs (Mono (initial.to K))
  let po := Functor.PushoutObjObj.ofHasPushout F j f
  have h (U : SimplicialPresheaf C) : IsInitial ((F.obj (⊥_ SSet.{u})).obj U) := by
    apply Functor.isInitial
    intro X
    let T := (MonoidalCategory.curriedTensor SSet.{u}).obj (U.obj X)
    change IsInitial ((⊥_ SSet.{u}) ⊗ U.obj X)
    letI : T.IsLeftAdjoint := ⟨_, ⟨ihom.adjunction (U.obj X)⟩⟩
    exact (initialIsInitial.isInitialObj T (⊥_ SSet.{u})).ofIso (β_ (U.obj X) (⊥_ SSet.{u}))
  letI : IsIso ((F.obj (⊥_ SSet.{u})).map f) := isIso_of_isInitial (h A) (h B) _
  letI : IsIso po.inl := po.isPushout.isIso_inl_of_isIso
  have hc : projectiveCofibrations C po.ι := tensorPushout_projectiveCofibration f hf j
  rw [← po.inl_ι]
  exact (projectiveCofibrations C).comp_mem _ _ ((projectiveCofibrations C).of_isIso _) hc

private lemma tensor_projectiveCofibrant {C : Type u} [SmallCategory C] (K : SSet.{u})
    {A : SimplicialPresheaf C} (hA : projectiveCofibrations C (initial.to A)) :
    projectiveCofibrations C (initial.to (((tensorParameter (C := C)).obj K).obj A)) := by
  let F := (tensorParameter (C := C)).obj K
  letI : F.IsLeftAdjoint := ⟨_, ⟨tensorParameterAdjunction.adj K⟩⟩
  let h := initialIsInitial.isInitialObj F (⊥_ (SimplicialPresheaf C))
  let e := initialIsInitial.uniqueUpToIso h
  have he : initial.to (F.obj A) = e.hom ≫ F.map (initial.to A) := initial.hom_ext _ _
  rw [he]
  exact (projectiveCofibrations C).comp_mem _ _ ((projectiveCofibrations C).of_isIso _)
    (tensor_projectiveCofibration K _ hA)

private lemma tensor_projectiveTrivialFibration {C : Type u} [SmallCategory C] (K : SSet.{u})
    {A B : SimplicialPresheaf C} (p : A ⟶ B) (hp : projectiveTrivialFibrations C p) :
    projectiveTrivialFibrations C (((tensorParameter (C := C)).obj K).map p) := by
  intro X
  change SSet.modelCategoryQuillen.I.rlp (K ◁ p.app (op X))
  let pX := p.app (op X)
  let fstA := CartesianMonoidalCategory.fst K (A.obj (op X))
  let fstB := CartesianMonoidalCategory.fst K (B.obj (op X))
  let sndA := CartesianMonoidalCategory.snd K (A.obj (op X))
  let sndB := CartesianMonoidalCategory.snd K (B.obj (op X))
  intro U V i hi
  haveI := hp X i hi
  constructor
  intro a b sq
  have hp₁ : K ◁ pX ≫ fstB = fstA := CartesianMonoidalCategory.whiskerLeft_fst _ _
  have hp₂ : K ◁ pX ≫ sndB = sndA ≫ pX := CartesianMonoidalCategory.whiskerLeft_snd _ _
  let sc : CommSq (a ≫ sndA) i pX (b ≫ sndB) := ⟨by
    rw [Category.assoc, ← hp₂, ← Category.assoc, sq.w, Category.assoc]⟩
  let l := CartesianMonoidalCategory.lift (b ≫ fstB) sc.lift
  have hl₁ : l ≫ fstA = b ≫ fstB := CartesianMonoidalCategory.lift_fst _ _
  have hl₂ : l ≫ sndA = sc.lift := CartesianMonoidalCategory.lift_snd _ _
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hl₁, ← Category.assoc, ← sq.w, Category.assoc, hp₁]
    · rw [Category.assoc, hl₂, sc.fac_left]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hp₁, hl₁]
    · rw [Category.assoc, hp₂, ← Category.assoc, hl₂, sc.fac_right]

private lemma tensor_weak_of_cofibrant {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) (K : SSet.{u}) {A B : SimplicialPresheaf C}
    (f : A ⟶ B) (hA : projectiveCofibrations C (initial.to A))
    (hB : projectiveCofibrations C (initial.to B)) (hf : modelWeak M f) :
    modelWeak M (((tensorParameter (C := C)).obj K).map f) := by
  apply (modelWeak_iff_cofibrant_mappingSpace J M hM _
    (tensor_projectiveCofibrant K hA) (tensor_projectiveCofibrant K hB)).mpr
  intro Z hZ
  letI := mappingSpace_kan A Z hA hZ.1
  letI := mappingSpace_kan B Z hB hZ.1
  let L := SSet.anodyneExtensions.{u}.Q
  let eA := mappingTensorIhomIso K A Z
  let eB := mappingTensorIhomIso K B Z
  let a := mappingSpaceMap (((tensorParameter (C := C)).obj K).map f) Z
  let b := (ihom K).map (mappingSpaceMap f Z)
  haveI : IsIso (L.map b) := localized_iso_ihom K _
    ((modelWeak_iff_cofibrant_mappingSpace J M hM f hA hB).mp hf Z hZ)
  have he : L.map a ≫ L.map eA.hom = L.map eB.hom ≫ L.map b := by
    rw [← L.map_comp, ← L.map_comp]
    exact congrArg L.map (mappingTensorIhomIso_naturality K f Z)
  haveI : IsIso (L.map a ≫ L.map eA.hom) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_right _ (L.map eA.hom)

private lemma tensor_weak {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) (K : SSet.{u}) {A B : SimplicialPresheaf C}
    (f : A ⟶ B) (hf : modelWeak M f) :
    modelWeak M (((tensorParameter (C := C)).obj K).map f) := by
  letI := M
  let S := SimplicialPresheaf C
  let F := (tensorParameter (C := C)).obj K
  let d := factorizationData (cofibrations S) (trivialFibrations S) (initial.to A)
  let e := factorizationData (cofibrations S) (trivialFibrations S) (d.p ≫ f)
  have hd : projectiveCofibrations C (initial.to d.Z) := by
    rw [← hM.2, ← initialIsInitial.hom_ext d.i (initial.to d.Z)]
    exact d.hi
  have he : projectiveCofibrations C (initial.to e.Z) := by
    rw [← hM.2, ← initialIsInitial.hom_ext (d.i ≫ e.i) (initial.to e.Z)]
    exact (cofibrations S).comp_mem _ _ d.hi e.hi
  have hew : modelWeak M e.i := by
    apply of_postcomp (weakEquivalences S) e.i e.p e.hp.2
    rw [e.fac]
    exact (weakEquivalences S).comp_mem _ _ d.hp.2 hf
  have ht {V W : S} (p : V ⟶ W) (hp : trivialFibrations S p) :
      modelWeak M (F.map p) := by
    have hp' : projectiveTrivialFibrations C p := by
      rw [← projectiveGenerators_rlp, projectiveGenerators_rlp_eq J M hM]
      exact hp
    exact (projectiveTrivial_is_modelTrivial J M hM _ (tensor_projectiveTrivialFibration K p hp')).2
  change modelWeak M (F.map f)
  apply of_precomp (weakEquivalences S) (F.map d.p) (F.map f) (ht d.p d.hp)
  rw [← F.map_comp, ← e.fac, F.map_comp]
  exact (weakEquivalences S).comp_mem _ _ (tensor_weak_of_cofibrant J M hM K e.i hd he hew)
    (ht e.p e.hp)

private lemma tensorPushout_trivialCofibration {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {A B : SimplicialPresheaf C} (g : A ⟶ B)
    (hg : @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences _ _ g)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences
      _ _ (tensorPushout g i).hom := by
  letI := M
  let S := SimplicialPresheaf C
  let F := tensorParameter (C := C)
  let po := Functor.PushoutObjObj.ofHasPushout F i g
  have hgC : projectiveCofibrations C g := hM.2 ▸ hg.1
  refine ⟨?_, ?_⟩
  · change modelCof M _
    rw [hM.2]
    exact tensorPushout_projectiveCofibration g hgC i
  have hKA : trivialCofibrations S ((F.obj K).map g) := by
    refine ⟨?_, tensor_weak J M hM K g hg.2⟩
    change modelCof M _
    rw [hM.2]
    exact tensor_projectiveCofibration K g hgC
  have hpo : trivialCofibrations S po.inl := (trivialCofibrations S).of_isPushout po.isPushout hKA
  apply of_precomp (weakEquivalences S) po.inl po.ι hpo.2
  rw [po.inl_ι]
  exact tensor_weak J M hM L g hg.2

private lemma cotensorGap_sectionwiseFibration {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ X : C, SSet.modelCategoryQuillen.J.rlp (p.app (op X)))
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    ∀ X : C, SSet.modelCategoryQuillen.J.rlp ((cotensorGap p i).app (op X)) := by
  intro X
  let f := p.app (op X)
  let g := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i f
  change SSet.modelCategoryQuillen.J.rlp g.π
  letI : Fibration f :=
    (SSet.modelCategoryQuillen.fibration_iff f).mpr (hp X)
  exact (SSet.modelCategoryQuillen.fibration_iff g.π).mp (SSet.fibration_pullbackObjObjπ g)

private lemma mappingSpaceMap_rlp_boundaries {C : Type u} [SmallCategory C]
    {A B : SimplicialPresheaf C} (g : A ⟶ B)
    (hg : ∀ ⦃P Q : SimplicialPresheaf C⦄ (p : P ⟶ Q),
      (∀ X : C, SSet.modelCategoryQuillen.J.rlp (p.app (op X))) →
      HasLiftingProperty g p)
    (Z : SimplicialPresheaf C) (hZ : ∀ X : C,
      SSet.modelCategoryQuillen.J.rlp (terminal.from (Z.obj (op X)))) :
    SSet.modelCategoryQuillen.I.rlp (mappingSpaceMap g Z) := by
  rintro K L i ⟨n⟩
  apply hasLiftingProperty_mappingSpaceMap
  apply (tensorPushout_hasLiftingProperty_iff g (terminal.from Z) _).mpr
  apply hg
  exact cotensorGap_sectionwiseFibration _ (terminal_sectionwiseFibration Z hZ)
    (SSet.boundary.{u} n).ι

private lemma evaluationLeftAdjoint_projectiveCofibrant {C : Type u} [SmallCategory C]
    (X : C) (K : SSet.{u}) :
    projectiveCofibrations C (initial.to ((evaluationLeftAdjoint SSet.{u} (op X)).obj K)) := by
  intro P Q p hp
  let F := evaluationLeftAdjoint SSet.{u} (op X)
  letI : F.IsLeftAdjoint := ⟨_, ⟨evaluationAdjunctionRight SSet.{u} (op X)⟩⟩
  let hI : IsInitial (F.obj (⊥_ SSet.{u})) := initialIsInitial.isInitialObj F _
  let e := initialIsInitial.uniqueUpToIso hI
  have he : initial.to (F.obj K) = e.hom ≫ F.map (initial.to K) :=
    initialIsInitial.hom_ext _ _
  rw [he]
  have h := hp X
  rw [← SSet.rlp_monomorphisms] at h
  haveI : HasLiftingProperty (F.map (initial.to K)) p :=
    ((evaluationAdjunctionRight SSet.{u} (op X)).hasLiftingProperty_iff _ p).mpr
      (h _ inferInstance)
  infer_instance


private lemma modelWeak_evaluationHorn {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) (X : C) (n : ℕ) (i : Fin (n + 2)) :
    modelWeak M ((evaluationLeftAdjoint SSet.{u} (op X)).map (SSet.horn (n + 1) i).ι) := by
  let F := evaluationLeftAdjoint SSet.{u} (op X)
  let j := (SSet.horn (n + 1) i).ι
  change modelWeak M (F.map j)
  apply (modelWeak_iff_cofibrant_mappingSpace J M hM (F.map j)
    (evaluationLeftAdjoint_projectiveCofibrant X _) (evaluationLeftAdjoint_projectiveCofibrant X _)).mpr
  intro Z hZ
  apply localized_iso_of_rlp_boundaries
  apply mappingSpaceMap_rlp_boundaries (F.map j) _ Z hZ.1
  intro P Q p hp
  exact ((evaluationAdjunctionRight SSet.{u} (op X)).hasLiftingProperty_iff j p).mpr
    (hp X _ (SSet.modelCategoryQuillen.horn_ι_mem_J _ _))

private noncomputable def descentGenerator {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C)) :
    ((C × (Σ n : ℕ, Fin (n + 2))) ⊕ (BoundedHypercover J × ℕ)) →
      Arrow (SimplicialPresheaf C)
  | .inl ⟨X, n, i⟩ =>
    CategoryTheory.Arrow.mk ((evaluationLeftAdjoint SSet.{u} (op X)).map (SSet.horn (n + 1) i).ι)
  | .inr ⟨j, n⟩ => tensorBoundary (hypercoverFactor M J j).i n

private lemma descentGenerator_cofibration {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) (j : ((C × (Σ n : ℕ, Fin (n + 2))) ⊕ (BoundedHypercover J × ℕ))) :
    modelCof M (descentGenerator J M j).hom := by
  rw [hM.2]
  rcases j with ⟨X, n, i⟩ | ⟨j, n⟩
  · intro P Q p hp
    change HasLiftingProperty ((evaluationLeftAdjoint SSet.{u} (op X)).map (SSet.horn (n + 1) i).ι) p
    apply ((evaluationAdjunctionRight SSet.{u} (op X)).hasLiftingProperty_iff _ p).mpr
    have hm : (MorphismProperty.monomorphisms SSet.{u}).rlp (p.app (op X)) := by
      rw [SSet.rlp_monomorphisms]
      exact hp X
    exact hm _ (MorphismProperty.monomorphisms.infer_property _)
  · apply tensorBoundary_projectiveCofibration
    have h := (hypercoverFactor_trivialCofibration M J hM j).1
    exact hM.2 ▸ h

private lemma modelFib_sectionwiseKan {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : modelFib M p) (X : C) :
    SSet.modelCategoryQuillen.J.rlp (p.app (op X)) := by
  letI := M
  intro A B f hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, hn⟩ := hf
  cases hn with
  | mk i =>
    let g := (descentGenerator J M (.inl ⟨X, n, i⟩)).hom
    have hg : trivialCofibrations (SimplicialPresheaf C) g :=
      ⟨descentGenerator_cofibration J M hM _, modelWeak_evaluationHorn J M hM X n i⟩
    exact ((evaluationAdjunctionRight SSet.{u} (op X)).hasLiftingProperty_iff _ p).mp
      (hasLiftingProperty_of_wfs g p hg hp)

private lemma descentGenerator_criterion {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M)
    (hw : ∀ (j : BoundedHypercover J) (n : ℕ),
      modelWeak M (descentGenerator J M (.inr ⟨j, n⟩)).hom)
    (hl : ∀ {P Q : SimplicialPresheaf C} (p : P ⟶ Q),
      modelWeak M p → (∀ X : C, SSet.modelCategoryQuillen.J.rlp (p.app (op X))) →
      ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p) :
    (MorphismProperty.ofHoms (fun j => (descentGenerator J M j).hom)).rlp = modelFib M := by
  have hweak (j : ((C × (Σ n : ℕ, Fin (n + 2))) ⊕ (BoundedHypercover J × ℕ))) :
      modelWeak M (descentGenerator J M j).hom := by
    rcases j with ⟨X, n, i⟩ | ⟨j, n⟩
    · exact modelWeak_evaluationHorn J M hM X n i
    · exact hw j n
  apply fibration_generators_criterion J M hM (fun j => (descentGenerator J M j).hom)
    (fun j => ⟨descentGenerator_cofibration J M hM j, hweak j⟩)
  intro P Q p hp hwp
  have test (j : (C × (Σ n : ℕ, Fin (n + 2))) ⊕ (BoundedHypercover J × ℕ)) :
      HasLiftingProperty (descentGenerator J M j).hom p :=
    hp (descentGenerator J M j).hom
      (MorphismProperty.ofHoms.mk (f := fun k => (descentGenerator J M k).hom) j)
  have hh (X : C) (n : ℕ) (i : Fin (n + 2)) :
      HasLiftingProperty (SSet.horn (n + 1) i).ι (p.app (op X)) :=
    ((evaluationAdjunctionRight SSet.{u} (op X)).hasLiftingProperty_iff _ p).mp
      (test (.inl ⟨X, n, i⟩))
  have hf (X : C) : SSet.modelCategoryQuillen.J.rlp (p.app (op X)) := by
    intro U V g hg
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
    obtain ⟨n, hn⟩ := hg
    cases hn with
    | mk i => exact hh _ n i
  apply projectiveTrivialFibration_of_bounded_descent M J hM p (hl p hwp hf)
  intro j n
  exact (tensorBoundary_hasLiftingProperty_iff _ p n).mp (test (.inr ⟨j, n⟩))



private abbrev PresheafRows (C : Type u) [SmallCategory C] :=
  SimplexCategoryᵒᵖ ⥤ SimplicialPresheaf C

private abbrev rowRestrict {C : Type u} [SmallCategory C] (U : PresheafRows C)
    (X : Cᵒᵖ) {n m k : SimplexCategoryᵒᵖ} (a : n ⟶ k) (b : m ⟶ k)
    (q : ((U.obj n).obj X).obj m) : ((U.obj k).obj X).obj k :=
  ((U.obj k).obj X).map b (((U.map a).app X).app m q)

set_option maxHeartbeats 800000 in
private lemma rowRestrict_naturality {C : Type u} [SmallCategory C] (U : PresheafRows C)
    (X : Cᵒᵖ) {n m k l : SimplexCategoryᵒᵖ} (a : n ⟶ k) (b : m ⟶ k) (c : k ⟶ l)
    (q : ((U.obj n).obj X).obj m) :
    ((presheafDiagonal.obj U).obj X).map c (rowRestrict U X a b q) =
      rowRestrict U X (a ≫ c) (b ≫ c) q := by
  change ((U.obj l).obj X).map c (((U.map c).app X).app k
      (((U.obj k).obj X).map b (((U.map a).app X).app m q))) = _
  rw [NatTrans.naturality_apply, ← Functor.map_comp_apply]
  congr 1
  rw [Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app, types_comp_apply]

private def diagonalExtendRectangle {C : Type u} [SmallCategory C] {U : PresheafRows C}
    {Z : SimplicialPresheaf C} (f : presheafDiagonal.obj U ⟶ Z) (X : Cᵒᵖ)
    (n m : SimplexCategoryᵒᵖ) (q : ((U.obj n).obj X).obj m) : rectangle Z X n m where
  app k := ↾fun s => (f.app X).app k (rowRestrict U X s.1.down.op s.2.down.op q)
  naturality k l c := by
    apply ConcreteCategory.hom_ext
    intro s
    change (f.app X).app l (rowRestrict U X (s.1.down.op ≫ c) (s.2.down.op ≫ c) q) =
      (Z.obj X).map c ((f.app X).app k (rowRestrict U X s.1.down.op s.2.down.op q))
    rw [← rowRestrict_naturality]
    exact (f.app X).naturality_apply c _

set_option maxHeartbeats 800000 in
private lemma diagonalExtendRectangle_inner {C : Type u} [SmallCategory C] {U : PresheafRows C}
    {Z : SimplicialPresheaf C} (f : presheafDiagonal.obj U ⟶ Z) (X : Cᵒᵖ)
    (n : SimplexCategoryᵒᵖ) {m m' : SimplexCategoryᵒᵖ} (b : m ⟶ m')
    (q : ((U.obj n).obj X).obj m) :
    diagonalExtendRectangle f X n m' (((U.obj n).obj X).map b q) =
      rectangleMap (𝟙 n) b ≫ diagonalExtendRectangle f X n m q := by
  ext k : 1
  apply ConcreteCategory.hom_ext
  intro s
  change (f.app X).app k (rowRestrict U X s.1.down.op s.2.down.op (((U.obj n).obj X).map b q)) =
    (f.app X).app k (rowRestrict U X (𝟙 n ≫ s.1.down.op) (b ≫ s.2.down.op) q)
  rw [Category.id_comp]
  congr 1
  unfold rowRestrict
  rw [NatTrans.naturality_apply, Functor.map_comp_apply]

set_option maxHeartbeats 800000 in
private lemma diagonalExtendRectangle_outer {C : Type u} [SmallCategory C] {U : PresheafRows C}
    {Z : SimplicialPresheaf C} (f : presheafDiagonal.obj U ⟶ Z) (X : Cᵒᵖ)
    {n n' : SimplexCategoryᵒᵖ} (a : n ⟶ n') (m : SimplexCategoryᵒᵖ)
    (q : ((U.obj n).obj X).obj m) :
    diagonalExtendRectangle f X n' m (((U.map a).app X).app m q) =
      rectangleMap a (𝟙 m) ≫ diagonalExtendRectangle f X n m q := by
  ext k : 1
  apply ConcreteCategory.hom_ext
  intro s
  change (f.app X).app k (rowRestrict U X s.1.down.op s.2.down.op (((U.map a).app X).app m q)) =
    (f.app X).app k (rowRestrict U X (a ≫ s.1.down.op) (𝟙 m ≫ s.2.down.op) q)
  rw [Category.id_comp]
  congr 1
  unfold rowRestrict
  rw [Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app, types_comp_apply]

set_option maxHeartbeats 800000 in
private lemma diagonalExtendRectangle_site {C : Type u} [SmallCategory C] {U : PresheafRows C}
    {Z : SimplicialPresheaf C} (f : presheafDiagonal.obj U ⟶ Z) {X Y : Cᵒᵖ}
    (i : X ⟶ Y) (n m : SimplexCategoryᵒᵖ) (q : ((U.obj n).obj X).obj m) :
    diagonalExtendRectangle f Y n m (((U.obj n).map i).app m q) =
      diagonalExtendRectangle f X n m q ≫ Z.map i := by
  ext k : 1
  apply ConcreteCategory.hom_ext
  intro s
  change (f.app Y).app k (rowRestrict U Y s.1.down.op s.2.down.op (((U.obj n).map i).app m q)) =
    (Z.map i).app k ((f.app X).app k (rowRestrict U X s.1.down.op s.2.down.op q))
  have h₁ := congrArg (fun t : (U.obj n).obj X ⟶ (U.obj k).obj Y => t.app m q)
    ((U.map s.1.down.op).naturality i)
  have h₂ := congrArg (fun t : ((presheafDiagonal.obj U).obj X) ⟶ Z.obj Y =>
    t.app k (rowRestrict U X s.1.down.op s.2.down.op q)) (f.naturality i)
  simp only [NatTrans.comp_app, types_comp_apply] at h₁ h₂
  unfold rowRestrict at ⊢ h₂
  rw [h₁]
  have h₃ := ((U.obj k).map i).naturality_apply s.2.down.op
    (((U.map s.1.down.op).app X).app m q)
  exact (congrArg (fun z => (f.app Y).app k z) h₃.symm).trans h₂

set_option maxHeartbeats 800000 in
private def diagonalExtend {C : Type u} [SmallCategory C] {U : PresheafRows C}
    {Z : SimplicialPresheaf C} (f : presheafDiagonal.obj U ⟶ Z) : U ⟶ cotensorSimplices Z where
  app n :=
    { app X :=
        { app m := ↾fun q => (cotensorEquiv Z X n m).symm (diagonalExtendRectangle f X n m q)
          naturality m m' b := by
            apply ConcreteCategory.hom_ext
            intro q
            apply (cotensorEquiv Z X n m').injective
            change cotensorEquiv Z X n m' ((cotensorEquiv Z X n m').symm
                (diagonalExtendRectangle f X n m' (((U.obj n).obj X).map b q))) =
              cotensorEquiv Z X n m' ((((cotensorSimplices Z).obj n).obj X).map b
                ((cotensorEquiv Z X n m).symm (diagonalExtendRectangle f X n m q)))
            rw [Equiv.apply_symm_apply, cotensorEquiv_inner, Equiv.apply_symm_apply]
            exact diagonalExtendRectangle_inner f X n b q }
      naturality X Y i := by
        apply NatTrans.ext
        funext m
        apply ConcreteCategory.hom_ext
        intro q
        apply (cotensorEquiv Z Y n m).injective
        change cotensorEquiv Z Y n m ((cotensorEquiv Z Y n m).symm
            (diagonalExtendRectangle f Y n m (((U.obj n).map i).app m q))) =
          cotensorEquiv Z Y n m ((((cotensorSimplices Z).obj n).map i).app m
            ((cotensorEquiv Z X n m).symm (diagonalExtendRectangle f X n m q)))
        rw [Equiv.apply_symm_apply, cotensorEquiv_site, Equiv.apply_symm_apply]
        exact diagonalExtendRectangle_site f i n m q }
  naturality n n' a := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro q
    apply (cotensorEquiv Z X n' m).injective
    change cotensorEquiv Z X n' m ((cotensorEquiv Z X n' m).symm
        (diagonalExtendRectangle f X n' m (((U.map a).app X).app m q))) =
      cotensorEquiv Z X n' m ((((cotensorSimplices Z).map a).app X).app m
        ((cotensorEquiv Z X n m).symm (diagonalExtendRectangle f X n m q)))
    rw [Equiv.apply_symm_apply, cotensorEquiv_outer, Equiv.apply_symm_apply]
    exact diagonalExtendRectangle_outer f X a m q

set_option maxHeartbeats 800000 in
private lemma diagonalExtend_evaluation {C : Type u} [SmallCategory C] {U : PresheafRows C}
    {Z : SimplicialPresheaf C} (f : presheafDiagonal.obj U ⟶ Z) :
    presheafDiagonal.map (diagonalExtend f) ≫ cotensorDiagonalEvaluation Z = f := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro q
  change SSet.yonedaEquiv (rectangleDiagonal n ≫ cotensorEquiv Z X n n
    ((cotensorEquiv Z X n n).symm (diagonalExtendRectangle f X n n q))) = (f.app X).app n q
  rw [Equiv.apply_symm_apply]
  change (f.app X).app n (rowRestrict U X (𝟙 n) (𝟙 n) q) = (f.app X).app n q
  congr 1
  simp [rowRestrict, Functor.map_id, NatTrans.id_app]
  rfl

set_option maxHeartbeats 800000 in
private lemma rowHom_restrict {C : Type u} [SmallCategory C] {U V : PresheafRows C}
    (t : U ⟶ V) (X : Cᵒᵖ) {n m k : SimplexCategoryᵒᵖ} (a : n ⟶ k) (b : m ⟶ k)
    (q : ((U.obj n).obj X).obj m) :
    ((t.app k).app X).app k (rowRestrict U X a b q) =
      rowRestrict V X a b (((t.app n).app X).app m q) := by
  have h := congrArg (fun z : U.obj n ⟶ V.obj k => (z.app X).app m q) (t.naturality a)
  simp only [NatTrans.comp_app, types_comp_apply] at h
  unfold rowRestrict
  rw [NatTrans.naturality_apply, h]

set_option maxHeartbeats 800000 in
private lemma rectangleMap_comp_separate {n m k : SimplexCategoryᵒᵖ}
    (a : n ⟶ k) (b : m ⟶ k) :
    rectangleMap (𝟙 k) b ≫ rectangleMap a (𝟙 m) = rectangleMap a b := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro s
  change (ULift.up ((s.1.down ≫ 𝟙 k.unop) ≫ a.unop),
    ULift.up ((s.2.down ≫ b.unop) ≫ 𝟙 m.unop)) =
    (ULift.up (s.1.down ≫ a.unop), ULift.up (s.2.down ≫ b.unop))
  rw [Category.comp_id, Category.comp_id]

set_option maxHeartbeats 800000 in
private lemma cotensorEquiv_restrict {C : Type u} [SmallCategory C] (Z : SimplicialPresheaf C)
    (X : Cᵒᵖ) {n m k : SimplexCategoryᵒᵖ} (a : n ⟶ k) (b : m ⟶ k)
    (q : (((cotensorSimplices Z).obj n).obj X).obj m) :
    cotensorEquiv Z X k k (rowRestrict (cotensorSimplices Z) X a b q) =
      rectangleMap a b ≫ cotensorEquiv Z X n m q := by
  unfold rowRestrict
  rw [cotensorEquiv_inner, cotensorEquiv_outer, ← Category.assoc, rectangleMap_comp_separate]

set_option maxHeartbeats 1200000 in
private lemma diagonalExtend_evaluation_inverse {C : Type u} [SmallCategory C]
    {U : PresheafRows C} {Z : SimplicialPresheaf C} (t : U ⟶ cotensorSimplices Z) :
    diagonalExtend (presheafDiagonal.map t ≫ cotensorDiagonalEvaluation Z) = t := by
  apply NatTrans.ext
  funext n
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro q
  apply (cotensorEquiv Z X n m).injective
  change cotensorEquiv Z X n m ((cotensorEquiv Z X n m).symm
    (diagonalExtendRectangle (presheafDiagonal.map t ≫ cotensorDiagonalEvaluation Z) X n m q)) = _
  rw [Equiv.apply_symm_apply]
  ext k : 1
  apply ConcreteCategory.hom_ext
  intro s
  change SSet.yonedaEquiv (rectangleDiagonal k ≫ cotensorEquiv Z X k k
    (((t.app k).app X).app k (rowRestrict U X s.1.down.op s.2.down.op q))) =
    (cotensorEquiv Z X n m (((t.app n).app X).app m q)).app k s
  rw [rowHom_restrict, cotensorEquiv_restrict]
  change (cotensorEquiv Z X n m (((t.app n).app X).app m q)).app k
    (ULift.up (𝟙 k.unop ≫ s.1.down), ULift.up (𝟙 k.unop ≫ s.2.down)) = _
  rw [Category.id_comp, Category.id_comp]
  cases s
  rfl

private noncomputable def cotensorSimplicesFunctor {C : Type u} [SmallCategory C] :
    SimplicialPresheaf C ⥤ PresheafRows C where
  obj := cotensorSimplices
  map := cotensorSimplicesMap
  map_id P := by
    simp [cotensorSimplicesMap]
    rfl
  map_comp f g := by simp [cotensorSimplicesMap]

private def diagonalHomEquiv {C : Type u} [SmallCategory C] (U : PresheafRows C)
    (Z : SimplicialPresheaf C) :
    (presheafDiagonal.obj U ⟶ Z) ≃ (U ⟶ cotensorSimplices Z) where
  toFun := diagonalExtend
  invFun t := presheafDiagonal.map t ≫ cotensorDiagonalEvaluation Z
  left_inv := diagonalExtend_evaluation
  right_inv := diagonalExtend_evaluation_inverse

set_option maxHeartbeats 800000 in
private noncomputable def presheafDiagonalAdjunction {C : Type u} [SmallCategory C] :
    presheafDiagonal (C := C) ⊣ cotensorSimplicesFunctor := by
  apply Adjunction.mkOfHomEquiv
  refine ⟨diagonalHomEquiv, ?_, ?_⟩
  · intro U U' Z f g
    change presheafDiagonal.map (f ≫ g) ≫ cotensorDiagonalEvaluation Z =
      presheafDiagonal.map f ≫ presheafDiagonal.map g ≫ cotensorDiagonalEvaluation Z
    rw [Functor.map_comp]
    exact Category.assoc _ _ _
  · intro U Z Z' f g
    change diagonalHomEquiv U Z' (f ≫ g) = diagonalHomEquiv U Z f ≫ cotensorSimplicesMap g
    apply (diagonalHomEquiv U Z').symm.injective
    rw [(diagonalHomEquiv U Z').symm_apply_apply]
    change f ≫ g = presheafDiagonal.map (diagonalExtend f ≫ cotensorSimplicesMap g) ≫
      cotensorDiagonalEvaluation Z'
    rw [Functor.map_comp, Category.assoc, cotensorDiagonalEvaluation_naturality,
      ← Category.assoc, diagonalExtend_evaluation]



private def constantRowParameter {C : Type u} [SmallCategory C] :
    Type u ⥤ SimplicialPresheaf C ⥤ SimplicialPresheaf C :=
  SimplicialObject.const (Type u) ⋙ tensorParameter

private def externalTensor {C : Type u} [SmallCategory C] :
    SSet.{u} ⥤ SimplicialPresheaf C ⥤ PresheafRows C :=
  ((whiskeringRight _ _ _).obj (constantRowParameter (C := C))) ⋙
    flipFunctor _ _ _

set_option maxHeartbeats 800000 in
private def externalTensor_diagonal {C : Type u} [SmallCategory C] (K : SSet.{u})
    (P : SimplicialPresheaf C) :
    presheafDiagonal.obj (((externalTensor (C := C)).obj K).obj P) ≅
      ((tensorParameter (C := C)).obj K).obj P :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun n => Iso.refl _) (by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro s
    rfl)) (by
    intro X Y a
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    rfl)

set_option maxHeartbeats 800000 in
private lemma externalTensor_diagonal_naturality_left {C : Type u} [SmallCategory C]
    {K L : SSet.{u}} (i : K ⟶ L) (P : SimplicialPresheaf C) :
    presheafDiagonal.map (((externalTensor (C := C)).map i).app P) ≫
      (externalTensor_diagonal L P).hom =
    (externalTensor_diagonal K P).hom ≫ ((tensorParameter (C := C)).map i).app P := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  rfl

set_option maxHeartbeats 800000 in
private lemma externalTensor_diagonal_naturality_right {C : Type u} [SmallCategory C]
    (K : SSet.{u}) {P Q : SimplicialPresheaf C} (g : P ⟶ Q) :
    presheafDiagonal.map (((externalTensor (C := C)).obj K).map g) ≫
      (externalTensor_diagonal K Q).hom =
    (externalTensor_diagonal K P).hom ≫ ((tensorParameter (C := C)).obj K).map g := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  rfl

private noncomputable def externalPushout {C : Type u} [SmallCategory C]
    {K L : SSet.{u}} (i : K ⟶ L) {P Q : SimplicialPresheaf C} (g : P ⟶ Q) :
    Arrow (PresheafRows C) :=
  ((externalTensor (C := C)).leibnizPushout.obj (Arrow.mk i)).obj (Arrow.mk g)

set_option maxHeartbeats 800000 in
private noncomputable def externalPushout_diagonal {C : Type u} [SmallCategory C]
    {K L : SSet.{u}} (i : K ⟶ L) {P Q : SimplicialPresheaf C} (g : P ⟶ Q) :
    CategoryTheory.Arrow.mk (presheafDiagonal.map (externalPushout i g).hom) ≅ tensorPushout g i := by
  let F := presheafDiagonal (C := C)
  letI : F.IsLeftAdjoint := presheafDiagonalAdjunction.isLeftAdjoint
  let ex := Functor.PushoutObjObj.ofHasPushout (externalTensor (C := C)) i g
  let po := Functor.PushoutObjObj.ofHasPushout (tensorParameter (C := C)) i g
  let a := externalTensor_diagonal K Q
  let b := externalTensor_diagonal L P
  let c := externalTensor_diagonal K P
  let d := externalTensor_diagonal L Q
  let hpo := ex.isPushout.map F
  let hp' : IsPushout (F.map (((externalTensor (C := C)).map i).app P))
      (F.map (((externalTensor (C := C)).obj K).map g))
      (b.hom ≫ po.inl) (a.hom ≫ po.inr) :=
    po.isPushout.of_iso' c b a (Iso.refl _)
      (externalTensor_diagonal_naturality_left i P).symm
      (externalTensor_diagonal_naturality_right K g).symm
      (Category.comp_id _).symm (Category.comp_id _).symm
  let e := hpo.isoIsPushout _ _ hp'
  have he₁ : F.map ex.inl ≫ e.hom = b.hom ≫ po.inl := hpo.inl_isoIsPushout_hom _ _ hp'
  have he₂ : F.map ex.inr ≫ e.hom = a.hom ≫ po.inr := hpo.inr_isoIsPushout_hom _ _ hp'
  refine CategoryTheory.Arrow.isoMk e d ?_
  change e.hom ≫ po.ι = F.map ex.ι ≫ d.hom
  apply hpo.hom_ext
  · calc
      F.map ex.inl ≫ e.hom ≫ po.ι = b.hom ≫ ((tensorParameter (C := C)).obj L).map g := by
        rw [← Category.assoc, he₁, Category.assoc, po.inl_ι]
      _ = F.map ex.inl ≫ F.map ex.ι ≫ d.hom := by
        rw [← Category.assoc, ← F.map_comp, ex.inl_ι]
        exact (externalTensor_diagonal_naturality_right L g).symm
  · calc
      F.map ex.inr ≫ e.hom ≫ po.ι = a.hom ≫ ((tensorParameter (C := C)).map i).app Q := by
        rw [← Category.assoc, he₂, Category.assoc, po.inr_ι]
      _ = F.map ex.inr ≫ F.map ex.ι ≫ d.hom := by
        rw [← Category.assoc, ← F.map_comp, ex.inr_ι]
        exact (externalTensor_diagonal_naturality_left i Q).symm

private lemma externalPushout_diagonal_trivialCofibration {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q)
    (hg : @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences _ _ g) :
    @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences _ _
      (presheafDiagonal.map (externalPushout i g).hom) := by
  letI := M
  exact ((trivialCofibrations (SimplicialPresheaf C)).arrow_mk_iso_iff
    (externalPushout_diagonal i g)).mpr (tensorPushout_trivialCofibration J M hM g hg i)


set_option maxHeartbeats 1000000 in
private def outerSimplexAdjunction {C : Type u} [SmallCategory C]
    (n : SimplexCategoryᵒᵖ) :
    (externalTensor (C := C)).obj (SSet.stdSimplex.obj n.unop) ⊣
      (evaluation SimplexCategoryᵒᵖ (SimplicialPresheaf C)).obj n := by
  let F := (externalTensor (C := C)).obj (SSet.stdSimplex.obj n.unop)
  let v : (SSet.stdSimplex.{u}.obj n.unop).obj n := ULift.up (𝟙 n.unop)
  refine Adjunction.mkOfHomEquiv
    { homEquiv := fun P Q =>
        { toFun := fun f =>
            { app := fun X =>
                { app := fun m => ↾fun z => ((f.app n).app X).app m (v, z)
                  naturality := by
                    intro m k a
                    apply ConcreteCategory.hom_ext
                    intro z
                    exact ((f.app n).app X).naturality_apply a
                      (show (((F.obj P).obj n).obj X).obj m from (v, z)) }
              naturality := by
                intro X Y a
                apply NatTrans.ext
                funext m
                apply ConcreteCategory.hom_ext
                intro z
                exact congrArg (fun k : ((F.obj P).obj n).obj X ⟶ (Q.obj n).obj Y =>
                  k.app m (v, z)) ((f.app n).naturality a) }
          invFun := fun f =>
            { app := fun j =>
                { app := fun X =>
                    { app := fun m => ↾fun z =>
                        ((Q.map z.1.down.op).app X).app m ((f.app X).app m z.2)
                      naturality := by
                        intro m k a
                        apply ConcreteCategory.hom_ext
                        intro z
                        change ((Q.map z.1.down.op).app X).app k ((f.app X).app k ((P.obj X).map a z.2)) =
                          ((Q.obj j).obj X).map a (((Q.map z.1.down.op).app X).app m ((f.app X).app m z.2))
                        rw [(f.app X).naturality_apply a z.2]
                        exact ((Q.map z.1.down.op).app X).naturality_apply a _ }
                  naturality := by
                    intro X Y a
                    apply NatTrans.ext
                    funext m
                    apply ConcreteCategory.hom_ext
                    intro z
                    have h := congrArg (fun k : P.obj X ⟶ (Q.obj n).obj Y => k.app m z.2)
                      (f.naturality a)
                    have hk := congrArg (fun k : (Q.obj n).obj X ⟶ (Q.obj j).obj Y =>
                      k.app m ((f.app X).app m z.2)) ((Q.map z.1.down.op).naturality a)
                    change ((Q.map z.1.down.op).app Y).app m ((f.app Y).app m ((P.map a).app m z.2)) =
                      ((Q.obj j).map a).app m (((Q.map z.1.down.op).app X).app m ((f.app X).app m z.2))
                    change (f.app Y).app m ((P.map a).app m z.2) =
                      ((Q.obj n).map a).app m ((f.app X).app m z.2) at h
                    change ((Q.map z.1.down.op).app Y).app m
                        (((Q.obj n).map a).app m ((f.app X).app m z.2)) =
                      ((Q.obj j).map a).app m (((Q.map z.1.down.op).app X).app m
                        ((f.app X).app m z.2)) at hk
                    rw [h, hk] }
              naturality := by
                intro j k a
                apply NatTrans.ext
                funext X
                apply NatTrans.ext
                funext m
                apply ConcreteCategory.hom_ext
                intro z
                change ((Q.map (a.unop ≫ z.1.down).op).app X).app m ((f.app X).app m z.2) =
                  ((Q.map a).app X).app m (((Q.map z.1.down.op).app X).app m ((f.app X).app m z.2))
                simp only [op_comp, Quiver.Hom.op_unop, Functor.map_comp, NatTrans.comp_app,
                  types_comp_apply] }
          left_inv := by
            intro f
            apply NatTrans.ext
            funext j
            apply NatTrans.ext
            funext X
            apply NatTrans.ext
            funext m
            apply ConcreteCategory.hom_ext
            intro z
            have h := congrArg (fun k : ((F.obj P).obj n).obj X ⟶ (Q.obj j).obj X =>
              k.app m (v, z.2)) (NatTrans.congr_app (f.naturality z.1.down.op) X)
            change ((f.app j).app X).app m (ULift.up (z.1.down ≫ 𝟙 n.unop), z.2) =
              ((Q.map z.1.down.op).app X).app m (((f.app n).app X).app m (v, z.2)) at h
            change ((Q.map z.1.down.op).app X).app m (((f.app n).app X).app m (v, z.2)) =
              ((f.app j).app X).app m (z.1, z.2)
            rw [Category.comp_id] at h
            exact h.symm
          right_inv := by
            intro f
            apply NatTrans.ext
            funext X
            apply NatTrans.ext
            funext m
            apply ConcreteCategory.hom_ext
            intro z
            change ((Q.map (𝟙 n.unop).op).app X).app m ((f.app X).app m z) = (f.app X).app m z
            simp }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }



open MonoidalCategory

private def outerParameter {C : Type u} [SmallCategory C] :
    SSet.{u} ⥤ PresheafRows C :=
  (whiskeringRight _ _ _).obj (SimplicialObject.const (Type u) ⋙ Functor.const Cᵒᵖ)

private noncomputable local instance closedPresheaves {C : Type u} [SmallCategory C] :
    MonoidalClosed (SimplicialPresheaf C) :=
  Functor.functorCategoryMonoidalClosed Cᵒᵖ SSet.{u}

private noncomputable local instance closedRows {C : Type u} [SmallCategory C] :
    MonoidalClosed (PresheafRows C) :=
  Functor.functorCategoryMonoidalClosed SimplexCategoryᵒᵖ (SimplicialPresheaf C)

private def externalComposite {C : Type u} [SmallCategory C] :
    SSet.{u} ⥤ SimplicialPresheaf C ⥤ PresheafRows C :=
  outerParameter ⋙ curriedTensor _ ⋙
    (whiskeringLeft _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

private noncomputable def externalHom {C : Type u} [SmallCategory C] :
    SSet.{u}ᵒᵖ ⥤ PresheafRows C ⥤ SimplicialPresheaf C :=
  (outerParameter (C := C)).op ⋙ MonoidalClosed.internalHom ⋙
    (whiskeringRight _ _ _).obj lim

set_option maxHeartbeats 1000000 in
private def externalCompositeIso {C : Type u} [SmallCategory C] :
    externalComposite (C := C) ≅ externalTensor := by
  refine NatIso.ofComponents (fun K => NatIso.ofComponents (fun P => ?_) ?_) ?_
  · refine NatIso.ofComponents (fun n => NatIso.ofComponents (fun X =>
      NatIso.ofComponents (fun m => Iso.refl _) ?_) ?_) ?_
    · intros
      rfl
    · intros
      apply NatTrans.ext
      funext
      rfl
    · intros
      apply NatTrans.ext
      funext
      apply NatTrans.ext
      funext
      rfl
  · intros
    apply NatTrans.ext
    funext
    apply NatTrans.ext
    funext
    apply NatTrans.ext
    funext
    rfl
  · intros
    apply NatTrans.ext
    funext
    apply NatTrans.ext
    funext
    apply NatTrans.ext
    funext
    apply NatTrans.ext
    funext
    rfl

set_option maxHeartbeats 1000000 in
private noncomputable def externalAdjunction {C : Type u} [SmallCategory C] :
    ParametrizedAdjunction (externalTensor (C := C)) externalHom := by
  let adj := MonoidalClosed.internalHomAdjunction₂ (C := PresheafRows C)
  let c : (Functor.const SimplexCategoryᵒᵖ : SimplicialPresheaf C ⥤ PresheafRows C) ⊣ lim :=
    constLimAdj
  let eK (K : SSet.{u}) : (Functor.const SimplexCategoryᵒᵖ ⋙
      (curriedTensor (PresheafRows C)).obj (outerParameter.obj K)) ≅
      (externalTensor (C := C)).obj K := externalCompositeIso.app K
  refine ParametrizedAdjunction.mk'
    (fun K => (c.comp (adj.adj (outerParameter.obj K))).ofNatIsoLeft (eK K)) ?_
  intro A B f P Q g
  change ((c.comp (adj.adj (outerParameter.obj A))).ofNatIsoLeft (eK A)).homEquiv P Q
    (((externalTensor (C := C)).map f).app P ≫ g) =
    ((c.comp (adj.adj (outerParameter.obj B))).ofNatIsoLeft (eK B)).homEquiv P Q g ≫
      (externalHom.map f.op).app Q
  simp only [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv, Equiv.trans_apply]
  have e := NatTrans.congr_app ((externalCompositeIso (C := C)).hom.naturality f) P
  change (((externalComposite (C := C)).map f).app P ≫
    (externalCompositeIso.app B).hom.app P) =
    (externalCompositeIso.app A).hom.app P ≫ ((externalTensor (C := C)).map f).app P at e
  erw [← Category.assoc, ← e, Category.assoc]
  let P' := (Functor.const SimplexCategoryᵒᵖ).obj P
  let g' : ((curriedTensor (PresheafRows C)).obj (outerParameter.obj B)).obj P' ⟶ Q :=
    (externalCompositeIso.app B).hom.app P ≫ g
  let m := (outerParameter (C := C)).map f
  let h := (MonoidalClosed.internalHom.map m.op).app Q
  change c.homEquiv _ _ (adj.homEquiv (((curriedTensor (PresheafRows C)).map m).app P' ≫ g')) =
    c.homEquiv _ _ (adj.homEquiv g') ≫ lim.map h
  erw [adj.homEquiv_naturality_one]
  exact c.homEquiv_naturality_right _ _

private noncomputable def externalGap {C : Type u} [SmallCategory C]
    {K L : SSet.{u}} (i : K ⟶ L) {U V : PresheafRows C} (p : U ⟶ V) :=
  (Functor.PullbackObjObj.ofHasPullback (externalHom (C := C)) i p).π

private lemma externalGap_hasLiftingProperty {C : Type u} [SmallCategory C]
    {K L : SSet.{u}} (i : K ⟶ L) {U V : PresheafRows C} (p : U ⟶ V)
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q) :
    HasLiftingProperty (externalPushout i g).hom p ↔ HasLiftingProperty g (externalGap i p) :=
  externalAdjunction.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout _ i g) (Functor.PullbackObjObj.ofHasPullback _ i p)



private def rowCopower {C : Type u} [SmallCategory C] (A : Type u)
    (P : SimplicialPresheaf C) := ((constantRowParameter (C := C)).obj A).obj P

private def rowCopowerPiece {C : Type u} [SmallCategory C] {A : Type u} (a : A)
    (P : SimplicialPresheaf C) : P ⟶ rowCopower A P where
  app X := { app m := ↾fun z => (a, z) }

private def rowCopowerDesc {C : Type u} [SmallCategory C] {A : Type u}
    {P Q : SimplicialPresheaf C} (desc : A → (P ⟶ Q)) : rowCopower A P ⟶ Q where
  app X :=
    { app m := ↾fun z => ((desc z.1).app X).app m z.2
      naturality := by
        intro m k f
        apply ConcreteCategory.hom_ext
        intro z
        exact ((desc z.1).app X).naturality_apply f z.2 }
  naturality := by
    intro X Y f
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    exact congrArg (fun g : P.obj X ⟶ Q.obj Y => g.app m z.2) ((desc z.1).naturality f)

private lemma rowCopowerPiece_desc {C : Type u} [SmallCategory C] {A : Type u}
    {P Q : SimplicialPresheaf C} (desc : A → (P ⟶ Q)) (a : A) :
    rowCopowerPiece a P ≫ rowCopowerDesc desc = desc a := rfl

private lemma rowCopower_hom_ext {C : Type u} [SmallCategory C] {A : Type u}
    {P Q : SimplicialPresheaf C} {f g : rowCopower A P ⟶ Q}
    (h : ∀ a : A, rowCopowerPiece a P ≫ f = rowCopowerPiece a P ≫ g) : f = g := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨a, z⟩
  exact congrArg (fun h : P ⟶ Q => (h.app X).app m z) (h a)

set_option maxHeartbeats 800000 in
private lemma externalPushout_row_llp {C : Type u} [SmallCategory C]
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] {P Q : SimplicialPresheaf C} (g : P ⟶ Q)
    {U V : SimplicialPresheaf C} (p : U ⟶ V) (hg : HasLiftingProperty g p)
    (m : SimplexCategoryᵒᵖ) : HasLiftingProperty ((externalPushout i g).hom.app m) p := by
  classical
  let po := Functor.PushoutObjObj.ofHasPushout (externalTensor (C := C)) i g
  let ev := (evaluation SimplexCategoryᵒᵖ (SimplicialPresheaf C)).obj m
  let hpo := po.isPushout.map ev
  let l (s : L.obj m) := rowCopowerPiece s P
  let r (t : K.obj m) := rowCopowerPiece t Q
  let z (s : L.obj m) := rowCopowerPiece s Q
  constructor
  intro a b sq
  change CommSq a (ev.map po.ι) p b at sq
  have hcomp (s : L.obj m) : l s ≫ ev.map po.inl ≫ a ≫ p = g ≫ z s ≫ b := by
    erw [sq.w, ← Functor.map_comp_assoc, po.inl_ι]
    rfl
  let ss (s : L.obj m) : CommSq (l s ≫ ev.map po.inl ≫ a) g p (z s ≫ b) :=
    ⟨hcomp s⟩
  have compat (t : K.obj m) : g ≫ r t ≫ ev.map po.inr ≫ a =
      l (i.app m t) ≫ ev.map po.inl ≫ a := by
    have e := congrArg (fun k => rowCopowerPiece t P ≫ ev.map k ≫ a) po.isPushout.w
    simp only [Functor.map_comp, Category.assoc] at e
    have e₁ : rowCopowerPiece t P ≫ ev.map (((externalTensor (C := C)).map i).app P) =
        l (i.app m t) := rfl
    have e₂ : rowCopowerPiece t P ≫ ev.map (((externalTensor (C := C)).obj K).map g) =
        g ≫ r t := rfl
    erw [Category.assoc, Category.assoc (ev.map (((externalTensor (C := C)).obj K).map g)),
      ← Category.assoc (rowCopowerPiece t P), ← Category.assoc (rowCopowerPiece t P)
        (ev.map (((externalTensor (C := C)).obj K).map g)), e₁, e₂, Category.assoc g] at e
    exact e.symm
  have compat_right (t : K.obj m) : r t ≫ ev.map po.inr ≫ a ≫ p = z (i.app m t) ≫ b := by
    erw [sq.w, ← Functor.map_comp_assoc, po.inr_ι]
    rfl
  have inj : Function.Injective (i.app m) := by
    haveI : Mono (i.app m) := (NatTrans.mono_iff_mono_app i).mp inferInstance m
    exact (mono_iff_injective (i.app m)).mp inferInstance
  letI : HasLiftingProperty g p := hg
  let family (s : L.obj m) : Q ⟶ U :=
    if hs : ∃ t : K.obj m, i.app m t = s then r hs.choose ≫ ev.map po.inr ≫ a
    else (ss s).lift
  have family_image (t : K.obj m) : family (i.app m t) = r t ≫ ev.map po.inr ≫ a := by
    let h : ∃ t' : K.obj m, i.app m t' = i.app m t := ⟨t, rfl⟩
    erw [show family (i.app m t) = r h.choose ≫ ev.map po.inr ≫ a from dif_pos h, inj h.choose_spec]
  have family_left (s : L.obj m) : g ≫ family s = l s ≫ ev.map po.inl ≫ a := by
    by_cases hs : ∃ t : K.obj m, i.app m t = s
    · obtain ⟨t, rfl⟩ := hs
      erw [family_image t]
      exact compat t
    · erw [show family s = (ss s).lift from dif_neg hs]
      exact (ss s).fac_left
  have family_right (s : L.obj m) : family s ≫ p = z s ≫ b := by
    by_cases hs : ∃ t : K.obj m, i.app m t = s
    · obtain ⟨t, rfl⟩ := hs
      erw [family_image t, Category.assoc, Category.assoc]
      exact compat_right t
    · erw [show family s = (ss s).lift from dif_neg hs]
      exact (ss s).fac_right
  refine ⟨⟨⟨rowCopowerDesc family, ?_, ?_⟩⟩⟩
  · change ev.map po.ι ≫ rowCopowerDesc family = a
    apply hpo.hom_ext
    · erw [← Category.assoc, ← ev.map_comp, po.inl_ι]
      apply rowCopower_hom_ext
      intro s
      change g ≫ z s ≫ rowCopowerDesc family = l s ≫ ev.map po.inl ≫ a
      erw [show z s ≫ rowCopowerDesc family = family s from rowCopowerPiece_desc _ _]
      exact family_left s
    · erw [← Category.assoc, ← ev.map_comp, po.inr_ι]
      apply rowCopower_hom_ext
      intro t
      change z (i.app m t) ≫ rowCopowerDesc family = r t ≫ ev.map po.inr ≫ a
      erw [show z (i.app m t) ≫ rowCopowerDesc family = family (i.app m t) from
        rowCopowerPiece_desc _ _, family_image]
  · apply rowCopower_hom_ext
    intro s
    erw [← Category.assoc, rowCopowerPiece_desc]
    exact family_right s



set_option maxHeartbeats 600000 in
private lemma externalBoundary_left_isIso_below {C : Type u} [SmallCategory C]
    (P : SimplicialPresheaf C) {m n : ℕ} (h : m < n) :
    IsIso ((((externalTensor (C := C)).map (SSet.boundary.{u} n).ι).app P).app
      (op (SimplexCategory.mk m))) := by
  erw [NatTrans.isIso_iff_isIso_app]
  intro X
  erw [NatTrans.isIso_iff_isIso_app]
  intro k
  erw [isIso_iff_bijective]
  constructor
  · rintro ⟨⟨s, hs⟩, a⟩ ⟨⟨t, ht⟩, b⟩ eq
    change (s, a) = (t, b) at eq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (fun x => x.2) eq)
  · rintro ⟨s, a⟩
    have hs : s ∈ (SSet.boundary.{u} n).obj (op (SimplexCategory.mk m)) := by
      erw [SSet.boundary_obj_eq_univ m n h]
      trivial
    exact ⟨(⟨s, hs⟩, a), rfl⟩

set_option maxHeartbeats 600000 in
private lemma externalBoundary_isIso_below {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q) {m n : ℕ} (h : m < n) :
    IsIso ((externalPushout (SSet.boundary.{u} n).ι g).hom.app (op (SimplexCategory.mk m))) := by
  let eval := (evaluation SimplexCategoryᵒᵖ (SimplicialPresheaf C)).obj (op (SimplexCategory.mk m))
  let po := Functor.PushoutObjObj.ofHasPushout (externalTensor (C := C)) (SSet.boundary.{u} n).ι g
  haveI : IsIso (eval.map (((externalTensor (C := C)).map (SSet.boundary.{u} n).ι).app P)) :=
    externalBoundary_left_isIso_below P h
  haveI : IsIso (eval.map po.inr) := (po.isPushout.map eval).isIso_inr_of_isIso
  haveI : IsIso (eval.map (((externalTensor (C := C)).map (SSet.boundary.{u} n).ι).app Q)) :=
    externalBoundary_left_isIso_below Q h
  have he : eval.map po.inr ≫ eval.map po.ι =
      eval.map (((externalTensor (C := C)).map (SSet.boundary.{u} n).ι).app Q) := by
    erw [← eval.map_comp, po.inr_ι]
  haveI : IsIso (eval.map po.inr ≫ eval.map po.ι) := he ▸ inferInstance
  exact IsIso.of_isIso_comp_left (eval.map po.inr) (eval.map po.ι)

private noncomputable def attachExterior {C : Type u} [SmallCategory C]
    {K L : SSet.{u}} (i : K ⟶ L) {P Q : SimplicialPresheaf C} (g : P ⟶ Q)
    {U V : PresheafRows C} (p : U ⟶ V)
    {a : (externalPushout i g).left ⟶ U} {b : (externalPushout i g).right ⟶ V}
    (sq : CommSq a (externalPushout i g).hom p b) : pushout (externalPushout i g).hom a ⟶ V :=
  pushout.desc b p sq.w.symm

private lemma attachExterior_diagonal_trivialCofibration {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q)
    (hg : @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences _ _ g)
    {U : PresheafRows C} (a : (externalPushout i g).left ⟶ U) :
    @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences _ _
      (presheafDiagonal.map (pushout.inr (externalPushout i g).hom a)) := by
  letI := M
  let F := presheafDiagonal (C := C)
  letI : F.IsLeftAdjoint := presheafDiagonalAdjunction.isLeftAdjoint
  exact (trivialCofibrations _).of_isPushout
    ((IsPushout.of_hasPushout (externalPushout i g).hom a).map F).flip
    (externalPushout_diagonal_trivialCofibration J M hM i g hg)

private lemma attachExterior_isIso_below {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q) {m n : ℕ} (h : m < n)
    {U : PresheafRows C} (a : (externalPushout (SSet.boundary.{u} n).ι g).left ⟶ U) :
    IsIso ((pushout.inr (externalPushout (SSet.boundary.{u} n).ι g).hom a).app
      (op (SimplexCategory.mk m))) := by
  let eval := (evaluation SimplexCategoryᵒᵖ (SimplicialPresheaf C)).obj (op (SimplexCategory.mk m))
  haveI : IsIso (eval.map (externalPushout (SSet.boundary.{u} n).ι g).hom) :=
    externalBoundary_isIso_below g h
  let h := (IsPushout.of_hasPushout (externalPushout (SSet.boundary.{u} n).ι g).hom a).map eval
  exact h.isIso_inr_of_isIso



private lemma attachExterior_row_trivialCofibration {C : Type u} [SmallCategory C]
    (M : ModelCategory (SimplicialPresheaf C))
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q)
    (hg : @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences _ _ g)
    {U : PresheafRows C} (a : (externalPushout i g).left ⟶ U) (m : SimplexCategoryᵒᵖ) :
    @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences _ _
      ((pushout.inr (externalPushout i g).hom a).app m) := by
  letI := M
  let ev := (evaluation SimplexCategoryᵒᵖ (SimplicialPresheaf C)).obj m
  have hrow : trivialCofibrations (SimplicialPresheaf C) ((externalPushout i g).hom.app m) := by
    erw [← fibrations_llp]
    intro X Y p hp
    exact externalPushout_row_llp i g p (hasLiftingProperty_of_wfs g p hg hp) m
  exact (trivialCofibrations _).of_isPushout
    ((IsPushout.of_hasPushout (externalPushout i g).hom a).map ev).flip hrow



private lemma sequence_colimit_llp {D : Type v} [Category.{w} D] [HasColimitsOfShape ℕ D]
    (W : MorphismProperty D) {A : ℕ → D} (f : ∀ n, A n ⟶ A (n + 1))
    (hf : ∀ n, W.llp (f n)) : W.llp (colimit.ι (Functor.ofSequence f) 0) := by
  classical
  let F := Functor.ofSequence f
  intro X Y p hp
  constructor
  intro a b sq
  let right (n : ℕ) : A n ⟶ Y := colimit.ι F n ≫ b
  have hr (n : ℕ) : f n ≫ right (n + 1) = right n := by
    have e := colimit.w F (homOfLE (Nat.le_add_right n 1))
    change (Functor.ofSequence f).map _ ≫ colimit.ι F (n + 1) = colimit.ι F n at e
    rw [Functor.ofSequence_map_homOfLE_succ] at e
    exact ((Category.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ b) e))
  let H (n : ℕ) := {t : A n ⟶ X // t ≫ p = right n}
  letI lifts (n : ℕ) : HasLiftingProperty (f n) p := hf n p hp
  let liftSq (n : ℕ) (t : H n) : CommSq t.val (f n) p (right (n + 1)) :=
    ⟨t.property.trans (hr n).symm⟩
  let next (n : ℕ) (t : H n) : H (n + 1) := by
    exact ⟨(liftSq n t).lift, (liftSq n t).fac_right⟩
  have step (n : ℕ) (t : H n) : f n ≫ (next n t).val = t.val := by
    exact (liftSq n t).fac_left
  let top : ∀ n, H n := Nat.rec ⟨a, sq.w⟩ next
  let α : F ⟶ (Functor.const ℕ).obj X := NatTrans.ofSequence (fun n => (top n).val) (by
    intro n
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (step n (top n)).trans (Category.comp_id _).symm)
  refine ⟨⟨⟨colimit.desc F (Cocone.mk X α), ?_, ?_⟩⟩⟩
  · exact colimit.ι_desc _ _
  · apply colimit.hom_ext
    intro n
    rw [colimit.ι_desc_assoc]
    exact (top n).property




private abbrev rowIndex (n : ℕ) := op (SimplexCategory.mk n)
private abbrev outerId (n : ℕ) :
    (SSet.stdSimplex.{u}.obj (SimplexCategory.mk n)).obj (rowIndex n) :=
  ULift.up (𝟙 (SimplexCategory.mk n))

private lemma boundary_complement (n : ℕ)
    (s : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk n)).obj (rowIndex n)) :
    s ∈ (SSet.boundary.{u} n).obj (rowIndex n) ↔ s ≠ outerId n := by
  constructor
  · rintro h rfl
    exact SSet.stdSimplex.notMem_boundary n h
  · intro h
    by_contra he
    erw [SSet.mem_boundary_iff_notMem_range] at he
    haveI : Epi s.down := by
      erw [SimplexCategory.epi_iff_surjective]
      intro x
      by_contra hx
      exact he ⟨x, hx⟩
    exact h (ULift.ext _ _ (SimplexCategory.eq_id_of_epi s.down))

set_option maxHeartbeats 1200000 in
private lemma externalPushout_row_top {C : Type u} [SmallCategory C] (n : ℕ)
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q) :
    let po := Functor.PushoutObjObj.ofHasPushout (externalTensor (C := C)) (SSet.boundary.{u} n).ι g
    IsPushout g (rowCopowerPiece (outerId n) P ≫ po.inl.app (rowIndex n))
      (rowCopowerPiece (outerId n) Q) (po.ι.app (rowIndex n)) := by
  classical
  let m := rowIndex n
  let K : SSet.{u} := SSet.boundary.{u} n
  let L : SSet.{u} := SSet.stdSimplex.obj (SimplexCategory.mk n)
  let i : K ⟶ L := (SSet.boundary.{u} n).ι
  let po := Functor.PushoutObjObj.ofHasPushout (externalTensor (C := C)) i g
  let ev := (evaluation SimplexCategoryᵒᵖ (SimplicialPresheaf C)).obj m
  let hpo := po.isPushout.map ev
  let l (s : L.obj m) := rowCopowerPiece s P
  let r (t : K.obj m) := rowCopowerPiece t Q
  let z (s : L.obj m) := rowCopowerPiece s Q
  let v : L.obj m := outerId n
  let a := l v ≫ ev.map po.inl
  have left (s : L.obj m) : (l s ≫ ev.map po.inl) ≫ ev.map po.ι = g ≫ z s := by
    erw [Category.assoc, ← ev.map_comp, po.inl_ι]
    rfl
  have right (t : K.obj m) : (r t ≫ ev.map po.inr) ≫ ev.map po.ι = z (i.app m t) := by
    erw [Category.assoc, ← ev.map_comp, po.inr_ι]
    rfl
  have compat (t : K.obj m) : g ≫ r t ≫ ev.map po.inr =
      l (i.app m t) ≫ ev.map po.inl := by
    have e := congrArg (fun k => rowCopowerPiece t P ≫ ev.map k) po.isPushout.w
    simp only [Functor.map_comp, ← Category.assoc] at e
    have e₁ : rowCopowerPiece t P ≫ ev.map (((externalTensor (C := C)).map i).app P) =
        l (i.app m t) := rfl
    have e₂ : rowCopowerPiece t P ≫ ev.map (((externalTensor (C := C)).obj K).map g) =
        g ≫ r t := rfl
    erw [← Category.assoc, ← Category.assoc (rowCopowerPiece t P)
      (ev.map (((externalTensor (C := C)).obj K).map g)), e₁, e₂, Category.assoc] at e
    exact e.symm
  have casesL (s : L.obj m) : s = v ∨ ∃ t : K.obj m, i.app m t = s := by
    by_cases h : s = v
    · exact Or.inl h
    · exact Or.inr ⟨⟨s, (boundary_complement n s).mpr h⟩, rfl⟩
  change IsPushout g a (z v) (ev.map po.ι)
  have desc (c : PushoutCocone g a) : ∃ h : rowCopower (L.obj m) Q ⟶ c.pt,
      z v ≫ h = c.inl ∧ ev.map po.ι ≫ h = c.inr := by
    let family (s : L.obj m) : Q ⟶ c.pt :=
      if h : ∃ t : K.obj m, i.app m t = s then r h.choose ≫ ev.map po.inr ≫ c.inr
      else c.inl
    have fv : family v = c.inl := by
      have h : ¬ ∃ t : K.obj m, i.app m t = v := by
        rintro ⟨t, ht⟩
        exact (boundary_complement n t.val).mp t.property ht
      exact dif_neg h
    have ft (t : K.obj m) : family (i.app m t) = r t ≫ ev.map po.inr ≫ c.inr := by
      let h : ∃ t' : K.obj m, i.app m t' = i.app m t := ⟨t, rfl⟩
      have h' : h.choose = t := Subtype.ext h.choose_spec
      erw [show family (i.app m t) = r h.choose ≫ ev.map po.inr ≫ c.inr from dif_pos h, h']
    let d := rowCopowerDesc family
    have hd (s : L.obj m) : z s ≫ d = family s := rfl
    refine ⟨d, (hd v).trans fv, ?_⟩
    apply hpo.hom_ext
    · apply rowCopower_hom_ext
      intro s
      change l s ≫ ev.map po.inl ≫ ev.map po.ι ≫ d = l s ≫ ev.map po.inl ≫ c.inr
      erw [← Category.assoc, ← Category.assoc, left, Category.assoc, hd, ← Category.assoc]
      rcases casesL s with rfl | ⟨t, rfl⟩
      · erw [fv]
        exact c.condition
      · erw [ft, ← Category.assoc (r t), ← Category.assoc g, compat]
    · apply rowCopower_hom_ext
      intro t
      change r t ≫ ev.map po.inr ≫ ev.map po.ι ≫ d = r t ≫ ev.map po.inr ≫ c.inr
      erw [← Category.assoc, ← Category.assoc, right, hd, ft]
  apply IsPushout.mk' (left v).symm
  · intro T h k hl hr
    apply rowCopower_hom_ext
    intro s
    change z s ≫ h = z s ≫ k
    rcases casesL s with rfl | ⟨t, rfl⟩
    · exact hl
    · erw [← right, Category.assoc, hr, Category.assoc]
  · intro T x y h
    exact desc (PushoutCocone.mk x y h)


private lemma top_piece_iso {C : Type u} [SmallCategory C] (n : ℕ)
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q)
    {U : PresheafRows C}
    (a : (externalPushout (SSet.boundary.{u} n).ι g).left ⟶ U)
    (ha : IsIso (rowCopowerPiece (outerId n) P ≫
      ((Functor.PushoutObjObj.ofHasPushout (externalTensor (C := C))
        (SSet.boundary.{u} n).ι g).inl ≫ a).app (rowIndex n))) :
    IsIso (rowCopowerPiece (outerId n) Q ≫
      (pushout.inl (externalPushout (SSet.boundary.{u} n).ι g).hom a).app (rowIndex n)) := by
  let po := Functor.PushoutObjObj.ofHasPushout (externalTensor (C := C)) (SSet.boundary.{u} n).ι g
  let ev := (evaluation SimplexCategoryᵒᵖ (SimplicialPresheaf C)).obj (rowIndex n)
  have h := (externalPushout_row_top n g).paste_vert
    ((IsPushout.of_hasPushout po.ι a).map ev)
  refine h.flip.isIso_inr_of_isIso ?_
  erw [Category.assoc]
  exact ha


private def rowHom {C : Type u} [SmallCategory C] :
    (SimplicialPresheaf C)ᵒᵖ ⥤ PresheafRows C ⥤ SSet.{u} :=
  coyoneda ⋙ whiskeringRight SimplexCategoryᵒᵖ (SimplicialPresheaf C) (Type u)

private def rowCurry {C : Type u} [SmallCategory C]
    {P : SimplicialPresheaf C} {U : PresheafRows C} {K : SSet.{u}}
    (a : ((externalTensor (C := C)).obj K).obj P ⟶ U) :
    K ⟶ (rowHom.obj (op P)).obj U where
  app n := ↾fun s => rowCopowerPiece s P ≫ a.app n
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro s
    change rowCopowerPiece (K.map f s) P ≫ a.app m =
      (rowCopowerPiece s P ≫ a.app n) ≫ U.map f
    erw [Category.assoc, ← a.naturality, ← Category.assoc]
    rfl

private def rowUncurry {C : Type u} [SmallCategory C]
    {P : SimplicialPresheaf C} {U : PresheafRows C} {K : SSet.{u}}
    (a : K ⟶ (rowHom.obj (op P)).obj U) :
    ((externalTensor (C := C)).obj K).obj P ⟶ U where
  app n := rowCopowerDesc (fun s : K.obj n => a.app n s)
  naturality := by
    intro n m f
    apply rowCopower_hom_ext
    intro s
    change rowCopowerPiece (K.map f s) P ≫ rowCopowerDesc (fun t : K.obj m => a.app m t) =
      rowCopowerPiece s P ≫ rowCopowerDesc (fun t : K.obj n => a.app n t) ≫ U.map f
    erw [← Category.assoc, rowCopowerPiece_desc, rowCopowerPiece_desc]
    exact a.naturality_apply f s

private def rowHomAdj {C : Type u} [SmallCategory C] (P : SimplicialPresheaf C) :
    (externalTensor (C := C)).flip.obj P ⊣ rowHom.obj (op P) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K U =>
        { toFun := fun a => rowCurry (P := P) (K := K) a
          invFun := fun a => rowUncurry (P := P) (U := U) a
          left_inv := by
            intro a
            apply NatTrans.ext
            funext n
            apply rowCopower_hom_ext
            intro s
            rfl
          right_inv := by intro a; rfl }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }

private def rowHomAdjunction {C : Type u} [SmallCategory C] :
    ParametrizedAdjunction (externalTensor (C := C)).flip rowHom :=
  ParametrizedAdjunction.mk' rowHomAdj (by intros; rfl)

private noncomputable def rowHomGap {C : Type u} [SmallCategory C]
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q) {U V : PresheafRows C} (p : U ⟶ V) :=
  (Functor.PullbackObjObj.ofHasPullback (rowHom (C := C)) g p).π

private lemma rowHomGap_iff {C : Type u} [SmallCategory C]
    {K L : SSet.{u}} (i : K ⟶ L) {U V : PresheafRows C} (p : U ⟶ V)
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q) :
    HasLiftingProperty (externalPushout i g).hom p ↔ HasLiftingProperty i (rowHomGap g p) :=
  rowHomAdjunction.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (externalTensor (C := C)) i g).flip
    (Functor.PullbackObjObj.ofHasPullback _ g p)

private lemma small_boundary_step {A B : SSet.{u}} (i : A ⟶ B) (k : ℕ)
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : HasLiftingProperty (SSet.boundary.{u} k).ι p) :
    HasLiftingProperty (SSet.relativeCellComplexOfMono.r i k) p := by
  constructor
  intro a b₀ sq
  open SSet.relativeCellComplexOfMono in
  have core : ∃ f : (SSet.skeletonOfMono i (k + 1) : SSet.{u}) ⟶ X,
      r i k ≫ f = a ∧ f ≫ p = b₀ := by
    let I := Cell i k
    have hc (c : I) :
        CommSq (c.ιSigmaBoundary ≫ t i k ≫ a) (SSet.boundary.{u} k).ι
          p (c.ιSigmaStdSimplex ≫ b i k ≫ b₀) := by
      constructor
      simp only [Category.assoc, sq.w, ← w_assoc, ← c.ι_l_assoc]
    let filler (c : I) := (hc c).lift
    let po := isPushout i k
    let l' := Sigma.desc filler
    have he : t i k ≫ a = l i k ≫ l' := by
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaBoundary ≫ _ = c.ιSigmaBoundary ≫ _
      rw [c.ι_l_assoc]
      exact (hc c).fac_left.symm.trans
        (congrArg ((SSet.boundary.{u} k).ι ≫ ·) (Sigma.ι_desc filler c).symm)
    let f := po.desc a l' he
    refine ⟨f, po.inl_desc _ _ _, ?_⟩
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc]
      exact sq.w
    · rw [← Category.assoc, po.inr_desc]
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaStdSimplex ≫ Sigma.desc filler ≫ _ = _
      rw [Sigma.ι_desc_assoc]
      exact (hc c).fac_right
  obtain ⟨f, h₁, h₂⟩ := core
  exact ⟨⟨⟨f, h₁, h₂⟩⟩⟩

private lemma lift_small_boundary {X Y : SSet.{u}} (p : X ⟶ Y) (n : ℕ)
    (hp : ∀ k < n, HasLiftingProperty (SSet.boundary.{u} k).ι p)
    {B : SSet.{u}} [B.HasDimensionLT n] (b₀ : B ⟶ Y) :
    ∃ a : B ⟶ X, a ≫ p = b₀ := by
  let i := initial.to B
  let c := SSet.relativeCellComplexOfMono i
  have h (k : ℕ) (hk : k ≤ n) :
      ∃ a : c.F.obj k ⟶ X, a ≫ p = c.incl.app k ≫ b₀ := by
    induction k with
    | zero =>
      refine ⟨c.isoBot.hom ≫ initial.to X, ?_⟩
      rw [← cancel_epi c.isoBot.inv]
      exact initial.hom_ext _ _
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hk)
      let j : c.F.obj k ⟶ c.F.obj (k + 1) := SSet.relativeCellComplexOfMono.r i k
      have hj : HasLiftingProperty j p := by
        haveI := hp k hk
        exact small_boundary_step i k p (hp k hk)
      have e : j ≫ c.incl.app (k + 1) = c.incl.app k :=
        (c.incl.naturality (homOfLE (Nat.le_succ k))).trans (Category.comp_id _)
      have sq : CommSq a j p (c.incl.app (k + 1) ≫ b₀) :=
        ⟨by rw [← Category.assoc, e, ha]⟩
      exact ⟨sq.lift, sq.fac_right⟩
  have ht : SSet.skeletonOfMono i n = ⊤ := by
    rw [← top_le_iff, SSet.Subcomplex.le_iff_contains_nonDegenerate]
    intro d x _
    apply (SSet.mem_skeletonOfMono_obj_iff_of_nonDegenerate i x n).mpr
    exact Or.inr (B.dim_lt_of_nonDegenerate x n)
  have hi : IsIso (c.incl.app n) := by
    change IsIso (SSet.Subcomplex.ι (SSet.skeletonOfMono i n))
    rw [ht]
    exact (SSet.Subcomplex.topIso B).isIso_hom
  obtain ⟨a, ha⟩ := h n le_rfl
  exact ⟨inv (c.incl.app n) ≫ a, by rw [Category.assoc, ha, IsIso.inv_hom_id_assoc]⟩

private lemma rowHomGap_lift {C : Type u} [SmallCategory C] (n : ℕ)
    {U V : PresheafRows C} (p : U ⟶ V)
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q)
    (hl : ∀ k < n, HasLiftingProperty (externalPushout (SSet.boundary.{u} k).ι g).hom p)
    {K : SSet.{u}} [K.HasDimensionLT n] :
    HasLiftingProperty (((externalTensor (C := C)).obj K).map g) p := by
  let pb := Functor.PullbackObjObj.ofHasPullback (rowHom (C := C)) g p
  let e := rowHomAdjunction (C := C)
  have h (k : ℕ) (hk : k < n) : HasLiftingProperty (SSet.boundary.{u} k).ι pb.π :=
    (rowHomGap_iff _ _ _).mp (hl k hk)
  constructor
  intro a b sq
  let a' := (rowHomAdj P).homEquiv K U a
  let b' := (rowHomAdj Q).homEquiv K V b
  have he : a' ≫ (rowHom.obj (op P)).map p = b' ≫ (rowHom.map g.op).app V := by
    exact congrArg ((rowHomAdj P).homEquiv K V) sq.w
  let c := pb.isPullback.lift a' b' he
  obtain ⟨l, hl⟩ := lift_small_boundary pb.π n h c
  have ha := congrArg (· ≫ pb.fst) hl
  have hb := congrArg (· ≫ pb.snd) hl
  erw [Category.assoc, pb.π_fst, pb.isPullback.lift_fst] at ha
  erw [Category.assoc, pb.π_snd, pb.isPullback.lift_snd] at hb
  refine ⟨⟨⟨(rowHomAdj Q).homEquiv K U |>.symm l, ?_, ?_⟩⟩⟩
  · apply ((rowHomAdj P).homEquiv K U).injective
    exact ha
  · apply ((rowHomAdj Q).homEquiv K V).injective
    exact hb


private lemma outerHom_lifting {C : Type u} [SmallCategory C] (n : ℕ)
    {U V : PresheafRows C} (p : U ⟶ V)
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q)
    (hl : ∀ k < n, HasLiftingProperty g (externalGap (SSet.boundary.{u} k).ι p))
    {K : SSet.{u}} [K.HasDimensionLT n] :
    HasLiftingProperty g ((externalHom.obj (op K)).map p) :=
  (externalAdjunction.adj K).hasLiftingProperty_iff g p |>.mp
    (rowHomGap_lift n p g (fun k hk => (externalGap_hasLiftingProperty _ _ _).mpr (hl k hk)))

private lemma iso_of_all_lifts {D : Type v} [Category.{w} D] {P Q : D} (g : P ⟶ Q)
    (h : ∀ ⦃X Y : D⦄ (i : X ⟶ Y), HasLiftingProperty i g) : IsIso g := by
  haveI := h g
  let sq : CommSq (𝟙 P) g g (𝟙 Q) := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private noncomputable def outerEquiv {C : Type u} [SmallCategory C] (n : ℕ) :
    (externalHom (C := C)).obj (op (SSet.stdSimplex.obj (SimplexCategory.mk n))) ≅
      (evaluation SimplexCategoryᵒᵖ (SimplicialPresheaf C)).obj (rowIndex n) :=
  Adjunction.rightAdjointUniq (externalAdjunction.adj _) (outerSimplexAdjunction _)

private lemma outerHom_iso {C : Type u} [SmallCategory C] (n : ℕ)
    {U V : PresheafRows C} (p : U ⟶ V)
    (hp : IsIso (p.app (rowIndex n))) :
    IsIso ((externalHom.obj (op (SSet.stdSimplex.obj (SimplexCategory.mk n)))).map p) := by
  let e := outerEquiv (C := C) n
  let ev := (evaluation SimplexCategoryᵒᵖ (SimplicialPresheaf C)).obj (rowIndex n)
  haveI : IsIso (ev.map p) := hp
  haveI : IsIso (((externalHom.obj (op (SSet.stdSimplex.obj (SimplexCategory.mk n)))).map p) ≫
      e.hom.app V) := by
    rw [e.hom.naturality]
    exact inferInstanceAs (IsIso (e.hom.app U ≫ ev.map p))
  exact IsIso.of_isIso_comp_right _ (e.hom.app V)

private lemma outerBoundary_iso {C : Type u} [SmallCategory C] (n : ℕ)
    {U V : PresheafRows C} (p : U ⟶ V)
    (hp : ∀ k < n, IsIso (p.app (rowIndex k))) :
    IsIso ((externalHom.obj (op (SSet.boundary.{u} n : SSet.{u}))).map p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply iso_of_all_lifts
    intro A B g
    apply outerHom_lifting n p g
    intro k hk
    let i := (SSet.boundary.{u} k).ι
    let pb := Functor.PullbackObjObj.ofHasPullback (externalHom (C := C)) i p
    haveI := ih k hk (fun a ha => hp a (ha.trans hk))
    haveI : IsIso pb.snd := pb.isPullback.isIso_snd_of_isIso
    haveI : IsIso (pb.π ≫ pb.snd) := by
      rw [pb.π_snd]
      exact outerHom_iso k p (hp k hk)
    haveI : IsIso pb.π := IsIso.of_isIso_comp_right _ pb.snd
    exact inferInstanceAs (HasLiftingProperty g pb.π)


private lemma outerEquiv_app {C : Type u} [SmallCategory C] (n : ℕ)
    {U : PresheafRows C} {P : SimplicialPresheaf C}
    (a : ((externalTensor (C := C)).obj (SSet.stdSimplex.obj (SimplexCategory.mk n))).obj P ⟶ U) :
    (externalAdjunction.adj _).homEquiv P U a ≫ (outerEquiv n).hom.app U =
      rowCopowerPiece (outerId n) P ≫ a.app (rowIndex n) := by
  let L := SSet.stdSimplex.{u}.obj (SimplexCategory.mk n)
  let e := (externalAdjunction (C := C)).adj L
  let d := outerSimplexAdjunction (C := C) (rowIndex n)
  change e.homEquiv P U a ≫ (Adjunction.rightAdjointUniq e d).hom.app U = d.homEquiv P U a
  apply (d.homEquiv P U).symm.injective
  erw [d.homEquiv_naturality_left_symm, Adjunction.homEquiv_symm_rightAdjointUniq_hom_app,
    Equiv.symm_apply_apply]
  exact (e.homEquiv_counit _ _ _).symm.trans ((e.homEquiv P U).symm_apply_apply a)

private lemma top_adj_iso {C : Type u} [SmallCategory C] (n : ℕ)
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q)
    {U : PresheafRows C}
    (a : (externalPushout (SSet.boundary.{u} n).ι g).left ⟶ U)
    (ha : IsIso ((externalAdjunction.adj _).homEquiv P U
      ((Functor.PushoutObjObj.ofHasPushout (externalTensor (C := C))
        (SSet.boundary.{u} n).ι g).inl ≫ a))) :
    IsIso ((externalAdjunction.adj _).homEquiv Q _
      (pushout.inl (externalPushout (SSet.boundary.{u} n).ι g).hom a)) := by
  let l := pushout.inl (externalPushout (SSet.boundary.{u} n).ι g).hom a
  let z := (externalAdjunction.adj _).homEquiv Q _ l
  haveI : IsIso (z ≫ (outerEquiv (C := C) n).hom.app _) := by
    unfold z l
    erw [outerEquiv_app]
    apply top_piece_iso
    erw [← outerEquiv_app]
    infer_instance
  exact IsIso.of_isIso_comp_right z ((outerEquiv (C := C) n).hom.app _)


section
variable {A : Type*} [Category* A] {B : Type*} [Category* B] {D : Type*} [Category* D]
    {F : A ⥤ B ⥤ D} {H : Aᵒᵖ ⥤ D ⥤ B} (adj : ParametrizedAdjunction F H)
    {K L : A} {i : K ⟶ L} {U V : D} {p : U ⟶ V}

private lemma factorAdjSquare (pb : Functor.PullbackObjObj H i p)
    {Q : B} {g : (H.obj (op L)).obj U ⟶ Q} (po : Functor.PushoutObjObj F i g)
    (r : Q ⟶ pb.pt) (hr : g ≫ r = pb.π) :
    ∃ (a : po.pt ⟶ U) (b : (F.obj L).obj Q ⟶ V), CommSq a po.ι p b ∧
      (adj.adj L).homEquiv _ _ (po.inl ≫ a) = 𝟙 _ ∧
      (adj.adj K).homEquiv _ _ (po.inr ≫ a) = r ≫ pb.fst ∧
      (adj.adj L).homEquiv _ _ b = r ≫ pb.snd := by
  let x := ((adj.adj L).homEquiv _ U).symm (𝟙 ((H.obj (op L)).obj U))
  let y := ((adj.adj K).homEquiv Q U).symm (r ≫ pb.fst)
  let b := ((adj.adj L).homEquiv Q V).symm (r ≫ pb.snd)
  have hx : (adj.adj L).homEquiv _ _ x = 𝟙 _ := Equiv.apply_symm_apply _ _
  have hy : (adj.adj K).homEquiv _ _ y = r ≫ pb.fst := Equiv.apply_symm_apply _ _
  have hb : (adj.adj L).homEquiv _ _ b = r ≫ pb.snd := Equiv.apply_symm_apply _ _
  have e : (F.map i).app _ ≫ x = (F.obj K).map g ≫ y := by
    apply ((adj.adj K).homEquiv _ _).injective
    erw [adj.homEquiv_naturality_one, (adj.adj K).homEquiv_naturality_left, hx, hy,
      Category.id_comp, ← Category.assoc, hr, pb.π_fst]
  let a := po.isPushout.desc x y e
  have ex : po.inl ≫ a = x := po.isPushout.inl_desc _ _ _
  have ey : po.inr ≫ a = y := po.isPushout.inr_desc _ _ _
  refine ⟨a, b, ⟨?_⟩, by rw [ex, hx], by rw [ey, hy], hb⟩
  apply po.isPushout.hom_ext
  · rw [← Category.assoc, ex, ← Category.assoc, po.inl_ι]
    apply ((adj.adj L).homEquiv _ _).injective
    erw [(adj.adj L).homEquiv_naturality_right, hx, (adj.adj L).homEquiv_naturality_left g b,
      hb, Category.id_comp, ← Category.assoc, hr, pb.π_snd]
  · rw [← Category.assoc, ey, ← Category.assoc, po.inr_ι]
    apply ((adj.adj K).homEquiv _ _).injective
    erw [(adj.adj K).homEquiv_naturality_right, adj.homEquiv_naturality_one, hy, hb,
      Category.assoc, Category.assoc, pb.isPullback.w]
end


section
variable {A : Type*} [Category* A] {B : Type*} [Category* B] {D : Type*} [Category* D]
    {H : Aᵒᵖ ⥤ D ⥤ B} {K L : A} {i : K ⟶ L} {U U' V : D} {p : U ⟶ V} {q : U' ⟶ V}

private lemma transferGap (W : MorphismProperty B) [W.RespectsIso]
    (pb : Functor.PullbackObjObj H i p) (pb' : Functor.PullbackObjObj H i q)
    (j : U ⟶ U') (hj : j ≫ q = p) (hjK : IsIso ((H.obj (op K)).map j))
    {Q : B} (r : Q ⟶ pb.pt) (hr : W r)
    (z : Q ⟶ (H.obj (op L)).obj U') (hz : IsIso z)
    (hf : z ≫ (H.map i.op).app U' = r ≫ pb.fst ≫ (H.obj (op K)).map j)
    (hs : z ≫ (H.obj (op L)).map q = r ≫ pb.snd) : W pb'.π := by
  let T := H.obj (op K)
  have hp : IsPullback (pb.fst ≫ T.map j) pb.snd (T.map q) ((H.map i.op).app V) := by
    apply pb.isPullback.of_iso (Iso.refl _) (asIso (T.map j)) (Iso.refl _) (Iso.refl _)
    · simp
    · simp
    · change T.map p ≫ 𝟙 _ = T.map j ≫ T.map q
      rw [Category.comp_id, ← T.map_comp, hj]
    · simp
  let e := hp.isoIsPullback _ _ pb'.isPullback
  have e₁ : e.hom ≫ pb'.fst = pb.fst ≫ T.map j := IsPullback.isoIsPullback_hom_fst ..
  have e₂ : e.hom ≫ pb'.snd = pb.snd := IsPullback.isoIsPullback_hom_snd ..
  refine (W.arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk (asIso z) e ?_ :
    CategoryTheory.Arrow.mk r ≅ CategoryTheory.Arrow.mk pb'.π)).mp hr
  change z ≫ pb'.π = r ≫ e.hom
  apply pb'.isPullback.hom_ext
  · rw [Category.assoc, Category.assoc, pb'.π_fst, e₁]
    exact hf
  · rw [Category.assoc, Category.assoc, pb'.π_snd, e₂]
    exact hs

private lemma transferGapIso (W : MorphismProperty B) [W.RespectsIso]
    (pb : Functor.PullbackObjObj H i p) (pb' : Functor.PullbackObjObj H i q)
    (j : U ⟶ U') (hj : j ≫ q = p) (hjK : IsIso ((H.obj (op K)).map j))
    (hjL : IsIso ((H.obj (op L)).map j)) (hr : W pb.π) : W pb'.π := by
  apply transferGap W pb pb' j hj hjK pb.π hr _ hjL
  · rw [← Category.assoc, pb.π_fst, NatTrans.naturality]
  · rw [← Functor.map_comp, hj, pb.π_snd]
end


section
variable {A : Type*} [Category* A] {B : Type*} [Category* B] {D : Type*} [Category* D]
    {F : A ⥤ B ⥤ D} {H : Aᵒᵖ ⥤ D ⥤ B} (adj : ParametrizedAdjunction F H)
    {K L : A} {i : K ⟶ L} {U U' V : D} {p : U ⟶ V} {q : U' ⟶ V}

private lemma transferGapAttach (W : MorphismProperty B) [W.RespectsIso]
    (pb : Functor.PullbackObjObj H i p) (pb' : Functor.PullbackObjObj H i q)
    (j : U ⟶ U') (hj : j ≫ q = p) (hjK : IsIso ((H.obj (op K)).map j))
    {P Q : B} {g : P ⟶ Q} (po : Functor.PushoutObjObj F i g)
    (r : Q ⟶ pb.pt) (hr : W r)
    {a : po.pt ⟶ U} {b : (F.obj L).obj Q ⟶ V}
    (ha : (adj.adj K).homEquiv _ _ (po.inr ≫ a) = r ≫ pb.fst)
    (hb : (adj.adj L).homEquiv _ _ b = r ≫ pb.snd)
    (l : (F.obj L).obj Q ⟶ U') (hl : po.ι ≫ l = a ≫ j) (hlq : l ≫ q = b)
    (hz : IsIso ((adj.adj L).homEquiv _ _ l)) : W pb'.π := by
  apply transferGap W pb pb' j hj hjK r hr _ hz
  · erw [← adj.homEquiv_naturality_one, ← po.inr_ι, Category.assoc, hl,
      ← Category.assoc, (adj.adj K).homEquiv_naturality_right, ha, Category.assoc]
  · erw [← (adj.adj L).homEquiv_naturality_right, hlq, hb]
end


private lemma gap_weak {C : Type u} [SmallCategory C]
    (M : ModelCategory (SimplicialPresheaf C)) {U V : PresheafRows C} (p : U ⟶ V)
    (n : ℕ) (h : modelWeak M (p.app (rowIndex n)))
    (hl : ∀ k < n, @trivialFibrations _ _ M.categoryWithFibrations M.categoryWithWeakEquivalences
      _ _ (externalGap (SSet.boundary.{u} k).ι p)) :
    modelWeak M (externalGap (SSet.boundary.{u} n).ι p) := by
  letI := M
  let S := SimplicialPresheaf C
  let K : SSet.{u} := SSet.boundary n
  let L := SSet.stdSimplex.{u}.obj (SimplexCategory.mk n)
  let i := (SSet.boundary.{u} n).ι
  let pb := Functor.PullbackObjObj.ofHasPullback (externalHom (C := C)) i p
  have hb : trivialFibrations (SimplicialPresheaf C) ((externalHom.obj (op K)).map p) := by
    rw [← rlp_eq_of_wfs (cofibrations (SimplicialPresheaf C)) (trivialFibrations _)]
    intro P Q g hg
    apply outerHom_lifting n p g
    intro k hk
    exact hasLiftingProperty_of_wfs g _ hg (hl k hk)
  have hs : trivialFibrations (SimplicialPresheaf C) pb.snd :=
    (trivialFibrations _).of_isPullback pb.isPullback hb
  apply of_postcomp (weakEquivalences (SimplicialPresheaf C)) pb.π pb.snd hs.2
  rw [pb.π_snd]
  let e := outerEquiv (C := C) n
  apply of_postcomp (weakEquivalences (SimplicialPresheaf C)) _ (e.hom.app V)
    ((weakEquivalences _).of_isIso _)
  erw [e.hom.naturality]
  exact RespectsIso.precomp (weakEquivalences (SimplicialPresheaf C)) _ _ h

private lemma gap_unchanged {C : Type u} [SmallCategory C]
    (M : ModelCategory (SimplicialPresheaf C)) {U U' V : PresheafRows C}
    (p : U ⟶ V) (q : U' ⟶ V) (j : U ⟶ U') (hj : j ≫ q = p) (n : ℕ)
    (hi : ∀ k ≤ n, IsIso (j.app (rowIndex k)))
    (h : @trivialFibrations _ _ M.categoryWithFibrations M.categoryWithWeakEquivalences
      _ _ (externalGap (SSet.boundary.{u} n).ι p)) :
    @trivialFibrations _ _ M.categoryWithFibrations M.categoryWithWeakEquivalences
      _ _ (externalGap (SSet.boundary.{u} n).ι q) := by
  letI := M
  let i := (SSet.boundary.{u} n).ι
  exact transferGapIso (trivialFibrations (SimplicialPresheaf C))
    (Functor.PullbackObjObj.ofHasPullback externalHom i p)
    (Functor.PullbackObjObj.ofHasPullback externalHom i q) j hj
    (outerBoundary_iso n j (fun k hk => hi k hk.le)) (outerHom_iso n j (hi n le_rfl)) h


private structure RowStage {C : Type u} [SmallCategory C] (M : ModelCategory (SimplicialPresheaf C))
    (V : PresheafRows C) (n : ℕ) where
  src : PresheafRows C
  proj : src ⟶ V
  weak : ∀ m, modelWeak M (proj.app m)
  gap : ∀ k < n, @trivialFibrations _ _ M.categoryWithFibrations M.categoryWithWeakEquivalences
    _ _ (externalGap (SSet.boundary.{u} k).ι proj)

private structure RowStep {C : Type u} [SmallCategory C] {M : ModelCategory (SimplicialPresheaf C)}
    {V : PresheafRows C} {n : ℕ} (s : RowStage M V n) where
  nextStage : RowStage M V (n+1)
  incl : s.src ⟶ nextStage.src
  fac : incl ≫ nextStage.proj = s.proj
  lower : ∀ k < n, IsIso (incl.app (rowIndex k))
  diag : @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences
    _ _ (presheafDiagonal.map incl)

set_option maxHeartbeats 1500000 in
private lemma rowStep_exists {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (M : ModelCategory (SimplicialPresheaf C)) (hM : IsLocalProjective J M)
    {V : PresheafRows C} {n : ℕ} (s : RowStage M V n) : Nonempty (RowStep s) := by
  letI := M
  let i := (SSet.boundary.{u} n).ι
  let p := s.proj
  let pb := Functor.PullbackObjObj.ofHasPullback (externalHom (C := C)) i p
  let d := factorizationData (trivialCofibrations (SimplicialPresheaf C)) (fibrations _) pb.π
  have ht : trivialFibrations (SimplicialPresheaf C) d.p := by
    refine ⟨d.hp, of_precomp (weakEquivalences (SimplicialPresheaf C)) d.i d.p d.hi.2 ?_⟩
    rw [d.fac]
    exact gap_weak M p n (s.weak _) s.gap
  let po := Functor.PushoutObjObj.ofHasPushout (externalTensor (C := C)) i d.i
  obtain ⟨a, b, sq, ex, ey, eb⟩ := factorAdjSquare externalAdjunction pb po d.p d.fac
  let j := pushout.inr po.ι a
  let l := pushout.inl po.ι a
  let q := pushout.desc b p sq.w.symm
  have hj : j ≫ q = p := pushout.inr_desc _ _ _
  have hi (k : ℕ) (hk : k < n) : IsIso (j.app (rowIndex k)) :=
    attachExterior_isIso_below d.i hk a
  have hw (m : SimplexCategoryᵒᵖ) : modelWeak M (q.app m) := by
    apply of_precomp (weakEquivalences (SimplicialPresheaf C)) (j.app m) _
      (attachExterior_row_trivialCofibration M i d.i d.hi a m).2
    rw [← NatTrans.comp_app, hj]
    exact s.weak m
  refine ⟨⟨⟨_, q, hw, ?_⟩, j, hj, hi, attachExterior_diagonal_trivialCofibration J M hM i d.i d.hi a⟩⟩
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | heq
  · exact gap_unchanged M p q j hj k (fun t ht => hi t (ht.trans_lt h)) (s.gap k h)
  · subst k
    have hz := top_adj_iso n d.i a (by erw [ex]; infer_instance)
    exact transferGapAttach externalAdjunction (trivialFibrations (SimplicialPresheaf C)) pb
      (Functor.PullbackObjObj.ofHasPullback externalHom i q) j hj (outerBoundary_iso n j hi)
      po d.p ht ey eb l pushout.condition (pushout.inl_desc _ _ _) hz


set_option maxHeartbeats 1500000 in
private lemma factorRows {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (M : ModelCategory (SimplicialPresheaf C)) (hM : IsLocalProjective J M)
    {U V : PresheafRows C} (p : U ⟶ V) (h : ∀ m, modelWeak M (p.app m)) :
    ∃ (T : PresheafRows C) (j : U ⟶ T) (q : T ⟶ V), j ≫ q = p ∧
      @trivialCofibrations _ _ M.categoryWithCofibrations M.categoryWithWeakEquivalences
        _ _ (presheafDiagonal.map j) ∧
      ∀ n, @trivialFibrations _ _ M.categoryWithFibrations M.categoryWithWeakEquivalences
        _ _ (externalGap (SSet.boundary.{u} n).ι q) := by
  letI := M
  let nextRow {n : ℕ} (s : RowStage M V n) : RowStep s :=
    Classical.choice (rowStep_exists J M hM s)
  let S : ∀ n, RowStage M V n := Nat.rec (motive := fun n => RowStage M V n) ⟨U, p, h, fun k hk => (Nat.not_lt_zero _ hk).elim⟩
    (fun _ s => (nextRow s).nextStage)
  let m (n : ℕ) : (S n).src ⟶ (S (n + 1)).src := (nextRow (S n)).incl
  let D := Functor.ofSequence m
  let t : D ⟶ (Functor.const ℕ).obj V :=
    NatTrans.ofSequence (fun n => (S n).proj) (by
      intro n
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact (nextRow (S n)).fac.trans (Category.comp_id _).symm)
  let q := colimit.desc D (Cocone.mk V t)
  have hq (n : ℕ) : colimit.ι D n ≫ q = (S n).proj := colimit.ι_desc _ _
  refine ⟨colimit D, colimit.ι D 0, q, hq 0, ?_, ?_⟩
  · let F := presheafDiagonal (C := C)
    letI : F.IsLeftAdjoint := presheafDiagonalAdjunction.isLeftAdjoint
    erw [← fibrations_llp]
    let W := (fibrations (SimplicialPresheaf C)).llp
    apply W.transfiniteCompositionsOfShape_le ℕ
    exact ⟨{
      F := D ⋙ F
      isoBot := Iso.refl _
      incl := (F.mapCocone (colimit.cocone D)).ι
      isColimit := isColimitOfPreserves F (colimit.isColimit D)
      fac := Category.id_comp _
      map_mem := fun n _ => by
        change W (F.map ((Functor.ofSequence m).map (homOfLE (Nat.le_add_right n 1))))
        rw [Functor.ofSequence_map_homOfLE_succ]
        change (fibrations (SimplicialPresheaf C)).llp (F.map (m n))
        erw [fibrations_llp]
        exact (nextRow (S n)).diag }⟩
  · intro n
    refine gap_unchanged M (S (n+1)).proj q (colimit.ι D (n+1)) (hq _) n ?_
      ((S (n+1)).gap n (Nat.lt_succ_self n))
    intro k hk
    let E := (evaluation SimplexCategoryᵒᵖ (SimplicialPresheaf C)).obj (rowIndex k)
    apply sequence_stabilizes (D ⋙ E) (n+1) (isColimitOfPreserves E (colimit.isColimit D))
    intro l hl
    change IsIso (E.map ((Functor.ofSequence m).map _))
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (nextRow (S l)).lower k ((Nat.lt_succ_of_le hk).trans_le hl)


private lemma row_gap_mono_lifts {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {U V : PresheafRows C} (q : U ⟶ V)
    (h : ∀ n, @trivialFibrations _ _ M.categoryWithFibrations M.categoryWithWeakEquivalences
        _ _ (externalGap (SSet.boundary.{u} n).ι q))
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q) (hg : projectiveCofibrations C g) :
    HasLiftingProperty i (rowHomGap g q) := by
  letI := M
  have hc : cofibrations (SimplicialPresheaf C) g := by
    change modelCof M g
    rw [hM.2]
    exact hg
  have hp : SSet.modelCategoryQuillen.I.rlp (rowHomGap g q) := by
    rintro A B _ ⟨n⟩
    apply (rowHomGap_iff _ _ _).mp
    apply (externalGap_hasLiftingProperty _ _ _).mpr
    exact hasLiftingProperty_of_wfs _ _ hc (h n)
  rw [← SSet.rlp_monomorphisms] at hp
  exact hp _ inferInstance

private lemma rectangular_extension {C : Type u} [SmallCategory C]
    {U V : PresheafRows C} (q : U ⟶ V)
    {K L : SSet.{u}} (i : K ⟶ L)
    {P Q : SimplicialPresheaf C} (g : P ⟶ Q)
    (hl : HasLiftingProperty i (rowHomGap g q))
    (a : K ⟶ (rowHom.obj (op Q)).obj U)
    (b : L ⟶ (rowHom.obj (op P)).obj U)
    (c : L ⟶ (rowHom.obj (op Q)).obj V)
    (hab : a ≫ (rowHom.map g.op).app U = i ≫ b)
    (hac : a ≫ (rowHom.obj (op Q)).map q = i ≫ c)
    (hbc : b ≫ (rowHom.obj (op P)).map q = c ≫ (rowHom.map g.op).app V) :
    ∃ t : L ⟶ (rowHom.obj (op Q)).obj U, i ≫ t = a ∧
      t ≫ (rowHom.map g.op).app U = b ∧ t ≫ (rowHom.obj (op Q)).map q = c := by
  let pb := Functor.PullbackObjObj.ofHasPullback (rowHom (C := C)) g q
  let d := pb.isPullback.lift b c hbc
  have sq : CommSq a i pb.π d := by
    constructor
    apply pb.isPullback.hom_ext
    · rw [Category.assoc, pb.π_fst, hab, Category.assoc]
      exact congrArg (i ≫ ·) (pb.isPullback.lift_fst _ _ _).symm
    · rw [Category.assoc, pb.π_snd, hac, Category.assoc]
      exact congrArg (i ≫ ·) (pb.isPullback.lift_snd _ _ _).symm
  haveI : HasLiftingProperty i pb.π := hl
  refine ⟨sq.lift, sq.fac_left, ?_, ?_⟩
  · rw [← pb.π_fst, ← Category.assoc, sq.fac_right]
    exact pb.isPullback.lift_fst _ _ _
  · rw [← pb.π_snd, ← Category.assoc, sq.fac_right]
    exact pb.isPullback.lift_snd _ _ _

-- First fill one horizontal strip, then fill the rest with that strip prescribed.
-- Both problems involve one fewer rectangle.
private lemma finite_rectangle_extension {P I : Type*}
    (H V : Set P → Prop)
    (hu : ∀ a b, H a → H b → H (a ∪ b))
    (hi : ∀ a b, H a → H b → H (a ∩ b))
    (vu : ∀ a b, V a → V b → V (a ∪ b))
    (E : Set P → Set P → Prop)
    (glue : ∀ A B D, E (A ∩ B) B → E (A ∪ B) D → E A D)
    (base : ∀ s t x y, H s → V t → H x → V y → E ((x ∪ y) ∩ (s ∩ t)) (s ∩ t))
    (a b : I → Set P) (ha : ∀ i, H (a i)) (hb : ∀ i, V (b i)) (F : Finset I)
    (s t x y : Set P) (hs : H s) (ht : V t) (hx : H x) (hy : V y) :
    E (((x ∪ y) ∪ {z | ∃ i ∈ F, z ∈ a i ∧ z ∈ b i}) ∩ (s ∩ t)) (s ∩ t) := by
  classical
  induction F using Finset.induction_on generalizing s x y with
  | empty => simpa using base s t x y hs ht hx hy
  | @insert i F _ ih =>
    let R := {z | ∃ j ∈ F, z ∈ a j ∧ z ∈ b j}
    have e : {z | ∃ j ∈ insert i F, z ∈ a j ∧ z ∈ b j} = (a i ∩ b i) ∪ R := by
      ext z
      simp only [Set.mem_setOf_eq, Finset.mem_insert, Set.mem_union, Set.mem_inter_iff, R]
      constructor
      · rintro ⟨j, rfl | h, hj⟩
        · exact Or.inl hj
        · exact Or.inr ⟨j, h, hj⟩
      · rintro (h | ⟨j, h, hj⟩)
        · exact ⟨i, Or.inl rfl, h⟩
        · exact ⟨j, Or.inr h, hj⟩
    rw [e]
    apply glue _ ((s ∩ a i) ∩ t)
    · have he : (((x ∪ y) ∪ ((a i ∩ b i) ∪ R)) ∩ (s ∩ t)) ∩ ((s ∩ a i) ∩ t) =
          ((x ∪ (y ∪ b i)) ∪ R) ∩ ((s ∩ a i) ∩ t) := by
        ext z
        simp only [Set.mem_union, Set.mem_inter_iff]
        tauto
      rw [he]
      exact ih (s ∩ a i) x (y ∪ b i) (hi _ _ hs (ha i)) hx (vu _ _ hy (hb i))
    · have he : (((x ∪ y) ∪ ((a i ∩ b i) ∪ R)) ∩ (s ∩ t)) ∪ ((s ∩ a i) ∩ t) =
          (((x ∪ a i) ∪ y) ∪ R) ∩ (s ∩ t) := by
        ext z
        simp only [Set.mem_union, Set.mem_inter_iff]
        tauto
      rw [he]
      exact ih s (x ∪ a i) y hs (hu _ _ hx (ha i)) hy


private abbrev BiIndex (K L : SSet.{u}) :=
  Σ n m : SimplexCategoryᵒᵖ, K.obj n × L.obj m

private def BiClosed {K L : SSet.{u}} (A : Set (BiIndex K L)) : Prop :=
  ∀ {n m n' m' : SimplexCategoryᵒᵖ} (f : n ⟶ n') (g : m ⟶ m')
    (x : K.obj n) (y : L.obj m), (⟨n, m, x, y⟩ : BiIndex K L) ∈ A →
      (⟨n', m', K.map f x, L.map g y⟩ : BiIndex K L) ∈ A

private structure BiSection {C : Type u} [SmallCategory C] {K L : SSet.{u}}
    (U : PresheafRows C) (X : Cᵒᵖ) (A : Set (BiIndex K L)) where
  val : ∀ {n m} (x : K.obj n) (y : L.obj m), (⟨n, m, x, y⟩ : BiIndex K L) ∈ A →
    ((U.obj n).obj X).obj m
  natural : ∀ {n m n' m' : SimplexCategoryᵒᵖ} (f : n ⟶ n') (g : m ⟶ m') (x : K.obj n)
    (y : L.obj m) (hx : (⟨n, m, x, y⟩ : BiIndex K L) ∈ A)
    (hy : (⟨n', m', K.map f x, L.map g y⟩ : BiIndex K L) ∈ A),
    val (K.map f x) (L.map g y) hy = ((U.obj n').obj X).map g
      (((U.map f).app X).app m (val x y hx))

section
variable {C : Type u} [SmallCategory C] {K L : SSet.{u}} {U V : PresheafRows C}
    {X : Cᵒᵖ} {A B D : Set (BiIndex K L)}

private def biOver (q : U ⟶ V) (t : BiSection V X (Set.univ : Set (BiIndex K L)))
    (a : BiSection U X A) : Prop :=
  ∀ {n m} (x : K.obj n) (y : L.obj m) h, ((q.app n).app X).app m (a.val x y h) =
    t.val x y (Set.mem_univ _)

private def biAgrees (a : BiSection U X A) (b : BiSection U X B) : Prop :=
  ∀ {n m} (x : K.obj n) (y : L.obj m) h h', a.val x y h = b.val x y h'

private def BiExtends (q : U ⟶ V) (t : BiSection V X (Set.univ : Set (BiIndex K L)))
    (A B : Set (BiIndex K L)) : Prop :=
  BiClosed B ∧ A ⊆ B ∧ (BiClosed A → ∀ a : BiSection U X A, biOver q t a →
    ∃ b : BiSection U X B, biOver q t b ∧ biAgrees a b)

private def biRes (a : BiSection U X A) (h : B ⊆ A) : BiSection U X B where
  val x y hx := a.val x y (h hx)
  natural f g x y hx hy := a.natural f g x y (h hx) (h hy)

private noncomputable def biGlue (ha : BiClosed A) (hb : BiClosed B)
    (a : BiSection U X A) (b : BiSection U X B) (he : biAgrees a b) :
    BiSection U X (A ∪ B) := by
  classical
  let val {n m} (x : K.obj n) (y : L.obj m)
      (h : (⟨n, m, x, y⟩ : BiIndex K L) ∈ A ∪ B) :=
    if h' : (⟨n, m, x, y⟩ : BiIndex K L) ∈ A then a.val x y h'
    else b.val x y (Or.resolve_left h h')
  have hval {n m} (x : K.obj n) (y : L.obj m) h (h' : (⟨n, m, x, y⟩ : BiIndex K L) ∈ B) :
      val x y h = b.val x y h' := by
    unfold val
    split
    · exact he x y _ _
    · rfl
  refine ⟨@val, ?_⟩
  intro n m n' m' f g x y hx hy
  rcases hx with hx | hx
  · dsimp only [val]
    rw [dif_pos hx, dif_pos (ha f g x y hx)]
    exact a.natural f g x y _ _
  · rw [hval x y (Or.inr hx) hx, hval (K.map f x) (L.map g y) hy (hb f g x y hx)]
    exact b.natural f g x y hx (hb f g x y hx)
end


private lemma biExtends_glue {C : Type u} [SmallCategory C] {K L : SSet.{u}}
    {U V : PresheafRows C} {X : Cᵒᵖ} (q : U ⟶ V)
    (t : BiSection V X (Set.univ : Set (BiIndex K L))) (A B D : Set (BiIndex K L))
    (h₁ : BiExtends q t (A ∩ B) B) (h₂ : BiExtends q t (A ∪ B) D) :
    BiExtends q t A D := by
  classical
  refine ⟨h₂.1, fun _ hx => h₂.2.1 (Or.inl hx), ?_⟩
  intro ha a ea
  let a' := biRes (B := A ∩ B) a Set.inter_subset_left
  have hi : BiClosed (A ∩ B) :=
    fun f g x y h => ⟨ha f g x y h.1, h₁.1 f g x y h.2⟩
  have hu : BiClosed (A ∪ B) := fun f g x y h =>
    Or.imp (ha f g x y) (h₁.1 f g x y) h
  obtain ⟨b, eb, he⟩ := h₁.2.2 hi a' (fun x y h => ea x y h.1)
  have he' : biAgrees a b := fun x y h h' => he x y ⟨h, h'⟩ h'
  let c := biGlue ha h₁.1 a b he'
  have ec : biOver q t c := by
    intro n m x y h
    dsimp only [c, biGlue]
    split
    · exact ea x y _
    · exact eb x y _
  obtain ⟨d, ed, hd⟩ := h₂.2.2 hu c ec
  refine ⟨d, ed, ?_⟩
  intro n m x y h h'
  refine Eq.trans ?_ (hd x y (Or.inl h) h')
  dsimp only [c, biGlue]
  rw [dif_pos h]


section
variable {C : Type u} [SmallCategory C] {K L : SSet.{u}} {U V : PresheafRows C}
    {X : C} {A : Set (BiIndex K L)}

private abbrev biHom (U : PresheafRows C) (X : C) (K L : SSet.{u}) :=
  K ⟶ (rowHom.obj (op ((representableTensor X).obj L))).obj U

private def biEval (a : biHom U X K L) {n m} (x : K.obj n) (y : L.obj m) :
    ((U.obj n).obj (op X)).obj m :=
  (((representableTensorAdjunction X).homEquiv L (U.obj n) (a.app n x)).app m y)

private lemma biHom_ext {a b : biHom U X K L}
    (h : ∀ {n m} (x : K.obj n) (y : L.obj m), biEval a x y = biEval b x y) :
    a = b := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply ((representableTensorAdjunction X).homEquiv L (U.obj n)).injective
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  exact fun y => h x y

private lemma biNat (a : BiSection U (op X) A) {n m n' m'}
    (f : n ⟶ n') (g : m ⟶ m') (x : K.obj n) (y : L.obj m)
    (x' : K.obj n') (y' : L.obj m')
    (h : (⟨n,m,x,y⟩ : BiIndex K L) ∈ A) (h' : (⟨n',m',x',y'⟩ : BiIndex K L) ∈ A)
    (e : K.map f x = x') (e' : L.map g y = y') :
    a.val x' y' h' = ((U.obj n').obj (op X)).map g
      (((U.map f).app (op X)).app m (a.val x y h)) := by
  subst x' y'
  exact a.natural f g x y h h'

private def biSlice (a : BiSection U (op X) A) (S : K.Subcomplex) (T : L.Subcomplex)
    (h : ∀ {n m} (x : S.obj n) (y : T.obj m), (⟨n, m, x.val, y.val⟩ : BiIndex K L) ∈ A)
    {n} (x : S.obj n) : (T : SSet.{u}) ⟶ (U.obj n).obj (op X) where
  app m := ↾fun y => a.val x.val y.val (h x y)
  naturality := by
    intro m m' g
    apply ConcreteCategory.hom_ext
    intro y
    have e := biNat a (𝟙 n) g x.val y.val x.val (L.map g y.val) (h x y)
      (h x ((T : SSet.{u}).map g y)) (by rw [K.map_id]; rfl) rfl
    erw [U.map_id n] at e
    exact e

private def biEncode (a : BiSection U (op X) A) (S : K.Subcomplex) (T : L.Subcomplex)
    (h : ∀ {n m} (x : S.obj n) (y : T.obj m), (⟨n, m, x.val, y.val⟩ : BiIndex K L) ∈ A) :
    biHom U X S T where
  app n := ↾fun x => ((representableTensorAdjunction X).homEquiv T (U.obj n)).symm
    (biSlice a S T h x)
  naturality := by
    intro n n' f
    apply ConcreteCategory.hom_ext
    intro x
    let adj := representableTensorAdjunction X
    change (adj.homEquiv T (U.obj n')).symm (biSlice a S T h ((S : SSet.{u}).map f x)) =
      (adj.homEquiv T (U.obj n)).symm (biSlice a S T h x) ≫ U.map f
    rw [← adj.homEquiv_naturality_right_symm]
    apply Equiv.congr_arg
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro y
    have e := biNat a f (𝟙 m) x.val y.val (K.map f x.val) y.val (h x y)
      (h ((S : SSet.{u}).map f x) y) rfl (by rw [L.map_id]; rfl)
    erw [((U.obj n').obj (op X)).map_id m] at e
    exact e

private lemma biEval_encode (a : BiSection U (op X) A) (S : K.Subcomplex) (T : L.Subcomplex)
    (h : ∀ {n m} (x : S.obj n) (y : T.obj m), (⟨n, m, x.val, y.val⟩ : BiIndex K L) ∈ A)
    {n m} (x : S.obj n) (y : T.obj m) :
    biEval (biEncode a S T h) x y = a.val x.val y.val (h x y) := by
  let e := (representableTensorAdjunction X).homEquiv T (U.obj n)
  change (e (e.symm (biSlice a S T h x))).app m y = _
  rw [Equiv.apply_symm_apply]
  rfl

private lemma biEval_natural (a : biHom U X K L)
    {n m n' m' : SimplexCategoryᵒᵖ} (f : n ⟶ n') (g : m ⟶ m')
    (x : K.obj n) (y : L.obj m) :
    biEval a (K.map f x) (L.map g y) =
      ((U.obj n').obj (op X)).map g (((U.map f).app (op X)).app m (biEval a x y)) := by
  let adj := representableTensorAdjunction X
  have h : (a.app n' (K.map f x) : (representableTensor X).obj L ⟶ U.obj n') =
      a.app n x ≫ U.map f := a.naturality_apply f x
  unfold biEval
  rw [h]
  erw [(representableTensorAdjunction X).homEquiv_naturality_right (a.app n x) (U.map f)]
  exact ((adj.homEquiv L (U.obj n) (a.app n x)) ≫ (U.map f).app (op X)).naturality_apply g y

private def biH (L : SSet.{u}) (S : K.Subcomplex) : Set (BiIndex K L) :=
  {z | z.2.2.1 ∈ S.obj z.1}

private def biV (K : SSet.{u}) (T : L.Subcomplex) : Set (BiIndex K L) :=
  {z | z.2.2.2 ∈ T.obj z.2.1}

private def biDecode (S : K.Subcomplex) (T : L.Subcomplex) (a : biHom U X S T) :
    BiSection U (op X) (biH L S ∩ biV K T) where
  val x y h := biEval a ⟨x,h.1⟩ ⟨y,h.2⟩
  natural f g x y h _ := biEval_natural a f g ⟨x,h.1⟩ ⟨y,h.2⟩


private def RectLifts (q : U ⟶ V) (X : C) : Prop :=
  ∀ {K₁ K₂ L₁ L₂ : SSet.{u}} (i : K₁ ⟶ K₂) [Mono i] (j : L₁ ⟶ L₂) [Mono j],
    HasLiftingProperty i (rowHomGap ((representableTensor X).map j) q)

private lemma biH_closed (S : K.Subcomplex) : BiClosed (biH L S) := by
  intro n m n' m' f g x y h
  exact (((S : SSet.{u}).map f ⟨x,h⟩)).property

private lemma biV_closed (T : L.Subcomplex) : BiClosed (biV K T) := by
  intro n m n' m' f g x y h
  exact (((T : SSet.{u}).map g ⟨y,h⟩)).property

set_option maxHeartbeats 1200000 in
private lemma biExtends_base (q : U ⟶ V) (hl : RectLifts q X)
    (t : BiSection V (op X) (Set.univ : Set (BiIndex K L)))
    (S : K.Subcomplex) (T : L.Subcomplex) (R : K.Subcomplex) (W : L.Subcomplex) :
    BiExtends q t ((biH L R ∪ biV K W) ∩ (biH L S ∩ biV K T)) (biH L S ∩ biV K T) := by
  refine ⟨fun f g x y h => ⟨biH_closed S f g x y h.1, biV_closed T f g x y h.2⟩,
    Set.inter_subset_right, ?_⟩
  intro _ a ea
  let D := S ⊓ R
  let E := T ⊓ W
  let i := SSet.Subcomplex.homOfLE (show D ≤ S from inf_le_left)
  let j := SSet.Subcomplex.homOfLE (show E ≤ T from inf_le_left)
  let P := (representableTensor X).obj E
  let Q := (representableTensor X).obj T
  let g : P ⟶ Q := (representableTensor X).map j
  let a₁ := biEncode a D T (fun x y => ⟨Or.inl x.property.2,x.property.1,y.property⟩)
  let a₂ := biEncode a S E (fun x y => ⟨Or.inr y.property.2,x.property,y.property.1⟩)
  let c := biEncode t S T (fun _ _ => Set.mem_univ _)
  have e₁ : a₁ ≫ (rowHom.map g.op).app U = i ≫ a₂ := by
    apply biHom_ext (X := X) (K := (D : SSet.{u})) (L := (E : SSet.{u})) (U := U)
    intro n m x y
    change biEval a₁ x (j.app m y) = biEval a₂ (i.app n x) y
    unfold a₁ a₂
    erw [biEval_encode]
  have e₂ : a₁ ≫ (rowHom.obj (op Q)).map q = i ≫ c := by
    apply biHom_ext (X := X) (K := (D : SSet.{u})) (L := (T : SSet.{u})) (U := V)
    intro n m x y
    change ((q.app n).app (op X)).app m (biEval a₁ x y) = biEval c (i.app n x) y
    unfold a₁ c
    erw [biEval_encode, biEval_encode]
    exact ea _ _ _
  have e₃ : a₂ ≫ (rowHom.obj (op P)).map q = c ≫ (rowHom.map g.op).app V := by
    apply biHom_ext (X := X) (K := (S : SSet.{u})) (L := (E : SSet.{u})) (U := V)
    intro n m x y
    change ((q.app n).app (op X)).app m (biEval a₂ x y) = biEval c x (j.app m y)
    unfold a₂ c
    erw [biEval_encode, biEval_encode]
    exact ea _ _ _
  obtain ⟨d,hd₁,hd₂,hd₃⟩ := rectangular_extension q i g (hl i j) a₁ a₂ c e₁ e₂ e₃
  refine ⟨biDecode S T d, ?_, ?_⟩
  · intro n m x y h
    have e := congrArg (fun z : biHom V X S T =>
      biEval z (n := n) (m := m) ⟨x,h.1⟩ ⟨y,h.2⟩) hd₃
    exact e.trans (biEval_encode t S T _ _ _)
  · intro n m x y h h'
    rcases h.1 with hx | hy
    · have e := congrArg (fun z : biHom U X D T =>
        biEval z (n := n) (m := m) ⟨x,h'.1,hx⟩ ⟨y,h'.2⟩) hd₁
      exact (e.trans (biEval_encode a D T _ _ _)).symm
    · have e := congrArg (fun z : biHom U X S E =>
        biEval z (n := n) (m := m) ⟨x,h'.1⟩ ⟨y,h'.2,hy⟩) hd₂
      exact (e.trans (biEval_encode a S E _ _ _)).symm


private def biUnion {I : Type} (S : I → K.Subcomplex) (T : I → L.Subcomplex) :
    Set (BiIndex K L) :=
  {z | ∃ i, z ∈ biH L (S i) ∧ z ∈ biV K (T i)}

private lemma biExtends_finite (q : U ⟶ V) (hl : RectLifts q X)
    (t : BiSection V (op X) (Set.univ : Set (BiIndex K L)))
    {I : Type} [Fintype I] (S : I → K.Subcomplex) (T : I → L.Subcomplex) :
    BiExtends q t (biUnion S T) Set.univ := by
  classical
  let H := Set.range (biH (K := K) L)
  let V' := Set.range (biV (L := L) K)
  have h := finite_rectangle_extension (fun A => A ∈ H) (fun A => A ∈ V')
    (by rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨s ⊔ t, rfl⟩)
    (by rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨s ⊓ t, rfl⟩)
    (by rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨s ⊔ t, rfl⟩)
    (BiExtends q t) (biExtends_glue q t)
    (by
      rintro _ _ _ _ ⟨s,rfl⟩ ⟨t',rfl⟩ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact biExtends_base q hl t s t' x y)
    (fun i => biH L (S i)) (fun i => biV K (T i))
    (fun i => ⟨S i,rfl⟩) (fun i => ⟨T i,rfl⟩) Finset.univ
    Set.univ Set.univ ∅ ∅ ⟨⊤, by ext; simp [biH]⟩ ⟨⊤, by ext; simp [biV]⟩
    ⟨⊥, by ext; simp [biH]⟩ ⟨⊥, by ext; simp [biV]⟩
  simpa [biUnion] using h

private lemma biUnion_closed {I : Type} (S : I → K.Subcomplex) (T : I → L.Subcomplex) :
    BiClosed (biUnion S T) := by
  rintro n m n' m' f g x y ⟨i,hx,hy⟩
  exact ⟨i, biH_closed (S i) f g x y hx, biV_closed (T i) f g x y hy⟩
end


set_option maxHeartbeats 800000 in
private lemma simplex_retract_set {d : ℕ} (A : Set (Fin (d+1))) (ha : A.Nonempty) :
    ∃ e : SimplexCategory.mk d ⟶ SimplexCategory.mk d,
      (∀ i, e i ∈ A) ∧ ∀ i ∈ A, e i = i := by
  classical
  let F := A.toFinset
  have hn : F.Nonempty := by
    obtain ⟨i,hi⟩ := ha
    exact ⟨i, by simpa [F] using hi⟩
  let b := F.min' hn
  let S (i : Fin (d+1)) := insert b (F.filter (· ≤ i))
  have hs (i : Fin (d+1)) : (S i).Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
  let r (i : Fin (d+1)) := (S i).max' (hs i)
  have hr (i : Fin (d+1)) : r i ∈ S i := Finset.max'_mem _ _
  have hmono : Monotone r := by
    intro i j hij
    apply Finset.le_max'
    rcases Finset.mem_insert.mp (hr i) with h | h
    · exact Finset.mem_insert.mpr (.inl h)
    · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
      exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨h₁, le_trans h₂ hij⟩))
  refine ⟨SimplexCategory.Hom.mk ⟨r,hmono⟩, ?_, ?_⟩
  · intro i
    change r i ∈ A
    suffices r i ∈ F by simpa [F] using this
    rcases Finset.mem_insert.mp (hr i) with h | h
    · rw [h]
      exact Finset.min'_mem _ _
    · exact (Finset.mem_filter.mp h).1
  · intro i hi
    have hi' : i ∈ F := by simpa [F] using hi
    change r i = i
    apply le_antisymm
    · apply Finset.max'_le
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact Finset.min'_le _ _ hi'
      · exact (Finset.mem_filter.mp h).2
    · have hmem : i ∈ S i := Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨hi',le_rfl⟩))
      exact Finset.le_max' (S i) i hmem



private abbrev biSimplex (d : ℕ) : SSet.{u} := SSet.stdSimplex.obj (SimplexCategory.mk d)

private def biFace {d : ℕ} (i : Fin (d + 1)) : (biSimplex.{u} d).Subcomplex :=
  SSet.stdSimplex.face {i}ᶜ

private def biFaces (d : ℕ) : Set (BiIndex (biSimplex.{u} d) (biSimplex d)) :=
  biUnion biFace biFace

section
variable {d : ℕ} {n m n' m' : SimplexCategoryᵒᵖ}

private abbrev biArrow (x : (biSimplex.{u} d).obj n) :
    n.unop ⟶ SimplexCategory.mk d := x.down

private lemma biFace_mem (i : Fin (d + 1)) (x : (biSimplex.{u} d).obj n) :
    x ∈ (biFace i).obj n ↔ i ∉ Set.range (biArrow x) := by
  change x ∈ (SSet.stdSimplex.face {i}ᶜ).obj (rowIndex n.unop.len) ↔ _
  rw [SSet.stdSimplex.mem_face_iff]
  simp only [Finset.mem_compl, Finset.mem_singleton, Set.mem_range, not_exists]
  rfl

private lemma biBoundary_mem (x : (biSimplex.{u} d).obj n) :
    x ∈ (SSet.boundary.{u} d).obj n ↔ ∃ i, i ∉ Set.range (biArrow x) :=
  SSet.mem_boundary_iff_notMem_range (d := n.unop.len) x

private lemma biFaces_diag (x : (biSimplex.{u} d).obj n)
    (h : x ∈ (SSet.boundary.{u} d).obj n) :
    (⟨n,n,x,x⟩ : BiIndex _ _) ∈ biFaces d := by
  obtain ⟨i,hi⟩ := (biBoundary_mem x).mp h
  exact ⟨i,(biFace_mem i x).mpr hi,(biFace_mem i x).mpr hi⟩

private def biSupport (x : (biSimplex.{u} d).obj n) (y : (biSimplex.{u} d).obj m) :=
  Set.range (biArrow x) ∪ Set.range (biArrow y)

private lemma biRetract_exists (x : (biSimplex.{u} d).obj n)
    (y : (biSimplex.{u} d).obj m) (h : (⟨n,m,x,y⟩ : BiIndex _ _) ∈ biFaces d) :
    ∃ e : (SSet.boundary.{u} d).obj (rowIndex d),
      (∀ i, (biArrow e.val) i ∈ biSupport x y) ∧
      (∀ i ∈ biSupport x y, (biArrow e.val) i = i) := by
  obtain ⟨e,he,he'⟩ := simplex_retract_set (d := d) (biSupport x y)
    ⟨_, Or.inl ⟨0,rfl⟩⟩
  have hb : (ULift.up e : (biSimplex.{u} d).obj (rowIndex d)) ∈
      (SSet.boundary.{u} d).obj (rowIndex d) := by
    obtain ⟨i,hi,hj⟩ := h
    apply (biBoundary_mem _).mpr
    refine ⟨i, ?_⟩
    rintro ⟨k,rfl⟩
    exact (he k).elim ((biFace_mem _ x).mp hi) ((biFace_mem _ y).mp hj)
  exact ⟨⟨ULift.up e,hb⟩,he,he'⟩

private noncomputable def biRetract (x : (biSimplex.{u} d).obj n)
    (y : (biSimplex.{u} d).obj m) (h : (⟨n,m,x,y⟩ : BiIndex _ _) ∈ biFaces d) :=
  Classical.choose (biRetract_exists x y h)

private lemma biRetract_fix (x : (biSimplex.{u} d).obj n)
    (y : (biSimplex.{u} d).obj m) (h : (⟨n,m,x,y⟩ : BiIndex _ _) ∈ biFaces d)
    (z : (biSimplex.{u} d).obj n') (hz : ∀ i, (biArrow z) i ∈ biSupport x y) :
    (biArrow z) ≫ (biArrow (biRetract x y h).val) = (biArrow z) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact (Classical.choose_spec (biRetract_exists x y h)).2 _ (hz i)

private lemma biRetract_comp (x : (biSimplex.{u} d).obj n)
    (y : (biSimplex.{u} d).obj m) (h : (⟨n,m,x,y⟩ : BiIndex _ _) ∈ biFaces d)
    (f : n ⟶ n') (g : m ⟶ m')
    (h' : (⟨n',m',(biSimplex d).map f x,(biSimplex d).map g y⟩ : BiIndex _ _) ∈ biFaces d) :
    let z := biRetract ((biSimplex d).map f x) ((biSimplex d).map g y) h'
    (biArrow z.val) ≫ (biArrow (biRetract x y h).val) = (biArrow z.val) := by
  apply biRetract_fix
  intro i
  rcases (Classical.choose_spec (biRetract_exists _ _ h')).1 i with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact Or.inl ⟨f.unop k,hk⟩
  · exact Or.inr ⟨g.unop k,hk⟩
end


section
variable {C : Type u} [SmallCategory C] {U V : PresheafRows C} {X : Cᵒᵖ}
    {n m n' m' k l : SimplexCategoryᵒᵖ} {d : ℕ}

private abbrev biRestrict (U : PresheafRows C) (X : Cᵒᵖ) (a : n ⟶ n') (b : m ⟶ m')
    (z : ((U.obj n).obj X).obj m) : ((U.obj n').obj X).obj m' :=
  ((U.obj n').obj X).map b (((U.map a).app X).app m z)

private lemma biRestrict_comp (U : PresheafRows C) (X : Cᵒᵖ) (a : k ⟶ n) (b : l ⟶ m)
    (f : n ⟶ n') (g : m ⟶ m') (z : ((U.obj k).obj X).obj l) :
    biRestrict U X f g (biRestrict U X a b z) = biRestrict U X (a ≫ f) (b ≫ g) z := by
  unfold biRestrict
  rw [NatTrans.naturality_apply, ← Functor.map_comp_apply]
  congr 1
  rw [Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app, types_comp_apply]

private lemma biRestrict_map (q : U ⟶ V) (X : Cᵒᵖ) (a : n ⟶ n') (b : m ⟶ m')
    (z : ((U.obj n).obj X).obj m) :
    ((q.app n').app X).app m' (biRestrict U X a b z) =
      biRestrict V X a b (((q.app n).app X).app m z) := by
  have h := congrArg (fun t : U.obj n ⟶ V.obj n' => (t.app X).app m z) (q.naturality a)
  simp only [NatTrans.comp_app, types_comp_apply] at h
  unfold biRestrict
  rw [NatTrans.naturality_apply, h]

private def biFull (V : PresheafRows C) (X : Cᵒᵖ) (d : ℕ)
    (z : ((V.obj (rowIndex d)).obj X).obj (rowIndex d)) :
    BiSection V X (Set.univ : Set (BiIndex (biSimplex.{u} d) (biSimplex d))) where
  val x y _ := biRestrict V X (biArrow x).op (biArrow y).op z
  natural f g x y _ _ := (biRestrict_comp V X (biArrow x).op (biArrow y).op f g z).symm

private lemma boundary_restrict
    (a : (SSet.boundary.{u} d : SSet.{u}) ⟶ (presheafDiagonal.obj U).obj X)
    (e : (SSet.boundary.{u} d).obj (rowIndex d)) (z : (SSet.boundary.{u} d).obj n)
    (h : (biArrow z.val) ≫ (biArrow e.val) = (biArrow z.val)) :
    a.app n z = biRestrict U X (biArrow z.val).op (biArrow z.val).op (a.app (rowIndex d) e) := by
  have he : (SSet.boundary.{u} d : SSet.{u}).map (biArrow z.val).op e = z :=
    Subtype.ext (ULift.ext _ _ h)
  exact (congrArg (a.app n) he.symm).trans (a.naturality_apply (biArrow z.val).op e)


private lemma biRestrict_fixed (x : (biSimplex.{u} d).obj n)
    (y : (biSimplex.{u} d).obj m) (h : (⟨n,m,x,y⟩ : BiIndex _ _) ∈ biFaces d)
    (z : ((U.obj (rowIndex d)).obj X).obj (rowIndex d)) :
    let r := (biArrow (biRetract x y h).val).op
    biRestrict U X (biArrow x).op (biArrow y).op (biRestrict U X r r z) =
      biRestrict U X (biArrow x).op (biArrow y).op z := by
  have hx := biRetract_fix x y h x (fun i => Or.inl ⟨i,rfl⟩)
  have hy := biRetract_fix x y h y (fun i => Or.inr ⟨i,rfl⟩)
  dsimp only
  rw [biRestrict_comp, ← op_comp, ← op_comp, hx, hy]

private noncomputable def biBoundary
    (a : (SSet.boundary.{u} d : SSet.{u}) ⟶ (presheafDiagonal.obj U).obj X) :
    BiSection U X (biFaces d) where
  val x y h := biRestrict U X (biArrow x).op (biArrow y).op (a.app (rowIndex d) (biRetract x y h))
  natural := by
    intro n m n' m' f g x y h h'
    let x' := (biSimplex d).map f x
    let y' := (biSimplex d).map g y
    let e := biRetract x y h
    let e' := biRetract x' y' h'
    have he := boundary_restrict a e e' (biRetract_comp x y h f g h')
    change biRestrict U X (biArrow x').op (biArrow y').op (a.app (rowIndex d) e') =
      biRestrict U X f g (biRestrict U X (biArrow x).op (biArrow y).op (a.app (rowIndex d) e))
    rw [he]
    exact (biRestrict_fixed (U := U) (X := X) x' y' h' (a.app (rowIndex d) e)).trans
      (biRestrict_comp U X (biArrow x).op (biArrow y).op f g (a.app (rowIndex d) e)).symm

private lemma biFull_diag (b : biSimplex.{u} d ⟶ (presheafDiagonal.obj V).obj X)
    (x : (biSimplex.{u} d).obj n) :
    b.app n x = biRestrict V X (biArrow x).op (biArrow x).op (b.app (rowIndex d) (outerId d)) := by
  have h : (biSimplex d).map (biArrow x).op (outerId d) = x :=
    ULift.ext _ _ (Category.comp_id (biArrow x))
  exact (congrArg (b.app n) h.symm).trans (b.naturality_apply (biArrow x).op (outerId d))

private lemma biBoundary_over (q : U ⟶ V)
    (a : (SSet.boundary.{u} d : SSet.{u}) ⟶ (presheafDiagonal.obj U).obj X)
    (b : biSimplex.{u} d ⟶ (presheafDiagonal.obj V).obj X)
    (sq : CommSq a (SSet.boundary.{u} d).ι ((presheafDiagonal.map q).app X) b) :
    biOver q (biFull V X d (b.app (rowIndex d) (outerId d))) (biBoundary a) := by
  intro n m x y h
  let e := biRetract x y h
  have he : ((q.app (rowIndex d)).app X).app (rowIndex d) (a.app (rowIndex d) e) =
      b.app (rowIndex d) e.val :=
    congrArg (fun k : (SSet.boundary.{u} d : SSet.{u}) ⟶ (presheafDiagonal.obj V).obj X =>
      k.app (rowIndex d) e) sq.w
  change ((q.app n).app X).app m
    (biRestrict U X (biArrow x).op (biArrow y).op (a.app (rowIndex d) e)) =
      biRestrict V X (biArrow x).op (biArrow y).op (b.app (rowIndex d) (outerId d))
  refine (biRestrict_map q X (biArrow x).op (biArrow y).op (a.app (rowIndex d) e)).trans ?_
  refine (congrArg (biRestrict V X (biArrow x).op (biArrow y).op)
    (he.trans (biFull_diag b e.val))).trans ?_
  exact biRestrict_fixed (U := V) (X := X) x y h (b.app (rowIndex d) (outerId d))

private def biDiag {K : SSet.{u}}
    (a : BiSection U X (Set.univ : Set (BiIndex K K))) :
    K ⟶ (presheafDiagonal.obj U).obj X where
  app n := ↾fun x => a.val x x (Set.mem_univ _)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact a.natural f f x x (Set.mem_univ _) (Set.mem_univ _)

set_option maxHeartbeats 800000 in
private lemma diagonal_boundary_lift (q : U ⟶ V) (Y : C) (hl : RectLifts q Y) (d : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} d).ι ((presheafDiagonal.map q).app (op Y)) := by
  constructor
  intro a b sq
  let t := biFull V (op Y) d (b.app (rowIndex d) (outerId d))
  have he : BiExtends q t (biFaces d) Set.univ :=
    biExtends_finite q hl t biFace biFace
  obtain ⟨c,hc,ha⟩ := he.2.2 (biUnion_closed biFace biFace)
    (biBoundary a) (biBoundary_over q a b sq)
  refine ⟨⟨⟨biDiag c, ?_, ?_⟩⟩⟩
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    let h := biFaces_diag x.val x.property
    exact (ha x.val x.val h (Set.mem_univ _)).symm.trans
      (boundary_restrict a (biRetract x.val x.val h) x
        (biRetract_fix _ _ h x.val (fun i => Or.inl ⟨i,rfl⟩))).symm
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact (hc x x (Set.mem_univ _)).trans (biFull_diag b x).symm
end


private lemma representableTensor_cofibration {C : Type u} [SmallCategory C] (X : C)
    {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
    projectiveCofibrations C ((representableTensor X).map j) := by
  intro P Q p hp
  apply ((representableTensorAdjunction X).hasLiftingProperty_iff j p).mpr
  have h := hp X
  rw [← SSet.rlp_monomorphisms] at h
  exact h _ inferInstance



private lemma diagonal_projective_trivial {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {U V : PresheafRows C} (q : U ⟶ V)
    (hq : ∀ n, @trivialFibrations _ _ M.categoryWithFibrations M.categoryWithWeakEquivalences
        _ _ (externalGap (SSet.boundary.{u} n).ι q)) :
    projectiveTrivialFibrations C (presheafDiagonal.map q) := by
  have hl (site : C) : RectLifts q site := by
    intro K₁ K₂ L₁ L₂ i hi j hj
    exact row_gap_mono_lifts J M hM q hq i _
      (representableTensor_cofibration site j)
  show ∀ site : C, SSet.modelCategoryQuillen.I.rlp ((presheafDiagonal.map q).app (op site))
  intro site A B i hi
  cases hi with
  | mk n => exact diagonal_boundary_lift q site (hl site) n

private lemma free_target_local_trivial_fibration_is_weak {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hP : degreewiseFree P) (hQ : degreewiseFree Q)
    (hPc : projectiveCofibrations C (initial.to P)) (hQc : projectiveCofibrations C (initial.to Q))
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p) :
    modelWeak M p := by
  letI := M
  have hrows (n : SimplexCategoryᵒᵖ) : modelWeak M ((localLiftRows p).app n) :=
    localLiftRows_app_weak J M hM p hQ hp n
  apply (weakEquivalences (SimplicialPresheaf C)).of_retract (localLiftRows_diagonalRetract p)
  obtain ⟨T, j, q, e, hj, hq⟩ := factorRows J M hM (localLiftRows p) hrows
  rw [← e, Functor.map_comp]
  refine (weakEquivalences (SimplicialPresheaf C)).comp_mem _ _ hj.2
    (projectiveTrivial_is_modelTrivial J M hM _ (diagonal_projective_trivial J M hM q hq)).2

private lemma local_trivial_fibration_is_weak {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {P Q : SimplicialPresheaf C} (p : P ⟶ Q)
    (hp : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p) :
    modelWeak M p := by
  letI := M
  obtain ⟨Q', q, hQ', hQ'c, hq⟩ := degreewiseFree_replacement Q
  let f := pullback.fst p q
  let g := pullback.snd p q
  obtain ⟨P', a, hP', hP'c, ha⟩ := degreewiseFree_replacement (pullback p q)
  have hh (n : ℕ) : locallyLifts J (SSet.boundary.{u} n).ι (a ≫ g) :=
    precomp_projectiveTrivial_locallyLifts J a g ha n (locallyLifts_pullback J p q _ (hp n))
  have hwag := free_target_local_trivial_fibration_is_weak J M hM (a ≫ g)
    hP' hQ' hP'c hQ'c hh
  have hwa := (projectiveTrivial_is_modelTrivial J M hM a ha).2
  have htq := projectiveTrivial_is_modelTrivial J M hM q hq
  have htf := (trivialFibrations (SimplicialPresheaf C)).pullback_fst p q htq
  have hwg := of_precomp (weakEquivalences (SimplicialPresheaf C)) a g hwa hwag
  apply of_precomp (weakEquivalences (SimplicialPresheaf C)) f p htf.2
  change weakEquivalences (SimplicialPresheaf C) (pullback.fst p q ≫ p)
  rw [pullback.condition]
  exact (weakEquivalences (SimplicialPresheaf C)).comp_mem _ _ hwg htq.2


section


private abbrev simplexZero : SSet.{u} := SSet.stdSimplex.obj (SimplexCategory.mk 0)
private lemma cylinder_endpoint_zero_factor (X : SSet.{u}) :
    SSet.ι₀ (X := X) =
      (intervalDomainIso X).hom ≫ X ◁ SSet.stdSimplex.δ (1 : Fin 2) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change (x, SSet.stdSimplex.const 1 0 n) =
    (x, (SSet.stdSimplex.δ (1 : Fin 2)).app n (SSet.stdSimplex.objEquiv.symm default))
  rfl


set_option maxHeartbeats 700000 in
private lemma kan_relative_homotopy {X Y Z W : SSet.{u}} (j : X ⟶ Y)
    (hj : SSet.anodyneExtensions j) (f : Z ⟶ W) (hf : SSet.modelCategoryQuillen.J.rlp f)
    (a b : Y ⟶ Z) (w : Y ⟶ W) (ha : a ≫ f = w) (hb : b ≫ f = w)
    (hab : j ≫ a = j ≫ b) :
    ∃ H : Y ⊗ interval ⟶ Z, SSet.ι₀ ≫ H = a ∧ SSet.ι₁ ≫ H = b ∧
      H ≫ f = CartesianMonoidalCategory.fst _ _ ≫ w ∧
      (j ▷ interval) ≫ H = CartesianMonoidalCategory.fst _ _ ≫ j ≫ a := by
  let H := CartesianMonoidalCategory.fst X interval ≫ j ≫ a
  have h₀ : SSet.ι₀ ≫ H = j ≫ a := by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]
  have h₁ : SSet.ι₁ ≫ H = j ≫ b := by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp, hab]
  let e := endpointShapeι.{u}
  letI : Mono e := endpointShapeι_mono
  let po := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor _) j e
  let ab : Y ⊗ endpointShape ⟶ Z :=
    { app := fun n => ↾fun (x : Y.obj n × ULift.{u} Bool) =>
        if x.2.down then b.app n x.1 else a.app n x.1
      naturality := by
        intro n m f
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨c⟩⟩
        cases c
        · exact ConcreteCategory.congr_hom (a.naturality f) x
        · exact ConcreteCategory.congr_hom (b.naturality f) x }
  have hw : (X ◁ e) ≫ H = (j ▷ endpointShape) ≫ ab := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨c⟩⟩
    cases c
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x
  let d := po.isPushout.desc ab H hw.symm
  haveI : HasLiftingProperty po.ι f := SSet.anodyneExtensions_pushoutObjObjι' po hj f hf
  let sq : CommSq d po.ι f (CartesianMonoidalCategory.fst Y interval ≫ w) := ⟨by
    apply po.isPushout.hom_ext
    · rw [← Category.assoc, po.isPushout.inl_desc, ← Category.assoc, po.inl_ι]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨x, ⟨c⟩⟩
      cases c
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app ha n) x
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb n) x
    · rw [← Category.assoc, po.isPushout.inr_desc, ← Category.assoc, po.inr_ι]
      dsimp only [H]
      rw [Category.assoc, Category.assoc, ha]
      rfl⟩
  have hd : (Y ◁ e) ≫ sq.lift = ab := by
    change ((MonoidalCategory.curriedTensor SSet.{u}).obj Y).map e ≫ sq.lift = ab
    rw [← po.inl_ι, Category.assoc, sq.fac_left]
    exact po.isPushout.inl_desc _ _ _
  refine ⟨sq.lift, ?_, ?_, sq.fac_right, ?_⟩
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun k : Y ⊗ endpointShape ⟶ Z =>
      k.app n ((x, ULift.up false) : Y.obj n × ULift.{u} Bool)) hd
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun k : Y ⊗ endpointShape ⟶ Z =>
      k.app n ((x, ULift.up true) : Y.obj n × ULift.{u} Bool)) hd
  · change ((curriedTensor _).map j).app interval ≫ sq.lift = _
    rw [← po.inr_ι, Category.assoc, sq.fac_left]
    exact po.isPushout.inr_desc _ _ _

set_option maxHeartbeats 700000 in
private lemma kan_homotopy_extension {A B X Y : SSet.{u}}
    (i : A ⟶ B) [Mono i] (f : X ⟶ Y) (hf : SSet.modelCategoryQuillen.J.rlp f)
    (a : A ⟶ X) (b : B ⟶ Y) (m : B ⟶ X) (hm : m ≫ f = b)
    (H' : A ⊗ interval ⟶ X) (hH₀ : SSet.ι₀ ≫ H' = i ≫ m) (hH₁ : SSet.ι₁ ≫ H' = a)
    (hHf : H' ≫ f = CartesianMonoidalCategory.fst _ _ ≫ i ≫ b) :
    ∃ l : B ⟶ X, i ≫ l = a ∧ l ≫ f = b := by
  let π (K : SSet.{u}) := CartesianMonoidalCategory.fst K interval
  let e := SSet.stdSimplex.δ (1 : Fin 2)
  let po := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) i e
  let l := CartesianMonoidalCategory.fst B simplexZero ≫ m
  have hl₁ : (i ▷ simplexZero) ≫ l = (A ◁ e) ≫ H' := by
    apply (cancel_epi (intervalDomainIso A).hom).mp
    change (intervalDomainIso A).hom ≫ (i ▷ simplexZero) ≫ l =
      (intervalDomainIso A).hom ≫ (A ◁ e) ≫ H'
    rw [← Category.assoc _ (A ◁ e), ← cylinder_endpoint_zero_factor, hH₀]
    rfl
  let u := po.isPushout.desc l H' hl₁
  have hcomp : CommSq u po.ι f (π B ≫ b) := ⟨by
    apply po.isPushout.hom_ext
    · rw [← Category.assoc, po.isPushout.inl_desc, ← Category.assoc, po.inl_ι]
      change l ≫ f = (B ◁ e) ≫ π B ≫ b
      rw [Category.assoc, hm]
      rfl
    · rw [← Category.assoc, po.isPushout.inr_desc, ← Category.assoc, po.inr_ι]
      change H' ≫ f = (i ▷ interval) ≫ π B ≫ b
      rw [hHf]
      rfl⟩
  haveI : HasLiftingProperty po.ι f :=
    SSet.anodyneExtensions_pushoutObjObjι po (delta_one_anodyne _) f hf
  let T := hcomp.lift
  have hT : (i ▷ interval) ≫ T = H' := by
    change ((MonoidalCategory.curriedTensor SSet.{u}).map i).app interval ≫ T = H'
    rw [← po.inr_ι, Category.assoc, hcomp.fac_left, po.isPushout.inr_desc]
  refine ⟨SSet.ι₁ ≫ T, ?_, ?_⟩
  · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hT, hH₁]
  · rw [Category.assoc, hcomp.fac_right, ← Category.assoc, SSet.ι₁_fst, Category.id_comp]



private def locallyOver {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (X : C) (P : ∀ Y : C, (Y ⟶ X) → Prop) : Prop :=
  ∃ R : Sieve X, R ∈ J X ∧ ∀ ⦃Y : C⦄ (g : Y ⟶ X), R g → P Y g

private lemma locallyOver_bind {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {X : C} {P Q : ∀ Y : C, (Y ⟶ X) → Prop} (h : locallyOver J X P)
    (k : ∀ (Y : C) (g : Y ⟶ X), P Y g → locallyOver J Y (fun Z l => Q Z (l ≫ g))) :
    locallyOver J X Q := by
  classical
  obtain ⟨R, hR, h⟩ := h
  let T {Y : C} {g : Y ⟶ X} (hg : R g) := k Y g (h g hg)
  let S : ∀ ⦃Y : C⦄ ⦃g : Y ⟶ X⦄, R g → Sieve Y := fun _ _ hg => (T hg).choose
  refine ⟨Sieve.bind R S, J.bind_covering hR (fun _ _ hg => (T hg).choose_spec.1), ?_⟩
  rintro Z _ ⟨Y, l, g, hg, hl, rfl⟩
  exact (T hg).choose_spec.2 l hl

private def localAnodyneCover {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {A B : SimplicialPresheaf C} (i : A ⟶ B) : Prop :=
  ∀ {K : SSet.{u}} [K.Finite] (X : C) (x : K ⟶ B.obj (op X)),
    locallyOver J X fun Y g =>
      ∃ (D E : SSet.{u}) (_ : E.Finite) (j : D ⟶ E) (_ : Mono j)
        (_ : SSet.anodyneExtensions j) (s : D ⟶ A.obj (op Y))
        (t : E ⟶ B.obj (op Y)) (b : K ⟶ E),
        j ≫ t = s ≫ i.app (op Y) ∧ b ≫ t = x ≫ B.map g.op

set_option maxHeartbeats 800000 in
private lemma localAnodyneCover_cancel {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {A B V : SimplicialPresheaf C} (i : A ⟶ B) (p : B ⟶ V)
    (hi : localAnodyneCover J i)
    (hp : ∀ X : C, SSet.modelCategoryQuillen.J.rlp (p.app (op X)))
    (hip : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι (i ≫ p))
    {K L : SSet.{u}} (k : K ⟶ L) [Mono k] [L.Finite] : locallyLifts J k p := by
  letI : K.Finite := SSet.finite_of_mono k
  intro X x y sq
  change locallyOver J X (fun Y g => ∃ l : L ⟶ B.obj (op Y),
    k ≫ l = x ≫ B.map g.op ∧ l ≫ p.app (op Y) = y ≫ V.map g.op)
  refine locallyOver_bind (hi X x) ?_
  rintro Y g ⟨D, E, hE, j, hj, ha, s, t, b, ht, hb⟩
  have sqj : CommSq s j ((i ≫ p).app (op Y)) (t ≫ p.app (op Y)) :=
    ⟨by rw [NatTrans.comp_app, ← Category.assoc j, ht, Category.assoc]⟩
  have h₁ : locallyOver J Y fun Z h =>
      ∃ m : E ⟶ A.obj (op Z), j ≫ m = s ≫ A.map h.op ∧
        m ≫ (i ≫ p).app (op Z) = (t ≫ p.app (op Y)) ≫ V.map h.op :=
    locallyLifts_finite_mono J _ hip j Y _ _ sqj
  refine locallyOver_bind h₁ ?_
  rintro Z h ⟨m, hm, hmp⟩
  have sqk : CommSq (b ≫ m) k ((i ≫ p).app (op Z)) (y ≫ V.map (h ≫ g).op) := ⟨by
    rw [Category.assoc, hmp, ← Category.assoc, ← Category.assoc, hb, op_comp, Functor.map_comp]
    simp only [Category.assoc, p.naturality, ← Category.assoc x (p.app _), sq.w]⟩
  obtain ⟨S, hS, hs⟩ := locallyLifts_finite_mono J _ hip k Z _ _ sqk
  refine ⟨S, hS, ?_⟩
  intro W r hr
  obtain ⟨l, hl, hlp⟩ := hs r hr
  let a := m ≫ A.map r.op ≫ i.app (op W)
  let c := t ≫ B.map (r ≫ h).op
  have hac : a ≫ p.app (op W) = c ≫ p.app (op W) := by
    dsimp only [a, c]
    rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, (i ≫ p).naturality,
      ← Category.assoc m, hmp, op_comp, Functor.map_comp]
    simp only [Category.assoc, p.naturality, p.naturality_assoc]
  have hjac : j ≫ a = j ≫ c := by
    dsimp only [a, c]
    rw [← Category.assoc j, hm, ← Category.assoc j t, ht, op_comp, Functor.map_comp]
    simp only [Category.assoc, i.naturality, i.naturality_assoc]
  obtain ⟨H, h₀, h₁, hH, -⟩ := kan_relative_homotopy j ha _ (hp W) a c _ hac rfl hjac
  have hbc : b ≫ c = x ≫ B.map ((r ≫ h) ≫ g).op := by
    dsimp only [c]
    rw [← Category.assoc, hb]
    simp only [op_comp, Functor.map_comp, Category.assoc]
  refine kan_homotopy_extension k _ (hp W) _ _ (l ≫ i.app (op W)) ?_ ((b ▷ interval) ≫ H)
    ?_ ?_ ?_
  · rw [Category.assoc, ← NatTrans.comp_app, hlp]
    simp only [op_comp, Functor.map_comp, Category.assoc]
  · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, h₀, ← Category.assoc k, hl]
    simp only [a, Category.assoc]
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, h₁, hbc]
  · rw [Category.assoc, hH]
    change CartesianMonoidalCategory.fst K interval ≫ b ≫ c ≫ p.app (op W) = _
    rw [← Category.assoc b, hbc, Category.assoc x, p.naturality, ← Category.assoc x, sq.w,
      Category.assoc]



private lemma parameter_cofibrant_mono {C : Type u} [SmallCategory C]
    {A : SimplicialPresheaf C} (hA : projectiveCofibrations C (initial.to A))
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    projectiveCofibrations C (((tensorParameter (C := C)).map i).app A) := by
  let F := tensorParameter (C := C)
  let po := Functor.PushoutObjObj.ofHasPushout F i (initial.to A)
  letI (X : SSet.{u}) : (F.obj X).IsLeftAdjoint := ⟨_, ⟨tensorParameterAdjunction.adj X⟩⟩
  let h (X : SSet.{u}) := initialIsInitial.isInitialObj (F.obj X) (⊥_ (SimplicialPresheaf C))
  letI : IsIso ((F.map i).app (⊥_ (SimplicialPresheaf C))) :=
    isIso_of_isInitial (h K) (h L) _
  letI : IsIso po.inr := po.isPushout.isIso_inr_of_isIso
  have hc : projectiveCofibrations C po.ι := tensorPushout_projectiveCofibration _ hA i
  change projectiveCofibrations C ((F.map i).app A)
  rw [← po.inr_ι]
  exact (projectiveCofibrations C).comp_mem _ _ ((projectiveCofibrations C).of_isIso _) hc

set_option maxHeartbeats 800000 in
private lemma projTriv_mapping_eq {C : Type u} [SmallCategory C]
    {A B T : SimplicialPresheaf C} (hA : projectiveCofibrations C (initial.to A))
    (p : B ⟶ T) (hp : projectiveTrivialFibrations C p)
    (a b : A ⟶ B) (hab : a ≫ p = b ≫ p) (Z : SimplicialPresheaf C) :
    SSet.anodyneExtensions.Q.map (mappingSpaceMap a Z) =
      SSet.anodyneExtensions.Q.map (mappingSpaceMap b Z) := by
  let F := tensorParameter (C := C)
  let e := endpointShapeι.{u}
  letI : Mono e := endpointShapeι_mono
  let ab : (F.obj endpointShape).obj A ⟶ B :=
    { app := fun X =>
        { app := fun n => ↾fun (x : ULift.{u} Bool × (A.obj X).obj n) =>
            if x.1.down then (b.app X).app n x.2 else (a.app X).app n x.2
          naturality := by
            intro n m f
            apply ConcreteCategory.hom_ext
            rintro ⟨⟨c⟩, x⟩
            cases c
            · exact ConcreteCategory.congr_hom ((a.app X).naturality f) x
            · exact ConcreteCategory.congr_hom ((b.app X).naturality f) x }
      naturality := by
        intro X Y g
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨c⟩, x⟩
        cases c
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality g) n) x
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app (b.naturality g) n) x }
  let π : (F.obj interval).obj A ⟶ A :=
    { app := fun X => CartesianMonoidalCategory.snd _ _
      naturality := by intros; rfl }
  let sq : CommSq ab ((F.map e).app A) p (π ≫ b ≫ p) := ⟨by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨c⟩, x⟩
    cases c
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hab X) n) x
    · rfl⟩
  letI : HasLiftingProperty ((F.map e).app A) p := parameter_cofibrant_mono hA e p hp
  let H := sq.lift
  let S := mappingSpace B Z
  let swap : (F.obj (S ⊗ interval)).obj A ⟶ (F.obj S).obj ((F.obj interval).obj A) :=
    { app := fun X => (α_ S interval (A.obj X)).hom
      naturality := by intros; rfl }
  let ev := mappingTensorToHom (𝟙 S : S ⟶ mappingSpace B Z)
  let m := swap ≫ (F.obj S).map H ≫ ev
  let d := (mappingTensorHomEquiv (S ⊗ interval) A Z).symm m
  have hd : mappingTensorToHom d = m := (mappingTensorHomEquiv (S ⊗ interval) A Z).apply_symm_apply _
  have key (c : Bool) :
      ((F.map (if c then SSet.ι₁ else SSet.ι₀ : S ⟶ S ⊗ interval)).app A) ≫ m =
        mappingTensorToHom (mappingSpaceMap (if c then b else a) Z) := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨z, x⟩
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app sq.fac_left X) n)
      ((ULift.up c, x) : ULift.{u} Bool × (A.obj X).obj n)
    cases c
    · exact congrArg (fun v => (ev.app X).app n (z, v)) h
    · exact congrArg (fun v => (ev.app X).app n (z, v)) h
  have h₀ : SSet.ι₀ ≫ d = mappingSpaceMap a Z := by
    apply (mappingTensorHomEquiv S A Z).injective
    change mappingTensorToHom _ = mappingTensorToHom _
    rw [mappingTensorToHom_param, hd]
    exact key false
  have h₁ : SSet.ι₁ ≫ d = mappingSpaceMap b Z := by
    apply (mappingTensorHomEquiv S A Z).injective
    change mappingTensorToHom _ = mappingTensorToHom _
    rw [mappingTensorToHom_param, hd]
    exact key true
  rw [← h₀, ← h₁, Functor.map_comp, Functor.map_comp, localized_interval_endpoints]

private lemma projTriv_mapping_iso {C : Type u} [SmallCategory C]
    {A B : SimplicialPresheaf C} (p : A ⟶ B) (hp : projectiveTrivialFibrations C p)
    (hA : projectiveCofibrations C (initial.to A))
    (hB : projectiveCofibrations C (initial.to B)) (Z : SimplicialPresheaf C) :
    IsIso (SSet.anodyneExtensions.Q.map (mappingSpaceMap p Z)) := by
  let L := SSet.anodyneExtensions.{u}.Q
  letI : HasLiftingProperty (initial.to B) p := hB p hp
  let sq : CommSq (initial.to A) (initial.to B) p (𝟙 B) := ⟨initial.hom_ext _ _⟩
  let s := sq.lift
  have hs : s ≫ p = 𝟙 B := sq.fac_right
  have h := projTriv_mapping_eq hA p hp (p ≫ s) (𝟙 A) (by simp only [Category.assoc, hs,
    Category.comp_id, Category.id_comp]) Z
  refine ⟨⟨L.map (mappingSpaceMap s Z), ?_, ?_⟩⟩
  · rw [← L.map_comp, ← mappingSpaceMap_comp, hs]
    exact L.map_id _
  · rw [← L.map_comp, ← mappingSpaceMap_comp, h]
    exact L.map_id _



set_option maxHeartbeats 800000 in
private lemma hypercoverLocal_of_localAnodyneCover {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M)
    (R : MorphismProperty (SimplicialPresheaf C)) [HasFactorization R.llp R]
    (hcof : R.llp ≤ projectiveCofibrations C)
    (hcover : ∀ ⦃A B : SimplicialPresheaf C⦄ (i : A ⟶ B), R.llp i → localAnodyneCover J i)
    (hkan : ∀ ⦃A B : SimplicialPresheaf C⦄ (p : A ⟶ B), R p →
      ∀ X : C, SSet.modelCategoryQuillen.J.rlp (p.app (op X)))
    (hdesc : ∀ ⦃A B : SimplicialPresheaf C⦄ (p : A ⟶ B), R p →
      ∀ (j : BoundedHypercover J) (n : ℕ),
        HasLiftingProperty (hypercoverFactor M J j).i (cotensorGap p (SSet.boundary.{u} n).ι))
    (Z : SimplicialPresheaf C) (hZ : R (terminal.from Z))
    (hgap : ∀ n : ℕ, R (cotensorGap (terminal.from Z) (SSet.boundary.{u} n).ι)) :
    isHypercoverLocal J Z := by
  refine ⟨?_, ?_⟩
  · intro X
    let E := (evaluation Cᵒᵖ SSet.{u}).obj (op X)
    let e := PreservesTerminal.iso E
    have he : (terminal.from Z).app (op X) ≫ e.hom = terminal.from (Z.obj (op X)) :=
      terminal.hom_ext _ _
    rw [← he]
    exact (SSet.modelCategoryQuillen.J.rlp).comp_mem _ _ (hkan _ hZ X)
      (MorphismProperty.rlp_of_isIso _ _)
  intro U V p hp A B g qA qB hA hB htA htB sq
  let d := factorizationData R.llp R (qA ≫ p)
  have hd : projectiveCofibrations C (initial.to d.Z) := by
    rw [show initial.to d.Z = initial.to A ≫ d.i from initial.hom_ext _ _]
    exact (projectiveCofibrations C).comp_mem _ _ hA (hcof _ d.hi)
  have hl : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι (d.i ≫ d.p) := by
    rw [d.fac]
    exact fun n => precomp_projectiveTrivial_locallyLifts J qA p htA n (hp.2.2 n)
  have ht : projectiveTrivialFibrations C d.p :=
    projectiveTrivialFibration_of_bounded_descent M J hM d.p
      (fun n => localAnodyneCover_cancel J d.i d.p (hcover _ d.hi) (hkan _ d.hp) hl _)
      (hdesc _ d.hp)
  have hV : projectiveCofibrations C (initial.to V) := by
    obtain ⟨X, ⟨e⟩⟩ := hp.1
    rw [show initial.to V = initial.to (discreteRepresentable X) ≫ e.inv from initial.hom_ext _ _]
    exact (projectiveCofibrations C).comp_mem _ _ (discreteRepresentable_projectiveCofibrant X)
      ((projectiveCofibrations C).of_isIso _)
  let L := SSet.anodyneExtensions.{u}.Q
  haveI : IsIso (L.map (mappingSpaceMap d.i Z)) := by
    apply localized_iso_of_rlp_boundaries
    rintro K T i ⟨n⟩
    apply hasLiftingProperty_mappingSpaceMap
    exact (tensorBoundary_hasLiftingProperty_iff _ _ n).mpr (d.hi _ (hgap n))
  haveI := projTriv_mapping_iso d.p ht hd hV Z
  haveI := projTriv_mapping_iso qB htB hB hV Z
  haveI : IsIso (L.map (mappingSpaceMap qB Z) ≫ L.map (mappingSpaceMap g Z)) := by
    rw [← L.map_comp, ← mappingSpaceMap_comp, sq.w, ← d.fac, mappingSpaceMap_comp, L.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (L.map (mappingSpaceMap qB Z)) _



private lemma endpoint_one_anodyne (X : SSet.{u}) : SSet.anodyneExtensions (SSet.ι₁ (X := X)) := by
  let e := intervalDomainIso X
  have h : SSet.ι₁ (X := X) = e.hom ≫ X ◁ SSet.stdSimplex.δ (0 : Fin 2) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change (x, SSet.stdSimplex.const.{u} 1 1 n) =
      (x, (SSet.stdSimplex.δ (0 : Fin 2)).app n
        (SSet.stdSimplex.objEquiv.symm default))
    rw [SSet.stdSimplex.δ_zero_eq_const]
    rfl
  rw [h]
  exact SSet.anodyneExtensions.comp_mem _ _ (SSet.anodyneExtensions.of_isIso _)
    ((delta_one_anodyne (0 : Fin 2)).whiskerLeft X)

private lemma liftsAlong_cylinder_iff {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SSet.modelCategoryQuillen.J.rlp f) {A : SSet.{u}} {b c : A ⟶ Y}
    (h : cylinderRelation b c) :
    (∃ a : A ⟶ X, a ≫ f = b) ↔ ∃ a : A ⟶ X, a ≫ f = c := by
  obtain ⟨H, h₀, h₁⟩ := h
  constructor
  · rintro ⟨a, ha⟩
    letI : HasLiftingProperty (SSet.ι₀ (X := A)) f := endpoint_zero_anodyne A f hf
    let sq : CommSq a SSet.ι₀ f H := ⟨ha.trans h₀.symm⟩
    exact ⟨SSet.ι₁ ≫ sq.lift, by rw [Category.assoc, sq.fac_right, h₁]⟩
  · rintro ⟨a, ha⟩
    letI : HasLiftingProperty (SSet.ι₁ (X := A)) f := endpoint_one_anodyne A f hf
    let sq : CommSq a SSet.ι₁ f H := ⟨ha.trans h₁.symm⟩
    exact ⟨SSet.ι₀ ≫ sq.lift, by rw [Category.assoc, sq.fac_right, h₀]⟩

private lemma localized_iso_fibration_hasSection {X Y : SSet.{u}}
    [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y)
    (hff : SSet.modelCategoryQuillen.J.rlp f)
    (hf : IsIso (SSet.anodyneExtensions.Q.map f)) : ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := by
  obtain ⟨g, -, hg⟩ := cylinderClass_inverse f hf
  let P : Quot (cylinderRelation (X := Y) (Z := Y)) → Prop :=
    Quot.lift (fun b => ∃ a : Y ⟶ X, a ≫ f = b)
      (fun b c h => propext (liftsAlong_cylinder_iff f hff h))
  have h : P (Quot.mk _ (g ≫ f)) := ⟨g, rfl⟩
  rw [hg] at h
  exact h


private lemma modelFibrant_of_cofibrant_hypercoverLocal {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) (Z : SimplicialPresheaf C)
    (hZc : projectiveCofibrations C (initial.to Z)) (hZ : isHypercoverLocal J Z) :
    modelFib M (terminal.from Z) := by
  letI := M
  let S := SimplicialPresheaf C
  let d := (trivialCofibrations S).factorizationData (fibrations S) (terminal.from Z)
  have hi : projectiveCofibrations C d.i := hM.2 ▸ d.hi.1
  have hYc : projectiveCofibrations C (initial.to d.Z) := by
    rw [show initial.to d.Z = initial.to Z ≫ d.i from initial.hom_ext _ _]
    exact (projectiveCofibrations C).comp_mem _ _ hZc hi
  let g := mappingSpaceMap d.i Z
  haveI : SSet.KanComplex (mappingSpace Z Z) := mappingSpace_kan _ _ hZc hZ.1
  haveI : SSet.KanComplex (mappingSpace d.Z Z) := mappingSpace_kan _ _ hYc hZ.1
  have hw := ((hM.1 ▸ d.hi.2) : localWeakEquivalences J d.i) Z hZ d.i (𝟙 Z) (𝟙 d.Z)
    hZc hYc (fun _ => MorphismProperty.rlp_of_isIso _ _) (fun _ => MorphismProperty.rlp_of_isIso _ _)
    ⟨by simp⟩
  obtain ⟨s, hs⟩ := localized_iso_fibration_hasSection g (mappingSpaceMap_sectionwiseKan d.i hi Z hZ.1) hw
  let n := op (SimplexCategory.mk 0)
  let π : (simplexTensor.obj Z).obj n.unop ⟶ Z :=
    { app X := CartesianMonoidalCategory.fst _ _
      naturality X Y f := by simp [simplexTensor] }
  let r : (simplexTensor.obj d.Z).obj n.unop ⟶ Z := s.app n π
  have hr : (simplexTensor.map d.i).app n.unop ≫ r = π := by
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hs n) π
  let ι (U : S) : U ⟶ (simplexTensor.obj U).obj n.unop :=
    { app X := CartesianMonoidalCategory.lift (𝟙 _) (toZeroSimplex (U.obj X))
      naturality X Y f := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [simplexTensor]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hι : d.i ≫ ι d.Z = ι Z ≫ (simplexTensor.map d.i).app n.unop := by
    apply NatTrans.ext
    funext X
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hretract : d.i ≫ (ι d.Z ≫ r) = 𝟙 Z := by
    rw [← Category.assoc, hι, Category.assoc, hr]
    apply NatTrans.ext
    funext X
    exact CartesianMonoidalCategory.lift_fst _ _
  apply (fibrations S).of_retract (show RetractArrow (terminal.from Z) d.p from
    { i := Arrow.homMk d.i (𝟙 _) (by simpa using d.fac)
      r := Arrow.homMk (ι d.Z ≫ r) (𝟙 _) (terminal.hom_ext _ _)
      retract := by ext <;> simp [hretract] }) d.hp



private abbrev simplexTwo : SSet.{u} := SSet.stdSimplex.obj (SimplexCategory.mk 2)

private lemma triangleFaceZero_one :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
  change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
    SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
  erw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  decide

private lemma triangleFaceZero_two :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := by rfl

private lemma triangleDegenerate_face (i : Fin 3) :
    SSet.stdSimplex.δ i ≫ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      if i = 0 then
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.stdSimplex.δ (0 : Fin 2)
      else 𝟙 interval.{u} := by
  fin_cases i
  · change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = if (0 : Fin 3) = 0 then _ else _
    rw [if_pos rfl]
    change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
    erw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    decide
  · rw [if_neg (by decide)]
    change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
    erw [← Functor.map_comp, ← SSet.stdSimplex.map_id]; congr 1; decide
  · rw [if_neg (by decide)]
    change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
    erw [← Functor.map_comp, ← SSet.stdSimplex.map_id]; congr 1; decide

private lemma cylinder_endpoint_one_factor (X : SSet.{u}) :
    SSet.ι₁ (X := X) =
      (intervalDomainIso X).hom ≫ X ◁ SSet.stdSimplex.δ (0 : Fin 2) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change (x, SSet.stdSimplex.const 1 1 n) =
    (x, (SSet.stdSimplex.δ (0 : Fin 2)).app n (SSet.stdSimplex.objEquiv.symm default))
  rfl

set_option maxHeartbeats 600000 in
private lemma fill_cylinder_triangle {A X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SSet.modelCategoryQuillen.J.rlp f) {b c d : A ⟶ X}
    (r s : A ⊗ interval ⟶ X) (B : A ⊗ simplexTwo ⟶ Y)
    (hr₀ : SSet.ι₀ ≫ r = b) (hs₀ : SSet.ι₀ ≫ s = b)
    (hr₁ : SSet.ι₁ ≫ r = c) (hs₁ : SSet.ι₁ ≫ s = d)
    (hr : r ≫ f = (A ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫ B)
    (hs : s ≫ f = (A ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ B) :
    ∃ t : A ⊗ interval ⟶ X,
      SSet.ι₀ ≫ t = c ∧ SSet.ι₁ ≫ t = d ∧
      t ≫ f = (A ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ B := by
  let F := MonoidalCategory.tensorLeft A
  let h : (SSet.horn.{u} 2 0 : SSet.{u}) ⟶ simplexTwo := (SSet.horn 2 0).ι
  let po := SSet.horn₂₀.isPushout.{u}.map F
  let e := intervalDomainIso A
  have w : F.map (SSet.stdSimplex.δ (1 : Fin 2)) ≫ r =
      F.map (SSet.stdSimplex.δ (1 : Fin 2)) ≫ s := by
    rw [← cancel_epi e.hom, ← Category.assoc, ← Category.assoc]
    change ((intervalDomainIso A).hom ≫ A ◁ _) ≫ r =
      ((intervalDomainIso A).hom ≫ A ◁ _) ≫ s
    rw [← cylinder_endpoint_zero_factor, hr₀, hs₀]
  let a := po.desc r s w
  have ha₂ : F.map SSet.horn₂₀.ι₀₁ ≫ a = r := po.inl_desc _ _ _
  have ha₁ : F.map SSet.horn₂₀.ι₀₂ ≫ a = s := po.inr_desc _ _ _
  have hh₂ : F.map SSet.horn₂₀.ι₀₁ ≫ F.map h =
      F.map (SSet.stdSimplex.δ (2 : Fin 3)) := by
    rw [← F.map_comp]
    exact congrArg F.map (SSet.horn.ι_ι _ _ _)
  have hh₁ : F.map SSet.horn₂₀.ι₀₂ ≫ F.map h =
      F.map (SSet.stdSimplex.δ (1 : Fin 3)) := by
    rw [← F.map_comp]
    exact congrArg F.map (SSet.horn.ι_ι _ _ _)
  have square : CommSq a (F.map h) f B := ⟨by
    apply po.hom_ext
    · rw [← Category.assoc, ha₂, ← Category.assoc, hh₂]
      exact hr
    · rw [← Category.assoc, ha₁, ← Category.assoc, hh₁]
      exact hs⟩
  haveI : HasLiftingProperty (F.map h) f :=
    (SSet.anodyneExtensions.horn_ι (0 : Fin 3)).whiskerLeft A f hf
  let T := square.lift
  have h₂ : F.map (SSet.stdSimplex.δ (2 : Fin 3)) ≫ T = r := by
    rw [← hh₂, Category.assoc, square.fac_left, ha₂]
  have h₁ : F.map (SSet.stdSimplex.δ (1 : Fin 3)) ≫ T = s := by
    rw [← hh₁, Category.assoc, square.fac_left, ha₁]
  refine ⟨F.map (SSet.stdSimplex.δ (0 : Fin 3)) ≫ T, ?_, ?_, ?_⟩
  · rw [cylinder_endpoint_zero_factor, Category.assoc]
    change e.hom ≫ F.map (SSet.stdSimplex.δ (1 : Fin 2)) ≫
      F.map (SSet.stdSimplex.δ (0 : Fin 3)) ≫ T = c
    rw [← Category.assoc (F.map _), ← F.map_comp, triangleFaceZero_one,
      F.map_comp, Category.assoc, h₂, ← Category.assoc]
    exact hr₁
  · rw [cylinder_endpoint_one_factor, Category.assoc]
    change e.hom ≫ F.map (SSet.stdSimplex.δ (0 : Fin 2)) ≫
      F.map (SSet.stdSimplex.δ (0 : Fin 3)) ≫ T = d
    rw [← Category.assoc (F.map _), ← F.map_comp, triangleFaceZero_two,
      F.map_comp, Category.assoc, h₁, ← Category.assoc]
    exact hs₁
  · change F.map (SSet.stdSimplex.δ (0 : Fin 3)) ≫ T ≫ f = _
    rw [square.fac_right]
    rfl

private lemma cylinderRelation_refl {A X : SSet.{u}} (b : A ⟶ X) :
    cylinderRelation b b :=
  ⟨CartesianMonoidalCategory.fst _ _ ≫ b,
    by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp],
    by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp]⟩

private lemma cylinderRelation_commonStart {A X : SSet.{u}} [SSet.KanComplex X]
    {b c d : A ⟶ X} (hbc : cylinderRelation b c) (hbd : cylinderRelation b d) :
    cylinderRelation c d := by
  obtain ⟨r, hr₀, hr₁⟩ := hbc
  obtain ⟨s, hs₀, hs₁⟩ := hbd
  obtain ⟨t, ht₀, ht₁, _⟩ := fill_cylinder_triangle (terminal.from X)
    ((SSet.modelCategoryQuillen.fibration_iff _).mp inferInstance) r s (terminal.from _)
    hr₀ hs₀ hr₁ hs₁ (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  exact ⟨t, ht₀, ht₁⟩

private lemma cylinderRelation_of_quotient_eq {A X : SSet.{u}} [SSet.KanComplex X]
    {b c : A ⟶ X} (h : Quot.mk cylinderRelation b = Quot.mk cylinderRelation c) :
    cylinderRelation b c := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl b => exact cylinderRelation_refl b
  | symm b c _ hb => exact cylinderRelation_commonStart hb (cylinderRelation_refl b)
  | trans b c d _ _ hb hc =>
    exact cylinderRelation_commonStart (cylinderRelation_commonStart hb (cylinderRelation_refl b)) hc

set_option maxHeartbeats 600000 in
private lemma localized_iso_kanFibration_overBaseHomotopy {X Y : SSet.{u}}
    [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y)
    (hff : SSet.modelCategoryQuillen.J.rlp f) (hf : IsIso (SSet.anodyneExtensions.Q.map f)) :
    ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y ∧
      ∃ H : X ⊗ interval ⟶ X,
        SSet.ι₀ ≫ H = f ≫ s ∧ SSet.ι₁ ≫ H = 𝟙 X ∧
        H ≫ f = CartesianMonoidalCategory.fst _ _ ≫ f := by
  obtain ⟨s, hs⟩ := localized_iso_fibration_hasSection f hff hf
  obtain ⟨g, hg, _⟩ := cylinderClass_inverse f hf
  let pre := (cylinderClasses X).map s.op
  have he := congrArg pre hg
  change Quot.mk _ (s ≫ (f ≫ g)) = Quot.mk _ (s ≫ 𝟙 X) at he
  rw [← Category.assoc, hs, Category.id_comp, Category.comp_id] at he
  have hc := congrArg ((cylinderClasses X).map f.op) he.symm
  change Quot.mk cylinderRelation (f ≫ s) = Quot.mk cylinderRelation (f ≫ g) at hc
  have h := hc.trans hg
  obtain ⟨T, hT₀, hT₁⟩ := cylinderRelation_of_quotient_eq h
  let r := T ≫ f ≫ s
  let D := (X ◁ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) ≫ T ≫ f
  have hD (i : Fin 3) : (X ◁ SSet.stdSimplex.δ i) ≫ D =
      (X ◁ (if i = 0 then SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
          SSet.stdSimplex.δ (0 : Fin 2) else 𝟙 interval)) ≫ T ≫ f := by
    change (MonoidalCategory.tensorLeft X).map _ ≫
      (MonoidalCategory.tensorLeft X).map _ ≫ T ≫ f = _
    change (MonoidalCategory.tensorLeft X).map (SSet.stdSimplex.δ i) ≫
      (MonoidalCategory.tensorLeft X).map (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) ≫
        T ≫ f = _
    rw [← Category.assoc ((MonoidalCategory.tensorLeft X).map (SSet.stdSimplex.δ i)),
      ← Functor.map_comp, triangleDegenerate_face]
    rfl
  have hrf : r ≫ f = T ≫ f := by
    dsimp [r]
    rw [Category.assoc, Category.assoc, hs, Category.comp_id]
  have hr₀ : SSet.ι₀ ≫ r = f ≫ s := by
    dsimp only [r]
    rw [← Category.assoc, hT₀, ← Category.assoc, Category.assoc f s f, hs, Category.comp_id]
  have hr₁ : SSet.ι₁ ≫ r = f ≫ s := by
    dsimp only [r]
    rw [← Category.assoc, hT₁, Category.id_comp]
  obtain ⟨H, hH₀, hH₁, hHf⟩ := fill_cylinder_triangle f hff r T D hr₀ hT₀ hr₁ hT₁
    (by rw [hrf, hD]; simp) (by rw [hD]; simp)
  refine ⟨s, hs, H, hH₀, hH₁, ?_⟩
  rw [hHf, hD, if_pos (show (0 : Fin 3) = 0 from rfl)]
  have hh : X ◁ (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
      SSet.stdSimplex.δ (0 : Fin 2)) =
      CartesianMonoidalCategory.fst X interval ≫ SSet.ι₁ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, a⟩
    change (x, (SSet.stdSimplex.δ (0 : Fin 2)).app n
      ((SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))).app n a)) =
        (x, SSet.stdSimplex.const 1 1 n)
    congr 1
    have hs : (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1))).app n a =
      SSet.stdSimplex.objEquiv.symm default := by
      exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    rw [hs]
    rfl
  rw [hh, Category.assoc, ← Category.assoc SSet.ι₁ T f, hT₁, Category.id_comp]

set_option maxHeartbeats 600000 in
private lemma localized_iso_kanFibration_rlp {X Y : SSet.{u}}
    [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y)
    (hff : SSet.modelCategoryQuillen.J.rlp f) (hf : IsIso (SSet.anodyneExtensions.Q.map f)) :
    SSet.modelCategoryQuillen.I.rlp f := by
  obtain ⟨s, hs, H, hH₀, hH₁, hHf⟩ := localized_iso_kanFibration_overBaseHomotopy f hff hf
  rw [← SSet.rlp_monomorphisms]
  intro A B i hi
  letI : Mono i := hi
  constructor
  intro a b sq
  let π (K : SSet.{u}) := CartesianMonoidalCategory.fst K interval
  let e := SSet.stdSimplex.δ (1 : Fin 2)
  let po := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) i e
  let H' := (a ▷ interval) ≫ H
  let l := CartesianMonoidalCategory.fst B simplexZero ≫ b ≫ s
  have hl₁ : (i ▷ simplexZero) ≫ l = (A ◁ e) ≫ H' := by
    apply (cancel_epi (intervalDomainIso A).hom).mp
    change (intervalDomainIso A).hom ≫ (i ▷ simplexZero) ≫ l =
      (intervalDomainIso A).hom ≫ (A ◁ e) ≫ H'
    rw [← Category.assoc _ (A ◁ e), ← cylinder_endpoint_zero_factor,
      ← Category.assoc]
    change (intervalDomainIso A).hom ≫ (i ▷ simplexZero) ≫ l =
      (SSet.ι₀ ≫ (a ▷ interval)) ≫ H
    rw [SSet.ι₀_comp, Category.assoc, hH₀]
    change i ≫ b ≫ s = a ≫ f ≫ s
    rw [← Category.assoc, ← Category.assoc, sq.w]
  let u := po.isPushout.desc l H' hl₁
  have hcomp : CommSq u po.ι f (π B ≫ b) := ⟨by
    apply po.isPushout.hom_ext
    · rw [← Category.assoc, po.isPushout.inl_desc, ← Category.assoc, po.inl_ι]
      change l ≫ f = (B ◁ e) ≫ π B ≫ b
      rw [Category.assoc, Category.assoc, hs, Category.comp_id]
      rfl
    · rw [← Category.assoc, po.isPushout.inr_desc, ← Category.assoc, po.inr_ι]
      change H' ≫ f = (i ▷ interval) ≫ π B ≫ b
      dsimp only [H']
      rw [Category.assoc, hHf]
      change π A ≫ a ≫ f = π A ≫ i ≫ b
      rw [sq.w]⟩
  haveI : HasLiftingProperty po.ι f :=
    SSet.anodyneExtensions_pushoutObjObjι po (delta_one_anodyne _) f hff
  let T := hcomp.lift
  have hT : (i ▷ interval) ≫ T = H' := by
    change ((MonoidalCategory.curriedTensor SSet.{u}).map i).app interval ≫ T = H'
    rw [← po.inr_ι, Category.assoc, hcomp.fac_left, po.isPushout.inr_desc]
  refine ⟨⟨SSet.ι₁ ≫ T, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hT]
    dsimp only [H']
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, hH₁, Category.comp_id]
  · rw [Category.assoc, hcomp.fac_right, ← Category.assoc, SSet.ι₁_fst, Category.id_comp]



set_option maxHeartbeats 700000 in
private lemma fibrant_weak_sectionwise_iso {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {P Q : SimplicialPresheaf C}
    (p : P ⟶ Q) (hp : modelWeak M p)
    (hP : modelFib M (terminal.from P)) (hQ : modelFib M (terminal.from Q)) (X : C) :
    IsIso (SSet.anodyneExtensions.Q.map (p.app (op X))) := by
  letI := M
  letI : IsFibrant P := by
    rw [isFibrant_iff, fibration_iff]
    exact hP
  letI : IsFibrant Q := by
    rw [isFibrant_iff, fibration_iff]
    exact hQ
  letI : WeakEquivalence p := (weakEquivalence_iff _).mpr hp
  let d : FibrantBrownFactorization p := Classical.arbitrary _
  let L := SSet.anodyneExtensions.{u}.Q
  have iso_of_trivFib {U V : SimplicialPresheaf C} (k : U ⟶ V)
      [Fibration k] [WeakEquivalence k] :
      IsIso (L.map (k.app (op X))) := by
    have h : projectiveTrivialFibrations C k := by
      rw [← projectiveGenerators_rlp, projectiveGenerators_rlp_eq J M hM]
      exact (mem_trivialFibrations_iff _).mpr ⟨inferInstance, inferInstance⟩
    exact localized_iso_of_rlp_boundaries _ (h X)
  letI : Fibration d.p := (fibration_iff _).mpr d.hp
  letI := iso_of_trivFib d.p
  letI := iso_of_trivFib d.r
  have hir : L.map (d.i.app (op X)) ≫ L.map (d.r.app (op X)) = 𝟙 _ := by
    rw [← L.map_comp, ← NatTrans.comp_app, d.i_r, NatTrans.id_app, L.map_id]
  haveI : IsIso (L.map (d.i.app (op X))) := by
    rw [← Category.comp_id (L.map (d.i.app (op X))), ← IsIso.hom_inv_id
      (L.map (d.r.app (op X))), ← Category.assoc, hir, Category.id_comp]
    infer_instance
  rw [← d.fac, NatTrans.comp_app, Functor.map_comp]
  infer_instance

private lemma local_kan_weak_projectiveTrivial {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) {P Q : SimplicialPresheaf C}
    (p : P ⟶ Q) (hp : modelWeak M p)
    (hf : ∀ X : C, SSet.modelCategoryQuillen.J.rlp (p.app (op X)))
    (hPc : projectiveCofibrations C (initial.to P))
    (hQc : projectiveCofibrations C (initial.to Q))
    (hP : isHypercoverLocal J P) (hQ : isHypercoverLocal J Q) :
    projectiveTrivialFibrations C p := by
  have hP' := modelFibrant_of_cofibrant_hypercoverLocal J M hM P hPc hP
  have hQ' := modelFibrant_of_cofibrant_hypercoverLocal J M hM Q hQc hQ
  intro X
  haveI : SSet.KanComplex (P.obj (op X)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).mpr (hP.1 X)
  haveI : SSet.KanComplex (Q.obj (op X)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).mpr (hQ.1 X)
  exact localized_iso_kanFibration_rlp _ (hf X) (fibrant_weak_sectionwise_iso J M hM p hp hP' hQ' X)



private lemma locallyLifts_of_projective_square {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {A B U V : SimplicialPresheaf C} (i : A ⟶ B) (p : U ⟶ V)
    (a : A ⟶ U) (b : B ⟶ V) (ha : projectiveTrivialFibrations C a)
    (hb : projectiveTrivialFibrations C b) (h : i ≫ b = a ≫ p)
    {K L : SSet.{u}} (k : K ⟶ L) [Mono k] (hi : locallyLifts J k i) :
    locallyLifts J k p := by
  intro X x y sq
  have h₁ := ha X
  have h₂ := hb X
  rw [← SSet.rlp_monomorphisms] at h₁ h₂
  haveI : HasLiftingProperty (initial.to K) (a.app (op X)) :=
    h₁ _ (MorphismProperty.monomorphisms.infer_property _)
  let t : CommSq (initial.to _) (initial.to K) (a.app (op X)) x := ⟨initial.hom_ext _ _⟩
  have w (Y : C) : i.app (op Y) ≫ b.app (op Y) = a.app (op Y) ≫ p.app (op Y) :=
    NatTrans.congr_app h _
  haveI : HasLiftingProperty k (b.app (op X)) :=
    h₂ _ (MorphismProperty.monomorphisms.infer_property _)
  let v : CommSq (t.lift ≫ i.app (op X)) k (b.app (op X)) y :=
    ⟨by rw [Category.assoc, w, ← Category.assoc, t.fac_right, sq.w]⟩
  obtain ⟨S, hS, hs⟩ := hi X t.lift v.lift ⟨v.fac_left.symm⟩
  refine ⟨S, hS, ?_⟩
  intro Y g hg
  obtain ⟨l, h₃, h₄⟩ := hs g hg
  refine ⟨l ≫ a.app (op Y), ?_, ?_⟩
  · rw [← Category.assoc, h₃, Category.assoc, a.naturality, ← Category.assoc, t.fac_right]
  · rw [Category.assoc, ← w, ← Category.assoc, h₄, Category.assoc, b.naturality,
      ← Category.assoc, v.fac_right]

private lemma reduce_to_cofibrant_Kan {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M)
    (hr : ∀ {A B : SimplicialPresheaf C} (i : A ⟶ B),
      projectiveCofibrations C (initial.to A) → projectiveCofibrations C (initial.to B) →
      modelWeak M i → (∀ X : C, SSet.modelCategoryQuillen.J.rlp (i.app (op X))) →
      ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι i)
    {P Q : SimplicialPresheaf C} (p : P ⟶ Q) (hp : modelWeak M p)
    (hf : ∀ X : C, SSet.modelCategoryQuillen.J.rlp (p.app (op X)))
    (n : ℕ) : locallyLifts J (SSet.boundary.{u} n).ι p := by
  letI := M
  let W := weakEquivalences (SimplicialPresheaf C)
  let T := trivialFibrations (SimplicialPresheaf C)
  obtain ⟨B, b, _, hBc, hb⟩ := degreewiseFree_replacement Q
  let f := pullback.fst p b
  let g := pullback.snd p b
  obtain ⟨A, a, _, hAc, ha⟩ := degreewiseFree_replacement (pullback p b)
  have hta : T a := projectiveTrivial_is_modelTrivial J M hM _ ha
  have htb : T b := projectiveTrivial_is_modelTrivial J M hM _ hb
  have htf : T f := T.pullback_fst p b htb
  have htaf : projectiveTrivialFibrations C (a ≫ f) := by
    rw [← projectiveGenerators_rlp, projectiveGenerators_rlp_eq J M hM]
    exact T.comp_mem _ _ hta htf
  have fac : (a ≫ g) ≫ b = (a ≫ f) ≫ p := by
    rw [Category.assoc, Category.assoc, show g ≫ b = f ≫ p from pullback.condition.symm]
  have hw : W (a ≫ g) := by
    apply of_postcomp W _ b htb.2
    rw [fac]
    exact W.comp_mem _ _ (T.comp_mem _ _ hta htf).2 hp
  have hk (X : C) : SSet.modelCategoryQuillen.J.rlp ((a ≫ g).app (op X)) := by
    rw [NatTrans.comp_app]
    exact (SSet.modelCategoryQuillen.J.rlp).comp_mem _ _
      (modelFib_sectionwiseKan J M hM _ hta.1 X)
      ((SSet.modelCategoryQuillen.J.rlp).of_isPullback
        ((IsPullback.of_hasPullback p b).map ((evaluation Cᵒᵖ SSet.{u}).obj (op X))) (hf X))
  exact locallyLifts_of_projective_square J _ p _ b htaf hb fac _ (hr _ hAc hBc hw hk n)


end


section
open MonoidalCategory

private lemma finite_po {A B D : SSet.{u}} [A.Finite] [B.Finite] [D.Finite]
    (f : A ⟶ B) (g : A ⟶ D) : (pushout f g).Finite := by
  apply SSet.finite_of_isColimit (pushoutIsPushout f g)
  rintro (_ | _ | _) <;> dsimp <;> infer_instance

private def finiteLocal {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (W : MorphismProperty SSet.{u}) : MorphismProperty (SimplicialPresheaf C) :=
  fun A B i => ∀ {K L : SSet.{u}} [K.Finite] [L.Finite] (k : K ⟶ L)
    (X : C) (a : K ⟶ A.obj (op X)) (b : L ⟶ B.obj (op X)), CommSq a k (i.app (op X)) b →
    locallyOver J X fun Y g =>
      ∃ (D E : SSet.{u}) (_ : D.Finite) (_ : E.Finite) (j : D ⟶ E) (_ : W j)
        (x : K ⟶ D) (y : L ⟶ E) (s : D ⟶ A.obj (op Y)) (t : E ⟶ B.obj (op Y)),
        x ≫ j = k ≫ y ∧ s ≫ i.app (op Y) = j ≫ t ∧
        x ≫ s = a ≫ A.map g.op ∧ y ≫ t = b ≫ B.map g.op

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  (W : MorphismProperty SSet.{u})

private lemma finiteLocal_retract : (finiteLocal J W).IsStableUnderRetracts := by
  constructor
  intro A B A' B' i i' r h K L _ _ k X a b sq
  have hsq : CommSq (a ≫ r.i.left.app (op X)) k (i'.app (op X))
      (b ≫ r.i.right.app (op X)) := ⟨by
    have e : r.i.left.app (op X) ≫ i'.app (op X) = i.app (op X) ≫ r.i.right.app (op X) :=
      NatTrans.congr_app r.i.w _
    rw [Category.assoc, e, ← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨S,hS,hs⟩ := h k X _ _ hsq
  refine ⟨S,hS,?_⟩
  intro Y g hg
  obtain ⟨D,E,d,e,j,hj,x,y,s,t,hx,ht,ha,hb⟩ := hs g hg
  have he : r.r.left.app (op Y) ≫ i.app (op Y) = i'.app (op Y) ≫ r.r.right.app (op Y) :=
    NatTrans.congr_app r.r.w _
  have hl : r.i.left ≫ r.r.left = 𝟙 A := congrArg Arrow.Hom.left r.retract
  have hr : r.i.right ≫ r.r.right = 𝟙 B := congrArg Arrow.Hom.right r.retract
  refine ⟨D,E,d,e,j,hj,x,y,s ≫ r.r.left.app (op Y),t ≫ r.r.right.app (op Y),hx,?_,?_,?_⟩
  · rw [Category.assoc, he, ← Category.assoc, ht, Category.assoc]
  · rw [← Category.assoc, ha, Category.assoc, (show A'.map g.op ≫ r.r.left.app (op Y) = r.r.left.app (op X) ≫ A.map g.op from r.r.left.naturality _), Category.assoc,
      ← Category.assoc (r.i.left.app _), ← NatTrans.comp_app, hl, NatTrans.id_app]
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  · rw [← Category.assoc, hb, Category.assoc, (show B'.map g.op ≫ r.r.right.app (op Y) = r.r.right.app (op X) ≫ B.map g.op from r.r.right.naturality _), Category.assoc,
      ← Category.assoc (r.i.right.app _), ← NatTrans.comp_app, hr, NatTrans.id_app]
    exact congrArg (_ ≫ ·) (Category.id_comp _)

private lemma finiteLocal_mult [W.IsMultiplicative] [W.IsStableUnderCobaseChange] :
    (finiteLocal J W).IsMultiplicative where
  id_mem A := by
    intro K L _ _ k X a b sq
    have he : a = k ≫ b := by simpa using sq.w
    refine ⟨⊤,J.top_mem _,?_⟩
    intro Y g _
    exact ⟨L,L,inferInstance,inferInstance,𝟙 _, W.id_mem _, k, 𝟙 _, b ≫ A.map g.op,
      b ≫ A.map g.op, rfl, by simp, by rw [he, Category.assoc], by simp⟩
  comp_mem := by
    intro A B F i p hi hp K L _ _ k X a b sq
    have hs : CommSq (a ≫ i.app (op X)) k (p.app (op X)) b :=
      ⟨by rw [Category.assoc, ← NatTrans.comp_app, sq.w]⟩
    refine locallyOver_bind (hp k X _ b hs) ?_
    rintro Y g ⟨D,E,d,e,j,hj,x,y,s,t,hx,ht,ha,hb⟩
    have hsq : CommSq (a ≫ A.map g.op) x (i.app (op Y)) s := ⟨by
      rw [Category.assoc,i.naturality,ha,Category.assoc]⟩
    obtain ⟨S,hS,hs⟩ := hi x Y _ _ hsq
    refine ⟨S,hS,?_⟩
    intro Z l hl
    obtain ⟨D',E',d',e',j',hj',x',y',s',t',hx',ht',ha',hb'⟩ := hs l hl
    let m := pushout.inl y' j
    let v := pushout.inr y' j
    have hw : y' ≫ t' ≫ p.app (op Z) = j ≫ t ≫ F.map l.op := by
      rw [← Category.assoc, hb', Category.assoc, p.naturality, ← Category.assoc, ht, Category.assoc]
    let z := pushout.desc _ _ hw
    have hm : W m := W.of_isPushout (IsPushout.of_hasPushout y' j) hj
    refine ⟨D',_,d',finite_po y' j,j' ≫ m,W.comp_mem _ _ hj' hm,x', y ≫ v,s',z,?_,?_,?_,?_⟩
    · rw [← Category.assoc, hx', Category.assoc, show y' ≫ m = j ≫ v from pushout.condition,
        ← Category.assoc, hx, Category.assoc]
    · rw [NatTrans.comp_app, ← Category.assoc, ht', Category.assoc, Category.assoc,
        show m ≫ z = _ from pushout.inl_desc _ _ _]
    · rw [ha', op_comp, Functor.map_comp, Category.assoc]
    · rw [Category.assoc, show v ≫ z = _ from pushout.inr_desc _ _ _, ← Category.assoc, hb,
        op_comp, Functor.map_comp, Category.assoc]

private lemma finiteLocal_filtered :
    (finiteLocal J W).IsStableUnderFilteredColimits.{u,u} where
  isStableUnderColimitsOfShape K _ _ := by
    constructor
    intro U V cU cV hcU hcV t ht p hp A B _ _ i X a b sq
    let E := (evaluation Cᵒᵖ SSet.{u}).obj (op X)
    let dU := isColimitOfPreserves E hcU
    let dV := isColimitOfPreserves E hcV
    obtain ⟨r, ar, har⟩ := IsFinitelyPresentable.exists_hom_of_isColimit dU a
    obtain ⟨s, bs, hbs⟩ := IsFinitelyPresentable.exists_hom_of_isColimit dV b
    let j := IsFiltered.max r s
    let aj : A ⟶ (U.obj j).obj (op X) := ar ≫ (U.map (IsFiltered.leftToMax r s)).app (op X)
    let bj : B ⟶ (V.obj j).obj (op X) := bs ≫ (V.map (IsFiltered.rightToMax r s)).app (op X)
    have haj : aj ≫ (cU.ι.app j).app (op X) = a := by
      exact ((Category.assoc _ _ _).trans
        (congrArg (ar ≫ ·) (congrArg (fun f => f.app (op X))
          (cU.w (IsFiltered.leftToMax r s))))).trans har
    have hbj : bj ≫ (cV.ι.app j).app (op X) = b := by
      exact ((Category.assoc _ _ _).trans
        (congrArg (bs ≫ ·) (congrArg (fun f => f.app (op X))
          (cV.w (IsFiltered.rightToMax r s))))).trans hbs
    have hj : (aj ≫ (t.app j).app (op X)) ≫ (cV.ι.app j).app (op X) =
        (i ≫ bj) ≫ (cV.ι.app j).app (op X) := by
      calc
        _ = a ≫ p.app (op X) := by
          have h := congrArg (fun f => f.app (op X)) (hp j).symm
          change (t.app j).app (op X) ≫ (cV.ι.app j).app (op X) =
            (cU.ι.app j).app (op X) ≫ p.app (op X) at h
          rw [Category.assoc, h, ← Category.assoc, haj]
        _ = i ≫ b := sq.w
        _ = _ := by rw [Category.assoc, hbj]
    letI : Fact ((Cardinal.aleph0 : Cardinal.{u}).IsRegular) := Cardinal.fact_isRegular_aleph0
    letI : IsCardinalFiltered K (Cardinal.aleph0 : Cardinal.{u}) :=
      (isCardinalFiltered_aleph0_iff.{u} K).mpr inferInstance
    obtain ⟨k, f, hf⟩ := IsCardinalPresentable.exists_eq_of_isColimit'
      (Cardinal.aleph0 : Cardinal.{u}) dV (aj ≫ (t.app j).app (op X)) (i ≫ bj) hj
    let ak : A ⟶ (U.obj k).obj (op X) := aj ≫ (U.map f).app (op X)
    let bk : B ⟶ (V.obj k).obj (op X) := bj ≫ (V.map f).app (op X)
    have hs : CommSq ak i ((t.app k).app (op X)) bk := ⟨by
      have hn := congrArg (fun p => p.app (op X)) (t.naturality f)
      change (U.map f).app (op X) ≫ (t.app k).app (op X) =
        (t.app j).app (op X) ≫ (V.map f).app (op X) at hn
      change (aj ≫ (t.app j).app (op X)) ≫ (V.map f).app (op X) =
        (i ≫ bj) ≫ (V.map f).app (op X) at hf
      dsimp only [ak, bk]
      simpa only [Category.assoc, hn] using hf⟩
    have hak : ak ≫ (cU.ι.app k).app (op X) = a :=
      ((Category.assoc _ _ _).trans
        (congrArg (aj ≫ ·) (congrArg (fun f => f.app (op X)) (cU.w f)))).trans haj
    have hbk : bk ≫ (cV.ι.app k).app (op X) = b :=
      ((Category.assoc _ _ _).trans
        (congrArg (bj ≫ ·) (congrArg (fun f => f.app (op X)) (cV.w f)))).trans hbj
    obtain ⟨R,hR,hr⟩ := ht k i X _ _ hs
    refine ⟨R,hR,?_⟩
    intro Y g hg
    obtain ⟨D,T,d,e,j',hj,x,y,s,z,hx,hw,ha,hb⟩ := hr g hg
    have h : (cU.ι.app k).app (op Y) ≫ p.app (op Y) =
        (t.app k).app (op Y) ≫ (cV.ι.app k).app (op Y) := NatTrans.congr_app (hp k) _
    refine ⟨D,T,d,e,j',hj,x,y,s ≫ (cU.ι.app k).app (op Y),
      z ≫ (cV.ι.app k).app (op Y),hx,?_,?_,?_⟩
    · rw [Category.assoc, h, ← Category.assoc, hw, Category.assoc]
    · rw [← Category.assoc, ha, Category.assoc, (cU.ι.app k).naturality, ← Category.assoc, hak]
      rfl
    · rw [← Category.assoc, hb, Category.assoc, (cV.ι.app k).naturality, ← Category.assoc, hbk]
      rfl

private lemma sigma_one_pushout {P : Type v} [Category.{u} P] [HasCoproducts.{u} P]
    {I : Type u} {A B : I → P} (f : ∀ i, A i ⟶ B i) (k : I)
    (h : ∀ i, i ≠ k → IsIso (f i)) :
    IsPushout (Limits.Sigma.ι A k) (f k) (Limits.Sigma.map f) (Limits.Sigma.ι B k) := by
  classical
  apply IsPushout.mk' (Limits.Sigma.ι_map f k)
  · intro T a b ha hb
    apply Limits.Sigma.hom_ext
    intro i
    by_cases e : i = k
    · subst i
      exact hb
    · letI := h i e
      rw [← cancel_epi (f i), ← Category.assoc, ← Limits.Sigma.ι_map, Category.assoc, ha,
        ← Category.assoc, Limits.Sigma.ι_map, Category.assoc]
  · intro T a b hab
    let d (i : I) : B i ⟶ T := if hi : i = k then eqToHom (congrArg B hi) ≫ b else
      letI := h i hi
      inv (f i) ≫ Limits.Sigma.ι A i ≫ a
    refine ⟨Limits.Sigma.desc d, ?_, ?_⟩
    · apply Limits.Sigma.hom_ext
      intro i
      rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc]
      by_cases e : i = k
      · subst i
        simpa [d] using hab.symm
      · letI := h i e
        simp [d,e]
    · simp [d]

private lemma sigma_finite_support {P : Type v} [Category.{u} P] [HasCoproducts.{u} P]
    (V : MorphismProperty P) [V.IsMultiplicative] [V.RespectsIso] [V.IsStableUnderCobaseChange]
    {I : Type u} (s : Finset I) {A B : I → P} (f : ∀ i, A i ⟶ B i) (h : ∀ i, V (f i))
    (hs : ∀ i, i ∉ s → IsIso (f i)) : V (Limits.Sigma.map f) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    haveI : ∀ i, IsIso (f i) := fun i => hs i (by simp)
    exact V.of_isIso _
  | insert k s hk ih =>
    let D (i : I) := if i = k then B i else A i
    have ff (i : I) : ∃ (p : A i ⟶ D i) (q : D i ⟶ B i),
        V p ∧ V q ∧ p ≫ q = f i ∧ (i ≠ k → IsIso p) ∧ (i ∉ s → IsIso q) := by
      dsimp only [D]
      by_cases hi : i = k
      · rw [if_pos hi]
        exact ⟨f i, 𝟙 _, h i, V.id_mem _, Category.comp_id _, fun hn => (hn (by assumption)).elim,
          fun _ => by infer_instance⟩
      · rw [if_neg hi]
        exact ⟨𝟙 _, f i, V.id_mem _, h i, Category.id_comp _, fun _ => by infer_instance,
          fun hn => hs i (by simp [hi,hn])⟩
    choose p q hp hq he hi hj using ff
    have he' : Limits.Sigma.map p ≫ Limits.Sigma.map q = Limits.Sigma.map f := by
      rw [Limits.Sigma.map_comp_map, funext he]
    rw [← he']
    exact V.comp_mem _ _ (V.of_isPushout (sigma_one_pushout p k hi) (hp k)) (ih q hq hj)

open CoproductsFromFiniteFiltered in
private lemma sigma_filtered {P : Type v} [Category.{u} P] [HasColimitsOfSize.{u,u} P]
    (V : MorphismProperty P) [V.IsMultiplicative] [V.RespectsIso] [V.IsStableUnderCobaseChange]
    [V.IsStableUnderFilteredColimits.{u,u}] : V.IsStableUnderCoproducts.{u} := by
  classical
  constructor
  intro I
  apply IsStableUnderCoproductsOfShape.mk
  intro A B _ _ f h
  let t : Discrete.functor A ⟶ Discrete.functor B := Discrete.natTrans fun i => f i.as
  let s := (liftToFinset P I).map t
  have hs : V.functorCategory _ s := by
    intro S
    exact sigma_finite_support V (Finset.univ : Finset S) (fun i => f i.val.as)
      (fun i => h _) (fun i hn => (hn (Finset.mem_univ _)).elim)
  exact IsStableUnderColimitsOfShape.condition (W := V) _ _ _ _
    (isColimitFiniteSubproductsCocone A) (isColimitFiniteSubproductsCocone B)
    s hs _ (by
      intro S
      apply Limits.Sigma.hom_ext
      intro i
      simp [s, liftToFinset, t, finiteSubcoproductsCocone]
      erw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc])

private def smallPieces {A : SSet.{u}} (s : Finset A.N) : A.Subcomplex :=
  ⨆ i : s, i.val.subcomplex

private lemma smallPieces_finite {A : SSet.{u}} (s : Finset A.N) :
    SSet.Finite (smallPieces s) := by
  apply (SSet.finite_iSup_iff _).mpr
  intro i
  change SSet.Finite (SSet.Subcomplex.ofSimplex i.val.simplex)
  infer_instance

private lemma smallPieces_mono {A : SSet.{u}} :
    Monotone (smallPieces (A := A)) := by
  intro s t h
  exact iSup_le fun i => le_iSup (fun j : t => j.val.subcomplex) ⟨i.val,h i.property⟩

private lemma smallPieces_top {A : SSet.{u}} {I : Type u} (T : I → A.Subcomplex)
    (h : ∀ s : Finset A.N, ∃ i, smallPieces s ≤ T i) : ⨆ i, T i = ⊤ := by
  classical
  apply top_unique
  rw [← SSet.N.iSup_subcomplex_eq_top]
  apply iSup_le
  intro i
  obtain ⟨j,hj⟩ := h {i}
  exact le_trans (le_iSup (fun k : ({i} : Finset A.N) => k.val.subcomplex)
    ⟨i,Finset.mem_singleton_self _⟩) (hj.trans (le_iSup T j))

private lemma smallPieces_union {A B : SSet.{u}} (f : A ⟶ B)
    (s : Finset A.N) (t : Finset B.N) :
    SSet.Finite ((smallPieces s).image f ⊔ smallPieces t : B.Subcomplex) := by
  rw [sup_eq_iSup]
  apply (SSet.finite_iSup_iff _).mpr
  rintro (_ | _)
  · exact smallPieces_finite t
  · haveI := smallPieces_finite s
    exact SSet.finite_of_epi ((smallPieces s).toImage f)

private def partsCocone {I : Type u} [Preorder I] {A : SSet.{u}}
    (T : I → A.Subcomplex) (h : Monotone T) :
    Cocone (h.functor ⋙ SSet.Subcomplex.toSSetFunctor) where
  pt := A
  ι.app i := (T i).ι
  ι.naturality _ _ _ := rfl

private noncomputable def partsColimit {I : Type u} [Preorder I] [IsFiltered I]
    {A : SSet.{u}} (T : I → A.Subcomplex) (h : Monotone T) (e : ⨆ i, T i = ⊤) :
    IsColimit (partsCocone T h) :=
  IsColimit.ofIsoColimit (isColimitOfPreserves SSet.Subcomplex.toSSetFunctor
    (CompleteLattice.colimitCocone h.functor).isColimit)
    (Cocone.ext (SSet.Subcomplex.eqToIso e ≪≫ SSet.Subcomplex.topIso A) (by
      intro i
      change SSet.Subcomplex.homOfLE (le_iSup T i) ≫
        (SSet.Subcomplex.eqToIso e ≪≫ SSet.Subcomplex.topIso A).hom = (T i).ι
      simp))

private lemma finiteSquare_stage {I : Type u} [SmallCategory I] [IsFiltered I]
    {U V : I ⥤ SSet.{u}} {cU : Cocone U} {cV : Cocone V}
    (hcU : IsColimit cU) (hcV : IsColimit cV)
    (t : U ⟶ V) (p : cU.pt ⟶ cV.pt) (hp : ∀ j, cU.ι.app j ≫ p = t.app j ≫ cV.ι.app j)
    {K L : SSet.{u}} [K.Finite] [L.Finite] (i : K ⟶ L)
    (a : K ⟶ cU.pt) (b : L ⟶ cV.pt) (sq : CommSq a i p b) :
    ∃ (j : I) (x : K ⟶ U.obj j) (y : L ⟶ V.obj j),
      x ≫ t.app j = i ≫ y ∧ x ≫ cU.ι.app j = a ∧ y ≫ cV.ι.app j = b := by
  obtain ⟨r, ar, har⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcU a
  obtain ⟨s, bs, hbs⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcV b
  let j := IsFiltered.max r s
  let aj := ar ≫ U.map (IsFiltered.leftToMax r s)
  let bj := bs ≫ V.map (IsFiltered.rightToMax r s)
  have haj : aj ≫ cU.ι.app j = a := by unfold aj; rw [Category.assoc, cU.w, har]
  have hbj : bj ≫ cV.ι.app j = b := by unfold bj; rw [Category.assoc, cV.w, hbs]
  have hj : (aj ≫ t.app j) ≫ cV.ι.app j = (i ≫ bj) ≫ cV.ι.app j := by
    rw [Category.assoc, ← hp, ← Category.assoc, haj, sq.w, Category.assoc, hbj]
  letI : Fact ((Cardinal.aleph0 : Cardinal.{u}).IsRegular) := Cardinal.fact_isRegular_aleph0
  letI : IsCardinalFiltered I (Cardinal.aleph0 : Cardinal.{u}) :=
    (isCardinalFiltered_aleph0_iff.{u} I).mpr inferInstance
  obtain ⟨k, f, hf⟩ := IsCardinalPresentable.exists_eq_of_isColimit'
    (Cardinal.aleph0 : Cardinal.{u}) hcV (aj ≫ t.app j) (i ≫ bj) hj
  refine ⟨k,aj ≫ U.map f,bj ≫ V.map f,?_,?_,?_⟩
  · rw [Category.assoc,t.naturality,← Category.assoc,hf,Category.assoc]
  · rw [Category.assoc,cU.w,haj]
  · rw [Category.assoc,cV.w,hbj]

private lemma pushout_colimit {I : Type u} [SmallCategory I]
    {A B F : I ⥤ SSet.{u}} {cA : Cocone A} {cB : Cocone B} {cF : Cocone F}
    (ha : IsColimit cA) (hb : IsColimit cB) (hf : IsColimit cF)
    {E : SSet.{u}} {l : cA.pt ⟶ cF.pt} {i : cA.pt ⟶ cB.pt}
    {m : cF.pt ⟶ E} {v : cB.pt ⟶ E} (h : IsPushout l i m v)
    (f : A ⟶ F) (g : A ⟶ B)
    (hl : ∀ j, f.app j ≫ cF.ι.app j = cA.ι.app j ≫ l)
    (hi : ∀ j, g.app j ≫ cB.ι.app j = cA.ι.app j ≫ i) :
    ∃ (w : pushout f g ⟶ (const I).obj E),
      (Nonempty (IsColimit (Cocone.mk E w))) ∧
      (∀ j, (pushout.inl f g).app j ≫ w.app j = cF.ι.app j ≫ m) ∧
      (∀ j, (pushout.inr f g).app j ≫ w.app j = cB.ι.app j ≫ v) := by
  have e : f ≫ cF.ι ≫ (const I).map m = g ≫ cB.ι ≫ (const I).map v := by
    ext j : 2
    change f.app j ≫ cF.ι.app j ≫ m = g.app j ≫ cB.ι.app j ≫ v
    rw [← Category.assoc,hl,Category.assoc,h.w,← Category.assoc,← hi,Category.assoc]
  let w := pushout.desc _ _ e
  have hw (j : I) : (pushout.inl f g).app j ≫ w.app j = cF.ι.app j ≫ m :=
    NatTrans.congr_app (pushout.inl_desc _ _ e) _
  have hw' (j : I) : (pushout.inr f g).app j ≫ w.app j = cB.ι.app j ≫ v :=
    NatTrans.congr_app (pushout.inr_desc _ _ e) _
  refine ⟨w,⟨?_⟩,hw,hw'⟩
  let L (s : Cocone (pushout f g)) := Cocone.mk s.pt (pushout.inl f g ≫ s.ι)
  let R (s : Cocone (pushout f g)) := Cocone.mk s.pt (pushout.inr f g ≫ s.ι)
  have hc (s : Cocone (pushout f g)) : l ≫ hf.desc (L s) = i ≫ hb.desc (R s) := by
    apply ha.hom_ext
    intro j
    rw [← Category.assoc,← hl, Category.assoc,hf.fac,← Category.assoc,← hi, Category.assoc,hb.fac]
    exact NatTrans.congr_app (pushout.condition_assoc (f := f) (g := g) s.ι) j
  refine { desc := fun s => h.desc _ _ (hc s), fac := ?_, uniq := ?_ }
  · intro s j
    change w.app j ≫ _ = _
    apply ((IsPushout.of_hasPushout f g).map ((evaluation I SSet.{u}).obj j)).hom_ext
    · change (pushout.inl f g).app j ≫ w.app j ≫ _ = _
      rw [← Category.assoc, hw, Category.assoc,h.inl_desc]
      exact hf.fac (L s) j
    · change (pushout.inr f g).app j ≫ w.app j ≫ _ = _
      rw [← Category.assoc, hw', Category.assoc,h.inr_desc]
      exact hb.fac (R s) j
  · intro s z hz
    apply h.hom_ext
    · rw [h.inl_desc]
      apply hf.hom_ext
      intro j
      rw [← Category.assoc,← hw,Category.assoc,hf.fac]
      exact congrArg ((pushout.inl f g).app j ≫ ·) (hz j)
    · rw [h.inr_desc]
      apply hb.hom_ext
      intro j
      rw [← Category.assoc,← hw',Category.assoc,hb.fac]
      exact congrArg ((pushout.inr f g).app j ≫ ·) (hz j)

private def partsMap {I : Type u} [Preorder I] {A B : SSet.{u}} (i : A ⟶ B)
    {T : I → A.Subcomplex} {S : I → B.Subcomplex}
    (h : Monotone T) (h' : Monotone S) (e : ∀ j, (T j).image i ≤ S j) :
    h.functor ⋙ SSet.Subcomplex.toSSetFunctor ⟶ h'.functor ⋙ SSet.Subcomplex.toSSetFunctor where
  app j := (T j).toImage i ≫ SSet.Subcomplex.homOfLE (e j)
  naturality _ _ _ := rfl

private lemma finiteSquare_pushout {A B F E : SSet.{u}} {l : A ⟶ F} {i : A ⟶ B}
    {m : F ⟶ E} {v : B ⟶ E} (h : IsPushout l i m v)
    {K L : SSet.{u}} [K.Finite] [L.Finite] (k : K ⟶ L)
    (a : K ⟶ F) (b : L ⟶ E) (sq : CommSq a k m b) :
    ∃ (A' B' F' E' : SSet.{u}) (_ : A'.Finite) (_ : B'.Finite) (_ : F'.Finite)
      (l' : A' ⟶ F') (i' : A' ⟶ B') (m' : F' ⟶ E') (v' : B' ⟶ E') (_ : IsPushout l' i' m' v')
      (s : A' ⟶ A) (t : B' ⟶ B) (u : F' ⟶ F) (w : E' ⟶ E) (x : K ⟶ F') (y : L ⟶ E'),
      s ≫ l = l' ≫ u ∧ s ≫ i = i' ≫ t ∧ u ≫ m = m' ≫ w ∧ t ≫ v = v' ≫ w ∧
      x ≫ m' = k ≫ y ∧ x ≫ u = a ∧ y ≫ w = b := by
  classical
  let I := ULift.{0} (Finset A.N × Finset B.N × Finset F.N)
  let T (j : I) := smallPieces j.down.1
  let S (j : I) := (T j).image i ⊔ smallPieces j.down.2.1
  let D (j : I) := (T j).image l ⊔ smallPieces j.down.2.2
  have hm : Monotone T := fun _ _ h => smallPieces_mono h.1
  have hm' : Monotone S := fun _ _ h => sup_le_sup
    (SSet.Subcomplex.image_monotone i (hm h)) (smallPieces_mono h.2.1)
  have hm'' : Monotone D := fun _ _ h => sup_le_sup
    (SSet.Subcomplex.image_monotone l (hm h)) (smallPieces_mono h.2.2)
  let hA := partsColimit T hm (smallPieces_top T fun s => ⟨⟨(s,∅,∅)⟩, le_rfl⟩)
  let hB := partsColimit S hm' (smallPieces_top S fun s => ⟨⟨(∅,s,∅)⟩,le_sup_right⟩)
  let hF := partsColimit D hm'' (smallPieces_top D fun s => ⟨⟨(∅,∅,s)⟩,le_sup_right⟩)
  let f := partsMap l hm hm'' fun _ => le_sup_left
  let g := partsMap i hm hm' fun _ => le_sup_left
  obtain ⟨w, ⟨hw⟩, e, e'⟩ := pushout_colimit hA hB hF h f g (fun _ => rfl) (fun _ => rfl)
  obtain ⟨j,x,y,hx,ha,hb⟩ := finiteSquare_stage hF hw (pushout.inl f g) m
    (fun j => (e j).symm) k a b sq
  exact ⟨T j,S j,D j,_,smallPieces_finite _,smallPieces_union i _ _,smallPieces_union l _ _,
    _,_,_,_,(IsPushout.of_hasPushout f g).map ((evaluation I SSet.{u}).obj j),
    (T j).ι,(S j).ι,(D j).ι,w.app j,x,y,rfl,rfl,(e j).symm,(e' j).symm,hx,ha,hb⟩

private lemma finiteLocal_po [W.IsStableUnderCobaseChange] :
    (finiteLocal J W).IsStableUnderCobaseChange := by
  constructor
  intro A B F E i l m v h hi K L _ _ k X a b sq
  obtain ⟨A',B',F',E',dA,dB,dF,l',i',m',v',h',s,t,u,w,x,y,hl,hi',hm,hv,hx,ha,hb⟩ :=
    finiteSquare_pushout (h.map ((evaluation Cᵒᵖ SSet.{u}).obj (op X))) k a b sq
  change s ≫ l.app (op X) = _ at hl
  change s ≫ i.app (op X) = _ at hi'
  change u ≫ m.app (op X) = _ at hm
  change t ≫ v.app (op X) = _ at hv
  obtain ⟨R,hR,hr⟩ := hi i' X s t ⟨hi'⟩
  refine ⟨R,hR,?_⟩
  intro Y o ho
  obtain ⟨D,T,d,e,j,hj,r,q,c,z,hrq,hcz,hs,ht⟩ := hr o ho
  let d₁ := pushout.inl l' r
  let d₂ := pushout.inr l' r
  let e₁ := pushout.inl d₂ j
  let e₂ := pushout.inr d₂ j
  have hd : l' ≫ u ≫ F.map o.op = r ≫ c ≫ l.app (op Y) := by
    rw [← Category.assoc,← hl, Category.assoc, ← l.naturality, ← Category.assoc,← hs,
      Category.assoc]
  let d' := pushout.desc _ _ hd
  have he : d₂ ≫ d' ≫ m.app (op Y) = j ≫ z ≫ v.app (op Y) := by
    have hw : l.app (op Y) ≫ m.app (op Y) = i.app (op Y) ≫ v.app (op Y) :=
      NatTrans.congr_app h.w _
    rw [← Category.assoc,show d₂ ≫ d' = _ from pushout.inr_desc _ _ _,Category.assoc,hw,
      ← Category.assoc, hcz, Category.assoc]
  let e' := pushout.desc _ _ he
  have hw : l' ≫ d₁ ≫ e₁ = i' ≫ q ≫ e₂ := by
    rw [← Category.assoc,show l' ≫ d₁ = r ≫ d₂ from pushout.condition,Category.assoc,
      show d₂ ≫ e₁ = j ≫ e₂ from pushout.condition,← Category.assoc,hrq,Category.assoc]
  let y' := h'.desc _ _ hw
  haveI := finite_po l' r
  refine ⟨_,_,finite_po l' r,finite_po d₂ j,e₁,
    W.of_isPushout (IsPushout.of_hasPushout d₂ j) hj,x ≫ d₁,y ≫ y',d',e',?_,?_,?_,?_⟩
  · rw [Category.assoc,← show m' ≫ y' = _ from h'.inl_desc _ _ _,← Category.assoc,hx,
      Category.assoc]
  · exact (pushout.inl_desc _ _ he).symm
  · rw [Category.assoc, show d₁ ≫ d' = _ from pushout.inl_desc _ _ _, ← Category.assoc, ha]
  · have hy : y' ≫ e' = w ≫ E.map o.op := by
      apply h'.hom_ext
      · rw [← Category.assoc,show m' ≫ y' = _ from h'.inl_desc _ _ _, Category.assoc,
          show e₁ ≫ e' = _ from pushout.inl_desc _ _ _, ← Category.assoc,
          show d₁ ≫ d' = _ from pushout.inl_desc _ _ _, Category.assoc,m.naturality,
          ← Category.assoc,hm,Category.assoc]
      · rw [← Category.assoc,show v' ≫ y' = _ from h'.inr_desc _ _ _, Category.assoc,
          show e₂ ≫ e' = _ from pushout.inr_desc _ _ _, ← Category.assoc,ht,Category.assoc,
          v.naturality,← Category.assoc,hv,Category.assoc]
    rw [Category.assoc,hy,← Category.assoc,hb]

private lemma finiteLocal_closure [W.IsMultiplicative] [W.IsStableUnderCobaseChange]
    (I : MorphismProperty (SimplicialPresheaf C)) [HasSmallObjectArgument.{u} I]
    (hI : I ≤ finiteLocal J W) : I.rlp.llp ≤ finiteLocal J W := by
  letI := finiteLocal_retract J W
  letI := finiteLocal_mult J W
  letI := finiteLocal_po J W
  letI := finiteLocal_filtered J W
  letI := sigma_filtered (finiteLocal J W)
  rw [llp_rlp_of_hasSmallObjectArgument, retracts_le_iff, transfiniteCompositions_le_iff,
    pushouts_le_iff, coproducts_le_iff]
  exact hI

-- Apply the local closure argument on a point. Finiteness lets us use the
-- identity square to exhibit the original arrow as a retract of a witness.

set_option maxHeartbeats 800000 in
private lemma finite_saturation [W.IsMultiplicative] [W.IsStableUnderCobaseChange]
    [W.IsStableUnderRetracts] (h : SSet.modelCategoryQuillen.J ≤ W)
    {S T : SSet.{u}} [S.Finite] [T.Finite] (c : S ⟶ T)
    (hc : SSet.anodyneExtensions c) : W c := by
  let J : GrothendieckTopology (Discrete (ULift.{u} Unit)) := ⊥
  let F : SSet.{u} ⥤ SimplicialPresheaf (Discrete (ULift.{u} Unit)) := Functor.const _
  let V := finiteLocal J W
  let Z := V.inverseImage F
  letI : V.IsMultiplicative := finiteLocal_mult J W
  letI : V.IsStableUnderCobaseChange := finiteLocal_po J W
  letI : V.IsStableUnderRetracts := finiteLocal_retract J W
  letI : V.IsStableUnderFilteredColimits.{u,u} := finiteLocal_filtered J W
  letI : Z.IsStableUnderCobaseChange := by
    constructor
    intro A B C D f g u v hs hf
    exact V.of_isPushout (hs.map F) hf
  letI : Z.IsStableUnderFilteredColimits.{u,u} := by
    constructor
    intro I _ _
    constructor
    intro U U' a b ha hb t ht g hg
    exact IsStableUnderColimitsOfShape.condition (W := V) _ _ _ _
      (isColimitOfPreserves F ha) (isColimitOfPreserves F hb) (whiskerRight t F)
      (fun j => ht j) (F.map g) (by
        intro j
        simp only [Functor.mapCocone_ι_app, whiskerRight_app, ← Functor.map_comp, hg])
  letI := sigma_filtered Z
  have sub : SSet.anodyneExtensions ≤ Z := by
    rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositions, retracts_le_iff,
      transfiniteCompositions_le_iff,pushouts_le_iff,coproducts_le_iff]
    intro A B i hi
    have hh := h _ hi
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n,hn⟩ := hi
    cases hn with
    | mk k =>
      intro K L _ _ m X a b sq
      refine ⟨⊤,J.top_mem _,?_⟩
      intro Y o ho
      exact ⟨(SSet.horn (n+1) k : SSet.{u}),SSet.stdSimplex.obj (SimplexCategory.mk (n+1)),inferInstance,inferInstance,(SSet.horn (n+1) k).ι,hh,
        a,b,𝟙 _,𝟙 _,sq.w,by simp <;> rfl,rfl,rfl⟩
  let X : Discrete (ULift.{u} Unit) := ⟨⟨()⟩⟩
  obtain ⟨R,hR,hr⟩ := sub _ hc c X (𝟙 S) (𝟙 T)
    (show CommSq (𝟙 S) c c (𝟙 T) from ⟨by simp⟩)
  have ht : R = ⊤ := GrothendieckTopology.bot_covering.mp hR
  obtain ⟨D,E,d,e,j,hj,x,y,s,t,hx,hs,ha,hb⟩ := hr (𝟙 X) (by rw [ht]; trivial)
  have ha' : x ≫ s = 𝟙 S := ha.trans (Category.id_comp _)
  have hb' : y ≫ t = 𝟙 T := hb.trans (Category.id_comp _)
  exact of_retract (show RetractArrow c j from
    ⟨Arrow.homMk x y hx,Arrow.homMk s t hs,Arrow.hom_ext _ _ ha' hb'⟩) hj


private lemma anodyne_mono : SSet.anodyneExtensions.{u} ≤ monomorphisms SSet.{u} := by
  rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositions, retracts_le_iff,
    transfiniteCompositions_le_iff,pushouts_le_iff,coproducts_le_iff]
  exact SSet.modelCategoryQuillen.J_le_monomorphisms

private lemma finiteLocal_cover {A B : SimplicialPresheaf C} {i : A ⟶ B}
    (hi : finiteLocal J SSet.anodyneExtensions i) : localAnodyneCover J i := by
  intro K _ X x
  obtain ⟨S,hS,hs⟩ := hi (initial.to K) X (initial.to _) x ⟨initial.hom_ext _ _⟩
  refine ⟨S,hS,?_⟩
  intro Y g hg
  obtain ⟨D,E,_,e,j,hj,_,y,s,t,_,hw,_,hb⟩ := hs g hg
  exact ⟨D,E,e,j,anodyne_mono _ hj,hj,s,t,y,hw.symm,hb⟩

open CoproductsFromFiniteFiltered in
private lemma finiteLocal_evaluation {A B : SSet.{u}} [A.Finite] [B.Finite]
    (i : A ⟶ B) (hi : SSet.anodyneExtensions i) (Y : C) :
    finiteLocal J SSet.anodyneExtensions ((evaluationLeftAdjoint SSet.{u} (op Y)).map i) := by
  classical
  intro K L _ _ k X a b sq
  let I := op Y ⟶ op X
  let U (_ : I) := A
  let V (_ : I) := B
  let t : Discrete.functor U ⟶ Discrete.functor V := Discrete.natTrans fun _ => i
  let s := (liftToFinset SSet.{u} I).map t
  have e : ∀ S, (finiteSubcoproductsCocone U).ι.app S ≫ Limits.Sigma.map (fun _ : I => i) =
      s.app S ≫ (finiteSubcoproductsCocone V).ι.app S := by
    intro S
    apply Limits.Sigma.hom_ext
    intro j
    simp [s, liftToFinset, t, finiteSubcoproductsCocone, U, V]
    erw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc]
  obtain ⟨S,x,y,hx,ha,hb⟩ := finiteSquare_stage (isColimitFiniteSubproductsCocone U)
    (isColimitFiniteSubproductsCocone V) s _ e k a b sq
  have hw : SSet.anodyneExtensions (s.app S) := by
    exact sigma_finite_support SSet.anodyneExtensions (Finset.univ : Finset S)
      (fun _ => i) (fun _ => hi) (fun j hn => (hn (Finset.mem_univ _)).elim)
  let F := evaluationLeftAdjoint SSet.{u} (op Y)
  have eS : (finiteSubcoproductsCocone U).ι.app S ≫ (F.map i).app (op X) =
      s.app S ≫ (finiteSubcoproductsCocone V).ι.app S := e _
  refine ⟨⊤,J.top_mem _,?_⟩
  intro Z g _
  refine ⟨∐ fun _ : S => A, ∐ fun _ : S => B,inferInstance,inferInstance,s.app S,hw,x,y,
    (finiteSubcoproductsCocone U).ι.app S ≫ (F.obj A).map g.op,
    (finiteSubcoproductsCocone V).ι.app S ≫ (F.obj B).map g.op,hx,?_,?_,?_⟩
  · change _ ≫ (F.map i).app (op Z) = _
    erw [Category.assoc, (F.map i).naturality,← Category.assoc,eS,Category.assoc]
  · erw [← Category.assoc,ha]
    try rfl
  · erw [← Category.assoc,hb]
    try rfl

private lemma presheaf_small_argument {ι : Type u} {A B : ι → SimplicialPresheaf C}
    (g : ∀ j, A j ⟶ B j) :
    HasSmallObjectArgument.{u} (MorphismProperty.ofHoms g) := by
  let I := MorphismProperty.ofHoms g
  obtain ⟨κ, hκ, _, hA⟩ := presentable_generators_and_sieves (⊥ : GrothendieckTopology C) A
  letI := hκ
  letI : IsCardinalFiltered κ.ord.ToType κ := inferInstance
  letI : Nonempty κ.ord.ToType := IsCardinalFiltered.nonempty κ.ord.ToType κ
  letI : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
  letI : I.IsCardinalForSmallObjectArgument κ := {
    preservesColimit := by
      intro U V X Y f hf p c
      change (MorphismProperty.ofHoms g) f at hf
      rcases hf with ⟨j⟩
      letI := hA j
      letI := preservesColimitsOfShape_of_isCardinalPresentable (A j) κ κ.ord.ToType
      infer_instance }
  exact ⟨κ,hκ,inferInstance,show I.IsCardinalForSmallObjectArgument κ from inferInstance⟩

private lemma projective_le_mono : projectiveCofibrations C ≤
    (monomorphisms SSet.{u}).functorCategory Cᵒᵖ := by
  letI : HasSmallObjectArgument.{u} (projectiveGenerators C) :=
    presheaf_small_argument (fun q : C × ℕ => projectiveGenerator q.1 q.2)
  letI : ((monomorphisms SSet.{u}).functorCategory Cᵒᵖ).IsStableUnderFilteredColimits.{u,u} :=
    ⟨fun _ _ _ => by infer_instance⟩
  letI : ((monomorphisms SSet.{u}).functorCategory Cᵒᵖ).IsStableUnderCoproducts.{u} :=
    ⟨fun _ => by infer_instance⟩
  letI : ((monomorphisms SSet.{u}).functorCategory Cᵒᵖ).IsMultiplicative := by
    rw [functorCategory_monomorphisms]; infer_instance
  letI : ((monomorphisms SSet.{u}).functorCategory Cᵒᵖ).RespectsIso := by
    rw [functorCategory_monomorphisms]; infer_instance
  rw [projectiveCofibrations, ← projectiveGenerators_rlp, llp_rlp_of_hasSmallObjectArgument,
    retracts_le_iff, transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
  intro U V f hf
  rcases hf with ⟨⟨X,n⟩⟩
  intro Y
  change Mono (Limits.Sigma.map (fun _ : op X ⟶ Y => (SSet.boundary.{u} n).ι))
  infer_instance

private lemma arrow_finite_stage {I : Type u} [SmallCategory I] [IsFiltered I]
    {D : I ⥤ Arrow SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    {K L : SSet.{u}} [K.Finite] [L.Finite] (k : K ⟶ L) (a : CategoryTheory.Arrow.mk k ⟶ c.pt) :
    ∃ (j : I) (x : CategoryTheory.Arrow.mk k ⟶ D.obj j), x ≫ c.ι.app j = a := by
  obtain ⟨j,x,y,e,hx,hy⟩ := finiteSquare_stage (isColimitOfPreserves Arrow.leftFunc hc)
    (isColimitOfPreserves Arrow.rightFunc hc) (whiskerLeft D Arrow.leftToRight) c.pt.hom
    (fun j => (c.ι.app j).w) k a.left a.right ⟨a.w⟩
  exact ⟨j,Arrow.homMk x y e,Arrow.hom_ext _ _ hx hy⟩

private lemma arrow_finite_restrict (F : Arrow SSet.{u} ⥤ Arrow SSet.{u})
    [PreservesColimitsOfSize.{u,u} F] {A B : SSet.{u}} (i : A ⟶ B)
    {K L : SSet.{u}} [K.Finite] [L.Finite] (k : K ⟶ L) (a : CategoryTheory.Arrow.mk k ⟶ F.obj (CategoryTheory.Arrow.mk i)) :
    ∃ (U V : SSet.{u}) (_ : U.Finite) (_ : V.Finite) (j : U ⟶ V)
      (x : CategoryTheory.Arrow.mk k ⟶ F.obj (CategoryTheory.Arrow.mk j)) (y : CategoryTheory.Arrow.mk j ⟶ CategoryTheory.Arrow.mk i),
      x ≫ F.map y = a := by
  classical
  let I := ULift.{0} (Finset A.N × Finset B.N)
  let T (j : I) := smallPieces j.down.1
  let S (j : I) := (T j).image i ⊔ smallPieces j.down.2
  have hm : Monotone T := fun _ _ h => smallPieces_mono h.1
  have hm' : Monotone S := fun _ _ h => sup_le_sup
    (SSet.Subcomplex.image_monotone i (hm h)) (smallPieces_mono h.2)
  let hA := partsColimit T hm (smallPieces_top T fun s => ⟨⟨(s,∅)⟩, le_rfl⟩)
  let hB := partsColimit S hm' (smallPieces_top S fun s => ⟨⟨(∅,s)⟩,le_sup_right⟩)
  let g := partsMap i hm hm' fun _ => le_sup_left
  let D : I ⥤ Arrow SSet.{u} := {
    obj j := CategoryTheory.Arrow.mk (g.app j)
    map {j k} f := Arrow.homMk (SSet.Subcomplex.homOfLE (hm (leOfHom f)))
      (SSet.Subcomplex.homOfLE (hm' (leOfHom f))) rfl
    map_id _ := by apply Arrow.hom_ext <;> rfl
    map_comp _ _ := by apply Arrow.hom_ext <;> rfl }
  let c : Cocone D := {
    pt := CategoryTheory.Arrow.mk i
    ι := {
      app j := Arrow.homMk (T j).ι (S j).ι rfl
      naturality _ _ _ := by apply Arrow.hom_ext <;> rfl } }
  have hc : IsColimit c := Comma.fstSndJointlyReflectColimit (c := c) hA hB
  obtain ⟨j,x,hx⟩ := arrow_finite_stage (isColimitOfPreserves F hc) k a
  exact ⟨T j,S j,smallPieces_finite _,smallPieces_union i _ _,g.app j,x,c.ι.app j,hx⟩

private def arrowRes {A B : SimplicialPresheaf C} (i : A ⟶ B)
    {X Y : C} (o : Y ⟶ X) : CategoryTheory.Arrow.mk (i.app (op X)) ⟶ CategoryTheory.Arrow.mk (i.app (op Y)) :=
  Arrow.homMk (A.map o.op) (B.map o.op) (i.naturality _)

private lemma finiteLocal_arrow {A B : SimplicialPresheaf C} {i : A ⟶ B} :
    finiteLocal J W i ↔ ∀ {K L : SSet.{u}} [K.Finite] [L.Finite] (k : K ⟶ L)
      (X : C) (a : CategoryTheory.Arrow.mk k ⟶ CategoryTheory.Arrow.mk (i.app (op X))),
      locallyOver J X fun Y o =>
        ∃ (D E : SSet.{u}) (_ : D.Finite) (_ : E.Finite) (j : D ⟶ E) (_ : W j)
          (b : CategoryTheory.Arrow.mk k ⟶ CategoryTheory.Arrow.mk j) (c : CategoryTheory.Arrow.mk j ⟶ CategoryTheory.Arrow.mk (i.app (op Y))),
          b ≫ c = a ≫ arrowRes i o := by
  constructor
  · intro h K L _ _ k X a
    obtain ⟨R,hR,hr⟩ := h k X a.left a.right ⟨a.w⟩
    refine ⟨R,hR,?_⟩
    intro Y o ho
    obtain ⟨D,E,d,e,j,hj,x,y,s,t,hx,hs,ha,hb⟩ := hr o ho
    exact ⟨D,E,d,e,j,hj,Arrow.homMk x y hx,Arrow.homMk s t hs,Arrow.hom_ext _ _ ha hb⟩
  · intro h K L _ _ k X a b sq
    obtain ⟨R,hR,hr⟩ := h k X (Arrow.homMk a b sq.w)
    refine ⟨R,hR,?_⟩
    intro Y o ho
    obtain ⟨D,E,d,e,j,hj,x,y,he⟩ := hr o ho
    exact ⟨D,E,d,e,j,hj,x.left,x.right,y.left,y.right,x.w,y.w,
      congrArg Arrow.Hom.left he,congrArg Arrow.Hom.right he⟩

private noncomputable def evalTensorPO {A B : SimplicialPresheaf C} (i : A ⟶ B)
    {P Q : SSet.{u}} (p : P ⟶ Q) (X : C) :
    (curriedTensor SSet.{u}).PushoutObjObj p (i.app (op X)) :=
  let po := Functor.PushoutObjObj.ofHasPushout tensorParameter p i
  { pt := po.pt.obj (op X)
    inl := po.inl.app (op X)
    inr := po.inr.app (op X)
    isPushout := po.isPushout.map ((evaluation Cᵒᵖ SSet.{u}).obj (op X))
    ι := (tensorPushout i p).hom.app (op X)
    inl_ι := NatTrans.congr_app po.inl_ι _
    inr_ι := NatTrans.congr_app po.inr_ι _ }

private lemma evalTensorPO_res {A B : SimplicialPresheaf C} (i : A ⟶ B)
    {P Q : SSet.{u}} (p : P ⟶ Q) {X Y : C} (o : Y ⟶ X) :
    Functor.PushoutObjObj.mapArrowRight (f₁ := CategoryTheory.Arrow.mk p)
      (evalTensorPO i p X) (evalTensorPO i p Y) (arrowRes i o) =
      arrowRes (tensorPushout i p).hom o := by
  let po := Functor.PushoutObjObj.ofHasPushout tensorParameter p i
  apply Arrow.hom_ext
  · apply (evalTensorPO i p X).hom_ext
    · dsimp only [Functor.PushoutObjObj.mapArrowRight, Arrow.Hom.left]
      erw [IsPushout.inl_desc]
      exact po.inl.naturality o.op
    · dsimp only [Functor.PushoutObjObj.mapArrowRight, Arrow.Hom.left]
      erw [IsPushout.inr_desc]
      exact po.inr.naturality o.op
  · rfl

private noncomputable def ssetTensor {P Q : SSet.{u}} (p : P ⟶ Q) :=
  (curriedTensor SSet.{u}).leibnizPushout.obj (CategoryTheory.Arrow.mk p)

private noncomputable def evalTensorIso {A B : SimplicialPresheaf C} (i : A ⟶ B)
    {P Q : SSet.{u}} (p : P ⟶ Q) (X : C) :
    (ssetTensor p).obj (CategoryTheory.Arrow.mk (i.app (op X))) ≅ CategoryTheory.Arrow.mk ((tensorPushout i p).hom.app (op X)) :=
  Functor.PushoutObjObj.ι_iso_of_iso_right (F := curriedTensor SSet.{u}) (f₁ := CategoryTheory.Arrow.mk p)
    (f₂ := CategoryTheory.Arrow.mk (i.app (op X))) (f₂' := CategoryTheory.Arrow.mk (i.app (op X)))
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor _) p (i.app (op X)))
    (evalTensorPO i p X) (Iso.refl (CategoryTheory.Arrow.mk (i.app (op X))))

private lemma evalTensorIso_nat {A B : SimplicialPresheaf C} (i : A ⟶ B)
    {P Q : SSet.{u}} (p : P ⟶ Q) {X Y : C} (o : Y ⟶ X) :
    (ssetTensor p).map (arrowRes i o) ≫ (evalTensorIso i p Y).hom =
      (evalTensorIso i p X).hom ≫ arrowRes (tensorPushout i p).hom o := by
  let po (Z : C) := Functor.PushoutObjObj.ofHasPushout (curriedTensor _) p (i.app (op Z))
  rw [← evalTensorPO_res]
  change Functor.PushoutObjObj.mapArrowRight (f₁ := CategoryTheory.Arrow.mk p) (po X) (po Y) (arrowRes i o) ≫
    Functor.PushoutObjObj.mapArrowRight (f₁ := CategoryTheory.Arrow.mk p) (po Y) (evalTensorPO i p Y)
      (𝟙 (CategoryTheory.Arrow.mk (i.app (op Y)))) =
    Functor.PushoutObjObj.mapArrowRight (f₁ := CategoryTheory.Arrow.mk p) (po X) (evalTensorPO i p X)
      (𝟙 (CategoryTheory.Arrow.mk (i.app (op X)))) ≫ _
  erw [Functor.PushoutObjObj.mapArrowRight_comp,Functor.PushoutObjObj.mapArrowRight_comp,
    Category.id_comp,Category.comp_id]


private lemma finiteLocal_functor (F : Arrow SSet.{u} ⥤ Arrow SSet.{u})
    [PreservesColimitsOfSize.{u,u} F]
    (hf : ∀ (D E : SSet.{u}) [D.Finite] [E.Finite] (j : D ⟶ E), W j →
      (F.obj (CategoryTheory.Arrow.mk j)).left.Finite ∧
      (F.obj (CategoryTheory.Arrow.mk j)).right.Finite ∧ W (F.obj (CategoryTheory.Arrow.mk j)).hom)
    {A B U V : SimplicialPresheaf C} (i : A ⟶ B) (m : U ⟶ V)
    (iso : ∀ X : C, F.obj (CategoryTheory.Arrow.mk (i.app (op X))) ≅ CategoryTheory.Arrow.mk (m.app (op X)))
    (hn : ∀ {X Y : C} (o : Y ⟶ X), F.map (arrowRes i o) ≫ (iso Y).hom =
      (iso X).hom ≫ arrowRes m o) (hi : finiteLocal J W i) : finiteLocal J W m := by
  rw [finiteLocal_arrow] at hi
  rw [finiteLocal_arrow]
  intro K L _ _ k X a
  obtain ⟨U,V,d,e,j,x,y,he⟩ := arrow_finite_restrict F (i.app (op X)) k
    (a ≫ (iso X).inv)
  obtain ⟨R,hR,hr⟩ := hi j X y
  refine ⟨R,hR,?_⟩
  intro Y o ho
  obtain ⟨D,E,d',e',j',hj,b,c,hbc⟩ := hr o ho
  obtain ⟨h₁,h₂,h₃⟩ := hf D E j' hj
  refine ⟨_,_,h₁,h₂,_,h₃,x ≫ F.map b,F.map c ≫ (iso Y).hom,?_⟩
  erw [Category.assoc,← Category.assoc (F.map b),← F.map_comp,hbc,F.map_comp,
    Category.assoc,← Category.assoc x,he,hn,Category.assoc,Iso.inv_hom_id_assoc]

private lemma finiteLocal_tensor {A B : SimplicialPresheaf C} (i : A ⟶ B)
    (hi : finiteLocal J SSet.anodyneExtensions i) {P Q : SSet.{u}} [P.Finite] [Q.Finite]
    (p : P ⟶ Q) [Mono p] : finiteLocal J SSet.anodyneExtensions (tensorPushout i p).hom := by
  let F := ssetTensor p
  letI : F.IsLeftAdjoint := ⟨_,⟨((curriedTensor SSet.{u}).leibnizAdjunction
    MonoidalClosed.internalHom MonoidalClosed.internalHomAdjunction₂).adj (CategoryTheory.Arrow.mk p)⟩⟩
  intro K L d e k
  refine finiteLocal_functor J SSet.anodyneExtensions F (fun D E _ _ j hj => ?_) i (tensorPushout i p).hom (evalTensorIso i p)
    (fun o => evalTensorIso_nat i p o) hi k
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) p j
  exact ⟨finite_po (p ▷ D) (P ◁ j),inferInstanceAs (Q ⊗ E).Finite,
    SSet.anodyneExtensions_pushoutObjObjι po hj⟩
set_option maxHeartbeats 700000 in
private lemma trivial_relative_homotopy {X Y Z W : SSet.{u}} (j : X ⟶ Y)
    [Mono j] (f : Z ⟶ W) (hf : SSet.modelCategoryQuillen.I.rlp f)
    (a b : Y ⟶ Z) (w : Y ⟶ W) (ha : a ≫ f = w) (hb : b ≫ f = w)
    (hab : j ≫ a = j ≫ b) :
    ∃ H : Y ⊗ interval ⟶ Z, SSet.ι₀ ≫ H = a ∧ SSet.ι₁ ≫ H = b ∧
      H ≫ f = CartesianMonoidalCategory.fst _ _ ≫ w ∧
      (j ▷ interval) ≫ H = CartesianMonoidalCategory.fst _ _ ≫ j ≫ a := by
  let H := CartesianMonoidalCategory.fst X interval ≫ j ≫ a
  have h₀ : SSet.ι₀ ≫ H = j ≫ a := by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]
  have h₁ : SSet.ι₁ ≫ H = j ≫ b := by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp, hab]
  let e := endpointShapeι.{u}
  letI : Mono e := endpointShapeι_mono
  let po := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor _) j e
  let ab : Y ⊗ endpointShape ⟶ Z :=
    { app := fun n => ↾fun (x : Y.obj n × ULift.{u} Bool) =>
        if x.2.down then b.app n x.1 else a.app n x.1
      naturality := by
        intro n m f
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨c⟩⟩
        cases c
        · exact ConcreteCategory.congr_hom (a.naturality f) x
        · exact ConcreteCategory.congr_hom (b.naturality f) x }
  have hw : (X ◁ e) ≫ H = (j ▷ endpointShape) ≫ ab := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨c⟩⟩
    cases c
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x
  let d := po.isPushout.desc ab H hw.symm
  rw [← SSet.rlp_monomorphisms] at hf
  haveI : HasLiftingProperty po.ι f := hf _ (sset_leibnizPushout_mono j e)
  let sq : CommSq d po.ι f (CartesianMonoidalCategory.fst Y interval ≫ w) := ⟨by
    apply po.isPushout.hom_ext
    · rw [← Category.assoc, po.isPushout.inl_desc, ← Category.assoc, po.inl_ι]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨x, ⟨c⟩⟩
      cases c
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app ha n) x
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb n) x
    · rw [← Category.assoc, po.isPushout.inr_desc, ← Category.assoc, po.inr_ι]
      dsimp only [H]
      rw [Category.assoc, Category.assoc, ha]
      rfl⟩
  have hd : (Y ◁ e) ≫ sq.lift = ab := by
    change ((MonoidalCategory.curriedTensor SSet.{u}).obj Y).map e ≫ sq.lift = ab
    rw [← po.inl_ι, Category.assoc, sq.fac_left]
    exact po.isPushout.inl_desc _ _ _
  refine ⟨sq.lift, ?_, ?_, sq.fac_right, ?_⟩
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun k : Y ⊗ endpointShape ⟶ Z =>
      k.app n ((x, ULift.up false) : Y.obj n × ULift.{u} Bool)) hd
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun k : Y ⊗ endpointShape ⟶ Z =>
      k.app n ((x, ULift.up true) : Y.obj n × ULift.{u} Bool)) hd
  · change ((curriedTensor _).map j).app interval ≫ sq.lift = _
    rw [← po.inr_ι, Category.assoc, sq.fac_left]
    exact po.isPushout.inr_desc _ _ _

set_option maxHeartbeats 700000 in
private lemma finiteLocal_of_composite {A B V : SimplicialPresheaf C} (i : A ⟶ B) (p : B ⟶ V)
    (hi : projectiveCofibrations C i) (hp : projectiveTrivialFibrations C p)
    (h : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι (i ≫ p)) :
    finiteLocal J SSet.anodyneExtensions i := by
  intro K L _ _ k X a b sq
  haveI : Mono (i.app (op X)) := projective_le_mono _ hi _
  let j := pullback.fst b (i.app (op X))
  let t := pullback.snd b (i.app (op X))
  let x := pullback.lift k a sq.w.symm
  have hj : j ≫ b = t ≫ i.app (op X) := pullback.condition
  have hs : CommSq t j ((i ≫ p).app (op X)) (b ≫ p.app (op X)) :=
    ⟨by rw [NatTrans.comp_app,← Category.assoc,← hj,Category.assoc]⟩
  obtain ⟨S,hS,hs'⟩ := locallyLifts_finite_mono J _ h j X _ _ hs
  refine ⟨S,hS,?_⟩
  intro Y g hg
  obtain ⟨z,hz,hzp⟩ := hs' g hg
  have hcomp : (z ≫ i.app (op Y)) ≫ p.app (op Y) =
      (b ≫ B.map g.op) ≫ p.app (op Y) := by
    rw [Category.assoc,← NatTrans.comp_app,hzp,Category.assoc,Category.assoc,p.naturality]
  have hag : j ≫ z ≫ i.app (op Y) = j ≫ b ≫ B.map g.op := by
    rw [← Category.assoc,hz,Category.assoc,i.naturality,← Category.assoc,← hj,Category.assoc]
  obtain ⟨H,h₀,h₁,_,hH⟩ := trivial_relative_homotopy j _ (hp Y) _ _ _ hcomp rfl hag
  let e := SSet.stdSimplex.δ.{u} (1 : Fin 2)
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j e
  let d := po.ι
  let s := d ≫ CartesianMonoidalCategory.fst L interval ≫ z
  have hsd : s ≫ i.app (op Y) = d ≫ H := by
    apply po.hom_ext
    · apply (cancel_epi (intervalDomainIso L).hom).mp
      dsimp only [s,d]
      rw [Category.assoc po.ι,po.inl_ι_assoc,po.inl_ι_assoc]
      change (intervalDomainIso L).hom ≫ (L ◁ e) ≫ _ =
        (intervalDomainIso L).hom ≫ (L ◁ e) ≫ H
      rw [← Category.assoc,← cylinder_endpoint_zero_factor,← Category.assoc (intervalDomainIso L).hom,
        ← cylinder_endpoint_zero_factor,h₀]
      rfl
    · dsimp only [s,d]
      rw [Category.assoc po.ι,po.inr_ι_assoc,po.inr_ι_assoc]
      change (j ▷ interval) ≫ _ = (j ▷ interval) ≫ H
      rw [hH]
      simp only [Category.assoc]
      rfl
  haveI := SSet.finite_of_mono j
  have hd : SSet.anodyneExtensions d := SSet.anodyneExtensions_pushoutObjObjι po
    (delta_one_anodyne _)
  have hx : (x ≫ SSet.ι₁ ≫ po.inr) ≫ d = k ≫ SSet.ι₁ := by
    dsimp only [d]
    rw [Category.assoc,Category.assoc,po.inr_ι]
    change x ≫ SSet.ι₁ ≫ (j ▷ interval) = _
    rw [SSet.ι₁_comp,← Category.assoc, show x ≫ j = k from pullback.lift_fst _ _ _]
  refine ⟨po.pt,L ⊗ interval,SSet.finite_of_mono (X := po.pt) (Y := L ⊗ interval)
    (f := d) (hf := anodyne_mono _ hd),inferInstance,d,hd,x ≫ SSet.ι₁ ≫ po.inr,
    SSet.ι₁,s,H,hx,hsd,?_,h₁⟩
  dsimp only [s]
  rw [← Category.assoc,hx,Category.assoc,← Category.assoc (SSet.ι₁ (X := L)),
    SSet.ι₁_fst,Category.id_comp,← show x ≫ j = k from pullback.lift_fst _ _ _,
    Category.assoc,hz,← Category.assoc,show x ≫ t = a from pullback.lift_snd _ _ _]

private def finiteKanExtension : Prop :=
  ∀ {S T : SSet.{u}} [S.Finite] [T.Finite] (c : S ⟶ T), SSet.anodyneExtensions c →
    ∀ {P : SSet.{u}} (p : P ⟶ S), SSet.modelCategoryQuillen.J.rlp p →
      ∃ (Q : SSet.{u}) (q : Q ⟶ T) (i : P ⟶ Q),
        SSet.modelCategoryQuillen.J.rlp q ∧ IsPullback i p q c

private lemma finiteKanExtension_lift (h : finiteKanExtension.{u})
    {U V D E S T K L : SSet.{u}} [S.Finite] [T.Finite]
    (p : U ⟶ V) (hp : SSet.modelCategoryQuillen.J.rlp p)
    (j : D ⟶ E) (hj : SSet.anodyneExtensions j)
    (c : S ⟶ T) (hc : SSet.anodyneExtensions c)
    (k : K ⟶ L) (a : D ⟶ U) (b : S ⟶ V)
    (x : K ⟶ D) (y : L ⟶ E) (r : D ⟶ S) (s : L ⟶ S) (t : E ⟶ T)
    (hxy : x ≫ j = k ≫ y) (hr : r ≫ c = j ≫ t) (hs : s ≫ c = y ≫ t)
    (ha : a ≫ p = r ≫ b) (hx : x ≫ r = k ≫ s) :
    ∃ z : L ⟶ U, k ≫ z = x ≫ a ∧ z ≫ p = s ≫ b := by
  let v := pullback.snd p b
  let u := pullback.fst p b
  let w := pullback.lift a r ha
  have hw : w ≫ v = r := pullback.lift_snd _ _ _
  have hw' : w ≫ u = a := pullback.lift_fst _ _ _
  have hv : SSet.modelCategoryQuillen.J.rlp v :=
    (SSet.modelCategoryQuillen.J.rlp).of_isPullback (IsPullback.of_hasPullback p b) hp
  obtain ⟨Q,q,i,hq,hi⟩ := h c hc v hv
  haveI : HasLiftingProperty j q := hj _ hq
  have sq : CommSq (w ≫ i) j q t :=
    ⟨by rw [Category.assoc,hi.w,← Category.assoc,hw,hr]⟩
  have hz : (y ≫ sq.lift) ≫ q = s ≫ c := by rw [Category.assoc,sq.fac_right,hs]
  let m := hi.lift _ _ hz
  have hm : m ≫ v = s := hi.lift_snd _ _ _
  have hm' : m ≫ i = y ≫ sq.lift := hi.lift_fst _ _ _
  have eq : k ≫ m = x ≫ w := by
    apply hi.hom_ext
    · rw [Category.assoc,hm',← Category.assoc,← hxy,Category.assoc,sq.fac_left,Category.assoc]
    · rw [Category.assoc,hm,Category.assoc,hw,hx]
  refine ⟨m ≫ u,?_,?_⟩
  · rw [← Category.assoc,eq,Category.assoc,hw']
  · rw [Category.assoc, show u ≫ p = v ≫ b from pullback.condition, ← Category.assoc,hm]

set_option maxHeartbeats 750000 in
private lemma finiteLocal_lifts (hext : finiteKanExtension.{u})
    {U V U' V' : SimplicialPresheaf C} (p : U ⟶ V) (q : U' ⟶ V')
    (i : U ⟶ U') (j : V ⟶ V') (h : i ≫ q = p ≫ j)
    (hp : ∀ X : C, SSet.modelCategoryQuillen.J.rlp (p.app (op X)))
    (hq : projectiveTrivialFibrations C q)
    (hi : finiteLocal J SSet.anodyneExtensions i) (hj : finiteLocal J SSet.anodyneExtensions j)
    {K L : SSet.{u}} [K.Finite] [L.Finite] (k : K ⟶ L) [Mono k] : locallyLifts J k p := by
  intro X a b sq
  have hf := hq X
  rw [← SSet.rlp_monomorphisms] at hf
  haveI : HasLiftingProperty k (q.app (op X)) := hf _ (monomorphisms.infer_property _)
  have w (Y : C) : i.app (op Y) ≫ q.app (op Y) = p.app (op Y) ≫ j.app (op Y) :=
    NatTrans.congr_app h _
  have sq' : CommSq (a ≫ i.app (op X)) k (q.app (op X)) (b ≫ j.app (op X)) :=
    ⟨by rw [Category.assoc,w,← Category.assoc,sq.w,Category.assoc]⟩
  change locallyOver J X fun Y g => ∃ l : L ⟶ U.obj (op Y),
    k ≫ l = a ≫ U.map g.op ∧ l ≫ p.app (op Y) = b ≫ V.map g.op
  refine locallyOver_bind (hi k X a sq'.lift ⟨sq'.fac_left.symm⟩) ?_
  rintro Y g ⟨D,E,d,e,m,hm,x,y,s,t,hxy,hst,ha,hb⟩
  let r := pushout.inl x k
  let u := pushout.inr x k
  let v := pushout.desc _ _ hxy
  have he : x ≫ s ≫ p.app (op Y) = k ≫ b ≫ V.map g.op := by
    rw [← Category.assoc,ha,Category.assoc,p.naturality,← Category.assoc,sq.w,Category.assoc]
  let z := pushout.desc _ _ he
  have hs : CommSq z v (j.app (op Y)) (t ≫ q.app (op Y)) := by
    constructor
    apply pushout.hom_ext
    · rw [← Category.assoc,show pushout.inl x k ≫ z = _ from pushout.inl_desc _ _ _,
        Category.assoc,← w,← Category.assoc,hst,Category.assoc,← Category.assoc (pushout.inl x k),
        show pushout.inl x k ≫ v = _ from pushout.inl_desc _ _ _]
    · rw [← Category.assoc,show pushout.inr x k ≫ z = _ from pushout.inr_desc _ _ _,
        ← Category.assoc (pushout.inr x k),show pushout.inr x k ≫ v = _ from pushout.inr_desc _ _ _,
        ← Category.assoc y,hb,Category.assoc,Category.assoc,q.naturality,← Category.assoc sq'.lift,
        sq'.fac_right,Category.assoc,j.naturality]
  haveI := finite_po x k
  obtain ⟨R,hR,hr⟩ := hj v Y z _ hs
  refine ⟨R,hR,?_⟩
  intro Z l hl
  obtain ⟨S,T,d',e',c,hc,σ,τ,f,b',hστ,_,hz,_⟩ := hr l hl
  obtain ⟨a',ha',hb'⟩ := finiteKanExtension_lift hext (p.app (op Z)) (hp Z) m hm c hc k
    (s ≫ U.map l.op) f x y (r ≫ σ) (u ≫ σ) τ hxy
    (by rw [Category.assoc,hστ,← Category.assoc,show r ≫ v = m from pushout.inl_desc _ _ _])
    (by rw [Category.assoc,hστ,← Category.assoc,show u ≫ v = y from pushout.inr_desc _ _ _])
    (by rw [Category.assoc, p.naturality, Category.assoc r,hz,← Category.assoc r,
      show r ≫ z = _ from pushout.inl_desc _ _ _,Category.assoc])
    (by rw [← Category.assoc,show x ≫ r = k ≫ u from pushout.condition,Category.assoc])
  refine ⟨a',?_,?_⟩
  · rw [ha',← Category.assoc,ha,op_comp,Functor.map_comp,Category.assoc]
  · rw [hb',Category.assoc,hz,← Category.assoc,show u ≫ z = _ from pushout.inr_desc _ _ _,
      op_comp,Functor.map_comp,Category.assoc]

private abbrev descentIndex :=
  (C × (Σ n : ℕ, Fin (n + 2))) ⊕ (BoundedHypercover J × ℕ)

variable (M : ModelCategory (SimplicialPresheaf C)) (hM : IsLocalProjective J M)

private noncomputable def iteratedGenerator (j : descentIndex J) :
    List ℕ → Arrow (SimplicialPresheaf C)
  | [] => descentGenerator J M j
  | n :: l => tensorBoundary (iteratedGenerator j l).hom n

include hM in
private lemma iteratedGenerator_mem (j : descentIndex J) (l : List ℕ) :
    modelCof M (iteratedGenerator J M j l).hom ∧ modelWeak M (iteratedGenerator J M j l).hom ∧
    finiteLocal J SSet.anodyneExtensions (iteratedGenerator J M j l).hom := by
  induction l with
  | nil =>
    refine ⟨descentGenerator_cofibration J M hM j,?_⟩
    rcases j with ⟨X,n,k⟩ | ⟨j,n⟩
    · exact ⟨modelWeak_evaluationHorn J M hM X n k,finiteLocal_evaluation J _
        (SSet.anodyneExtensions.horn_ι k) X⟩
    · letI := M
      let d := hypercoverFactor M J j
      have hc : projectiveCofibrations C d.i := by rw [← hM.2]; exact d.hi
      have hp : projectiveTrivialFibrations C d.p := by
        rw [← projectiveGenerators_rlp,projectiveGenerators_rlp_eq J M hM]
        exact d.hp
      have hl : ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι (d.i ≫ d.p) := by
        rw [d.fac]
        exact j.2.2.2.2.2
      exact ⟨(tensorPushout_trivialCofibration J M hM d.i
        (hypercoverFactor_trivialCofibration M J hM j) (SSet.boundary.{u} n).ι).2,
        finiteLocal_tensor J _ (finiteLocal_of_composite J d.i d.p hc hp hl)
          (SSet.boundary.{u} n).ι⟩
  | cons n l ih =>
    have ht := tensorPushout_trivialCofibration J M hM (iteratedGenerator J M j l).hom
      ⟨ih.1,ih.2.1⟩ (SSet.boundary.{u} n).ι
    exact ⟨ht.1,ht.2,finiteLocal_tensor J _ ih.2.2 (SSet.boundary.{u} n).ι⟩

set_option maxHeartbeats 950000 in
include hM in
private lemma whitehead_of_finiteKanExtension (hext : finiteKanExtension.{u})
    {U V : SimplicialPresheaf C} (p : U ⟶ V)
    (hU : projectiveCofibrations C (initial.to U))
    (hV : projectiveCofibrations C (initial.to V))
    (hp : modelWeak M p)
    (hf : ∀ X : C, SSet.modelCategoryQuillen.J.rlp (p.app (op X))) (n : ℕ) :
    locallyLifts J (SSet.boundary.{u} n).ι p := by
  letI := M
  let g (j : descentIndex J × List ℕ) := (iteratedGenerator J M j.1 j.2).hom
  let I := MorphismProperty.ofHoms g
  let R := I.rlp
  let T := trivialCofibrations (SimplicialPresheaf C)
  let F := fibrations (SimplicialPresheaf C)
  have hI : I ≤ T := by
    intro A B f hi
    cases hi with
    | mk j =>
      have h := iteratedGenerator_mem J M hM j.1 j.2
      exact ⟨h.1,h.2.1⟩
  have hT : R.llp ≤ T := by
    have hF : F ≤ R := by
      rw [← rlp_eq_of_wfs T F]
      exact antitone_rlp hI
    rw [← llp_eq_of_wfs T F]
    exact antitone_llp hF
  have hc : R.llp ≤ projectiveCofibrations C := by
    rw [← hM.2]
    exact fun _ _ _ h => (hT _ h).1
  letI : HasSmallObjectArgument.{u} I := presheaf_small_argument g
  have hloc : R.llp ≤ finiteLocal J SSet.anodyneExtensions := by
    apply finiteLocal_closure J SSet.anodyneExtensions I
    intro A B f hi
    cases hi with
    | mk j => exact (iteratedGenerator_mem J M hM j.1 j.2).2.2
  have test {A B : SimplicialPresheaf C} (f : A ⟶ B) (h : R f) (j : descentIndex J) (l : List ℕ) :
      HasLiftingProperty (iteratedGenerator J M j l).hom f :=
    h _ (MorphismProperty.ofHoms.mk (f := g) (j,l))
  have kan {A B : SimplicialPresheaf C} (f : A ⟶ B) (h : R f) (X : C) :
      SSet.modelCategoryQuillen.J.rlp (f.app (op X)) := by
    intro P Q a ha
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at ha
    obtain ⟨r,hr⟩ := ha
    cases hr with
    | mk k =>
      exact ((evaluationAdjunctionRight SSet.{u} (op X)).hasLiftingProperty_iff _ f).mp
        (test f h (.inl ⟨X,r,k⟩) [])
  have localize (Z : SimplicialPresheaf C) (hZ : R (terminal.from Z)) :
      isHypercoverLocal J Z := by
    apply hypercoverLocal_of_localAnodyneCover J M hM R hc
      (fun _ _ _ h => finiteLocal_cover J (hloc _ h)) (fun _ _ _ h => kan _ h) _ Z hZ
    · intro r A B f hi
      cases hi with
      | mk j =>
        exact (tensorBoundary_hasLiftingProperty_iff (g j) _ r).mp
          (test _ hZ j.1 (r :: j.2))
    · intro A B f h j r
      exact (tensorBoundary_hasLiftingProperty_iff _ f r).mp (test f h (.inr ⟨j,r⟩) [])
  let b := factorizationData R.llp R (terminal.from V)
  let a := factorizationData R.llp R (p ≫ b.i)
  have hA : projectiveCofibrations C (initial.to a.Z) := by
    rw [show initial.to a.Z = initial.to U ≫ a.i from initial.hom_ext _ _]
    exact (projectiveCofibrations C).comp_mem _ _ hU (hc _ a.hi)
  have hB : projectiveCofibrations C (initial.to b.Z) := by
    rw [show initial.to b.Z = initial.to V ≫ b.i from initial.hom_ext _ _]
    exact (projectiveCofibrations C).comp_mem _ _ hV (hc _ b.hi)
  have hw : modelWeak M a.p := by
    apply of_precomp (weakEquivalences _) a.i _ (hT _ a.hi).2
    rw [a.fac]
    exact (weakEquivalences _).comp_mem _ _ hp (hT _ b.hi).2
  have hZ : R (terminal.from a.Z) := by
    rw [show terminal.from a.Z = a.p ≫ b.p from terminal.hom_ext _ _]
    exact R.comp_mem _ _ a.hp b.hp
  have ht := local_kan_weak_projectiveTrivial J M hM a.p hw (kan _ a.hp) hA hB
    (localize _ hZ) (localize b.Z (by rw [show terminal.from b.Z = b.p from terminal.hom_ext _ _]; exact b.hp))
  exact finiteLocal_lifts J hext p a.p a.i b.i a.fac hf ht (hloc _ a.hi) (hloc _ b.hi) _

end

section
open MonoidalCategory

-- Lift a homotopy at either endpoint relative to a subobject.

set_option maxHeartbeats 750000 in
private lemma relative_transport {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : X ⟶ Y) (hp : SSet.modelCategoryQuillen.J.rlp p)
    (k : Fin 2) (e : ∀ Z : SSet.{u}, Z ⟶ Z ⊗ interval)
    (he : ∀ Z, e Z = (intervalDomainIso Z).hom ≫ Z ◁ SSet.stdSimplex.δ k)
    (H : B ⊗ interval ⟶ Y) (L : A ⊗ interval ⟶ X)
    (m : B ⟶ X) (hm : m ≫ p = e B ≫ H)
    (hL : L ≫ p = (i ▷ interval) ≫ H) (hi : i ≫ m = e A ≫ L) :
    ∃ T : B ⊗ interval ⟶ X,
      e B ≫ T = m ∧ (i ▷ interval) ≫ T = L ∧ T ≫ p = H := by
  let d := SSet.stdSimplex.δ.{u} k
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i d
  let l := CartesianMonoidalCategory.fst B simplexZero ≫ m
  have hl : (i ▷ simplexZero) ≫ l = (A ◁ d) ≫ L := by
    apply (cancel_epi (intervalDomainIso A).hom).mp
    rw [← Category.assoc _ (A ◁ d), ← he, ← hi]
    rfl
  let a := po.isPushout.desc l L hl
  haveI : HasLiftingProperty po.ι p :=
    SSet.anodyneExtensions_pushoutObjObjι po (delta_one_anodyne _) p hp
  let sq : CommSq a po.ι p H := ⟨by
    apply po.isPushout.hom_ext
    · rw [← Category.assoc, po.isPushout.inl_desc, ← Category.assoc, po.inl_ι]
      change l ≫ p = (B ◁ d) ≫ H
      apply (cancel_epi (intervalDomainIso B).hom).mp
      rw [← Category.assoc, ← Category.assoc _ (B ◁ d), ← he]
      exact hm
    · rw [← Category.assoc, po.isPushout.inr_desc, ← Category.assoc, po.inr_ι]
      exact hL⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [he, Category.assoc]
    change _ ≫ ((curriedTensor SSet.{u}).obj B).map d ≫ sq.lift = _
    rw [← po.inl_ι, Category.assoc, sq.fac_left, po.isPushout.inl_desc]
    rfl
  · change ((curriedTensor _).map i).app interval ≫ sq.lift = _
    rw [← po.inr_ι, Category.assoc, sq.fac_left, po.isPushout.inr_desc]

private lemma transport_zero {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : X ⟶ Y) (hp : SSet.modelCategoryQuillen.J.rlp p)
    (H : B ⊗ interval ⟶ Y) (L : A ⊗ interval ⟶ X)
    (m : B ⟶ X) (hm : m ≫ p = SSet.ι₀ ≫ H)
    (hL : L ≫ p = (i ▷ interval) ≫ H) (hi : i ≫ m = SSet.ι₀ ≫ L) :
    ∃ T : B ⊗ interval ⟶ X,
      SSet.ι₀ ≫ T = m ∧ (i ▷ interval) ≫ T = L ∧ T ≫ p = H :=
  relative_transport i p hp 1 (fun _ => SSet.ι₀) cylinder_endpoint_zero_factor H L m hm hL hi

private lemma transport_one {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : X ⟶ Y) (hp : SSet.modelCategoryQuillen.J.rlp p)
    (H : B ⊗ interval ⟶ Y) (L : A ⊗ interval ⟶ X)
    (m : B ⟶ X) (hm : m ≫ p = SSet.ι₁ ≫ H)
    (hL : L ≫ p = (i ▷ interval) ≫ H) (hi : i ≫ m = SSet.ι₁ ≫ L) :
    ∃ T : B ⊗ interval ⟶ X,
      SSet.ι₁ ≫ T = m ∧ (i ▷ interval) ≫ T = L ∧ T ≫ p = H :=
  relative_transport i p hp 0 (fun _ => SSet.ι₁) cylinder_endpoint_one_factor H L m hm hL hi

private lemma anodyne_cancel_pre {A B X : SSet.{u}} (i : A ⟶ B) (j : B ⟶ X)
    [Mono j] (hi : SSet.anodyneExtensions i) (h : SSet.anodyneExtensions (i ≫ j)) :
    SSet.anodyneExtensions j := by
  intro V W p hp
  constructor
  intro a b sq
  letI : HasLiftingProperty (i ≫ j) p := h _ hp
  let sq' : CommSq (i ≫ a) (i ≫ j) p b := ⟨by rw [Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨H,h₀,h₁,hp',-⟩ := kan_relative_homotopy i hi p hp (j ≫ sq'.lift) a (j ≫ b)
    (by rw [Category.assoc, sq'.fac_right]) sq.w (by rw [← Category.assoc, sq'.fac_left])
  obtain ⟨l,hl,hl'⟩ := kan_homotopy_extension j p hp a b sq'.lift sq'.fac_right H h₀ h₁ hp'
  exact ⟨⟨l,hl,hl'⟩⟩

-- Transport a lifting problem to the fiber and back along a pointed contraction.

private def pointedContraction {S : SSet.{u}} (v : (⊤_ SSet.{u}) ⟶ S) : Prop :=
  ∃ H K : S ⊗ interval ⟶ S,
    SSet.ι₀ ≫ H = 𝟙 S ∧ SSet.ι₀ ≫ K = terminal.from S ≫ v ∧
    SSet.ι₁ ≫ H = SSet.ι₁ ≫ K ∧
    (v ▷ interval) ≫ H = CartesianMonoidalCategory.fst _ _ ≫ v ∧
    (v ▷ interval) ≫ K = CartesianMonoidalCategory.fst _ _ ≫ v

set_option maxHeartbeats 900000 in
private lemma anodyne_fiber {S A B : SSet.{u}} (v : (⊤_ SSet.{u}) ⟶ S)
    (hv : pointedContraction v) (p : B ⟶ S) (hp : SSet.modelCategoryQuillen.J.rlp p)
    (i : A ⟶ B) [Mono i] (hi : i ≫ p = terminal.from A ≫ v)
    (he : ∀ m : B ⟶ B, m ≫ p = terminal.from B ≫ v → ∃ r : B ⟶ A, r ≫ i = m) :
    SSet.anodyneExtensions i := by
  obtain ⟨H,K,hH,hK,hHK,hvH,hvK⟩ := hv
  let π (Z : SSet.{u}) := CartesianMonoidalCategory.fst Z interval
  have fix (L : S ⊗ interval ⟶ S) (h : (v ▷ interval) ≫ L = π _ ≫ v) :
      (π A ≫ i) ≫ p = (i ▷ interval) ≫ (p ▷ interval) ≫ L := by
    rw [Category.assoc, hi, ← Category.assoc (i ▷ interval), ← comp_whiskerRight, hi,
      comp_whiskerRight, Category.assoc, h]
    rfl
  obtain ⟨F,hF,hFi,hFp⟩ := transport_zero i p hp ((p ▷ interval) ≫ H) (π A ≫ i)
    (𝟙 B) (by rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, hH,
      Category.comp_id, Category.id_comp]) (fix H hvH)
    (by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp, Category.comp_id])
  obtain ⟨G,hG,hGi,hGp⟩ := transport_one i p hp ((p ▷ interval) ≫ K) (π A ≫ i)
    (SSet.ι₁ ≫ F) (by rw [Category.assoc,hFp,← Category.assoc,SSet.ι₁_comp,
      Category.assoc,hHK,← Category.assoc,← SSet.ι₁_comp, Category.assoc]) (fix K hvK)
    (by rw [← Category.assoc,← SSet.ι₁_comp, Category.assoc,hFi])
  obtain ⟨r,hr⟩ := he (SSet.ι₀ ≫ G) (by
    rw [Category.assoc,hGp,← Category.assoc,SSet.ι₀_comp, Category.assoc,hK,
      ← Category.assoc, terminal.comp_from])
  have hir : i ≫ r = 𝟙 A := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hr, ← Category.assoc, ← SSet.ι₀_comp, Category.assoc,
      hGi, ← Category.assoc, SSet.ι₀_fst]
  intro X Y f hf
  constructor
  intro a b sq
  have fix' (L : B ⊗ interval ⟶ B) (h : (i ▷ interval) ≫ L = π _ ≫ i) :
      (π A ≫ a) ≫ f = (i ▷ interval) ≫ L ≫ b := by
    rw [Category.assoc,sq.w, ← Category.assoc _ L,h,Category.assoc]
  obtain ⟨M,hm,hMi,hMb⟩ := transport_zero i f hf (G ≫ b) (π A ≫ a) (r ≫ a)
    (by rw [Category.assoc,sq.w,← Category.assoc,hr,Category.assoc]) (fix' G hGi)
    (by rw [← Category.assoc,hir,← Category.assoc,SSet.ι₀_fst])
  obtain ⟨N,hn,hNi,hNb⟩ := transport_one i f hf (F ≫ b) (π A ≫ a) (SSet.ι₁ ≫ M)
    (by rw [Category.assoc,hMb,← Category.assoc,hG,Category.assoc]) (fix' F hFi)
    (by rw [← Category.assoc,← SSet.ι₁_comp,Category.assoc,hMi])
  refine ⟨⟨SSet.ι₀ ≫ N,?_,?_⟩⟩
  · rw [← Category.assoc,← SSet.ι₀_comp,Category.assoc,hNi,← Category.assoc,
      SSet.ι₀_fst, Category.id_comp]
  · rw [Category.assoc,hNb,← Category.assoc,hF,Category.id_comp]

-- The two paths on a horn run from the identity and the distinguished vertex to their maximum.

private def hornValue {n : ℕ} (k : Fin (n+1)) (c : Bool)
    (x : Fin (n+1)) (s : Fin 2) : Fin (n+1) :=
  if s = 0 then (if c then k else x) else max x k

private lemma hornValue_mono {n : ℕ} (k : Fin (n+1)) (c : Bool)
    {x y : Fin (n+1)} {s t : Fin 2} (h : x ≤ y) (e : s ≤ t) :
    hornValue k c x s ≤ hornValue k c y t := by
  unfold hornValue
  by_cases ht : t = 0
  · have hs : s = 0 := by omega
    rw [if_pos hs, if_pos ht]
    split <;> first | exact h | exact le_rfl
  · rw [if_neg ht]
    split
    · split
      · exact le_max_right _ _
      · exact h.trans (le_max_left _ _)
    · exact max_le_max h le_rfl

private def hornPath {n : ℕ} (k : Fin (n+1)) (c : Bool) :
    (SSet.horn.{u} n k : SSet.{u}) ⊗ interval ⟶ (SSet.horn n k : SSet.{u}) where
  app m := ↾fun (x : (SSet.horn.{u} n k : SSet.{u}).obj m × interval.obj m) =>
    ⟨SSet.stdSimplex.objMk ⟨fun i => hornValue k c (SSet.stdSimplex.asOrderHom x.1.val i)
        (SSet.stdSimplex.asOrderHom x.2 i),
      fun _ _ h => hornValue_mono k c ((SSet.stdSimplex.asOrderHom x.1.val).monotone h)
        ((SSet.stdSimplex.asOrderHom x.2).monotone h)⟩,by
      rw [SSet.mem_horn_iff]
      intro he
      apply (SSet.mem_horn_iff k _).mp x.1.property
      apply Set.eq_univ_of_forall
      intro y
      have hy := Set.mem_univ y
      rw [← he] at hy
      rcases hy with ⟨i,rfl⟩ | h
      · change hornValue k c _ _ ∈ _
        unfold hornValue
        split
        · split
          · exact Or.inr rfl
          · exact Or.inl ⟨i,rfl⟩
        · rcases max_choice (SSet.stdSimplex.asOrderHom x.1.val i) k with e|e
          · exact Or.inl ⟨i,e.symm⟩
          · exact Or.inr e
      · exact Or.inr h⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl

private noncomputable def hornPoint {n : ℕ} (k : Fin (n+2)) :
    (⊤_ SSet.{u}) ⟶ (SSet.horn (n+1) k : SSet.{u}) where
  app m := ↾fun _ => ⟨SSet.stdSimplex.const (n+1) k m,by
    rw [SSet.mem_horn_iff]
    intro h
    obtain ⟨j,hj⟩ := exists_ne k
    have e := Set.mem_univ j
    rw [← h] at e
    rcases e with ⟨i,hi⟩ | hi
    · exact hj hi.symm
    · exact hj hi⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl

set_option maxHeartbeats 750000 in
private lemma hornPoint_contract {n : ℕ} (k : Fin (n+2)) :
    pointedContraction (hornPoint.{u} k) := by
  refine ⟨hornPath k false,hornPath k true,?_,?_,?_,?_,?_⟩
  all_goals
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro i
  · rfl
  · rfl
  · rfl
  · change hornValue k false k (SSet.stdSimplex.asOrderHom x.2 i) = k
    simp [hornValue]
  · change hornValue k true k (SSet.stdSimplex.asOrderHom x.2 i) = k
    simp [hornValue]

-- Over a pointed contractible base the graph into a fibrant replacement times the base is anodyne.

set_option maxHeartbeats 900000 in
private lemma graph_anodyne {S P F R : SSet.{u}} (v : (⊤_ SSet.{u}) ⟶ S)
    (hv : pointedContraction v) (p : P ⟶ S) (hp : SSet.modelCategoryQuillen.J.rlp p)
    (a : P ⟶ F) (ha : SSet.anodyneExtensions a)
    (hf : SSet.modelCategoryQuillen.J.rlp (terminal.from F))
    (x : R ⟶ F) (y : R ⟶ S)
    (hR : IsPullback x y (terminal.from F) (terminal.from S))
    (j : P ⟶ R) (hx : j ≫ x = a) (hy : j ≫ y = p) :
    SSet.anodyneExtensions j := by
  haveI : Mono a := anodyne_mono _ ha
  haveI : Mono j := mono_of_mono_fac hx
  let i := pullback.fst p v
  haveI : Mono v := ⟨fun _ _ _ => terminal.hom_ext _ _⟩
  have hi : SSet.anodyneExtensions i := by
    apply anodyne_fiber v hv p hp
    · rw [show i ≫ p = pullback.snd p v ≫ v from pullback.condition,
        terminal.hom_ext (pullback.snd p v) (terminal.from _)]
    · intro m hm
      exact ⟨pullback.lift m _ hm,pullback.lift_fst _ _ _⟩
  let s := hR.lift (𝟙 F) (terminal.from F ≫ v) (terminal.hom_ext _ _)
  have hsx : s ≫ x = 𝟙 F := hR.lift_fst _ _ _
  have hsy : s ≫ y = terminal.from F ≫ v := hR.lift_snd _ _ _
  haveI : Mono s := mono_of_mono_fac hsx
  have hs : SSet.anodyneExtensions s := by
    apply anodyne_fiber v hv y (SSet.modelCategoryQuillen.J.rlp.of_isPullback hR hf) _ hsy
    intro m hm
    refine ⟨m ≫ x,hR.hom_ext ?_ ?_⟩
    · rw [Category.assoc,hsx,Category.comp_id]
    · rw [Category.assoc,hsy,← Category.assoc,terminal.comp_from,hm]
  apply anodyne_cancel_pre i j hi
  have e : i ≫ j = (i ≫ a) ≫ s := by
    apply hR.hom_ext
    · rw [Category.assoc,hx,Category.assoc _ s,hsx,Category.comp_id]
    · rw [Category.assoc,hy,Category.assoc _ s,hsy,← Category.assoc,terminal.comp_from,
        show i ≫ p = pullback.snd p v ≫ v from pullback.condition,
        terminal.hom_ext (pullback.snd p v) (terminal.from _)]
  rw [e]
  exact SSet.anodyneExtensions.comp_mem _ _ (SSet.anodyneExtensions.comp_mem _ _ hi ha) hs

-- Keep the simplices whose restrictions over the old base all lie in the original total space.

private def restrictedComplex {R : SSet.{u}} (A B : R.Subcomplex) : R.Subcomplex where
  obj n := { x | ∀ ⦃m⦄ (g : n ⟶ m), R.map g x ∈ A.obj m → R.map g x ∈ B.obj m }
  map := by
    intro n m f x hx k g hg
    have h := hx (f ≫ g)
    simpa only [Functor.map_comp, types_comp_apply] using h (by
      simpa only [Functor.map_comp, types_comp_apply] using hg)

private lemma restrictedComplex_le {R : SSet.{u}} (A B D : R.Subcomplex) :
    D ≤ restrictedComplex A B ↔ D ⊓ A ≤ B := by
  constructor
  · intro h n x hx
    have e : R.map (𝟙 n) x ∈ A.obj n → R.map (𝟙 n) x ∈ B.obj n := h n hx.1 (𝟙 n)
    rw [R.map_id, types_id_apply] at e
    exact e hx.2
  · intro h n x hx m f hf
    exact h m ⟨D.map f hx,hf⟩

private lemma restrictedComplex_fac {R P X : SSet.{u}} (A : R.Subcomplex)
    (f : P ⟶ R) [Mono f] (g : X ⟶ (restrictedComplex A (SSet.Subcomplex.range f) : SSet.{u}))
    (h : SSet.Subcomplex.range (g ≫ (restrictedComplex A (SSet.Subcomplex.range f)).ι) ≤ A) :
    ∃ l : X ⟶ P, l ≫ f = g ≫ (restrictedComplex A (SSet.Subcomplex.range f)).ι := by
  let D := restrictedComplex A (SSet.Subcomplex.range f)
  have hd : SSet.Subcomplex.range (g ≫ D.ι) ≤ D := by
    rintro n _ ⟨x,rfl⟩
    exact (g.app n x).property
  have hf := (restrictedComplex_le _ _ _).mp hd
  rw [inf_eq_left.mpr h] at hf
  refine ⟨SSet.Subcomplex.lift _ hf ≫ inv (SSet.Subcomplex.toRange f), ?_⟩
  calc
    _ = (SSet.Subcomplex.lift _ hf ≫ inv (SSet.Subcomplex.toRange f)) ≫
        (SSet.Subcomplex.toRange f ≫ (SSet.Subcomplex.range f).ι) := by
          rw [SSet.Subcomplex.toRange_ι]
    _ = _ := by simp only [Category.assoc, IsIso.inv_hom_id_assoc, SSet.Subcomplex.lift_ι]

set_option maxHeartbeats 700000 in
private lemma restricted_square {T R P : SSet.{u}} (S : T.Subcomplex)
    (q : R ⟶ T) (f : P ⟶ R) [Mono f] (p : P ⟶ (S : SSet.{u}))
    (h : f ≫ q = p ≫ S.ι) :
    ∃ (Y : SSet.{u}) (i : P ⟶ Y) (j : Y ⟶ R), Mono j ∧ i ≫ j = f ∧
      IsPullback i p (j ≫ q) S.ι ∧
      ∀ {B : SSet.{u}} (g : B ⟶ R) (b : B ⟶ T), g ≫ q = b →
        ∀ z : ((S.preimage b : B.Subcomplex) : SSet.{u}) ⟶ P,
          z ≫ f = (S.preimage b).ι ≫ g → ∃ l : B ⟶ Y, l ≫ j = g := by
  let A := S.preimage q
  let D := restrictedComplex A (SSet.Subcomplex.range f)
  have hd : SSet.Subcomplex.range f ≤ D := (restrictedComplex_le _ _ _).mpr inf_le_left
  let i := SSet.Subcomplex.lift f hd
  have hi : i ≫ D.ι = f := SSet.Subcomplex.lift_ι _ _
  haveI : Mono i := mono_of_mono_fac hi
  refine ⟨D,i,D.ι,inferInstance,hi,?_,?_⟩
  · refine IsPullback.mk' (by rw [← Category.assoc,hi,h])
      (by intro Z φ ψ he _; exact (cancel_mono i).mp he) ?_
    intro X a b hab
    have ha : SSet.Subcomplex.range (a ≫ D.ι) ≤ A := by
      rintro n _ ⟨x,rfl⟩
      change (a ≫ D.ι ≫ q).app n x ∈ S.obj n
      rw [hab]
      exact (b.app n x).property
    obtain ⟨l,hl⟩ := restrictedComplex_fac A f a ha
    refine ⟨l, (cancel_mono D.ι).mp (by rw [Category.assoc,hi,hl]),?_⟩
    apply (cancel_mono S.ι).mp
    rw [Category.assoc,← h,← Category.assoc,hl,Category.assoc,hab]
  · intro B g b hg z hz
    have hl : SSet.Subcomplex.range g ≤ D := by
      apply (restrictedComplex_le _ _ _).mpr
      rintro n x ⟨⟨w,rfl⟩,hw⟩
      have hw' : w ∈ (S.preimage b).obj n := by
        rw [← hg]
        exact hw
      exact ⟨z.app n ⟨w,hw'⟩,ConcreteCategory.congr_hom (NatTrans.congr_app hz n) ⟨w,hw'⟩⟩
    exact ⟨SSet.Subcomplex.lift _ hl,SSet.Subcomplex.lift_ι _ _⟩

-- Glue the correction to a constant homotopy on the given horn.

set_option maxHeartbeats 1000000 in
private lemma kan_correct {B R T : SSet.{u}} (A K : B.Subcomplex)
    (q : R ⟶ T) (hq : SSet.modelCategoryQuillen.J.rlp q)
    (m : B ⟶ R) (b : B ⟶ T) (hm : m ≫ q = b)
    (H : (K : SSet.{u}) ⊗ interval ⟶ R)
    (h₀ : SSet.ι₀ ≫ H = K.ι ≫ m)
    (hH : H ≫ q = CartesianMonoidalCategory.fst _ _ ≫ K.ι ≫ b)
    (hfix : (SSet.Subcomplex.homOfLE (show A ⊓ K ≤ K from inf_le_right) ▷ interval) ≫ H =
      CartesianMonoidalCategory.fst _ _ ≫ (A ⊓ K : B.Subcomplex).ι ≫ m) :
    ∃ t : B ⟶ R, t ≫ q = b ∧ A.ι ≫ t = A.ι ≫ m ∧ K.ι ≫ t = SSet.ι₁ ≫ H := by
  let U := A ⊔ K
  let f := SSet.Subcomplex.homOfLE (show A ⊓ K ≤ A from inf_le_left)
  let g := SSet.Subcomplex.homOfLE (show A ⊓ K ≤ K from inf_le_right)
  let i := SSet.Subcomplex.homOfLE (show A ≤ U from le_sup_left)
  let j := SSet.Subcomplex.homOfLE (show K ≤ U from le_sup_right)
  have po : IsPushout f g i j := SSet.Subcomplex.BicartSq.isPushout
    (show SSet.Subcomplex.BicartSq (A ⊓ K) A K U from ⟨rfl,rfl⟩)
  have pot : IsPushout (f ▷ interval) (g ▷ interval) (i ▷ interval) (j ▷ interval) :=
    po.map (tensorRight interval)
  let π (Z : SSet.{u}) := CartesianMonoidalCategory.fst Z interval
  let L := π A ≫ A.ι ≫ m
  have e : (f ▷ interval) ≫ L = (g ▷ interval) ≫ H := hfix.symm
  let M := pot.desc L H e
  have hi : (i ▷ interval) ≫ M = L := pot.inl_desc _ _ _
  have hj : (j ▷ interval) ≫ M = H := pot.inr_desc _ _ _
  have hM : M ≫ q = (U.ι ▷ interval) ≫ π B ≫ b := by
    apply pot.hom_ext
    · rw [← Category.assoc,hi]
      dsimp only [L]
      rw [Category.assoc,Category.assoc,hm]
      rfl
    · rw [← Category.assoc,hj,hH]
      rfl
  have hM₀ : U.ι ≫ m = SSet.ι₀ ≫ M := by
    apply po.hom_ext
    · rw [← Category.assoc i SSet.ι₀,← SSet.ι₀_comp, Category.assoc,hi]
      dsimp only [L]
      rw [← Category.assoc SSet.ι₀,SSet.ι₀_fst,Category.id_comp]
      rfl
    · rw [← Category.assoc j SSet.ι₀,← SSet.ι₀_comp, Category.assoc,hj,h₀]
      rfl
  obtain ⟨N,_,hN,hq'⟩ := transport_zero U.ι q hq (π B ≫ b) M m
    (by rw [← Category.assoc,SSet.ι₀_fst,Category.id_comp,hm]) hM hM₀
  refine ⟨SSet.ι₁ ≫ N,?_,?_,?_⟩
  · rw [Category.assoc,hq',← Category.assoc,SSet.ι₁_fst,Category.id_comp]
  · rw [show A.ι = i ≫ U.ι from rfl,Category.assoc,← Category.assoc U.ι,← SSet.ι₁_comp,
      Category.assoc,hN,← Category.assoc,← SSet.ι₁_comp,Category.assoc,hi]
    dsimp only [L]
    rw [← Category.assoc,SSet.ι₁_fst,Category.id_comp]
    rfl
  · rw [show K.ι = j ≫ U.ι from rfl,Category.assoc,← Category.assoc U.ι,← SSet.ι₁_comp,
      Category.assoc,hN,← Category.assoc,← SSet.ι₁_comp,Category.assoc,hj]

-- Retract the part over the old base while fixing its intersection with the prescribed horn.

set_option maxHeartbeats 1200000 in
private lemma correct_inside {P X R T Y B : SSet.{u}} (S : T.Subcomplex)
    (q : R ⟶ T) (hq : SSet.modelCategoryQuillen.J.rlp q)
    (p : P ⟶ (S : SSet.{u})) (hp : SSet.modelCategoryQuillen.J.rlp p)
    (x : X ⟶ R) (w : X ⟶ (S : SSet.{u})) (hs : IsPullback x w q S.ι)
    (j : P ⟶ X) (hj : SSet.anodyneExtensions j) (hw : j ≫ w = p)
    (i : P ⟶ Y) (y : Y ⟶ R) (hy : i ≫ y = j ≫ x) (hp' : IsPullback i p (y ≫ q) S.ι)
    (A : B.Subcomplex) (a : (A : SSet.{u}) ⟶ Y) (b : B ⟶ T)
    (m : B ⟶ R) (hm : m ≫ q = b) (ha : A.ι ≫ m = a ≫ y) :
    ∃ (t : B ⟶ R) (z : ((S.preimage b) : SSet.{u}) ⟶ P),
      t ≫ q = b ∧ A.ι ≫ t = a ≫ y ∧ z ≫ j ≫ x = (S.preimage b).ι ≫ t := by
  haveI : Mono x := hs.mono_fst_of_mono
  letI : HasLiftingProperty j p := hj _ hp
  let sq : CommSq (𝟙 P) j p w := ⟨by rw [Category.id_comp,hw]⟩
  let r := sq.lift
  have hr : j ≫ r = 𝟙 P := sq.fac_left
  obtain ⟨H,h₀,h₁,hH,hfix⟩ := kan_relative_homotopy j hj w
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback hs hq)
    (𝟙 X) (r ≫ j) w (Category.id_comp _) (by rw [Category.assoc,hw]; exact sq.fac_right)
    (by rw [← Category.assoc,hr,Category.id_comp,Category.comp_id])
  let K := S.preimage b
  let D := A ⊓ K
  let f := SSet.Subcomplex.homOfLE (show D ≤ A from inf_le_left)
  let g := SSet.Subcomplex.homOfLE (show D ≤ K from inf_le_right)
  let u := hs.lift (K.ι ≫ m) (S.fromPreimage b)
    (by rw [Category.assoc,hm,SSet.Subcomplex.fromPreimage_ι])
  have hu : u ≫ x = K.ι ≫ m := hs.lift_fst _ _ _
  have hd : (f ≫ a) ≫ y = (g ≫ u) ≫ x := by
    rw [Category.assoc,← ha,Category.assoc g,hu]
    rfl
  let d := hp'.lift (f ≫ a) ((g ≫ u) ≫ w)
    (by rw [← Category.assoc,hd,Category.assoc,hs.w,← Category.assoc (g ≫ u) w])
  have hdi : d ≫ i = f ≫ a := hp'.lift_fst _ _ _
  have hdj : d ≫ j = g ≫ u := by
    apply (cancel_mono x).mp
    rw [Category.assoc,← hy,← Category.assoc,hdi,hd]
  let G := (u ▷ interval) ≫ H ≫ x
  let π (Z : SSet.{u}) := CartesianMonoidalCategory.fst Z interval
  have hG₀ : SSet.ι₀ ≫ G = K.ι ≫ m := by
    rw [← Category.assoc,SSet.ι₀_comp,Category.assoc,← Category.assoc SSet.ι₀,h₀,
      Category.id_comp,hu]
  have hG₁ : SSet.ι₁ ≫ G = (u ≫ r) ≫ j ≫ x := by
    rw [← Category.assoc,SSet.ι₁_comp,Category.assoc,← Category.assoc SSet.ι₁,h₁,
      Category.assoc,Category.assoc]
  have hG : G ≫ q = π K ≫ K.ι ≫ b := by
    dsimp only [G]
    rw [Category.assoc,Category.assoc,hs.w,← Category.assoc H,hH,Category.assoc]
    change π K ≫ u ≫ w ≫ S.ι = _
    rw [
      ← hs.w,← Category.assoc u,hu,Category.assoc,hm]
  have hGfix : (g ▷ interval) ≫ G = π D ≫ D.ι ≫ m := by
    dsimp only [G]
    rw [← Category.assoc,← comp_whiskerRight,← hdj,comp_whiskerRight,
      Category.assoc,← Category.assoc (j ▷ interval),hfix,Category.comp_id]
    change π D ≫ d ≫ j ≫ x = _
    rw [← Category.assoc d,hdj,Category.assoc g,hu]
    rfl
  obtain ⟨t,ht,htA,htK⟩ := kan_correct A K q hq m b hm G hG₀ hG hGfix
  exact ⟨t,u ≫ r,ht,htA.trans ha,hG₁.symm.trans htK.symm⟩

-- Kan fibrations glue along a pushout of a monomorphism by the van Kampen property.

private def extendsKan : MorphismProperty SSet.{u} :=
  fun S T c => Mono c ∧ ∀ {P : SSet.{u}} (p : P ⟶ S), SSet.modelCategoryQuillen.J.rlp p →
    ∃ (Q : SSet.{u}) (q : Q ⟶ T) (i : P ⟶ Q),
      SSet.modelCategoryQuillen.J.rlp q ∧ IsPullback i p q c

private lemma extendsKan_mult : extendsKan.{u}.IsMultiplicative where
  id_mem A := by
    refine ⟨inferInstance,?_⟩
    intro P p hp
    exact ⟨P,p,𝟙 _,hp,IsPullback.of_horiz_isIso ⟨by simp⟩⟩
  comp_mem := by
    intro S T V i j hi hj
    haveI := hi.1
    haveI := hj.1
    refine ⟨inferInstance,?_⟩
    intro P p hp
    obtain ⟨Q,q,a,hq,ha⟩ := hi.2 p hp
    obtain ⟨R,r,b,hr,hb⟩ := hj.2 q hq
    exact ⟨R,r,a ≫ b,hr,ha.paste_horiz hb⟩

private lemma extendsKan_retract : extendsKan.{u}.IsStableUnderRetracts := by
  constructor
  intro S T U V i j d hj
  refine ⟨(monomorphisms SSet.{u}).of_retract d hj.1,?_⟩
  intro P p hp
  let f := pullback.fst p d.r.left
  let g := pullback.snd p d.r.left
  have hfg := IsPullback.of_hasPullback p d.r.left
  have hg : SSet.modelCategoryQuillen.J.rlp g :=
    SSet.modelCategoryQuillen.J.rlp.of_isPullback hfg hp
  let x := hfg.lift (𝟙 P) (p ≫ d.i.left) (by rw [Category.id_comp, Category.assoc,
    d.retract_left,Category.comp_id])
  have hx : IsPullback x p g d.i.left := by
    apply IsPullback.of_right _ (hfg.lift_snd _ _ _) hfg
    rw [show x ≫ pullback.fst p d.r.left = 𝟙 P from hfg.lift_fst _ _ _,d.retract_left]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨Q,q,a,hq,ha⟩ := hj.2 g hg
  have h := hx.paste_horiz ha
  rw [show d.i.left ≫ j = i ≫ d.i.right from d.i.w] at h
  have h' := IsPullback.of_hasPullback q d.i.right
  exact ⟨_,_,_,SSet.modelCategoryQuillen.J.rlp.of_isPullback h' hq,h.of_right' h'⟩

private lemma kan_lift_piece {P Q X Y L K : SSet.{u}} {p : P ⟶ X} {q : Q ⟶ Y}
    {u : P ⟶ Q} {v : X ⟶ Y} (h : IsPullback u p q v)
    (hp : SSet.modelCategoryQuillen.J.rlp p) (i : K ⟶ L) (hi : SSet.modelCategoryQuillen.J i)
    (a : K ⟶ Q) (b : L ⟶ Y) (sq : CommSq a i q b)
    (t : L ⟶ X) (ht : t ≫ v = b) : sq.HasLift := by
  let w := h.lift a (i ≫ t) (by rw [sq.w,Category.assoc,ht])
  letI : HasLiftingProperty i p := hp _ hi
  let sq' : CommSq w i p t := ⟨h.lift_snd _ _ _⟩
  exact ⟨⟨sq'.lift ≫ u,by rw [← Category.assoc,sq'.fac_left,h.lift_fst],
    by rw [Category.assoc,h.w,← Category.assoc,sq'.fac_right,ht]⟩⟩

private lemma kan_on_pushout {A B C D X Y Z : SSet.{u}}
    {g : A ⟶ C} {f : A ⟶ B} {i : C ⟶ D} {j : B ⟶ D} (h : IsPushout g f i j)
    {p : X ⟶ C} {q : Y ⟶ B} {r : Z ⟶ D} {a : X ⟶ Z} {b : Y ⟶ Z}
    (ha : IsPullback a p r i) (hb : IsPullback b q r j)
    (hp : SSet.modelCategoryQuillen.J.rlp p) (hq : SSet.modelCategoryQuillen.J.rlp q) :
    SSet.modelCategoryQuillen.J.rlp r := by
  intro K L k hk
  constructor
  intro s t sq
  have hk' := hk
  simp only [SSet.modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hk
  obtain ⟨n,hn⟩ := hk
  cases hn with
  | mk l =>
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op (SimplexCategory.mk (n+1)))
    rcases Types.eq_or_eq_of_isPushout (h.map ev) (SSet.yonedaEquiv t) with ⟨x,hx⟩ | ⟨x,hx⟩
    · apply kan_lift_piece ha hp _ hk' s t sq (SSet.yonedaEquiv.symm x)
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
      exact hx
    · apply kan_lift_piece hb hq _ hk' s t sq (SSet.yonedaEquiv.symm x)
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
      exact hx

private lemma extendsKan_pushout : extendsKan.{u}.IsStableUnderCobaseChange := by
  constructor
  intro A B C D f g i j h hf
  haveI : Mono f := hf.1
  have vk := Adhesive.van_kampen' h
  refine ⟨vk.mono_of_mono_right,?_⟩
  intro P p hp
  let x := pullback.fst p g
  let y := pullback.snd p g
  have hxy := IsPullback.of_hasPullback p g
  obtain ⟨Q,q,z,hq,hz⟩ := hf.2 y (SSet.modelCategoryQuillen.J.rlp.of_isPullback hxy hp)
  let r := pushout.desc (p ≫ i) (q ≫ j) (show x ≫ p ≫ i = z ≫ q ≫ j by
    rw [← Category.assoc,hxy.w,Category.assoc,h.w,← Category.assoc z,hz.w,Category.assoc])
  have hs := IsPushout.of_hasPushout x z
  obtain ⟨h₁,h₂⟩ := (vk x z _ _ y p q r hxy hz ⟨pushout.inl_desc _ _ _⟩
    ⟨pushout.inr_desc _ _ _⟩ ⟨hs.w⟩).mp hs
  exact ⟨_,r,_,kan_on_pushout h h₁ h₂ hp hq,h₁⟩

-- Extend over each horn using the graph and the restricted subcomplex.

set_option maxHeartbeats 1000000 in
private lemma restrict_fibration {P X R T : SSet.{u}} (S : T.Subcomplex)
    (q : R ⟶ T) (hq : SSet.modelCategoryQuillen.J.rlp q)
    (p : P ⟶ (S : SSet.{u})) (hp : SSet.modelCategoryQuillen.J.rlp p)
    (x : X ⟶ R) (w : X ⟶ (S : SSet.{u})) (hs : IsPullback x w q S.ι)
    (j : P ⟶ X) (hj : SSet.anodyneExtensions j) (hw : j ≫ w = p) :
    ∃ (Q : SSet.{u}) (q' : Q ⟶ T) (i : P ⟶ Q),
      SSet.modelCategoryQuillen.J.rlp q' ∧ IsPullback i p q' S.ι := by
  haveI : Mono x := hs.mono_fst_of_mono
  haveI : Mono j := anodyne_mono _ hj
  obtain ⟨Y,i,y,hy,he,hpb,hl⟩ := restricted_square S q (j ≫ x) p
    (by rw [Category.assoc,hs.w,← Category.assoc,hw])
  refine ⟨Y,y ≫ q,i,?_,hpb⟩
  intro A B k hk
  constructor
  intro a b sq
  haveI : HasLiftingProperty k q := hq _ hk
  let sq' : CommSq (a ≫ y) k q b := ⟨by rw [Category.assoc,sq.w]⟩
  simp only [SSet.modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hk
  obtain ⟨n,hn⟩ := hk
  cases hn with
  | mk l =>
    obtain ⟨t,z,ht,hta,hz⟩ := correct_inside S q hq p hp x w hs j hj hw i y he hpb
      (SSet.horn (n+1) l) a b sq'.lift sq'.fac_right sq'.fac_left
    obtain ⟨u,hu⟩ := hl t b ht z hz
    exact ⟨⟨u,(cancel_mono y).mp (by rw [Category.assoc,hu,hta]),
      by rw [← Category.assoc,hu,ht]⟩⟩

set_option maxHeartbeats 900000 in
private lemma extendsKan_contraction {T : SSet.{u}} (S : T.Subcomplex)
    (v : (⊤_ SSet.{u}) ⟶ (S : SSet.{u})) (hv : pointedContraction v) : extendsKan S.ι := by
  refine ⟨inferInstance,?_⟩
  intro P p hp
  let J := SSet.modelCategoryQuillen.J.{u}
  let d := J.rlp.llp.factorizationData J.rlp (terminal.from P)
  have ha : SSet.anodyneExtensions d.i := d.hi
  have hf : J.rlp (terminal.from d.Z) := by
    rw [terminal.hom_ext (terminal.from d.Z) d.p]
    exact d.hp
  let q := pullback.snd (terminal.from d.Z) (terminal.from T)
  let e := pullback.fst (terminal.from d.Z) (terminal.from T)
  have hq : J.rlp q := J.rlp.of_isPullback (IsPullback.of_hasPullback _ _) hf
  let x := pullback.fst q S.ι
  let w := pullback.snd q S.ι
  have hs : IsPullback x w q S.ι := IsPullback.of_hasPullback _ _
  have hR : IsPullback (x ≫ e) w (terminal.from d.Z) (terminal.from (S : SSet.{u})) := by
    have h := hs.paste_horiz (IsPullback.of_hasPullback (terminal.from d.Z) (terminal.from T))
    rw [terminal.comp_from] at h
    exact h
  let j := hR.lift d.i p (terminal.hom_ext _ _)
  have hj := graph_anodyne v hv p hp d.i ha hf _ _ hR j (hR.lift_fst _ _ _) (hR.lift_snd _ _ _)
  exact restrict_fibration S q hq p hp x w hs j hj (hR.lift_snd _ _ _)

private lemma extendsKan_horns : SSet.modelCategoryQuillen.J.{u} ≤ extendsKan := by
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hj
  obtain ⟨n,hn⟩ := hj
  cases hn with
  | mk k => exact extendsKan_contraction (SSet.horn (n+1) k) (hornPoint k) (hornPoint_contract k)

private lemma extend_finite_Kan : finiteKanExtension.{u} := by
  letI : extendsKan.{u}.IsMultiplicative := extendsKan_mult
  letI : extendsKan.{u}.IsStableUnderCobaseChange := extendsKan_pushout
  letI : extendsKan.{u}.IsStableUnderRetracts := extendsKan_retract
  intro S T _ _ c hc
  exact (finite_saturation extendsKan extendsKan_horns c hc).2

end

private lemma fibration_generators {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) :
    ∃ (ι : Type u) (A B : ι → SimplicialPresheaf C) (g : ∀ i, A i ⟶ B i),
      (MorphismProperty.ofHoms g).rlp = modelFib M := by
  refine ⟨_, _, _, fun j => (descentGenerator J M j).hom, ?_⟩
  apply descentGenerator_criterion J M hM
  · intro j n
    exact (tensorPushout_trivialCofibration J M hM _ (hypercoverFactor_trivialCofibration M J hM j)
      (SSet.boundary.{u} n).ι).2
  · apply reduce_to_cofibrant_Kan J M hM
    intro U V p hU hV hp hf n
    exact whitehead_of_finiteKanExtension J M hM extend_finite_Kan p hU hV hp hf n

private lemma unit_weak {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) (P : SimplicialPresheaf C) :
    modelWeak M ((simplicialAdjunction J).unit.app P) :=
  local_trivial_fibration_is_weak J M hM _ (unit_locallyLifts J P)

private lemma adjoint_weak {P : Type v} [Category.{w} P] {D : Type v'} [Category.{w'} D]
    {F : P ⥤ D} {G : D ⥤ P} (adj : F ⊣ G)
    (W : MorphismProperty P) [W.HasTwoOutOfThreeProperty]
    (hunit : ∀ X, W (adj.unit.app X)) {A B : P} (i : A ⟶ B) (hi : W i) :
    (W.inverseImage G) (F.map i) := by
  change W (G.map (F.map i))
  apply of_precomp W (adj.unit.app A) _ (hunit A)
  exact (adj.unit.naturality i) ▸ W.comp_mem _ _ hi (hunit B)

private lemma small_generator_domains
    {P : Type v} [Category.{w} P] {D : Type v'} [Category.{w'} D]
    {G : D ⥤ P} {K : Type k} [SmallCategory K]
    (κ : Cardinal.{k}) [Fact κ.IsRegular] [IsCardinalFiltered K κ]
    [PreservesColimitsOfShape K G] {ι : Type*} {A B : ι → P} (g : ∀ i, A i ⟶ B i)
    (hA : ∀ i, IsCardinalPresentable (A i) κ)
    {X Y : P} (p : X ⟶ Y) (hp : MorphismProperty.ofHoms g p)
    {H : K ⥤ D} {c : Cocone H} (hc : IsColimit c) (a : X ⟶ G.obj c.pt) :
    ∃ (j : K) (a' : X ⟶ G.obj (H.obj j)), a' ≫ G.map (c.ι.app j) = a := by
  rcases hp with ⟨i⟩
  letI := hA i
  exact IsCardinalPresentable.exists_hom_of_isColimit κ (isColimitOfPreserves G hc) a


private lemma trivial_fibrations_filtered {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) :
    MorphismProperty.IsStableUnderFilteredColimits.{u,u}
      (@trivialFibrations _ _ M.categoryWithFibrations M.categoryWithWeakEquivalences) := by
  rw [← projectiveGenerators_rlp_eq J M hM, projectiveGenerators_rlp]
  constructor
  intro K _ _
  constructor
  intro U V cU cV hcU hcV t ht p hp X A B i hi
  rcases hi with ⟨n⟩
  have eqv {P Q : SimplicialPresheaf C} (q : P ⟶ Q) :
      locallyLifts (⊥ : GrothendieckTopology C) (SSet.boundary.{u} n).ι q ↔
        ∀ Y : C, HasLiftingProperty (SSet.boundary.{u} n).ι (q.app (op Y)) := by
    constructor
    · intro h Y
      constructor
      intro a b sq
      obtain ⟨R, hR, hr⟩ := h Y a b sq
      have htop : R = ⊤ := hR
      subst R
      obtain ⟨l, hl, hl'⟩ := hr (𝟙 Y) trivial
      exact ⟨⟨l, by simpa using hl, by simpa using hl'⟩⟩
    · intro h Y a b sq
      letI := h Y
      refine ⟨⊤, (⊥ : GrothendieckTopology C).top_mem Y, fun Z g _ => ?_⟩
      refine ⟨sq.lift ≫ P.map g.op, ?_, ?_⟩
      · rw [← Category.assoc, sq.fac_left]
      · rw [Category.assoc, q.naturality, ← Category.assoc, sq.fac_right]
  have hstab := (locallyLifts_filtered (⊥ : GrothendieckTopology C)
    (SSet.boundary.{u} n).ι).isStableUnderColimitsOfShape K
  have hp' : locallyLifts (⊥ : GrothendieckTopology C) (SSet.boundary.{u} n).ι p :=
    hstab.condition
      U V cU cV hcU hcV t (fun j => (eqv _).mpr (fun Y => ht j Y _ ⟨n⟩)) p hp
  exact (eqv p).mp hp' _

private lemma diagram_factorization {P : Type v} [Category.{u} P] [HasColimitsOfSize.{u,u} P]
    (K : Type u) [SmallCategory K] (κ : Cardinal.{u}) [Fact κ.IsRegular]
    [OrderBot κ.ord.ToType] {ι : Type u} {A B : ι → P} (g : ∀ i, A i ⟶ B i)
    (hA : ∀ i, IsCardinalPresentable (A i) κ) :
    HasFactorization (((MorphismProperty.ofHoms g).rlp.functorCategory K).llp)
      ((MorphismProperty.ofHoms g).rlp.functorCategory K) := by
  let I := MorphismProperty.ofHoms
    (fun ji : K × ι => (evaluationLeftAdjoint P ji.1).map (g ji.2))
  have he : I.rlp = (MorphismProperty.ofHoms g).rlp.functorCategory K := by
    ext U V q
    constructor
    · intro h j A' B' f hf
      rcases hf with ⟨i⟩
      exact (evaluationAdjunctionRight P j).hasLiftingProperty_iff _ q |>.mp
        (h _ ⟨(j, i)⟩)
    · intro h A' B' f hf
      rcases hf with ⟨⟨j, i⟩⟩
      exact (evaluationAdjunctionRight P j).hasLiftingProperty_iff _ q |>.mpr
        (h j _ ⟨i⟩)
  letI : I.IsCardinalForSmallObjectArgument κ := {
    preservesColimit := by
      intro A' B' X Y f hf p c
      rcases hf with ⟨⟨j, i⟩⟩
      let F := evaluationLeftAdjoint P j
      let G := (evaluation K P).obj j
      let adj := evaluationAdjunctionRight P j
      let e : coyoneda.obj (op (F.obj (A i))) ≅ G ⋙ coyoneda.obj (op (A i)) :=
        adj.compCoyonedaIso.app (op (A i))
      letI := hA i
      letI : PreservesColimitsOfShape κ.ord.ToType (coyoneda.obj (op (A i))) :=
        preservesColimitsOfShape_of_isCardinalPresentable (A i) κ κ.ord.ToType
      haveI : PreservesColimitsOfShape κ.ord.ToType (G ⋙ coyoneda.obj (op (A i))) :=
        comp_preservesColimitsOfShape G (coyoneda.obj (op (A i)))
      letI : PreservesColimitsOfShape κ.ord.ToType (coyoneda.obj (op (F.obj (A i)))) :=
        preservesColimitsOfShape_of_natIso (J := κ.ord.ToType) e.symm
      infer_instance }
  rw [← he]
  letI : HasFunctorialFactorization I.rlp.llp I.rlp :=
    CategoryTheory.SmallObject.hasFunctorialFactorization I κ
  infer_instance

private lemma diagram_llp_pointwise {P : Type v} [Category.{u} P] [HasLimitsOfSize.{u,u} P]
    (K : Type u) [SmallCategory K] (R : MorphismProperty P)
    [∀ (I : Type u), R.IsStableUnderLimitsOfShape (Discrete I)] :
    (R.functorCategory K).llp ≤ R.llp.functorCategory K := by
  intro U V f hf j A B g hg
  let G := evaluationRightAdjoint P j
  have hG : R.functorCategory K (G.map g) := by
    intro k
    let I := k ⟶ j
    let t : Discrete.functor (fun _ : I => A) ⟶ Discrete.functor (fun _ : I => B) :=
      Discrete.natTrans fun _ => g
    apply MorphismProperty.IsStableUnderLimitsOfShape.condition
      (W := R) _ _ _ _ (limit.isLimit _) (limit.isLimit _) t (fun _ => hg) _ _
    rintro ⟨i⟩
    exact Pi.lift_π _ _
  exact (evaluationAdjunctionLeft P j).hasLiftingProperty_iff f g |>.mpr (hf _ hG)

private lemma filtered_colimits_of_model_weak {P : Type v} [Category.{u} P]
    [HasColimitsOfSize.{u,u} P] [HasLimitsOfSize.{u,u} P] [ModelCategory P]
    [ (trivialFibrations P).IsStableUnderFilteredColimits.{u,u}]
    (hC : ∀ (K : Type u) [SmallCategory K],
      HasFactorization ((trivialFibrations P).functorCategory K).llp
        ((trivialFibrations P).functorCategory K))
    (hF : ∀ (K : Type u) [SmallCategory K],
      HasFactorization ((fibrations P).functorCategory K).llp
        ((fibrations P).functorCategory K)) :
    (weakEquivalences P).IsStableUnderFilteredColimits.{u,u} := by
  constructor
  intro K _ _
  let D := K ⥤ P
  let R := (trivialFibrations P).functorCategory K
  let S := (fibrations P).functorCategory K
  let W := (weakEquivalences P).functorCategory K
  letI : HasFactorization R.llp R := hC K
  letI : HasFactorization S.llp S := hF K
  have colimR {A B : D} (f : A ⟶ B) (hf : R f) : weakEquivalences P (colimMap f) :=
    ((trivialFibrations P).colimMap f hf).2
  have colimS {A B : D} (f : A ⟶ B) (hf : S.llp f) : weakEquivalences P (colimMap f) := by
    have hfg : (fibrations P).llp (colimMap f) := by
      intro X Y p hp
      exact (colimConstAdj (J := K) (C := P)).hasLiftingProperty_iff f p |>.mpr
        (hf ((Functor.const K).map p) (fun _ => hp))
    rw [llp_eq_of_wfs (trivialCofibrations P) (fibrations P)] at hfg
    exact hfg.2
  have colimCW {A B : D} (f : A ⟶ B) (hf : R.llp f) (hw : W f) :
      weakEquivalences P (colimMap f) := by
    let d := factorizationData S.llp S f
    have hi : W d.i := by
      haveI : ∀ I : Type u, (fibrations P).IsStableUnderLimitsOfShape (Discrete I) := by
        intro I
        rw [← rlp_eq_of_wfs (trivialCofibrations P) (fibrations P)]
        infer_instance
      have h := diagram_llp_pointwise K (fibrations P) d.i d.hi
      intro j
      have hj := h j
      rw [llp_eq_of_wfs (trivialCofibrations P) (fibrations P)] at hj
      exact hj.2
    have hwp : W d.p := by
      intro j
      apply of_precomp (weakEquivalences P) (d.i.app j) (d.p.app j) (hi j)
      have he : d.i.app j ≫ d.p.app j = f.app j := congrArg (fun r => r.app j) d.fac
      rw [he]
      exact hw j
    haveI : HasLiftingProperty f d.p := hf _ (fun j => ⟨d.hp j, hwp j⟩)
    exact colimS f (S.llp.of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi)
  have colimW {A B : D} (f : A ⟶ B) (hf : W f) : weakEquivalences P (colimMap f) := by
    let d := factorizationData R.llp R f
    have hi : W d.i := by
      intro j
      apply of_postcomp (weakEquivalences P) (d.i.app j) (d.p.app j) (d.hp j).2
      have he : d.i.app j ≫ d.p.app j = f.app j := congrArg (fun r => r.app j) d.fac
      rw [he]
      exact hf j
    have hd := congrArg (colim (J := K) (C := P)).map d.fac
    rw [Functor.map_comp] at hd
    change weakEquivalences P ((colim (J := K) (C := P)).map f)
    rw [← hd]
    exact (weakEquivalences P).comp_mem _ _ (colimCW d.i d.hi hi) (colimR d.p d.hp)
  constructor
  intro A B cA cB hcA hcB f hf p hp
  let eA := (colimit.isColimit A).coconePointUniqueUpToIso hcA
  let eB := (colimit.isColimit B).coconePointUniqueUpToIso hcB
  have e : eA.hom ≫ p = colimMap f ≫ eB.hom := by
    apply colimit.hom_ext
    intro k
    have hA : colimit.ι A k ≫ eA.hom = cA.ι.app k :=
      (colimit.isColimit A).comp_coconePointUniqueUpToIso_hom hcA k
    have hB : colimit.ι B k ≫ eB.hom = cB.ι.app k :=
      (colimit.isColimit B).comp_coconePointUniqueUpToIso_hom hcB k
    rw [← Category.assoc, hA, ι_colimMap_assoc, hB]
    exact hp k
  apply of_precomp (weakEquivalences P) eA.hom p (of_isIso (weakEquivalences P) _)
  rw [e]
  exact RespectsIso.postcomp (weakEquivalences P) _ _ (colimW f hf)

private lemma weak_filtered_from_generators {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M)
    {ι : Type u} {A B : ι → SimplicialPresheaf C} (g : ∀ i, A i ⟶ B i)
    (hg : (MorphismProperty.ofHoms g).rlp = modelFib M) :
    (localWeakEquivalences J).IsStableUnderFilteredColimits.{u,u} := by
  letI := M
  let P := SimplicialPresheaf C
  letI : (trivialFibrations P).IsStableUnderFilteredColimits.{u,u} :=
    trivial_fibrations_filtered J M hM
  let T : ((C × ℕ) ⊕ ι) → P := Sum.elim
    (fun q => (evaluationLeftAdjoint SSet.{u} (op q.1)).obj (SSet.boundary.{u} q.2 : SSet.{u})) A
  obtain ⟨κ, hκ, _, hT⟩ := presentable_generators_and_sieves J T
  letI : Fact κ.IsRegular := hκ
  letI : Nonempty κ.ord.ToType := IsCardinalFiltered.nonempty κ.ord.ToType κ
  letI : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
  rw [← hM.1]
  apply filtered_colimits_of_model_weak
  · intro K _
    rw [← projectiveGenerators_rlp_eq J M hM]
    exact diagram_factorization K κ (fun (q : C × ℕ) => projectiveGenerator q.1 q.2)
      (fun q => hT (.inl q))
  · intro K _
    change HasFactorization ((modelFib M).functorCategory K).llp ((modelFib M).functorCategory K)
    rw [← hg]
    exact diagram_factorization K κ g (fun i => hT (.inr i))

set_option maxHeartbeats 1000000 in
private lemma constructSheafModel {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (M : ModelCategory (SimplicialPresheaf C))
    (hM : IsLocalProjective J M) :
    ∃ N : ModelCategory (SimplicialSheaf J),
      modelWeak N = (modelWeak M).inverseImage (inclusion J) ∧
      modelFib N = (modelFib M).inverseImage (inclusion J) := by
  letI := M
  let P := SimplicialPresheaf C
  let D := SimplicialSheaf J
  let G := inclusion J
  let adj := simplicialAdjunction J
  letI : (flipFunctor SimplexCategoryᵒᵖ Cᵒᵖ (Type u)).IsEquivalence :=
    inferInstanceAs (Functor.flipping (C := SimplexCategoryᵒᵖ) (D := Cᵒᵖ) (E := Type u)).functor.IsEquivalence
  letI : G.Full := inferInstanceAs (inclusion J).Full
  letI : G.Faithful := inferInstanceAs (inclusion J).Faithful
  letI : Reflective G := { L := sheafification J, adj := adj }
  letI : HasColimitsOfSize.{u,u} P := inferInstanceAs (HasColimitsOfSize.{u,u} (Cᵒᵖ ⥤ SSet.{u}))
  letI : HasColimitsOfSize.{u,u} D := hasColimits_of_reflective G
  obtain ⟨ι, A, B, g, hg⟩ := fibration_generators J M hM
  let S : ((C × ℕ) ⊕ ι) → P := Sum.elim
    (fun q => (evaluationLeftAdjoint SSet.{u} (op q.1)).obj (SSet.boundary.{u} q.2 : SSet.{u}))
    A
  obtain ⟨κ, hκ, hacc, hS⟩ := presentable_generators_and_sieves J S
  letI : Fact κ.IsRegular := hκ
  letI : (sheafToPresheaf J (Type u)).IsCardinalAccessible κ := hacc
  let K : Type u := κ.ord.ToType
  letI : NoMaxOrder K := Cardinal.noMaxOrder hκ.out.aleph0_le
  letI : IsCardinalFiltered K κ := inferInstanceAs (IsCardinalFiltered κ.ord.ToType κ)
  letI : Nonempty K := IsCardinalFiltered.nonempty K κ
  letI : OrderBot K := WellFoundedLT.toOrderBot K
  letI : PreservesColimitsOfShape K G := inclusion_preserves J κ K
  have hunit (X : P) : weakEquivalences P (adj.unit.app X) := unit_weak J M hM X
  letI : (weakEquivalences P).IsStableUnderFilteredColimits.{u,u} := by
    change (modelWeak M).IsStableUnderFilteredColimits
    rw [hM.1]
    exact weak_filtered_from_generators J M hM g hg
  letI : ((weakEquivalences P).inverseImage G).IsStableUnderFilteredColimits.{u,u} :=
    inverseImage_filtered adj (weakEquivalences P) hunit
  letI : (⊤ : MorphismProperty D).IsStableUnderTransfiniteCompositionOfShape K :=
    ⟨by intro X Y f hf; exact MorphismProperty.top_apply f⟩
  have h₁ : HasFactorization ((trivialFibrations P).inverseImage G).llp
      ((trivialFibrations P).inverseImage G) := by
    simpa only [inf_top_eq] using
      (transferFactorization (L := cofibrations P) adj K (projectiveGenerators C)
        (projectiveGenerators_rlp_eq J M hM)
        (by
          intro X Y p hp H c hc a
          exact small_generator_domains (G := G) (K := K) κ
            (fun (q : C × ℕ) => projectiveGenerator q.1 q.2)
            (fun q => hS (.inl q)) p hp hc a)
        (⊤ : MorphismProperty D) (by intro X Y i hi; exact MorphismProperty.top_apply _))
  have h₂ : HasFactorization (((fibrations P).inverseImage G).llp ⊓
      (weakEquivalences P).inverseImage G) ((fibrations P).inverseImage G) :=
    transferFactorization (L := trivialCofibrations P) adj K (.ofHoms g) hg
      (by
        intro X Y p hp H c hc a
        exact small_generator_domains (G := G) (K := K) κ g (fun i => hS (.inr i)) p hp hc a)
      ((weakEquivalences P).inverseImage G)
      (by intro X Y i hi; exact adjoint_weak adj (weakEquivalences P) hunit i hi.2)
  exact ⟨transferredModel G h₁ h₂, transferredModel_spec G h₁ h₂⟩

end OMA.LocalProjective

theorem OMA.solution : type_of% @OMA.S_mo_129002.main := by
  intro C _ J M hM
  exact OMA.LocalProjective.constructSheafModel J M hM
