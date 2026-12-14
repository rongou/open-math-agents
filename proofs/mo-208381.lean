import OMAStatements.S_mo_208381

/- Crux. For every monad T on Profinite, all T-algebras X, Y, A with A finite,
   every algebra map e : X ⟶ Y with a continuous section on the carriers,
   every surjective algebra map r : X ⟶ A, every type D and every pair of
   functions c : Y.A → D and d : A.A → D, if c (e x) = d (r x) for every
   x : X.A, then there exist a finite T-algebra B and an algebra map q : Y ⟶ B
   such that for every y z : Y.A, q y = q z implies c y = c z. -/

open CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.Mo208381

open OMA.S_mo_208381

noncomputable section

variable {T : Monad Profinite.{u}}

private def finiteSpace (A : Type u) [Finite A] : Profinite.{u} :=
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  Profinite.of A

private instance (A : Type u) [Finite A] : Finite (finiteSpace A) :=
  inferInstanceAs (Finite A)

private def finiteHom {A B : Profinite.{u}} [Finite A] (f : A → B) : A ⟶ B :=
  CompHausLike.ofHom _ ⟨f, by
    letI : DiscreteTopology A := Finite.instDiscreteTopology
    exact continuous_of_discreteTopology⟩

private def finiteSplit {A B : Profinite.{u}} [Finite B] {p : A ⟶ B}
    (hp : Function.Surjective p) : SplitEpi p where
  section_ := finiteHom hp.hasRightInverse.choose
  id := by
    ext x
    exact hp.hasRightInverse.choose_spec x

private def quotientAlgebra (X : Monad.Algebra T) {B : Profinite.{u}} (p : X.A ⟶ B)
    (hp : SplitEpi p) (b : T.obj B ⟶ B)
    (hb : T.map p ≫ b = X.a ≫ p) : Monad.Algebra T where
  A := B
  a := b
  unit := by
    letI : IsSplitEpi p := IsSplitEpi.mk' hp
    rw [← cancel_epi p]
    have hn : p ≫ T.η.app B ≫ b = T.η.app X.A ≫ T.map p ≫ b :=
      T.η.naturality_assoc p b
    rw [hn, hb, X.unit_assoc, Category.comp_id]
  assoc := by
    letI : IsSplitEpi p := IsSplitEpi.mk' hp
    rw [← cancel_epi (T.map (T.map p))]
    have hn : T.map (T.map p) ≫ T.μ.app B ≫ b = T.μ.app X.A ≫ T.map p ≫ b :=
      T.μ.naturality_assoc p b
    rw [hn, hb, X.assoc_assoc, ← Functor.map_comp_assoc, hb, Functor.map_comp,
      Category.assoc, hb]

private theorem pointwiseEqvGen {A B : Type*} [Finite A] {R : A → A → Prop}
    (hR : ∀ a, R a a) (F : (A → A) → B)
    (hF : ∀ f g : A → A, (∀ a, R (f a) (g a)) → F f = F g)
    (f g : A → A) (h : ∀ a, Relation.EqvGen R (f a) (g a)) :
    F f = F g := by
  classical
  letI := Fintype.ofFinite A
  let p (s : Finset A) (a : A) := if a ∈ s then g a else f a
  have hs : ∀ s, F f = F (p s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [p]
    | @insert a s ha ih =>
      let k (b x : A) := if x = a then b else p s x
      have he : ∀ b c, Relation.EqvGen R b c → F (k b) = F (k c) := by
        intro b c hbc
        induction hbc with
        | rel b c hbc =>
          apply hF
          intro x
          by_cases hx : x = a
          · simpa [k, hx] using hbc
          · simpa [k, hx] using hR (p s x)
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      have hleft : k (f a) = p s := by
        funext x
        by_cases hx : x = a
        · subst x
          simp [k, p, ha]
        · simp [k, hx]
      have hright : k (g a) = p (insert a s) := by
        funext x
        by_cases hx : x = a <;> simp [k, p, hx]
      exact ih.trans (hleft ▸ hright ▸ he _ _ (h a))
  simpa [p, funext (fun a => if_pos (Finset.mem_univ a))] using hs Finset.univ

private theorem finiteRefinement {X Y A : Monad.Algebra T} [Finite A.A]
    (e : X ⟶ Y) (he : SplitEpi e.f) (r : X ⟶ A) (hr : Function.Surjective r.f)
    {D : Type*} (c : Y.A → D) (d : A.A → D) (hd : ∀ x, c (e.f x) = d (r.f x)) :
    ∃ (B : Monad.Algebra T) (_ : Finite B.A) (q : Y ⟶ B),
      ∀ y z, q.f y = q.f z → c y = c z := by
  classical
  let R (a b : A.A) := ∃ x y : X.A, e.f x = e.f y ∧ r.f x = a ∧ r.f y = b
  have hR : ∀ a, R a a := fun a => by
    obtain ⟨x, hx⟩ := hr a
    exact ⟨x, x, rfl, hx, hx⟩
  let S : Setoid A.A := ⟨Relation.EqvGen R, Relation.EqvGen.is_equivalence R⟩
  let Q := finiteSpace (Quotient S)
  let p : A.A ⟶ Q := finiteHom (fun a => Quotient.mk S a)
  have hp : SplitEpi p := finiteSplit (show Function.Surjective (Quotient.mk S) from
    Quotient.mk_surjective)
  let q : Y.A ⟶ Q := he.section_ ≫ r.f ≫ p
  have hq : e.f ≫ q = r.f ≫ p := by
    ext x
    change Quotient.mk S (r.f (he.section_ (e.f x))) = Quotient.mk S (r.f x)
    apply Quotient.sound
    apply Relation.EqvGen.rel
    refine ⟨he.section_ (e.f x), x, ?_, rfl, rfl⟩
    exact congrArg (fun f : Y.A ⟶ Y.A => f (e.f x)) he.id
  have hw : ∀ f g : A.A → A.A, (∀ a, R (f a) (g a)) →
      T.map (finiteHom f) ≫ A.a ≫ p = T.map (finiteHom g) ≫ A.a ≫ p := by
    intro f g h
    choose l m hmm hl hm using h
    let l' : A.A ⟶ X.A := finiteHom l
    let m' : A.A ⟶ X.A := finiteHom m
    have eql : finiteHom f = l' ≫ r.f := by ext a; exact (hl a).symm
    have eqm : finiteHom g = m' ≫ r.f := by ext a; exact (hm a).symm
    have eqe : l' ≫ e.f = m' ≫ e.f := by ext a; exact hmm a
    have step (k : A.A ⟶ X.A) :
        T.map (k ≫ r.f) ≫ A.a ≫ p = T.map (k ≫ e.f) ≫ Y.a ≫ q := by
      rw [Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc, r.h_assoc, e.h_assoc]
      exact congrArg (fun f => T.map k ≫ X.a ≫ f) hq.symm
    rw [eql, eqm, step, step, eqe]
  have hcollapse :
      T.map (𝟙 A.A) ≫ A.a ≫ p = T.map (p ≫ hp.section_) ≫ A.a ≫ p := by
    have hh := pointwiseEqvGen hR
      (fun f : A.A → A.A => T.map (finiteHom f) ≫ A.a ≫ p) hw
      (fun a => a) (fun a => hp.section_ (p a)) (fun a => by
        apply (Quotient.exact (s := S))
        exact (congrArg (fun f : Q ⟶ Q => f (p a)) hp.id).symm)
    exact hh
  let b : T.obj Q ⟶ Q := T.map hp.section_ ≫ A.a ≫ p
  have hb : T.map p ≫ b = A.a ≫ p := by
    rw [show b = T.map hp.section_ ≫ A.a ≫ p from rfl, ← Functor.map_comp_assoc,
      ← hcollapse, T.toFunctor.map_id, Category.id_comp]
  let B := quotientAlgebra A p hp b hb
  have hhom : T.map q ≫ B.a = Y.a ≫ q := by
    change T.map q ≫ b = Y.a ≫ q
    letI : IsSplitEpi e.f := IsSplitEpi.mk' he
    apply (cancel_epi (T.map e.f)).1
    calc
      T.map e.f ≫ T.map q ≫ b = T.map (r.f ≫ p) ≫ b := by
        exact (T.toFunctor.map_comp_assoc e.f q b).symm.trans
          (congrArg (fun k : X.A ⟶ Q => T.map k ≫ b) hq)
      _ = X.a ≫ r.f ≫ p := by
        rw [Functor.map_comp, Category.assoc, hb, r.h_assoc]
      _ = T.map e.f ≫ Y.a ≫ q := by
        rw [e.h_assoc, hq]
  refine ⟨B, inferInstanceAs (Finite (Quotient S)), ⟨q, hhom⟩, ?_⟩
  intro y z hyz
  have hsec (v : Y.A) : e.f (he.section_ v) = v :=
    congrArg (fun f : Y.A ⟶ Y.A => f v) he.id
  have hv := Quotient.exact (s := S) hyz
  have hcolor : ∀ a b, Relation.EqvGen R a b → d a = d b := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨x, y, hxy, rfl, rfl⟩ := h
      rw [← hd x, ← hd y, hxy]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  calc
    c y = d (r.f (he.section_ y)) := (congrArg c (hsec y)).symm.trans (hd _)
    _ = d (r.f (he.section_ z)) := hcolor _ _ hv
    _ = c z := (hd _).symm.trans (congrArg c (hsec z))

private theorem finiteImage {X A : Monad.Algebra T} [Finite A.A] (f : X ⟶ A) :
    ∃ (I : Monad.Algebra T) (_ : Finite I.A) (r : X ⟶ I) (i : I ⟶ A),
      Function.Surjective r.f ∧ r ≫ i = f := by
  let B := Profinite.of (Set.range f.f)
  let p : X.A ⟶ B := CompHausLike.ofHom _
    ⟨fun x => ⟨f.f x, x, rfl⟩, f.f.hom.hom.continuous.subtype_mk _⟩
  let i : B ⟶ A.A := finiteHom (fun x => x.val)
  have hpi : p ≫ i = f.f := by ext x; rfl
  have hsurj : Function.Surjective p := by
    rintro ⟨a, x, rfl⟩
    exact ⟨x, rfl⟩
  letI : Finite B := inferInstanceAs (Finite (Set.range f.f))
  let hp := finiteSplit hsurj
  have hs : hp.section_ ≫ f.f = i := by rw [← hpi, ← Category.assoc, hp.id, Category.id_comp]
  let b := T.map hp.section_ ≫ X.a ≫ p
  have hbi : b ≫ i = T.map i ≫ A.a := by
    simp only [b, Category.assoc, hpi, ← f.h, ← Functor.map_comp_assoc, hs]
  haveI : Mono i := (CompHausLike.mono_iff_injective i).mpr Subtype.val_injective
  have hb : T.map p ≫ b = X.a ≫ p := by
    rw [← cancel_mono i, Category.assoc, hbi, ← Functor.map_comp_assoc, hpi, f.h, Category.assoc, hpi]
  let I := quotientAlgebra X p hp b hb
  exact ⟨I, inferInstanceAs (Finite (Set.range f.f)), ⟨p, hb⟩, ⟨i, hbi.symm⟩,
    hsurj, Monad.Algebra.Hom.ext hpi⟩

private abbrev carrier (T : Monad Profinite.{u}) := T.forget ⋙ CategoryTheory.forget Profinite

private theorem limitPoints {J : Type*} [Category J] {F : J ⥤ Monad.Algebra T}
    {C : Cone F} (hC : IsLimit C) [PreservesLimit F (carrier T)] {x y : C.pt.A}
    (h : ∀ j, (C.π.app j).f x = (C.π.app j).f y) : x = y := by
  let h' := isLimitOfPreserves (carrier T) hC
  apply (Types.isLimitEquivSections h').injective
  apply Subtype.ext
  funext j
  exact h j

private instance {J : Type*} [Category J] [HasLimitsOfShape J Profinite.{u}] :
    HasLimitsOfShape J (Monad.Algebra T) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape T.forget

private theorem finiteProd (A B : Monad.Algebra T) [Finite A.A] [Finite B.A] :
    Finite (Limits.prod A B).A := by
  apply Finite.of_injective (fun x : (Limits.prod A B).A =>
    ((Limits.prod.fst : Limits.prod A B ⟶ A).f x, (Limits.prod.snd : Limits.prod A B ⟶ B).f x))
  intro x y h
  apply limitPoints (limit.isLimit (pair A B))
  intro j
  rcases j with ⟨j⟩
  cases j
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private def trivialAlgebra (T : Monad Profinite.{u}) : Monad.Algebra T where
  A := finiteSpace PUnit.{u+1}
  a := CompHausLike.ofHom _ ⟨fun _ => PUnit.unit, continuous_const⟩
  unit := by ext x; exact Subsingleton.elim (α := PUnit.{u+1}) _ _
  assoc := by ext x; exact Subsingleton.elim (α := PUnit.{u+1}) _ _

private def toTrivial (X : Monad.Algebra T) : X ⟶ trivialAlgebra T where
  f := CompHausLike.ofHom _ ⟨fun _ => PUnit.unit, continuous_const⟩
  h := by ext x; exact Subsingleton.elim (α := PUnit.{u+1}) _ _

private abbrev modelSpace (n : ℕ) := finiteSpace (ULift.{u} (Fin n))

private def modelAlgebra (T : Monad Profinite.{u}) (n : ℕ) (a : T.obj (modelSpace n) ⟶ modelSpace n)
    (h : T.η.app (modelSpace n) ≫ a = 𝟙 _)
    (k : T.μ.app (modelSpace n) ≫ a = T.map a ≫ a) : Monad.Algebra T :=
  ⟨modelSpace n, a, h, k⟩

private abbrev Models (T : Monad Profinite.{u}) : Type u :=
  Σ n : ℕ, {a : T.obj (modelSpace n) ⟶ modelSpace n //
    T.η.app (modelSpace n) ≫ a = 𝟙 _ ∧ T.μ.app (modelSpace n) ≫ a = T.map a ≫ a}

private def model (T : Monad Profinite.{u}) (m : Models T) : Monad.Algebra T :=
  modelAlgebra T m.1 m.2.1 m.2.2.1 m.2.2.2

private abbrev FiniteModels (T : Monad Profinite.{u}) := InducedCategory _ (model T)

private abbrev modelIncl (T : Monad Profinite.{u}) : FiniteModels T ⥤ Monad.Algebra T :=
  inducedFunctor (model T)

private theorem modelRep (B : Monad.Algebra T) [Finite B.A] :
    ∃ m : FiniteModels T, Nonempty (B ≅ (modelIncl T).obj m) := by
  letI := Fintype.ofFinite B.A
  let e : B.A ≃ modelSpace (Fintype.card B.A) :=
    (Fintype.equivFin B.A).trans Equiv.ulift.symm
  let p : B.A ⟶ modelSpace (Fintype.card B.A) := finiteHom e
  have hp := finiteSplit (show Function.Surjective p from e.surjective)
  let b := T.map hp.section_ ≫ B.a ≫ p
  have hs : p ≫ hp.section_ = 𝟙 _ := by
    ext x
    apply e.injective
    exact congrArg (fun f : modelSpace (Fintype.card B.A) ⟶ _ => f (p x)) hp.id
  have hb : T.map p ≫ b = B.a ≫ p := by
    dsimp only [b]
    rw [← Functor.map_comp_assoc, hs, T.toFunctor.map_id, Category.id_comp]
  let C := quotientAlgebra B p hp b hb
  let m : FiniteModels T := ⟨Fintype.card B.A, ⟨b, C.unit, C.assoc⟩⟩
  let iso := CompHausLike.isoOfBijective p e.bijective
  exact ⟨m, ⟨Monad.Algebra.isoMk iso hb⟩⟩

private def IsSurjectiveArrow (X : Monad.Algebra T) :
    ObjectProperty (StructuredArrow X (modelIncl T)) :=
  fun q => Function.Surjective q.hom.f

private abbrev Quotients (X : Monad.Algebra T) := (IsSurjectiveArrow X).FullSubcategory

private abbrev quotientDiagram (X : Monad.Algebra T) : Quotients X ⥤ Monad.Algebra T :=
  (IsSurjectiveArrow X).ι ⋙ StructuredArrow.proj _ _ ⋙ modelIncl T

private def quotientCone (X : Monad.Algebra T) : Cone (quotientDiagram X) where
  pt := X
  π :=
    { app := fun q => q.obj.hom
      naturality := by
        intro p q f
        change 𝟙 X ≫ q.obj.hom = p.obj.hom ≫ (modelIncl T).map f.hom.right
        rw [Category.id_comp]
        exact (StructuredArrow.w f.hom).symm }

private theorem finiteFactor {X B : Monad.Algebra T} [Finite B.A] (f : X ⟶ B) :
    ∃ (q : Quotients X) (g : (quotientDiagram X).obj q ⟶ B), q.obj.hom ≫ g = f := by
  obtain ⟨I, hI, r, i, hs, hi⟩ := finiteImage f
  obtain ⟨m, ⟨e⟩⟩ := modelRep I
  let q : Quotients X :=
    ⟨StructuredArrow.mk (r ≫ e.hom), fun y => by
      have hv : Function.Surjective e.hom.f := (Profinite.epi_iff_surjective _).mp
        (inferInstanceAs (Epi ((Monad.forget T).map e.hom)))
      obtain ⟨z, hz⟩ := hv y
      obtain ⟨x, hx⟩ := hs z
      exact ⟨x, by change e.hom.f (r.f x) = y; rw [hx, hz]⟩⟩
  refine ⟨q, e.inv ≫ i, ?_⟩
  change (r ≫ e.hom) ≫ e.inv ≫ i = f
  simpa using hi

private instance quotientCofiltered (X : Monad.Algebra T) : IsCofiltered (Quotients X) where
  nonempty := by
    haveI : Finite (trivialAlgebra T).A := inferInstanceAs (Finite PUnit)
    obtain ⟨q, _, _⟩ := finiteFactor (toTrivial X)
    exact ⟨q⟩
  cone_objs p q := by
    letI : Finite ((quotientDiagram X).obj p).A := inferInstanceAs (Finite (modelSpace p.obj.right.1))
    letI : Finite ((quotientDiagram X).obj q).A := inferInstanceAs (Finite (modelSpace q.obj.right.1))
    letI := finiteProd ((quotientDiagram X).obj p) ((quotientDiagram X).obj q)
    let k : X ⟶ Limits.prod ((quotientDiagram X).obj p) ((quotientDiagram X).obj q) :=
      Limits.prod.lift p.obj.hom q.obj.hom
    obtain ⟨r, g, hg⟩ := finiteFactor k
    let rπ : X ⟶ (quotientDiagram X).obj r := r.obj.hom
    let l : (quotientDiagram X).obj r ⟶ (quotientDiagram X).obj p := g ≫ Limits.prod.fst
    let m : (quotientDiagram X).obj r ⟶ (quotientDiagram X).obj q := g ≫ Limits.prod.snd
    refine ⟨r, ⟨StructuredArrow.homMk (InducedCategory.homMk l) ?_⟩,
      ⟨StructuredArrow.homMk (InducedCategory.homMk m) ?_⟩, trivial⟩
    · change rπ ≫ g ≫ Limits.prod.fst = p.obj.hom
      change rπ ≫ g = k at hg
      rw [← Category.assoc, hg]
      exact Limits.prod.lift_fst _ _
    · change rπ ≫ g ≫ Limits.prod.snd = q.obj.hom
      change rπ ≫ g = k at hg
      rw [← Category.assoc, hg]
      exact Limits.prod.lift_snd _ _
  cone_maps {p q} f g := by
    refine ⟨p, 𝟙 _, ?_⟩
    simp only [Category.id_comp]
    apply ObjectProperty.hom_ext
    apply StructuredArrow.hom_ext
    apply InducedCategory.hom_ext
    haveI : Epi p.obj.hom.f := (Profinite.epi_iff_surjective _).mpr p.property
    haveI : Epi p.obj.hom := Monad.algebra_epi_of_epi T _
    apply (cancel_epi p.obj.hom).mp
    exact (StructuredArrow.w f.hom).trans (StructuredArrow.w g.hom).symm

private abbrev finiteCompletion (X : Monad.Algebra T) := limit (quotientDiagram X)

private def completionUnit (X : Monad.Algebra T) : X ⟶ finiteCompletion X :=
  limit.lift _ (quotientCone X)

private theorem completionUnit_π (X : Monad.Algebra T) (q : Quotients X) :
    completionUnit X ≫ limit.π (quotientDiagram X) q = q.obj.hom :=
  limit.lift_π (quotientCone X) q

private theorem completionProfinite (X : Monad.Algebra T) :
    IsProfiniteAlgebra T (finiteCompletion X) := by
  refine ⟨Quotients X, inferInstance, inferInstance, quotientDiagram X, ?_, limit.cone _,
    ⟨limit.isLimit _⟩, ⟨Iso.refl _⟩⟩
  intro q
  exact inferInstanceAs (Finite (modelSpace q.obj.right.1))

private theorem completionUnitSurjective (X : Monad.Algebra T) :
    Function.Surjective (completionUnit X).f := by
  intro y
  letI : Nonempty (Quotients X) := IsCofiltered.nonempty
  let t (q : Quotients X) : Set X.A :=
    {x | q.obj.hom.f x = (limit.π (quotientDiagram X) q).f y}
  have step {p q : Quotients X} (f : p ⟶ q) : t p ⊆ t q := by
    intro x hx
    have h₁ : p.obj.hom ≫ (quotientDiagram X).map f = q.obj.hom :=
      StructuredArrow.w f.hom
    change q.obj.hom.f x = (limit.π (quotientDiagram X) q).f y
    rw [← h₁, ← limit.w (quotientDiagram X) f]
    exact congrArg ((quotientDiagram X).map f).f hx
  have ht (q : Quotients X) : IsClosed (t q) :=
    isClosed_singleton.preimage q.obj.hom.f.hom.hom.continuous
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun p q => by
      obtain ⟨r, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs p q
      exact ⟨r, step f, step g⟩)
    (fun q => q.property _) (fun q => (ht q).isCompact) ht
  refine ⟨x, limitPoints (limit.isLimit (quotientDiagram X)) ?_⟩
  intro q
  exact (congrArg (fun f : X ⟶ _ => f.f x) (completionUnit_π X q)).trans
    (Set.mem_iInter.mp hx q)

private instance (X : Monad.Algebra T) : Epi (completionUnit X) := by
  haveI : Epi (completionUnit X).f :=
    (Profinite.epi_iff_surjective _).mpr (completionUnitSurjective X)
  exact Monad.algebra_epi_of_epi T _

private theorem liftFinite {X B : Monad.Algebra T} [Finite B.A] (f : X ⟶ B) :
    ∃ g : finiteCompletion X ⟶ B, completionUnit X ≫ g = f := by
  obtain ⟨q, g, h⟩ := finiteFactor f
  refine ⟨limit.π _ q ≫ g, ?_⟩
  rw [← Category.assoc, completionUnit_π]
  exact h

private theorem profiniteOfSeparating (X : Monad.Algebra T)
    (h : ∀ x y : X.A, x ≠ y →
      ∃ (B : Monad.Algebra T) (_ : Finite B.A) (f : X ⟶ B), f.f x ≠ f.f y) :
    IsProfiniteAlgebra T X := by
  have hinj : Function.Injective (completionUnit X).f := by
    intro x y hxy
    by_contra hn
    obtain ⟨B, hB, f, hf⟩ := h x y hn
    obtain ⟨g, hg⟩ := liftFinite f
    apply hf
    rw [← hg]
    exact congrArg g.f hxy
  letI : IsIso (completionUnit X).f :=
    CompHausLike.isIso_of_bijective _ ⟨hinj, completionUnitSurjective X⟩
  letI : IsIso (completionUnit X) := Monad.algebra_iso_of_iso T _
  obtain ⟨J, hJ, hc, F, hF, c, hl, ⟨i⟩⟩ := completionProfinite X
  exact ⟨J, hJ, hc, F, hF, c, hl, ⟨asIso (completionUnit X) ≪≫ i⟩⟩

private theorem liftProfinite {X Y : Monad.Algebra T} (hY : IsProfiniteAlgebra T Y) (f : X ⟶ Y) :
    ∃ g : finiteCompletion X ⟶ Y, completionUnit X ≫ g = f := by
  obtain ⟨J, hJ, hco, F, hF, C, ⟨hC⟩, ⟨i⟩⟩ := hY
  choose l hl using fun j : J => by
    letI := hF j
    exact liftFinite (f ≫ i.hom ≫ C.π.app j)
  let D : Cone F :=
    { pt := finiteCompletion X
      π :=
        { app := l
          naturality := by
            intro j k m
            change 𝟙 _ ≫ l k = l j ≫ F.map m
            rw [Category.id_comp]
            apply (cancel_epi (completionUnit X)).mp
            calc
              completionUnit X ≫ l k = f ≫ i.hom ≫ C.π.app k := hl k
              _ = (f ≫ i.hom ≫ C.π.app j) ≫ F.map m := by simp only [Category.assoc, C.w]
              _ = completionUnit X ≫ l j ≫ F.map m := by rw [← hl j, Category.assoc] } }
  have hdesc : completionUnit X ≫ hC.lift D = f ≫ i.hom := by
    apply hC.hom_ext
    intro j
    rw [Category.assoc, hC.fac, Category.assoc]
    exact hl j
  exact ⟨hC.lift D ≫ i.inv, by
    rw [← Category.assoc, hdesc, Category.assoc, i.hom_inv_id, Category.comp_id]⟩

private theorem inclusionRightAdjoint (T : Monad Profinite.{u}) :
    (IsProfiniteAlgebra T).ι.IsRightAdjoint := by
  apply (isRightAdjoint_iff_hasInitial_structuredArrow).mpr
  intro X
  let L : ProfiniteAlgebra T := ⟨finiteCompletion X, completionProfinite X⟩
  let a : StructuredArrow X (IsProfiniteAlgebra T).ι := StructuredArrow.mk (Y := L) (completionUnit X)
  choose m hm using fun Y : StructuredArrow X (IsProfiniteAlgebra T).ι =>
    liftProfinite Y.right.property Y.hom
  refine (IsInitial.ofUniqueHom (X := a)
    (fun Y => StructuredArrow.homMk (ObjectProperty.homMk (m Y)) (hm Y)) ?_).hasInitial
  intro Y g
  apply StructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  apply (cancel_epi (completionUnit X)).mp
  exact (StructuredArrow.w g).trans (hm Y).symm

private theorem splitQuotientProfinite {X Y : Monad.Algebra T}
    (e : X ⟶ Y) (he : SplitEpi e.f) (hX : IsProfiniteAlgebra T X) :
    IsProfiniteAlgebra T Y := by
  classical
  apply profiniteOfSeparating
  intro y z hyz
  obtain ⟨U, hU, hy, hz⟩ := exists_isClopen_of_totally_separated hyz
  obtain ⟨J, hJ, hco, F, hF, C, ⟨hC⟩, ⟨i⟩⟩ := hX
  let D := C.extend i.hom
  have hD : IsLimit D := hC.ofIsoLimit (C.extendIso i.symm)
  let S := T.forget.mapCone D
  have hS : IsLimit S := isLimitOfPreserves T.forget hD
  have hU' : IsClopen (e.f ⁻¹' U : Set S.pt) :=
    ⟨hU.1.preimage e.f.hom.hom.continuous, hU.2.preimage e.f.hom.hom.continuous⟩
  obtain ⟨j, V, _, hV⟩ := Profinite.exists_isClopen_of_cofiltered S hS hU'
  letI := hF j
  obtain ⟨A, hA, r, a, hr, hra⟩ := finiteImage (D.π.app j)
  have hc (x : X.A) : (e.f x ∈ U) = (a.f (r.f x) ∈ V) := by
    apply propext
    have hh := Set.ext_iff.mp hV x
    change e.f x ∈ U ↔ (D.π.app j).f x ∈ V at hh
    rw [← hra] at hh
    exact hh
  obtain ⟨B, hB, q, hq⟩ := finiteRefinement e he r hr (fun x => x ∈ U) (fun x => a.f x ∈ V) hc
  exact ⟨B, hB, q, fun h => hz ((hq y z h) ▸ hy)⟩

private def liftSplitCoequalizer {X Y : ProfiniteAlgebra T} (f g : X ⟶ Y)
    [(forgetToStone T).IsSplitPair f g] :
    Σ c : Cofork f g, IsColimit c × IsColimit ((forgetToStone T).mapCocone c) := by
  let U := forgetToStone T
  let Z := HasSplitCoequalizer.coequalizerOfSplit (U.map f) (U.map g)
  let π : Y.obj.A ⟶ Z := HasSplitCoequalizer.coequalizerπ (U.map f) (U.map g)
  let s := HasSplitCoequalizer.isSplitCoequalizer (U.map f) (U.map g)
  let lsec : Y.obj.A ⟶ X.obj.A := s.leftSection
  let rsec : Z ⟶ Y.obj.A := s.rightSection
  let sp : SplitEpi π := ⟨rsec, s.rightSection_π⟩
  letI : IsSplitEpi π := IsSplitEpi.mk' sp
  let b : T.obj Z ⟶ Z := T.map rsec ≫ Y.obj.a ≫ π
  have hs₁ : lsec ≫ f.hom.f = π ≫ rsec := s.leftSection_top
  have hs₂ : lsec ≫ g.hom.f = 𝟙 Y.obj.A := s.leftSection_bottom
  have hs₃ : f.hom.f ≫ π = g.hom.f ≫ π := s.condition
  have hb : T.map π ≫ b = Y.obj.a ≫ π := by
    calc
      T.map π ≫ b = T.map (lsec ≫ f.hom.f) ≫ Y.obj.a ≫ π := by
        change T.map π ≫ T.map rsec ≫ Y.obj.a ≫ π = _
        rw [hs₁, Functor.map_comp_assoc]
      _ = T.map lsec ≫ X.obj.a ≫ g.hom.f ≫ π := by
        rw [Functor.map_comp, Category.assoc, f.hom.h_assoc, hs₃]
      _ = Y.obj.a ≫ π := by
        rw [← g.hom.h_assoc, ← Functor.map_comp_assoc, hs₂, T.toFunctor.map_id, Category.id_comp]
  let A := quotientAlgebra Y.obj π sp b hb
  let e : Y.obj ⟶ A := ⟨π, hb⟩
  let P : ProfiniteAlgebra T := ⟨A, splitQuotientProfinite e sp Y.property⟩
  let p : Y ⟶ P := ObjectProperty.homMk e
  have hp : f ≫ p = g ≫ p :=
    ObjectProperty.hom_ext (IsProfiniteAlgebra T) (Monad.Algebra.Hom.ext hs₃)
  let c := Cofork.ofπ p hp
  have hc : IsColimit c := Cofork.IsColimit.mk' c fun k => by
    have hk : U.map f ≫ k.π.hom.f = U.map g ≫ k.π.hom.f :=
      congrArg (fun h => h.hom.f) k.condition
    let desc := Cofork.IsColimit.desc' s.isCoequalizer k.π.hom.f hk
    let l : Z ⟶ k.pt.obj.A := desc.val
    have hl : π ≫ l = k.π.hom.f := desc.property
    have hv : T.map l ≫ k.pt.obj.a = A.a ≫ l := by
      change T.map l ≫ k.pt.obj.a = b ≫ l
      apply (cancel_epi (T.map π)).mp
      calc
        T.map π ≫ T.map l ≫ k.pt.obj.a = T.map k.π.hom.f ≫ k.pt.obj.a := by
          rw [← Functor.map_comp_assoc, hl]
        _ = Y.obj.a ≫ k.π.hom.f := k.π.hom.h
        _ = T.map π ≫ b ≫ l := by
          rw [← Category.assoc (T.map π), hb, Category.assoc, hl]
    refine ⟨ObjectProperty.homMk ⟨l, hv⟩, ?_, ?_⟩
    · exact ObjectProperty.hom_ext (IsProfiniteAlgebra T) (Monad.Algebra.Hom.ext hl)
    · intro m hm
      apply ObjectProperty.hom_ext
      apply Monad.Algebra.Hom.ext
      apply (cancel_epi π).mp
      exact (congrArg (fun h => h.hom.f) hm).trans hl.symm
  exact ⟨c, hc, (isColimitMapCoconeCoforkEquiv U hp).symm s.isCoequalizer⟩

end

end OMA.Mo208381

open OMA.Mo208381 OMA.S_mo_208381

theorem OMA.solution : type_of% @OMA.S_mo_208381.main := by
  intro T
  letI : (IsProfiniteAlgebra T).ι.IsRightAdjoint := inclusionRightAdjoint T
  letI : (forgetToStone T).IsRightAdjoint := by
    unfold forgetToStone
    infer_instance
  letI : (forgetToStone T).ReflectsIsomorphisms := by
    unfold forgetToStone
    infer_instance
  letI : Monad.HasCoequalizerOfIsSplitPair (forgetToStone T) :=
    ⟨fun f g => HasColimit.mk ⟨(liftSplitCoequalizer f g).1, (liftSplitCoequalizer f g).2.1⟩⟩
  letI : Monad.PreservesColimitOfIsSplitPair (forgetToStone T) :=
    ⟨fun f g => preservesColimit_of_preserves_colimit_cocone
      (liftSplitCoequalizer f g).2.1 (liftSplitCoequalizer f g).2.2⟩
  exact ⟨Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms
    (Adjunction.ofIsRightAdjoint (forgetToStone T))⟩
