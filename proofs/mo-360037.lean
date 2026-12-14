import OMAStatements.S_mo_360037

-- Crux. For every universe u, every commutative ring R in Type u, every point x of
-- Spec R, and every finite group G in Type, the coproduct of q0 of Spec R
-- indexed by G has a finite flat group scheme structure over Spec R. For all g, h
-- in G, the summand sections satisfy s(g * h) = s(g) * s(h), and s(g) = s(h)
-- implies g = h.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section
universe u

local instance : CartesianMonoidalCategory FintypeCat.{0} :=
  .ofChosenFiniteProducts
    ⟨asEmptyCone (FintypeCat.of Unit), IsTerminal.ofUniqueHom
      (fun _ => FintypeCat.homMk fun _ => ()) (fun _ _ => by ext x)⟩
    (fun X Y =>
      ⟨BinaryFan.mk (P := FintypeCat.of (X × Y)) (FintypeCat.homMk Prod.fst)
        (FintypeCat.homMk Prod.snd),
      BinaryFan.IsLimit.mk _ (fun f g => FintypeCat.homMk fun x => (f x, g x))
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ h₁ h₂ => by
          ext x
          exact Prod.ext (ConcreteCategory.congr_hom h₁ x) (ConcreteCategory.congr_hom h₂ x))⟩)

private abbrev q0 (S : Scheme.{u}) (A : Type*) : A → Scheme.{u} := fun _ => S

private def q1 (S : Scheme.{u}) : FintypeCat.{0} ⥤ Over S where
  obj A := Over.mk (Sigma.desc (f := q0 S A) fun _ => 𝟙 S)
  map {A B} f := Over.homMk (Sigma.desc fun a : A => Sigma.ι (q0 S B) (f a)) (by
    apply Sigma.hom_ext
    intro a
    simp)
  map_id A := by
    apply Over.OverMorphism.ext
    apply Sigma.hom_ext
    intro a
    simp [FintypeCat.id_apply]
  map_comp f g := by
    apply Over.OverMorphism.ext
    apply Sigma.hom_ext
    intro a
    simp

private lemma q2 (S : Scheme.{u}) (A B : FintypeCat.{0}) :
    IsIso (CartesianMonoidalCategory.prodComparison (q1 S) A B) := by
  let a := Cofan.mk (∐ q0 S A) (Sigma.ι (q0 S A))
  let b := Cofan.mk (∐ q0 S B) (Sigma.ι (q0 S B))
  let d := Cofan.mk (∐ q0 S (A × B)) (Sigma.ι (q0 S (A × B)))
  have ha : IsUniversalColimit a :=
    (FinitaryExtensive.isVanKampen_finiteCoproducts (coproductIsCoproduct (q0 S A))).isUniversal
  have hb : IsUniversalColimit b :=
    (FinitaryExtensive.isVanKampen_finiteCoproducts (coproductIsCoproduct (q0 S B))).isUniversal
  let f : (∐ q0 S A) ⟶ S := Sigma.desc fun _ => 𝟙 S
  let g : (∐ q0 S B) ⟶ S := Sigma.desc fun _ => 𝟙 S
  have hp := ha.isPullback_prod_of_isColimit hb (fun _ => 𝟙 S) (fun _ => 𝟙 S) f g
    (q₁ := fun i j => 𝟙 S) (q₂ := fun i j => 𝟙 S)
    (fun _ _ => IsPullback.of_id_fst (f := 𝟙 S)) d (coproductIsCoproduct (q0 S (A × B)))
    (by intro i; simp [a, f]) (by intro i; simp [b, g])
  let p := (q1 S).map (fst A B)
  let q := (q1 S).map (snd A B)
  have h : IsPullback p.left q.left f g := by
    change IsPullback (Sigma.desc fun i : A × B => 𝟙 S ≫ Sigma.ι (q0 S A) i.1)
      (Sigma.desc fun i : A × B => 𝟙 S ≫ Sigma.ι (q0 S B) i.2) f g at hp
    change IsPullback (Sigma.desc fun i : A × B => Sigma.ι (q0 S A) i.1)
      (Sigma.desc fun i : A × B => Sigma.ι (q0 S B) i.2) f g
    simpa only [Category.id_comp] using hp
  have : IsIso ((Over.forget S).map (CartesianMonoidalCategory.prodComparison (q1 S) A B)) := by
    change IsIso (pullback.lift (f := f) (g := g) p.left q.left h.w)
    have hh : h.isoPullback.hom = pullback.lift (f := f) (g := g) p.left q.left h.w := by
      apply pullback.hom_ext
      · exact h.isoPullback_hom_fst.trans (pullback.lift_fst p.left q.left h.w).symm
      · exact h.isoPullback_hom_snd.trans (pullback.lift_snd p.left q.left h.w).symm
    rw [← hh]
    exact h.isoPullback.isIso_hom
  exact isIso_of_reflects_iso _ (Over.forget S)

private lemma q3 (S : Scheme.{u}) :
    IsIso (CartesianMonoidalCategory.terminalComparison (q1 S)) := by
  have : IsIso ((Over.forget S).map (CartesianMonoidalCategory.terminalComparison (q1 S))) := by
    change IsIso (Sigma.desc (f := q0 S Unit) fun _ => 𝟙 S)
    refine ⟨⟨Sigma.ι (q0 S Unit) (), ?_, ?_⟩⟩
    · apply Sigma.hom_ext
      rintro ⟨⟩
      simp
    · simp
  exact isIso_of_reflects_iso _ (Over.forget S)

local instance (S : Scheme.{u}) : (q1 S).Monoidal := by
  letI := q3 S
  letI := q2 S
  letI := preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison (q1 S)
  letI := preservesLimit_empty_of_isIso_terminalComparison (q1 S)
  letI := preservesLimitsOfShape_pempty_of_preservesTerminal (q1 S)
  letI := PreservesFiniteProducts.of_preserves_binary_and_terminal (q1 S)
  exact Functor.Monoidal.ofChosenFiniteProducts (q1 S)

private abbrev q4 (G : Type) [Group G] [Finite G] : Grp FintypeCat.{0} :=
  let X := FintypeCat.of G
  { X := X, grp := {
    one := FintypeCat.homMk fun _ => 1
    mul := FintypeCat.homMk fun p => p.1 * p.2
    one_mul := by apply FintypeCat.hom_ext; rintro ⟨_, a⟩; exact one_mul a
    mul_one := by apply FintypeCat.hom_ext; rintro ⟨a, _⟩; exact mul_one a
    mul_assoc := by apply FintypeCat.hom_ext; rintro ⟨⟨a, b⟩, c⟩; exact mul_assoc a b c
    inv := FintypeCat.homMk Inv.inv
    left_inv := by apply FintypeCat.hom_ext; intro a; exact inv_mul_cancel a
    right_inv := by apply FintypeCat.hom_ext; intro a; exact mul_inv_cancel a } }

private def q5 {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) : q4 G ⟶ q4 H :=
  Grp.homMk'' (FintypeCat.homMk f)
    (by apply FintypeCat.hom_ext; intro _; exact f.map_one)
    (by apply FintypeCat.hom_ext; rintro ⟨a, b⟩; exact f.map_mul a b)

private lemma q6 (R : CommRingCat.{u}) (A : FintypeCat.{0}) :
    IsFinite ((q1 (Spec R)).obj A).hom := by
  let A' := ULift.{u} A
  let e := Sigma.reindex (Equiv.ulift.symm : A ≃ A') (q0 (Spec R) A')
  let f : R ⟶ CommRingCat.of (A' → R) := CommRingCat.ofHom (algebraMap R (A' → R))
  have hf : IsFinite (Spec.map f) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have h : ((q1 (Spec R)).obj A).hom = e.hom ≫ sigmaSpec (fun _ : A' => R) ≫ Spec.map f := by
    apply Sigma.hom_ext
    intro a
    change _ ≫ Sigma.desc (fun _ : A => 𝟙 (Spec R)) = _
    rw [Sigma.ι_desc]
    have hReindex :
        Sigma.ι (q0 (Spec R) A) a ≫ e.hom ≫ sigmaSpec (fun _ : A' => R) ≫ Spec.map f =
          Sigma.ι (q0 (Spec R) A') (ULift.up a) ≫ sigmaSpec (fun _ : A' => R) ≫ Spec.map f :=
      Sigma.ι_reindex_hom_assoc (Equiv.ulift.symm : A ≃ A') (q0 (Spec R) A') a _
    rw [hReindex, ι_sigmaSpec_assoc, ← Spec.map_comp]
    have : f ≫ CommRingCat.ofHom (Pi.evalRingHom (fun _ : A' => R) ⟨a⟩) = 𝟙 R := by
      ext r
      rfl
    rw [this, Spec.map_id]
  rw [h]
  have : IsIso e.hom := e.isIso_hom
  have he : IsFinite e.hom := inferInstance
  have : Finite A' := inferInstanceAs (Finite (ULift.{u} A))
  have hs : IsFinite (sigmaSpec (fun _ : A' => R)) := inferInstance
  exact MorphismProperty.comp_mem (@IsFinite) _ _ he
    (MorphismProperty.comp_mem (@IsFinite) _ _ hs hf)

private lemma q7 (S : Scheme.{u}) (A : FintypeCat.{0}) :
    Flat ((q1 S).obj A).hom := by
  change Flat (Sigma.desc (f := q0 S A) fun _ => 𝟙 S)
  infer_instance

open scoped CategoryTheory.Obj

private abbrev q8 := ObjectProperty.FullSubcategory (fun G : GrpCat.{0} => Finite G)

private abbrev q9 (G : Type) [Group G] [Finite G] : q8 :=
  ⟨GrpCat.of G, inferInstanceAs (Finite G)⟩

private abbrev q10 {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) : q9 G ⟶ q9 H := ⟨GrpCat.ofHom f⟩

private abbrev q11 : q8 ⥤ Grp FintypeCat.{0} where
  obj G := letI := G.property; q4 G.obj
  map {G H} f := letI := G.property; letI := H.property; q5 f.hom.hom
  map_id _ := Grp.hom_ext _ _ rfl
  map_comp _ _ := Grp.hom_ext _ _ rfl

private abbrev q12 (R : CommRingCat.{u}) :
    q8 ⥤ OMA.S_mo_360037.FiniteFlatGroupSchemes (Spec R) :=
  (OMA.S_mo_360037.finiteFlat (Spec R)).lift (q11 ⋙ (q1 (Spec R)).mapGrp)
    (fun G => ⟨q6 R (q11.obj G).X, q7 _ (q11.obj G).X⟩)

private abbrev q13 (R : CommRingCat.{u}) : Over (Spec R) :=
  (q1 (Spec R)).obj (FintypeCat.of Unit)

private def q14 (R : CommRingCat.{u}) (G : Type) [Group G] [Finite G] :
    G →* (q13 R ⟶ ((q12 R).obj (q9 G)).obj.X) where
  toFun g := (q1 (Spec R)).map (FintypeCat.homMk (Y := (q4 G).X) fun _ => g)
  map_one' := by
    let _ : GrpObj (FintypeCat.of G) := (q4 G).grp
    exact (q1 (Spec R)).map_one (X := FintypeCat.of Unit) (M := FintypeCat.of G)
  map_mul' g h := by
    let _ : GrpObj (FintypeCat.of G) := (q4 G).grp
    exact (q1 (Spec R)).map_mul
      (FintypeCat.homMk (X := FintypeCat.of Unit) (Y := FintypeCat.of G) fun _ => g)
      (FintypeCat.homMk (X := FintypeCat.of Unit) (Y := FintypeCat.of G) fun _ => h)

private lemma q15 (R : CommRingCat.{u}) (x : Spec R) (G : Type)
    [Group G] [Finite G] : Function.Injective (q14 R G) := by
  intro a b h
  have he := congrArg (fun f => (Sigma.ι (q0 (Spec R) Unit) () ≫ f.left) x) h
  change (Sigma.ι _ () ≫ Sigma.desc (fun _ : Unit => Sigma.ι (q0 (Spec R) G) a)) x =
    (Sigma.ι _ () ≫ Sigma.desc (fun _ : Unit => Sigma.ι (q0 (Spec R) G) b)) x at he
  simp only [Sigma.ι_desc] at he
  exact congrArg Sigma.fst ((sigmaι_eq_iff (q0 (Spec R) G) a b x x).mp he)

private lemma q16 (R : CommRingCat.{u}) {G H : Type} [Group G] [Group H]
    [Finite G] [Finite H] (f : G →* H) (g : G) :
    q14 R G g ≫ ((q12 R).map (q10 f)).hom.hom.hom =
      q14 R H (f g) := by
  change (q1 (Spec R)).map _ ≫ (q1 (Spec R)).map _ = (q1 (Spec R)).map _
  rw [← Functor.map_comp]
  rfl

private lemma q17 {G H J : Type} [Group G] [Group H] [Group J]
    [Finite G] [Finite H] [Finite J] (f : G →* H) (g : H →* J) :
    q10 f ≫ q10 g = q10 (g.comp f) := rfl

private lemma q18 (G : Type) [Group G] [Finite G] :
    q10 (MonoidHom.id G) = 𝟙 (q9 G) := rfl

private lemma q19 (R : CommRingCat.{u}) (x : Spec R)
    [Preadditive (OMA.S_mo_360037.FiniteFlatGroupSchemes (Spec R))]
    (G : Type) [Group G] [Finite G] (a b : G) : a * b = b * a := by
  let F := q12 R
  let E := F.obj (q9 G)
  let P := F.obj (q9 (G × G))
  let i₁ : E ⟶ P := F.map (q10 (MonoidHom.inl G G))
  let i₂ : E ⟶ P := F.map (q10 (MonoidHom.inr G G))
  let p₁ : P ⟶ E := F.map (q10 (MonoidHom.fst G G))
  let p₂ : P ⟶ E := F.map (q10 (MonoidHom.snd G G))
  let z : E ⟶ E := F.map (q10 (1 : G →* G))
  have h₁₁ : i₁ ≫ p₁ = 𝟙 E := by
    dsimp only [i₁, p₁]
    rw [← F.map_comp, q17, show (MonoidHom.fst G G).comp
      (MonoidHom.inl G G) = MonoidHom.id G from rfl, q18, F.map_id]
  have h₁₂ : i₁ ≫ p₂ = z := by
    dsimp only [i₁, p₂]
    rw [← F.map_comp, q17]
    rfl
  have h₂₁ : i₂ ≫ p₁ = z := by
    dsimp only [i₂, p₁]
    rw [← F.map_comp, q17]
    rfl
  have h₂₂ : i₂ ≫ p₂ = 𝟙 E := by
    dsimp only [i₂, p₂]
    rw [← F.map_comp, q17, show (MonoidHom.snd G G).comp
      (MonoidHom.inr G G) = MonoidHom.id G from rfl, q18, F.map_id]
  have hz : z ≫ z = z := by
    dsimp only [z]
    rw [← F.map_comp, q17]
  -- Subtract the common cross term so that both inclusions compose to the identity.
  let m : P ⟶ E := p₁ + p₂ - p₁ ≫ z
  have h₁ : i₁ ≫ m = 𝟙 E := by
    dsimp only [m]
    rw [Preadditive.comp_sub, Preadditive.comp_add, ← Category.assoc, h₁₁, h₁₂,
      Category.id_comp, add_sub_cancel_right]
  have h₂ : i₂ ≫ m = 𝟙 E := by
    dsimp only [m]
    rw [Preadditive.comp_sub, Preadditive.comp_add, ← Category.assoc, h₂₁, h₂₂, hz,
      add_comm, add_sub_cancel_right]
  let s := q14 R (G × G)
  let t := q14 R G
  let f : P.obj.X ⟶ E.obj.X := m.hom.hom.hom
  have : IsMonHom f := m.hom.hom.isMonHom_hom
  have ha : s (a, 1) ≫ f = t a := by
    change q14 R (G × G) ((MonoidHom.inl G G) a) ≫ f = t a
    rw [← q16 R (MonoidHom.inl G G) a, Category.assoc]
    change t a ≫ (i₁ ≫ m).hom.hom.hom = t a
    rw [h₁]
    exact Category.comp_id _
  have hb : s (1, b) ≫ f = t b := by
    change q14 R (G × G) ((MonoidHom.inr G G) b) ≫ f = t b
    rw [← q16 R (MonoidHom.inr G G) b, Category.assoc]
    change t b ≫ (i₂ ≫ m).hom.hom.hom = t b
    rw [h₂]
    exact Category.comp_id _
  have hc : (a, (1 : G)) * (1, b) = (1, b) * (a, 1) := by
    apply Prod.ext <;> simp
  apply q15 R x G
  change t (a * b) = t (b * a)
  rw [map_mul, map_mul, ← ha, ← hb, ← MonObj.mul_comp, ← MonObj.mul_comp,
    ← map_mul, ← map_mul, hc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360037.main) := by
  intro H
  let R := CommRingCat.of (ULift (ZMod 2))
  obtain ⟨h⟩ := H (Spec R)
  let _ := h
  let a := Equiv.swap (0 : Fin 3) 1
  let b := Equiv.swap (1 : Fin 3) 2
  have hc := q19 R (default : Spec R) (Equiv.Perm (Fin 3)) a b
  have hh := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hc
  change (a * b) 0 = (b * a) 0 at hh
  simp only [Equiv.Perm.mul_apply, a, b] at hh
  rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
    Equiv.swap_apply_left, Equiv.swap_apply_left] at hh
  exact (by decide : (1 : Fin 3) ≠ 2) hh
