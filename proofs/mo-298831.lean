import OMAStatements.S_mo_298831
import Mathlib.Algebra.Category.Ring.Under.Limits
import Mathlib.AlgebraicGeometry.RelativeGluing

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj
open OMA.S_mo_298831

/- Crux. For all schemes P, T and Q, all p : P ⟶ T and i : Q ⟶ P,
and every d : Transport p i, if p is flat, locally of finite presentation
and surjective and i is finite, there exist a scheme Z and morphisms
q : Z ⟶ T and j : Q ⟶ Z with q finite and (i,j,p,q) a pullback.
For every scheme W, every a : W ⟶ Q and b : W ⟶ P, and every
h : (a ≫ i) ≫ p = b ≫ p, we have d.move a b h ≫ j = a ≫ j.
The quantifier over d ranges over the structure Transport defined below. -/


private theorem pullback_action {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {G X Y P Q : C} [MonObj G]
    (aX : ModObj G X) (aY : ModObj G Y) (aP : ModObj G P)
    {f : X ⟶ Y} {y : P ⟶ Y} {x : Q ⟶ X} {i : Q ⟶ P}
    (h : IsPullback x i f y)
    (hf : aX.smul ≫ f = (𝟙 G ⊗ₘ f) ≫ aY.smul)
    (hy : aP.smul ≫ y = (𝟙 G ⊗ₘ y) ≫ aY.smul) :
    ∃ aQ : ModObj G Q,
      aQ.smul ≫ x = (𝟙 G ⊗ₘ x) ≫ aX.smul ∧
      aQ.smul ≫ i = (𝟙 G ⊗ₘ i) ≫ aP.smul := by
  let s : G ⊗ Q ⟶ Q := h.lift ((𝟙 G ⊗ₘ x) ≫ aX.smul) ((𝟙 G ⊗ₘ i) ≫ aP.smul) (by
    simp only [Category.assoc, hf, hy, id_tensorHom, ← whiskerLeft_comp_assoc, h.w])
  have sx : s ≫ x = (𝟙 G ⊗ₘ x) ≫ aX.smul := h.lift_fst _ _ _
  have si : s ≫ i = (𝟙 G ⊗ₘ i) ≫ aP.smul := h.lift_snd _ _ _
  refine ⟨⟨s, ?_, ?_⟩, sx, si⟩
  · apply h.hom_ext
    · letI := aX
      simp only [Category.assoc]
      change (η[G] ▷ Q) ≫ s ≫ x = (λ_ Q).hom ≫ x
      have unit : (η[G] ▷ _) ≫ aX.smul = (λ_ _).hom := aX.one_smul
      simp only [sx, id_tensorHom, ← whisker_exchange_assoc, unit, leftUnitor_naturality]
    · letI := aP
      simp only [Category.assoc]
      change (η[G] ▷ Q) ≫ s ≫ i = (λ_ Q).hom ≫ i
      have unit : (η[G] ▷ _) ≫ aP.smul = (λ_ _).hom := aP.one_smul
      simp only [si, id_tensorHom, ← whisker_exchange_assoc, unit, leftUnitor_naturality]
  · apply h.hom_ext
    · letI := aX
      simp only [Category.assoc]
      change (μ[G] ▷ Q) ≫ s ≫ x = (α_ G G Q).hom ≫ (G ◁ s) ≫ s ≫ x
      have assoc : (μ[G] ▷ _) ≫ aX.smul =
          (α_ G G _).hom ≫ (G ◁ aX.smul) ≫ aX.smul := aX.mul_smul
      have hcomp := sx
      simp only [id_tensorHom] at hcomp
      simp only [Category.assoc, sx, id_tensorHom]
      rw [← whiskerLeft_comp_assoc, hcomp, whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc, assoc, associator_naturality_right_assoc]
    · letI := aP
      simp only [Category.assoc]
      change (μ[G] ▷ Q) ≫ s ≫ i = (α_ G G Q).hom ≫ (G ◁ s) ≫ s ≫ i
      have assoc : (μ[G] ▷ _) ≫ aP.smul =
          (α_ G G _).hom ≫ (G ◁ aP.smul) ≫ aP.smul := aP.mul_smul
      have hcomp := si
      simp only [id_tensorHom] at hcomp
      simp only [Category.assoc, si, id_tensorHom]
      rw [← whiskerLeft_comp_assoc, hcomp, whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc, assoc, associator_naturality_right_assoc]

private structure Transport {C : Type*} [Category* C] {P T Q : C}
    (p : P ⟶ T) (i : Q ⟶ P) where
  move : ∀ {W : C} (a : W ⟶ Q) (b : W ⟶ P), (a ≫ i) ≫ p = b ≫ p → (W ⟶ Q)
  move_over : ∀ {W : C} (a : W ⟶ Q) (b : W ⟶ P) (h : (a ≫ i) ≫ p = b ≫ p),
    move a b h ≫ i = b
  comp_move : ∀ {V W : C} (u : V ⟶ W) (a : W ⟶ Q) (b : W ⟶ P)
    (h : (a ≫ i) ≫ p = b ≫ p),
    u ≫ move a b h = move (u ≫ a) (u ≫ b) (by simpa only [Category.assoc] using congrArg (u ≫ ·) h)
  move_self : ∀ {W : C} (a : W ⟶ Q), move a (a ≫ i) rfl = a
  move_move : ∀ {W : C} (a : W ⟶ Q) (b c : W ⟶ P)
    (hab : (a ≫ i) ≫ p = b ≫ p) (hbc : b ≫ p = c ≫ p),
    move (move a b hab) c (by rw [move_over, hbc]) = move a c (hab.trans hbc)

private theorem equivariant_points {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {G X Y W : C} [MonObj G] [ModObj G X] [ModObj G Y]
    {f : X ⟶ Y} (hf : γ[G,X] ≫ f = (𝟙 G ⊗ₘ f) ≫ γ[G,Y])
    (g : W ⟶ G) (a : W ⟶ X) : (g • a) ≫ f = g • (a ≫ f) := by
  simp only [Hom.smul_def, Category.assoc, hf, id_tensorHom, lift_whiskerLeft_assoc]

private theorem actionTransport {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {G P Q T : C} [MonObj G] [ModObj G P] [ModObj G Q]
    {p : P ⟶ T} {i : Q ⟶ P}
    (hp : IsPullback γ[G,P] (snd G P) p p)
    (hi : γ[G,Q] ≫ i = (𝟙 G ⊗ₘ i) ≫ γ[G,P]) :
    ∃ d : Transport p i, ∀ {W : C} (g : W ⟶ G) (a : W ⟶ Q),
      ∃ h, d.move a ((g • a) ≫ i) h = g • a := by
  let scalar {W : C} (a b : W ⟶ P) (h : a ≫ p = b ≫ p) : W ⟶ G :=
    hp.lift b a h.symm ≫ fst G P
  have hscalar {W : C} (a b : W ⟶ P) (h : a ≫ p = b ≫ p) : scalar a b h • a = b := by
    change lift (hp.lift b a h.symm ≫ fst G P) a ≫ γ[G,P] = b
    calc
      _ = hp.lift b a h.symm ≫ γ[G,P] := congrArg (· ≫ γ[G,P]) (by
        calc
          _ = lift (hp.lift b a h.symm ≫ fst G P) (hp.lift b a h.symm ≫ snd G P) :=
            congrArg (lift _) (hp.lift_snd b a h.symm).symm
          _ = _ := lift_comp_fst_snd _)
      _ = b := hp.lift_fst _ _ _
  have uniq {W : C} (a b : W ⟶ P) (h : a ≫ p = b ≫ p) (g : W ⟶ G)
      (hg : g • a = b) : g = scalar a b h := by
    have he : lift g a = hp.lift b a h.symm := by
      apply hp.hom_ext
      · simpa only [← Hom.smul_def, hp.lift_fst] using hg
      · simp
    simpa only [lift_fst] using congrArg (· ≫ fst G P) he
  refine ⟨⟨fun a b h ↦ scalar (a ≫ i) b h • a, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro W a b h
    exact (equivariant_points hi _ _).trans (hscalar _ _ h)
  · intro V W u a b h
    rw [ModObj.comp_smul]
    apply congrArg (· • (u ≫ a))
    have hh : ((u ≫ a) ≫ i) ≫ p = (u ≫ b) ≫ p := by
      simpa only [Category.assoc] using congrArg (u ≫ ·) h
    apply uniq _ _ hh
    rw [Category.assoc u a i, ← ModObj.comp_smul, hscalar _ _ h]
  · intro W a
    rw [← uniq (a ≫ i) (a ≫ i) rfl 1 (one_smul _ _), one_smul]
  · intro W a b c hab hbc
    have h : (scalar (a ≫ i) b hab • a) ≫ i = b :=
      (equivariant_points hi _ _).trans (hscalar _ _ hab)
    have h' : ((scalar (a ≫ i) b hab • a) ≫ i) ≫ p = c ≫ p :=
      (congrArg (· ≫ p) h).trans hbc
    let k := scalar ((scalar (a ≫ i) b hab • a) ≫ i) c h' 
    change k • (scalar (a ≫ i) b hab • a) = _
    rw [← mul_smul]
    apply congrArg (· • a)
    apply uniq _ _ (hab.trans hbc)
    rw [mul_smul, hscalar _ _ hab]
    have hk := hscalar ((scalar (a ≫ i) b hab • a) ≫ i) c h' 
    change k • _ = c at hk
    simpa only [h] using hk
  · intro W g a
    have hmap := equivariant_points hi g a
    have h : (a ≫ i) ≫ p = ((g • a) ≫ i) ≫ p := by
      rw [hmap]
      simpa only [Hom.smul_def, ← Category.assoc, lift_snd] using
        congrArg (lift g (a ≫ i) ≫ ·) hp.w.symm
    refine ⟨h, ?_⟩
    change scalar _ _ h • a = _
    rw [← uniq _ _ h g hmap.symm]

private theorem Transport.move_congr {C : Type*} [Category* C] {P T Q W : C}
    {p : P ⟶ T} {i : Q ⟶ P} (d : Transport p i)
    {a a' : W ⟶ Q} {b b' : W ⟶ P}
    {h : (a ≫ i) ≫ p = b ≫ p} {h' : (a' ≫ i) ≫ p = b' ≫ p}
    (ha : a = a') (hb : b = b') : d.move a b h = d.move a' b' h' := by
  subst a'
  subst b'
  rfl

private def overPoint {C : Type*} [Category* C] {S : C} {W : C} (Q : Over S)
    (a : W ⟶ Q.left) : Over.mk (a ≫ Q.hom) ⟶ Q := Over.homMk a

private def overTarget {C : Type*} [Category* C] {S : C}
    {P T Q : Over S} {p : P ⟶ T} {i : Q ⟶ P} {W : C}
    (a : W ⟶ Q.left) (b : W ⟶ P.left)
    (h : (a ≫ i.left) ≫ p.left = b ≫ p.left) : Over.mk (a ≫ Q.hom) ⟶ P :=
  Over.homMk b (by
    simpa only [Over.mk_hom, Category.assoc, Over.w] using
      congrArg (· ≫ T.hom) h.symm)

private noncomputable def Transport.moveLeft {C : Type*} [Category* C]
    {S : C} {P T Q : Over S} {p : P ⟶ T} {i : Q ⟶ P} (d : Transport p i)
    {W : C} (a : W ⟶ Q.left) (b : W ⟶ P.left)
    (h : (a ≫ i.left) ≫ p.left = b ≫ p.left) : W ⟶ Q.left :=
  (d.move (overPoint Q a) (overTarget a b h) (Over.OverMorphism.ext h)).left

private theorem Transport.moveLeft_eq {C : Type*} [Category* C]
    {S : C} {P T Q : Over S} {p : P ⟶ T} {i : Q ⟶ P} (d : Transport p i)
    {W : Over S} (a : W ⟶ Q) (b : W ⟶ P) (h : (a ≫ i) ≫ p = b ≫ p) :
    d.moveLeft a.left b.left (congrArg CommaMorphism.left h) = (d.move a b h).left := by
  let u : Over.mk (a.left ≫ Q.hom) ⟶ W := Over.homMk (𝟙 _) (by simpa using (Over.w a).symm)
  have ha : u ≫ a = overPoint Q a.left := Over.OverMorphism.ext (Category.id_comp _)
  have hb : u ≫ b = overTarget a.left b.left (congrArg CommaMorphism.left h) :=
    Over.OverMorphism.ext (Category.id_comp _)
  have hb' : (a.left ≫ i.left) ≫ p.left = b.left ≫ p.left :=
    congrArg (fun x : W ⟶ T ↦ x.left) h
  have he₁ := d.comp_move u a b h
  have he₂ : d.move (u ≫ a) (u ≫ b)
      (by simpa only [Category.assoc] using congrArg (u ≫ ·) h) =
      d.move (overPoint Q a.left) (overTarget a.left b.left hb')
        (Over.OverMorphism.ext hb') :=
    d.move_congr ha hb
  have he := he₁.trans he₂
  exact (congrArg CommaMorphism.left he).symm.trans (Category.id_comp _)

private noncomputable def Transport.forgetOver {C : Type*} [Category* C]
    {S : C} {P T Q : Over S} {p : P ⟶ T} {i : Q ⟶ P} (d : Transport p i) :
    Transport p.left i.left := by
  refine ⟨d.moveLeft, ?_, ?_, ?_, ?_⟩
  · intro W a b h
    exact congrArg CommaMorphism.left
      (d.move_over (overPoint Q a) (overTarget a b h) (Over.OverMorphism.ext h))
  · intro V W u a b h
    let aa := overPoint Q a
    let bb := overTarget a b h
    let uu : Over.mk (u ≫ a ≫ Q.hom) ⟶ Over.mk (a ≫ Q.hom) := Over.homMk u
    have h' : (aa ≫ i) ≫ p = bb ≫ p := Over.OverMorphism.ext h
    have hh : ((uu ≫ aa) ≫ i) ≫ p = (uu ≫ bb) ≫ p := by
      simpa only [Category.assoc] using congrArg (uu ≫ ·) h'
    have he := d.comp_move uu aa bb h'
    exact (congrArg CommaMorphism.left he).trans (d.moveLeft_eq (uu ≫ aa) (uu ≫ bb) hh).symm
  · intro W a
    let aa := overPoint Q a
    exact (d.moveLeft_eq aa (aa ≫ i) rfl).trans (congrArg CommaMorphism.left (d.move_self aa))
  · intro W a b c hab hbc
    let aa := overPoint Q a
    let bb := overTarget a b hab
    let cc := overTarget a c (hab.trans hbc)
    have hh : (aa ≫ i) ≫ p = bb ≫ p := Over.OverMorphism.ext hab
    have hh' : bb ≫ p = cc ≫ p := Over.OverMorphism.ext hbc
    let a' := d.move aa bb hh
    have ho : (a' ≫ i) ≫ p = cc ≫ p := (congrArg (· ≫ p) (d.move_over aa bb hh)).trans hh'
    exact (d.moveLeft_eq a' cc ho).trans
      ((congrArg CommaMorphism.left (d.move_move aa bb cc hh hh')).trans
        (d.moveLeft_eq aa cc (hh.trans hh')).symm)

private noncomputable def affineSlice (P : AffineScheme) :
    Over P ≌ (Under (AffineScheme.Γ.obj (op P)))ᵒᵖ :=
  (Over.postEquiv P AffineScheme.equivCommRingCat).trans (Over.opEquivOpUnder _)

private theorem affinePullbackPreserves {P T : AffineScheme} (p : P ⟶ T)
    (hp : Flat p.hom) : PreservesFiniteColimits (Over.pullback p) := by
  let eP := affineSlice P
  let eT := affineSlice T
  let f := AffineScheme.Γ.map p.op
  letI : Flat p.hom := hp
  letI : PreservesFiniteLimits (Under.pushout f) :=
    CommRingCat.Under.preservesFiniteLimits_of_flat f (by
      exact p.hom.flat_appTop)
  letI : PreservesFiniteColimits (Under.pushout f).op := preservesFiniteColimits_op _
  let iso : eP.functor ⋙ (Under.map f).op ≅ Over.map p ⋙ eT.functor :=
    NatIso.ofComponents (fun A ↦
      ((Under.isoMk
        (f := ((Over.map p ⋙ eT.functor).obj A).unop)
        (g := ((eP.functor ⋙ (Under.map f).op).obj A).unop)
        (Iso.refl _) (by
        change (AffineScheme.Γ.map (A.hom ≫ p).op) ≫ 𝟙 _ =
          f ≫ AffineScheme.Γ.map A.hom.op
        rw [Category.comp_id, op_comp, Functor.map_comp])).op)) (by
          intro A B u
          apply Quiver.Hom.unop_inj
          apply Under.UnderMorphism.ext
          change 𝟙 _ ≫ AffineScheme.Γ.map u.left.op =
            AffineScheme.Γ.map u.left.op ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id])
  let adj₁ := (Over.mapPullbackAdj p).comp eT.toAdjunction
  let adj₂ := eP.toAdjunction.comp (Under.mapPushoutAdj f).op
  let iso₂ := (conjugateIsoEquiv adj₁ adj₂) iso
  haveI : PreservesFiniteColimits (eT.inverse ⋙ Over.pullback p) :=
    preservesFiniteColimits_of_natIso iso₂.symm
  haveI : PreservesFiniteColimits (eT.functor ⋙ (eT.inverse ⋙ Over.pullback p)) := inferInstance
  exact preservesFiniteColimits_of_natIso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eT.unitIso.symm _ ≪≫ Functor.leftUnitor _)

private theorem Transport.descendOfPreserves {C : Type*} [Category* C] [HasPullbacks C]
    {P T Q : C} {p : P ⟶ T} {i : Q ⟶ P} (d : Transport p i)
    [HasCoequalizers (Over T)] [PreservesFiniteColimits (Over.pullback p)] :
    ∃ (Z : C) (q : Z ⟶ T) (j : Q ⟶ Z),
      IsPullback i j p q ∧
      ∀ {W : C} (a : W ⟶ Q) (b : W ⟶ P) (h : (a ≫ i) ≫ p = b ≫ p),
        d.move a b h ≫ j = a ≫ j := by
  let t : Q ⟶ T := i ≫ p
  let R := pullback t p
  let r : R ⟶ Q := pullback.fst t p
  let s : R ⟶ P := pullback.snd t p
  have w : (r ≫ i) ≫ p = s ≫ p := by
    rw [Category.assoc]
    exact pullback.condition
  let m : R ⟶ Q := d.move r s w
  have hm : m ≫ i = s := d.move_over _ _ _
  let A := Over.mk (s ≫ p)
  let B := Over.mk t
  let f : A ⟶ B := Over.homMk m (by
    change m ≫ (i ≫ p) = s ≫ p
    rw [← Category.assoc, hm])
  let g : A ⟶ B := Over.homMk r (by
    change r ≫ (i ≫ p) = s ≫ p
    rwa [← Category.assoc])
  let F := Over.pullback p
  let π : F.obj B ⟶ Over.mk i := Over.homMk m hm
  let σ : Over.mk i ⟶ F.obj B := Over.homMk
    (pullback.lift (𝟙 Q) i (by change (𝟙 Q) ≫ (i ≫ p) = _; simp)) (by
      exact pullback.lift_snd _ _ _)
  let ρ : F.obj B ⟶ F.obj A := Over.homMk
    (pullback.lift (𝟙 R) s (by change (𝟙 R) ≫ (s ≫ p) = _; simp)) (by
      exact pullback.lift_snd _ _ _)
  have move_lift {W : C} (a : W ⟶ Q) (b : W ⟶ P) (h : a ≫ t = b ≫ p) :
      pullback.lift a b h ≫ m = d.move a b (by simpa only [t, Category.assoc] using h) := by
    simpa only [r, s, pullback.lift_fst, pullback.lift_snd] using
      d.comp_move (pullback.lift a b h) r s w
  let split : IsSplitCoequalizer (F.map f) (F.map g) π := {
    rightSection := σ
    leftSection := ρ
    condition := by
      apply Over.OverMorphism.ext
      let v := pullback.fst (s ≫ p) p
      let b := pullback.snd (s ≫ p) p
      change pullback.lift (v ≫ m) b _ ≫ m = pullback.lift (v ≫ r) b _ ≫ m
      have h₁ : ((v ≫ r) ≫ i) ≫ p = (v ≫ s) ≫ p := by
        simpa only [Category.assoc] using congrArg (v ≫ ·) w
      have h₂ : (v ≫ s) ≫ p = b ≫ p := by
        rw [Category.assoc]
        exact pullback.condition
      have h₃ : v ≫ m = d.move (v ≫ r) (v ≫ s) h₁ := d.comp_move v r s w
      simp only [move_lift, h₃, d.move_move _ _ _ h₁ h₂]
      exact (move_lift _ _ (by simpa only [t, Category.assoc] using h₁.trans h₂)).symm
    rightSection_π := by
      apply Over.OverMorphism.ext
      change pullback.lift (𝟙 Q) i _ ≫ m = 𝟙 Q
      simpa only [Category.id_comp, move_lift, d.move_self] using d.move_self (𝟙 Q)
    leftSection_bottom := by
      apply Over.OverMorphism.ext
      let g₀ : pullback (s ≫ p) p ⟶ R := (F.map g).left
      let ρ₀ : R ⟶ pullback (s ≫ p) p := ρ.left
      change ρ₀ ≫ g₀ = 𝟙 R
      have h₁ : g₀ ≫ r = pullback.fst (s ≫ p) p ≫ r := pullback.lift_fst _ _ _
      have h₂ : g₀ ≫ s = pullback.snd (s ≫ p) p := pullback.lift_snd _ _ _
      have h₃ : ρ₀ ≫ pullback.fst (s ≫ p) p = 𝟙 R := pullback.lift_fst _ _ _
      have h₄ : ρ₀ ≫ pullback.snd (s ≫ p) p = s := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · change (ρ₀ ≫ g₀) ≫ r = (𝟙 R) ≫ r
        rw [Category.assoc, h₁, ← Category.assoc, h₃]
      · change (ρ₀ ≫ g₀) ≫ s = (𝟙 R) ≫ s
        rw [Category.assoc, h₂, h₄, Category.id_comp]
    leftSection_top := by
      apply Over.OverMorphism.ext
      let f₀ : pullback (s ≫ p) p ⟶ R := (F.map f).left
      let ρ₀ : R ⟶ pullback (s ≫ p) p := ρ.left
      let σ₀ : Q ⟶ R := σ.left
      change ρ₀ ≫ f₀ = m ≫ σ₀
      have h₁ : f₀ ≫ r = pullback.fst (s ≫ p) p ≫ m := pullback.lift_fst _ _ _
      have h₂ : f₀ ≫ s = pullback.snd (s ≫ p) p := pullback.lift_snd _ _ _
      have h₃ : ρ₀ ≫ pullback.fst (s ≫ p) p = 𝟙 R := pullback.lift_fst _ _ _
      have h₄ : ρ₀ ≫ pullback.snd (s ≫ p) p = s := pullback.lift_snd _ _ _
      have h₅ : σ₀ ≫ r = 𝟙 Q := pullback.lift_fst _ _ _
      have h₆ : σ₀ ≫ s = i := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · change (ρ₀ ≫ f₀) ≫ r = (m ≫ σ₀) ≫ r
        rw [Category.assoc, Category.assoc, h₁, h₅, ← Category.assoc, h₃, Category.id_comp,
          Category.comp_id]
      · change (ρ₀ ≫ f₀) ≫ s = (m ≫ σ₀) ≫ s
        rw [Category.assoc, Category.assoc, h₂, h₄, h₆, hm] }
  let D := coequalizer f g
  let j : B ⟶ D := coequalizer.π f g
  let hc := isColimitCoforkMapOfIsColimit F _ (coequalizerIsCoequalizer f g)
  let e := split.isCoequalizer.coconePointUniqueUpToIso hc
  have he : π ≫ e.hom = F.map j := by
    exact split.isCoequalizer.comp_coconePointUniqueUpToIso_hom hc WalkingParallelPair.one
  let e₀ : Q ⟶ pullback D.hom p := e.hom.left
  let j₀ : Q ⟶ D.left := j.left
  let σ₀ : Q ⟶ R := σ.left
  have hleft : e₀ ≫ pullback.fst D.hom p = j₀ := by
    have h : m ≫ e₀ = pullback.lift (r ≫ j₀) s (by
        rw [Category.assoc]
        exact congrArg (r ≫ ·) (Over.w j) |>.trans (show r ≫ t = s ≫ p by simpa only [Category.assoc] using w)) :=
      congrArg CommaMorphism.left he
    have hs : σ₀ ≫ m = 𝟙 Q := congrArg CommaMorphism.left split.rightSection_π
    have hr : σ₀ ≫ r = 𝟙 Q := pullback.lift_fst _ _ _
    calc
      _ = (σ₀ ≫ m) ≫ e₀ ≫ pullback.fst D.hom p := by rw [hs, Category.id_comp]
      _ = σ₀ ≫ (m ≫ e₀) ≫ pullback.fst D.hom p := by simp only [Category.assoc]
      _ = _ := by rw [h, pullback.lift_fst, ← Category.assoc, hr, Category.id_comp]
  have hright : e.hom.left ≫ pullback.snd D.hom p = i := Over.w e.hom
  refine ⟨D.left, D.hom, j.left, ?_, ?_⟩
  · let e' := (Over.forget P).mapIso e
    exact (IsPullback.of_iso_pullback ⟨Over.w j⟩ e' hleft hright).flip
  · intro W a b h
    have hj : m ≫ j.left = r ≫ j.left :=
      congrArg CommaMorphism.left (coequalizer.condition f g)
    have hh : a ≫ t = b ≫ p := by simpa only [t, Category.assoc] using h
    rw [← move_lift a b hh, Category.assoc, hj, pullback.lift_fst_assoc]

private def Transport.toAffine {P T Q : AffineScheme}
    {p : P ⟶ T} {i : Q ⟶ P} (d : Transport p.hom i.hom) : Transport p i := by
  refine ⟨fun a b h ↦ InducedCategory.homMk (d.move a.hom b.hom
    (congrArg InducedCategory.Hom.hom h)), ?_, ?_, ?_, ?_⟩
  · intro W a b h
    apply InducedCategory.Hom.ext
    exact d.move_over _ _ _
  · intro V W u a b h
    apply InducedCategory.Hom.ext
    exact d.comp_move _ _ _ _
  · intro W a
    apply InducedCategory.Hom.ext
    exact d.move_self _
  · intro W a b c hab hbc
    apply InducedCategory.Hom.ext
    exact d.move_move _ _ _ (congrArg InducedCategory.Hom.hom hab)
      (congrArg InducedCategory.Hom.hom hbc)

private theorem affineFiniteDescent {P T Q Z : AffineScheme} {p : P ⟶ T} {i : Q ⟶ P}
    {q : Z ⟶ T} {j : Q ⟶ Z} (h : IsPullback i j p q)
    (hp : Flat p.hom) (hs : Surjective p.hom) (hi : IsFinite i.hom) :
    IsFinite q.hom := by
  have h' : IsPushout q.hom.appTop p.hom.appTop j.hom.appTop i.hom.appTop :=
    (h.map AffineScheme.Γ.rightOp).unop
  let R := Γ(T.obj, ⊤)
  let A := Γ(Z.obj, ⊤)
  let B := Γ(P.obj, ⊤)
  let D := Γ(Q.obj, ⊤)
  let f : R ⟶ A := q.hom.appTop
  let g : R ⟶ B := p.hom.appTop
  let a : A ⟶ D := j.hom.appTop
  let b : B ⟶ D := i.hom.appTop
  have hp' : IsPushout f g a b := h'
  algebraize [f.hom, g.hom, a.hom, b.hom, a.hom.comp f.hom]
  have hfg : a.hom.comp f.hom = b.hom.comp g.hom := congrArg CommRingCat.Hom.hom hp'.w
  have : IsScalarTower R A D := .of_algebraMap_eq' rfl
  have : IsScalarTower R B D := .of_algebraMap_eq' hfg
  have : Algebra.IsPushout R A B D := CommRingCat.isPushout_iff_isPushout.mp hp'
  haveI := hi
  have hf : f.hom.Finite := RingHom.Finite.codescendsAlong_faithfullyFlat
    ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine p.hom).1 ⟨hp, hs⟩)
    (i.hom.finite_appTop)
  let F : MorphismProperty Scheme := @IsFinite
  have hs₁ : IsFinite (Spec.map q.hom.appTop) := (IsFinite.SpecMap_iff q.hom.appTop).mpr hf
  exact (F.arrow_mk_iso_iff (arrowIsoSpecΓOfIsAffine q.hom)).mpr hs₁

private theorem Transport.descendAffine {P T Q : Scheme} [IsAffine P] [IsAffine T]
    {p : P ⟶ T} {i : Q ⟶ P} (d : Transport p i)
    (hp : Flat p) (hs : Surjective p) (hi : IsFinite i) :
    ∃ (Z : Scheme) (q : Z ⟶ T) (j : Q ⟶ Z), IsFinite q ∧ IsPullback i j p q ∧
      ∀ {W : Scheme} (a : W ⟶ Q) (b : W ⟶ P) (h : (a ≫ i) ≫ p = b ≫ p),
        d.move a b h ≫ j = a ≫ j := by
  letI := hi
  letI : IsAffine Q := isAffine_of_isAffineHom i
  let pa := AffineScheme.ofHom p
  let ia := AffineScheme.ofHom i
  letI : PreservesFiniteColimits (Over.pullback pa) := affinePullbackPreserves pa hp
  obtain ⟨Z, q, j, hpb, hj⟩ := (d.toAffine (p := pa) (i := ia)).descendOfPreserves
  refine ⟨Z.obj, q.hom, j.hom, affineFiniteDescent hpb hp hs hi,
    hpb.map AffineScheme.forgetToScheme, ?_⟩
  intro W a b h
  let R := pullback (i ≫ p) p
  let r : R ⟶ Q := pullback.fst (i ≫ p) p
  let s : R ⟶ P := pullback.snd (i ≫ p) p
  have hw : (r ≫ i) ≫ p = s ≫ p := by rw [Category.assoc]; exact pullback.condition
  letI : IsAffine R := inferInstanceAs (IsAffine (pullback (i ≫ p) p))
  have hr : d.move r s hw ≫ j.hom = r ≫ j.hom := by
    exact congrArg InducedCategory.Hom.hom (hj (AffineScheme.ofHom r) (AffineScheme.ofHom s)
      (InducedCategory.Hom.ext hw))
  let v : W ⟶ R := pullback.lift a b (by simpa only [Category.assoc] using h)
  have ha : v ≫ r = a := pullback.lift_fst _ _ _
  have hb : v ≫ s = b := pullback.lift_snd _ _ _
  have he := (d.comp_move v r s hw).trans (d.move_congr (h' := h) ha hb)
  calc
    _ = (v ≫ d.move r s hw) ≫ j.hom := congrArg (· ≫ j.hom) he.symm
    _ = v ≫ (d.move r s hw ≫ j.hom) := Category.assoc _ _ _
    _ = v ≫ (r ≫ j.hom) := congrArg (v ≫ ·) hr
    _ = a ≫ j.hom := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j.hom) ha)

private noncomputable def Transport.restrict {C : Type*} [Category* C] [HasPullbacks C]
    {P T Q P' T' : C} {p : P ⟶ T} {i : Q ⟶ P} (d : Transport p i)
    {k : P' ⟶ P} {l : T' ⟶ T} {p' : P' ⟶ T'} (w : k ≫ p = p' ≫ l) :
    Transport p' (pullback.snd i k) := by
  let r := pullback.fst i k
  let s := pullback.snd i k
  have hr {W : C} (a : W ⟶ pullback i k) : (a ≫ r) ≫ i = (a ≫ s) ≫ k := by
    simp only [Category.assoc, r, s, pullback.condition]
  let liftEq {W : C} (a : W ⟶ pullback i k) (b : W ⟶ P')
      (h : (a ≫ s) ≫ p' = b ≫ p') : ((a ≫ r) ≫ i) ≫ p = (b ≫ k) ≫ p := by
    rw [hr, Category.assoc _ k, w, ← Category.assoc, h, Category.assoc, ← w, ← Category.assoc]
  let mv {W : C} (a : W ⟶ pullback i k) (b : W ⟶ P')
      (h : (a ≫ s) ≫ p' = b ≫ p') : W ⟶ pullback i k :=
    pullback.lift (d.move (a ≫ r) (b ≫ k) (liftEq a b h)) b (d.move_over _ _ _)
  have mv_r {W : C} (a : W ⟶ pullback i k) (b : W ⟶ P')
      (h : (a ≫ s) ≫ p' = b ≫ p') :
      mv a b h ≫ r = d.move (a ≫ r) (b ≫ k) (liftEq a b h) := pullback.lift_fst _ _ _
  have mv_s {W : C} (a : W ⟶ pullback i k) (b : W ⟶ P')
      (h : (a ≫ s) ≫ p' = b ≫ p') : mv a b h ≫ s = b := pullback.lift_snd _ _ _
  refine ⟨mv, mv_s, ?_, ?_, ?_⟩
  · intro V W u a b h
    have hh : ((u ≫ a) ≫ s) ≫ p' = (u ≫ b) ≫ p' := by
      simpa only [Category.assoc] using congrArg (u ≫ ·) h
    apply pullback.hom_ext
    · change (u ≫ mv a b h) ≫ r = mv (u ≫ a) (u ≫ b) hh ≫ r
      simp only [Category.assoc, mv_r, d.comp_move]
    · change (u ≫ mv a b h) ≫ s = mv (u ≫ a) (u ≫ b) hh ≫ s
      simp only [Category.assoc, mv_s]
  · intro W a
    apply pullback.hom_ext
    · change mv a (a ≫ s) rfl ≫ r = a ≫ r
      exact (mv_r a (a ≫ s) rfl).trans
        ((d.move_congr (h' := rfl) rfl (hr a).symm).trans (d.move_self _))
    · exact mv_s a (a ≫ s) rfl
  · intro W a b c hab hbc
    have hh : ((mv a b hab) ≫ s) ≫ p' = c ≫ p' :=
      (congrArg (· ≫ p') (mv_s a b hab)).trans hbc
    apply pullback.hom_ext
    · change mv (mv a b hab) c hh ≫ r = mv a c (hab.trans hbc) ≫ r
      have hbc' : (b ≫ k) ≫ p = (c ≫ k) ≫ p := by
        simpa only [Category.assoc, w] using congrArg (· ≫ l) hbc
      calc
        _ = d.move (mv a b hab ≫ r) (c ≫ k) (liftEq _ _ hh) := mv_r _ _ hh
        _ = d.move (d.move (a ≫ r) (b ≫ k) (liftEq a b hab)) (c ≫ k)
            ((congrArg (· ≫ p) (d.move_over _ _ _)).trans hbc') :=
          d.move_congr (mv_r a b hab) rfl
        _ = d.move (a ≫ r) (c ≫ k) ((liftEq a b hab).trans hbc') :=
          d.move_move _ _ _ (liftEq a b hab) hbc'
        _ = _ := (mv_r _ _ (hab.trans hbc)).symm
    · change mv (mv a b hab) c hh ≫ s = mv a c (hab.trans hbc) ≫ s
      simp only [mv_s]

private theorem Transport.restrict_fst {C : Type*} [Category* C] [HasPullbacks C]
    {P T Q P' T' : C} {p : P ⟶ T} {i : Q ⟶ P} (d : Transport p i)
    {k : P' ⟶ P} {l : T' ⟶ T} {p' : P' ⟶ T'} (w : k ≫ p = p' ≫ l)
    {W : C} (a : W ⟶ pullback i k) (b : W ⟶ P')
    (h : (a ≫ pullback.snd i k) ≫ p' = b ≫ p') :
    (d.restrict w).move a b h ≫ pullback.fst i k =
      d.move (a ≫ pullback.fst i k) (b ≫ k) (by
        simpa only [Category.assoc, pullback.condition_assoc, w] using congrArg (· ≫ l) h) :=
  pullback.lift_fst _ _ _

private structure Transport.Solution {P T Q : Scheme} {p : P ⟶ T} {i : Q ⟶ P}
    (d : Transport p i) where
  Z : Scheme
  q : Z ⟶ T
  j : Q ⟶ Z
  finite : IsFinite q
  square : IsPullback i j p q
  invariant : ∀ {W : Scheme} (a : W ⟶ Q) (b : W ⟶ P) (h : (a ≫ i) ≫ p = b ≫ p),
    d.move a b h ≫ j = a ≫ j

private theorem Transport.refineSolution {P T Q P' : Scheme} {p : P ⟶ T} {i : Q ⟶ P}
    (d : Transport p i) (k : P' ⟶ P) [Flat (k ≫ p)] [LocallyOfFinitePresentation (k ≫ p)]
    [Surjective (k ≫ p)]
    (D : (d.restrict (p' := k ≫ p) (l := 𝟙 T) (Category.comp_id _).symm).Solution) :
    Nonempty d.Solution := by
  let p' := k ≫ p
  let i' := pullback.snd i k
  let x' := pullback.fst i k
  let d' := d.restrict (p' := p') (l := 𝟙 T) (Category.comp_id _).symm
  let q : D.Z ⟶ T := D.q
  let j' : pullback i k ⟶ D.Z := D.j
  let wire {W : Scheme} (a : W ⟶ Q) (b : W ⟶ P')
      (h : (a ≫ i) ≫ p = b ≫ p') : W ⟶ pullback i k :=
    pullback.lift (d.move a (b ≫ k) (h.trans (Category.assoc _ _ _).symm)) b
      (d.move_over _ _ _)
  have wf {W : Scheme} (a : W ⟶ Q) (b : W ⟶ P') (h : (a ≫ i) ≫ p = b ≫ p') :
      wire a b h ≫ x' = d.move a (b ≫ k) (h.trans (Category.assoc _ _ _).symm) :=
    pullback.lift_fst _ _ _
  have ws {W : Scheme} (a : W ⟶ Q) (b : W ⟶ P') (h : (a ≫ i) ≫ p = b ≫ p') :
      wire a b h ≫ i' = b := pullback.lift_snd _ _ _
  have wire_congr {W : Scheme} {a a' : W ⟶ Q} {b b' : W ⟶ P'}
      {h : (a ≫ i) ≫ p = b ≫ p'} {h' : (a' ≫ i) ≫ p = b' ≫ p'}
      (ha : a = a') (hb : b = b') : wire a b h = wire a' b' h' := by
    subst a'
    subst b'
    rfl
  have wn {V W : Scheme} (u : V ⟶ W) (a : W ⟶ Q) (b : W ⟶ P')
      (h : (a ≫ i) ≫ p = b ≫ p') :
      u ≫ wire a b h = wire (u ≫ a) (u ≫ b) (by
        simpa only [Category.assoc] using congrArg (u ≫ ·) h) := by
    have hh : ((u ≫ a) ≫ i) ≫ p = (u ≫ b) ≫ p' := by
      simpa only [Category.assoc] using congrArg (u ≫ ·) h
    apply pullback.hom_ext
    · change (u ≫ wire a b h) ≫ x' = wire _ _ hh ≫ x'
      simp only [Category.assoc, wf, d.comp_move]
    · change (u ≫ wire a b h) ≫ i' = wire _ _ hh ≫ i'
      simp only [Category.assoc, ws]
  have wc {W : Scheme} (a : W ⟶ Q) (b : W ⟶ P) (c : W ⟶ P')
      (h₁ : (a ≫ i) ≫ p = b ≫ p) (h₂ : b ≫ p = c ≫ p') :
      wire (d.move a b h₁) c ((congrArg (· ≫ p) (d.move_over a b h₁)).trans h₂) =
        wire a c (h₁.trans h₂) := by
    let a' := d.move a b h₁
    have h' : (a' ≫ i) ≫ p = c ≫ p' := (congrArg (· ≫ p) (d.move_over a b h₁)).trans h₂
    apply pullback.hom_ext
    · change wire a' c h' ≫ x' = wire a c (h₁.trans h₂) ≫ x'
      exact (wf a' c h').trans
        ((d.move_move _ _ _ h₁ (h₂.trans (Category.assoc _ _ _).symm)).trans
          (wf a c (h₁.trans h₂)).symm)
    · exact (ws a' c h').trans (ws a c (h₁.trans h₂)).symm
  have wid {W : Scheme} (a : W ⟶ pullback i k)
      (h : ((a ≫ x') ≫ i) ≫ p = (a ≫ i') ≫ p') : wire (a ≫ x') (a ≫ i') h = a := by
    apply pullback.hom_ext
    · change wire (a ≫ x') (a ≫ i') h ≫ x' = a ≫ x'
      refine (wf (a ≫ x') (a ≫ i') h).trans ?_
      have w : (a ≫ i') ≫ k = (a ≫ x') ≫ i := by
        simp only [Category.assoc, x', i', pullback.condition]
      exact (d.move_congr (h' := rfl) rfl w).trans (d.move_self _)
    · exact ws (a ≫ x') (a ≫ i') h
  have wj {W : Scheme} (a : W ⟶ Q) (b c : W ⟶ P')
      (h₁ : (a ≫ i) ≫ p = b ≫ p') (h₂ : (a ≫ i) ≫ p = c ≫ p') :
      wire a b h₁ ≫ j' = wire a c h₂ ≫ j' := by
    have h : ((wire a b h₁) ≫ i') ≫ p' = c ≫ p' :=
      (congrArg (· ≫ p') (ws a b h₁)).trans (h₁.symm.trans h₂)
    have hm : d'.move (wire a b h₁) c h = wire a c h₂ := by
      apply pullback.hom_ext
      · change d'.move (wire a b h₁) c h ≫ x' = wire a c h₂ ≫ x'
        have hb : (b ≫ k) ≫ p = (c ≫ k) ≫ p := by
          simpa only [Category.assoc, p'] using h₁.symm.trans h₂
        calc
          _ = d.move (wire a b h₁ ≫ x') (c ≫ k) _ := d.restrict_fst _ _ _ _
          _ = d.move (d.move a (b ≫ k) (h₁.trans (Category.assoc _ _ _).symm)) (c ≫ k)
              ((congrArg (· ≫ p) (d.move_over _ _ _)).trans hb) :=
            d.move_congr (wf a b h₁) rfl
          _ = d.move a (c ≫ k) ((h₁.trans (Category.assoc _ _ _).symm).trans hb) :=
            d.move_move _ _ _ _ hb
          _ = _ := (wf _ _ h₂).symm
      · exact (d'.move_over _ _ _).trans (ws a c h₂).symm
    exact (D.invariant (wire a b h₁) c h).symm.trans (congrArg (· ≫ j') hm)
  let E := pullback (i ≫ p) p'
  let e : E ⟶ Q := pullback.fst (i ≫ p) p'
  let b : E ⟶ P' := pullback.snd (i ≫ p) p'
  have he : (e ≫ i) ≫ p = b ≫ p' := by rw [Category.assoc]; exact pullback.condition
  haveI : IsRegularEpi e := inferInstanceAs (IsRegularEpi (pullback.fst (i ≫ p) p'))
  let m := wire e b he
  let u := pullback.fst e e
  let v := pullback.snd e e
  have wuv : u ≫ e = v ≫ e := pullback.condition
  have compat : u ≫ (m ≫ j') = v ≫ (m ≫ j') := by
    have hu : ((u ≫ e) ≫ i) ≫ p = (u ≫ b) ≫ p' := by
      simpa only [Category.assoc] using congrArg (u ≫ ·) he
    have hv' : ((v ≫ e) ≫ i) ≫ p = (v ≫ b) ≫ p' := by
      simpa only [Category.assoc] using congrArg (v ≫ ·) he
    have hv : ((u ≫ e) ≫ i) ≫ p = (v ≫ b) ≫ p' := by
      rw [wuv]
      exact hv'
    calc
      _ = wire (u ≫ e) (u ≫ b) hu ≫ j' :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j') (wn u e b he))
      _ = wire (u ≫ e) (v ≫ b) hv ≫ j' := wj (u ≫ e) (u ≫ b) (v ≫ b) hu hv
      _ = wire (v ≫ e) (v ≫ b) hv' ≫ j' :=
        congrArg (· ≫ j') (wire_congr (h := hv) (h' := hv') wuv rfl)
      _ = _ := (congrArg (· ≫ j') (wn v e b he).symm).trans (Category.assoc _ _ _)
  obtain ⟨j, hj⟩ := IsRegularEpi.exists_of_isKernelPair e (IsKernelPair.of_hasPullback e)
    (m ≫ j') compat
  have jpt {W : Scheme} (a : W ⟶ Q) (b₀ : W ⟶ P') (h : (a ≫ i) ≫ p = b₀ ≫ p') :
      a ≫ j = wire a b₀ h ≫ j' := by
    let z : W ⟶ E := pullback.lift a b₀ (by simpa only [Category.assoc] using h)
    have za : z ≫ e = a := pullback.lift_fst _ _ _
    have zb : z ≫ b = b₀ := pullback.lift_snd _ _ _
    have hz : ((z ≫ e) ≫ i) ≫ p = (z ≫ b) ≫ p' := by
      simpa only [Category.assoc] using congrArg (z ≫ ·) he
    calc
      _ = z ≫ e ≫ j := by rw [← Category.assoc, za]
      _ = z ≫ (m ≫ j') := congrArg (z ≫ ·) hj
      _ = (z ≫ m) ≫ j' := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ j') ((wn z e b he).trans (wire_congr (h := hz) (h' := h) za zb))
  have comm : i ≫ p = j ≫ q := by
    apply (cancel_epi e).1
    calc
      _ = b ≫ p' := (Category.assoc _ _ _).symm.trans he
      _ = (m ≫ i') ≫ p' := congrArg (· ≫ p') (ws e b he).symm
      _ = m ≫ j' ≫ q := (Category.assoc _ _ _).trans (congrArg (m ≫ ·) D.square.w)
      _ = (e ≫ j) ≫ q := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) hj.symm)
      _ = _ := Category.assoc _ _ _
  have jinvar {W : Scheme} (a : W ⟶ Q) (b₀ : W ⟶ P) (h : (a ≫ i) ≫ p = b₀ ≫ p) :
      d.move a b₀ h ≫ j = a ≫ j := by
    let U := pullback (b₀ ≫ p) p'
    let l : U ⟶ W := pullback.fst (b₀ ≫ p) p'
    let c : U ⟶ P' := pullback.snd (b₀ ≫ p) p'
    haveI : Epi l := inferInstanceAs (Epi (pullback.fst (b₀ ≫ p) p'))
    have hc : ((l ≫ b₀) ≫ p) = c ≫ p' := by rw [Category.assoc]; exact pullback.condition
    have hh : ((l ≫ a) ≫ i) ≫ p = (l ≫ b₀) ≫ p := by
      simpa only [Category.assoc] using congrArg (l ≫ ·) h
    apply (cancel_epi l).1
    let a' := d.move (l ≫ a) (l ≫ b₀) hh
    have h' : (a' ≫ i) ≫ p = c ≫ p' :=
      (congrArg (· ≫ p) (d.move_over _ _ hh)).trans hc
    calc
      _ = a' ≫ j := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ j) (d.comp_move l a b₀ h))
      _ = wire a' c h' ≫ j' := jpt a' c h'
      _ = wire (l ≫ a) c (hh.trans hc) ≫ j' := congrArg (· ≫ j') (wc _ _ _ hh hc)
      _ = (l ≫ a) ≫ j := (jpt (l ≫ a) c (hh.trans hc)).symm
      _ = _ := Category.assoc _ _ _
  refine ⟨⟨D.Z, q, j, D.finite, ?_, @jinvar⟩⟩
  have localLift {W : Scheme} (a : W ⟶ P) (z : W ⟶ D.Z) (h : a ≫ p = z ≫ q)
      (b₀ : W ⟶ P') (hb : b₀ ≫ p' = z ≫ q) :
      ∃! v₀ : W ⟶ Q, v₀ ≫ i = a ∧ v₀ ≫ j = z := by
    let c := D.square.lift b₀ z hb
    have ci : c ≫ i' = b₀ := D.square.lift_fst _ _ _
    have cj : c ≫ j' = z := D.square.lift_snd _ _ _
    have hc : ((c ≫ x') ≫ i) ≫ p = b₀ ≫ p' := by
      simp only [Category.assoc, x', pullback.condition_assoc]
      exact congrArg (· ≫ p') ci
    let v₀ := d.move (c ≫ x') a (hc.trans (hb.trans h.symm))
    have vi : v₀ ≫ i = a := d.move_over _ _ _
    have vj : v₀ ≫ j = z := by
      rw [jinvar, jpt (c ≫ x') b₀ hc]
      exact (congrArg (· ≫ j') (by
        simpa only [ci] using wid c (by simpa only [ci] using hc))).trans cj
    refine ⟨v₀, ⟨vi, vj⟩, ?_⟩
    intro v₁ hv
    have hvb : (v₁ ≫ i) ≫ p = b₀ ≫ p' := (congrArg (· ≫ p) hv.1).trans (h.trans hb.symm)
    have hwire : wire v₁ b₀ hvb = c := by
      apply D.square.hom_ext
      · exact (ws v₁ b₀ hvb).trans ci.symm
      · exact (jpt v₁ b₀ hvb).symm.trans (hv.2.trans cj.symm)
    have h₁ : (v₁ ≫ i) ≫ p = (b₀ ≫ k) ≫ p :=
      hvb.trans (Category.assoc _ _ _).symm
    have h₂ : (b₀ ≫ k) ≫ p = a ≫ p := (Category.assoc _ _ _).trans (hb.trans h.symm)
    have hu : ((d.move v₁ (b₀ ≫ k) h₁) ≫ i) ≫ p = a ≫ p :=
      (congrArg (· ≫ p) (d.move_over v₁ (b₀ ≫ k) h₁)).trans h₂
    have eq : c ≫ x' = d.move v₁ (b₀ ≫ k) h₁ :=
      (congrArg (· ≫ x') hwire).symm.trans (wf v₁ b₀ hvb)
    calc
      v₁ = d.move v₁ (v₁ ≫ i) rfl := (d.move_self v₁).symm
      _ = d.move v₁ a (h₁.trans h₂) := d.move_congr rfl hv.1
      _ = d.move (d.move v₁ (b₀ ≫ k) h₁) a hu := (d.move_move v₁ (b₀ ≫ k) a h₁ h₂).symm
      _ = v₀ := d.move_congr (h' := hc.trans (hb.trans h.symm)) eq.symm rfl
  have globalLift (s₀ : PullbackCone p q) :
      ∃! v : s₀.pt ⟶ Q, v ≫ i = s₀.fst ∧ v ≫ j = s₀.snd := by
    let U := pullback (s₀.snd ≫ q) p'
    let l : U ⟶ s₀.pt := pullback.fst (s₀.snd ≫ q) p'
    let c : U ⟶ P' := pullback.snd (s₀.snd ≫ q) p'
    haveI : IsRegularEpi l := inferInstanceAs (IsRegularEpi (pullback.fst (s₀.snd ≫ q) p'))
    have hc : c ≫ p' = (l ≫ s₀.snd) ≫ q := by
      rw [Category.assoc]
      exact pullback.condition.symm
    have hs : (l ≫ s₀.fst) ≫ p = (l ≫ s₀.snd) ≫ q := by
      simpa only [Category.assoc] using congrArg (l ≫ ·) s₀.condition
    obtain ⟨v₀, hv₀, hu⟩ := localLift _ _ hs c hc
    let l₁ := pullback.fst l l
    let l₂ := pullback.snd l l
    have hl : l₁ ≫ l = l₂ ≫ l := pullback.condition
    have hw : l₁ ≫ v₀ = l₂ ≫ v₀ := by
      have ha : ((l₁ ≫ l) ≫ s₀.fst) ≫ p = ((l₁ ≫ l) ≫ s₀.snd) ≫ q := by
        simpa only [Category.assoc] using congrArg ((l₁ ≫ l) ≫ ·) s₀.condition
      have hb : (l₁ ≫ c) ≫ p' = ((l₁ ≫ l) ≫ s₀.snd) ≫ q := by
        simpa only [Category.assoc] using congrArg (l₁ ≫ ·) hc
      obtain ⟨_, _, hu'⟩ := localLift _ _ ha (l₁ ≫ c) hb
      have h₁ := hu' (l₁ ≫ v₀) (by constructor <;> simp only [Category.assoc, hv₀.1, hv₀.2])
      have h₂ := hu' (l₂ ≫ v₀) (by
        constructor
        · exact (Category.assoc _ _ _).trans ((congrArg (l₂ ≫ ·) hv₀.1).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s₀.fst) hl.symm)))
        · exact (Category.assoc _ _ _).trans ((congrArg (l₂ ≫ ·) hv₀.2).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s₀.snd) hl.symm))))
      exact h₁.trans h₂.symm
    obtain ⟨v₁, hv₁⟩ := IsRegularEpi.exists_of_isKernelPair l (IsKernelPair.of_hasPullback l) v₀ hw
    refine ⟨v₁, ⟨?_, ?_⟩, ?_⟩
    · apply (cancel_epi l).1
      rw [← Category.assoc, hv₁]
      exact hv₀.1
    · apply (cancel_epi l).1
      rw [← Category.assoc, hv₁]
      exact hv₀.2
    · intro v₂ hv₂
      apply (cancel_epi l).1
      rw [hv₁]
      exact hu _ (by constructor <;> simp only [Category.assoc, hv₂.1, hv₂.2])
  choose lift hl using globalLift
  exact IsPullback.of_isLimit' ⟨comm⟩
    (PullbackCone.IsLimit.mk _ lift (fun s ↦ (hl s).1.1) (fun s ↦ (hl s).1.2)
      (fun s m hm₁ hm₂ ↦ (hl s).2 m ⟨hm₁, hm₂⟩))

private theorem affineRefinement {P T : Scheme} [IsAffine T] (p : P ⟶ T)
    [Flat p] [LocallyOfFinitePresentation p] [Surjective p] :
    ∃ (P' : Scheme) (k : P' ⟶ P), IsAffine P' ∧ Flat (k ≫ p) ∧
      LocallyOfFinitePresentation (k ≫ p) ∧ Surjective (k ≫ p) := by
  classical
  let U := P.affineCover
  let a (i : U.I₀) : U.X i ⟶ T := U.f i ≫ p
  have ao (i : U.I₀) : IsOpen (Set.range (a i)) := by
    haveI : IsOpenImmersion (U.f i) := inferInstance
    haveI : Flat (a i) := inferInstanceAs (Flat (U.f i ≫ p))
    haveI : LocallyOfFinitePresentation (a i) :=
      inferInstanceAs (LocallyOfFinitePresentation (U.f i ≫ p))
    exact (a i).isOpenMap.isOpen_range
  have ac : (Set.univ : Set T) ⊆ ⋃ i, Set.range (a i) := by
    intro y _
    obtain ⟨x, rfl⟩ := p.surjective y
    obtain ⟨i, z, rfl⟩ := U.exists_eq x
    exact Set.mem_iUnion.2 ⟨i, z, Scheme.Hom.comp_apply _ _ _⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ Set.range (a i)) ao ac
  let X (i : s) : Scheme := U.X i.1
  let k : (∐ X) ⟶ P := Sigma.desc (fun i ↦ U.f i.1)
  haveI : ∀ i, IsAffine (X i) := fun i ↦ inferInstanceAs (IsAffine (P.affineCover.X i.1))
  have hcomp (i : s) : Sigma.ι X i ≫ (k ≫ p) = a i.1 := by
    rw [← Category.assoc, show Sigma.ι X i ≫ k = U.f i.1 from Sigma.ι_desc _ _]
  have hk : k ≫ p = Sigma.desc (fun i : s ↦ a i.1) :=
    Sigma.hom_ext _ _ (fun i ↦ (hcomp i).trans
      (Sigma.ι_desc (fun i : s ↦ a i.1) i).symm)
  have fa (i : s) : Flat (a i.1) := inferInstanceAs (Flat (P.affineCover.f i.1 ≫ p))
  have la (i : s) : LocallyOfFinitePresentation (a i.1) :=
    inferInstanceAs (LocallyOfFinitePresentation (P.affineCover.f i.1 ≫ p))
  refine ⟨∐ X, k, inferInstance, ?_, ?_, ⟨fun y ↦ ?_⟩⟩
  · rw [hk]
    letI : ∀ i : s, Flat (a i.1) := fa
    exact inferInstanceAs (Flat (Sigma.desc (fun i : s ↦ a i.1)))
  · rw [hk]
    let L : MorphismProperty Scheme := @LocallyOfFinitePresentation
    haveI : HasRingHomProperty L RingHom.FinitePresentation := inferInstance
    exact IsZariskiLocalAtSource.sigmaDesc (P := L) la
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hs (Set.mem_univ y))
    obtain ⟨his, z, hz⟩ := Set.mem_iUnion.1 hi
    refine ⟨Sigma.ι X ⟨i, his⟩ z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hcomp]
    exact hz

private theorem Transport.descendAffineBase {P T Q : Scheme} [IsAffine T] {p : P ⟶ T} {i : Q ⟶ P}
    (d : Transport p i) (hp : Flat p) (hl : LocallyOfFinitePresentation p)
    (hs : Surjective p) (hi : IsFinite i) : Nonempty d.Solution := by
  letI := hp
  letI := hl
  letI := hs
  obtain ⟨P', k, ha, hf, hlf, hsf⟩ := affineRefinement p
  letI := ha
  letI := hf
  letI := hlf
  letI := hsf
  let d' := d.restrict (p' := k ≫ p) (l := 𝟙 T) (Category.comp_id _).symm
  letI := hi
  have fi : IsFinite (pullback.snd i k) := inferInstance
  obtain ⟨Z, q, j, hq, hpb, hj⟩ := d'.descendAffine hf hsf fi
  exact d.refineSolution k ⟨Z, q, j, hq, hpb, hj⟩

private theorem Transport.Solution.epi {P T Q : Scheme} {p : P ⟶ T} {i : Q ⟶ P}
    {d : Transport p i} (D : d.Solution) [Flat p] [LocallyOfFinitePresentation p]
    [Surjective p] : IsRegularEpi D.j := by
  haveI : Flat D.j := MorphismProperty.of_isPullback D.square inferInstance
  haveI : LocallyOfFinitePresentation D.j := MorphismProperty.of_isPullback D.square inferInstance
  haveI : Surjective D.j := MorphismProperty.of_isPullback D.square inferInstance
  infer_instance

private theorem Transport.Solution.desc {P T Q : Scheme} {p : P ⟶ T} {i : Q ⟶ P}
    {d : Transport p i} (D : d.Solution) [Flat p] [LocallyOfFinitePresentation p]
    [Surjective p] {Z : Scheme} (g : Q ⟶ Z)
    (hg : ∀ {W : Scheme} (a : W ⟶ Q) (b : W ⟶ P) (h : (a ≫ i) ≫ p = b ≫ p),
      d.move a b h ≫ g = a ≫ g) :
    ∃ (k : D.Z ⟶ Z), D.j ≫ k = g := by
  letI := D.epi
  let R := pullback (i ≫ p) p
  let r : R ⟶ Q := pullback.fst (i ≫ p) p
  let s : R ⟶ P := pullback.snd (i ≫ p) p
  have w : (r ≫ i) ≫ p = s ≫ p := by rw [Category.assoc]; exact pullback.condition
  let m : R ⟶ Q := d.move r s w
  have ms : m ≫ i = s := d.move_over r s w
  have mr : m ≫ D.j = r ≫ D.j := D.invariant r s w
  have ker : IsKernelPair D.j r m := by
    let lift (c : PullbackCone D.j D.j) : c.pt ⟶ R :=
      pullback.lift c.fst (c.snd ≫ i) (by
        rw [Category.assoc, D.square.w, ← Category.assoc, c.condition,
          Category.assoc, ← D.square.w])
    have lift_r (c : PullbackCone D.j D.j) : lift c ≫ r = c.fst :=
      pullback.lift_fst _ _ _
    have lift_m (c : PullbackCone D.j D.j) : lift c ≫ m = c.snd := by
      apply D.square.hom_ext
      · rw [Category.assoc, ms]
        exact pullback.lift_snd _ _ _
      · rw [Category.assoc, mr, ← Category.assoc, lift_r]
        exact c.condition
    refine IsPullback.of_isLimit' ⟨mr.symm⟩
      (PullbackCone.IsLimit.mk _ lift lift_r lift_m ?_)
    intro c u h₁ h₂
    apply pullback.hom_ext
    · exact h₁.trans (lift_r c).symm
    · change u ≫ s = _
      rw [← ms, ← Category.assoc, h₂]
      exact (pullback.lift_snd _ _ _).symm
  exact IsRegularEpi.exists_of_isKernelPair D.j ker g (hg r s w).symm

private noncomputable def Transport.Solution.iso {P T Q : Scheme} {p : P ⟶ T} {i : Q ⟶ P}
    {d : Transport p i} (D E : d.Solution) [Flat p] [LocallyOfFinitePresentation p]
    [Surjective p] : {e : D.Z ≅ E.Z // D.j ≫ e.hom = E.j ∧ e.hom ≫ E.q = D.q} := by
  classical
  letI := D.epi
  letI := E.epi
  let a := Classical.choose (D.desc E.j E.invariant)
  let b := Classical.choose (E.desc D.j D.invariant)
  have ha := Classical.choose_spec (D.desc E.j E.invariant)
  have hb := Classical.choose_spec (E.desc D.j D.invariant)
  exact ⟨⟨a, b, (cancel_epi D.j).1 (by rw [← Category.assoc, ha, hb, Category.comp_id]),
    (cancel_epi E.j).1 (by rw [← Category.assoc, hb, ha, Category.comp_id])⟩,
    ha, (cancel_epi D.j).1 (by rw [← Category.assoc, ha, ← E.square.w, ← D.square.w])⟩

private theorem Transport.Solution.baseChange {P T Q T' P' Q' : Scheme}
    {p : P ⟶ T} {i : Q ⟶ P} {p' : P' ⟶ T'} {i' : Q' ⟶ P'}
    {k : P' ⟶ P} {l : T' ⟶ T} {r : Q' ⟶ Q}
    {d : Transport p i} {d' : Transport p' i'} (D : d.Solution)
    (hP : IsPullback k p' p l) (hQ : IsPullback r i' i k)
    (hm : ∀ {W : Scheme} (a : W ⟶ Q') (b : W ⟶ P')
      (h : (a ≫ i') ≫ p' = b ≫ p'),
      ∃ w : ((a ≫ r) ≫ i) ≫ p = (b ≫ k) ≫ p,
        d'.move a b h ≫ r = d.move (a ≫ r) (b ≫ k) w) :
    ∃ E : d'.Solution, ∃ z : E.Z ⟶ D.Z,
      IsPullback z E.q D.q l ∧ E.j ≫ z = r ≫ D.j := by
  let Z' := pullback D.q l
  let z : Z' ⟶ D.Z := pullback.fst D.q l
  let q' : Z' ⟶ T' := pullback.snd D.q l
  have hZ : IsPullback z q' D.q l := IsPullback.of_hasPullback _ _
  have w : (r ≫ D.j) ≫ D.q = (i' ≫ p') ≫ l := by
    rw [Category.assoc, ← D.square.w, ← Category.assoc, hQ.w, Category.assoc, hP.w,
      ← Category.assoc]
  let j' : Q' ⟶ Z' := pullback.lift (r ≫ D.j) (i' ≫ p') w
  have jz : j' ≫ z = r ≫ D.j := pullback.lift_fst _ _ _
  have jq : j' ≫ q' = i' ≫ p' := pullback.lift_snd _ _ _
  have hh := (hQ.paste_horiz D.square.flip).flip
  have hh' : IsPullback i' (j' ≫ z) (p' ≫ l) D.q := by
    rw [jz, ← hP.w]
    exact hh
  have hfin : IsFinite q' := MorphismProperty.of_isPullback hZ D.finite
  refine ⟨⟨Z', q', j', hfin, hh'.of_bot jq.symm hZ.flip, ?_⟩, z, hZ, jz⟩
  intro W a b h
  obtain ⟨w', hm'⟩ := hm a b h
  apply hZ.hom_ext
  · calc
      _ = ((d'.move a b h) ≫ r) ≫ D.j :=
        (Category.assoc _ _ _).trans
          ((congrArg (d'.move a b h ≫ ·) jz).trans (Category.assoc _ _ _).symm)
      _ = d.move (a ≫ r) (b ≫ k) w' ≫ D.j := congrArg (· ≫ D.j) hm'
      _ = (a ≫ r) ≫ D.j := D.invariant _ _ _
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) jz.symm).trans (Category.assoc _ _ _).symm)
  · calc
      _ = (d'.move a b h ≫ i') ≫ p' :=
        (Category.assoc _ _ _).trans
          ((congrArg (d'.move a b h ≫ ·) jq).trans (Category.assoc _ _ _).symm)
      _ = b ≫ p' := congrArg (· ≫ p') (d'.move_over a b h)
      _ = (a ≫ i') ≫ p' := h.symm
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) jq.symm).trans (Category.assoc _ _ _).symm)

private theorem Transport.Solution.isPullbackOfTransition {P T Q T' P' Q' : Scheme}
    {p : P ⟶ T} {i : Q ⟶ P} {p' : P' ⟶ T'} {i' : Q' ⟶ P'}
    {k : P' ⟶ P} {l : T' ⟶ T} {r : Q' ⟶ Q}
    {d : Transport p i} {d' : Transport p' i'} (D : d.Solution) (E : d'.Solution)
    [Flat p'] [LocallyOfFinitePresentation p'] [Surjective p']
    (hP : IsPullback k p' p l) (hQ : IsPullback r i' i k)
    (hm : ∀ {W : Scheme} (a : W ⟶ Q') (b : W ⟶ P')
      (h : (a ≫ i') ≫ p' = b ≫ p'),
      ∃ w : ((a ≫ r) ≫ i) ≫ p = (b ≫ k) ≫ p,
        d'.move a b h ≫ r = d.move (a ≫ r) (b ≫ k) w)
    (z : E.Z ⟶ D.Z) (hz : E.j ≫ z = r ≫ D.j) :
    IsPullback z E.q D.q l := by
  obtain ⟨E', z', hp, hz'⟩ := D.baseChange hP hQ hm
  obtain ⟨e, he, he'⟩ := E.iso E'
  haveI := E.epi
  have ez : z = e.hom ≫ z' := (cancel_epi E.j).1 (by rw [← Category.assoc, he, hz', hz])
  exact hp.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using ez.symm)
    (by simpa only [Iso.refl_hom, Category.comp_id] using he')
    (by simp) (by simp)


private theorem coverTransitionPullback {S R : Scheme} (U : S.OpenCover)
    [Category U.I₀] [U.LocallyDirected] (f : R ⟶ S) {A B : U.I₀} (g : A ⟶ B) :
    IsPullback (Scheme.Cover.trans (U.pullback₁ f) g) (U.pullbackHom f A) (U.pullbackHom f B)
      (U.trans g) := by
  have h : Scheme.Cover.trans (U.pullback₁ f) g ≫ U.pullbackHom f B =
      U.pullbackHom f A ≫ U.trans g := by
    change pullback.map f (U.f A) f (U.f B) (𝟙 _) (U.trans g) (𝟙 _)
      (by rw [Category.comp_id, Category.id_comp])
      (by rw [Category.comp_id, U.trans_map g]) ≫ pullback.snd f (U.f B) =
      pullback.snd f (U.f A) ≫ U.trans g
    exact pullback.lift_snd _ _ _
  have outer : IsPullback (U.pullbackHom f A)
      (Scheme.Cover.trans (U.pullback₁ f) g ≫ (U.pullback₁ f).f B) (U.trans g ≫ U.f B) f := by
    rw [U.trans_map g, Scheme.Cover.trans_map (U.pullback₁ f) g]
    exact (IsPullback.of_hasPullback f (U.f A)).flip
  exact (outer.of_bot h.symm (IsPullback.of_hasPullback f (U.f B)).flip).flip

private theorem Transport.descend {P T Q : Scheme} {p : P ⟶ T} {i : Q ⟶ P}
    (d : Transport p i) (hp : Flat p) (hl : LocallyOfFinitePresentation p)
    (hs : Surjective p) (hi : IsFinite i) : Nonempty d.Solution := by
  classical
  letI U : T.OpenCover := T.directedAffineCover
  letI V : P.OpenCover := U.pullback₁ p
  letI K : Q.OpenCover := V.pullback₁ i
  let p₀ (A : U.I₀) : V.X A ⟶ U.X A := U.pullbackHom p A
  let i₀ (A : U.I₀) : K.X A ⟶ V.X A := V.pullbackHom i A
  have hP (A : U.I₀) : IsPullback (V.f A) (p₀ A) p (U.f A) :=
    IsPullback.of_hasPullback _ _
  have hQ (A : U.I₀) : IsPullback (K.f A) (i₀ A) i (V.f A) :=
    IsPullback.of_hasPullback _ _
  let d₀ (A : U.I₀) : Transport (p₀ A) (i₀ A) := d.restrict (hP A).w
  letI f₀ : ∀ A, Flat (p₀ A) := fun A ↦ MorphismProperty.of_isPullback (hP A) hp
  letI l₀ : ∀ A, LocallyOfFinitePresentation (p₀ A) :=
    fun A ↦ MorphismProperty.of_isPullback (hP A) hl
  letI s₀ : ∀ A, Surjective (p₀ A) := fun A ↦ MorphismProperty.of_isPullback (hP A) hs
  let D (A : U.I₀) : (d₀ A).Solution := by
    let A' : T.affineOpens := A
    letI : IsAffine (U.X A) := inferInstanceAs (IsAffine (A' : Scheme))
    exact Classical.choice ((d₀ A).descendAffineBase (f₀ A) (l₀ A) (s₀ A)
      (MorphismProperty.of_isPullback (hQ A) hi))
  letI e₀ : ∀ A, IsRegularEpi (D A).j := fun A ↦ (D A).epi
  have hPT {A B : U.I₀} (g : A ⟶ B) :
      IsPullback (V.trans g) (p₀ A) (p₀ B) (U.trans g) :=
    coverTransitionPullback U p g
  have hQT {A B : U.I₀} (g : A ⟶ B) :
      IsPullback (K.trans g) (i₀ A) (i₀ B) (V.trans g) := by
    exact @coverTransitionPullback P Q V _ (Scheme.Cover.locallyDirectedPullbackCover U p) i A B g
  have move_f (A : U.I₀) {W : Scheme} (a : W ⟶ K.X A) (b : W ⟶ V.X A)
      (h : (a ≫ i₀ A) ≫ p₀ A = b ≫ p₀ A) :
      ∃ w : ((a ≫ K.f A) ≫ i) ≫ p = (b ≫ V.f A) ≫ p,
        (d₀ A).move a b h ≫ K.f A = d.move (a ≫ K.f A) (b ≫ V.f A) w :=
    ⟨_, d.restrict_fst (hP A).w a b h⟩
  have move_trans {A B : U.I₀} (g : A ⟶ B) {W : Scheme}
      (a : W ⟶ K.X A) (b : W ⟶ V.X A) (h : (a ≫ i₀ A) ≫ p₀ A = b ≫ p₀ A) :
      ∃ w : ((a ≫ K.trans g) ≫ i₀ B) ≫ p₀ B = (b ≫ V.trans g) ≫ p₀ B,
        (d₀ A).move a b h ≫ K.trans g = (d₀ B).move (a ≫ K.trans g) (b ≫ V.trans g) w := by
    have w : ((a ≫ K.trans g) ≫ i₀ B) ≫ p₀ B = (b ≫ V.trans g) ≫ p₀ B := by
      simpa only [Category.assoc, (hQT g).w_assoc, (hPT g).w] using congrArg (· ≫ U.trans g) h
    refine ⟨w, (hQ B).hom_ext ?_ ?_⟩
    · obtain ⟨wa, ha⟩ := move_f A a b h
      obtain ⟨wb, hb⟩ := move_f B (a ≫ K.trans g) (b ≫ V.trans g) w
      rw [Category.assoc, K.trans_map g, ha, hb]
      exact d.move_congr (by rw [Category.assoc, K.trans_map g])
        (by rw [Category.assoc, V.trans_map g])
    · rw [Category.assoc, (hQT g).w, ← Category.assoc, (d₀ A).move_over, (d₀ B).move_over]
  let z {A B : U.I₀} (g : A ⟶ B) :
      {f : (D A).Z ⟶ (D B).Z // (D A).j ≫ f = K.trans g ≫ (D B).j} := by
    have inv : ∀ {W : Scheme} (a : W ⟶ K.X A) (b : W ⟶ V.X A)
        (hh : (a ≫ i₀ A) ≫ p₀ A = b ≫ p₀ A),
        (d₀ A).move a b hh ≫ (K.trans g ≫ (D B).j) = a ≫ (K.trans g ≫ (D B).j) := by
      intro W a b hh
      obtain ⟨w, hw⟩ := move_trans g a b hh
      rw [← Category.assoc, hw, (D B).invariant (a ≫ K.trans g) (b ≫ V.trans g) w,
        Category.assoc]
    let h := (D A).desc (K.trans g ≫ (D B).j) inv
    exact ⟨Classical.choose h, Classical.choose_spec h⟩
  have zp {A B : U.I₀} (g : A ⟶ B) : IsPullback (z g).val (D A).q (D B).q (U.trans g) :=
    (D B).isPullbackOfTransition (D A) (hPT g) (hQT g) (move_trans g) (z g).val (z g).property
  let F : U.I₀ ⥤ Scheme :=
    { obj := fun A ↦ (D A).Z
      map := fun g ↦ (z g).val
      map_id := by
        intro A
        apply (cancel_epi (D A).j).1
        change (D A).j ≫ (z (𝟙 A)).val = (D A).j ≫ 𝟙 _
        calc
          _ = K.trans (𝟙 A) ≫ (D A).j := (z (𝟙 A)).property
          _ = 𝟙 (K.X A) ≫ (D A).j := congrArg (· ≫ (D A).j) (K.trans_id A)
          _ = _ := (Category.id_comp _).trans (Category.comp_id _).symm
      map_comp := by
        intro A B C g h
        apply (cancel_epi (D A).j).1
        change (D A).j ≫ (z (g ≫ h)).val = (D A).j ≫ (z g).val ≫ (z h).val
        calc
          _ = K.trans (g ≫ h) ≫ (D C).j := (z (g ≫ h)).property
          _ = (K.trans g ≫ K.trans h) ≫ (D C).j :=
            congrArg (· ≫ (D C).j) (K.trans_comp g h)
          _ = K.trans g ≫ ((D B).j ≫ (z h).val) :=
            (Category.assoc _ _ _).trans (congrArg (K.trans g ≫ ·) (z h).property.symm)
          _ = _ := (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (z h).val) (z g).property.symm).trans (Category.assoc _ _ _)) }
  let L : U.RelativeGluingData :=
    { functor := F
      natTrans := { app := fun A ↦ (D A).q, naturality := fun _ _ g ↦ (zp g).w }
      equifibered := fun _ _ g ↦ zp g }
  letI : Quiver.IsThin U.I₀ := inferInstanceAs (Quiver.IsThin T.directedAffineCover.I₀)
  let jA (A : U.I₀) : K.X A ⟶ L.glued := (D A).j ≫ L.cover.f A
  have jcompat {A B : U.I₀} (g : A ⟶ B) : K.trans g ≫ jA B = jA A := by
    change K.trans g ≫ ((D B).j ≫ L.cover.f B) = (D A).j ≫ L.cover.f A
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ L.cover.f B) (z g).property.symm).trans
        ((Category.assoc _ _ _).trans (congrArg ((D A).j ≫ ·) (L.cover.trans_map g))))
  let j : Q ⟶ L.glued := K.glueMorphismsOfLocallyDirected jA jcompat
  have jf (A : U.I₀) : K.f A ≫ j = (D A).j ≫ L.cover.f A :=
    K.map_glueMorphismsOfLocallyDirected jA jcompat A
  have hZ (A : U.I₀) : IsPullback (D A).q (L.cover.f A) (U.f A) L.toBase :=
    L.isPullback_natTrans_ι_toBase A
  refine ⟨⟨L.glued, L.toBase, j, ?_, ?_, ?_⟩⟩
  · have finiteLocal : IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme) := by
      refine @HasAffineProperty.instIsZariskiLocalAtTarget @IsFinite
        (AlgebraicGeometry.affineAnd RingHom.Finite) ?_
      exact (HasAffineProperty.affineAnd_iff (@IsFinite : MorphismProperty Scheme)
        RingHom.finite_respectsIso RingHom.finite_localizationPreserves.away
        RingHom.finite_ofLocalizationSpan).2 (fun f ↦ isFinite_iff f)
    apply (@IsZariskiLocalAtTarget.iff_of_openCover @IsFinite finiteLocal _ _ L.toBase U).2
    intro A
    change IsFinite (pullback.snd L.toBase (U.f A))
    have hf : IsFinite ((hZ A).flip.isoPullback.inv ≫ (D A).q) := by
      letI := (D A).finite
      infer_instance
    rwa [(hZ A).flip.isoPullback_inv_snd] at hf
  · apply Scheme.isPullback_of_openCover i j p L.toBase V
    intro A
    change IsPullback (i₀ A) (K.f A ≫ j) (V.f A ≫ p) L.toBase
    erw [jf A, (hP A).w]
    exact (D A).square.paste_vert (hZ A)
  · intro W a b h
    let Wc := K.pullback₁ a
    apply Wc.hom_ext
    intro A
    let t := Wc.f A
    let a' := K.pullbackHom a A
    have ha : a' ≫ K.f A = t ≫ a := K.pullbackHom_map a A
    let v := (a' ≫ i₀ A) ≫ p₀ A
    have hv : (t ≫ b) ≫ p = v ≫ U.f A := by
      calc
        _ = (t ≫ a) ≫ i ≫ p := by
          simpa only [Category.assoc] using congrArg (t ≫ ·) h.symm
        _ = (a' ≫ K.f A) ≫ i ≫ p := congrArg (· ≫ i ≫ p) ha.symm
        _ = (a' ≫ i₀ A) ≫ (V.f A ≫ p) := by simp only [Category.assoc, (hQ A).w_assoc]
        _ = _ := (congrArg ((a' ≫ i₀ A) ≫ ·) (hP A).w).trans (Category.assoc _ _ _).symm
    let b' := (hP A).lift (t ≫ b) v hv
    have hb : b' ≫ V.f A = t ≫ b := (hP A).lift_fst _ _ _
    have hh : (a' ≫ i₀ A) ≫ p₀ A = b' ≫ p₀ A := ((hP A).lift_snd _ _ _).symm
    obtain ⟨w, hw⟩ := move_f A a' b' hh
    have eq : (d₀ A).move a' b' hh ≫ K.f A = t ≫ d.move a b h :=
      hw.trans ((d.move_congr ha hb).trans (d.comp_move t a b h).symm)
    calc
      t ≫ d.move a b h ≫ j = ((d₀ A).move a' b' hh ≫ K.f A) ≫ j := by
        rw [eq, Category.assoc]
      _ = ((d₀ A).move a' b' hh ≫ (D A).j) ≫ L.cover.f A :=
        (Category.assoc _ _ _).trans
          ((congrArg ((d₀ A).move a' b' hh ≫ ·) (jf A)).trans (Category.assoc _ _ _).symm)
      _ = (a' ≫ (D A).j) ≫ L.cover.f A :=
        congrArg (· ≫ L.cover.f A) ((D A).invariant a' b' hh)
      _ = t ≫ a ≫ j :=
        (Category.assoc _ _ _).trans ((congrArg (a' ≫ ·) (jf A).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) ha).trans (Category.assoc _ _ _))))

private theorem finiteDescent {P T Q : ComplexScheme} (p : P ⟶ T) (i : Q ⟶ P)
    (d : Transport p i) (hp : Flat p.left) (hl : LocallyOfFinitePresentation p.left)
    (hs : Surjective p.left) (hi : IsFinite i.left) :
    ∃ (Z : ComplexScheme) (q : Z ⟶ T) (j : Q ⟶ Z), IsFinite q.left ∧
      IsPullback i.left j.left p.left q.left ∧
      ∀ {W : ComplexScheme} (a : W ⟶ Q) (b : W ⟶ P) (h : (a ≫ i) ≫ p = b ≫ p),
        d.move a b h ≫ j = a ≫ j := by
  obtain ⟨D⟩ := d.forgetOver.descend hp hl hs hi
  let Z := Over.mk (D.q ≫ T.hom)
  let q : Z ⟶ T := Over.homMk D.q
  let j : Q ⟶ Z := Over.homMk D.j (by
    change D.j ≫ D.q ≫ T.hom = Q.hom
    rw [← D.square.w_assoc, Over.w p, Over.w i])
  refine ⟨Z, q, j, D.finite, D.square, ?_⟩
  intro W a b h
  apply Over.OverMorphism.ext
  exact (congrArg (· ≫ D.j) (d.moveLeft_eq a b h).symm).trans
    (D.invariant a.left b.left (congrArg CommaMorphism.left h))

theorem OMA.solution : type_of% @OMA.S_mo_298831.main := by
  intro G X Y _ _ _ _ aX aY f hf he T P p aP hp y hy
  let Q := pullback f y
  let x : Q ⟶ X := pullback.fst f y
  let i : Q ⟶ P := pullback.snd f y
  have h : IsPullback x i f y := IsPullback.of_hasPullback _ _
  have h' := h.map (Over.forget ComplexBase)
  have fi : IsFinite i.left := MorphismProperty.of_isPullback h' hf
  obtain ⟨aQ, hx, hi⟩ := pullback_action aX aY aP h he hy
  have ht : IsPullback aP.smul (snd G P) p p :=
    IsPullback.of_map (Over.forget ComplexBase) (Over.OverMorphism.ext hp.2.2.2.w) hp.2.2.2
  letI := aP
  letI := aQ
  obtain ⟨d, hd⟩ := actionTransport ht hi
  obtain ⟨Z, q, j, hq, hpb, hj⟩ := finiteDescent p i d hp.1 hp.2.1 hp.2.2.1 fi
  refine ⟨Z, q, Q, aQ, i, j, x, hq, hpb, h', hi, hx, ?_⟩
  let g : G ⊗ Q ⟶ G := fst G Q
  let a : G ⊗ Q ⟶ Q := snd G Q
  obtain ⟨hh, hm⟩ := hd g a
  have hsmul : g • a = aQ.smul := by simp [g, a, Hom.smul_def, lift_fst_snd]
  have hInv := hj a ((g • a) ≫ i) hh
  rw [hm, hsmul] at hInv
  exact hInv
