import OMAStatements.S_mo_169034

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_169034

namespace OMA.Mo169034

private theorem map_ext {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    {f g : RelMap r s} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private theorem eqmap_ext {X Y : EqSpace} {f g : X ⟶ Y}
    (h : ∀ x, f.fn x = g.fn x) : f = g := map_ext h

private theorem mono_of_injective {X Y : EqSpace} {f : X ⟶ Y}
    (hf : Function.Injective f.fn) : Mono f := by
  constructor
  intro Z g h e
  apply eqmap_ext
  intro x
  exact hf (congrArg (fun k : Z ⟶ Y => k.fn x) e)

private def toPoint (X : EqSpace) : X ⟶ point := ⟨fun _ => (), fun _ => trivial⟩

private def pointTerminal : IsTerminal point :=
  IsTerminal.ofUniqueHom toPoint fun _ _ => eqmap_ext fun _ => Subsingleton.elim _ _

private def pbSpace {X Y Z : EqSpace} (f : X ⟶ Z) (g : Y ⟶ Z) : EqSpace where
  carrier := {p : X.carrier × Y.carrier // f.fn p.1 = g.fn p.2}
  rel p q := X.rel p.1.1 q.1.1 ∧ Y.rel p.1.2 q.1.2
  equiv :=
    ⟨fun _ => ⟨X.equiv.refl _, Y.equiv.refl _⟩,
      fun h => ⟨X.equiv.symm h.1, Y.equiv.symm h.2⟩,
      fun h k => ⟨X.equiv.trans h.1 k.1, Y.equiv.trans h.2 k.2⟩⟩

private def pbFst {X Y Z : EqSpace} (f : X ⟶ Z) (g : Y ⟶ Z) : pbSpace f g ⟶ X :=
  ⟨fun p => p.1.1, fun h => h.1⟩

private def pbSnd {X Y Z : EqSpace} (f : X ⟶ Z) (g : Y ⟶ Z) : pbSpace f g ⟶ Y :=
  ⟨fun p => p.1.2, fun h => h.2⟩

private theorem pbComm {X Y Z : EqSpace} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pbFst f g ≫ f = pbSnd f g ≫ g := eqmap_ext fun p => p.2

private def pbLimit {X Y Z : EqSpace} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsLimit (PullbackCone.mk (pbFst f g) (pbSnd f g) (pbComm f g)) :=
  PullbackCone.IsLimit.mk _
    (fun s => ⟨fun x => ⟨(s.fst.fn x, s.snd.fn x),
      congrArg (fun k : s.pt ⟶ Z => k.fn x) s.condition⟩,
      fun h => ⟨s.fst.respects h, s.snd.respects h⟩⟩)
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ h₁ h₂ => eqmap_ext fun x => Subtype.ext (Prod.ext
      (congrArg (fun k : s.pt ⟶ X => k.fn x) h₁)
      (congrArg (fun k : s.pt ⟶ Y => k.fn x) h₂)))

private theorem finiteLimits : HasFiniteLimits EqSpace := by
  let : HasTerminal EqSpace := pointTerminal.hasTerminal
  let {X Y Z : EqSpace} (f : X ⟶ Z) (g : Y ⟶ Z) : HasLimit (cospan f g) :=
    ⟨⟨_, pbLimit f g⟩⟩
  let : HasPullbacks EqSpace := hasPullbacks_of_hasLimit_cospan _
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

private theorem sectionsSheaf {A : Type} (r : A → A → Prop) :
    Presieve.IsSheaf topology (sections r) := by
  intro X S hS a ha
  have hp (x : X.carrier) : S (atPoint x) := by
    have hg := S.downward_closed (hS (endpoints X.equiv x x (X.equiv.refl x)))
      (atPoint (X := probe) false)
    exact hg
  have eval (Y : EqSpace) (f : Y ⟶ X) (hf : S f) (y : Y.carrier) :
      (a f hf).fn y = (a (atPoint (f.fn y)) (hp (f.fn y))).fn () := by
    have e : atPoint y ≫ f = 𝟙 point ≫ atPoint (f.fn y) := rfl
    have he := ha (atPoint y) (𝟙 point) hf (hp (f.fn y)) e
    exact congrArg (fun k : RelMap point.rel r => k.fn ()) he
  let t : RelMap X.rel r := ⟨fun x => (a (atPoint x) (hp x)).fn (), by
    intro x y h
    let f : probe ⟶ X := endpoints X.equiv x y h
    have e₁ := eval probe f (hS f) false
    have e₂ := eval probe f (hS f) true
    change (a f (hS f)).fn false = _ at e₁
    change (a f (hS f)).fn true = _ at e₂
    exact e₁ ▸ e₂ ▸ (a f (hS f)).respects (x := false) (y := true) trivial⟩
  refine ⟨t, ?_, ?_⟩
  · intro Y f hf
    exact map_ext fun y => (eval Y f hf y).symm
  · intro b hb
    exact map_ext fun x => congrArg (fun k : RelMap point.rel r => k.fn ()) (hb (atPoint x) (hp x))

private theorem subcanonical : topology.Subcanonical :=
  GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun X => sectionsSheaf X.rel

private def emptyInitial {Y : EqSpace} (h : Y.carrier → False) : IsInitial Y :=
  IsInitial.ofUniqueHom (fun _ => ⟨fun x => (h x).elim, fun {x} {_} _ => (h x).elim⟩)
    (fun _ _ => eqmap_ext fun x => (h x).elim)

private theorem initialCover (Y : EqSpace) (h : IsInitial Y) :
    (⊥ : Sieve Y) ∈ topology Y := by
  intro f
  exact ((h.to (indiscrete Empty)).fn (f.fn false)).elim

private theorem sumMono {I : Type} (A : I → EqSpace) (i : I) :
    Mono (sumInclusion A i) :=
  mono_of_injective fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2

private theorem sumDisjoint {I : Type} (A : I → EqSpace) {i j : I} (hij : i ≠ j)
    {Y : EqSpace} (a : Y ⟶ A i) (b : Y ⟶ A j)
    (e : a ≫ sumInclusion A i = b ≫ sumInclusion A j) : Nonempty (IsInitial Y) :=
  ⟨emptyInitial fun x => hij (congrArg (fun k : Y ⟶ sumSpace A => (k.fn x).1) e)⟩

private def sumColimit {I : Type} (A : I → EqSpace) :
    IsColimit (Cofan.mk (sumSpace A) (sumInclusion A)) :=
  Cofan.IsColimit.mk _
    (fun t => ⟨fun p => (t.inj p.1).fn p.2, by
      intro _ _ h
      cases h with
      | same h => exact (t.inj _).respects h⟩)
    (fun _ _ => rfl)
    (fun t _ h => eqmap_ext fun ⟨i, x⟩ =>
      congrArg (fun k : A i ⟶ t.pt => k.fn x) (h i))

private theorem sumCover {I : Type} (A : I → EqSpace) :
    Sieve.ofArrows A (sumInclusion A) ∈ topology (sumSpace A) := by
  intro q
  have hr := q.respects (x := false) (y := true) trivial
  cases h₀ : q.fn false with
  | mk i x =>
    cases h₁ : q.fn true with
    | mk j y =>
      rw [h₀, h₁] at hr
      cases hr with
      | same h =>
        rename_i y
        let k : probe ⟶ A i := endpoints (A i).equiv x y h
        have hk : k ≫ sumInclusion A i = q := by
          apply eqmap_ext
          intro b
          cases b
          · exact h₀.symm
          · exact h₁.symm
        exact hk ▸ (Sieve.ofArrows A (sumInclusion A)).downward_closed
          (Sieve.ofArrows_mk A (sumInclusion A) i) k

private noncomputable def yonedaSum (hJ : topology.Subcanonical) {I : Type}
    (A : I → EqSpace) :
    IsColimit (Cofan.mk _ fun i => (@GrothendieckTopology.yoneda _ _ topology hJ).map
      (sumInclusion A i)) := by
  letI : topology.Subcanonical := hJ
  letI (i : I) : Mono ((Cofan.mk (sumSpace A) (sumInclusion A)).inj i) := sumMono A i
  exact topology.isColimitCofanMkYoneda A (c := Cofan.mk (sumSpace A) (sumInclusion A))
    (sumCover A) initialCover (sumDisjoint A)

private theorem compatibleSums (hJ : topology.Subcanonical) : SumsCompatible hJ := by
  intro I A
  exact ⟨⟨sumColimit A⟩, sumCover A, sumMono A, sumDisjoint A, ⟨yonedaSum hJ A⟩⟩

private theorem images : ImagesCoveredByMonos := by
  classical
  intro X Y f q
  constructor
  · rintro ⟨g, hg⟩
    let V := {y : Y.carrier // ∃ b, q.fn b = y}
    let Z := indiscrete V
    let m : Z ⟶ Y := ⟨Subtype.val, by
      intro x y _
      obtain ⟨b, hb⟩ := x.2
      obtain ⟨c, hc⟩ := y.2
      exact hb ▸ hc ▸ q.respects (x := b) (y := c) trivial⟩
    let l : Z ⟶ X :=
      ⟨fun x => g.fn x.2.choose, fun _ => g.respects trivial⟩
    let k : probe ⟶ Z := ⟨fun b => ⟨q.fn b, ⟨b, rfl⟩⟩, fun _ => trivial⟩
    refine ⟨Z, m, mono_of_injective Subtype.val_injective, ⟨l, ?_⟩, ⟨k, rfl⟩⟩
    apply eqmap_ext
    intro x
    exact (congrArg (fun u : probe ⟶ Y => u.fn x.2.choose) hg).trans x.2.choose_spec
  · rintro ⟨Z, m, _, ⟨l, hl⟩, ⟨k, hk⟩⟩
    exact ⟨k ≫ l, by rw [Category.assoc, hl, hk]⟩

private def binaryColimit {C : Type*} [Category C] {P D : C}
    (j : WalkingPair → (P ⟶ D))
    (h : IsColimit (Cofan.mk (f := fun _ : WalkingPair => P) D j)) :
    IsColimit (BinaryCofan.mk (j WalkingPair.left) (j WalkingPair.right)) := by
  let legs (s : BinaryCofan P P) (i : WalkingPair) : P ⟶ s.pt :=
    match i with
    | .left => s.inl
    | .right => s.inr
  refine BinaryCofan.isColimitMk (fun s => Cofan.IsColimit.desc h (legs s))
    (fun s => Cofan.IsColimit.fac h (legs s) .left)
    (fun s => Cofan.IsColimit.fac h (legs s) .right) ?_
  intro s m hl hr
  apply Cofan.IsColimit.hom_ext h
  intro i
  rw [Cofan.IsColimit.fac]
  cases i
  · exact hl
  · exact hr

private theorem representedSummands (hJ : topology.Subcanonical) : SummandsRepresented hJ := by
  intro F G X f g h
  let Y := @GrothendieckTopology.yoneda _ _ topology hJ
  obtain ⟨h⟩ := h
  let A : WalkingPair → EqSpace := fun _ => point
  let D := sumSpace A
  let i : point ⟶ D := sumInclusion A .left
  let j : point ⟶ D := sumInclusion A .right
  let B := BinaryCofan.mk (Y.map i) (Y.map j)
  have hc : IsColimit B :=
    binaryColimit (fun k => Y.map (sumInclusion A k)) (yonedaSum hJ A)
  let ht : IsTerminal (Y.obj point) := IsTerminal.isTerminalObj Y point pointTerminal
  let tF := ht.from F
  let tG := ht.from G
  let d : Y.obj X ⟶ Y.obj D :=
    BinaryCofan.IsColimit.desc h (tF ≫ Y.map i) (tG ≫ Y.map j)
  have hF : tF ≫ B.inl = f ≫ d := (BinaryCofan.IsColimit.inl_desc h _ _).symm
  have hG : tG ≫ B.inr = g ≫ d := (BinaryCofan.IsColimit.inr_desc h _ _).symm
  have hpb : IsPullback f tF d (Y.map i) :=
    (((BinaryCofan.isVanKampen_iff B).mp (FinitaryExtensive.vanKampen B hc))
      (BinaryCofan.mk f g) tF tG d hF hG |>.mp ⟨h⟩).1
  let k := Y.preimage d
  have hk : Y.map k = d := Y.map_preimage d
  have hw : IsPullback (Y.map (pbFst k i)) (Y.map (pbSnd k i)) d (Y.map i) := by
    rw [← hk]
    exact (IsPullback.of_isLimit (pbLimit k i)).map Y
  exact ⟨pbSpace k i, ⟨hpb.isoIsPullback _ _ hw⟩⟩

private theorem groupLaws : InternalGroupLaws := by
  constructor
  · intro X g h k
    exact ⟨eqmap_ext (fun x => add_assoc (g.fn x) (h.fn x) (k.fn x)),
      eqmap_ext (fun x => zero_add (g.fn x)), eqmap_ext (fun x => add_zero (g.fn x)),
      eqmap_ext (fun x => neg_add_cancel (g.fn x)), eqmap_ext (fun x => add_neg_cancel (g.fn x))⟩
  · intros
    exact ⟨rfl, rfl, rfl⟩

private theorem edgeRefl (p : Vertex) : edge p p :=
  (vertex p).respects (x := ()) (y := ()) trivial

private theorem edgeSymm {p q : Vertex} (h : edge p q) : edge q p := by
  have hh : ∀ (i j : Fin 3) (a b : ZMod 2),
      b = a + twist i j → a = b + twist j i := by decide
  exact hh p.1 q.1 p.2 q.2 h

private def edgeSection (p q : Vertex) (h : edge p q) : total.obj (op probe) :=
  ⟨fun b => if b then q else p, by
    intro a b _
    cases a <;> cases b
    · exact edgeRefl p
    · exact h
    · exact edgeSymm h
    · exact edgeRefl q⟩

private theorem locallySurjective : Presheaf.IsLocallySurjective topology projection := by
  constructor
  intro X q f
  let i := q.fn (f.fn false)
  let j := q.fn (f.fn true)
  let p : Vertex := (i, 0)
  let v : Vertex := (j, twist i j)
  have he : edge p v := (zero_add _).symm
  refine ⟨edgeSection p v he, eqmap_ext ?_⟩
  intro b
  cases b <;> rfl

private theorem translationNatural {X Y : EqSpace} (f : X ⟶ Y)
    (p : total.obj (op Y)) (g : Y ⟶ bitGroup) :
    total.map f.op (translate p g) = translate (total.map f.op p) (f ≫ g) := rfl

private theorem translationLaws {X : EqSpace} (p : total.obj (op X)) (g h : X ⟶ bitGroup) :
    translate p (groupZero X) = p ∧
    translate (translate p g) h = translate p (groupAdd g h) ∧
    projection.app (op X) (translate p g) = projection.app (op X) p := by
  refine ⟨map_ext ?_, map_ext ?_, rfl⟩
  · intro x
    exact Prod.ext rfl (add_zero _)
  · intro x
    exact Prod.ext rfl (add_assoc _ _ _)

private theorem translationUnique {X : EqSpace} (p q : total.obj (op X))
    (h : projection.app (op X) p = projection.app (op X) q) :
    ∃! g : X ⟶ bitGroup, translate p g = q := by
  have hf (x : X.carrier) : (p.fn x).1 = (q.fn x).1 :=
    congrArg (fun k : X ⟶ base => k.fn x) h
  let g : X ⟶ bitGroup := ⟨fun x => (q.fn x).2 - (p.fn x).2, by
    intro x y e
    change (q.fn x).2 - (p.fn x).2 = (q.fn y).2 - (p.fn y).2
    have ep := p.respects e
    have eq := q.respects e
    change (p.fn y).2 = (p.fn x).2 + twist (p.fn x).1 (p.fn y).1 at ep
    change (q.fn y).2 = (q.fn x).2 + twist (q.fn x).1 (q.fn y).1 at eq
    rw [ep, eq, ← hf x, ← hf y]
    abel⟩
  refine ⟨g, map_ext (fun x => Prod.ext (hf x) ?_), ?_⟩
  · change (p.fn x).2 + ((q.fn x).2 - (p.fn x).2) = (q.fn x).2
    abel
  · intro k hk
    apply eqmap_ext
    intro x
    have e : (p.fn x).2 + k.fn x = (q.fn x).2 :=
      congrArg (fun s : total.obj (op X) => (s.fn x).2) hk
    change k.fn x = (q.fn x).2 - (p.fn x).2
    rw [← e]
    abel

private theorem relatedEdge (p q : Vertex) :
    probeRelated total (vertex p) (vertex q) ↔ edge p q := by
  constructor
  · rintro ⟨a, ha, hb⟩
    have h₀ : a.fn false = p := congrArg (fun s : total.obj (op point) => s.fn ()) ha
    have h₁ : a.fn true = q := congrArg (fun s : total.obj (op point) => s.fn ()) hb
    exact h₀ ▸ h₁ ▸ a.respects (x := false) (y := true) trivial
  · intro h
    exact ⟨edgeSection p q h, rfl, rfl⟩

private theorem relatedTrans {X : EqSpace} (iso : total ≅ yoneda.obj X)
    {p q r : total.obj (op point)} (hpq : probeRelated total p q)
    (hqr : probeRelated total q r) : probeRelated total p r := by
  let f := iso.hom
  let g := iso.inv
  have restrict_hom (b : Bool) (a : total.obj (op probe)) :
      f.app (op point) (total.map (atPoint (X := probe) b).op a) =
        atPoint ((f.app (op probe) a).fn b) :=
    congrArg (fun k : total.obj (op probe) ⟶ (yoneda.obj X).obj (op point) => k a)
      (f.naturality (atPoint (X := probe) b).op)
  have rel (b c : total.obj (op point)) (h : probeRelated total b c) :
      X.rel ((f.app (op point) b).fn ()) ((f.app (op point) c).fn ()) := by
    obtain ⟨a, ha, hb⟩ := h
    have e₀ := restrict_hom false a
    have e₁ := restrict_hom true a
    rw [ha] at e₀
    rw [hb] at e₁
    rw [e₀, e₁]
    exact (f.app (op probe) a).respects (x := false) (y := true) trivial
  let a : probe ⟶ X := endpoints X.equiv ((f.app (op point) p).fn ())
    ((f.app (op point) r).fn ()) (X.equiv.trans (rel p q hpq) (rel q r hqr))
  have restrict_inv (b : Bool) (s : total.obj (op point))
      (hs : atPoint (a.fn b) = f.app (op point) s) :
      total.map (atPoint (X := probe) b).op (g.app (op probe) a) = s := by
    have hn : g.app (op point) (atPoint (a.fn b)) =
        total.map (atPoint (X := probe) b).op (g.app (op probe) a) :=
      congrArg (fun k : (yoneda.obj X).obj (op probe) ⟶ total.obj (op point) => k a)
        (g.naturality (atPoint (X := probe) b).op)
    rw [← hn, hs]
    exact congrArg (fun k : total.obj (op point) ⟶ total.obj (op point) => k s)
      (iso.hom_inv_id_app (op point))
  refine ⟨g.app (op probe) a, ?_, ?_⟩
  · exact restrict_inv false p (eqmap_ext fun x => by cases x; rfl)
  · exact restrict_inv true r (eqmap_ext fun x => by cases x; rfl)

private theorem notRepresentable : ¬ ∃ X : EqSpace, Nonempty (total ≅ yoneda.obj X) := by
  rintro ⟨X, ⟨iso⟩⟩
  have h₁ : edge (0, 0) (1, 0) := by unfold edge twist; decide
  have h₂ : edge (1, 0) (2, 0) := by unfold edge twist; decide
  have h₃ : ¬ edge (0, 0) (2, 0) := by unfold edge twist; decide
  exact h₃ ((relatedEdge _ _).mp (relatedTrans iso
    ((relatedEdge _ _).mpr h₁) ((relatedEdge _ _).mpr h₂)))

end OMA.Mo169034

open OMA.Mo169034 in
theorem OMA.solution : type_of% @OMA.S_mo_169034.main := by
  exact ⟨finiteLimits, ⟨subcanonical, compatibleSums subcanonical,
    representedSummands subcanonical⟩, images, ⟨pointTerminal⟩, groupLaws,
    sectionsSheaf edge, locallySurjective, translationNatural, translationLaws,
    translationUnique, relatedEdge, notRepresentable⟩
