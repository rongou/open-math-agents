import OMAStatements.S_mo_282187

namespace OMA.P_mo_282187

open OMA.S_mo_282187

universe u v u' v' u'' v''

/-! ### Parts 1 & 2: Uniqueness and pseudofunctoriality of right pushforward -/

private lemma adjEquivSymmNatLeft {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    {L : CatFunctor C D} {R : CatFunctor D C} (adj : Adjunction L R)
    {x x' : C.Obj} {y : D.Obj} (f : C.Hom x' x) (g : C.Hom x (R.obj y)) :
    (adj.homEquiv x' y).symm (C.comp g f) = D.comp ((adj.homEquiv x y).symm g) (L.map f) := by
  apply (adj.homEquiv x' y).injective
  rw [Equiv.apply_symm_apply, adj.naturality_left, Equiv.apply_symm_apply]

private lemma adjEquivSymmNatRight {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    {L : CatFunctor C D} {R : CatFunctor D C} (adj : Adjunction L R)
    {x : C.Obj} {y y' : D.Obj} (g : C.Hom x (R.obj y)) (h : D.Hom y y') :
    (adj.homEquiv x y').symm (C.comp (R.map h) g) = D.comp h ((adj.homEquiv x y).symm g) := by
  apply (adj.homEquiv x y').injective
  rw [Equiv.apply_symm_apply, adj.naturality_right, Equiv.apply_symm_apply]

private def rightAdjointUnique {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    {L : CatFunctor C D} {R₁ R₂ : CatFunctor D C}
    (adj₁ : Adjunction L R₁) (adj₂ : Adjunction L R₂) : NatIso R₁ R₂ where
  hom :=
    { app := fun y => adj₂.homEquiv (R₁.obj y) y ((adj₁.homEquiv (R₁.obj y) y).symm (C.id (R₁.obj y)))
      naturality := fun {y y'} h => by
        rw [← adj₂.naturality_right, ← adjEquivSymmNatRight adj₁, C.id_right]
        rw [← adj₂.naturality_left, ← adjEquivSymmNatLeft adj₁, C.id_left] }
  inv :=
    { app := fun y => adj₁.homEquiv (R₂.obj y) y ((adj₂.homEquiv (R₂.obj y) y).symm (C.id (R₂.obj y)))
      naturality := fun {y y'} h => by
        rw [← adj₁.naturality_right, ← adjEquivSymmNatRight adj₂, C.id_right]
        rw [← adj₁.naturality_left, ← adjEquivSymmNatLeft adj₂, C.id_left] }
  inv_hom_id := fun y => by
    rw [← adj₁.naturality_left, ← adjEquivSymmNatLeft adj₂, C.id_left,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  hom_inv_id := fun y => by
    rw [← adj₂.naturality_left, ← adjEquivSymmNatLeft adj₁, C.id_left,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private def adjOfNatIsoLeft {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    {L₁ L₂ : CatFunctor C D} {R : CatFunctor D C}
    (iso : NatIso L₁ L₂) (adj : Adjunction L₁ R) : Adjunction L₂ R where
  homEquiv := fun x y =>
    { toFun := fun g => adj.homEquiv x y (D.comp g (iso.hom.app x))
      invFun := fun f => D.comp ((adj.homEquiv x y).symm f) (iso.inv.app x)
      left_inv := fun g => by
        dsimp only
        rw [Equiv.symm_apply_apply, D.assoc, iso.hom_inv_id, D.id_right]
      right_inv := fun f => by
        dsimp only
        rw [D.assoc, iso.inv_hom_id, D.id_right, Equiv.apply_symm_apply] }
  naturality_left := fun {x x'} {y} f g => by
    dsimp only [Equiv.coe_fn_mk]
    rw [D.assoc, iso.hom.naturality f, ← D.assoc, adj.naturality_left]
  naturality_right := fun {x} {y y'} g h => by
    dsimp only [Equiv.coe_fn_mk]
    rw [D.assoc, adj.naturality_right]

private def adjId (C : SmallCat.{u, v}) : Adjunction (CatFunctor.id C) (CatFunctor.id C) where
  homEquiv := fun _ _ => Equiv.refl _
  naturality_left := fun _ _ => rfl
  naturality_right := fun _ _ => rfl

private def adjComp {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}} {E : SmallCat.{u'', v''}}
    {L₁ : CatFunctor C D} {R₁ : CatFunctor D C}
    {L₂ : CatFunctor D E} {R₂ : CatFunctor E D}
    (adj₁ : Adjunction L₁ R₁) (adj₂ : Adjunction L₂ R₂) :
    Adjunction (CatFunctor.comp L₂ L₁) (CatFunctor.comp R₁ R₂) where
  homEquiv := fun x z => (adj₂.homEquiv (L₁.obj x) z).trans (adj₁.homEquiv x (R₂.obj z))
  naturality_left := fun {x x'} {z} f g => by
    change adj₁.homEquiv x' (R₂.obj z) (adj₂.homEquiv (L₁.obj x') z (E.comp g (L₂.map (L₁.map f)))) =
      C.comp (adj₁.homEquiv x (R₂.obj z) (adj₂.homEquiv (L₁.obj x) z g)) f
    erw [adj₂.naturality_left, adj₁.naturality_left]
  naturality_right := fun {x} {z z'} g h => by
    change adj₁.homEquiv x (R₂.obj z') (adj₂.homEquiv (L₁.obj x) z' (E.comp h g)) =
      C.comp (R₁.map (R₂.map h)) (adj₁.homEquiv x (R₂.obj z) (adj₂.homEquiv (L₁.obj x) z g))
    erw [adj₂.naturality_right, adj₁.naturality_right]

private lemma part1 (B : SmallCat.{u, v}) (X : FiberedCat.{u, v, u', v'} B)
    {K L : B.Obj} (u : B.Hom K L) (R₁ R₂ : CatFunctor (X.fiber L) (X.fiber K))
    (h₁ : Nonempty (Adjunction (X.pullback u) R₁))
    (h₂ : Nonempty (Adjunction (X.pullback u) R₂)) :
    Nonempty (NatIso R₁ R₂) := by
  rcases h₁ with ⟨adj₁⟩
  rcases h₂ with ⟨adj₂⟩
  exact ⟨rightAdjointUnique adj₁ adj₂⟩

private lemma part2 (B : SmallCat.{u, v}) (X : FiberedCat.{u, v, u', v'} B)
    (F : MorphClass B) (_hF : HasRightPushforward X F) :
    (∀ (K : B.Obj) (R_id : CatFunctor (X.fiber K) (X.fiber K)),
      Nonempty (Adjunction (X.pullback (B.id K)) R_id) →
      Nonempty (NatIso R_id (CatFunctor.id (X.fiber K)))) ∧
    (∀ {K L M : B.Obj} (v : B.Hom L M) (u : B.Hom K L)
       (R_u : CatFunctor (X.fiber L) (X.fiber K))
       (R_v : CatFunctor (X.fiber M) (X.fiber L))
       (R_vu : CatFunctor (X.fiber M) (X.fiber K)),
      Nonempty (Adjunction (X.pullback u) R_u) →
      Nonempty (Adjunction (X.pullback v) R_v) →
      Nonempty (Adjunction (X.pullback (B.comp v u)) R_vu) →
      Nonempty (NatIso R_vu (CatFunctor.comp R_u R_v))) := by
  constructor
  · intro K R_id ⟨adj_id⟩
    have adj_id' : Adjunction (CatFunctor.id (X.fiber K)) R_id :=
      adjOfNatIsoLeft (X.pullback_id K) adj_id
    exact ⟨rightAdjointUnique adj_id' (adjId (X.fiber K))⟩
  · intro K L M v u R_u R_v R_vu ⟨adj_u⟩ ⟨adj_v⟩ ⟨adj_vu⟩
    have adj_vu' : Adjunction (CatFunctor.comp (X.pullback v) (X.pullback u)) R_vu :=
      adjOfNatIsoLeft (X.pullback_comp v u) adj_vu
    exact ⟨rightAdjointUnique adj_vu' (adjComp adj_u adj_v)⟩

/-! ### Part 3: Right adjoint preserves zero objects (when C has one) and binary products -/

private lemma part3 (C : SmallCat.{u, v}) (D : SmallCat.{u', v'})
    (L : CatFunctor C D) (R : CatFunctor D C)
    (hAdj : Nonempty (Adjunction L R)) :
    (HasZeroObj C → PreservesZeroObj R) ∧ PreservesBinaryProducts R := by
  rcases hAdj with ⟨adj⟩
  constructor
  · intro ⟨zC, hzC_term, hzC_init⟩ zD ⟨hzD_term, _⟩
    have hTerm : ∀ x : C.Obj, ∃ f : C.Hom x (R.obj zD), ∀ g : C.Hom x (R.obj zD), g = f := by
      intro x
      rcases hzD_term (L.obj x) with ⟨f₀, hf₀⟩
      refine ⟨adj.homEquiv x zD f₀, ?_⟩
      intro g
      have hg : (adj.homEquiv x zD).symm g = f₀ := hf₀ _
      rw [← hg, Equiv.apply_symm_apply]
    refine ⟨hTerm, ?_⟩
    rcases hzC_term (R.obj zD) with ⟨toZ, hToZ⟩
    rcases hTerm zC with ⟨fromZ, hFromZ⟩
    have hComp1 : C.comp toZ fromZ = C.id zC := by
      rcases hzC_term zC with ⟨e, he⟩
      rw [he (C.comp toZ fromZ), he (C.id zC)]
    have hComp2 : C.comp fromZ toZ = C.id (R.obj zD) := by
      rcases hTerm (R.obj zD) with ⟨e, he⟩
      rw [he (C.comp fromZ toZ), he (C.id (R.obj zD))]
    intro x
    rcases hzC_init x with ⟨u₀, hu₀⟩
    refine ⟨C.comp u₀ toZ, ?_⟩
    intro g
    have hg : C.comp g fromZ = u₀ := hu₀ _
    rw [← hg, C.assoc, hComp2, C.id_right]
  · intro x y p fst snd hProd w f g
    rcases hProd (L.obj w) ((adj.homEquiv w x).symm f) ((adj.homEquiv w y).symm g) with
      ⟨u', hfst', hsnd', huniq'⟩
    refine ⟨adj.homEquiv w p u', ?_, ?_, ?_⟩
    · rw [← adj.naturality_right, hfst', Equiv.apply_symm_apply]
    · rw [← adj.naturality_right, hsnd', Equiv.apply_symm_apply]
    · intro u hu1 hu2
      have h1 : D.comp fst ((adj.homEquiv w p).symm u) = (adj.homEquiv w x).symm f := by
        rw [← adjEquivSymmNatRight adj, hu1]
      have h2 : D.comp snd ((adj.homEquiv w p).symm u) = (adj.homEquiv w y).symm g := by
        rw [← adjEquivSymmNatRight adj, hu2]
      have heq := huniq' _ h1 h2
      rw [← heq, Equiv.apply_symm_apply]

/-! ### Shared 2-object base category `TwoBase` and `F2VecCat` -/

private def TwoBaseHom : Bool → Bool → Type 0
  | false, false => PUnit
  | true, true => PUnit
  | false, true => PUnit
  | true, false => PEmpty

private def TwoBaseComp : {x y z : Bool} → TwoBaseHom y z → TwoBaseHom x y → TwoBaseHom x z
  | false, false, false, _, _ => PUnit.unit
  | false, false, true, _, _ => PUnit.unit
  | false, true, true, _, _ => PUnit.unit
  | true, true, true, _, _ => PUnit.unit
  | true, false, _, _, p => p.elim
  | _, true, false, p, _ => p.elim

private def TwoBase : SmallCat.{0, 0} where
  Obj := Bool
  Hom := TwoBaseHom
  id := fun x => match x with | false => PUnit.unit | true => PUnit.unit
  comp := TwoBaseComp
  id_left := fun {x y} f => by cases x <;> cases y <;> first | rfl | exact f.elim
  id_right := fun {x y} f => by cases x <;> cases y <;> first | rfl | exact f.elim
  assoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact f.elim | exact g.elim | exact h.elim

private def TwoBaseAll : MorphClass TwoBase where
  mem := fun _ => True
  mem_id := fun _ => trivial
  mem_comp := fun _ _ => trivial

/-- An F2-vector space (abelian group of exponent 2). -/
private structure F2Vec where
  Carrier : Type 0
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  add_self : ∀ x, add x x = zero

private lemma F2Vec.zero_add (V : F2Vec) (x : V.Carrier) : V.add V.zero x = x := by
  rw [V.add_comm, V.add_zero]

private structure F2LinMap (V W : F2Vec) where
  toFun : V.Carrier → W.Carrier
  map_zero : toFun V.zero = W.zero
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)

private lemma F2LinMap.ext {V W : F2Vec} {f g : F2LinMap V W}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

private def F2LinMap.id (V : F2Vec) : F2LinMap V V where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

private def F2LinMap.comp {U V W : F2Vec} (g : F2LinMap V W) (f : F2LinMap U V) : F2LinMap U W where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]

private def F2LinMap.zero (V W : F2Vec) : F2LinMap V W where
  toFun := fun _ => W.zero
  map_zero := rfl
  map_add := fun _ _ => (W.add_zero W.zero).symm

private def F2VecCat : SmallCat.{1, 0} where
  Obj := F2Vec
  Hom := F2LinMap
  id := F2LinMap.id
  comp := F2LinMap.comp
  id_left := fun _ => rfl
  id_right := fun _ => rfl
  assoc := fun _ _ _ => rfl

private def ZeroF2Vec : F2Vec where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  add_zero := fun _ => rfl
  add_self := fun _ => rfl

private def BoolF2Vec : F2Vec where
  Carrier := Bool
  zero := false
  add := xor
  add_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  add_comm := fun x y => by cases x <;> cases y <;> rfl
  add_zero := fun x => by cases x <;> rfl
  add_self := fun x => by cases x <;> rfl

private def ProdF2Vec (V W : F2Vec) : F2Vec where
  Carrier := V.Carrier × W.Carrier
  zero := (V.zero, W.zero)
  add := fun p q => (V.add p.1 q.1, W.add p.2 q.2)
  add_assoc := fun _ _ _ => Prod.ext (V.add_assoc _ _ _) (W.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (V.add_comm _ _) (W.add_comm _ _)
  add_zero := fun _ => Prod.ext (V.add_zero _) (W.add_zero _)
  add_self := fun _ => Prod.ext (V.add_self _) (W.add_self _)

private def KerF2Vec {V W : F2Vec} (f : F2LinMap V W) : F2Vec where
  Carrier := { v : V.Carrier // f.toFun v = W.zero }
  zero := ⟨V.zero, f.map_zero⟩
  add := fun a b => ⟨V.add a.1 b.1, by rw [f.map_add, a.2, b.2, W.add_zero]⟩
  add_assoc := fun a b c => Subtype.ext (V.add_assoc _ _ _)
  add_comm := fun a b => Subtype.ext (V.add_comm _ _)
  add_zero := fun a => Subtype.ext (V.add_zero _)
  add_self := fun a => Subtype.ext (V.add_self _)

private def CokerRel {V W : F2Vec} (f : F2LinMap V W) (w₁ w₂ : W.Carrier) : Prop :=
  ∃ v : V.Carrier, W.add w₁ w₂ = f.toFun v

private def CokerF2Vec {V W : F2Vec} (f : F2LinMap V W) : F2Vec where
  Carrier := Quot (CokerRel f)
  zero := Quot.mk _ W.zero
  add := Quot.lift₂
    (fun w₁ w₂ => Quot.mk _ (W.add w₁ w₂))
    (fun w₁ w₂ w₂' ⟨v, hv⟩ => by
      apply Quot.sound
      refine ⟨v, ?_⟩
      rw [W.add_assoc, ← W.add_assoc w₂, W.add_comm w₂ w₁, W.add_assoc w₁,
        ← W.add_assoc w₁, W.add_self, W.zero_add, hv])
    (fun w₁ w₁' w₂ ⟨v, hv⟩ => by
      apply Quot.sound
      refine ⟨v, ?_⟩
      rw [W.add_assoc, ← W.add_assoc w₂, W.add_comm w₂ w₁', W.add_assoc w₁',
        W.add_self, W.add_zero, hv])
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk (CokerRel f)) (W.add_assoc a b c)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk (CokerRel f)) (W.add_comm a b)
  add_zero := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (CokerRel f)) (W.add_zero a)
  add_self := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (CokerRel f)) (W.add_self a)

private lemma isZeroMorph_f2vec_iff {V W : F2Vec} (f : F2LinMap V W) :
    IsZeroMorph F2VecCat ZeroF2Vec f ↔ ∀ v : V.Carrier, f.toFun v = W.zero := by
  constructor
  · rintro ⟨a, b, rfl⟩ v
    change b.toFun (a.toFun v) = W.zero
    have ha : a.toFun v = PUnit.unit := rfl
    rw [ha]
    exact b.map_zero
  · intro h
    refine ⟨F2LinMap.zero V ZeroF2Vec, F2LinMap.zero ZeroF2Vec W, ?_⟩
    apply F2LinMap.ext
    intro v
    exact h v

private lemma f2vec_zero_obj : IsZeroObj F2VecCat ZeroF2Vec := by
  constructor
  · intro V
    refine ⟨F2LinMap.zero V ZeroF2Vec, ?_⟩
    intro g
    apply F2LinMap.ext
    intro _
    rfl
  · intro V
    refine ⟨F2LinMap.zero ZeroF2Vec V, ?_⟩
    intro g
    apply F2LinMap.ext
    intro x
    cases x
    exact g.map_zero

private lemma f2vec_hasExactZeroLimits : HasExactZeroLimits F2VecCat := by
  refine ⟨ZeroF2Vec, f2vec_zero_obj, ?_, ?_, ?_⟩
  · intro V W
    let fst : F2LinMap (ProdF2Vec V W) V :=
      { toFun := Prod.fst, map_zero := rfl, map_add := fun _ _ => rfl }
    let snd : F2LinMap (ProdF2Vec V W) W :=
      { toFun := Prod.snd, map_zero := rfl, map_add := fun _ _ => rfl }
    refine ⟨ProdF2Vec V W, fst, snd, ?_⟩
    intro U f g
    let u : F2LinMap U (ProdF2Vec V W) :=
      { toFun := fun x => (f.toFun x, g.toFun x)
        map_zero := Prod.ext f.map_zero g.map_zero
        map_add := fun x y => Prod.ext (f.map_add x y) (g.map_add x y) }
    refine ⟨u, rfl, rfl, ?_⟩
    intro u' h1 h2
    apply F2LinMap.ext
    intro x
    have h1' := congrArg (fun m => m.toFun x) h1
    have h2' := congrArg (fun m => m.toFun x) h2
    exact Prod.ext h1' h2'
  · intro V W f
    let ι : F2LinMap (KerF2Vec f) V :=
      { toFun := Subtype.val, map_zero := rfl, map_add := fun _ _ => rfl }
    refine ⟨KerF2Vec f, ι, ?_, ?_⟩
    · erw [isZeroMorph_f2vec_iff]
      intro a
      exact a.2
    · intro U h hh
      erw [isZeroMorph_f2vec_iff] at hh
      let u : F2LinMap U (KerF2Vec f) :=
        { toFun := fun x => ⟨h.toFun x, hh x⟩
          map_zero := Subtype.ext h.map_zero
          map_add := fun x y => Subtype.ext (h.map_add x y) }
      refine ⟨u, rfl, ?_⟩
      intro u' hu'
      apply F2LinMap.ext
      intro x
      exact Subtype.ext (congrArg (fun m => m.toFun x) hu')
  · intro V W f
    let π : F2LinMap W (CokerF2Vec f) :=
      { toFun := Quot.mk (CokerRel f), map_zero := rfl, map_add := fun _ _ => rfl }
    refine ⟨CokerF2Vec f, π, ?_, ?_⟩
    · erw [isZeroMorph_f2vec_iff]
      intro v
      change Quot.mk (CokerRel f) (f.toFun v) = Quot.mk (CokerRel f) W.zero
      apply Quot.sound
      exact ⟨v, W.add_zero _⟩
    · intro U h hh
      erw [isZeroMorph_f2vec_iff] at hh
      let u : F2LinMap (CokerF2Vec f) U :=
        { toFun := Quot.lift h.toFun (fun w₁ w₂ ⟨v, hv⟩ => by
            have h0 : h.toFun (W.add w₁ w₂) = U.zero := by rw [hv]; exact hh v
            rw [h.map_add] at h0
            have h1 := congrArg (U.add (h.toFun w₁)) h0
            rw [← U.add_assoc, U.add_self, U.zero_add, U.add_zero] at h1
            exact h1.symm)
          map_zero := h.map_zero
          map_add := fun x y => by
            induction x using Quot.ind with | _ a =>
            induction y using Quot.ind with | _ b =>
            exact h.map_add a b }
      refine ⟨u, rfl, ?_⟩
      intro u' hu'
      apply F2LinMap.ext
      intro q
      induction q using Quot.ind with | _ w =>
      exact congrArg (fun m => m.toFun w) hu'

/-! ### Part 4: Positive witness (modules over degree-2 extension `K -> K × K`) -/

private def ProdCat (C : SmallCat.{u, v}) (D : SmallCat.{u', v'}) : SmallCat.{max u u', max v v'} where
  Obj := C.Obj × D.Obj
  Hom := fun p q => C.Hom p.1 q.1 × D.Hom p.2 q.2
  id := fun p => (C.id p.1, D.id p.2)
  comp := fun g f => (C.comp g.1 f.1, D.comp g.2 f.2)
  id_left := fun f => Prod.ext (C.id_left f.1) (D.id_left f.2)
  id_right := fun f => Prod.ext (C.id_right f.1) (D.id_right f.2)
  assoc := fun h g f => Prod.ext (C.assoc h.1 g.1 f.1) (D.assoc h.2 g.2 f.2)

private lemma prodCat_hasExactZeroLimits {C D : SmallCat.{u, v}}
    (hC : HasExactZeroLimits C) (hD : HasExactZeroLimits D) :
    HasExactZeroLimits (ProdCat C D) := by
  rcases hC with ⟨zC, ⟨hC_t, hC_i⟩, hC_p, hC_k, hC_c⟩
  rcases hD with ⟨zD, ⟨hD_t, hD_i⟩, hD_p, hD_k, hD_c⟩
  have hZM : ∀ {p q : (ProdCat C D).Obj} (f : (ProdCat C D).Hom p q),
      IsZeroMorph (ProdCat C D) (zC, zD) f ↔
        IsZeroMorph C zC f.1 ∧ IsZeroMorph D zD f.2 := by
    intro p q f
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨⟨a.1, b.1, rfl⟩, ⟨a.2, b.2, rfl⟩⟩
    · rintro ⟨⟨a1, b1, h1⟩, ⟨a2, b2, h2⟩⟩
      exact ⟨(a1, a2), (b1, b2), Prod.ext h1 h2⟩
  refine ⟨(zC, zD), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p
    rcases hC_t p.1 with ⟨f1, hf1⟩
    rcases hD_t p.2 with ⟨f2, hf2⟩
    exact ⟨(f1, f2), fun g => Prod.ext (hf1 g.1) (hf2 g.2)⟩
  · intro p
    rcases hC_i p.1 with ⟨f1, hf1⟩
    rcases hD_i p.2 with ⟨f2, hf2⟩
    exact ⟨(f1, f2), fun g => Prod.ext (hf1 g.1) (hf2 g.2)⟩
  · intro p q
    rcases hC_p p.1 q.1 with ⟨r1, fst1, snd1, hr1⟩
    rcases hD_p p.2 q.2 with ⟨r2, fst2, snd2, hr2⟩
    refine ⟨(r1, r2), (fst1, fst2), (snd1, snd2), ?_⟩
    intro w f g
    rcases hr1 w.1 f.1 g.1 with ⟨u1, hu11, hu12, huniq1⟩
    rcases hr2 w.2 f.2 g.2 with ⟨u2, hu21, hu22, huniq2⟩
    refine ⟨(u1, u2), Prod.ext hu11 hu21, Prod.ext hu12 hu22, ?_⟩
    intro u' h1 h2
    exact Prod.ext
      (huniq1 u'.1 (congrArg Prod.fst h1) (congrArg Prod.fst h2))
      (huniq2 u'.2 (congrArg Prod.snd h1) (congrArg Prod.snd h2))
  · intro p q f
    rcases hC_k f.1 with ⟨k1, ι1, hk1_z, hk1_u⟩
    rcases hD_k f.2 with ⟨k2, ι2, hk2_z, hk2_u⟩
    refine ⟨(k1, k2), (ι1, ι2), (hZM _).mpr ⟨hk1_z, hk2_z⟩, ?_⟩
    intro w h hh
    rcases (hZM _).mp hh with ⟨hh1, hh2⟩
    rcases hk1_u w.1 h.1 hh1 with ⟨u1, hu1, huniq1⟩
    rcases hk2_u w.2 h.2 hh2 with ⟨u2, hu2, huniq2⟩
    refine ⟨(u1, u2), Prod.ext hu1 hu2, ?_⟩
    intro u' hu'
    exact Prod.ext (huniq1 u'.1 (congrArg Prod.fst hu')) (huniq2 u'.2 (congrArg Prod.snd hu'))
  · intro p q f
    rcases hC_c f.1 with ⟨c1, π1, hc1_z, hc1_u⟩
    rcases hD_c f.2 with ⟨c2, π2, hc2_z, hc2_u⟩
    refine ⟨(c1, c2), (π1, π2), (hZM _).mpr ⟨hc1_z, hc2_z⟩, ?_⟩
    intro w h hh
    rcases (hZM _).mp hh with ⟨hh1, hh2⟩
    rcases hc1_u w.1 h.1 hh1 with ⟨u1, hu1, huniq1⟩
    rcases hc2_u w.2 h.2 hh2 with ⟨u2, hu2, huniq2⟩
    refine ⟨(u1, u2), Prod.ext hu1 hu2, ?_⟩
    intro u' hu'
    exact Prod.ext (huniq1 u'.1 (congrArg Prod.fst hu')) (huniq2 u'.2 (congrArg Prod.snd hu'))

private def diagF2Functor : CatFunctor F2VecCat (ProdCat F2VecCat F2VecCat) where
  obj := fun V => (V, V)
  map := fun f => (f, f)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def sumF2Functor : CatFunctor (ProdCat F2VecCat F2VecCat) F2VecCat where
  obj := fun p => ProdF2Vec p.1 p.2
  map := fun f =>
    { toFun := fun x => (f.1.toFun x.1, f.2.toFun x.2)
      map_zero := Prod.ext f.1.map_zero f.2.map_zero
      map_add := fun x y => Prod.ext (f.1.map_add x.1 y.1) (f.2.map_add x.2 y.2) }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def diagSumAdj : Adjunction diagF2Functor sumF2Functor where
  homEquiv := fun _ _ =>
    { toFun := fun fg =>
        { toFun := fun v => (fg.1.toFun v, fg.2.toFun v)
          map_zero := Prod.ext fg.1.map_zero fg.2.map_zero
          map_add := fun x y => Prod.ext (fg.1.map_add x y) (fg.2.map_add x y) }
      invFun := fun h =>
        ( { toFun := fun v => (h.toFun v).1
            map_zero := congrArg Prod.fst h.map_zero
            map_add := fun x y => congrArg Prod.fst (h.map_add x y) },
          { toFun := fun v => (h.toFun v).2
            map_zero := congrArg Prod.snd h.map_zero
            map_add := fun x y => congrArg Prod.snd (h.map_add x y) } )
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  naturality_left := fun _ _ => rfl
  naturality_right := fun _ _ => rfl

private def sumDiagAdj : Adjunction sumF2Functor diagF2Functor where
  homEquiv := fun p V =>
    { toFun := fun h =>
        ( { toFun := fun x => h.toFun (x, p.2.zero)
            map_zero := h.map_zero
            map_add := fun x y => by
              have := h.map_add (x, p.2.zero) (y, p.2.zero)
              change h.toFun (p.1.add x y, p.2.add p.2.zero p.2.zero) = _ at this
              rw [p.2.add_zero] at this
              exact this },
          { toFun := fun y => h.toFun (p.1.zero, y)
            map_zero := h.map_zero
            map_add := fun x y => by
              have := h.map_add (p.1.zero, x) (p.1.zero, y)
              change h.toFun (p.1.add p.1.zero p.1.zero, p.2.add x y) = _ at this
              rw [p.1.add_zero] at this
              exact this } )
      invFun := fun fg =>
        { toFun := fun xy => V.add (fg.1.toFun xy.1) (fg.2.toFun xy.2)
          map_zero := by change V.add (fg.1.toFun p.1.zero) (fg.2.toFun p.2.zero) = V.zero; erw [fg.1.map_zero, fg.2.map_zero, V.add_zero]; rfl
          map_add := fun a b => by
            erw [fg.1.map_add, fg.2.map_add, V.add_assoc, ← V.add_assoc (fg.1.toFun b.1),
              V.add_comm (fg.1.toFun b.1), V.add_assoc (fg.2.toFun a.2), ← V.add_assoc] }
      left_inv := fun h => by
        apply F2LinMap.ext
        intro xy
        have hma := (h.map_add (xy.1, p.2.zero) (p.1.zero, xy.2)).symm
        change V.add (h.toFun (xy.1, p.2.zero)) (h.toFun (p.1.zero, xy.2)) =
          h.toFun (p.1.add xy.1 p.1.zero, p.2.add p.2.zero xy.2) at hma
        rw [p.1.add_zero, p.2.zero_add] at hma
        exact hma
      right_inv := fun fg => by
        apply Prod.ext
        · apply F2LinMap.ext
          intro x
          dsimp only
          erw [fg.2.map_zero, V.add_zero]
        · apply F2LinMap.ext
          intro y
          dsimp only
          erw [fg.1.map_zero, V.zero_add] }
  naturality_left := fun {p p'} {V} f g => by
    apply Prod.ext
    · apply F2LinMap.ext
      intro x
      change g.toFun (f.1.toFun x, f.2.toFun p'.2.zero) = g.toFun (f.1.toFun x, p.2.zero)
      rw [f.2.map_zero]
    · apply F2LinMap.ext
      intro y
      change g.toFun (f.1.toFun p'.1.zero, f.2.toFun y) = g.toFun (p.1.zero, f.2.toFun y)
      rw [f.1.map_zero]
  naturality_right := fun _ _ => rfl

private def PosFiber : Bool → SmallCat.{1, 0}
  | false => F2VecCat
  | true => ProdCat F2VecCat F2VecCat

private def PosPullback : {K L : Bool} → TwoBaseHom K L → CatFunctor (PosFiber K) (PosFiber L)
  | false, false, _ => CatFunctor.id F2VecCat
  | true, true, _ => CatFunctor.id (ProdCat F2VecCat F2VecCat)
  | false, true, _ => diagF2Functor
  | true, false, p => p.elim

private def PosFibered : FiberedCat.{0, 0, 1, 0} TwoBase where
  fiber := PosFiber
  pullback := PosPullback
  pullback_id := fun K =>
    match K with
    | false =>
      { hom := { app := fun x => F2VecCat.id x, naturality := fun _ => rfl }
        inv := { app := fun x => F2VecCat.id x, naturality := fun _ => rfl }
        inv_hom_id := fun _ => rfl
        hom_inv_id := fun _ => rfl }
    | true =>
      { hom := { app := fun x => (ProdCat F2VecCat F2VecCat).id x, naturality := fun _ => rfl }
        inv := { app := fun x => (ProdCat F2VecCat F2VecCat).id x, naturality := fun _ => rfl }
        inv_hom_id := fun _ => rfl
        hom_inv_id := fun _ => rfl }
  pullback_comp := fun {K L M} v u =>
    { hom :=
        { app := fun x => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim | exact (PosFiber _).id _
          naturality := fun f => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim | rfl }
      inv :=
        { app := fun x => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim | exact (PosFiber _).id _
          naturality := fun f => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim | rfl }
      inv_hom_id := fun x => by
        cases K <;> cases L <;> cases M <;>
          first | exact u.elim | exact v.elim | rfl
      hom_inv_id := fun x => by
        cases K <;> cases L <;> cases M <;>
          first | exact u.elim | exact v.elim | rfl }

private lemma part4 :
    ∃ (B : SmallCat.{0, 0}) (F : MorphClass B) (X : FiberedCat.{0, 0, 1, 0} B),
      (∃ (K L : B.Obj) (u : B.Hom K L), K ≠ L ∧ F.mem u) ∧
      (∀ b : B.Obj, HasExactZeroLimits (X.fiber b)) ∧
      HasRightPushforward X F ∧ HasLeftPushforward X F := by
  refine ⟨TwoBase, TwoBaseAll, PosFibered, ⟨false, true, PUnit.unit, Bool.false_ne_true, trivial⟩, ?_, ?_, ?_⟩
  · intro b
    cases b
    · exact f2vec_hasExactZeroLimits
    · exact prodCat_hasExactZeroLimits f2vec_hasExactZeroLimits f2vec_hasExactZeroLimits
  · intro K L u _
    cases K <;> cases L
    · exact ⟨CatFunctor.id F2VecCat, ⟨adjId F2VecCat⟩⟩
    · exact ⟨sumF2Functor, ⟨diagSumAdj⟩⟩
    · exact u.elim
    · exact ⟨CatFunctor.id (ProdCat F2VecCat F2VecCat), ⟨adjId _⟩⟩
  · intro K L u _
    cases K <;> cases L
    · exact ⟨CatFunctor.id F2VecCat, ⟨adjId F2VecCat⟩⟩
    · exact ⟨sumF2Functor, ⟨sumDiagAdj⟩⟩
    · exact u.elim
    · exact ⟨CatFunctor.id (ProdCat F2VecCat F2VecCat), ⟨adjId _⟩⟩

/-! ### Part 5: Counterexample 1 (fixed-rank-1 modules over degree-2 extension) -/

private def Rank1K : SmallCat.{0, 0} where
  Obj := PUnit
  Hom := fun _ _ => Bool
  id := fun _ => true
  comp := fun g f => g && f
  id_left := fun f => by cases f <;> rfl
  id_right := fun f => by cases f <;> rfl
  assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl

private def Rank1L : SmallCat.{0, 0} where
  Obj := PUnit
  Hom := fun _ _ => Bool × Bool
  id := fun _ => (true, true)
  comp := fun g f => (g.1 && f.1, g.2 && f.2)
  id_left := fun f => by cases f with | mk a b => cases a <;> cases b <;> rfl
  id_right := fun f => by cases f with | mk a b => cases a <;> cases b <;> rfl
  assoc := fun h g f => by
    cases h with | mk h1 h2 =>
    cases g with | mk g1 g2 =>
    cases f with | mk f1 f2 =>
    cases h1 <;> cases h2 <;> cases g1 <;> cases g2 <;> cases f1 <;> cases f2 <;> rfl

private def rank1Pullback : CatFunctor Rank1K Rank1L where
  obj := fun _ => PUnit.unit
  map := fun b => (b, b)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def Rank1Fiber : Bool → SmallCat.{0, 0}
  | false => Rank1K
  | true => Rank1L

private def Rank1PullbackFun : {K L : Bool} → TwoBaseHom K L → CatFunctor (Rank1Fiber K) (Rank1Fiber L)
  | false, false, _ => CatFunctor.id Rank1K
  | true, true, _ => CatFunctor.id Rank1L
  | false, true, _ => rank1Pullback
  | true, false, p => p.elim

private def Rank1Fibered : FiberedCat.{0, 0, 0, 0} TwoBase where
  fiber := Rank1Fiber
  pullback := Rank1PullbackFun
  pullback_id := fun K =>
    match K with
    | false =>
      { hom := { app := fun x => Rank1K.id x, naturality := fun f => (Rank1K.id_right f).trans (Rank1K.id_left f).symm }
        inv := { app := fun x => Rank1K.id x, naturality := fun f => (Rank1K.id_right f).trans (Rank1K.id_left f).symm }
        inv_hom_id := fun _ => rfl
        hom_inv_id := fun _ => rfl }
    | true =>
      { hom := { app := fun x => Rank1L.id x, naturality := fun f => (Rank1L.id_right f).trans (Rank1L.id_left f).symm }
        inv := { app := fun x => Rank1L.id x, naturality := fun f => (Rank1L.id_right f).trans (Rank1L.id_left f).symm }
        inv_hom_id := fun _ => rfl
        hom_inv_id := fun _ => rfl }
  pullback_comp := fun {K L M} v u =>
    { hom :=
        { app := fun x => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim | exact (Rank1Fiber _).id _
          naturality := fun f => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim |
                exact ((Rank1Fiber _).id_right _).trans ((Rank1Fiber _).id_left _).symm }
      inv :=
        { app := fun x => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim | exact (Rank1Fiber _).id _
          naturality := fun f => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim |
                exact ((Rank1Fiber _).id_right _).trans ((Rank1Fiber _).id_left _).symm }
      inv_hom_id := fun x => by
        cases K <;> cases L <;> cases M <;>
          first | exact u.elim | exact v.elim | exact (Rank1Fiber _).id_left _
      hom_inv_id := fun x => by
        cases K <;> cases L <;> cases M <;>
          first | exact u.elim | exact v.elim | exact (Rank1Fiber _).id_left _ }

private lemma no_equiv_bool_prod_bool (e : Equiv (Bool × Bool) Bool) : False := by
  have h1 : e (false, false) ≠ e (false, true) := fun h => by
    have := e.injective h
    exact Bool.false_ne_true (congrArg Prod.snd this)
  have h2 : e (false, false) ≠ e (true, false) := fun h => by
    have := e.injective h
    exact Bool.false_ne_true (congrArg Prod.fst this)
  have h3 : e (false, true) ≠ e (true, false) := fun h => by
    have := e.injective h
    exact Bool.false_ne_true (congrArg Prod.fst this)
  cases ha : e (false, false) <;> cases hb : e (false, true) <;> cases hc : e (true, false) <;>
    simp_all

private lemma part5 :
    ∃ (B : SmallCat.{0, 0}) (F : MorphClass B) (X : FiberedCat.{0, 0, 0, 0} B),
      (∃ (K L : B.Obj) (u : B.Hom K L), K ≠ L ∧ F.mem u) ∧
      ¬ HasRightPushforward X F := by
  refine ⟨TwoBase, TwoBaseAll, Rank1Fibered, ⟨false, true, PUnit.unit, Bool.false_ne_true, trivial⟩, ?_⟩
  intro hR
  rcases hR (K := false) (L := true) PUnit.unit trivial with ⟨R, ⟨adj⟩⟩
  exact no_equiv_bool_prod_bool (adj.homEquiv PUnit.unit PUnit.unit)

/-! ### Part 6: Counterexample 2 (exact/abelian fibers still fail both right and left pushforward) -/

private structure FinSuppF2Vec where
  deg : Nat → F2Vec
  bound : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ x : (deg n).Carrier, x = (deg n).zero

private def FinSuppF2Cat : SmallCat.{1, 0} where
  Obj := FinSuppF2Vec
  Hom := fun V W => ∀ n : Nat, F2LinMap (V.deg n) (W.deg n)
  id := fun V n => F2LinMap.id (V.deg n)
  comp := fun g f n => F2LinMap.comp (g n) (f n)
  id_left := fun _ => rfl
  id_right := fun _ => rfl
  assoc := fun _ _ _ => rfl

private def ZeroFinSupp : FinSuppF2Vec where
  deg := fun _ => ZeroF2Vec
  bound := ⟨0, fun _ _ _ => rfl⟩

private lemma finSupp_zero_obj : IsZeroObj FinSuppF2Cat ZeroFinSupp := by
  constructor
  · intro V
    refine ⟨fun n => F2LinMap.zero (V.deg n) ZeroF2Vec, ?_⟩
    intro g
    funext n
    apply F2LinMap.ext
    intro _
    rfl
  · intro V
    refine ⟨fun n => F2LinMap.zero ZeroF2Vec (V.deg n), ?_⟩
    intro g
    funext n
    apply F2LinMap.ext
    intro x
    cases x
    exact (g n).map_zero

private lemma isZeroMorph_finSupp_iff {V W : FinSuppF2Vec} (f : FinSuppF2Cat.Hom V W) :
    IsZeroMorph FinSuppF2Cat ZeroFinSupp f ↔ ∀ n x, (f n).toFun x = (W.deg n).zero := by
  constructor
  · rintro ⟨a, b, rfl⟩ n x
    change (b n).toFun ((a n).toFun x) = (W.deg n).zero
    have ha : (a n).toFun x = PUnit.unit := rfl
    rw [ha]
    exact (b n).map_zero
  · intro h
    refine ⟨fun n => F2LinMap.zero (V.deg n) ZeroF2Vec, fun n => F2LinMap.zero ZeroF2Vec (W.deg n), ?_⟩
    funext n
    apply F2LinMap.ext
    intro x
    exact h n x

private lemma finSupp_hasExactZeroLimits : HasExactZeroLimits FinSuppF2Cat := by
  refine ⟨ZeroFinSupp, finSupp_zero_obj, ?_, ?_, ?_⟩
  · intro V W
    let P : FinSuppF2Vec :=
      { deg := fun n => ProdF2Vec (V.deg n) (W.deg n)
        bound := by
          rcases V.bound with ⟨NV, hNV⟩
          rcases W.bound with ⟨NW, hNW⟩
          refine ⟨max NV NW, fun n hn x => ?_⟩
          exact Prod.ext (hNV n (Nat.le_trans (Nat.le_max_left _ _) hn) x.1)
            (hNW n (Nat.le_trans (Nat.le_max_right _ _) hn) x.2) }
    let fst : FinSuppF2Cat.Hom P V := fun n =>
      { toFun := Prod.fst, map_zero := rfl, map_add := fun _ _ => rfl }
    let snd : FinSuppF2Cat.Hom P W := fun n =>
      { toFun := Prod.snd, map_zero := rfl, map_add := fun _ _ => rfl }
    refine ⟨P, fst, snd, ?_⟩
    intro U f g
    let u : FinSuppF2Cat.Hom U P := fun n =>
      { toFun := fun x => ((f n).toFun x, (g n).toFun x)
        map_zero := Prod.ext (f n).map_zero (g n).map_zero
        map_add := fun x y => Prod.ext ((f n).map_add x y) ((g n).map_add x y) }
    refine ⟨u, rfl, rfl, ?_⟩
    intro u' h1 h2
    funext n
    apply F2LinMap.ext
    intro x
    exact Prod.ext
      (congrArg (fun m => (m n).toFun x) h1)
      (congrArg (fun m => (m n).toFun x) h2)
  · intro V W f
    let K : FinSuppF2Vec :=
      { deg := fun n => KerF2Vec (f n)
        bound := by
          rcases V.bound with ⟨NV, hNV⟩
          exact ⟨NV, fun n hn a => Subtype.ext (hNV n hn a.1)⟩ }
    let ι : FinSuppF2Cat.Hom K V := fun n =>
      { toFun := Subtype.val, map_zero := rfl, map_add := fun _ _ => rfl }
    refine ⟨K, ι, ?_, ?_⟩
    · erw [isZeroMorph_finSupp_iff]
      intro n a
      exact a.2
    · intro U h hh
      erw [isZeroMorph_finSupp_iff] at hh
      let u : FinSuppF2Cat.Hom U K := fun n =>
        { toFun := fun x => ⟨(h n).toFun x, hh n x⟩
          map_zero := Subtype.ext (h n).map_zero
          map_add := fun x y => Subtype.ext ((h n).map_add x y) }
      refine ⟨u, rfl, ?_⟩
      intro u' hu'
      funext n
      apply F2LinMap.ext
      intro x
      exact Subtype.ext (congrArg (fun m => (m n).toFun x) hu')
  · intro V W f
    let Q : FinSuppF2Vec :=
      { deg := fun n => CokerF2Vec (f n)
        bound := by
          rcases W.bound with ⟨NW, hNW⟩
          refine ⟨NW, fun n hn q => ?_⟩
          induction q using Quot.ind with | _ w =>
          exact congrArg (Quot.mk (CokerRel (f n))) (hNW n hn w) }
    let π : FinSuppF2Cat.Hom W Q := fun n =>
      { toFun := Quot.mk (CokerRel (f n)), map_zero := rfl, map_add := fun _ _ => rfl }
    refine ⟨Q, π, ?_, ?_⟩
    · erw [isZeroMorph_finSupp_iff]
      intro n v
      change Quot.mk (CokerRel (f n)) ((f n).toFun v) = Quot.mk (CokerRel (f n)) (W.deg n).zero
      apply Quot.sound
      exact ⟨v, (W.deg n).add_zero _⟩
    · intro U h hh
      erw [isZeroMorph_finSupp_iff] at hh
      let u : FinSuppF2Cat.Hom Q U := fun n =>
        { toFun := Quot.lift (h n).toFun (fun w₁ w₂ ⟨v, hv⟩ => by
            have h0 : (h n).toFun ((W.deg n).add w₁ w₂) = (U.deg n).zero := by
              rw [hv]; exact hh n v
            rw [(h n).map_add] at h0
            have h1 := congrArg ((U.deg n).add ((h n).toFun w₁)) h0
            rw [← (U.deg n).add_assoc, (U.deg n).add_self, (U.deg n).zero_add, (U.deg n).add_zero] at h1
            exact h1.symm)
          map_zero := (h n).map_zero
          map_add := fun x y => by
            induction x using Quot.ind with | _ a =>
            induction y using Quot.ind with | _ b =>
            exact (h n).map_add a b }
      refine ⟨u, rfl, ?_⟩
      intro u' hu'
      funext n
      apply F2LinMap.ext
      intro q
      induction q using Quot.ind with | _ w =>
      exact congrArg (fun m => (m n).toFun w) hu'

private def PiF2Vec (deg : Nat → F2Vec) : F2Vec where
  Carrier := ∀ n : Nat, (deg n).Carrier
  zero := fun n => (deg n).zero
  add := fun s t n => (deg n).add (s n) (t n)
  add_assoc := fun s t r => by funext n; exact (deg n).add_assoc _ _ _
  add_comm := fun s t => by funext n; exact (deg n).add_comm _ _
  add_zero := fun s => by funext n; exact (deg n).add_zero _
  add_self := fun s => by funext n; exact (deg n).add_self _

private def forgetGradingFunctor : CatFunctor FinSuppF2Cat F2VecCat where
  obj := fun V => PiF2Vec V.deg
  map := fun f =>
    { toFun := fun s n => (f n).toFun (s n)
      map_zero := by funext n; exact (f n).map_zero
      map_add := fun s t => by funext n; exact (f n).map_add _ _ }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private lemma forgetGrading_preservesZero : PreservesZeroObj forgetGradingFunctor := by
  intro z ⟨hz_t, hz_i⟩
  have hEq : ∀ n (x : (z.deg n).Carrier), x = (z.deg n).zero := by
    intro n x
    rcases hz_t z with ⟨e, he⟩
    have h1 := he (FinSuppF2Cat.id z)
    have h2 := he (fun m => F2LinMap.zero (z.deg m) (z.deg m))
    have h12 : FinSuppF2Cat.id z = (fun m => F2LinMap.zero (z.deg m) (z.deg m)) := h1.trans h2.symm
    exact congrArg (fun m => (m n).toFun x) h12
  constructor
  · intro V
    refine ⟨F2LinMap.zero V (PiF2Vec z.deg), ?_⟩
    intro g
    apply F2LinMap.ext
    intro v
    funext n
    exact hEq n _
  · intro V
    refine ⟨F2LinMap.zero (PiF2Vec z.deg) V, ?_⟩
    intro g
    apply F2LinMap.ext
    intro s
    have hs : s = (PiF2Vec z.deg).zero := by funext n; exact hEq n (s n)
    rw [hs]
    exact g.map_zero

private lemma forgetGrading_preservesProd : PreservesBinaryProducts forgetGradingFunctor := by
  intro V W P fst snd hProd U f g
  -- Build the canonical iso between P and Q directly without per-n choice!
  let Q : FinSuppF2Cat.Obj :=
    { deg := fun m => ProdF2Vec (V.deg m) (W.deg m)
      bound := by
        rcases V.bound with ⟨NV, hNV⟩
        rcases W.bound with ⟨NW, hNW⟩
        refine ⟨max NV NW, fun m hm x => Prod.ext
          (hNV m (Nat.le_trans (Nat.le_max_left _ _) hm) x.1)
          (hNW m (Nat.le_trans (Nat.le_max_right _ _) hm) x.2)⟩ }
  let qFst : FinSuppF2Cat.Hom Q V := fun _ =>
    { toFun := Prod.fst, map_zero := rfl, map_add := fun _ _ => rfl }
  let qSnd : FinSuppF2Cat.Hom Q W := fun _ =>
    { toFun := Prod.snd, map_zero := rfl, map_add := fun _ _ => rfl }
  rcases hProd Q qFst qSnd with ⟨toP, htoP1, htoP2, _⟩
  let toQ : FinSuppF2Cat.Hom P Q := fun m =>
    { toFun := fun x => ((fst m).toFun x, (snd m).toFun x)
      map_zero := Prod.ext (fst m).map_zero (snd m).map_zero
      map_add := fun x y => Prod.ext ((fst m).map_add x y) ((snd m).map_add x y) }
  have hCompP : FinSuppF2Cat.comp toP toQ = FinSuppF2Cat.id P := by
    rcases hProd P fst snd with ⟨idP, _, _, hidU⟩
    have h1 : FinSuppF2Cat.comp toP toQ = idP := hidU _
      (by rw [← FinSuppF2Cat.assoc, htoP1]; rfl)
      (by rw [← FinSuppF2Cat.assoc, htoP2]; rfl)
    have h2 : FinSuppF2Cat.id P = idP := hidU _ (FinSuppF2Cat.id_right _) (FinSuppF2Cat.id_right _)
    exact h1.trans h2.symm
  let u : F2LinMap U (PiF2Vec P.deg) :=
    { toFun := fun x n => (toP n).toFun (f.toFun x n, g.toFun x n)
      map_zero := by
        funext n
        have hf : f.toFun U.zero n = (V.deg n).zero := congrFun f.map_zero n
        have hg : g.toFun U.zero n = (W.deg n).zero := congrFun g.map_zero n
        rw [hf, hg]
        exact (toP n).map_zero
      map_add := fun x y => by
        funext n
        have hf : f.toFun (U.add x y) n = (V.deg n).add (f.toFun x n) (f.toFun y n) :=
          congrFun (f.map_add x y) n
        have hg : g.toFun (U.add x y) n = (W.deg n).add (g.toFun x n) (g.toFun y n) :=
          congrFun (g.map_add x y) n
        rw [hf, hg]
        exact (toP n).map_add (f.toFun x n, g.toFun x n) (f.toFun y n, g.toFun y n) }
  refine ⟨u, ?_, ?_, ?_⟩
  · apply F2LinMap.ext
    intro x
    funext n
    exact congrArg (fun k => (k n).toFun (f.toFun x n, g.toFun x n)) htoP1
  · apply F2LinMap.ext
    intro x
    funext n
    exact congrArg (fun k => (k n).toFun (f.toFun x n, g.toFun x n)) htoP2
  · intro u' hu1 hu2
    apply F2LinMap.ext
    intro x
    funext n
    have h1 : (fst n).toFun (u'.toFun x n) = f.toFun x n := congrFun (congrArg (fun m => m.toFun x) hu1) n
    have h2 : (snd n).toFun (u'.toFun x n) = g.toFun x n := congrFun (congrArg (fun m => m.toFun x) hu2) n
    have hinv := congrArg (fun k => (k n).toFun (u'.toFun x n)) hCompP
    change (toP n).toFun ((fst n).toFun (u'.toFun x n), (snd n).toFun (u'.toFun x n)) = u'.toFun x n at hinv
    rw [h1, h2] at hinv
    exact hinv.symm

private lemma isZeroMorph_eq_of_isZeroObj {C : SmallCat.{u, v}} {z₁ z₂ : C.Obj}
    (hz₁ : IsZeroObj C z₁) (hz₂ : IsZeroObj C z₂) {x y : C.Obj} (f : C.Hom x y) :
    IsZeroMorph C z₁ f ↔ IsZeroMorph C z₂ f := by
  rcases hz₁ with ⟨ht1, hi1⟩
  rcases hz₂ with ⟨ht2, hi2⟩
  constructor
  · rintro ⟨a, b, rfl⟩
    rcases ht2 z₁ with ⟨t12, _⟩
    rcases ht1 z₂ with ⟨t21, _⟩
    have hcomp : C.comp t21 t12 = C.id z₁ := by
      rcases ht1 z₁ with ⟨e, he⟩
      rw [he (C.comp t21 t12), he (C.id z₁)]
    refine ⟨C.comp t12 a, C.comp b t21, ?_⟩
    rw [C.assoc, ← C.assoc t21 t12 a, hcomp, C.id_left]
  · rintro ⟨a, b, rfl⟩
    rcases ht1 z₂ with ⟨t21, _⟩
    rcases ht2 z₁ with ⟨t12, _⟩
    have hcomp : C.comp t12 t21 = C.id z₂ := by
      rcases ht2 z₂ with ⟨e, he⟩
      rw [he (C.comp t12 t21), he (C.id z₂)]
    refine ⟨C.comp t21 a, C.comp b t12, ?_⟩
    rw [C.assoc, ← C.assoc t12 t21 a, hcomp, C.id_left]

private lemma forgetGrading_preservesKer : PreservesKernels forgetGradingFunctor := by
  intro zC zD hzC hzD V W f K ι ⟨hK_z, hK_u⟩
  let K0 : FinSuppF2Cat.Obj :=
    { deg := fun n => KerF2Vec (f n)
      bound := by
        rcases V.bound with ⟨NV, hNV⟩
        exact ⟨NV, fun n hn a => Subtype.ext (hNV n hn a.1)⟩ }
  let ι0 : FinSuppF2Cat.Hom K0 V := fun _ =>
    { toFun := Subtype.val, map_zero := rfl, map_add := fun _ _ => rfl }
  have hK0_z : IsZeroMorph FinSuppF2Cat zC (FinSuppF2Cat.comp f ι0) := by
    rw [isZeroMorph_eq_of_isZeroObj hzC finSupp_zero_obj]
    erw [isZeroMorph_finSupp_iff]
    intro n a
    exact a.2
  rcases hK_u K0 ι0 hK0_z with ⟨toK, htoK, _⟩
  have hK_z0 : ∀ n a, (f n).toFun ((ι n).toFun a) = (W.deg n).zero := by
    exact (isZeroMorph_finSupp_iff (FinSuppF2Cat.comp f ι)).mp ((isZeroMorph_eq_of_isZeroObj hzC finSupp_zero_obj _).mp hK_z)
  let toK0 : FinSuppF2Cat.Hom K K0 := fun n =>
    { toFun := fun a => ⟨(ι n).toFun a, hK_z0 n a⟩
      map_zero := Subtype.ext (ι n).map_zero
      map_add := fun x y => Subtype.ext ((ι n).map_add x y) }
  have hCompK : FinSuppF2Cat.comp toK toK0 = FinSuppF2Cat.id K := by
    rcases hK_u K ι hK_z with ⟨idK, _, hidU⟩
    have h1 : FinSuppF2Cat.comp toK toK0 = idK := hidU _ (by rw [← FinSuppF2Cat.assoc, htoK]; rfl)
    have h2 : FinSuppF2Cat.id K = idK := hidU _ (FinSuppF2Cat.id_right _)
    exact h1.trans h2.symm
  constructor
  · rw [isZeroMorph_eq_of_isZeroObj hzD f2vec_zero_obj]
    erw [isZeroMorph_f2vec_iff]
    intro s
    funext n
    exact hK_z0 n (s n)
  · intro U h hh
    rw [isZeroMorph_eq_of_isZeroObj hzD f2vec_zero_obj] at hh
    erw [isZeroMorph_f2vec_iff] at hh
    let u : F2LinMap U (PiF2Vec K.deg) :=
      { toFun := fun x n => (toK n).toFun ⟨h.toFun x n, congrFun (hh x) n⟩
        map_zero := by
          funext n
          have hz : (⟨h.toFun U.zero n, congrFun (hh U.zero) n⟩ : (KerF2Vec (f n)).Carrier) =
              (KerF2Vec (f n)).zero := Subtype.ext (congrFun h.map_zero n)
          rw [hz]
          exact (toK n).map_zero
        map_add := fun x y => by
          funext n
          have ha : (⟨h.toFun (U.add x y) n, congrFun (hh (U.add x y)) n⟩ : (KerF2Vec (f n)).Carrier) =
              (KerF2Vec (f n)).add ⟨h.toFun x n, congrFun (hh x) n⟩ ⟨h.toFun y n, congrFun (hh y) n⟩ :=
            Subtype.ext (congrFun (h.map_add x y) n)
          rw [ha]
          exact (toK n).map_add _ _ }
    refine ⟨u, ?_, ?_⟩
    · apply F2LinMap.ext
      intro x
      funext n
      exact congrArg (fun m => (m n).toFun ⟨h.toFun x n, congrFun (hh x) n⟩) htoK
    · intro u' hu'
      apply F2LinMap.ext
      intro x
      funext n
      have h1 : (ι n).toFun (u'.toFun x n) = h.toFun x n :=
        congrFun (congrArg (fun m => m.toFun x) hu') n
      have hinv := congrArg (fun m => (m n).toFun (u'.toFun x n)) hCompK
      change (toK n).toFun ⟨(ι n).toFun (u'.toFun x n), hK_z0 n (u'.toFun x n)⟩ = u'.toFun x n at hinv
      have hsub : (⟨(ι n).toFun (u'.toFun x n), hK_z0 n (u'.toFun x n)⟩ : (KerF2Vec (f n)).Carrier) =
          ⟨h.toFun x n, congrFun (hh x) n⟩ := Subtype.ext h1
      rw [hsub] at hinv
      exact hinv.symm

private def singleDeg (N n : Nat) : F2Vec where
  Carrier := PLift (n = N) → Bool
  zero := fun _ => false
  add := fun f g h => xor (f h) (g h)
  add_assoc := fun f g k => by funext h; dsimp only; cases f h <;> cases g h <;> cases k h <;> rfl
  add_comm := fun f g => by funext h; cases f h <;> cases g h <;> rfl
  add_zero := fun f => by funext h; cases f h <;> rfl
  add_self := fun f => by funext h; cases f h <;> rfl

private def singleF2Vec (N : Nat) : FinSuppF2Vec where
  deg := singleDeg N
  bound := ⟨N + 1, fun n hn x => by
    funext h
    have hne : n ≠ N := fun heq => by omega
    exact (hne h.down).elim⟩

private lemma forgetGrading_no_right_adjoint
    (R : CatFunctor F2VecCat FinSuppF2Cat) (adj : Adjunction forgetGradingFunctor R) : False := by
  let W := R.obj BoolF2Vec
  rcases W.bound with ⟨N, hN⟩
  let KN := singleF2Vec N
  let evalN : F2LinMap (PiF2Vec KN.deg) BoolF2Vec :=
    { toFun := fun s => s N ⟨rfl⟩
      map_zero := rfl
      map_add := fun _ _ => rfl }
  let zMap : F2LinMap (PiF2Vec KN.deg) BoolF2Vec := F2LinMap.zero (PiF2Vec KN.deg) BoolF2Vec
  have hEq : adj.homEquiv KN BoolF2Vec evalN = adj.homEquiv KN BoolF2Vec zMap := by
    funext n
    apply F2LinMap.ext
    intro x
    by_cases hn : n = N
    · subst hn
      exact (hN n (Nat.le_refl n) _).trans (hN n (Nat.le_refl n) _).symm
    · have hx : x = (KN.deg n).zero := by
        funext h
        exact (hn h.down).elim
      rw [hx]
      exact (((adj.homEquiv KN BoolF2Vec evalN) n).map_zero).trans
        (((adj.homEquiv KN BoolF2Vec zMap) n).map_zero).symm
  have hMapEq : evalN = zMap := (adj.homEquiv KN BoolF2Vec).injective hEq
  let s1 : (PiF2Vec KN.deg).Carrier := fun _ _ => true
  have hval : true = false := congrArg (fun m => m.toFun s1) hMapEq
  exact Bool.false_ne_true hval.symm

private lemma forgetGrading_no_left_adjoint
    (Lf : CatFunctor F2VecCat FinSuppF2Cat) (adj : Adjunction Lf forgetGradingFunctor) : False := by
  let W := Lf.obj BoolF2Vec
  rcases W.bound with ⟨N, hN⟩
  let KN := singleF2Vec N
  let inclN : F2LinMap BoolF2Vec (PiF2Vec KN.deg) :=
    { toFun := fun b _ _ => b
      map_zero := rfl
      map_add := fun _ _ => rfl }
  let zMap : F2LinMap BoolF2Vec (PiF2Vec KN.deg) := F2LinMap.zero BoolF2Vec (PiF2Vec KN.deg)
  have hEq : (adj.homEquiv BoolF2Vec KN).symm inclN = (adj.homEquiv BoolF2Vec KN).symm zMap := by
    funext n
    apply F2LinMap.ext
    intro x
    by_cases hn : n = N
    · subst hn
      rw [hN n (Nat.le_refl n) x]
      exact ((((adj.homEquiv BoolF2Vec KN).symm inclN) n).map_zero).trans
        ((((adj.homEquiv BoolF2Vec KN).symm zMap) n).map_zero).symm
    · funext h
      exact (hn h.down).elim
  have hMapEq : inclN = zMap := (adj.homEquiv BoolF2Vec KN).symm.injective hEq
  have hval : true = false :=
    congrFun (congrFun (congrArg (fun m => m.toFun (true : BoolF2Vec.Carrier)) hMapEq) N) ⟨rfl⟩
  exact Bool.false_ne_true hval.symm

private def AbFailFiber : Bool → SmallCat.{1, 0}
  | false => FinSuppF2Cat
  | true => F2VecCat

private def AbFailPullback : {K L : Bool} → TwoBaseHom K L → CatFunctor (AbFailFiber K) (AbFailFiber L)
  | false, false, _ => CatFunctor.id FinSuppF2Cat
  | true, true, _ => CatFunctor.id F2VecCat
  | false, true, _ => forgetGradingFunctor
  | true, false, p => p.elim

private def AbFailFibered : FiberedCat.{0, 0, 1, 0} TwoBase where
  fiber := AbFailFiber
  pullback := AbFailPullback
  pullback_id := fun K =>
    match K with
    | false =>
      { hom := { app := fun x => FinSuppF2Cat.id x, naturality := fun _ => rfl }
        inv := { app := fun x => FinSuppF2Cat.id x, naturality := fun _ => rfl }
        inv_hom_id := fun _ => rfl
        hom_inv_id := fun _ => rfl }
    | true =>
      { hom := { app := fun x => F2VecCat.id x, naturality := fun _ => rfl }
        inv := { app := fun x => F2VecCat.id x, naturality := fun _ => rfl }
        inv_hom_id := fun _ => rfl
        hom_inv_id := fun _ => rfl }
  pullback_comp := fun {K L M} v u =>
    { hom :=
        { app := fun x => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim | exact (AbFailFiber _).id _
          naturality := fun f => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim | rfl }
      inv :=
        { app := fun x => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim | exact (AbFailFiber _).id _
          naturality := fun f => by
            cases K <;> cases L <;> cases M <;>
              first | exact u.elim | exact v.elim | rfl }
      inv_hom_id := fun x => by
        cases K <;> cases L <;> cases M <;>
          first | exact u.elim | exact v.elim | rfl
      hom_inv_id := fun x => by
        cases K <;> cases L <;> cases M <;>
          first | exact u.elim | exact v.elim | rfl }

private lemma part6 :
    ∃ (B : SmallCat.{0, 0}) (F : MorphClass B) (X : FiberedCat.{0, 0, 1, 0} B),
      (∃ (K L : B.Obj) (u : B.Hom K L), K ≠ L ∧ F.mem u) ∧
      (∀ b : B.Obj, HasExactZeroLimits (X.fiber b)) ∧
      (∀ {K L : B.Obj} (u : B.Hom K L),
        PreservesZeroObj (X.pullback u) ∧
        PreservesBinaryProducts (X.pullback u) ∧
        PreservesKernels (X.pullback u)) ∧
      ¬ HasRightPushforward X F ∧ ¬ HasLeftPushforward X F := by
  refine ⟨TwoBase, TwoBaseAll, AbFailFibered,
    ⟨false, true, PUnit.unit, Bool.false_ne_true, trivial⟩, ?_, ?_, ?_, ?_⟩
  · intro b
    cases b
    · exact finSupp_hasExactZeroLimits
    · exact f2vec_hasExactZeroLimits
  · intro K L u
    cases K <;> cases L
    · exact ⟨fun _ h => h, fun _ _ _ _ _ h => h, fun zC zD hzC hzD _ _ _ _ _ h => by
        rcases h with ⟨h1, h2⟩
        exact ⟨(isZeroMorph_eq_of_isZeroObj hzC hzD _).mp h1, fun w g hg =>
          h2 w g ((isZeroMorph_eq_of_isZeroObj hzC hzD _).mpr hg)⟩⟩
    · exact ⟨forgetGrading_preservesZero, forgetGrading_preservesProd, forgetGrading_preservesKer⟩
    · exact u.elim
    · exact ⟨fun _ h => h, fun _ _ _ _ _ h => h, fun zC zD hzC hzD _ _ _ _ _ h => by
        rcases h with ⟨h1, h2⟩
        exact ⟨(isZeroMorph_eq_of_isZeroObj hzC hzD _).mp h1, fun w g hg =>
          h2 w g ((isZeroMorph_eq_of_isZeroObj hzC hzD _).mpr hg)⟩⟩
  · intro hR
    rcases hR (K := false) (L := true) PUnit.unit trivial with ⟨R, ⟨adj⟩⟩
    exact forgetGrading_no_right_adjoint R adj
  · intro hL
    rcases hL (K := false) (L := true) PUnit.unit trivial with ⟨Lf, ⟨adj⟩⟩
    exact forgetGrading_no_left_adjoint Lf adj

end OMA.P_mo_282187

open OMA.S_mo_282187 OMA.P_mo_282187 in
theorem OMA.solution : type_of% @OMA.S_mo_282187.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
