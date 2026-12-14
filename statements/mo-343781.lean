import Mathlib

/-!
# Composition of prolongations of Γ-spaces

Source: https://mathoverflow.net/questions/343781
Asker: FKranhold
Credit: @evnsnclr

Does the composite of the two prolongations agree, via the canonical
comparison, with the prolongation of the Γ-space obtained by applying the
prolongation of T to each value of S?

The sentence defining Γᵒᵖ as finite based sets with based maps gives the
covariant skeleton with objects `ULift (Option (Fin n))` and basepoint `none`.
The universe lift only puts the finite sets in the same universe as the spaces.
The opening sentence uses Top_* throughout. Following the asker's coend
convention at https://mathoverflow.net/questions/390900/enriched-coends-which-preserve-equivalences,
where Top is specified to be compactly generated weak Hausdorff, we use
pointed spaces in that category and based continuous maps. Finite based
sets have the discrete topology. Weak Hausdorffness is expressed by the
closed equalizer test on compact Hausdorff probes, equivalently the
closed diagonal in the compactly generated square.

For the displayed wedge, smash and coend, compact generation of the
ordinary sum of products implements the coproduct of compactly generated
products. The quotient identifies representatives with equal images under
every continuous map to a compactly generated weak Hausdorff space that
respects the displayed identifications and the smash basepoints. With the
quotient topology this gives the coend in the specified category.
Precomposition on tuples and the functor action on coefficients give the
two sides of the displayed relation. The arity zero summand is included,
and S and T range over the Γ-spaces in the opening sentence. The final
sentence describes the displayed prolongation as a left Kan extension
along the inclusion of finite based sets. Its value at 0₊ is a point by
the smash formula, and an extension along this fully faithful inclusion
agrees with the original functor at 0₊. Thus Γ-spaces are taken to be
reduced, as in the convention in Lydakis cited in the thread.

The final two questions express the same comparison. Its formula on
representatives specifies the canonical map, so the componentwise homeomorphism
condition tests the comparison itself.

Finite discrete control: for reduced linearization over the two-element field
as S and the representable at 2₊ as T, enumerated the coend identifications
through arity three and evaluated the comparison for inputs 0₊, 1₊ and 2₊.
The source and target had respectively 1, 4 and 16 classes on each side,
and the comparison was bijective in all three cases. On these inputs every representative reduces
to the summand indexed by the input itself, via its tuple.
-/

namespace OMA.S_mo_343781

open CategoryTheory
open scoped Topology

universe u

def WeakHausdorff (A : Type u) [TopologicalSpace A] : Prop :=
  ∀ (K : CompHaus.{u}) (f g : C(K, A)), IsClosed {k | f k = g k}

abbrev continuousProbeToGenerated {B : Type u} [TopologicalSpace B]
    (K : CompHaus.{u}) (f : C(K, B)) :
    Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} B] f := by
  let I := (L : CompHaus.{u}) × C(L, B)
  let A : I → Type u := fun i => i.fst
  let i : I := ⟨K, f⟩
  have hj := @continuous_sigmaMk I A (fun i => i.fst.toTop.str) i
  let eval : Sigma A → B := fun p => p.1.snd p.2
  have he : Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} B] eval :=
    continuous_coinduced_rng
  letI : TopologicalSpace B := TopologicalSpace.compactlyGenerated.{u} B
  exact he.comp hj

abbrev continuousToGenerated {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [CompactlyGeneratedSpace A] {f : A → B} (hf : Continuous f) :
    Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} B] f :=
  continuous_from_uCompactlyGeneratedSpace (tY := TopologicalSpace.compactlyGenerated.{u} B)
    f fun K g =>
    continuousProbeToGenerated K ⟨f ∘ g, hf.comp g.continuous⟩

abbrev compactlyGeneratedTopology {A : Type u} [tA : TopologicalSpace A] :
    @CompactlyGeneratedSpace A (TopologicalSpace.compactlyGenerated.{u} A) := by
  refine uCompactlyGeneratedSpace_of_continuous_maps
    (t := TopologicalSpace.compactlyGenerated.{u} A) ?_
  intro B tB f h
  refine continuous_from_compactlyGenerated (t := tB) f ?_
  intro K g
  exact h K (@ContinuousMap.mk K A inferInstance (TopologicalSpace.compactlyGenerated.{u} A)
    (@ContinuousMap.toFun K A inferInstance tA g) (@continuousProbeToGenerated A tA K g))

structure BasedSpace where
  carrier : Type u
  topology : TopologicalSpace carrier
  point : carrier
  generated : @CompactlyGeneratedSpace carrier topology
  weakHausdorff : @WeakHausdorff carrier topology

instance (X : BasedSpace.{u}) : TopologicalSpace X.carrier := X.topology

instance (X : BasedSpace.{u}) : CompactlyGeneratedSpace X.carrier := X.generated

structure BasedMap (X Y : BasedSpace.{u}) where
  toFun : X.carrier → Y.carrier
  continuous_toFun : Continuous toFun
  map_point : toFun X.point = Y.point

instance {X Y : BasedSpace.{u}} : CoeFun (BasedMap X Y)
    (fun _ => X.carrier → Y.carrier) := ⟨BasedMap.toFun⟩

abbrev BasedMap.ext {X Y : BasedSpace.{u}} {f g : BasedMap X Y}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category BasedSpace.{u} where
  Hom := BasedMap
  id X := ⟨id, continuous_id, rfl⟩
  comp f g := ⟨g ∘ f, g.continuous_toFun.comp f.continuous_toFun,
    by change g (f _) = _; rw [f.map_point, g.map_point]⟩

def finiteBased (n : ℕ) : BasedSpace.{u} where
  carrier := ULift.{u} (Option (Fin n))
  topology := ⊥
  point := ⟨none⟩
  generated := by
    letI : TopologicalSpace (ULift.{u} (Option (Fin n))) := ⊥
    letI : DiscreteTopology (ULift.{u} (Option (Fin n))) := ⟨rfl⟩
    infer_instance
  weakHausdorff := by
    letI : TopologicalSpace (ULift.{u} (Option (Fin n))) := ⊥
    letI : DiscreteTopology (ULift.{u} (Option (Fin n))) := ⟨rfl⟩
    intro K f g
    exact isClosed_eq f.continuous g.continuous

abbrev Gamma := InducedCategory BasedSpace finiteBased.{u}

abbrev zeroArity : Gamma.{u} := (0 : ℕ)

abbrev inclusion : Gamma.{u} ⥤ BasedSpace.{u} := inducedFunctor finiteBased.{u}

abbrev Tuple (n : Gamma.{u}) (X : BasedSpace.{u}) :=
  inclusion.obj n ⟶ X

instance {X Y : BasedSpace.{u}} : TopologicalSpace (X ⟶ Y) :=
  TopologicalSpace.induced (fun f : X ⟶ Y => f.toFun) inferInstance

def constantTuple (n : Gamma.{u}) (X : BasedSpace.{u}) : Tuple n X :=
  ⟨fun _ => X.point, continuous_const, rfl⟩

abbrev compConstantTuple (n : Gamma.{u}) {X Y : BasedSpace.{u}} (g : X ⟶ Y) :
    constantTuple n X ≫ g = constantTuple n Y := by
  change BasedMap.mk (fun _ => g.toFun X.point) _ _ = BasedMap.mk (fun _ => Y.point) _ _
  simp only [g.map_point]

abbrev Representatives (F : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}) :=
  Σ n : Gamma.{u}, (F.obj n).carrier × Tuple n X

def baseRepresentative (F : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}) :
    Representatives F X :=
  ⟨zeroArity, (F.obj zeroArity).point, constantTuple zeroArity X⟩

inductive CoendRelation (F : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}) :
    Representatives F X → Representatives F X → Prop
  | collapseCoefficient (n : Gamma.{u}) (x : Tuple n X) :
      CoendRelation F X ⟨n, (F.obj n).point, x⟩ (baseRepresentative F X)
  | collapseTuple (n : Gamma.{u}) (a : (F.obj n).carrier) :
      CoendRelation F X ⟨n, a, constantTuple n X⟩ (baseRepresentative F X)
  | reindex {m n : Gamma.{u}} (f : m ⟶ n) (a : (F.obj m).carrier)
      (x : Tuple n X) :
      CoendRelation F X ⟨n, (F.map f).toFun a, x⟩ ⟨m, a, inclusion.map f ≫ x⟩

abbrev representativesTopology (F : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}) :
    TopologicalSpace (Representatives F X) :=
  TopologicalSpace.compactlyGenerated.{u} (Representatives F X)

structure CoendTest (F : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}) where
  target : BasedSpace.{u}
  toFun : Representatives F X → target.carrier
  continuous_toFun : Continuous[representativesTopology F X, inferInstance] toFun
  respects : ∀ {p q}, CoendRelation F X p q → toFun p = toFun q

def coendSetoid (F : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}) :
    Setoid (Representatives F X) where
  r p q := ∀ t : CoendTest F X, t.toFun p = t.toFun q
  iseqv := ⟨fun _ _ => rfl, fun h t => (h t).symm, fun h k t => (h t).trans (k t)⟩

abbrev coendTopology (F : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}) :
    TopologicalSpace (Quotient (coendSetoid F X)) :=
  TopologicalSpace.coinduced (Quotient.mk (coendSetoid F X)) (representativesTopology F X)

def CoendTest.descend {F : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (t : CoendTest F X) : Quotient (coendSetoid F X) → t.target.carrier :=
  Quotient.lift (s := coendSetoid F X) t.toFun fun _ _ h => h t

abbrev CoendTest.continuous_descend {F : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (t : CoendTest F X) : Continuous[coendTopology F X, inferInstance] t.descend := by
  letI : TopologicalSpace (Representatives F X) := representativesTopology F X
  exact t.continuous_toFun.quotient_lift _

def prolongObj (F : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}) :
    BasedSpace.{u} where
  carrier := Quotient (coendSetoid F X)
  topology := coendTopology F X
  point := Quotient.mk (coendSetoid F X) (baseRepresentative F X)
  generated := by
    have generated := compactlyGeneratedTopology (A := Representatives F X)
    letI : TopologicalSpace (Representatives F X) := representativesTopology F X
    letI : CompactlyGeneratedSpace (Representatives F X) := generated
    exact (inferInstance : CompactlyGeneratedSpace (Quotient (coendSetoid F X)))
  weakHausdorff := by
    letI : TopologicalSpace (Quotient (coendSetoid F X)) := coendTopology F X
    intro K f g
    have separates (p q : Quotient (coendSetoid F X)) :
        p = q ↔ ∀ t : CoendTest F X, t.descend p = t.descend q := by
      induction p using Quotient.inductionOn with
      | _ p =>
        induction q using Quotient.inductionOn with
        | _ q =>
          change Quotient.mk (coendSetoid F X) p = Quotient.mk (coendSetoid F X) q ↔
            (coendSetoid F X).r p q
          exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
    have h :
        {k | f k = g k} = ⋂ t : CoendTest F X, {k | t.descend (f k) = t.descend (g k)} := by
      ext k
      simpa only [Set.mem_ofPred_eq, Set.mem_iInter] using separates (f k) (g k)
    rw [h]
    exact isClosed_iInter fun t => t.target.weakHausdorff K
      ⟨t.descend ∘ f, t.continuous_descend.comp f.continuous⟩
      ⟨t.descend ∘ g, t.continuous_descend.comp g.continuous⟩

def coendClass {F : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (n : Gamma.{u}) (a : (F.obj n).carrier) (x : Tuple n X) :
    (prolongObj F X).carrier :=
  Quotient.mk (coendSetoid F X) ⟨n, a, x⟩

def mapRepresentative {F : Gamma.{u} ⥤ BasedSpace.{u}} {X Y : BasedSpace.{u}}
    (g : X ⟶ Y) (p : Representatives F X) : Representatives F Y :=
  ⟨p.1, p.2.1, p.2.2 ≫ g⟩

abbrev mapRepresentative_continuous {F : Gamma.{u} ⥤ BasedSpace.{u}} {X Y : BasedSpace.{u}}
    (g : X ⟶ Y) :
    Continuous[representativesTopology F X, representativesTopology F Y]
      (mapRepresentative (F := F) g) := by
  have h : Continuous (mapRepresentative (F := F) g) := by
    apply continuous_sigma
    intro n
    apply continuous_sigmaMk.comp
    change Continuous (fun a : (F.obj n).carrier × Tuple n X =>
      (a.1, (a.2 ≫ g : Tuple n Y)))
    apply continuous_fst.prodMk
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro i
    exact g.continuous_toFun.comp
      ((continuous_apply i).comp (continuous_induced_dom.comp continuous_snd))
  refine continuous_from_compactlyGenerated (t := representativesTopology F Y) _ ?_
  intro K f
  exact continuousProbeToGenerated K ⟨_, h.comp f.continuous⟩

abbrev mapRepresentative_respects {F : Gamma.{u} ⥤ BasedSpace.{u}} {X Y : BasedSpace.{u}}
    (g : X ⟶ Y) {p q : Representatives F X} (h : CoendRelation F X p q) :
    CoendRelation F Y (mapRepresentative g p) (mapRepresentative g q) := by
  cases h with
  | collapseCoefficient n x =>
    change CoendRelation F Y ⟨n, (F.obj n).point, x ≫ g⟩
      ⟨zeroArity, (F.obj zeroArity).point, constantTuple zeroArity X ≫ g⟩
    rw [compConstantTuple]
    exact CoendRelation.collapseCoefficient n (x ≫ g)
  | collapseTuple n a =>
    change CoendRelation F Y ⟨n, a, constantTuple n X ≫ g⟩
      ⟨zeroArity, (F.obj zeroArity).point, constantTuple zeroArity X ≫ g⟩
    rw [compConstantTuple, compConstantTuple]
    exact CoendRelation.collapseTuple n a
  | reindex f a x =>
    exact CoendRelation.reindex f a (x ≫ g)

def prolongMap (F : Gamma.{u} ⥤ BasedSpace.{u}) {X Y : BasedSpace.{u}}
    (g : X ⟶ Y) : prolongObj F X ⟶ prolongObj F Y where
  toFun := Quotient.map (mapRepresentative g) (by
    intro p q h t
    letI : TopologicalSpace (Representatives F X) := representativesTopology F X
    letI : TopologicalSpace (Representatives F Y) := representativesTopology F Y
    exact h ⟨t.target, t.toFun ∘ mapRepresentative g,
      t.continuous_toFun.comp (mapRepresentative_continuous g),
      fun r => t.respects (mapRepresentative_respects g r)⟩)
  continuous_toFun := by
    letI : TopologicalSpace (Representatives F X) := representativesTopology F X
    letI : TopologicalSpace (Representatives F Y) := representativesTopology F Y
    exact (mapRepresentative_continuous g).quotient_map' _
  map_point := by
    change coendClass (F := F) zeroArity (F.obj zeroArity).point
      (constantTuple zeroArity X ≫ g) = _
    rw [compConstantTuple]
    rfl

def prolong (F : Gamma.{u} ⥤ BasedSpace.{u}) : BasedSpace.{u} ⥤ BasedSpace.{u} where
  obj := prolongObj F
  map := prolongMap F
  map_id X := by
    apply BasedMap.ext
    funext q
    induction q using Quotient.inductionOn
    rfl
  map_comp f g := by
    apply BasedMap.ext
    funext q
    induction q using Quotient.inductionOn
    rfl

def compositeRestriction (S T : Gamma.{u} ⥤ BasedSpace.{u}) :
    Gamma.{u} ⥤ BasedSpace.{u} :=
  S ⋙ prolong T

def evaluateTuple (S : Gamma.{u} ⥤ BasedSpace.{u}) {X : BasedSpace.{u}}
    {n : Gamma.{u}} (x : Tuple n X) : S.obj n ⟶ prolongObj S X where
  toFun := fun a => coendClass n a x
  continuous_toFun := by
    have h : Continuous (fun a : (S.obj n).carrier => (⟨n, a, x⟩ : Representatives S X)) :=
      continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)
    have hGenerated := continuousToGenerated h
    letI : TopologicalSpace (Representatives S X) := representativesTopology S X
    exact continuous_quotient_mk'.comp hGenerated
  map_point := Quotient.sound (fun t => t.respects (CoendRelation.collapseCoefficient n x))

theorem main :
    ∀ (S T : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}),
    Subsingleton (S.obj zeroArity).carrier → Subsingleton (T.obj zeroArity).carrier →
    ∃ e : (prolongObj (compositeRestriction S T) X).carrier ≃ₜ
        (prolongObj T (prolongObj S X)).carrier,
      e (prolongObj (compositeRestriction S T) X).point =
        (prolongObj T (prolongObj S X)).point ∧
      ∀ (n : Gamma.{u}) (a : ((compositeRestriction S T).obj n).carrier) (x : Tuple n X),
        e (coendClass (F := compositeRestriction S T) n a x) =
          (prolongMap T (evaluateTuple S x)).toFun a := by
  sorry

end OMA.S_mo_343781
