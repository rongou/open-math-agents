import OMAStatements.S_mo_343781

open CategoryTheory Filter Topology
open scoped Topology
open OMA.S_mo_343781

universe u

noncomputable section

namespace OMA.GammaComposition

/- Crux.
For every universe u, S T : Gamma.{u} ⥤ BasedSpace.{u}, X : BasedSpace.{u},
m : Gamma.{u}, b : (T.obj m).carrier, p : Fin m → Representatives S X,
n : Gamma.{u}, x : Tuple n X, and f : ∀ i : Fin m, (p i).1 ⟶ n,
if ∀ i : Fin m, inclusion.map (f i) ≫ x = (p i).2.2, then
  flatten S T X m b p =
    coendClass (F := compositeRestriction S T) n
      (coendClass m b (finiteTuple m (S.obj n)
        (fun i => (S.map (f i)).toFun (p i).2.1))) x.
The definition of flatten uses the disjoint union of the nonbasepoint
coordinates of the p i as the common arity, with their basepoints identified.
-/

def coord (n : Gamma.{u}) (i : Fin n) : (finiteBased n).carrier := ⟨some i⟩

def finiteTuple (n : Gamma.{u}) (Y : BasedSpace.{u}) (f : Fin n → Y.carrier) :
    Tuple n Y where
  toFun z := z.down.elim Y.point f
  continuous_toFun := by
    have : DiscreteTopology (inclusion.obj n).carrier := ⟨rfl⟩
    exact continuous_of_discreteTopology
  map_point := rfl

theorem tuple_ext {n : Gamma.{u}} {Y : BasedSpace.{u}} {x y : Tuple n Y}
    (h : ∀ i : Fin n, x.toFun (coord n i) = y.toFun (coord n i)) : x = y := by
  apply BasedMap.ext
  funext ⟨z⟩
  cases z with
  | none => exact x.map_point.trans y.map_point.symm
  | some i => exact h i

theorem coend_eq {F : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {p q : Representatives F X} (h : CoendRelation F X p q) :
    (Quotient.mk (coendSetoid F X) p : (prolongObj F X).carrier) = Quotient.mk _ q :=
  Quotient.sound (fun t => t.respects h)

theorem coend_reindex {F : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m n : Gamma.{u}} (f : m ⟶ n) (a : (F.obj m).carrier) (x : Tuple n X) :
    coendClass n ((F.map f).toFun a) x = coendClass m a (inclusion.map f ≫ x) :=
  coend_eq (CoendRelation.reindex f a x)

def joinedArity {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m : Gamma.{u}} (p : Fin m → Representatives S X) : Gamma.{u} :=
  Fintype.card (Σ i, Fin (p i).1)

def joinedIndex {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m : Gamma.{u}} (p : Fin m → Representatives S X) :
    (Σ i, Fin (p i).1) ≃ Fin (joinedArity p) :=
  Fintype.equivFin _

def joinedInclusion {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m : Gamma.{u}} (p : Fin m → Representatives S X) (i : Fin m) :
    (p i).1 ⟶ joinedArity p :=
  InducedCategory.homMk (finiteTuple _ (finiteBased (joinedArity p))
    (fun j => coord _ (joinedIndex p ⟨i, j⟩)))

def joinedTuple {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m : Gamma.{u}} (p : Fin m → Representatives S X) : Tuple (joinedArity p) X :=
  finiteTuple _ X (fun j =>
    let s := (joinedIndex p).symm j
    (p s.1).2.2.toFun (coord _ s.2))

def joinedMap {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m n : Gamma.{u}} (p : Fin m → Representatives S X)
    (f : ∀ i : Fin m, (p i).1 ⟶ n) : joinedArity p ⟶ n :=
  InducedCategory.homMk (finiteTuple _ (finiteBased n) (fun j =>
    let s := (joinedIndex p).symm j
    (inclusion.map (f s.1)).toFun (coord _ s.2)))

theorem joinedInclusion_comp {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m n : Gamma.{u}} (p : Fin m → Representatives S X)
    (f : ∀ i : Fin m, (p i).1 ⟶ n) (i : Fin m) :
    joinedInclusion p i ≫ joinedMap p f = f i := by
  apply inclusion.map_injective
  apply tuple_ext
  intro j
  change (inclusion.map (f ((joinedIndex p).symm (joinedIndex p ⟨i,j⟩)).1)).toFun
    (coord _ ((joinedIndex p).symm (joinedIndex p ⟨i,j⟩)).2) = _
  rw [Equiv.symm_apply_apply]

theorem joinedMap_comp {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m n : Gamma.{u}} (p : Fin m → Representatives S X)
    (f : ∀ i : Fin m, (p i).1 ⟶ n) (x : Tuple n X)
    (h : ∀ i : Fin m, inclusion.map (f i) ≫ x = (p i).2.2) :
    inclusion.map (joinedMap p f) ≫ x = joinedTuple p := by
  apply tuple_ext
  intro j
  let s := (joinedIndex p).symm j
  exact congrArg (fun y : Tuple (p s.1).1 X => y.toFun (coord _ s.2)) (h s.1)

theorem joinedInclusion_tuple {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m : Gamma.{u}} (p : Fin m → Representatives S X) (i : Fin m) :
    inclusion.map (joinedInclusion p i) ≫ joinedTuple p = (p i).2.2 := by
  apply tuple_ext
  intro j
  change (p ((joinedIndex p).symm (joinedIndex p ⟨i,j⟩)).1).2.2.toFun
    (coord _ ((joinedIndex p).symm (joinedIndex p ⟨i,j⟩)).2) = _
  rw [Equiv.symm_apply_apply]

def flatten (S T : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u})
    (m : Gamma.{u}) (b : (T.obj m).carrier) (p : Fin m → Representatives S X) :
    (prolongObj (compositeRestriction S T) X).carrier :=
  coendClass (joinedArity p)
    (coendClass m b (finiteTuple _ _ (fun i =>
      (S.map (joinedInclusion p i)).toFun (p i).2.1))) (joinedTuple p)

theorem flatten_at (S T : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u})
    (m : Gamma.{u}) (b : (T.obj m).carrier) (p : Fin m → Representatives S X)
    (n : Gamma.{u}) (x : Tuple n X) (f : ∀ i : Fin m, (p i).1 ⟶ n)
    (h : ∀ i : Fin m, inclusion.map (f i) ≫ x = (p i).2.2) :
    flatten S T X m b p =
    coendClass (F := compositeRestriction S T) n
      (coendClass m b (finiteTuple _ _ (fun i => (S.map (f i)).toFun (p i).2.1))) x := by
  let y : Tuple m (S.obj (joinedArity p)) := finiteTuple _ _ (fun i =>
    (S.map (joinedInclusion p i)).toFun (p i).2.1)
  have hy : y ≫ S.map (joinedMap p f) =
      finiteTuple _ _ (fun i => (S.map (f i)).toFun (p i).2.1) := by
    apply tuple_ext
    intro i
    change (S.map (joinedMap p f)).toFun
        ((S.map (joinedInclusion p i)).toFun (p i).2.1) =
      (S.map (f i)).toFun (p i).2.1
    refine Eq.trans ?_ (congrArg (fun k => (S.map k).toFun (p i).2.1)
      (joinedInclusion_comp p f i))
    rw [S.map_comp]
    rfl
  have hr := coend_reindex (F := compositeRestriction S T) (joinedMap p f)
    (coendClass (F := T) m b y) x
  rw [joinedMap_comp p f x h] at hr
  change coendClass (F := compositeRestriction S T) n
      (coendClass m b (y ≫ S.map (joinedMap p f))) x = flatten S T X m b p at hr
  rw [hy] at hr
  exact hr.symm

theorem map_comp_eval (S : Gamma.{u} ⥤ BasedSpace.{u}) {l m n : Gamma.{u}}
    (f : l ⟶ m) (g : m ⟶ n) (a : (S.obj l).carrier) :
    (S.map (f ≫ g)).toFun a = (S.map g).toFun ((S.map f).toFun a) := by
  rw [S.map_comp]
  rfl

theorem map_id_eval (S : Gamma.{u} ⥤ BasedSpace.{u}) (n : Gamma.{u})
    (a : (S.obj n).carrier) : (S.map (𝟙 n)).toFun a = a := by
  rw [S.map_id]
  rfl

def zeroMap (n m : Gamma.{u}) : n ⟶ m :=
  InducedCategory.homMk (constantTuple n (finiteBased m))

theorem zeroMap_comp {n m : Gamma.{u}} {X : BasedSpace.{u}} (x : Tuple m X) :
    inclusion.map (zeroMap n m) ≫ x = constantTuple n X :=
  compConstantTuple n x

def commonStage {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (p q : Representatives S X) : Prop :=
  ∃ (n : Gamma.{u}) (x : Tuple n X) (f : p.1 ⟶ n) (g : q.1 ⟶ n),
    inclusion.map f ≫ x = p.2.2 ∧ inclusion.map g ≫ x = q.2.2 ∧
      (S.map f).toFun p.2.1 = (S.map g).toFun q.2.1

theorem commonStage_refl {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (p : Representatives S X) : commonStage p p := by
  refine ⟨p.1, p.2.2, 𝟙 _, 𝟙 _, ?_, ?_, rfl⟩ <;> simp

theorem commonStage_of_relation {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (hS : Subsingleton (S.obj zeroArity).carrier)
    {p q : Representatives S X} (h : CoendRelation S X p q) : commonStage p q := by
  cases h with
  | collapseCoefficient n x =>
    refine ⟨n, x, 𝟙 _, zeroMap _ _, ?_, zeroMap_comp x, ?_⟩
    · simp
    · exact ((S.map (𝟙 n)).map_point).trans ((S.map (zeroMap zeroArity n)).map_point).symm
  | collapseTuple n a =>
    refine ⟨zeroArity, constantTuple zeroArity X, zeroMap _ _, 𝟙 _, zeroMap_comp _, ?_, ?_⟩
    · change inclusion.map (𝟙 zeroArity) ≫ constantTuple zeroArity X = _
      simp [baseRepresentative]
    · exact hS.elim _ _
  | reindex f a x =>
    exact ⟨_, x, 𝟙 _, f, by simp, rfl, map_id_eval S _ _⟩

theorem flatten_commonStages {S T : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m : Gamma.{u}} (b : (T.obj m).carrier) (p q : Fin m → Representatives S X)
    (h : ∀ i, commonStage (p i) (q i)) : flatten S T X m b p = flatten S T X m b q := by
  choose n x f g hf hg he using h
  let r : Fin m → Representatives S X := fun i => ⟨n i, (S.obj (n i)).point, x i⟩
  let j : ∀ i, n i ⟶ joinedArity r := joinedInclusion r
  have hj (i : Fin m) : inclusion.map (j i) ≫ joinedTuple r = x i :=
    joinedInclusion_tuple r i
  have hfp (i : Fin m) : inclusion.map (f i ≫ j i) ≫ joinedTuple r = (p i).2.2 := by
    rw [inclusion.map_comp, Category.assoc, hj, hf]
  have hgq (i : Fin m) : inclusion.map (g i ≫ j i) ≫ joinedTuple r = (q i).2.2 := by
    rw [inclusion.map_comp, Category.assoc, hj, hg]
  rw [flatten_at S T X m b p _ (joinedTuple r) _ hfp,
    flatten_at S T X m b q _ (joinedTuple r) _ hgq]
  congr 2
  apply tuple_ext
  intro i
  change (S.map (f i ≫ j i)).toFun (p i).2.1 = (S.map (g i ≫ j i)).toFun (q i).2.1
  rw [map_comp_eval, map_comp_eval, he]

theorem tuple_comp_coords {m : Gamma.{u}} {X Y : BasedSpace.{u}}
    (x : Tuple m X) (g : X ⟶ Y) :
    x ≫ g = finiteTuple m Y (fun i => g.toFun (x.toFun (coord m i))) :=
  tuple_ext (fun _ => rfl)

theorem flatten_uniform {S T : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m n : Gamma.{u}} (b : (T.obj m).carrier) (x : Tuple n X) (y : Tuple m (S.obj n)) :
    flatten S T X m b (fun i => ⟨n, y.toFun (coord m i), x⟩) =
      coendClass (F := compositeRestriction S T) n (coendClass m b y) x := by
  rw [flatten_at S T X m b _ n x (fun _ => 𝟙 n) (fun _ => by simp)]
  simp only [map_id_eval]
  have hy : finiteTuple m (S.obj n) (fun i => y.toFun (coord m i)) = y :=
    tuple_ext (fun _ => rfl)
  rw [hy]

theorem flatten_factor_tuple {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (m : Gamma.{u}) (p : Fin m → Representatives S X) :
    finiteTuple m (prolongObj S X) (fun i => Quotient.mk (coendSetoid S X) (p i)) =
    finiteTuple m (S.obj (joinedArity p))
      (fun i => (S.map (joinedInclusion p i)).toFun (p i).2.1) ≫
        evaluateTuple S (joinedTuple p) := by
  apply tuple_ext
  intro i
  change _ = coendClass (joinedArity p)
    ((S.map (joinedInclusion p i)).toFun (p i).2.1) (joinedTuple p)
  rw [coend_reindex (joinedInclusion p i), joinedInclusion_tuple]
  change Quotient.mk (coendSetoid S X) (p i) = _
  rfl


theorem continuous_probes_pair {A B Z : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Z] [CompactlyGeneratedSpace A]
    [LocallyCompactSpace B] [CompactSpace B] [T2Space B]
    (g : A × B → Z)
    (h : ∀ (K : CompHaus.{u}) (a : C(K, A)) (b : C(K, B)),
      Continuous (fun k => g (a k, b k))) : Continuous g := by
  let K := CompHaus.of B
  let G (a : A) : C(B, Z) := ⟨fun b => g (a, b),
    h K ⟨_, continuous_const⟩ ⟨_, continuous_id⟩⟩
  have hG : Continuous G := by
    apply continuous_from_uCompactlyGeneratedSpace
    intro L a
    have hh : Continuous (fun p : L × B => g (a p.1, p.2)) :=
      h (CompHaus.of (L × B)) ⟨_, a.continuous.comp continuous_fst⟩
        ⟨_, continuous_snd⟩
    exact (ContinuousMap.curry ⟨_, hh⟩).continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩

-- Fix the second probe on its compact Hausdorff domain and descend along
-- the product of the quotient map with the identity on that domain.
theorem quotient_pair_probes {A Q B Z : Type u} [TopologicalSpace A]
    [TopologicalSpace Q] [TopologicalSpace B] [TopologicalSpace Z]
    [CompactlyGeneratedSpace A] {q : A → Q} (hq : IsQuotientMap q)
    (g : Q × B → Z)
    (h : ∀ (K : CompHaus.{u}) (a : C(K, A)) (b : C(K, B)),
      Continuous (fun k => g (q (a k), b k))) :
    ∀ (K : CompHaus.{u}) (a : C(K, Q)) (b : C(K, B)),
      Continuous (fun k => g (a k, b k)) := by
  intro K a b
  have : CompactSpace K := K.is_compact
  have : T2Space K := K.is_hausdorff
  have : R1Space (↥K) := @T2Space.r1Space _ _ K.is_hausdorff
  have : WeaklyLocallyCompactSpace (↥K) := ⟨fun _ => ⟨Set.univ, isCompact_univ, univ_mem⟩⟩
  have : LocallyCompactSpace (↥K) := WeaklyLocallyCompactSpace.locallyCompactSpace
  let gK : Q × K → Z := fun p => g (p.1, b p.2)
  have hh : Continuous (fun p : A × K => gK (q p.1, p.2)) := by
    apply continuous_probes_pair
    intro L a' b'
    exact h L a' ⟨_, b.continuous.comp b'.continuous⟩
  exact (hq.continuous_lift_prod_left hh).comp (a.continuous.prodMk continuous_id)

theorem quotient_fin_probes {A Q Z : Type u} [TopologicalSpace A]
    [TopologicalSpace Q] [TopologicalSpace Z] [CompactlyGeneratedSpace A]
    {q : A → Q} (hq : IsQuotientMap q) (n : ℕ) :
    ∀ {B : Type u} [TopologicalSpace B] (g : B → (Fin n → Q) → Z),
    (∀ (K : CompHaus.{u}) (b : C(K, B)) (a : Fin n → C(K, A)),
      Continuous (fun k => g (b k) (fun i => q (a i k)))) →
    ∀ (K : CompHaus.{u}) (b : C(K, B)) (a : Fin n → C(K, Q)),
      Continuous (fun k => g (b k) (fun i => a i k)) := by
  induction n with
  | zero =>
    intro B _ g h K b a
    convert h K b Fin.elim0 using 1
    funext k
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    intro B _ g h
    have htail (K : CompHaus.{u}) (ba : C(K, B × A)) (as : Fin n → C(K, Q)) :
        Continuous (fun k => g (ba k).1 (Fin.cons (q (ba k).2) (fun i => as i k))) := by
      apply ih (fun ba tail => g ba.1 (Fin.cons (q ba.2) tail)) _ K ba as
      intro L ba' as'
      let a0 : C(L, A) := ⟨_, continuous_snd.comp ba'.continuous⟩
      have h' := h L ⟨_, continuous_fst.comp ba'.continuous⟩ (Fin.cons a0 as')
      convert h' using 1
      funext k
      congr 1
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [a0]
    let G : Q × (B × (Fin n → Q)) → Z := fun p => g p.2.1 (Fin.cons p.1 p.2.2)
    have hG := quotient_pair_probes hq G (by
      intro K a b
      exact htail K ⟨_, (continuous_fst.comp b.continuous).prodMk a.continuous⟩
        (fun i => ⟨_, (continuous_apply i).comp (continuous_snd.comp b.continuous)⟩))
    intro K b a
    have href := hG K (a 0)
      ⟨fun k => (b k, fun i => a i.succ k),
        b.continuous.prodMk (continuous_pi (fun i => (a i.succ).continuous))⟩
    convert href using 1
    funext k
    exact congrArg (g (b k)) (Fin.cons_self_tail (fun i : Fin (n + 1) => a i k)).symm

def sigmaPart {I : Type*} {A : I → Type*} (i : I) (d : A i) [DecidableEq I]
    (p : Sigma A) : A i :=
  if h : p.1 = i then h ▸ p.2 else d

theorem continuous_sigmaPart {I : Type*} {A : I → Type*} [∀ i, TopologicalSpace (A i)]
    (i : I) (d : A i) [DecidableEq I] : Continuous (sigmaPart i d) := by
  apply continuous_sigma
  intro j
  by_cases h : j = i
  · subst j
    simp only [sigmaPart]
    exact continuous_id
  · simpa [sigmaPart, h] using (continuous_const : Continuous (fun _ : A j => d))

theorem sigmaPart_mk {I : Type*} {A : I → Type*} (i : I) (d : A i) [DecidableEq I]
    (a : A i) : sigmaPart i d ⟨i, a⟩ = a := by
  simp [sigmaPart]

theorem continuous_compactlyGenerated_id {A : Type u} [TopologicalSpace A] :
    Continuous[TopologicalSpace.compactlyGenerated.{u} A, inferInstance] (id : A → A) :=
  continuous_from_compactlyGenerated id (fun _ g => g.continuous)

theorem continuous_coend_mk {F : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {K : CompHaus.{u}} {p : K → Representatives F X} (h : Continuous p) :
    Continuous[inferInstance, (prolongObj F X).topology]
      (fun k => Quotient.mk (coendSetoid F X) (p k)) := by
  have hp := continuousProbeToGenerated K ⟨p, h⟩
  have hq : Continuous[representativesTopology F X, (prolongObj F X).topology]
      (Quotient.mk (coendSetoid F X)) := continuous_coinduced_rng
  exact @Continuous.comp K _ _ _ (representativesTopology F X)
    (prolongObj F X).topology p _ hq hp

theorem continuous_stages {I J K Z : Type*} [Finite I] [DecidableEq J]
    {A : J → Type*} [∀ j, TopologicalSpace (A j)] [TopologicalSpace K] [TopologicalSpace Z]
    (d : ∀ j, A j) (p : I → C(K, Sigma A)) (g : K → (I → Sigma A) → Z)
    (h : ∀ (n : I → J) (a : ∀ i, C(K, A (n i))),
      Continuous (fun k => g k (fun i => ⟨n i, a i k⟩))) :
    Continuous (fun k => g k (fun i => p i k)) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  let n (i : I) := (p i k).1
  let a (i : I) : C(K, A (n i)) := ⟨_,
    (continuous_sigmaPart (n i) (d (n i))).comp (p i).continuous⟩
  have he : ∀ᶠ l in 𝓝 k, ∀ i, (p i l).1 = n i := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((isOpen_sigma_fst_preimage {n i}).preimage (p i).continuous).mem_nhds rfl
  apply (h n a).continuousAt.congr_of_eventuallyEq
  filter_upwards [he] with l hl
  congr 1
  funext i
  change p i l = (⟨n i, sigmaPart (n i) (d (n i)) (p i l)⟩ : Sigma A)
  cases hp : p i l with
  | mk j v =>
    have hj : j = n i := (congrArg Sigma.fst hp).symm.trans (hl i)
    subst j
    rw [sigmaPart_mk]


def quotientClass (F : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}) :
    Representatives F X → (prolongObj F X).carrier :=
  Quotient.mk (coendSetoid F X)

theorem quotientClass_map (F : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}) :
    @IsQuotientMap (Representatives F X) (prolongObj F X).carrier
      (representativesTopology F X) (prolongObj F X).topology (quotientClass F X) :=
  @isQuotientMap_quotient_mk' _ (representativesTopology F X) (coendSetoid F X)

theorem continuous_rep_probe {F : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {K : CompHaus.{u}}
    (p : @ContinuousMap K (Representatives F X) inferInstance (representativesTopology F X)) :
    Continuous (fun k => p k) :=
  @Continuous.comp K _ _ _ (representativesTopology F X) instTopologicalSpaceSigma
    (fun k => p k) id (@continuous_compactlyGenerated_id _ instTopologicalSpaceSigma)
    (@ContinuousMap.continuous_toFun K _ _ (representativesTopology F X) p)

theorem continuous_coendClass {F : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {n : Gamma.{u}} {K : CompHaus.{u}} {a : K → (F.obj n).carrier} {x : K → Tuple n X}
    (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun k => coendClass n (a k) (x k)) :=
  continuous_coend_mk (F := F) (X := X) (K := K)
    (continuous_sigmaMk.comp (ha.prodMk hx))

theorem continuous_coord {Y : BasedSpace.{u}} {n : Gamma.{u}} (j : (finiteBased n).carrier) :
    Continuous (fun x : Tuple n Y => x.toFun j) :=
  (continuous_apply j).comp continuous_induced_dom

theorem continuous_finiteTuple {Y : BasedSpace.{u}} {n : Gamma.{u}}
    {K : Type*} [TopologicalSpace K] {v : K → Fin n → Y.carrier}
    (hv : ∀ i, Continuous fun k => v k i) :
    Continuous (fun k => finiteTuple n Y (v k)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  rintro ⟨i⟩
  cases i with
  | none => exact continuous_const
  | some i => exact hv i

theorem continuous_assemble {S T : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m : Gamma.{u}} (K : CompHaus.{u}) (b : C(K, (T.obj m).carrier))
    (p : Fin m → C(K, Representatives S X)) :
    Continuous (fun k => flatten S T X m (b k) (fun i => p i k)) := by
  classical
  apply continuous_stages (fun n => ((S.obj n).point, constantTuple n X)) p
    (fun k a => flatten S T X m (b k) a)
  intro n q
  let r : Fin m → Representatives S X := fun i => ⟨n i, (S.obj (n i)).point, constantTuple _ X⟩
  let j : ∀ i, n i ⟶ joinedArity r := joinedInclusion r
  let x (k : K) : Tuple (joinedArity r) X := finiteTuple _ _ (fun v =>
    let s := (joinedIndex r).symm v
    (q s.1 k).2.toFun (coord _ s.2))
  have hx : Continuous x := by
    apply continuous_finiteTuple
    intro v
    let s := (joinedIndex r).symm v
    exact (continuous_coord (coord _ s.2)).comp (continuous_snd.comp (q s.1).continuous)
  let y (k : K) : Tuple m (S.obj (joinedArity r)) := finiteTuple _ _
    (fun i => (S.map (j i)).toFun (q i k).1)
  have hy : Continuous y := by
    apply continuous_finiteTuple
    intro i
    exact (S.map (j i)).continuous_toFun.comp (continuous_fst.comp (q i).continuous)
  have he (k : K) (i : Fin m) : inclusion.map (j i) ≫ x k = (q i k).2 := by
    apply tuple_ext
    intro v
    change (q ((joinedIndex r).symm (joinedIndex r ⟨i,v⟩)).1 k).2.toFun
      (coord _ ((joinedIndex r).symm (joinedIndex r ⟨i,v⟩)).2) = _
    rw [Equiv.symm_apply_apply]
  have heng : Continuous (fun k => coendClass (F := compositeRestriction S T)
      (joinedArity r) (coendClass m (b k) (y k)) (x k)) :=
    continuous_coendClass (continuous_coendClass b.continuous hy) hx
  convert heng using 1
  funext k
  exact flatten_at S T X m (b k) (fun i => ⟨n i, q i k⟩) _ (x k) j (he k)

theorem eval_continuous {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {n : Gamma.{u}} {K : CompHaus.{u}} {a : K → (S.obj n).carrier} {x : K → Tuple n X}
    (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun k => (evaluateTuple S (x k)).toFun (a k)) :=
  continuous_coendClass ha hx

theorem continuous_forward_stage {S T : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (n : Gamma.{u}) (K : CompHaus.{u}) (a : C(K, (prolongObj T (S.obj n)).carrier))
    (x : C(K, Tuple n X)) :
    Continuous (fun k => (prolongMap T (evaluateTuple S (x k))).toFun (a k)) := by
  classical
  let g : (prolongObj T (S.obj n)).carrier × Tuple n X → (prolongObj T (prolongObj S X)).carrier :=
    fun p => (prolongMap T (evaluateTuple S p.2)).toFun p.1
  refine @quotient_pair_probes (Representatives T (S.obj n)) _ _ _
    (representativesTopology T (S.obj n)) inferInstance inferInstance inferInstance
    (compactlyGeneratedTopology (A := Representatives T (S.obj n))) _
    (quotientClass_map T (S.obj n)) g ?_ K a x
  intro L b y
  let p : Unit → C(L, Representatives T (S.obj n)) := fun _ =>
    ⟨fun k => b k, continuous_rep_probe b⟩
  exact continuous_stages (fun m => ((T.obj m).point, constantTuple m (S.obj n))) p
    (fun k a => g (quotientClass T (S.obj n) (a ()), y k)) (by
      intro m c
      change Continuous (fun k => coendClass (F := T) (m ()) (c () k).1
        ((c () k).2 ≫ evaluateTuple S (y k)))
      apply continuous_coendClass (continuous_fst.comp (c ()).continuous)
      simp only [tuple_comp_coords]
      apply continuous_finiteTuple
      intro i
      exact eval_continuous ((continuous_coord (coord _ i)).comp
        (continuous_snd.comp (c ()).continuous)) y.continuous)

theorem coend_coeff_point {F : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (n : Gamma.{u}) (x : Tuple n X) :
    coendClass (F := F) n (F.obj n).point x = (prolongObj F X).point :=
  coend_eq (CoendRelation.collapseCoefficient n x)

theorem coend_tuple_point {F : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (n : Gamma.{u}) (a : (F.obj n).carrier) :
    coendClass n a (constantTuple n X) = (prolongObj F X).point :=
  coend_eq (CoendRelation.collapseTuple n a)

-- A slice in a single coordinate is itself a coend test. It therefore
-- descends through the full setoid defined by all the tests.
theorem flatten_update_eq {S T : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (hS : Subsingleton (S.obj zeroArity).carrier)
    {m : Gamma.{u}} (b : (T.obj m).carrier) (p : Fin m → Representatives S X)
    (i : Fin m) (q : Representatives S X) (h : quotientClass S X (p i) = quotientClass S X q) :
    flatten S T X m b p = flatten S T X m b (Function.update p i q) := by
  let test : CoendTest S X :=
    { target := prolongObj (compositeRestriction S T) X
      toFun := fun r => flatten S T X m b (Function.update p i r)
      continuous_toFun := by
        apply continuous_from_compactlyGenerated
        intro K z
        have hc (j : Fin m) : Continuous (fun k => Function.update p i (z k) j) := by
          by_cases hj : j = i
          · subst j
            simpa only [Function.update_self] using z.continuous
          · simpa only [Function.update_of_ne hj] using
              (continuous_const : Continuous (fun _ : K => p j))
        exact continuous_assemble K ⟨fun _ => b, continuous_const⟩ (fun j => ⟨_, hc j⟩)
      respects := by
        intro v w hvw
        apply flatten_commonStages
        intro j
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self] using commonStage_of_relation hS hvw
        · simp only [Function.update_of_ne hj]
          exact commonStage_refl _ }
  have ht := (Quotient.exact h : (coendSetoid S X).r (p i) q) test
  simpa only [test, Function.update_eq_self] using ht

theorem flatten_lifts_eq {S T : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (hS : Subsingleton (S.obj zeroArity).carrier)
    {m : Gamma.{u}} (b : (T.obj m).carrier) (p q : Fin m → Representatives S X)
    (h : ∀ i, quotientClass S X (p i) = quotientClass S X (q i)) :
    flatten S T X m b p = flatten S T X m b q := by
  let mix (s : Finset (Fin m)) (i : Fin m) := if i ∈ s then q i else p i
  have hm (s : Finset (Fin m)) : flatten S T X m b p = flatten S T X m b (mix s) := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have hs : mix (insert i s) = Function.update (mix s) i (q i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [mix]
        · simp [mix, hj]
      rw [hs]
      exact ih.trans (flatten_update_eq hS b (mix s) i (q i) (by simpa [mix, hi] using h i))
  simpa [mix] using hm Finset.univ

def unflatten (S T : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u})
    (m : Gamma.{u}) (b : (T.obj m).carrier) (y : Tuple m (prolongObj S X)) :
    (prolongObj (compositeRestriction S T) X).carrier :=
  flatten S T X m b (fun i => (y.toFun (coord m i) : Quotient (coendSetoid S X)).out)

theorem unflatten_lifts {S T : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (hS : Subsingleton (S.obj zeroArity).carrier) {m : Gamma.{u}} (b : (T.obj m).carrier)
    (p : Fin m → Representatives S X) :
    unflatten S T X m b (finiteTuple m (prolongObj S X) (fun i => quotientClass S X (p i))) =
      flatten S T X m b p := by
  apply flatten_lifts_eq hS
  intro i
  exact Quotient.out_eq _

theorem unflatten_at {S T : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (hS : Subsingleton (S.obj zeroArity).carrier)
    {m n : Gamma.{u}} (b : (T.obj m).carrier) (x : Tuple n X) (y : Tuple m (S.obj n)) :
    unflatten S T X m b (y ≫ evaluateTuple S x) =
      coendClass (F := compositeRestriction S T) n (coendClass m b y) x := by
  rw [tuple_comp_coords]
  exact (unflatten_lifts hS b (fun i => ⟨n, y.toFun (coord m i), x⟩)).trans
    (flatten_uniform b x y)

theorem tuple_factors {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m : Gamma.{u}} (y : Tuple m (prolongObj S X)) :
    ∃ (n : Gamma.{u}) (x : Tuple n X) (z : Tuple m (S.obj n)), y = z ≫ evaluateTuple S x := by
  let p : Fin m → Representatives S X := fun i =>
    (y.toFun (coord m i) : Quotient (coendSetoid S X)).out
  have he : y = finiteTuple m (prolongObj S X) (fun i => quotientClass S X (p i)) :=
    tuple_ext (fun i => (Quotient.out_eq (y.toFun (coord m i))).symm)
  exact ⟨_, _, _, he.trans (flatten_factor_tuple m p)⟩

theorem continuous_unflatten {S T : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (hS : Subsingleton (S.obj zeroArity).carrier)
    (m : Gamma.{u}) (K : CompHaus.{u}) (b : C(K, (T.obj m).carrier))
    (y : C(K, Tuple m (prolongObj S X))) :
    Continuous (fun k => unflatten S T X m (b k) (y k)) := by
  let g (b : (T.obj m).carrier) (a : Fin m → (prolongObj S X).carrier) :=
    unflatten S T X m b (finiteTuple m (prolongObj S X) a)
  have hg := @quotient_fin_probes (Representatives S X) _ _
    (representativesTopology S X) inferInstance inferInstance
    (compactlyGeneratedTopology (A := Representatives S X)) _
    (quotientClass_map S X) (m : ℕ) _ inferInstance g (by
      intro L c p
      let r (i : Fin m) : C(L, Representatives S X) := ⟨fun k => p i k,
        continuous_rep_probe (p i)⟩
      change Continuous[inferInstance, (prolongObj (compositeRestriction S T) X).topology]
        (fun k => g (c k) (fun i => quotientClass S X (p i k)))
      simp only [g, unflatten_lifts hS]
      exact continuous_assemble L c r)
  let a (i : Fin m) : C(K, (prolongObj S X).carrier) := ⟨_,
    (continuous_coord (coord m i)).comp y.continuous⟩
  convert hg K b a using 1
  funext k
  apply congrArg (unflatten S T X m (b k))
  exact tuple_ext (fun _ => rfl)

theorem continuous_coend_test {F : Gamma.{u} ⥤ BasedSpace.{u}} {X Y : BasedSpace.{u}}
    (g : Representatives F X → Y.carrier)
    (h : ∀ (n : Gamma.{u}) (K : CompHaus.{u}) (a : C(K, (F.obj n).carrier))
      (x : C(K, Tuple n X)), Continuous fun k => g ⟨n, a k, x k⟩) :
    Continuous[representativesTopology F X, inferInstance] g := by
  classical
  apply continuous_from_compactlyGenerated
  intro K p
  exact continuous_stages (fun n => ((F.obj n).point, constantTuple n X))
    (fun _ : Unit => p) (fun _ a => g (a ())) (fun n a =>
      h (n ()) K ⟨_, continuous_fst.comp (a ()).continuous⟩
        ⟨_, continuous_snd.comp (a ()).continuous⟩)

theorem eval_reindex {S : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {m n : Gamma.{u}} (f : m ⟶ n) (x : Tuple n X) :
    S.map f ≫ evaluateTuple S x = evaluateTuple S (inclusion.map f ≫ x) := by
  apply BasedMap.ext
  funext a
  exact coend_reindex f a x

theorem forward_point {S T : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    {n : Gamma.{u}} (a : (prolongObj T (S.obj n)).carrier) :
    (prolongMap T (evaluateTuple S (constantTuple n X))).toFun a =
      (prolongObj T (prolongObj S X)).point := by
  induction a using Quotient.inductionOn with
  | _ p =>
    rcases p with ⟨m, b, y⟩
    change coendClass (F := T) m b (y ≫ evaluateTuple S (constantTuple n X)) = _
    rw [show y ≫ evaluateTuple S (constantTuple n X) = constantTuple m (prolongObj S X) from
      tuple_ext (fun i => coend_tuple_point n (y.toFun (coord m i)))]
    exact coend_tuple_point m b

def forwardTest (S T : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u}) :
    CoendTest (compositeRestriction S T) X where
  target := prolongObj T (prolongObj S X)
  toFun p := (prolongMap T (evaluateTuple S p.2.2)).toFun p.2.1
  continuous_toFun := continuous_coend_test _ fun n K a x => continuous_forward_stage n K a x
  respects := by
    have hbase : (prolongMap T (evaluateTuple S (constantTuple zeroArity X))).toFun
        (prolongObj T (S.obj zeroArity)).point = (prolongObj T (prolongObj S X)).point :=
      (prolongMap T (evaluateTuple S (constantTuple zeroArity X))).map_point
    intro p q h
    cases h with
    | collapseCoefficient n x =>
      exact (prolongMap T (evaluateTuple S x)).map_point.trans hbase.symm
    | collapseTuple n a =>
      exact forward_point a |>.trans hbase.symm
    | reindex f a x =>
      change (prolongMap T (evaluateTuple S x)).toFun ((prolongMap T (S.map f)).toFun a) =
        (prolongMap T (evaluateTuple S (inclusion.map f ≫ x))).toFun a
      rw [← eval_reindex f x]
      exact congrArg (fun g : prolongObj T _ ⟶ prolongObj T _ => g.toFun a)
        ((prolong T).map_comp (S.map f) (evaluateTuple S x)).symm

theorem unflatten_tuple_point {S T : Gamma.{u} ⥤ BasedSpace.{u}} {X : BasedSpace.{u}}
    (hS : Subsingleton (S.obj zeroArity).carrier) (m : Gamma.{u}) (b : (T.obj m).carrier) :
    unflatten S T X m b (constantTuple m (prolongObj S X)) =
      (prolongObj (compositeRestriction S T) X).point := by
  rw [← compConstantTuple m (evaluateTuple S (constantTuple zeroArity X)), unflatten_at hS]
  exact coend_tuple_point _ _

def backwardTest (S T : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u})
    (hS : Subsingleton (S.obj zeroArity).carrier) : CoendTest T (prolongObj S X) where
  target := prolongObj (compositeRestriction S T) X
  toFun p := unflatten S T X p.1 p.2.1 p.2.2
  continuous_toFun := continuous_coend_test _ (continuous_unflatten hS)
  respects := by
    have hbase := unflatten_tuple_point (T := T) (X := X) hS zeroArity (T.obj zeroArity).point
    intro p q h
    cases h with
    | collapseCoefficient m y =>
      obtain ⟨n, x, z, rfl⟩ := tuple_factors y
      change unflatten S T X m (T.obj m).point (z ≫ evaluateTuple S x) = _
      rw [unflatten_at hS, coend_coeff_point]
      exact (coend_coeff_point (F := compositeRestriction S T) n x).trans hbase.symm
    | collapseTuple m b =>
      exact (unflatten_tuple_point hS m b).trans hbase.symm
    | reindex f b y =>
      obtain ⟨n, x, z, rfl⟩ := tuple_factors y
      change unflatten S T X _ ((T.map f).toFun b) (z ≫ evaluateTuple S x) =
        unflatten S T X _ b (inclusion.map f ≫ (z ≫ evaluateTuple S x))
      rw [← Category.assoc, unflatten_at hS, unflatten_at hS, coend_reindex f]

theorem backward_forward (S T : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u})
    (hS : Subsingleton (S.obj zeroArity).carrier) :
    Function.LeftInverse (backwardTest S T X hS).descend (forwardTest S T X).descend := by
  intro q
  induction q using Quotient.inductionOn with
  | _ p =>
    rcases p with ⟨n, a, x⟩
    change (backwardTest S T X hS).descend ((prolongMap T (evaluateTuple S x)).toFun a) = _
    induction a using Quotient.inductionOn with
    | _ p =>
      rcases p with ⟨m, b, y⟩
      exact unflatten_at hS b x y

theorem forward_backward (S T : Gamma.{u} ⥤ BasedSpace.{u}) (X : BasedSpace.{u})
    (hS : Subsingleton (S.obj zeroArity).carrier) :
    Function.RightInverse (backwardTest S T X hS).descend (forwardTest S T X).descend := by
  intro q
  induction q using Quotient.inductionOn with
  | _ p =>
    rcases p with ⟨m, b, y⟩
    obtain ⟨n, x, z, rfl⟩ := tuple_factors y
    change (forwardTest S T X).descend (unflatten S T X m b (z ≫ evaluateTuple S x)) = _
    rw [unflatten_at hS]
    rfl

end OMA.GammaComposition

open OMA.GammaComposition

theorem OMA.solution : type_of% @OMA.S_mo_343781.main := by
  intro S T X hS _
  refine ⟨{
    toFun := (forwardTest S T X).descend
    invFun := (backwardTest S T X hS).descend
    left_inv := backward_forward S T X hS
    right_inv := forward_backward S T X hS
    continuous_toFun := (forwardTest S T X).continuous_descend
    continuous_invFun := (backwardTest S T X hS).continuous_descend }, ?_, ?_⟩
  · exact (prolongMap T (evaluateTuple S (constantTuple zeroArity X))).map_point
  · intro n a x
    rfl
