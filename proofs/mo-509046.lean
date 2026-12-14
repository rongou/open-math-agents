import OMAStatements.S_mo_509046

/-
Crux. For all universe levels u and v,
  ∀ (A : Type u) [TopologicalSpace A] [TotallyDisconnectedSpace A]
    (P : Type v) [CommRing P] [Nontrivial P] (f k : C(A, A)),
    (singularCohomology P 0).map (TopCat.ofHom f) =
      (singularCohomology P 0).map (TopCat.ofHom k) → f = k.
Each point determines a summand indexed by its path component in degree zero.
Projection onto that summand distinguishes different values of the maps.
-/

open CategoryTheory Limits AlgebraicTopology Topology Topology.Homotopy Simplicial Set Bundle Function
open scoped unitInterval

universe u v

namespace OMA.S_mo_509046

private theorem discrete_mk_injective {A : Type*} [TopologicalSpace A]
    [TotallyDisconnectedSpace A] : Function.Injective (ZerothHomotopy.mk (X := A)) := by
  intro a b h
  obtain ⟨p⟩ := Quotient.exact h
  have hs := (isPreconnected_range p.continuous).subsingleton
  exact hs ⟨0, p.source⟩ ⟨1, p.target⟩

private theorem cohomology_zero_faithful {A : Type u} [TopologicalSpace A]
    [TotallyDisconnectedSpace A] {P : Type v} [CommRing P] [Nontrivial P] {f k : C(A, A)}
    (h : (singularCohomology P 0).map (TopCat.ofHom f) =
      (singularCohomology P 0).map (TopCat.ofHom k)) : f = k := by
  classical
  let C := (ModuleCat.{max u v} P)ᵒᵖ
  let R : C := Opposite.op (ModuleCat.of P (ULift.{u} P))
  let A' := TopCat.of A
  let S := TopCat.toSSet.obj A'
  let K := S.chainComplex R
  let j (a : A) := (TopCat.toSSetObj₀Equiv (X := A')).symm a
  let u (a : A) : R ⟶ K.homology 0 :=
    K.liftCycles (S.ιChainComplex (j a)) 0 (by simp) (by simp) ≫ K.homologyπ 0
  have natural (l : C(A, A)) (a : A) :
      u a ≫ (singularCohomology P 0).map (TopCat.ofHom l) = u (l a) := by
    let φ := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom l)) R
    change u a ≫ HomologicalComplex.homologyMap φ 0 = _
    have hj : (TopCat.toSSet.map (TopCat.ofHom l)).app (Opposite.op ⦋0⦌) (j a) = j (l a) := by
      apply TopCat.toSSetObj₀Equiv.injective
      simp [j, TopCat.toSSetObj₀Equiv]
      rfl
    simp only [u, Category.assoc, HomologicalComplex.homologyπ_naturality,
      HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
    simp [φ, SSet.ι_chainComplexMap_f, hj, K, S, A']
  ext a
  by_contra hne
  have hu : u (f a) = u (k a) := by rw [← natural, h, natural]
  let e := S.homology₀Iso R
  have he (b : A) : u b ≫ e.hom = Sigma.ι (fun _ : S.π₀ => R) (SSet.π₀.mk (j b)) :=
    SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom S R (j b)
  have hn : SSet.π₀.mk (j (k a)) ≠ SSet.π₀.mk (j (f a)) := by
    intro hh
    apply hne
    exact (discrete_mk_injective (TopCat.zerothHomotopyEquiv.injective hh)).symm
  let d : (∐ fun _ : S.π₀ => R) ⟶ R :=
    Sigma.desc (fun b => if b = SSet.π₀.mk (j (f a)) then 𝟙 R else 0)
  have hh := congrArg (fun z => z ≫ e.hom ≫ d) hu
  have hid : 𝟙 R = 0 := by
    simpa only [← Category.assoc, he, d, Sigma.ι_desc, if_true, if_neg hn] using hh
  have hv := congrArg (fun z : R ⟶ R => z.unop (ULift.up (1 : P))) hid
  exact one_ne_zero (show (1 : P) = 0 from congrArg ULift.down hv)

private theorem discreteChart_mem {E B D : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace D] [DiscreteTopology D] [Nonempty D] [Nonempty (B → E)]
    (p : E → B) (U : D → Set E) (V : Set B) (ho : IsOpen V)
    (hop : ∀ i {W}, W ⊆ V → (IsOpen W ↔ IsOpen (p ⁻¹' W ∩ U i)))
    (hi : ∀ i, (U i).InjOn p) (hs : ∀ i, (U i).SurjOn p V)
    (hd : Pairwise (Disjoint on U)) (he : p ⁻¹' V ⊆ ⋃ i, U i)
    {x : E} (hx : p x ∈ V) :
    x ∈ U ((IsOpen.trivializationDiscrete U V ho hop hi hs hd he) x).2 := by
  classical
  unfold IsOpen.trivializationDiscrete
  simp only [Trivialization.coe_mk, OpenPartialHomeomorph.coe_mk, PartialEquiv.coe_mk, dif_pos hx]
  exact @Classical.choose_spec D (fun i => x ∈ U i) _

-- Lift the integer translation action on the real line to the target universe.
private abbrev Integers := Multiplicative (AddSubgroup.zmultiples (1 : ℝ))
private abbrev Z := ULift.{u} Integers
private abbrev Total := ULift.{u} ℝ
private abbrev Circle := ULift.{u} UnitAddCircle

private instance : DiscreteTopology Z.{u} :=
  DiscreteTopology.of_continuous_injective Homeomorph.ulift.continuous Homeomorph.ulift.injective

private instance : IsTopologicalGroup Z.{u} where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private instance : MulAction Z.{u} Total.{u} where
  smul g r := ULift.up (g.down • r.down)
  one_smul r := ULift.ext _ _ (one_smul Integers r.down)
  mul_smul g h r := ULift.ext _ _ (mul_smul g.down h.down r.down)

private instance : ContinuousSMul Z.{u} Total.{u} where
  continuous_smul := by
    change Continuous (fun z : Z.{u} × Total.{u} => ULift.up (z.1.down.toAdd.val + z.2.down))
    exact Homeomorph.ulift.symm.continuous.comp
      ((continuous_subtype_val.comp (Homeomorph.ulift.continuous.comp continuous_fst)).add
        (Homeomorph.ulift.continuous.comp continuous_snd))

private instance : ContractibleSpace Total.{u} := Homeomorph.ulift.contractibleSpace

private instance : T2Space Circle.{u} := Homeomorph.ulift.symm.t2Space

private def circleProj : C(Total.{u}, Circle.{u}) :=
  ⟨fun x => ULift.up (x.down : UnitAddCircle),
    Homeomorph.ulift.symm.continuous.comp
      ((AddCircle.continuous_mk' 1).comp Homeomorph.ulift.continuous)⟩

private theorem circleQuotient : IsQuotientCoveringMap circleProj.{u} Z.{u} := by
  let q : IsQuotientCoveringMap ((↑) : ℝ → UnitAddCircle) Integers :=
    (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _
  refine
    { toIsQuotientMap := Homeomorph.ulift.symm.isQuotientMap.comp
        (q.toIsQuotientMap.comp Homeomorph.ulift.isQuotientMap)
      continuous_const_smul := continuous_const_smul
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro a b
    constructor
    · intro hab
      obtain ⟨g, hg⟩ := q.apply_eq_iff_mem_orbit.mp (congrArg ULift.down hab)
      exact ⟨ULift.up g, ULift.ext _ _ hg⟩
    · rintro ⟨g, rfl⟩
      exact ULift.ext _ _ (q.map_smul g.down)
  · intro r
    obtain ⟨U, hU, hd⟩ := q.disjoint r.down
    refine ⟨ULift.down ⁻¹' U, Homeomorph.ulift.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
    rintro g ⟨y, ⟨x, hx, rfl⟩, hgy⟩
    exact ULift.ext _ _ (hd g.down ⟨(g • x).down, ⟨x.down, hx, rfl⟩, hgy⟩)

private def generator : Z.{u} :=
  ULift.up (Multiplicative.ofAdd ⟨1, ⟨1, by simp⟩⟩)

private theorem quotient_equivariant_chart {G E B : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    {p : C(E, B)} (hq : IsQuotientCoveringMap p G) (b : B) :
    ∃ e : Trivialization G (p : E → B), b ∈ e.baseSet ∧ IsEquivariantTrivialization e := by
  classical
  letI := hq.toContinuousConstSMul
  letI : Nonempty (B → E) := ⟨Function.surjInv hq.surjective⟩
  obtain ⟨x, rfl⟩ := hq.surjective b
  obtain ⟨U, hxU, hd⟩ := hq.disjoint x
  let V := interior U
  have hxV : x ∈ V := mem_interior_iff_mem_nhds.mpr hxU
  have hv (g : G) (h : ((g • ·) '' V ∩ V).Nonempty) : g = 1 :=
    hd g (h.mono (inter_subset_inter (image_mono interior_subset) interior_subset))
  let e := hq.toIsQuotientMap.trivializationOfSMulDisjoint
    hq.apply_eq_iff_mem_orbit V isOpen_interior hv
  -- The chart labels y by the group element sending y into V. Invert the
  -- label to obtain a chart equivariant for left multiplication.
  let j : G ≃ₜ G := (Equiv.inv G).toHomeomorphOfDiscrete
  have hb : e.baseSet = p '' V := rfl
  have hm (y : E) (hy : y ∈ e.source) : (e y).2 • y ∈ V := by
    have hy' : p y ∈ p '' V := hb ▸ e.mem_source.mp hy
    dsimp only [e, IsQuotientMap.trivializationOfSMulDisjoint]
    exact discreteChart_mem (p : E → B) (fun a : G => (a • ·) ⁻¹' V)
      (p '' V) _ _ _ _ _ _ hy'
  have unique (y : E) (a d : G) (ha : a • y ∈ V) (hd' : d • y ∈ V) : a = d := by
    apply mul_inv_eq_one.mp
    apply hv
    exact ⟨a • y, ⟨d • y, hd', by simp [mul_smul]⟩, ha⟩
  refine ⟨e.transFiberHomeomorph j, ?_, ?_⟩
  · change p x ∈ e.baseSet
    rw [hb]
    exact ⟨x, hxV, rfl⟩
  · intro g y hy
    change y ∈ e.source at hy
    have hg : g • y ∈ e.source := e.mem_source.mpr (by
      rw [hq.map_smul g]
      exact e.mem_source.mp hy)
    have hcoord : (e (g • y)).2 = (e y).2 * g⁻¹ :=
      unique (g • y) _ _ (hm _ hg) (by simpa [mul_smul] using hm y hy)
    change (e (g • y)).2⁻¹ = g * (e y).2⁻¹
    rw [hcoord, mul_inv_rev, inv_inv]

private theorem circleUniversal : IsUniversalPrincipalBundle Z.{u} circleProj.{u} := by
  let charts := quotient_equivariant_chart circleQuotient.{u}
  have invariant (g : Z.{u}) (r : Total.{u}) : circleProj.{u} (g • r) = circleProj.{u} r :=
    circleQuotient.{u}.map_smul g
  refine ⟨inferInstance, ⟨invariant, charts⟩, ?_⟩
  classical
  choose e he heq using charts
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun b => (e b).baseSet) (fun b => (e b).open_baseSet) (fun b _ => mem_iUnion.mpr ⟨b, he b⟩)
  exact ⟨Circle.{u}, e, ρ, heq, hρ⟩

private instance : Subsingleton (OrbitSpace Z.{u} Z.{u}) := by
  constructor
  intro x y
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  exact ⟨a * b⁻¹, by change a * b⁻¹ * b = a; simp⟩

private abbrev orbitP := orbitProjection Z.{u} Z.{u}

private theorem orbitPrincipal : IsPrincipalBundle Z.{u} orbitP.{u} := by
  let e : Z.{u} ≃ₜ OrbitSpace Z.{u} Z.{u} × Z.{u} :=
    { toFun := fun x => (orbitP.{u} x, x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      continuous_toFun := orbitP.{u}.continuous.prodMk continuous_id
      continuous_invFun := continuous_snd }
  let t : Trivialization Z.{u} (orbitP.{u} : Z.{u} → OrbitSpace Z.{u} Z.{u}) :=
    { toOpenPartialHomeomorph := e.toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := by simp
      proj_toFun := fun _ _ => rfl }
  exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ => ⟨t, mem_univ _, fun _ _ _ => rfl⟩⟩

private abbrev CircleFiber := {r : Total.{u} // circleProj.{u} r = circleProj.{u} 0}

private noncomputable def fiberCoordinates : Z.{u} ≃ₜ CircleFiber.{u} := by
  letI : DiscreteTopology ↥((circleProj.{u} : Total.{u} → Circle.{u}) ⁻¹' {circleProj.{u} 0}) :=
    (IsQuotientCoveringMap.isCoveringMap circleProj.{u} Z.{u} circleQuotient.{u} (circleProj.{u} 0)).discreteTopology_fiber
  exact (circleQuotient.{u}.fiberEquivGroup ⟨0, rfl⟩).symm.toHomeomorphOfDiscrete

private theorem fiberCoordinates_val (x : Z.{u}) :
    (fiberCoordinates.{u} x).val = x • (0 : Total.{u}) := rfl

private def classifying : C(OrbitSpace Z.{u} Z.{u}, Circle.{u}) :=
  ContinuousMap.const _ (circleProj.{u} 0)

private theorem classifying_valid : IsClassifyingMap Z.{u} circleProj.{u} classifying.{u} := by
  letI : DiscreteTopology CircleFiber.{u} :=
    (IsQuotientCoveringMap.isCoveringMap circleProj.{u} Z.{u} circleQuotient.{u} (circleProj.{u} 0)).discreteTopology_fiber
  let T := {z : OrbitSpace Z.{u} Z.{u} × Total.{u} // classifying.{u} z.1 = circleProj.{u} z.2}
  let f : T → CircleFiber.{u} := fun z => ⟨z.val.2, z.property.symm⟩
  have hf : Function.Bijective f :=
    ⟨fun x y h => Subtype.ext (Prod.ext (Subsingleton.elim _ _) (congrArg Subtype.val h)),
      fun r => ⟨⟨(orbitP.{u} 1, r.1), r.2.symm⟩, rfl⟩⟩
  letI : DiscreteTopology T := DiscreteTopology.of_continuous_injective
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _) hf.1
  let h := Equiv.ofBijective f hf
  let e : Z.{u} ≃ₜ T := (fiberCoordinates.{u}.toEquiv.trans h.symm).toHomeomorphOfDiscrete
  have hval (x : Z.{u}) : (e x).val.2 = x • (0 : Total.{u}) :=
    (congrArg Subtype.val (h.apply_symm_apply (fiberCoordinates.{u} x))).trans (fiberCoordinates_val x)
  refine ⟨e, fun _ => Subsingleton.elim _ _, ?_⟩
  intro g x
  rw [hval, hval]
  exact mul_smul g x (0 : Total.{u})

private theorem real_pi_subsingleton (n : ℕ) (r : Total.{u}) :
    Subsingleton (HomotopyGroup.Pi n Total.{u} r) := by
  constructor
  intro x y
  refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
  have ca : Continuous (fun z => (a z).down) := Homeomorph.ulift.continuous.comp a.val.continuous
  have cb : Continuous (fun z => (b z).down) := Homeomorph.ulift.continuous.comp b.val.continuous
  refine ⟨{ toContinuousMap := ⟨fun tx => ULift.up ((1 - (tx.1 : ℝ)) * (a tx.2).down +
                (tx.1 : ℝ) * (b tx.2).down),
              Homeomorph.ulift.symm.continuous.comp (by fun_prop)⟩
            map_zero_left := fun z => ULift.ext _ _ (by simp)
            map_one_left := fun z => ULift.ext _ _ (by simp)
            prop' := fun t z hz => ULift.ext _ _ ?_ }⟩
  change (1 - (t : ℝ)) * (a z).down + (t : ℝ) * (b z).down = (a z).down
  have ha : (a z).down = r.down := congrArg ULift.down (a.property z hz)
  have hb : (b z).down = r.down := congrArg ULift.down (b.property z hz)
  rw [ha, hb]
  ring

private theorem subsingleton_pi {A : Type*} [TopologicalSpace A] [Subsingleton A]
    (n : ℕ) (a : A) : Subsingleton (HomotopyGroup.Pi n A a) := by
  letI : Subsingleton (GenLoop (Fin n) A a) :=
    ⟨fun _ _ => GenLoop.ext _ _ (fun _ => Subsingleton.elim _ _)⟩
  exact Quotient.mk_surjective.subsingleton

private def w : C(Total.{u}, OrbitSpace Z.{u} Z.{u}) := ContinuousMap.const _ (orbitP.{u} 1)

private theorem w_weak : IsWeakHomotopyEquivalence w.{u} := by
  constructor
  · letI : Subsingleton (ZerothHomotopy (OrbitSpace Z.{u} Z.{u})) :=
      ZerothHomotopy.mk_surjective.subsingleton
    letI : PathConnectedSpace Total.{u} := Homeomorph.ulift.symm.surjective.pathConnectedSpace Homeomorph.ulift.symm.continuous
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨ZerothHomotopy.mk 0, Subsingleton.elim _ _⟩⟩
  · intro a n
    letI := real_pi_subsingleton (n + 1) a
    letI := subsingleton_pi (n + 1) (w.{u} a)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩

private theorem circle_fibration : IsHurewiczFibration circleProj.{u} := by
  intro T _ f H h
  have cov := IsQuotientCoveringMap.isCoveringMap circleProj.{u} Z.{u} circleQuotient.{u}
  exact ⟨cov.liftHomotopy H f h, cov.liftHomotopy_zero H f h,
    fun z => congrFun (cov.liftHomotopy_lifts H f h) z⟩

private theorem left_homotopic :
    (w.{u}.comp (fiberInclusion fiberCoordinates.{u})).Homotopic orbitP.{u} := by
  have e : w.{u}.comp (fiberInclusion fiberCoordinates.{u}) = orbitP.{u} :=
    ContinuousMap.ext (fun _ => Subsingleton.elim _ _)
  rw [e]

private theorem right_homotopic : (classifying.{u}.comp w.{u}).Homotopic circleProj.{u} := by
  refine ⟨{ toContinuousMap := ⟨fun z => circleProj.{u} (ULift.up ((z.1 : ℝ) * z.2.down)),
                circleProj.{u}.continuous.comp (Homeomorph.ulift.symm.continuous.comp (by fun_prop))⟩
            map_zero_left := fun x => by
              change circleProj.{u} (ULift.up ((0 : ℝ) * x.down)) = circleProj.{u} 0
              rw [zero_mul] <;> rfl
            map_one_left := fun x => by
              change circleProj.{u} (ULift.up ((1 : ℝ) * x.down)) = circleProj.{u} x
              rw [one_mul] }⟩

-- The real lift travels from 0 to -1. Translating it by each point of
-- the integer fiber gives the lifted family.
private def liftedLoop : Path (0 : Total.{u}) (generator.{u}⁻¹ • (0 : Total.{u})) where
  toContinuousMap := ⟨fun t => ULift.up (-(t : ℝ)), Homeomorph.ulift.symm.continuous.comp (by fun_prop)⟩
  source' := ULift.ext _ _ (by simp)
  target' := ULift.ext _ _ (by
    change -(↑(1 : I) : ℝ) = (-1 : ℝ) + 0
    simp)

private def baseLoop : Path (circleProj.{u} 0) (circleProj.{u} 0) :=
  (liftedLoop.{u}.map circleProj.{u}.continuous).cast rfl (circleQuotient.{u}.map_smul _).symm

private def monodromy : C(Z.{u}, Z.{u}) :=
  ⟨fun x => x * generator.{u}⁻¹, continuous_of_discreteTopology⟩

private def liftedFamily : C(I × Z.{u}, Total.{u}) :=
  ⟨fun z => z.2 • liftedLoop.{u} z.1, continuous_snd.smul (liftedLoop.{u}.continuous.comp continuous_fst)⟩

private theorem shifts_distinct :
    (actionMap generator.{u} : C(Z.{u}, Z.{u})) ≠ monodromy.{u} := by
  intro eq
  have h := congrArg (fun f : C(Z.{u}, Z.{u}) => (f 1).down.toAdd.val) eq
  change ((generator.{u} * 1 : Z.{u}).down.toAdd.val) =
    ((1 * generator.{u}⁻¹ : Z.{u}).down.toAdd.val) at h
  rw [mul_one, one_mul] at h
  change (1 : ℝ) = -1 at h
  norm_num at h

end OMA.S_mo_509046

open OMA.S_mo_509046

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509046.main) := by
  intro h
  have hg : Function.Bijective (ZerothHomotopy.mk (X := Z)) :=
    ⟨discrete_mk_injective, ZerothHomotopy.mk_surjective⟩
  have hL₀ (x : Z) : liftedFamily (0, x) = fiberInclusion fiberCoordinates x := by
    change x • liftedLoop 0 = (fiberCoordinates x).val
    rw [liftedLoop.source, fiberCoordinates_val]
  have hL (t : I) (x : Z) : circleProj (liftedFamily (t, x)) = baseLoop t :=
    circleQuotient.map_smul x
  have hm (x : Z) : liftedFamily (1, x) = fiberInclusion fiberCoordinates (monodromy x) := by
    change x • liftedLoop 1 = (fiberCoordinates (monodromy x)).val
    rw [liftedLoop.target, fiberCoordinates_val]
    exact (mul_smul x generator⁻¹ (0 : Total)).symm
  have eq := h Z Z Total Circle Total hg orbitPrincipal circleProj circleUniversal
    classifying classifying_valid 0 circleProj circle_fibration fiberCoordinates
    w w_weak left_homotopic right_homotopic (ULift ℤ) 0 generator baseLoop liftedLoop
    (fun _ => rfl) liftedFamily hL₀ hL monodromy hm
  exact shifts_distinct (cohomology_zero_faithful eq)
