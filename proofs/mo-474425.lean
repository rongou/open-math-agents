import OMAStatements.S_mo_474425

open scoped unitInterval
open Topology WeakDual

namespace OMA.S_mo_474425

noncomputable section

private def homeoFundamentalGroup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  { FundamentalGroup.map (e : C(X, Y)) x with
    invFun := FundamentalGroup.mapOfEq (e.symm : C(Y, X)) (e.symm_apply_apply x)
    left_inv := by
      intro p
      change Path.Homotopic.Quotient _ _ at p
      induction p using Path.Homotopic.Quotient.ind with
      | mk p =>
        rw [FundamentalGroup.mapOfEq_apply]
        change ((Path.Homotopic.Quotient.mk (p.map e.continuous)).map
          (e.symm : C(Y, X))).cast _ _ = _
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
        congr 1
        ext t
        exact e.symm_apply_apply (p t)
    right_inv := by
      intro p
      change Path.Homotopic.Quotient _ _ at p
      induction p using Path.Homotopic.Quotient.ind with
      | mk p =>
        rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_cast]
        change Path.Homotopic.Quotient.mk
          (((p.map e.symm.continuous).cast _ _).map e.continuous) = _
        congr 1
        ext t
        exact e.apply_symm_apply (p t) }

section Abelianization

variable {A : Type*} [CStarAlgebra A]

private theorem closedCommutatorIdeal_closed : IsClosed (closedCommutatorIdeal A : Set A) := by
  have h : (closedCommutatorIdeal A : Set A) =
      ⋂ J : {J : TwoSidedIdeal A // IsClosed (J : Set A) ∧ ∀ x y : A, x * y - y * x ∈ J},
        (J.val : Set A) := by
    ext x
    simp only [closedCommutatorIdeal, SetLike.mem_coe, TwoSidedIdeal.mem_sInf, Set.mem_ofPred_eq,
      Set.mem_iInter]
    exact ⟨fun hx J => hx J.val J.property, fun hx J hJ => hx ⟨J, hJ⟩⟩
  rw [h]
  exact isClosed_iInter fun J => J.property.1

private theorem abelianizationMap_surjective : Function.Surjective (abelianizationMap A) :=
  Ideal.Quotient.mkₐ_surjective ℂ _

private theorem abelianization_mul_comm (x y : Abelianization A) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := abelianizationMap_surjective x
  obtain ⟨b, rfl⟩ := abelianizationMap_surjective y
  have hm : a * b - b * a ∈ closedCommutatorIdeal A :=
    (TwoSidedIdeal.mem_sInf A).mpr fun _ hJ => hJ.2 a b
  have hz : abelianizationMap A (a * b - b * a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hm
  simpa only [map_sub, map_mul, sub_eq_zero] using hz

private theorem character_kills_closedCommutatorIdeal (χ : characterSpace ℂ A) {x : A}
    (hx : x ∈ closedCommutatorIdeal A) : χ x = 0 := by
  let K := TwoSidedIdeal.ker (CharacterSpace.equivAlgHom χ).toRingHom
  have hk (y : A) : y ∈ K ↔ χ y = 0 := TwoSidedIdeal.mem_ker _
  have hclosed : IsClosed (K : Set A) := by
    convert isClosed_singleton.preimage (map_continuous χ) using 1
    ext y
    exact hk y
  have hcomm (a b : A) : a * b - b * a ∈ K := by
    rw [hk, map_sub, map_mul, map_mul, mul_comm (χ a) (χ b), sub_self]
  exact (hk x).mp ((TwoSidedIdeal.mem_sInf A).mp hx K ⟨hclosed, hcomm⟩)

private def descendCharacter (χ : characterSpace ℂ A) : AbelianizationCharacter A :=
  ⟨Ideal.Quotient.liftₐ _ (CharacterSpace.equivAlgHom χ)
    fun _ hx => character_kills_closedCommutatorIdeal χ hx⟩

private def pullbackCharacter (χ : AbelianizationCharacter A) : characterSpace ℂ A :=
  CharacterSpace.equivAlgHom.symm (χ.toAlgHom.comp (abelianizationMap A))

private theorem descendCharacter_apply (χ : characterSpace ℂ A) (x : A) :
    (descendCharacter χ).toAlgHom (abelianizationMap A x) = χ x := rfl

private theorem pullbackCharacter_apply (χ : AbelianizationCharacter A) (x : A) :
    pullbackCharacter χ x = χ.toAlgHom (abelianizationMap A x) := rfl

private theorem continuous_abelianization_eval (q : Abelianization A) :
    Continuous fun χ : AbelianizationCharacter A => χ.toAlgHom q :=
  (continuous_apply q).comp continuous_induced_dom

/-- Quotient pullback and descent are inverse and are continuous for pointwise evaluation. -/
private def abelianizationCharacterHomeo : AbelianizationCharacter A ≃ₜ characterSpace ℂ A where
  toFun := pullbackCharacter
  invFun := descendCharacter
  left_inv χ := by
    cases χ with
    | mk f =>
      change AbelianizationCharacter.mk (descendCharacter (pullbackCharacter ⟨f⟩)).toAlgHom =
        AbelianizationCharacter.mk f
      apply congrArg AbelianizationCharacter.mk
      apply AlgHom.ext
      intro q
      obtain ⟨x, rfl⟩ := abelianizationMap_surjective q
      rw [descendCharacter_apply, pullbackCharacter_apply]
  right_inv χ := by
    ext x
    rw [pullbackCharacter_apply, descendCharacter_apply]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply WeakDual.continuous_of_continuous_eval
    intro x
    change Continuous fun χ : AbelianizationCharacter A => χ.toAlgHom (abelianizationMap A x)
    exact continuous_abelianization_eval (abelianizationMap A x)
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro q
    obtain ⟨x, rfl⟩ := abelianizationMap_surjective q
    change Continuous fun χ : characterSpace ℂ A => (descendCharacter χ).toAlgHom
      (abelianizationMap A x)
    simp only [descendCharacter_apply]
    exact (WeakDual.eval_continuous x).comp continuous_subtype_val

private theorem no_character_of_zero_abelianization (h : Subsingleton (Abelianization A)) :
    IsEmpty (characterSpace ℂ A) := by
  refine ⟨fun χ => ?_⟩
  let f := (descendCharacter χ).toAlgHom
  exact one_ne_zero ((map_one f).symm.trans ((congrArg f (h.elim 1 0)).trans (map_zero f)))

/-- The same quotient pullback on the Mathlib character space of a C-star realization. -/
private theorem character_pullback_bijective {B : Type*} [CStarAlgebra B]
    (q : A →⋆ₐ[ℂ] B) (hq : Function.Surjective q)
    (hker : RingHom.ker q.toAlgHom.toRingHom = (closedCommutatorIdeal A).asIdeal) :
    Function.Bijective (CharacterSpace.compContinuousMap q) := by
  constructor
  · intro χ ψ h
    ext y
    obtain ⟨x, rfl⟩ := hq y
    exact congrArg (fun f : characterSpace ℂ A => f x) h
  · intro χ
    let g := Ideal.Quotient.liftₐ (RingHom.ker q.toAlgHom.toRingHom)
      (CharacterSpace.equivAlgHom χ) fun x hx => by
        have hx' : x ∈ (closedCommutatorIdeal A).asIdeal := hker ▸ hx
        exact character_kills_closedCommutatorIdeal χ hx'
    let e := Ideal.quotientKerAlgEquivOfSurjective (f := q.toAlgHom) hq
    refine ⟨CharacterSpace.equivAlgHom.symm (g.comp e.symm.toAlgHom), ?_⟩
    ext x
    change g (e.symm (q x)) = χ x
    rw [show e.symm (q x) = Ideal.Quotient.mk _ x from
      Ideal.quotientKerAlgEquivOfSurjective_symm_apply hq x]
    rfl

end Abelianization

section CharacterFamilies

variable {A Y : Type*} [CStarAlgebra A] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

private def charFamily (φ : A →⋆ₐ[ℂ] C(Y, ℂ)) : C(Y, characterSpace ℂ A) :=
  (CharacterSpace.compContinuousMap φ).comp (CharacterSpace.homeoEval Y ℂ : C(_, _))

private theorem charFamily_apply (φ : A →⋆ₐ[ℂ] C(Y, ℂ)) (y : Y) (b : A) :
    charFamily φ y b = φ b y := rfl

private def familyHom (f : C(Y, characterSpace ℂ A)) : A →⋆ₐ[ℂ] C(Y, ℂ) where
  toFun b := (gelfandTransform ℂ A b).comp f
  map_zero' := ContinuousMap.ext fun y => map_zero (f y)
  map_one' := ContinuousMap.ext fun y => map_one (f y)
  map_add' b c := ContinuousMap.ext fun y => map_add (f y) b c
  map_mul' b c := ContinuousMap.ext fun y => map_mul (f y) b c
  commutes' r := ContinuousMap.ext fun y => AlgHomClass.commutes (f y) r
  map_star' b := ContinuousMap.ext fun y => map_star (f y) b

omit [CompactSpace Y] [T2Space Y] in
private theorem familyHom_apply (f : C(Y, characterSpace ℂ A)) (b : A) (y : Y) :
    familyHom f b y = f y b := rfl

private theorem charFamily_familyHom (f : C(Y, characterSpace ℂ A)) :
    charFamily (familyHom f) = f := by
  apply ContinuousMap.ext
  intro y
  ext b
  rfl

end CharacterFamilies

section CircleParameters

private def circleParam : C(I, Circle) :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero : C(_, _)).comp
    ⟨fun t => (t.val : AddCircle (1 : ℝ)),
      (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val⟩

@[simp] private theorem circleParam_zero : circleParam 0 = 1 := by
  change AddCircle.homeomorphCircle _ ((0 : ℝ) : AddCircle (1 : ℝ)) = _
  simp [AddCircle.homeomorphCircle_apply]

@[simp] private theorem circleParam_one : circleParam 1 = 1 := by
  change AddCircle.homeomorphCircle _ ((1 : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.coe_period]
  simp [AddCircle.homeomorphCircle_apply]

private theorem circleParam_surjective : Function.Surjective circleParam := by
  intro z
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  obtain ⟨r, hr, he⟩ := AddCircle.eq_coe_Ico (e.symm z)
  refine ⟨⟨r, hr.1, hr.2.le⟩, ?_⟩
  change e (r : AddCircle (1 : ℝ)) = z
  rw [he, e.apply_symm_apply]

/-- The circle parameter identifies precisely the endpoints of the interval. -/
private theorem circleParam_fiber {s t : I} (h : circleParam s = circleParam t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hco : (s.val : AddCircle (1 : ℝ)) = t.val :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective h
  by_cases hs : s = 1
  · have ht : t = 1 ∨ t = 0 := by
      by_cases ht : t = 1
      · exact Or.inl ht
      · right
        apply Subtype.ext
        have hlt : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
        have hzero : (t.val : AddCircle (1 : ℝ)) = 0 := by
          rw [← hco, hs]
          exact AddCircle.coe_period (1 : ℝ)
        exact (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨t.property.1, hlt⟩).mp hzero
    rcases ht with ht | ht
    · exact Or.inl (hs.trans ht.symm)
    · exact Or.inr (Or.inr ⟨hs, ht⟩)
  · have hlt : s.val < 1 := lt_of_le_of_ne s.property.2 (fun h => hs (Subtype.ext h))
    by_cases ht : t = 1
    · right
      left
      refine ⟨Subtype.ext ?_, ht⟩
      have hzero : (s.val : AddCircle (1 : ℝ)) = 0 := by
        rw [hco, ht]
        exact AddCircle.coe_period (1 : ℝ)
      exact (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨s.property.1, hlt⟩).mp hzero
    · left
      apply Subtype.ext
      have hlt' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1)
        ⟨s.property.1, by simpa using hlt⟩ ⟨t.property.1, by simpa using hlt'⟩).mp hco

/-- A continuous family of closed paths factors through the circle coordinate. -/
private theorem descendCircle {Z T : Type*} [TopologicalSpace Z] [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (f : C(T × I, Z)) (hf : ∀ t, f (t, 0) = f (t, 1)) :
    ∃ g : C(T × Circle, Z), ∀ t s, g (t, circleParam s) = f (t, s) := by
  let q : C(T × I, T × Circle) := (ContinuousMap.fst).prodMk (circleParam.comp ContinuousMap.snd)
  have hq : Function.Surjective q := by
    rintro ⟨t, z⟩
    obtain ⟨s, hs⟩ := circleParam_surjective z
    exact ⟨(t, s), Prod.ext rfl hs⟩
  have hquot : IsQuotientMap q := .of_surjective_continuous hq q.continuous
  let g := fun y => f (Classical.choose (hq y))
  have hfac : ∀ x, g (q x) = f x := by
    rintro ⟨t, s⟩
    let x := Classical.choose (hq (q (t, s)))
    have hx := Classical.choose_spec (hq (q (t, s)))
    have ht : x.1 = t := congrArg Prod.fst hx
    have hs : circleParam x.2 = circleParam s := congrArg Prod.snd hx
    change f x = f (t, s)
    calc
      f x = f (t, x.2) := congrArg f (Prod.ext ht rfl)
      _ = f (t, s) := ?_
    rcases circleParam_fiber hs with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]
    · rw [h, h', hf]
    · rw [h, h', hf]
  have hg : Continuous g := hquot.continuous_iff.mpr (by
    rw [show g ∘ q = f from funext hfac]
    exact f.continuous)
  exact ⟨⟨g, hg⟩, fun t s => hfac (t, s)⟩

end CircleParameters

section LoopComparison

variable {A : Type*} [CStarAlgebra A] {a : characterSpace ℂ A}

private def homLoop (φ : BasedHom a (1 : Circle)) : Path a a where
  toContinuousMap := (charFamily φ.val).comp circleParam
  source' := by
    ext b
    exact (congrArg (fun z => φ.val b z) circleParam_zero).trans (φ.property b)
  target' := by
    ext b
    exact (congrArg (fun z => φ.val b z) circleParam_one).trans (φ.property b)

private theorem homLoop_surjective : Function.Surjective (homLoop (a := a)) := by
  intro p
  let f : C(PUnit.{1} × I, characterSpace ℂ A) := p.toContinuousMap.comp ContinuousMap.snd
  have hf : ∀ t, f (t, 0) = f (t, 1) := fun _ => p.source.trans p.target.symm
  obtain ⟨g, hg⟩ := descendCircle f hf
  let g' : C(Circle, characterSpace ℂ A) :=
    g.comp ((ContinuousMap.const Circle PUnit.unit).prodMk (ContinuousMap.id Circle))
  have hg' (t : I) : g' (circleParam t) = p t := hg PUnit.unit t
  have hb : ∀ b, familyHom g' b 1 = a b := by
    intro b
    rw [familyHom_apply, ← circleParam_zero, hg', p.source]
  refine ⟨⟨familyHom g', hb⟩, ?_⟩
  apply Path.ext
  funext t
  change charFamily (familyHom g') (circleParam t) = p t
  rw [charFamily_familyHom, hg']

private theorem homLoop_homotopic_iff (φ ψ : BasedHom a (1 : Circle)) :
    (homLoop φ).Homotopic (homLoop ψ) ↔ BasedHomotopic φ ψ := by
  constructor
  · rintro ⟨H⟩
    obtain ⟨g, hg⟩ := descendCircle H.toContinuousMap fun t => (H.source t).trans (H.target t).symm
    refine ⟨familyHom g, ?_, ?_, ?_⟩
    · intro b z
      obtain ⟨s, rfl⟩ := circleParam_surjective z
      rw [familyHom_apply, hg]
      exact congrArg (fun c : characterSpace ℂ A => c b) (H.apply_zero s)
    · intro b z
      obtain ⟨s, rfl⟩ := circleParam_surjective z
      rw [familyHom_apply, hg]
      exact congrArg (fun c : characterSpace ℂ A => c b) (H.apply_one s)
    · intro b t
      rw [familyHom_apply, ← circleParam_zero, hg]
      exact congrArg (fun c : characterSpace ℂ A => c b) (H.source t)
  · rintro ⟨H, h₀, h₁, hb⟩
    let P : C(I × I, characterSpace ℂ A) := (charFamily H).comp
      (ContinuousMap.fst.prodMk (circleParam.comp ContinuousMap.snd))
    refine ⟨{ toContinuousMap := P
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro s
      ext b
      exact h₀ b (circleParam s)
    · intro s
      ext b
      exact h₁ b (circleParam s)
    · intro t s hs
      rcases hs with rfl | rfl
      · ext b
        change H b (t, circleParam 0) = homLoop φ 0 b
        rw [circleParam_zero, (homLoop φ).source]
        exact hb b t
      · ext b
        change H b (t, circleParam 1) = homLoop φ 1 b
        rw [circleParam_one, (homLoop φ).target]
        exact hb b t

end LoopComparison

section Counterexample

private def inclusionCircle : C(Circle, ExampleSpace) := ⟨Sum.inr, continuous_inr⟩

private def circleCollapse : C(ExampleSpace, Circle) :=
  ⟨Sum.elim (fun _ => 1) id, continuous_const.sumElim continuous_id⟩

private theorem circle_not_homotopic :
    ¬ (ContinuousMap.const Circle (1 : Circle)).Homotopic (ContinuousMap.id Circle) := by
  rintro ⟨H⟩
  let cov := Circle.isCoveringMap_exp
  have h₀ (z : Circle) : H (0, z) = Circle.exp (ContinuousMap.const Circle (0 : ℝ) z) := by
    rw [H.apply_zero]
    exact Circle.exp_zero.symm
  let L := cov.liftHomotopy H.toContinuousMap (ContinuousMap.const Circle (0 : ℝ)) h₀
  let s : ℝ → ℝ := fun r => L (1, Circle.exp r)
  have hsc : Continuous s := L.continuous.comp (continuous_const.prodMk Circle.exp.continuous)
  have hs (r : ℝ) : Circle.exp (s r) = Circle.exp r :=
    (congrFun (cov.liftHomotopy_lifts H.toContinuousMap _ h₀) (1, Circle.exp r)).trans
      (H.apply_one (Circle.exp r))
  have he : s = fun r => r + s 0 := cov.eq_of_comp_eq hsc
    (continuous_id.add continuous_const) (funext fun r => by
      change Circle.exp (s r) = Circle.exp (r + s 0)
      rw [hs, Circle.exp_add, hs, Circle.exp_zero, mul_one]) 0 (zero_add _).symm
  have hp : s (2 * Real.pi) = s 0 := by simp [s]
  have h : (2 * Real.pi) + s 0 = s 0 := by rwa [congrFun he (2 * Real.pi)] at hp
  linarith [Real.pi_pos]

private theorem interval_component_trivial :
    Subsingleton (FundamentalGroup ExampleSpace examplePoint) := by
  let : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by constructor <;> norm_num⟩
  suffices hall : ∀ p : Path examplePoint examplePoint, p.Homotopic (Path.refl examplePoint) by
    refine ⟨fun p q => ?_⟩
    change Path.Homotopic.Quotient _ _ at p q
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      induction q using Path.Homotopic.Quotient.ind with
      | mk q =>
        exact Path.Homotopic.Quotient.eq.mpr ((hall p).trans (hall q).symm)
  intro p
  have hmem : Set.range p ⊆ Set.range (Sum.inl : I → ExampleSpace) := by
    refine (isPreconnected_range p.continuous).subset_isClopen isClopen_range_inl ?_
    exact ⟨examplePoint, ⟨0, p.source⟩, ⟨0, rfl⟩⟩
  let r : C(ExampleSpace, I) := ⟨Sum.elim id (fun _ => 0), continuous_id.sumElim continuous_const⟩
  let q : Path (0 : I) 0 := p.map r.continuous
  let i : C(I, ExampleSpace) := ⟨Sum.inl, continuous_inl⟩
  have hq := (SimplyConnectedSpace.paths_homotopic q (Path.refl 0)).map i
  have hmap : p = q.map i.continuous := by
    apply Path.ext
    funext t
    obtain ⟨z, hz⟩ := hmem ⟨t, rfl⟩
    change p t = Sum.inl (r (p t))
    rw [← hz]
    rfl
  rw [hmap]
  exact hq

private theorem incorrect_direction :
    ∃ φ ψ : BasedHom (CharacterSpace.homeoEval Circle ℂ 1) examplePoint,
      ¬ BasedHomotopic φ ψ := by
  let K := ContinuousMap.const ExampleSpace (1 : Circle)
  refine ⟨⟨K.compStarAlgHom' ℂ ℂ, fun _ => rfl⟩,
    ⟨circleCollapse.compStarAlgHom' ℂ ℂ, fun _ => rfl⟩, ?_⟩
  rintro ⟨H, h₀, h₁, _⟩
  let e := CharacterSpace.homeoEval Circle ℂ
  let eInv : C(characterSpace ℂ C(Circle, ℂ), Circle) := e.symm
  let G : C(I × Circle, Circle) := eInv.comp ((charFamily H).comp
    (ContinuousMap.fst.prodMk (inclusionCircle.comp ContinuousMap.snd)))
  apply circle_not_homotopic
  refine ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    change e.symm (charFamily H (0, Sum.inr z)) = 1
    apply e.injective
    rw [e.apply_symm_apply]
    ext b
    exact h₀ b (Sum.inr z)
  · intro z
    change e.symm (charFamily H (1, Sum.inr z)) = z
    apply e.injective
    rw [e.apply_symm_apply]
    ext b
    exact h₁ b (Sum.inr z)

end Counterexample

end

end OMA.S_mo_474425

open OMA.S_mo_474425 in
theorem OMA.solution : type_of% @OMA.S_mo_474425.main := by
  refine ⟨fun X _ _ _ x => ⟨homeoFundamentalGroup (CharacterSpace.homeoEval X ℂ) x⟩,
    ?_, ⟨?_, incorrect_direction⟩, ?_, ?_⟩
  · intro A _ a
    refine ⟨fun φ => Path.Homotopic.Quotient.mk (homLoop φ), ?_, ?_⟩
    · intro q
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      obtain ⟨φ, rfl⟩ := homLoop_surjective p
      exact ⟨φ, rfl⟩
    · intro φ ψ
      exact Path.Homotopic.Quotient.eq.trans (homLoop_homotopic_iff φ ψ)
  · exact ⟨fun p q => (homeoFundamentalGroup
        (CharacterSpace.homeoEval ExampleSpace ℂ) examplePoint).symm.injective
      (interval_component_trivial.elim _ _)⟩
  · intro A _
    refine ⟨closedCommutatorIdeal_closed, abelianization_mul_comm,
      ⟨abelianizationCharacterHomeo, pullbackCharacter_apply, ?_⟩,
      no_character_of_zero_abelianization⟩
    intro a
    let e := abelianizationCharacterHomeo (A := A)
    have h : ∃ a₀ : AbelianizationCharacter A, e a₀ = a := e.surjective a
    obtain ⟨a₀, rfl⟩ := h
    exact ⟨a₀, rfl, ⟨homeoFundamentalGroup e a₀⟩⟩
  · intro A B _ _ q hq hker
    let f := CharacterSpace.compContinuousMap q
    let e := Equiv.ofBijective f (character_pullback_bijective q hq hker)
    let h : characterSpace ℂ B ≃ₜ characterSpace ℂ A :=
      Continuous.homeoOfEquivCompactToT2 (f := e) f.continuous
    exact ⟨h, fun _ _ => rfl, fun b => ⟨homeoFundamentalGroup h b, fun _ => rfl⟩⟩
