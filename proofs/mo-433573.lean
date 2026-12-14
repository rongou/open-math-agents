import OMAStatements.S_mo_433573

/- Crux. For every universe u, field k : Type u, and B = Spec k, take T
to be the affine plane over k and X the product of the projective line
and the affine line over k. For every infinite k, let Y be the
scheme-theoretic closure in T × ℙ¹ of the graph of x/y over D(y).
The projection f : Y → T and the closed immersion V(y) → T form a
completely decomposed proper family. For every extension field K of k
and every K-valued point of T in D(y), there is at most one lift to Y.
For every K-valued point of Y above V(y), the morphisms g₀, g₁ : Y → X
given by (direction, 0) and (direction, y) agree on that point.
The two morphisms have distinct images of the generic point of Y,
and for every a : k the direction [a:1] occurs in the image under g₀
of the fiber of f at the origin. Consequently, every closed subscheme
of T × X containing the generic graph point of g₀ has an infinite fiber
over the origin and cannot be finite over T. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_433573
open scoped Classical AlgebraicGeometry
open HomogeneousLocalization

universe u

namespace OMA.Mo433573

variable {B T V X : Scheme.{u}} {t : T ⟶ B} {s : X ⟶ B}

private noncomputable abbrev graphCycles [IsSeparated s]
    (g : Fin 2 → (T ⟶ X)) (hg : ∀ i, g i ≫ s = t) : FiniteCycles t s where
  count := 2
  carrier _ := T
  incl i := pullback.lift (𝟙 T) (g i) (by simpa using (hg i).symm)
  closed i := by
    have h := hg i
    subst t
    exact inferInstanceAs (IsClosedImmersion
      (pullback.lift (𝟙 _) (g i) (Category.id_comp (g i ≫ s))))
  finite i := by
    simpa only [pullback.lift_fst] using (inferInstance : IsFinite (𝟙 T))
  coeff := ![1, -1]

private noncomputable def graphFiberPoint {K : Type u} [Field K]
    (a : Spec (CommRingCat.of K) ⟶ B) (h : Spec (CommRingCat.of K) ⟶ X)
    (hh : h ≫ s = a) : (pullback a s : Scheme.{u}) :=
  (pullback.lift (𝟙 _) h (by simpa using hh.symm) : _ ⟶ pullback a s)
    (IsLocalRing.closedPoint K)

private lemma graphCycles_values [IsSeparated s]
    (g : Fin 2 → (T ⟶ X)) (hg : ∀ i, g i ≫ s = t)
    (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ B)
    (x : Spec (CommRingCat.of K) ⟶ T) (hx : x ≫ t = a)
    (q : (pullback a s : Scheme.{u})) :
    (graphCycles g hg).values K a x hx q =
      (if graphFiberPoint a (x ≫ g 0) (by simpa [Category.assoc, hg] using hx) = q
        then 1 else 0) -
      (if graphFiberPoint a (x ≫ g 1) (by simpa [Category.assoc, hg] using hx) = q
        then 1 else 0) := by
  classical
  let A := graphCycles g hg
  have hi (i : Fin 2) : A.incl i ≫ pullback.fst t s = 𝟙 T := by
    simp only [A, graphCycles, pullback.lift_fst]
  have term (i : Fin 2) :
      (if h : ∃ z : (pullback (A.incl i ≫ pullback.fst t s) x : Scheme.{u}),
          A.fiberMap i a x hx z = q then
        let R := (pullback (A.incl i ≫ pullback.fst t s) x).presheaf.stalk h.choose
        A.coeff i * ((Module.length R R).toNat : ℤ)
      else 0) =
      A.coeff i * (if graphFiberPoint a (x ≫ g i)
        (by simpa [Category.assoc, hg] using hx) = q then 1 else 0) := by
    let P : Scheme.{u} := pullback (A.incl i ≫ pullback.fst t s) x
    let p : P ⟶ Spec (CommRingCat.of K) := pullback.snd _ _
    haveI : IsIso (A.incl i ≫ pullback.fst t s) :=
      (congrArg (fun m : T ⟶ T => IsIso m) (hi i)).mpr (Iso.refl T).isIso_hom
    haveI : IsIso p := inferInstanceAs (IsIso (pullback.snd _ _))
    have hp (z : P) : p z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    have hm : A.fiberMap i a x hx =
        p ≫ pullback.lift (𝟙 _) (x ≫ g i) (by simpa [Category.assoc, hg] using hx.symm) := by
      apply pullback.hom_ext
      · simp only [FiniteCycles.fiberMap, pullback.lift_fst, Category.assoc, Category.comp_id, p]
      · simp only [FiniteCycles.fiberMap, pullback.lift_snd, Category.assoc]
        change pullback.fst (A.incl i ≫ pullback.fst t s) x ≫ (A.incl i ≫ pullback.snd t s) = _
        have h₁ : A.incl i ≫ pullback.snd t s = g i := by simp only [A, graphCycles, pullback.lift_snd]
        rw [h₁, ← Category.assoc p, ← pullback.condition]
        let p₁ : P ⟶ T := pullback.fst _ _
        exact (by simpa only [Category.comp_id] using
          (congrArg (fun m : T ⟶ T => (p₁ ≫ m) ≫ g i) (hi i)).symm)
    have ht (z : P) : A.fiberMap i a x hx z =
        graphFiberPoint a (x ≫ g i) (by simpa [Category.assoc, hg] using hx) := by
      rw [hm, Scheme.Hom.comp_apply, hp]
      rfl
    have he : (∃ z : P, A.fiberMap i a x hx z = q) ↔
        graphFiberPoint a (x ≫ g i) (by simpa [Category.assoc, hg] using hx) = q := by
      constructor
      · rintro ⟨z, hz⟩
        exact (ht z).symm.trans hz
      · intro h
        exact ⟨inv p (IsLocalRing.closedPoint K), (ht _).trans h⟩
    split
    · rename_i h
      rw [if_pos (he.mp h)]
      have hlen : Module.length (P.presheaf.stalk h.choose) (P.presheaf.stalk h.choose) = 1 := by
        let e := (stalkClosedPointIso (CommRingCat.of K)).symm ≪≫
          (eqToIso (congrArg (fun z => (Spec (CommRingCat.of K)).presheaf.stalk z) (hp h.choose))).symm ≪≫
          asIso (p.stalkMap h.choose)
        letI : Field (P.presheaf.stalk h.choose) :=
          (e.commRingCatIsoToRingEquiv.symm.isField (Field.toIsField K)).toField
        exact Module.length_eq_one _ _
      change A.coeff i * ((Module.length (P.presheaf.stalk h.choose)
        (P.presheaf.stalk h.choose)).toNat : ℤ) = _
      simp [hlen]
    · rename_i h
      rw [if_neg (he.not.mp h), mul_zero]
  unfold FiniteCycles.values
  change (∑ i : Fin 2,
      if h : ∃ z : (pullback (A.incl i ≫ pullback.fst t s) x : Scheme.{u}),
          A.fiberMap i a x hx z = q then
        let R := (pullback (A.incl i ≫ pullback.fst t s) x).presheaf.stalk h.choose
        A.coeff i * ((Module.length R R).toNat : ℤ)
      else 0) = _
  simp only [term, Fin.sum_univ_two]
  simp [A, sub_eq_add_neg]
  split <;> simp

private lemma graphCycles_isFiniteCorrespondence [IsSeparated s]
    (g : Fin 2 → (T ⟶ X)) (hg : ∀ i, g i ≫ s = t) :
    IsFiniteCorrespondence (graphCycles g hg).values := by
  have restrictGraph {W : Scheme.{u}} (f : W ⟶ T) :
      (graphCycles g hg).values.restrict f =
        (graphCycles (fun i => f ≫ g i) (by simp [Category.assoc, hg])).values := by
    funext K hK a x hx q
    simp only [FiberValues.restrict, graphCycles_values, Category.assoc]
  refine ⟨⟨⊤, by simp, graphCycles g hg, rfl⟩, ?_, ?_⟩
  · intro x
    exact ⟨_, restrictGraph (T.fromSpecResidueField x)⟩
  · intro R _ _ _ f
    refine ⟨_, ?_, restrictGraph f⟩
    intro i
    simpa only [graphCycles, pullback.lift_fst] using (inferInstance : Flat (𝟙 _))

private lemma range_of_values_ne_zero (A : FiniteCycles t s)
    {K : Type u} [Field K] {a : Spec (CommRingCat.of K) ⟶ B}
    {x : Spec (CommRingCat.of K) ⟶ T} {hx : x ≫ t = a}
    {q : (pullback a s : Scheme.{u})} (h : A.values K a x hx q ≠ 0) :
    ∃ i, pullback.lift (pullback.fst a s ≫ x) (pullback.snd a s)
      (by rw [Category.assoc, hx, pullback.condition]) q ∈ Set.range (A.incl i) := by
  classical
  let m : pullback a s ⟶ pullback t s :=
    pullback.lift (pullback.fst a s ≫ x) (pullback.snd a s)
      (by rw [Category.assoc, hx, pullback.condition])
  change ∃ i, m q ∈ Set.range (A.incl i)
  by_contra! H
  apply h
  unfold FiniteCycles.values
  apply Finset.sum_eq_zero
  intro i _
  apply dif_neg
  rintro ⟨z, rfl⟩
  have e : A.fiberMap i a x hx ≫ m =
      pullback.fst (A.incl i ≫ pullback.fst t s) x ≫ A.incl i := by
    apply pullback.hom_ext
    · simp only [m, FiniteCycles.fiberMap, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, pullback.condition]
    · simp only [m, FiniteCycles.fiberMap, Category.assoc, pullback.lift_snd]
  apply H i
  let p₁ : pullback (A.incl i ≫ pullback.fst t s) x ⟶ A.carrier i := pullback.fst _ _
  exact ⟨p₁ z, (congrArg (fun f : pullback (A.incl i ≫ pullback.fst t s) x ⟶
    pullback t s => f z) e).symm⟩

private lemma obstruction [IsSeparated s] (f : V ⟶ T)
    (g : Fin 2 → (V ⟶ X)) (hg : ∀ i, g i ≫ s = f ≫ t)
    (e : V) (he : IsGenericPoint e Set.univ)
    (ht : IsGenericPoint (f e) Set.univ) (hne : g 0 e ≠ g 1 e)
    (o : T) (hinf : (g 0 '' (f ⁻¹' {o})).Infinite)
    (d : FiberValues t s) (hd : IsFiniteCorrespondence d)
    (hr : d.restrict f = (graphCycles g hg).values) : False := by
  classical
  obtain ⟨U, hU, A, hA⟩ := hd.1
  have hm : f e ∈ U := by
    by_contra hn
    have hb : (U : Set T) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z
      exact (ht.specializes (Set.mem_univ z)).mem_closed U.2.isClosed_compl hn
    have h := hU (f e)
    simpa [hb] using h
  let K : Type u := V.residueField e
  letI : Field K := inferInstanceAs (Field (V.residueField e))
  let R := CommRingCat.of K
  let y : Spec R ⟶ V := V.fromSpecResidueField e
  let x : Spec R ⟶ T := y ≫ f
  let a := x ≫ t
  have hsub : Set.range x ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    change f (y p) ∈ U
    have hy : y p = e := Scheme.fromSpecResidueField_apply e p
    rwa [hy]
  let x' : Spec R ⟶ U := IsOpenImmersion.lift U.ι x hsub
  have hx' : x' ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  have ha : y ≫ (f ≫ t) = a := (Category.assoc _ _ _).symm
  have hy (i : Fin 2) : (y ≫ g i) ≫ s = a :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun h : V ⟶ B => y ≫ h) (hg i)).trans ha)
  let q := graphFiberPoint (s := s) a (y ≫ g 0) (hy 0)
  have hproj (i : Fin 2) :
      pullback.snd a s (graphFiberPoint a (y ≫ g i) (hy i)) = g i e := by
    let p : Spec R := IsLocalRing.closedPoint K
    let m : Spec R ⟶ pullback a s :=
      pullback.lift (𝟙 _) (y ≫ g i) ((Category.id_comp a).trans (hy i).symm)
    have h₁ : m ≫ pullback.snd a s = y ≫ g i := pullback.lift_snd _ _ _
    have h₂ : y p = e := Scheme.fromSpecResidueField_apply e p
    exact (congrArg (fun h : Spec R ⟶ X => h p) h₁).trans (congrArg (g i) h₂)
  have hq : graphFiberPoint (s := s) a (y ≫ g 1) (hy 1) ≠ q := by
    intro h
    exact hne ((hproj 0).symm.trans ((congrArg (pullback.snd a s : _) h.symm).trans (hproj 1)))
  have hval : d K a x rfl q ≠ 0 := by
    have hh := congrArg (fun c : FiberValues (f ≫ t) s => c K a y ha q) hr
    change d K a x rfl q = _ at hh
    rw [hh, graphCycles_values g hg K a y ha q]
    simp only [if_pos (show graphFiberPoint a (y ≫ g 0) (hy 0) = q from rfl),
      if_neg hq, sub_zero]
    exact one_ne_zero
  have hv : A.values K a x rfl q ≠ 0 := by
    have hxa : x' ≫ (U.ι ≫ t) = a := by rw [← Category.assoc, hx']
    have hh := congrArg (fun c : FiberValues (U.ι ≫ t) s => c K a x' hxa q) hA
    change d K a (x' ≫ U.ι) _ q = A.values K a (x' ≫ U.ι) _ q at hh
    simp only [hx'] at hh
    rwa [← hh]
  obtain ⟨i, hi⟩ := range_of_values_ne_zero A hv
  let n : V ⟶ pullback t s := pullback.lift f (g 0) (hg 0).symm
  have hne' : n e ∈ Set.range (A.incl i) := by
    let j : pullback a s ⟶ pullback t s :=
      pullback.lift (pullback.fst a s ≫ x) (pullback.snd a s)
        (by rw [Category.assoc, pullback.condition])
    have hh : pullback.lift (𝟙 (Spec R)) (y ≫ g 0)
        ((Category.id_comp a).trans (hy 0).symm) ≫ j = y ≫ n := by
      apply pullback.hom_ext <;>
        simp only [j, n, x, Category.assoc, pullback.lift_fst_assoc,
          pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd, Category.id_comp]
    change j q ∈ _ at hi
    have hpoint : j q = n e := by
      let p : Spec R := IsLocalRing.closedPoint K
      exact (congrArg (fun h : Spec R ⟶ pullback t s => h p) hh).trans
        (congrArg n (Scheme.fromSpecResidueField_apply e p))
    rwa [hpoint] at hi
  haveI : IsClosedImmersion (A.incl i) := A.closed i
  have hf (v : V) : n v ∈ Set.range (A.incl i) :=
    ((he.specializes (Set.mem_univ v)).map n.continuous).mem_closed
      (A.incl i).isClosedEmbedding.isClosed_range hne'
  let p := A.incl i ≫ pullback.fst t s
  haveI : IsFinite p := A.finite i
  apply hinf
  refine ((p.finite_preimage_singleton o).image (A.incl i ≫ pullback.snd t s)).subset ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨w, hw⟩ := hf v
  refine ⟨w, ?_, ?_⟩
  · change p w = o
    have hn : n ≫ pullback.fst t s = f := pullback.lift_fst _ _ _
    calc
      p w = pullback.fst t s (A.incl i w) := rfl
      _ = pullback.fst t s (n v) := congrArg (pullback.fst t s : _) hw
      _ = f v := congrArg (fun h : V ⟶ T => h v) hn
      _ = o := hv
  · have hn : n ≫ pullback.snd t s = g 0 := pullback.lift_snd _ _ _
    calc
      (A.incl i ≫ pullback.snd t s) w = pullback.snd t s (A.incl i w) := rfl
      _ = pullback.snd t s (n v) := congrArg (pullback.snd t s : _) hw
      _ = g 0 v := congrArg (fun h : V ⟶ X => h v) hn

private lemma graphFiberPoint_congr {K : Type u} [Field K]
    {a : Spec (CommRingCat.of K) ⟶ B}
    {x y : Spec (CommRingCat.of K) ⟶ X} (hx : x ≫ s = a) (hy : y ≫ s = a)
    (h : x = y) : graphFiberPoint a x hx = graphFiberPoint a y hy := by
  subst y
  rfl

private lemma graphCycles_cancel [IsSeparated s]
    {g : Fin 2 → (T ⟶ X)} {hg : ∀ i, g i ≫ s = t}
    (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ B)
    (x : Spec (CommRingCat.of K) ⟶ T) (hx : x ≫ t = a)
    (h : x ≫ g 0 = x ≫ g 1) :
    (graphCycles g hg).values K a x hx = 0 := by
  funext q
  change (graphCycles g hg).values K a x hx q = (0 : ℤ)
  rw [graphCycles_values]
  have he := graphFiberPoint_congr (s := s)
    (by rw [Category.assoc, hg, hx]) (by rw [Category.assoc, hg, hx]) h
  rw [he, sub_self]

private noncomputable def zeroCycles (t : T ⟶ B) (s : X ⟶ B) : FiniteCycles t s where
  count := 0
  carrier _ := T
  incl i := i.elim0
  closed i := i.elim0
  finite i := i.elim0
  coeff := Fin.elim0

private abbrev zeroValues (t : T ⟶ B) (s : X ⟶ B) : FiberValues t s :=
  fun _ _ _ _ _ _ => 0

private lemma zeroCycles_values (t : T ⟶ B) (s : X ⟶ B) :
    (zeroCycles t s).values = zeroValues t s := by
  funext K hK a x hx q
  unfold FiniteCycles.values
  change (∑ i : Fin 0, _) = (0 : ℤ)
  exact Finset.sum_eq_zero fun i _ => i.elim0

private lemma zero_isFiniteCorrespondence (t : T ⟶ B) (s : X ⟶ B) :
    IsFiniteCorrespondence (zeroValues t s) := by
  refine ⟨⟨⊤, by simp, zeroCycles t s, by rw [zeroCycles_values]⟩, ?_, ?_⟩
  · intro x
    exact ⟨zeroCycles _ _, (zeroCycles_values _ _).symm⟩
  · intro R _ _ _ f
    exact ⟨zeroCycles _ _, (fun i => i.elim0), (zeroCycles_values _ _).symm⟩

private structure BlowupData (B : Scheme.{u}) where
  X : Scheme.{u}
  T : Scheme.{u}
  s : X ⟶ B
  t : T ⟶ B
  sFinite : IsSeparatedFiniteType s
  sSmooth : Smooth s
  tFinite : IsSeparatedFiniteType t
  Y : Fin 2 → Scheme.{u}
  f : ∀ i, Y i ⟶ T
  fFinite : ∀ i, IsSeparatedFiniteType (f i ≫ t)
  cover : IsGeneratingCdhCover f
  g : Fin 2 → (Y 0 ⟶ X)
  graphOver : ∀ i, g i ≫ s = f 0 ≫ t
  good : T.Opens
  uniqueLift : ∀ (K : Type u) [Field K] (x y : Spec (CommRingCat.of K) ⟶ Y 0),
    x ≫ f 0 = y ≫ f 0 → f 0 (x (IsLocalRing.closedPoint K)) ∈ good → x = y
  cancel : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ Y 0),
    f 0 (x (IsLocalRing.closedPoint K)) ∉ good → x ≫ g 0 = x ≫ g 1
  badImage : ∀ p, f 1 p ∉ good
  e : Y 0
  eGeneric : IsGenericPoint e Set.univ
  feGeneric : IsGenericPoint (f 0 e) Set.univ
  different : g 0 e ≠ g 1 e
  o : T
  directions : (g 0 '' (f 0 ⁻¹' {o})).Infinite

private lemma blowup_obstruction (G : BlowupData B) :
    ¬ IsCdhSheafOfFiniteCorrespondences G.s := by
  classical
  letI : IsSeparated G.s := G.sFinite.1
  let A := graphCycles G.g G.graphOver
  let c : (i : Fin 2) → FiberValues (G.f i ≫ G.t) G.s :=
    Fin.cases A.values (fun i => zeroValues (G.f i.succ ≫ G.t) G.s)
  have hc : ∀ i, IsFiniteCorrespondence (c i) := by
    refine Fin.cases ?_ (fun i => ?_)
    · exact graphCycles_isFiniteCorrespondence G.g G.graphOver
    · exact zero_isFiniteCorrespondence _ _
  have hc0 : c 0 = A.values := rfl
  have hk : Compatible G.f c := by
    intro i j
    fin_cases i <;> fin_cases j
    · intro K _ a x y hx hy h
      change A.values K a x hx = A.values K a y hy
      by_cases hgood : G.f 0 (x (IsLocalRing.closedPoint K)) ∈ G.good
      · have e := G.uniqueLift K x y h hgood
        subst y
        rfl
      · have ep := congrArg (fun m : Spec (CommRingCat.of K) ⟶ G.T =>
          m (IsLocalRing.closedPoint K)) h
        have hgood' : G.f 0 (y (IsLocalRing.closedPoint K)) ∉ G.good :=
          fun hm => hgood (ep.symm ▸ hm)
        exact (graphCycles_cancel K a x hx (G.cancel K x hgood)).trans
          (graphCycles_cancel K a y hy (G.cancel K y hgood')).symm
    · intro K _ a x y hx hy h
      change A.values K a x hx = fun _ => 0
      have ep := congrArg (fun m : Spec (CommRingCat.of K) ⟶ G.T =>
        m (IsLocalRing.closedPoint K)) h
      exact graphCycles_cancel K a x hx (G.cancel K x (ep.symm ▸ G.badImage _))
    · intro K _ a x y hx hy h
      change (fun _ => 0) = A.values K a y hy
      have ep := congrArg (fun m : Spec (CommRingCat.of K) ⟶ G.T =>
        m (IsLocalRing.closedPoint K)) h
      exact (graphCycles_cancel K a y hy (G.cancel K y (ep ▸ G.badImage _))).symm
    · intros
      rfl
  intro H
  obtain ⟨d, ⟨hd, hd'⟩, _⟩ := H G.t G.tFinite 2 G.Y G.f G.fFinite G.cover c hc hk
  exact obstruction (G.f 0) G.g G.graphOver G.e G.eGeneric G.feGeneric G.different G.o
    G.directions d hd ((hd' 0).trans hc0)

noncomputable section

variable (k : Type u) [Field k]

private abbrev grading := MvPolynomial.homogeneousSubmodule (Fin 2) k

local instance : GradedAlgebra (grading k) := MvPolynomial.gradedAlgebra

private def constantRingHom : k →+* grading k 0 where
  toFun x := ⟨MvPolynomial.C x, MvPolynomial.isHomogeneous_C (Fin 2) x⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' x y := Subtype.ext (map_add MvPolynomial.C x y)
  map_mul' x y := Subtype.ext (map_mul MvPolynomial.C x y)

private lemma constantRingHom_bijective : Function.Bijective (constantRingHom k) := by
  constructor
  · intro a b h
    exact (MvPolynomial.C_injective (σ := Fin 2) k) (congrArg Subtype.val h)
  · rintro ⟨p, hp⟩
    have h : p ∈ (1 : Submodule k (MvPolynomial (Fin 2) k)) := by
      rwa [← MvPolynomial.homogeneousSubmodule_zero]
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp h
    exact ⟨a, Subtype.ext ha⟩

private def constantRingEquiv : k ≃+* grading k 0 :=
  RingEquiv.ofBijective (constantRingHom k) (constantRingHom_bijective k)

private lemma adjoin_coordinates :
    Algebra.adjoin (grading k 0) (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)) = ⊤ := by
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact algebraMap_mem _ (constantRingHom k c)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp =>
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

local instance : Algebra.FiniteType (grading k 0) (MvPolynomial (Fin 2) k) where
  out := ⟨Finset.univ.image MvPolynomial.X, by simpa using adjoin_coordinates k⟩

private abbrev chartRing (i : Fin 2) := Away (grading k) (MvPolynomial.X i)

private lemma variableDegree (i : Fin 2) : MvPolynomial.X i ∈ grading k 1 :=
  MvPolynomial.isHomogeneous_X k i

private def ratio (i j : Fin 2) : chartRing k i :=
  Away.mk (grading k) (variableDegree k i) 1 (MvPolynomial.X j) (variableDegree k j)

private lemma ratio_self (i : Fin 2) : ratio k i i = 1 := by
  apply val_injective
  simp [ratio, Away.val_mk, Localization.mk_self]

private noncomputable def chartAlgebraHom (i : Fin 2) :
    Polynomial (grading k 0) →ₐ[grading k 0] chartRing k i :=
  Polynomial.aeval (ratio k i (1 - i))

private lemma chartAlgebraHom_surjective (i : Fin 2) :
    Function.Surjective (chartAlgebraHom k i) := by
  let F := chartAlgebraHom k i
  have hs := Away.span_mk_prod_pow_eq_top (variableDegree k i) MvPolynomial.X
    (adjoin_coordinates k) (fun _ : Fin 2 => 1) (variableDegree k)
  have hh : ⊤ ≤ F.range.toSubmodule := by
    rw [← hs, Submodule.span_le]
    rintro _ ⟨n, m, hm, rfl⟩
    have hprod :
        Away.mk (grading k) (variableDegree k i) n (∏ j : Fin 2, MvPolynomial.X j ^ m j)
          (hm ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ => variableDegree k j) =
        ratio k i 0 ^ m 0 * ratio k i 1 ^ m 1 := by
      apply val_injective
      simp only [Away.val_mk, val_mul, val_pow, ratio, Localization.mk_pow, Localization.mk_mul,
        Fin.prod_univ_two]
      congr 1
      apply Subtype.ext
      have hn : n = m 0 + m 1 := by simpa [Fin.sum_univ_two] using hm.symm
      simp [hn, pow_add]
    rw [hprod]
    change _ ∈ F.range
    apply mul_mem <;> apply pow_mem
    · fin_cases i
      · change ratio k 0 0 ∈ _
        rw [ratio_self]
        exact one_mem _
      · exact ⟨Polynomial.X, by simp [F, chartAlgebraHom]⟩
    · fin_cases i
      · exact ⟨Polynomial.X, by simp [F, chartAlgebraHom]⟩
      · change ratio k 1 1 ∈ _
        rw [ratio_self]
        exact one_mem _
  exact fun x => hh (Submodule.mem_top (x := x))

private def evalPoly (i : Fin 2) : MvPolynomial (Fin 2) k →+* Polynomial (grading k 0) :=
  let f : k →+* Polynomial (grading k 0) := (Polynomial.C (R := grading k 0)).comp (constantRingHom k)
  MvPolynomial.eval₂Hom (σ := Fin 2) (R := k) (S₁ := Polynomial (grading k 0)) f (fun j : Fin 2 => if j = i then 1 else Polynomial.X)

private lemma evalPoly_unit (i : Fin 2) : IsUnit (evalPoly k i (MvPolynomial.X i)) := by
  simp [evalPoly]

private def evalChart (i : Fin 2) : chartRing k i →+* Polynomial (grading k 0) :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X (R := k) i))
    (P := Polynomial (grading k 0)) (g := evalPoly k i)
    (MvPolynomial.X i) (evalPoly_unit k i)).comp
    (algebraMap (chartRing k i) _)

private lemma evalChart_mk (i : Fin 2) (n : ℕ) (p : MvPolynomial (Fin 2) k)
    (hp : p ∈ grading k (n • (1 : ℕ))) :
    evalChart k i (Away.mk (grading k) (variableDegree k i) n p hp) = evalPoly k i p := by
  simp only [evalChart, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk, Localization.mk_eq_mk']
  unfold IsLocalization.Away.lift
  apply (IsLocalization.lift_mk'_spec _ _ _ _).2
  change _ = (evalPoly k i) (MvPolynomial.X i ^ n) * _
  simp [evalPoly]

private lemma chartAlgebraHom_injective (i : Fin 2) :
    Function.Injective (chartAlgebraHom k i) := by
  have h : (evalChart k i).comp (chartAlgebraHom k i).toRingHom = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro c
      obtain ⟨a, rfl⟩ := (constantRingHom_bijective k).2 c
      have hc : algebraMap (grading k 0) (chartRing k i) (constantRingHom k a) =
          Away.mk (grading k) (variableDegree k i) 0 (MvPolynomial.C a)
            (by simpa using MvPolynomial.isHomogeneous_C (Fin 2) a) := by
        apply val_injective
        rw [HomogeneousLocalization.algebraMap_eq, Away.val_mk]
        change val (HomogeneousLocalization.mk (x := Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin 2) k))
          {deg := 0, num := constantRingHom k a, den := 1, den_mem := one_mem _}) = _
        rw [val_mk]
        rfl
      change evalChart k i ((chartAlgebraHom k i) (Polynomial.C _)) = _
      rw [← Polynomial.algebraMap_eq, AlgHom.commutes, hc, evalChart_mk]
      simp [evalPoly]
    · have hi : 1 - i ≠ i := by fin_cases i <;> decide
      change evalChart k i ((chartAlgebraHom k i) Polynomial.X) = Polynomial.X
      rw [chartAlgebraHom, Polynomial.aeval_X, ratio, evalChart_mk]
      simp [evalPoly, hi]
  exact Function.LeftInverse.injective (g := evalChart k i) (fun a => DFunLike.congr_fun h a)

private noncomputable def chartEquiv (i : Fin 2) :
    Polynomial (grading k 0) ≃ₐ[grading k 0] chartRing k i :=
  AlgEquiv.ofBijective (chartAlgebraHom k i)
    ⟨chartAlgebraHom_injective k i, chartAlgebraHom_surjective k i⟩

private abbrev affineLine := Spec (CommRingCat.of (Polynomial k))

private def affineLineMap : affineLine k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

private lemma affineLine_smooth : Smooth (affineLineMap k) := by
  rw [affineLineMap, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap k (Polynomial k)).Smooth
  rw [RingHom.smooth_algebraMap]
  haveI : Algebra.Smooth k (MvPolynomial Unit k) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv k Unit)

private abbrev projectiveLine := Proj (grading k)

private def projectiveLineMap : projectiveLine k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (grading k) ≫ Spec.map (CommRingCat.ofHom (constantRingEquiv k).toRingHom)

private lemma spec_map_iso {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  haveI : IsIso (CommRingCat.ofHom e.toRingHom) := e.toCommRingCatIso.isIso_hom
  infer_instance

private lemma projectiveLine_proper : IsProper (projectiveLineMap k) := by
  haveI := spec_map_iso (constantRingEquiv k)
  unfold projectiveLineMap
  infer_instance

private def projectiveChartEquiv (i : Fin 2) : Polynomial k ≃+* chartRing k i :=
  (Polynomial.mapEquiv (constantRingEquiv k)).trans (chartEquiv k i).toRingEquiv

private def standardChart (i : Fin 2) : affineLine k ⟶ projectiveLine k :=
  Spec.map (CommRingCat.ofHom (projectiveChartEquiv k i).symm.toRingHom) ≫
    Proj.awayι (grading k) (MvPolynomial.X i) (variableDegree k i) Nat.zero_lt_one

private lemma standardChart_open (i : Fin 2) : IsOpenImmersion (standardChart k i) := by
  haveI := spec_map_iso (projectiveChartEquiv k i).symm
  unfold standardChart
  infer_instance

private lemma standardChart_over (i : Fin 2) :
    standardChart k i ≫ projectiveLineMap k = affineLineMap k := by
  unfold standardChart projectiveLineMap affineLineMap
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  apply RingHom.ext
  intro a
  change (projectiveChartEquiv k i).symm (algebraMap (grading k 0) (chartRing k i)
    (constantRingEquiv k a)) = Polynomial.C a
  apply (projectiveChartEquiv k i).injective
  rw [RingEquiv.apply_symm_apply]
  change _ = chartEquiv k i (Polynomial.map (constantRingEquiv k).toRingHom (Polynomial.C a))
  rw [Polynomial.map_C, ← Polynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

private lemma projectiveLine_smooth : Smooth (projectiveLineMap k) := by
  let U := fun i : Fin 2 => Proj.basicOpen (grading k) (MvPolynomial.X i)
  have hU : ⨆ i, U i = ⊤ :=
    Proj.iSup_basicOpen_eq_top' (grading k) MvPolynomial.X
      (fun i : Fin 2 => ⟨1, variableDegree k i⟩) (adjoin_coordinates k)
  let C := (projectiveLine k).openCoverOfIsOpenCover U hU
  let I (i : Fin 2) := Proj.basicOpenIsoSpec (grading k) (MvPolynomial.X i)
    (variableDegree k i) Nat.zero_lt_one
  letI (i : C.I₀) : IsAffine (C.X i) := by
    let j : Fin 2 := i
    change IsAffine ((U j).toScheme)
    exact @IsAffine.of_isIso _ _ (I j).hom (I j).isIso_hom inferInstance
  rw [HasRingHomProperty.iff_of_source_openCover (P := @Smooth) C]
  intro i
  rw [← HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
  change Smooth ((U i).ι ≫ projectiveLineMap k)
  let D := Scheme.Spec.mapIso (projectiveChartEquiv k i).toCommRingCatIso.op
  let E := (I i) ≪≫ D
  have he : E.hom ≫ affineLineMap k = (U i).ι ≫ projectiveLineMap k := by
    rw [← standardChart_over k i]
    change ((I i).hom ≫ D.hom) ≫ (D.inv ≫ (I i).inv ≫ (U i).ι) ≫
      projectiveLineMap k = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← he]
  haveI := affineLine_smooth k
  infer_instance

end

noncomputable section

variable {B T U P W : Scheme.{u}}

private lemma closed_residue_iso (i : U ⟶ T) [IsClosedImmersion i] (x : U) :
    IsIso (i.residueFieldMap x) := by
  let φ := i.residueFieldMap x
  have hs : Function.Surjective φ := by
    intro a
    obtain ⟨b, rfl⟩ := U.residue_surjective x a
    obtain ⟨c, rfl⟩ := i.stalkMap_surjective x b
    refine ⟨T.residue (i x) c, ?_⟩
    exact congrArg (fun h : T.presheaf.stalk (i x) ⟶ U.residueField x => h c)
      (Scheme.residue_residueFieldMap i x)
  exact (RingEquiv.ofBijective φ.hom ⟨φ.hom.injective, hs⟩).toCommRingCatIso.isIso_hom

private lemma field_lift_closed (i : U ⟶ T) [IsClosedImmersion i] (K : Type u) [Field K]
    (x : Spec (CommRingCat.of K) ⟶ T)
    (h : x (IsLocalRing.closedPoint K) ∈ Set.range i) :
    ∃ y : Spec (CommRingCat.of K) ⟶ U, y ≫ i = x := by
  obtain ⟨q, hq⟩ := h
  let φ := Scheme.descResidueField (Scheme.stalkClosedPointTo x)
  haveI := closed_residue_iso i q
  let ψ := inv (i.residueFieldMap q) ≫ (T.residueFieldCongr hq).hom ≫ φ
  refine ⟨Spec.map ψ ≫ U.fromSpecResidueField q, ?_⟩
  rw [Category.assoc, ← i.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc]
  simp only [ψ, IsIso.hom_inv_id_assoc, Spec.map_comp, Category.assoc,
    ← Category.assoc (Spec.map φ), Scheme.residueFieldCongr_fromSpecResidueField]
  exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K T x

private lemma residue_iso_left (i : U ⟶ T) (f : T ⟶ W) (x : U)
    [IsIso ((i ≫ f).residueFieldMap x)] : IsIso (f.residueFieldMap (i x)) := by
  let φ := f.residueFieldMap (i x)
  let ψ := i.residueFieldMap x
  have hcomp : (i ≫ f).residueFieldMap x = φ ≫ ψ := Scheme.residueFieldMap_comp i f x
  have hsurj : Function.Surjective (φ ≫ ψ) := hcomp ▸ ConcreteCategory.bijective_of_isIso
    ((i ≫ f).residueFieldMap x) |>.2
  have hφ : Function.Surjective φ := fun a => by
    obtain ⟨b, hb⟩ := hsurj (ψ a)
    exact ⟨b, ψ.hom.injective hb⟩
  exact (RingEquiv.ofBijective φ.hom ⟨φ.hom.injective, hφ⟩).toCommRingCatIso.isIso_hom

variable (t : T ⟶ B) (p : P ⟶ B) (l : U ⟶ T) (r : U ⟶ P)
    (hr : r ≫ p = l ≫ t)

private def pullbackOpen : pullback (l ≫ t) p ⟶ pullback t p :=
  pullback.lift (pullback.fst _ _ ≫ l) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

private lemma pullbackOpen_isPullback :
    IsPullback (pullback.fst (l ≫ t) p) (pullbackOpen t p l) l (pullback.fst t p) := by
  refine ⟨⟨(pullback.lift_fst _ _ _).symm⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk _ (fun s => pullback.lift s.fst (s.snd ≫ pullback.snd _ _) ?_)
    (fun s => pullback.lift_fst _ _ _) ?_ ?_
  · rw [← Category.assoc, s.condition, Category.assoc, pullback.condition]
    simp only [Category.assoc]
  · intro s
    apply pullback.hom_ext
    · simp only [pullbackOpen, Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_fst, s.condition]
    · simp only [pullbackOpen, Category.assoc, pullback.lift_snd]
  · intro s m h₁ h₂
    apply pullback.hom_ext
    · simpa only [pullback.lift_fst] using h₁
    · simpa only [pullbackOpen, Category.assoc, pullback.lift_snd] using
        congrArg (fun a => a ≫ pullback.snd t p) h₂

private lemma pullbackOpen_range :
    Set.range (pullbackOpen t p l) = pullback.fst t p ⁻¹' Set.range l := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback (pullbackOpen_isPullback t p l) Set.univ

private def graphInOpen : U ⟶ pullback (l ≫ t) p :=
  pullback.lift (𝟙 U) r ((Category.id_comp _).trans hr.symm)

private lemma graphInOpen_closed [IsSeparated p] :
    IsClosedImmersion (graphInOpen t p l r hr) := by
  unfold graphInOpen
  have aux (a : U ⟶ B) (h : r ≫ p = a) :
      IsClosedImmersion (pullback.lift (𝟙 U) r ((Category.id_comp _).trans h.symm)) := by
    subst a
    infer_instance
  exact aux _ hr

private def relativeGraph : U ⟶ pullback t p :=
  graphInOpen t p l r hr ≫ pullbackOpen t p l

private lemma relativeGraph_fst :
    relativeGraph t p l r hr ≫ pullback.fst t p = l := by
  simp only [relativeGraph, graphInOpen, pullbackOpen, Category.assoc,
    pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]

private lemma relativeGraph_snd :
    relativeGraph t p l r hr ≫ pullback.snd t p = r := by
  simp only [relativeGraph, graphInOpen, pullbackOpen, Category.assoc,
    pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]

private lemma graph_closure_range [QuasiCompact (relativeGraph t p l r hr)] :
    Set.range (relativeGraph t p l r hr).imageι = closure (Set.range (relativeGraph t p l r hr)) := by
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]

private lemma pullbackOpen_open [IsOpenImmersion l] :
    IsOpenImmersion (pullbackOpen t p l) :=
  MorphismProperty.of_isPullback (pullbackOpen_isPullback t p l) inferInstance

private lemma relativeGraph_qc [IsSeparated p] [IsOpenImmersion l] [QuasiCompact l] :
    QuasiCompact (relativeGraph t p l r hr) := by
  haveI := graphInOpen_closed t p l r hr
  haveI : QuasiCompact (pullbackOpen t p l) :=
    MorphismProperty.of_isPullback (pullbackOpen_isPullback t p l) inferInstance
  unfold relativeGraph
  infer_instance

private def closureProj : (relativeGraph t p l r hr).image ⟶ T :=
  (relativeGraph t p l r hr).imageι ≫ pullback.fst t p

private def closureDirection : (relativeGraph t p l r hr).image ⟶ P :=
  (relativeGraph t p l r hr).imageι ≫ pullback.snd t p

private lemma closureProj_proper [IsProper p] : IsProper (closureProj t p l r hr) := by
  unfold closureProj
  infer_instance

private lemma closureDirection_over :
    closureDirection t p l r hr ≫ p = closureProj t p l r hr ≫ t := by
  simp only [closureDirection, closureProj, Category.assoc, pullback.condition]

private lemma toImage_closureProj :
    (relativeGraph t p l r hr).toImage ≫ closureProj t p l r hr = l := by
  rw [closureProj, Scheme.Hom.toImage_imageι_assoc, relativeGraph_fst]

private lemma toImage_closureDirection :
    (relativeGraph t p l r hr).toImage ≫ closureDirection t p l r hr = r := by
  rw [closureDirection, Scheme.Hom.toImage_imageι_assoc, relativeGraph_snd]

private lemma closureProj_lifts [IsOpenImmersion l] (q : T) (hq : q ∈ Set.range l) :
    ∃ x : (relativeGraph t p l r hr).image,
      closureProj t p l r hr x = q ∧ IsIso ((closureProj t p l r hr).residueFieldMap x) := by
  obtain ⟨v, rfl⟩ := hq
  let m := relativeGraph t p l r hr
  let f := closureProj t p l r hr
  have e : m.toImage ≫ f = l := toImage_closureProj t p l r hr
  haveI : IsIso ((m.toImage ≫ f).residueFieldMap v) := by
    rw [e]
    infer_instance
  exact ⟨m.toImage v, congrArg (fun h : U ⟶ T => h v) e, residue_iso_left m.toImage f v⟩

private lemma closureProj_unique [IsSeparated p] [IsOpenImmersion l] [QuasiCompact l]
    (K : Type u) [Field K]
    (x y : Spec (CommRingCat.of K) ⟶ (relativeGraph t p l r hr).image)
    (h : x ≫ closureProj t p l r hr = y ≫ closureProj t p l r hr)
    (hx : closureProj t p l r hr (x (IsLocalRing.closedPoint K)) ∈ Set.range l) :
    x = y := by
  let D := Spec (CommRingCat.of K)
  let v : D := IsLocalRing.closedPoint K
  let m := relativeGraph t p l r hr
  let b := graphInOpen t p l r hr
  let α := pullbackOpen t p l
  haveI : IsOpenImmersion α := pullbackOpen_open t p l
  haveI : IsClosedImmersion b := graphInOpen_closed t p l r hr
  haveI : QuasiCompact m := relativeGraph_qc t p l r hr
  let f := closureProj t p l r hr
  have lift (z : D ⟶ m.image) (hz : f (z v) ∈ Set.range l) :
      ∃ w : D ⟶ U, w ≫ m = z ≫ m.imageι := by
    have hsub : Set.range (z ≫ m.imageι) ⊆ Set.range α := by
      rw [pullbackOpen_range]
      rintro _ ⟨a, rfl⟩
      have ha : a = v := Subsingleton.elim _ _
      exact ha.symm ▸ hz
    let z' := IsOpenImmersion.lift α (z ≫ m.imageι) hsub
    have hz' : z' ≫ α = z ≫ m.imageι := IsOpenImmersion.lift_fac _ _ _
    have hmem : z' v ∈ Set.range b := by
      have h₁ : α (z' v) ∈ closure (Set.range m) := by
        rw [← graph_closure_range]
        exact ⟨z v, (congrArg (fun e : D ⟶ pullback t p => e v) hz').symm⟩
      have h₂ : z' v ∈ closure (Set.range b) := by
        rw [α.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image, ← Set.range_comp]
        exact h₁
      rwa [b.isClosedEmbedding.isClosed_range.closure_eq] at h₂
    obtain ⟨w, hw⟩ := field_lift_closed b K z' hmem
    exact ⟨w, (Category.assoc _ _ _).symm.trans
      ((congrArg (fun e => e ≫ α) hw).trans hz')⟩
  have hy : f (y v) ∈ Set.range l := congrArg (fun e : D ⟶ T => e v) h ▸ hx
  obtain ⟨x', hx'⟩ := lift x hx
  obtain ⟨y', hy'⟩ := lift y hy
  have e (z : D ⟶ m.image) (w : D ⟶ U) (hw : w ≫ m = z ≫ m.imageι) :
      w ≫ l = z ≫ f := by
    have h' := congrArg (fun e => e ≫ pullback.fst t p) hw
    simpa only [Category.assoc, m, relativeGraph_fst, f, closureProj] using h'
  have hxy : x' ≫ l = y' ≫ l := (e x x' hx').trans (h.trans (e y y' hy').symm)
  have hxy' : x' = y' := (cancel_mono l).mp hxy
  exact (cancel_mono m.imageι).mp (hx'.symm.trans (hxy' ▸ hy'))

end



noncomputable section

variable (k : Type u) [Field k]

private abbrev planeRing := MvPolynomial (Fin 2) k
private abbrev plane := Spec (CommRingCat.of (planeRing k))
private abbrev yCoordinate : planeRing k := MvPolynomial.X 1
private abbrev xCoordinate : planeRing k := MvPolynomial.X 0
private abbrev openPlaneRing := Localization.Away (yCoordinate k)
private abbrev openPlane := Spec (CommRingCat.of (openPlaneRing k))

private def planeMap : plane k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom MvPolynomial.C)

private lemma plane_finite : IsSeparatedFiniteType (planeMap k) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold planeMap
    infer_instance
  · unfold planeMap
    infer_instance
  · rw [planeMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

private def openPlaneMap : openPlane k ⟶ plane k :=
  Spec.map (CommRingCat.ofHom (algebraMap (planeRing k) (openPlaneRing k)))

private lemma openPlaneMap_open : IsOpenImmersion (openPlaneMap k) :=
  IsOpenImmersion.of_isLocalization (yCoordinate k)

private lemma openPlaneMap_qc : QuasiCompact (openPlaneMap k) := by
  unfold openPlaneMap
  infer_instance

private lemma openPlaneMap_range :
    Set.range (openPlaneMap k) = ((PrimeSpectrum.basicOpen (yCoordinate k)).1 : Set (plane k)) :=
  PrimeSpectrum.localization_away_comap_range (openPlaneRing k) (yCoordinate k)

private def height : plane k ⟶ affineLine k :=
  Spec.map (CommRingCat.ofHom ((Polynomial.aeval (yCoordinate k)).toRingHom))

private lemma height_over : height k ≫ affineLineMap k = planeMap k := by
  rw [height, affineLineMap, planeMap, ← Spec.map_comp]
  congr 1
  ext1
  apply RingHom.ext
  intro a
  exact AlgHom.commutes (Polynomial.aeval (yCoordinate k)) a

private def zeroSection : Spec (CommRingCat.of k) ⟶ affineLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))

private lemma zeroSection_over : zeroSection k ≫ affineLineMap k = 𝟙 _ := by
  rw [zeroSection, affineLineMap, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact Polynomial.eval_C

private lemma zeroSection_closed : IsClosedImmersion (zeroSection k) :=
  IsClosedImmersion.spec_of_surjective _
    (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)

private lemma zeroSection_range :
    Set.range (zeroSection k) = {q : affineLine k | Polynomial.X ∈ q.asIdeal} := by
  change Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : k))) = _
  rw [range_comap_of_surjective _ _ (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩),
    Polynomial.ker_evalRingHom]
  ext q
  simp only [PrimeSpectrum.mem_zeroLocus, Polynomial.C_0, sub_zero]
  change Ideal.span {Polynomial.X} ≤ q.asIdeal ↔ Polynomial.X ∈ q.asIdeal
  exact Ideal.span_singleton_le_iff_mem (I := q.asIdeal) (x := Polynomial.X (R := k))

private lemma height_zero_iff (q : plane k) :
    height k q ∈ Set.range (zeroSection k) ↔ q ∉ Set.range (openPlaneMap k) := by
  rw [zeroSection_range, openPlaneMap_range]
  change (Polynomial.aeval (yCoordinate k)) (Polynomial.X (R := k)) ∈ q.asIdeal ↔
    ¬ yCoordinate k ∉ q.asIdeal
  rw [Polynomial.aeval_X, not_not]

private def slope : openPlane k ⟶ affineLine k :=
  Spec.map (CommRingCat.ofHom ((Polynomial.aeval
    (algebraMap (planeRing k) (openPlaneRing k) (xCoordinate k) *
      IsLocalization.Away.invSelf (yCoordinate k))).toRingHom))

private lemma slope_over :
    slope k ≫ affineLineMap k = openPlaneMap k ≫ planeMap k := by
  rw [slope, affineLineMap, openPlaneMap, planeMap, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  exact AlgHom.commutes (Polynomial.aeval _) a

private def direction : openPlane k ⟶ projectiveLine k :=
  slope k ≫ standardChart k 1

private lemma direction_over :
    direction k ≫ projectiveLineMap k = openPlaneMap k ≫ planeMap k := by
  rw [direction, Category.assoc, standardChart_over, slope_over]

private abbrev planeGraph :=
  relativeGraph (planeMap k) (projectiveLineMap k) (openPlaneMap k) (direction k) (direction_over k)

private abbrev planeBlowup := (planeGraph k).image

private abbrev blowupProj :=
  closureProj (planeMap k) (projectiveLineMap k) (openPlaneMap k) (direction k) (direction_over k)

private abbrev blowupDirection :=
  closureDirection (planeMap k) (projectiveLineMap k) (openPlaneMap k) (direction k) (direction_over k)

private abbrev planeZero := pullback (height k) (zeroSection k)

private abbrev planeZeroIncl : planeZero k ⟶ plane k := pullback.fst _ _

private lemma planeZeroIncl_range :
    Set.range (planeZeroIncl k) = (Set.range (openPlaneMap k))ᶜ := by
  rw [planeZeroIncl, Scheme.Pullback.range_fst]
  exact Set.ext (height_zero_iff k)

private abbrev targetSpace := pullback (projectiveLineMap k) (affineLineMap k)

private def targetMap : targetSpace k ⟶ Spec (CommRingCat.of k) :=
  pullback.fst _ _ ≫ projectiveLineMap k

private lemma target_smooth : Smooth (targetMap k) := by
  haveI := projectiveLine_smooth k
  haveI := affineLine_smooth k
  unfold targetMap
  infer_instance

private lemma target_finite : IsSeparatedFiniteType (targetMap k) := by
  haveI := projectiveLine_proper k
  haveI := target_smooth k
  haveI : IsSeparated (affineLineMap k) := by unfold affineLineMap; infer_instance
  haveI : QuasiCompact (affineLineMap k) := by unfold affineLineMap; infer_instance
  exact ⟨inferInstanceAs (IsSeparated (_ ≫ _)), inferInstanceAs (QuasiCompact (_ ≫ _)), inferInstance⟩

private def graphZero : planeBlowup k ⟶ targetSpace k :=
  pullback.lift (blowupDirection k) (blowupProj k ≫ planeMap k ≫ zeroSection k) (by
    rw [Category.assoc, Category.assoc, zeroSection_over, Category.comp_id,
      closureDirection_over])

private def graphHeight : planeBlowup k ⟶ targetSpace k :=
  pullback.lift (blowupDirection k) (blowupProj k ≫ height k) (by
    rw [Category.assoc, height_over, closureDirection_over])

private lemma graph_agree (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ planeBlowup k)
    (h : blowupProj k (x (IsLocalRing.closedPoint K)) ∉ Set.range (openPlaneMap k)) :
    x ≫ graphZero k = x ≫ graphHeight k := by
  haveI := zeroSection_closed k
  obtain ⟨a, ha⟩ := field_lift_closed (zeroSection k) K (x ≫ blowupProj k ≫ height k)
    ((height_zero_iff k _).2 h)
  have hbase : a = x ≫ blowupProj k ≫ planeMap k := by
    have hh := congrArg (fun f => f ≫ affineLineMap k) ha
    simpa only [Category.assoc, zeroSection_over, Category.comp_id, height_over] using hh
  apply pullback.hom_ext
  · simp only [graphZero, graphHeight, Category.assoc, pullback.lift_fst]
  · simp only [graphZero, graphHeight, Category.assoc, pullback.lift_snd]
    simpa only [hbase, Category.assoc] using ha

private def originMap : Spec (CommRingCat.of k) ⟶ plane k :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 2 => (0 : k))))

private abbrev origin : plane k := originMap k (IsLocalRing.closedPoint k)

private def slopeSection (a : k) : Spec (CommRingCat.of k) ⟶ affineLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

private lemma slopeSection_over (a : k) : slopeSection k a ≫ affineLineMap k = 𝟙 _ := by
  rw [slopeSection, affineLineMap, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c
  exact Polynomial.eval_C

private lemma slopeSection_injective :
    Function.Injective (fun a : k => slopeSection k a (IsLocalRing.closedPoint k)) := by
  intro a b hab
  have h : Polynomial.X - Polynomial.C a ∈
      (slopeSection k a (IsLocalRing.closedPoint k)).asIdeal := by
    change Polynomial.evalRingHom a _ ∈ (IsLocalRing.closedPoint k).asIdeal
    simp
  change slopeSection k a (IsLocalRing.closedPoint k) =
    slopeSection k b (IsLocalRing.closedPoint k) at hab
  rw [hab] at h
  change Polynomial.evalRingHom b _ ∈ IsLocalRing.maximalIdeal k at h
  rw [IsLocalRing.maximalIdeal_eq_bot (R := k), Ideal.mem_bot] at h
  have h' : b - a = 0 := by simpa using h
  exact (sub_eq_zero.mp h').symm

private def lineCurveRing (a : k) : planeRing k →+* Polynomial k :=
  MvPolynomial.eval₂Hom (σ := Fin 2) (R := k) (S₁ := Polynomial k) Polynomial.C
    (fun i => if i = 0 then Polynomial.C a * Polynomial.X else Polynomial.X)

private def lineCurve (a : k) : affineLine k ⟶ plane k :=
  Spec.map (CommRingCat.ofHom (lineCurveRing k a))

private lemma lineCurve_over (a : k) : lineCurve k a ≫ planeMap k = affineLineMap k := by
  rw [lineCurve, planeMap, affineLineMap, ← Spec.map_comp]
  congr 1
  ext a
  simp [lineCurveRing]

private lemma lineCurve_origin (a : k) : zeroSection k ≫ lineCurve k a = originMap k := by
  rw [zeroSection, lineCurve, originMap, ← Spec.map_comp]
  congr 1
  ext c
  · simp [lineCurveRing]
  · fin_cases c <;> simp [lineCurveRing]

private def directionCurve (a : k) : affineLine k ⟶ projectiveLine k :=
  affineLineMap k ≫ slopeSection k a ≫ standardChart k 1

private lemma directionCurve_over (a : k) :
    directionCurve k a ≫ projectiveLineMap k = affineLineMap k := by
  simp only [directionCurve, Category.assoc, standardChart_over, slopeSection_over, Category.comp_id]

private def ambientCurve (a : k) : affineLine k ⟶ pullback (planeMap k) (projectiveLineMap k) :=
  pullback.lift (lineCurve k a) (directionCurve k a) ((lineCurve_over k a).trans
    (directionCurve_over k a).symm)

private abbrev lineFractionMap :
    Spec (CommRingCat.of (FractionRing (Polynomial k))) ⟶ affineLine k :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (FractionRing (Polynomial k))))

private def localizedCurveRing (a : k) :
    openPlaneRing k →+* FractionRing (Polynomial k) :=
  IsLocalization.Away.lift (S := openPlaneRing k) (P := FractionRing (Polynomial k))
    (g := (algebraMap (Polynomial k) (FractionRing (Polynomial k))).comp (lineCurveRing k a))
    (yCoordinate k) (by
      apply isUnit_iff_ne_zero.mpr
      simp [lineCurveRing, (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))).ne
        Polynomial.X_ne_zero])

private def localizedCurve (a : k) :
    Spec (CommRingCat.of (FractionRing (Polynomial k))) ⟶ openPlane k :=
  Spec.map (CommRingCat.ofHom (localizedCurveRing k a))

private lemma localizedCurve_over (a : k) :
    localizedCurve k a ≫ openPlaneMap k = lineFractionMap k ≫ lineCurve k a := by
  rw [localizedCurve, openPlaneMap, lineCurve, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  apply RingHom.ext
  intro v
  simp [localizedCurveRing]

private lemma localizedCurve_ratio (a : k) :
    localizedCurve k a ≫ slope k = lineFractionMap k ≫ affineLineMap k ≫ slopeSection k a := by
  rw [localizedCurve, slope, affineLineMap, slopeSection, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext1
  apply Polynomial.ringHom_ext
  · intro b
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_C]
    change localizedCurveRing k a (algebraMap (planeRing k) (openPlaneRing k) (MvPolynomial.C b)) = _
    unfold localizedCurveRing
    rw [IsLocalization.Away.lift_eq]
    simp [lineCurveRing]
  · let F := localizedCurveRing k a
    have hx : F (algebraMap (planeRing k) (openPlaneRing k) (xCoordinate k)) =
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.C a * Polynomial.X) := by
      dsimp only [F, localizedCurveRing]
      rw [IsLocalization.Away.lift_eq]
      simp [lineCurveRing]
    have hy : F (algebraMap (planeRing k) (openPlaneRing k) (yCoordinate k)) =
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X := by
      dsimp only [F, localizedCurveRing]
      rw [IsLocalization.Away.lift_eq]
      simp [lineCurveRing]
    have hi := congrArg F (IsLocalization.Away.mul_invSelf
      (S := openPlaneRing k) (yCoordinate k))
    rw [map_mul, map_one, hy] at hi
    change F ((Polynomial.aeval _ : Polynomial k →ₐ[k] openPlaneRing k) Polynomial.X) = _
    rw [Polynomial.aeval_X, map_mul, hx, map_mul, mul_assoc, hi, mul_one]
    simp

private lemma lineFractionMap_dense : DenseRange (lineFractionMap k) := by
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  change RingHom.ker (algebraMap (Polynomial k) (FractionRing (Polynomial k))) ≤ _
  rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)]
  exact bot_le

private lemma ambientCurve_in_image (a : k) (v : affineLine k) :
    ambientCurve k a v ∈ Set.range (planeGraph k).imageι := by
  have he : localizedCurve k a ≫ planeGraph k =
      lineFractionMap k ≫ ambientCurve k a := by
    apply pullback.hom_ext
    · simp only [Category.assoc, relativeGraph_fst, ambientCurve, pullback.lift_fst,
        localizedCurve_over]
    · simp only [Category.assoc, relativeGraph_snd, ambientCurve, pullback.lift_snd]
      rw [direction, ← Category.assoc, localizedCurve_ratio]
      simp only [Category.assoc, directionCurve]
  have hclosed : IsClosed ((ambientCurve k a) ⁻¹' Set.range (planeGraph k).imageι) :=
    ((planeGraph k).imageι.isClosedEmbedding.isClosed_range).preimage (ambientCurve k a).continuous
  have hs : Set.range (lineFractionMap k) ⊆
      (ambientCurve k a) ⁻¹' Set.range (planeGraph k).imageι := by
    rintro _ ⟨w, rfl⟩
    refine ⟨(planeGraph k).toImage (localizedCurve k a w), ?_⟩
    have hw := congrArg (fun f => f w) he
    exact (congrArg (fun f => f (localizedCurve k a w))
      (planeGraph k).toImage_imageι).trans hw
  exact (hclosed.closure_subset_iff.mpr hs) ((lineFractionMap_dense k) v)

private lemma blowup_directions [Infinite k] :
    (graphZero k '' (blowupProj k ⁻¹' {origin k})).Infinite := by
  let j : k → projectiveLine k := fun a => standardChart k 1
    (slopeSection k a (IsLocalRing.closedPoint k))
  haveI := standardChart_open k 1
  have hj : Function.Injective j :=
    (standardChart k 1).isOpenEmbedding.injective.comp (slopeSection_injective k)
  have hset : Set.range j ⊆
      pullback.fst (projectiveLineMap k) (affineLineMap k) ''
        (graphZero k '' (blowupProj k ⁻¹' {origin k})) := by
    rintro _ ⟨a, rfl⟩
    let q : affineLine k := zeroSection k (IsLocalRing.closedPoint k)
    obtain ⟨v, hv⟩ := ambientCurve_in_image k a q
    have h₁ : blowupProj k v = origin k := by
      calc
        _ = pullback.fst (planeMap k) (projectiveLineMap k) (ambientCurve k a q) :=
          congrArg (pullback.fst (planeMap k) (projectiveLineMap k) : _) hv
        _ = lineCurve k a q := congrArg (fun f : affineLine k ⟶ plane k => f q)
          (pullback.lift_fst _ _ _)
        _ = origin k := congrArg (fun f : Spec (CommRingCat.of k) ⟶ plane k =>
          f (IsLocalRing.closedPoint k)) (lineCurve_origin k a)
    have h₂ : blowupDirection k v = j a := by
      calc
        _ = pullback.snd (planeMap k) (projectiveLineMap k) (ambientCurve k a q) :=
          congrArg (pullback.snd (planeMap k) (projectiveLineMap k) : _) hv
        _ = directionCurve k a q := congrArg (fun f : affineLine k ⟶ projectiveLine k => f q)
          (pullback.lift_snd _ _ _)
        _ = j a := by
          change standardChart k 1 (slopeSection k a (affineLineMap k q)) = _
          exact congrArg (fun p => standardChart k 1 (slopeSection k a p)) (Subsingleton.elim _ _)
    refine ⟨graphZero k v, ⟨v, h₁, rfl⟩, ?_⟩
    exact (congrArg (fun f : planeBlowup k ⟶ projectiveLine k => f v)
      (pullback.lift_fst _ _ _)).trans h₂
  exact fun h => (Set.infinite_range_of_injective hj) (h.image _ |>.subset hset)

end

private noncomputable def blowupData (k : Type u) [Field k] [Infinite k] :
    BlowupData (Spec (CommRingCat.of k)) := by
  haveI := openPlaneMap_open k
  haveI := openPlaneMap_qc k
  haveI := projectiveLine_proper k
  haveI := zeroSection_closed k
  let Y : Fin 2 → Scheme.{u} := Fin.cases (planeBlowup k) (fun _ => planeZero k)
  let f : (i : Fin 2) → Y i ⟶ plane k :=
    Fin.cases (blowupProj k) (fun _ => planeZeroIncl k)
  let g : Fin 2 → (Y 0 ⟶ targetSpace k) := ![graphZero k, graphHeight k]
  haveI : IsProper (f 0) :=
    closureProj_proper (planeMap k) (projectiveLineMap k) (openPlaneMap k) (direction k) (direction_over k)
  haveI : IsClosedImmersion (f 1) := inferInstanceAs (IsClosedImmersion (pullback.fst (height k) (zeroSection k)))
  have hp : ∀ i, IsProper (f i) := by
    intro i
    fin_cases i
    · exact inferInstanceAs (IsProper (f 0))
    · exact inferInstanceAs (IsProper (f 1))
  have hcover : IsGeneratingCdhCover f := by
    refine ⟨Or.inr hp, fun q => ?_⟩
    by_cases hq : q ∈ Set.range (openPlaneMap k)
    · obtain ⟨p, he, hi⟩ := closureProj_lifts (planeMap k) (projectiveLineMap k)
        (openPlaneMap k) (direction k) (direction_over k) q hq
      exact ⟨0, p, he, hi⟩
    · have h : q ∈ Set.range (planeZeroIncl k) := by rwa [planeZeroIncl_range]
      obtain ⟨p, rfl⟩ := h
      exact ⟨1, p, rfl, closed_residue_iso (f 1) p⟩
  haveI : IsDomain (openPlaneRing k) := Localization.Away.isDomain (MvPolynomial.X_ne_zero (R := k) (1 : Fin 2))
  let e₀ : openPlane k := genericPoint (PrimeSpectrum (openPlaneRing k))
  let e := (planeGraph k).toImage e₀
  have he₀ : IsGenericPoint e₀ Set.univ := genericPoint_spec (PrimeSpectrum (openPlaneRing k))
  haveI : QuasiCompact (planeGraph k) := relativeGraph_qc (planeMap k)
    (projectiveLineMap k) (openPlaneMap k) (direction k) (direction_over k)
  have he : IsGenericPoint e Set.univ := by
    have h := he₀.image (planeGraph k).toImage.continuous
    rwa [Set.image_univ, (denseRange_iff_closure_range.mp
      (IsDominant.denseRange (f := (planeGraph k).toImage)))] at h
  have heq : blowupProj k e = openPlaneMap k e₀ :=
    congrArg (fun a : openPlane k ⟶ plane k => a e₀)
      (toImage_closureProj (planeMap k) (projectiveLineMap k) (openPlaneMap k)
        (direction k) (direction_over k))
  have hdense : DenseRange (openPlaneMap k) := by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    change RingHom.ker (algebraMap (planeRing k) (openPlaneRing k)) ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsLocalization.injective (openPlaneRing k)
      (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero (R := k) (1 : Fin 2))))]
    exact bot_le
  have hfe : IsGenericPoint (f 0 e) Set.univ := by
    change IsGenericPoint (blowupProj k e) Set.univ
    rw [heq]
    have h := he₀.image (openPlaneMap k).continuous
    rwa [Set.image_univ, denseRange_iff_closure_range.mp hdense] at h
  have hdif : g 0 e ≠ g 1 e := by
    intro h
    have h' := congrArg (fun z : targetSpace k =>
      pullback.snd (projectiveLineMap k) (affineLineMap k) z) h
    have h0 := congrArg (fun a : planeBlowup k ⟶ affineLine k => a e)
      (pullback.lift_snd (blowupDirection k) (blowupProj k ≫ planeMap k ≫ zeroSection k)
        (by rw [Category.assoc, Category.assoc, zeroSection_over, Category.comp_id, closureDirection_over]))
    have h1 := congrArg (fun a : planeBlowup k ⟶ affineLine k => a e)
      (pullback.lift_snd (blowupDirection k) (blowupProj k ≫ height k)
        (by rw [Category.assoc, height_over, closureDirection_over]))
    have hin : height k (blowupProj k e) ∈ Set.range (zeroSection k) :=
      ⟨planeMap k (blowupProj k e), h0.symm.trans (h'.trans h1)⟩
    exact (height_zero_iff k _).mp hin ⟨e₀, heq.symm⟩
  refine
    { X := targetSpace k
      T := plane k
      s := targetMap k
      t := planeMap k
      sFinite := target_finite k
      sSmooth := target_smooth k
      tFinite := plane_finite k
      Y := Y
      f := f
      fFinite := fun i => ?_
      cover := hcover
      g := g
      graphOver := ?_
      good := (openPlaneMap k).opensRange
      uniqueLift := closureProj_unique (planeMap k) (projectiveLineMap k)
        (openPlaneMap k) (direction k) (direction_over k)
      cancel := graph_agree k
      badImage := ?_
      e := e
      eGeneric := he
      feGeneric := hfe
      different := hdif
      o := origin k
      directions := blowup_directions k }
  · haveI := hp i
    haveI := (plane_finite k).1
    haveI := (plane_finite k).2.1
    haveI := (plane_finite k).2.2
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · intro i
    fin_cases i
    · change graphZero k ≫ targetMap k = blowupProj k ≫ planeMap k
      simp only [graphZero, targetMap, ← Category.assoc, pullback.lift_fst, closureDirection_over]
    · change graphHeight k ≫ targetMap k = blowupProj k ≫ planeMap k
      simp only [graphHeight, targetMap, ← Category.assoc, pullback.lift_fst, closureDirection_over]
  · intro p
    change planeZeroIncl k p ∉ Set.range (openPlaneMap k)
    rw [← Set.mem_compl_iff, ← planeZeroIncl_range]
    exact ⟨p, rfl⟩

end OMA.Mo433573

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433573.main) := by
  intro H
  let G := OMA.Mo433573.blowupData (ULift ℚ)
  exact OMA.Mo433573.blowup_obstruction G (H _ G.X G.s G.sFinite G.sSmooth)
