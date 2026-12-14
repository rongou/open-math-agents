import OMAStatements.S_mo_481200

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Filter
open OMA.S_mo_481200
open scoped ContDiff Manifold Topology BigOperators TensorProduct

namespace OMA

lemma fieldDeriv {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    (a : K) (ha : Transcendental k a) : ∃ D : Derivation k K K, D a = 1 := by
  classical
  let v : ({a} : Set K) := ⟨a, Set.mem_singleton a⟩
  have hs : AlgebraicIndepOn k id {a} :=
    (algebraicIndependent_singleton_iff (R := k) (x := fun z : ({a} : Set K) => (z : K)) v).mpr ha
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs
  let B := Algebra.adjoin k (Set.range ((↑) : t → K))
  let T := IntermediateField.adjoin k (Set.range ((↑) : t → K))
  letI : Algebra (↥B) (↥T) := IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin k _
  have : IsScalarTower (↥B) (↥T) K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsFractionRing (↥B) (↥T) := IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin k _
  have : Algebra.IsAlgebraic T K := ht.isAlgebraic_field
  have : Algebra.FormallyEtale T K := Algebra.FormallyEtale.of_isSeparable T K
  have : Algebra.FormallyEtale B T := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallyEtale B K := Algebra.FormallyEtale.comp B T K
  let e := ht.1.aevalEquiv
  let b : t := ⟨a, hst (Set.mem_singleton a)⟩
  let φ : MvPolynomial t k →ₐ[k] K := (Algebra.ofId B K).restrictScalars k |>.comp e.toAlgHom
  let db : B →ₗ[k] K := (φ.toLinearMap.comp (MvPolynomial.pderiv b).toLinearMap).comp e.symm.toLinearMap
  let d : Derivation k B K := Derivation.mk' db (by
    intro x y
    simp only [db, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, Algebra.smul_def, AlgHom.toLinearMap_apply, φ]
    aesop)
  let bmap : K →ₗ[K] Ω[B⁄k] →ₗ[B] K := {
    toFun := fun x => x • d.liftKaehlerDifferential
    map_add' := fun _ _ => add_smul _ _ _
    map_smul' := fun _ _ => smul_assoc _ _ _ }
  let g : K ⊗[B] Ω[B⁄k] →ₗ[K] K := TensorProduct.AlgebraTensorModule.lift bmap
  let D : Derivation k K K := (g.comp (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k B K).symm.toLinearMap).compDer (KaehlerDifferential.D k K)
  let z : B := e (MvPolynomial.X b)
  have hz : algebraMap B K z = a := by
    change (MvPolynomial.aeval ((↑) : t → K) (MvPolynomial.X b)) = a
    simp [b]
  refine ⟨D, ?_⟩
  rw [← hz]
  change g ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k B K).symm
    ((KaehlerDifferential.D k K) (algebraMap B K z))) = 1
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [g, bmap, d, db, z]

lemma transReal : ∃ a : ℝ, Transcendental ℚ (a : ℂ) := by
  have : Countable {z : ℂ // IsAlgebraic ℚ z} := Algebraic.countable ℚ ℂ
  by_contra! h
  let j : ℝ → {z : ℂ // IsAlgebraic ℚ z} := fun a => ⟨a, not_not.mp (h a)⟩
  have hj : Function.Injective j := by
    intro a b he
    have he' := congrArg (fun z : {z : ℂ // IsAlgebraic ℚ z} => z.1.re) he
    simpa only [j, Complex.ofReal_re] using he'
  have : Countable ℝ := hj.countable
  exact Cardinal.not_countable_real (Set.to_countable _)

noncomputable def center (n : ℕ) : ℝ := (1/4)^(n+1)
lemma center_pos (n : ℕ) : 0 < center n := by unfold center; positivity
noncomputable def bump (n : ℕ) : ContDiffBump (center n) :=
  ⟨center n / 4, center n / 2, by have := center_pos n; linarith, by have := center_pos n; linarith⟩

lemma outer_disj {i j : ℕ} (hne : i ≠ j) {x : ℝ}
    (hi : x ∈ Metric.ball (center i) (center i / 2)) : x ∉ Metric.ball (center j) (center j / 2) := by
  have hlt (a b : ℕ) (h : a < b) : center b ≤ center a / 4 := by
    have h' : (1/4 : ℝ)^(b+1) ≤ (1/4 : ℝ)^(a+1+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ (1/4 : ℝ) (a+1)] at h'
    simpa [center, div_eq_mul_inv] using h'
  simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at hi ⊢
  intro hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · have := hlt i j hij
    linarith [hi.1, hj.2]
  · have := hlt j i hji
    linarith [hi.2, hj.1]

lemma coeLE (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma plateau (d : Derivation ℚ ℂ ℂ) (a : ℝ) (ha : d (a : ℂ) = 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x < 0, f x = 0) ∧
      ∀ n, ∃ c : ℝ, d (c : ℂ) = 1 ∧ f =ᶠ[𝓝 (center n)] fun _ => c := by
  have hb (i : ℕ) : ContDiff ℝ ∞ (bump i : ℝ → ℝ) := (bump i).contDiff
  have hbound (i k : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (bump i : ℝ → ℝ) x‖ ≤ C :=
    (((bump i).hasCompactSupport : HasCompactSupport (bump i : ℝ → ℝ)).iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
      (ContDiff.continuous_iteratedFDeriv (coeLE k) (hb i))
  choose C hC using hbound
  let B (i : ℕ) := 1 + ∑ k ∈ Finset.range (i + 1), |C i k|
  have hB (i : ℕ) : 0 < B i := by
    have : 0 ≤ ∑ k ∈ Finset.range (i + 1), |C i k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp [B]; linarith
  let v (i : ℕ) := (1/2 : ℝ)^i
  have hchoose (i : ℕ) : ∃ q : ℚ, |a - (q : ℝ)| < v i / B i := by
    have he : 0 < v i / B i := div_pos (by dsimp [v]; positivity) (hB i)
    obtain ⟨q, hl, hu⟩ := exists_rat_btwn (show a - v i / B i < a + v i / B i by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hchoose
  let c (i : ℕ) := a - (q i : ℝ)
  let p (i : ℕ) : ℝ → ℝ := c i • (bump i : ℝ → ℝ)
  let f (x : ℝ) := ∑' i, p i x
  have pzero (i : ℕ) (x : ℝ) (hx : x ∉ Metric.ball (center i) (center i / 2)) : p i x = 0 := by
    have hb0 : bump i x = 0 := (bump i).zero_of_le_dist (le_of_not_gt hx)
    simp [p, Pi.smul_apply, hb0]
  refine ⟨f, ?_, ?_, ?_⟩
  · apply contDiff_tsum_of_eventually (v := fun _ => v)
    · exact fun i => (hb i).const_smul (c i)
    · intro k hk
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    · intro k hk
      filter_upwards [Nat.cofinite_eq_atTop ▸ eventually_ge_atTop k] with i hki x
      have hle : C i k ≤ B i := by
        have hs := Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hki))
        dsimp [B]; linarith [le_abs_self (C i k)]
      have hh : |c i| * B i ≤ v i := le_of_lt ((lt_div_iff₀ (hB i)).mp (hq i))
      have hdiff : ContDiffAt ℝ (k : ℕ∞ω) (bump i : ℝ → ℝ) x := (hb i).contDiffAt.of_le (coeLE k)
      dsimp only [p]
      rw [iteratedFDeriv_const_smul_apply hdiff]
      simpa [norm_smul, Real.norm_eq_abs] using
        (mul_le_mul_of_nonneg_left ((hC i k x).trans hle) (abs_nonneg (c i))).trans hh
  · intro x hx
    have hp (i : ℕ) : p i x = 0 := pzero i x (by
      simp only [Metric.mem_ball, Real.dist_eq, abs_lt]
      intro hh
      linarith [hh.1, center_pos i])
    simp [f, hp]
  · intro i
    refine ⟨c i, ?_, ?_⟩
    · have hh : d (algebraMap ℚ ℂ (q i)) = 0 := d.map_algebraMap _
      simpa [c, Rat.cast_def] using show d (a : ℂ) - d (algebraMap ℚ ℂ (q i)) = 1 from by rw [ha, hh, sub_zero]
    · filter_upwards [Metric.ball_mem_nhds (center i) (show 0 < center i / 4 by have := center_pos i; linarith)] with x hx
      have hi : x ∈ Metric.ball (center i) (center i / 2) := Metric.ball_subset_ball (by have := center_pos i; linarith) hx
      rw [show f x = ∑' j, p j x from rfl, tsum_eq_single i (fun j hj => pzero j x (outer_disj hj.symm hi))]
      have hb1 : bump i x = 1 := (bump i).one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      simp [p, Pi.smul_apply, hb1]

abbrev A := TrivSqZeroExt ℂ ℂ
noncomputable def twist (d : Derivation ℚ ℂ ℂ) : ℂ →+* A where
  toFun z := (⟨z, d z⟩ : A)
  map_zero' := TrivSqZeroExt.ext rfl d.map_zero
  map_one' := TrivSqZeroExt.ext rfl (by change d 1 = 0; simp)
  map_add' x y := TrivSqZeroExt.ext rfl (d.map_add x y)
  map_mul' x y := TrivSqZeroExt.ext rfl (by
    have h := TrivSqZeroExt.snd_mul (R := ℂ) (M := ℂ) (⟨x, d x⟩ : A) (⟨y, d y⟩ : A)
    exact (show d (x*y) = x • d y + MulOpposite.op y • d x from by
      simpa [smul_eq_mul, mul_comm] using d.leibniz x y).trans h.symm)

lemma artinA : IsArtinianRing A := by
  have : Module.Finite ℂ A := by
    let l : A →ₗ[ℂ] ℂ × ℂ := {
      toFun := fun a => (a.fst, a.snd)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective l (fun a b h => TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  exact IsArtinianRing.of_finite ℂ A

noncomputable def residueA : IsLocalRing.ResidueField A ≃ₐ[ℂ] ℂ := by
  let π := TrivSqZeroExt.fstHom ℂ ℂ ℂ
  have hπ : Function.Surjective π := fun z => ⟨TrivSqZeroExt.inl z, rfl⟩
  have hk := IsLocalRing.ker_eq_maximalIdeal π.toRingHom hπ
  let e : IsLocalRing.ResidueField A →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ _ π (fun a ha => show a ∈ RingHom.ker π.toRingHom from hk.symm ▸ ha)
  exact AlgEquiv.ofBijective e ⟨e.toRingHom.injective, fun z => ⟨algebraMap ℂ _ z, e.commutes z⟩⟩

lemma ringFlat {S B P : CommRingCat} (f : CommRingCat.of ℂ ⟶ B) (g : CommRingCat.of ℂ ⟶ S)
    (i : B ⟶ P) (j : S ⟶ P) (h : IsPushout f g i j) :
    letI : Algebra S P := j.hom.toAlgebra
    Module.Flat S P := by
  letI : Algebra ℂ B := f.hom.toAlgebra
  letI : Algebra ℂ S := g.hom.toAlgebra
  letI : Algebra S P := j.hom.toAlgebra
  have hf : CommRingCat.ofHom (algebraMap ℂ B) = f := by apply CommRingCat.hom_ext; rfl
  have hg : CommRingCat.ofHom (algebraMap ℂ S) = g := by apply CommRingCat.hom_ext; rfl
  have hT := CommRingCat.isPushout_tensorProduct ℂ S B
  rw [hf, hg] at hT
  let e := (h.flip.isoPushout).trans hT.isoPushout.symm
  have he : j ≫ e.hom = CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
    apply (cancel_mono hT.isoPushout.hom).mp
    dsimp [e]
    simp [Category.assoc]
    exact hT.inl_isoPushout_hom.symm
  let ea : P ≃ₐ[S] S ⊗[ℂ] B := {
    e.commRingCatIsoToRingEquiv with commutes' := fun s => ConcreteCategory.congr_hom he s }
  exact Module.Flat.of_linearEquiv ea.toLinearEquiv

abbrev J (X : TopCat) := Opens.grothendieckTopology X
noncomputable def cbIn {X : TopCat} {R S : CommRingCat}
    (f : R ⟶ S) (F : Under ((constantRings X).obj R)) : F.right ⟶ (changeBase f F).right :=
  inv ((sheafificationAdjunction (J X) CommRingCat).counit.app F.right) ≫
    (presheafToSheaf (J X) CommRingCat).map
      (pushout.inl ((sheafToPresheaf (J X) CommRingCat).map F.hom)
        ((sheafToPresheaf (J X) CommRingCat).map ((constantRings X).map f)))

lemma cbPush {X : TopCat} {R S : CommRingCat} (f : R ⟶ S)
    (F : Under ((constantRings X).obj R)) :
    IsPushout F.hom ((constantRings X).map f) (cbIn f F) (changeBase f F).hom := by
  let G := sheafToPresheaf (J X) CommRingCat
  let L := presheafToSheaf (J X) CommRingCat
  let ε := (sheafificationAdjunction (J X) CommRingCat).counit
  let l := L.map (pushout.inl (G.map F.hom) (G.map ((constantRings X).map f)))
  let r := L.map (pushout.inr (G.map F.hom) (G.map ((constantRings X).map f)))
  let T := (constantRings X).obj S
  have : IsIso (ε.app T) := by dsimp only [ε]; infer_instance
  change IsPushout F.hom ((constantRings X).map f) (inv (ε.app F.right) ≫ l) (inv (ε.app T) ≫ r)
  have h := (IsPushout.of_hasPushout (G.map F.hom) (G.map ((constantRings X).map f))).map L
  refine h.of_iso (asIso (ε.app _)) (asIso (ε.app _)) (asIso (ε.app T)) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact ε.naturality F.hom
  · exact ε.naturality ((constantRings X).map f)
  · change l ≫ 𝟙 _ = ε.app F.right ≫ inv (ε.app F.right) ≫ l
    simp
  · change r ≫ 𝟙 _ = ε.app T ≫ inv (ε.app T) ≫ r
    simp

noncomputable abbrev η {X : TopCat} (R : CommRingCat) : R ⟶ ((constantRings X).obj R).obj.obj (op ⊤) :=
  (constantSheafAdj (J X) CommRingCat (Preorder.isTerminalTop (Opens X))).unit.app R
lemma const_eval {X : TopCat} {R : CommRingCat} {P : RingSheaf X} (f : (constantRings X).obj R ⟶ P) :
    constantHomEquiv X R P f = η R ≫ f.hom.app (op ⊤) := Adjunction.homEquiv_unit _ _ _ _
lemma const_nat {X : TopCat} {R S : CommRingCat} (f : R ⟶ S) :
    η R ≫ ((constantRings X).map f).hom.app (op ⊤) = f ≫ η S :=
  (constantSheafAdj (J X) CommRingCat (Preorder.isTerminalTop (Opens X))).unit.naturality f |>.symm
noncomputable abbrev st {X : TopCat} (x : X) := TopCat.Sheaf.forget CommRingCat X ⋙ TopCat.Presheaf.stalkFunctor CommRingCat x
noncomputable abbrev ηst {X : TopCat} (x : X) (R : CommRingCat) : R ⟶ (st x).obj ((constantRings X).obj R) :=
  η R ≫ TopCat.Presheaf.germ ((constantRings X).obj R).obj ⊤ x (by simp)
lemma st_germ {X : TopCat} (x : X) {P Q : RingSheaf X} (f : P ⟶ Q) :
    TopCat.Presheaf.germ P.obj ⊤ x (by simp) ≫ (st x).map f = f.hom.app (op ⊤) ≫ TopCat.Presheaf.germ Q.obj ⊤ x (by simp) :=
  TopCat.Presheaf.stalkFunctor_map_germ _ _ _ _
lemma ηst_natural {X : TopCat} (x : X) {R S : CommRingCat} (f : R ⟶ S) :
    ηst x R ≫ (st x).map ((constantRings X).map f) = f ≫ ηst x S := by
  unfold ηst
  erw [Category.assoc, st_germ, ← Category.assoc, const_nat, Category.assoc]
lemma ηIso {X : TopCat} (x : X) (R : CommRingCat) : IsIso (ηst x R) := by
  let P : TopCat.Presheaf CommRingCat X := (CategoryTheory.Functor.const (Opens X)ᵒᵖ).obj R
  have heq : η R = (toSheafify (J X) P).app (op ⊤) := by
    change (constantSheafAdj (J X) CommRingCat (Preorder.isTerminalTop (Opens X))).unit.app R = _
    simp only [constantSheafAdj, Adjunction.comp_unit, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      constantPresheafAdj_unit_app]
    rfl
  let g : R ⟶ P.stalk x := TopCat.Presheaf.germ P ⊤ x (by simp)
  let j := (TopCat.Presheaf.stalkFunctor CommRingCat x).map (toSheafify (J X) P)
  have hh : ηst x R = g ≫ j := by
    dsimp only [g, j]
    rw [TopCat.Presheaf.stalkFunctor_map_germ]
    exact congrArg (fun (z : R ⟶ _) => z ≫ _) heq
  have hj : IsIso j := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ P
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      obtain ⟨W, wx, i, j, h⟩ := TopCat.Presheaf.germ_eq P x (by simp) (by simp) a b hab
      exact h
    · intro a
      obtain ⟨U, hu, b, rfl⟩ := TopCat.Presheaf.germ_exist P a
      refine ⟨b, ?_⟩
      exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res P (homOfLE (le_top : U ≤ ⊤)) x hu).symm b
  exact hh.symm ▸ (ConcreteCategory.isIso_iff_bijective _).mpr (((ConcreteCategory.isIso_iff_bijective j).mp hj).comp hg)

lemma st_push {X : TopCat} {A : Type} [CommRing A] (x : X)
    (f : CommRingCat.of ℂ ⟶ CommRingCat.of A)
    (O : Under ((constantRings X).obj (CommRingCat.of ℂ)))
    (F : Under ((constantRings X).obj (CommRingCat.of A))) (i : O.right ⟶ F.right)
    (H : IsPushout O.hom ((constantRings X).map f) i F.hom) :
    IsPushout (ηst x _ ≫ (st x).map O.hom) f ((st x).map i) (ηst x _ ≫ (st x).map F.hom) := by
  classical
  have : (st x).IsLeftAdjoint := inferInstance
  let u := ηst x (CommRingCat.of ℂ)
  let v := ηst x (CommRingCat.of A)
  have HR : IsIso u := ηIso x (CommRingCat.of ℂ)
  have HS : IsIso v := ηIso x (CommRingCat.of A)
  have h := H.map (st x)
  refine h.of_iso (asIso u).symm (Iso.refl _) (asIso v).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · change (st x).map O.hom ≫ 𝟙 _ = inv u ≫ u ≫ (st x).map O.hom
    simp
  · change (st x).map ((constantRings X).map f) ≫ inv v = inv u ≫ f
    apply (cancel_mono v).mp
    apply (cancel_epi u).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id_assoc]
    exact ηst_natural x f
  · rfl
  · change (st x).map F.hom ≫ 𝟙 _ = inv v ≫ v ≫ (st x).map F.hom
    simp

lemma cbFlat {X : TopCat} {A : Type} [CommRing A] (f : CommRingCat.of ℂ ⟶ CommRingCat.of A)
    (O : Under ((constantRings X).obj (CommRingCat.of ℂ))) : stalkwiseFlat (changeBase f O) := by
  intro x
  let F := changeBase f O
  have h := ringFlat _ _ _ _ (st_push x f O F (cbIn f O) (cbPush f O))
  have eq : ηst x _ ≫ (st x).map F.hom = (constantHomEquiv X _ _ F.hom) ≫ TopCat.Presheaf.germ F.right.obj ⊤ x (by simp) := by
    unfold ηst
    erw [Category.assoc, st_germ, ← Category.assoc, ← const_eval]
  erw [eq] at h
  exact h

lemma cbFiber {X : TopCat} {R S : CommRingCat} (f : R ⟶ S) (r : S ⟶ R) (hr : f ≫ r = 𝟙 R)
    (O : Under ((constantRings X).obj R)) : Nonempty (changeBase r (changeBase f O) ≅ O) := by
  let F := changeBase f O
  let FF := changeBase r F
  have h := (cbPush f O).flip.paste_horiz (cbPush r F).flip
  rw [← CategoryTheory.Functor.map_comp, hr, CategoryTheory.Functor.map_id (constantRings X)] at h
  let H := IsPushout.id_horiz O.hom
  let e := h.isoPushout ≪≫ H.isoPushout.symm
  have he : FF.hom ≫ e.hom = O.hom := by
    apply (cancel_mono H.isoPushout.hom).mp
    dsimp [e, FF]
    simp
  exact ⟨Under.isoMk e he⟩

noncomputable abbrev X := TopCat.of Circle
noncomputable abbrev O := smoothComplexAlgebra (E := EuclideanSpace ℝ (Fin 1)) Circle
noncomputable abbrev CA : RingSheaf X :=
  ⟨TopCat.presheafToTopCommRing X (TopCommRingCat.of A), by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).2
    exact (TopCat.sheafToTop (X := X) (TopCat.of A)).property⟩
noncomputable def constA (z : A) : CA.obj.obj (op (⊤ : Opens X)) := TopCat.ofHom (ContinuousMap.const _ z)
noncomputable def fromSmoothApp (U : (Opens X)ᵒᵖ) : O.right.obj.obj U ⟶ CA.obj.obj U := by
  let R : CommRingCat := O.right.obj.obj U
  let S : CommRingCat := CA.obj.obj U
  exact @CommRingCat.ofHom R S inferInstance inferInstance {
    toFun := fun f => TopCat.ofHom ⟨fun x => TrivSqZeroExt.inl (f.1 x), TrivSqZeroExt.continuous_inl.comp (ContMDiff.continuous f.2)⟩
    map_zero' := by apply TopCat.Hom.ext; apply ContinuousMap.ext; intro x; rfl
    map_one' := by apply TopCat.Hom.ext; apply ContinuousMap.ext; intro x; rfl
    map_add' := by intro a b; apply TopCat.Hom.ext; apply ContinuousMap.ext; intro x; exact map_add (TrivSqZeroExt.inlAlgHom ℂ ℂ ℂ) _ _
    map_mul' := by intro a b; apply TopCat.Hom.ext; apply ContinuousMap.ext; intro x; exact map_mul (TrivSqZeroExt.inlAlgHom ℂ ℂ ℂ) _ _ }
noncomputable def fromSmooth : O.right ⟶ CA where
  hom := {
    app := fromSmoothApp
    naturality := by intro U V i; apply CommRingCat.hom_ext; apply RingHom.ext; intro f; rfl }
noncomputable def cO (z : ℂ) : O.right.obj.obj (op (⊤ : Opens X)) := ⟨fun _ => z, contMDiff_const⟩
noncomputable def cA : (constantRings X).obj (CommRingCat.of A) ⟶ CA :=
  (constantHomEquiv X _ _).symm (CommRingCat.ofHom {
    toFun := constA
    map_zero' := by rfl
    map_one' := by rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl })
noncomputable abbrev k : CommRingCat.of ℂ ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap ℂ A)
lemma constSmooth (z : ℂ) : (constantHomEquiv X _ _ O.hom) z = cO z := by
  unfold O smoothComplexAlgebra
  erw [Equiv.apply_symm_apply]
  rfl
lemma constContinuous (z : A) : (constantHomEquiv X _ _ cA) z = constA z := by
  unfold cA
  erw [Equiv.apply_symm_apply]
  rfl
lemma const_compare (m : O.right ⟶ CA) (f : CommRingCat.of ℂ ⟶ CommRingCat.of A) :
    O.hom ≫ m = (constantRings X).map f ≫ cA ↔
      ∀ z : ℂ, m.hom.app (op ⊤) (cO z) = constA (f z) := by
  rw [← (constantHomEquiv X _ _).apply_eq_iff_eq, const_eval, const_eval]
  change η _ ≫ O.hom.hom.app (op ⊤) ≫ m.hom.app (op ⊤) = η _ ≫ ((constantRings X).map f).hom.app (op ⊤) ≫ cA.hom.app (op ⊤) ↔ _
  rw [← Category.assoc, ← const_eval, ← Category.assoc, const_nat, Category.assoc, ← const_eval]
  constructor
  · intro h z
    have hz := ConcreteCategory.congr_hom h z
    change m.hom.app (op ⊤) ((constantHomEquiv X _ _ O.hom) z) = (constantHomEquiv X _ _ cA) (f z) at hz
    erw [constSmooth, constContinuous] at hz
    exact hz
  · intro h
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    change m.hom.app (op ⊤) ((constantHomEquiv X _ _ O.hom) z) = (constantHomEquiv X _ _ cA) (f z)
    erw [constSmooth, constContinuous]
    exact h z

lemma smooth_im : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => (z : ℂ).im) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := fun z => contMDiff_coe_sphere z
  exact Complex.imCLM.contDiff.contMDiff.comp h
noncomputable def path (r : ℝ) : Circle := Circle.exp (Real.arcsin r)
lemma path_im {r : ℝ} (h₁ : -1 ≤ r) (h₂ : r ≤ 1) : (path r : ℂ).im = r := by
  change (Complex.exp ((↑(Real.arcsin r) : ℂ) * Complex.I)).im = r
  simp [Complex.exp_mul_I, ← Complex.ofReal_sin, Real.sin_arcsin h₁ h₂]
lemma path_cont : Continuous path := Circle.exp.continuous.comp Real.continuous_arcsin

lemma plateau_obstruction (d : Derivation ℚ ℂ ℂ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (fn : ∀ x < 0, f x = 0) (fp : ∀ n : ℕ, ∃ c : ℝ, d (c : ℂ) = 1 ∧ f =ᶠ[𝓝 (center n)] fun _ => c)
    (m : O.right ⟶ CA) (hm : ∀ z : ℂ, m.hom.app (op ⊤) (cO z) = constA (twist d z)) : False := by
  let fO : O.right.obj.obj (op (⊤ : Opens X)) :=
    ⟨fun x => (f (x.1 : ℂ).im : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp (hf.contMDiff.comp (smooth_im.comp contMDiff_subtype_val))⟩
  let g : ℝ → ℂ := fun r => (((m.hom.app (op ⊤) fO).hom) ⟨path r, by simp⟩).snd
  have hg : Continuous g := TrivSqZeroExt.continuous_snd.comp (((m.hom.app (op ⊤) fO).hom).continuous.comp (path_cont.subtype_mk _))
  have hloc (x : Circle) (c : ℝ) (h : (fun z : Circle => f (z : ℂ).im) =ᶠ[𝓝 x] fun _ => c) :
      (((m.hom.app (op ⊤) fO).hom) ⟨x, by simp⟩).snd = d (c : ℂ) := by
    obtain ⟨s, hs, hopen, hx⟩ := mem_nhds_iff.mp h
    let U : Opens X := ⟨s, hopen⟩
    let i : op (⊤ : Opens X) ⟶ op U := (homOfLE le_top).op
    have he : O.right.obj.map i fO = O.right.obj.map i (cO (c : ℂ)) := by
      apply Subtype.ext
      funext y
      exact congrArg Complex.ofReal (hs y.property)
    have hnat (t : O.right.obj.obj (op (⊤ : Opens X))) := ConcreteCategory.congr_hom (m.hom.naturality i) t
    have hh := (hnat fO).symm.trans (congrArg (m.hom.app (op U)) he) |>.trans (hnat (cO (c : ℂ)))
    have he' := congrArg (fun q : CA.obj.obj (op U) => (TopCat.Hom.hom q) ⟨x, hx⟩) hh
    have hc := congrArg (fun q : CA.obj.obj (op ⊤) => (TopCat.Hom.hom q) ⟨x, by simp⟩) (hm (c : ℂ))
    exact congrArg TrivSqZeroExt.snd (he'.trans hc)
  have hr₁ (n : ℕ) : center n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp (n : ℕ) : g (center n) = 1 := by
    have h := path_im (r := center n) (by linarith [center_pos n]) (hr₁ n)
    obtain ⟨c, hc, hf'⟩ := fp n
    rw [← h] at hf'
    exact (hloc _ c (hf'.comp_tendsto (smooth_im.continuous.continuousAt))).trans hc
  have hn (n : ℕ) : g (-(center n)) = 0 := by
    have h := path_im (r := -center n) (by linarith [hr₁ n]) (by linarith [center_pos n])
    have hn0 : (path (-center n) : ℂ).im < 0 := h.trans_lt (neg_lt_zero.mpr (center_pos n))
    have hmem : ∀ᶠ z : Circle in 𝓝 (path (-center n)), (z : ℂ).im < 0 :=
      smooth_im.continuous.continuousAt.eventually (gt_mem_nhds hn0)
    simpa only [Complex.ofReal_zero, map_zero] using hloc (path (-center n)) 0 (hmem.mono fun z hz => fn _ hz)
  have hlim : Tendsto center atTop (𝓝 0) := by
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hpos := hg.continuousAt.tendsto.comp hlim
  have hlim' : Tendsto (fun n => -(center n)) atTop (𝓝 0) := by simpa using hlim.neg
  have hneg := hg.continuousAt.tendsto.comp hlim'
  have h1 : g 0 = 1 := tendsto_nhds_unique hpos (by simpa only [Function.comp_def, hp] using tendsto_const_nhds (x := (1 : ℂ)))
  have h0 : g 0 = 0 := tendsto_nhds_unique hneg (by simpa only [Function.comp_def, hn] using tendsto_const_nhds (x := (0 : ℂ)))
  exact one_ne_zero (h1.symm.trans h0)

end OMA

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481200.main) := by
  intro h
  have : IsArtinianRing A := artinA
  obtain ⟨a, ha⟩ := transReal
  obtain ⟨d, hd⟩ := fieldDeriv (a : ℂ) ha
  obtain ⟨p, hp, hneg, hpos⟩ := plateau d a hd
  let f := CommRingCat.ofHom (twist d)
  let r := CommRingCat.ofHom (residueA.toAlgHom.toRingHom.comp (IsLocalRing.residue A))
  have hr : f ≫ r = 𝟙 (CommRingCat.of ℂ) := by apply CommRingCat.hom_ext; apply RingHom.ext; intro z; rfl
  let F := changeBase f O
  obtain ⟨ef⟩ := cbFiber f r hr O
  obtain ⟨e⟩ := h 1 Circle A residueA F (cbFlat f O) ef
  have H := cbPush k O
  let τ := H.desc fromSmooth cA ((const_compare fromSmooth k).mpr (by intro z; rfl))
  let m := cbIn f O ≫ e.hom.right ≫ τ
  have hm : O.hom ≫ m = (constantRings X).map f ≫ cA := by
    dsimp only [m]
    rw [← Category.assoc, (cbPush f O).w, Category.assoc, ← Category.assoc F.hom, Under.w, H.inr_desc]
  exact plateau_obstruction d p hp hneg hpos m ((const_compare m f).mp hm)
