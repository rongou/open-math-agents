import OMAStatements.S_mo_380120

/- The crux is the ordinary-point criterion via a Wronskian.
For every field k, every extension field K of k, every k-derivation d of K
such that for every x in K, d x = 0 implies x comes from k, every natural n,
and every k-linearly independent family f : Fin n → K, the following holds.
For every c : Fin n → K, if for every j : Fin n the sum over i : Fin n of
c i * d^[j.val] (f i) is zero, then c is zero. In particular, a basis
of regular differentials can have independent initial Taylor coefficients.
-/


open scoped BigOperators

noncomputable section

private theorem wronskian_injective {k K : Type*} [Field k] [Field K] [Algebra k K]
    (d : Derivation k K K) (hconst : ∀ x : K, d x = 0 → ∃ a : k, algebraMap k K a = x) :
    ∀ {n : ℕ} {f : Fin n → K}, LinearIndependent k f →
      ∀ c : Fin n → K,
        (∀ j : Fin n, ∑ i, c i * (d^[j.val]) (f i) = 0) → c = 0 := by
  intro n
  induction n with
  | zero =>
    intro f hf c hc
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro f hf c hc
    have htail : LinearIndependent k (f ∘ Fin.succ) :=
      hf.comp Fin.succ (Fin.succ_injective n)
    by_cases hzero : c 0 = 0
    · have ht := ih htail (c ∘ Fin.succ) (fun j => by
        simpa [Fin.sum_univ_succ, hzero] using hc j.castSucc)
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hzero
      · exact congrFun ht i
    · let z : Fin (n + 1) → K := fun i => (c 0)⁻¹ * c i
      have hz0 : z 0 = 1 := inv_mul_cancel₀ hzero
      have hz (j : Fin (n + 1)) : ∑ i, z i * (d^[j.val]) (f i) = 0 := by
        simp only [z, mul_assoc, ← Finset.mul_sum, hc j, mul_zero]
      have hdz : (fun i : Fin n => d (z i.succ)) = 0 := by
        apply ih htail
        intro j
        have h := congrArg d (hz j.castSucc)
        simp only [map_zero, map_sum, d.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h
        have hs := hz j.succ
        simp only [Fin.val_succ, Function.iterate_succ_apply'] at hs
        simp only [Fin.val_castSucc] at h
        rw [hs, zero_add, Fin.sum_univ_succ, hz0, d.map_one_eq_zero, mul_zero, zero_add] at h
        simpa only [Function.comp_apply, mul_comm] using h
      have hall (i : Fin (n + 1)) : d (z i) = 0 := by
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [hz0, d.map_one_eq_zero]
        · exact congrFun hdz i
      choose b hb using fun i => hconst (z i) (hall i)
      have hb0 : ∀ i, b i = 0 := by
        apply Fintype.linearIndependent_iff.mp hf b
        simpa only [Algebra.smul_def, hb, Fin.val_zero, Function.iterate_zero, id_eq] using hz 0
      simpa [hb0, hz0] using hb 0

open Matrix in
private theorem wronskian_det_ne_zero {k K : Type*} [Field k] [Field K] [Algebra k K]
    (d : Derivation k K K) (hconst : ∀ x : K, d x = 0 → ∃ a : k, algebraMap k K a = x)
    {n : ℕ} {f : Fin n → K} (hf : LinearIndependent k f) :
    (Matrix.of fun j i : Fin n => (d^[j.val]) (f i)).det ≠ 0 := by
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun j i => (d^[j.val]) (f i)
  change M.det ≠ 0
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective M.mulVecLin
  rw [injective_iff_map_eq_zero]
  intro c hc
  apply wronskian_injective d hconst hf c
  intro j
  have h := congrFun hc j
  simpa [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using h

private def jets {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (d : Derivation k A A) (m : ℕ) (ev : A →ₐ[k] k) : A →ₗ[k] (Fin m → k) :=
  LinearMap.pi fun j : Fin m => ev.toLinearMap ∘ₗ d.toLinearMap ^ j.val

private theorem jets_apply {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (d : Derivation k A A) (m : ℕ) (ev : A →ₐ[k] k) (f : A) (j : Fin m) :
    jets d m ev f j = ev ((d^[j.val]) f) := by
  change ev ((d.toLinearMap ^ j.val) f) = _
  rw [Module.End.coe_pow]
  rfl

private theorem jet_rank {k A K V : Type*}
    [Field k] [CommRing A] [Algebra k A] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (d : Derivation k A A) (D : Derivation k K K)
    (i : A →ₐ[k] K) (hi : Function.Injective i) (hd : ∀ x, i (d x) = D (i x))
    (hc : ∀ x : K, D x = 0 → ∃ a : k, algebraMap k K a = x)
    (f : V →ₗ[k] A) (hf : Function.Injective f)
    (m : ℕ) :
    ∃ u : A, u ≠ 0 ∧ ∀ ev : A →ₐ[k] k, ev u ≠ 0 →
      Module.finrank k (LinearMap.ker ((jets d m ev).comp f)) ≤ Module.finrank k V - m := by
  classical
  let s := min m (Module.finrank k V)
  let B := Module.finBasis k V
  let v : Fin s → V := B ∘ Fin.castLE (min_le_right _ _)
  have hv : LinearIndependent k v := B.linearIndependent.comp _ (Fin.castLE_injective _)
  let M : Matrix (Fin s) (Fin s) A := Matrix.of fun j l => (d^[j.val]) (f (v l))
  have hM : i M.det ≠ 0 := by
    have hli : LinearIndependent k (fun l => i (f (v l))) :=
      (hv.map' f (LinearMap.ker_eq_bot.mpr hf)).map' i.toLinearMap
        (LinearMap.ker_eq_bot.mpr hi)
    have hcomm (j : ℕ) (x : A) : i ((d^[j]) x) = (D^[j]) (i x) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hd, ih]
    change i.toRingHom M.det ≠ 0
    rw [RingHom.map_det i.toRingHom]
    change (M.map i).det ≠ 0
    exact (show M.map i = Matrix.of fun j l => (D^[j.val]) (i (f (v l))) from
      Matrix.ext fun j l => hcomm j.val _).symm ▸ wronskian_det_ne_zero D hc hli
  refine ⟨M.det, fun h => hM (h ▸ map_zero i), fun ev huv => ?_⟩
  have hm : (M.map ev).det ≠ 0 := by
    change (ev.toRingHom.mapMatrix M).det ≠ 0
    rwa [← RingHom.map_det ev.toRingHom]
  let J := (jets d m ev).comp f
  let Jv : Fin s → LinearMap.range J := fun l => ⟨J (v l), LinearMap.mem_range_self J _⟩
  let restrict : (Fin m → k) →ₗ[k] (Fin s → k) :=
    LinearMap.pi fun j : Fin s => LinearMap.proj (Fin.castLE (min_le_left _ _) j)
  have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hm
  have hli : LinearIndependent k Jv := by
    apply LinearIndependent.of_comp (restrict.comp (LinearMap.range J).subtype)
    have hEq : (restrict.comp (LinearMap.range J).subtype) ∘ Jv = (M.map ev).col := by
      funext l j
      exact jets_apply d m ev (f (v l)) (Fin.castLE (min_le_left _ _) j)
    rwa [hEq]
  have hdim := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hdim
  have hnull := J.finrank_range_add_finrank_ker
  change Module.finrank k (LinearMap.ker J) ≤ Module.finrank k V - m
  dsimp [s] at hdim
  omega

open TensorProduct

private def localizedCoordinate {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B]
    (e : KaehlerDifferential k A ≃ₗ[A] A) : KaehlerDifferential k B ≃ₗ[B] B :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B).symm.trans
    ((e.baseChange A B _ _).trans (AlgebraTensorModule.rid A B B))

private theorem localizedCoordinate_map {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B]
    (e : KaehlerDifferential k A ≃ₗ[A] A) (w : KaehlerDifferential k A) :
    localizedCoordinate e (KaehlerDifferential.map k k A B w) = algebraMap A B (e w) := by
  have h := KaehlerDifferential.mapBaseChange_tmul k A B (1 : B) w
  simp only [one_smul] at h
  have heq : KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B
      ((1 : B) ⊗ₜ[A] w) = KaehlerDifferential.map k k A B w := by
    simpa only [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply] using h
  change (AlgebraTensorModule.rid A B B)
    ((e.baseChange A B _ _) ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
      k A B).symm (KaehlerDifferential.map k k A B w))) = _
  rw [← heq, LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul,
    AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]

-- Over ℂ the kernel of the universal differential of a function field is ℂ.
private theorem universal_derivation_constant {K : Type*} [Field K] [Algebra ℂ K]
    [Algebra.EssFiniteType ℂ K] (x : K) (hx : KaehlerDifferential.D ℂ K x = 0) :
    ∃ c : ℂ, algebraMap ℂ K c = x := by
  by_contra hn
  have ht : Transcendental ℂ x := by
    intro hi
    have hdeg := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi.isIntegral)
    have heq := minpoly.aeval ℂ x
    rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg, (minpoly.monic hi.isIntegral),
      Polynomial.C_1, one_mul, Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C,
      add_eq_zero_iff_eq_neg] at heq
    exact hn ⟨-(minpoly ℂ x).coeff 0, (map_neg _ _).trans heq.symm⟩
  let P := Polynomial ℂ
  let F := FractionRing P
  let p : P →ₐ[ℂ] K := Polynomial.aeval x
  have hp : Function.Injective p := transcendental_iff_injective.mp ht
  letI : Algebra P K := p.toRingHom.toAlgebra
  letI : IsScalarTower ℂ P K := IsScalarTower.of_algebraMap_eq fun r => (p.commutes r).symm
  let v : F →ₐ[ℂ] K := IsFractionRing.liftAlgHom (K := F) hp
  letI : Algebra F K := v.toRingHom.toAlgebra
  letI : IsScalarTower ℂ F K := IsScalarTower.of_algebraMap_eq fun r => (v.commutes r).symm
  letI : IsScalarTower P F K := IsScalarTower.of_algebraMap_eq fun r =>
    (IsFractionRing.lift_algebraMap hp r).symm
  letI : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp ℂ F K
  haveI : Algebra.FormallySmooth P F :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors P)
  haveI : Algebra.FormallySmooth P K := Algebra.FormallySmooth.comp P F K
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange ℂ P K) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨z, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange ℂ P K w).mp hw
    rw [Subsingleton.elim z 0, map_zero]
  have he : (1 : K) ⊗ₜ[P] KaehlerDifferential.D ℂ P Polynomial.X = 0 := by
    apply hinj
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rw [map_zero]
    change KaehlerDifferential.D ℂ K
      (Polynomial.aeval x (Polynomial.X : Polynomial ℂ)) = 0
    rwa [Polynomial.aeval_X]
  have hnz := congrArg
    (fun w : K ⊗[P] KaehlerDifferential ℂ P => AlgebraTensorModule.rid P K K
      ((KaehlerDifferential.polynomialEquiv ℂ).baseChange P K _ _ w)) he
  simp only [LinearEquiv.baseChange_tmul, AlgebraTensorModule.rid_tmul, map_zero] at hnz
  change (KaehlerDifferential.polynomialEquiv ℂ
    (KaehlerDifferential.D ℂ (Polynomial ℂ) Polynomial.X)) • (1 : K) = 0 at hnz
  rw [KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X, one_smul] at hnz
  exact one_ne_zero hnz

private theorem localizedCoordinate_tower {k A B K : Type*}
    [CommRing k] [CommRing A] [CommRing B] [CommRing K]
    [Algebra k A] [Algebra k B] [Algebra k K]
    [Algebra A B] [Algebra B K] [Algebra A K]
    [IsScalarTower k A B] [IsScalarTower k B K] [IsScalarTower k A K]
    [IsScalarTower A B K] [Algebra.FormallyEtale A B] [Algebra.FormallyEtale A K]
    (e : KaehlerDifferential k A ≃ₗ[A] A) (w : KaehlerDifferential k B) :
    localizedCoordinate e (KaehlerDifferential.map k k B K w) =
      algebraMap B K (localizedCoordinate e w) := by
  let eB : KaehlerDifferential k B ≃ₗ[B] B := localizedCoordinate e
  let eK : KaehlerDifferential k K ≃ₗ[K] K := localizedCoordinate e
  let L := (eK.toLinearMap.restrictScalars B).comp (KaehlerDifferential.map k k B K)
  let R := (Algebra.linearMap B K).comp eB.toLinearMap
  change L w = R w
  suffices h : L = R from LinearMap.congr_fun h w
  apply (KaehlerDifferential.isBaseChange_of_formallyEtale k A B).algHom_ext
  let F := ((KaehlerDifferential.map k k B K).restrictScalars A).comp
    (KaehlerDifferential.map k k A B)
  have hF : F = KaehlerDifferential.map k k A K := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    simp [F, KaehlerDifferential.map_compDer, IsScalarTower.algebraMap_apply A B K]
  intro v
  change eK (F v) = algebraMap B K (eB (KaehlerDifferential.map k k A B v))
  rw [hF]
  dsimp only [eK, eB]
  rw [localizedCoordinate_map, localizedCoordinate_map, IsScalarTower.algebraMap_apply A B K]

private theorem Derivation.mem_pow_of_mem_pow_succ {k B : Type*}
    [CommRing k] [CommRing B] [Algebra k B] (d : Derivation k B B) (I : Ideal B) :
    ∀ (m : ℕ) {x : B}, x ∈ I ^ (m + 1) → d x ∈ I ^ m := by
  intro m
  induction m with
  | zero => simp [Ideal.one_eq_top]
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [d.leibniz, smul_eq_mul, smul_eq_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ ha
      · rw [mul_comm, pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb
    · rw [map_add]
      exact Ideal.add_mem _ ha hb

private theorem Derivation.iterate_mem_maximalIdeal {k B : Type*}
    [CommRing k] [CommRing B] [Algebra k B] [IsLocalRing B]
    (d : Derivation k B B) {x : B} {m j : ℕ}
    (hx : x ∈ IsLocalRing.maximalIdeal B ^ m) (hj : j < m) :
    (d^[j]) x ∈ IsLocalRing.maximalIdeal B := by
  obtain ⟨l, hl⟩ : ∃ l, m = l + 1 + j := ⟨m - j - 1, by omega⟩
  subst m
  induction j generalizing x with
  | zero =>
    exact (Ideal.pow_le_self (by omega)) hx
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (d.mem_pow_of_mem_pow_succ _ (l + 1 + j) hx) (by omega)

-- A common denominator puts the entire finite-dimensional space in the chart ring.
private theorem clear_denominators {k A K V : Type*} [Field k] [CommRing A] [IsDomain A]
    [Field K] [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
    [IsFractionRing A K] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (L : V →ₗ[k] K) (hL : Function.Injective L) :
    ∃ s : A, s ≠ 0 ∧ ∃ F : V →ₗ[k] A, Function.Injective F ∧
      ∀ v : V, algebraMap A K (F v) = algebraMap A K s * L v := by
  classical
  let B := Module.finBasis k V
  choose p q hq heq using fun i => IsFractionRing.div_surjective A (L (B i))
  let s : A := ∏ i, q i
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => mem_nonZeroDivisors_iff_ne_zero.mp (hq i))
  let f := fun i => (∏ j ∈ Finset.univ.erase i, q j) * p i
  let F : V →ₗ[k] A := B.constr k f
  have hF : (IsScalarTower.toAlgHom k A K).toLinearMap.comp F =
      algebraMap A K s • L := by
    apply B.ext
    intro i
    change algebraMap A K (F (B i)) = algebraMap A K s * L (B i)
    rw [show F (B i) = f i from B.constr_basis k f i, ← heq]
    dsimp only [f, s]
    rw [← Finset.prod_erase_mul _ q (Finset.mem_univ i), map_mul, map_mul]
    rw [mul_assoc, mul_div_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp (hq i))
  have hc (v : V) : algebraMap A K (F v) = algebraMap A K s * L v :=
    LinearMap.congr_fun hF v
  refine ⟨s, hs, F, fun x y h => hL ?_, hc⟩
  apply mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hs)
  rw [← hc, ← hc, h]

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace OMA.S_mo_380120

local instance (C : Curve) : IsIntegral C.scheme := C.integral

local instance (C : Curve) (x : C.scheme) :
    Algebra ℂ (C.scheme.presheaf.stalk x) := (localConstants C x).hom.toAlgebra

private def chartConstants (C : Curve) (V : C.scheme.Opens) :
    CommRingCat.of ℂ ⟶ Γ(C.scheme, V) :=
  globalConstants C ≫ C.scheme.presheaf.map (homOfLE le_top).op

local instance (C : Curve) (V : C.scheme.Opens) :
    Algebra ℂ Γ(C.scheme, V) := (chartConstants C V).hom.toAlgebra

private theorem chart_germ_constants (C : Curve) (V : C.scheme.Opens)
    (x : C.scheme) (hx : x ∈ V) :
    chartConstants C V ≫ C.scheme.presheaf.germ V x hx = localConstants C x := by
  simp [chartConstants, localConstants, TopCat.Presheaf.germ_res']

local instance (C : Curve) (V : C.scheme.Opens) (x : V) :
    IsScalarTower ℂ Γ(C.scheme, V) (C.scheme.presheaf.stalk x) := by
  apply IsScalarTower.of_algebraMap_eq'
  exact congrArg CommRingCat.Hom.hom (chart_germ_constants C V x x.2).symm

local instance (C : Curve) (V : C.scheme.Opens) [Nonempty V] :
    IsScalarTower ℂ Γ(C.scheme, V) C.scheme.functionField := by
  let x : V := ⟨genericPoint C.scheme,
    ((genericPoint_spec C.scheme).mem_open_set_iff V.isOpen).mpr
      (by simpa using ‹Nonempty V›)⟩
  apply IsScalarTower.of_algebraMap_eq'
  exact congrArg CommRingCat.Hom.hom (chart_germ_constants C V x x.2).symm

private theorem exists_smooth_chart (C : Curve) :
    ∃ V : C.scheme.Opens, IsAffineOpen V ∧ Nonempty V ∧
      Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ Γ(C.scheme, V) := by
  obtain ⟨U, _, V, hV, hη, e, hf⟩ :=
    C.smooth.exists_isStandardSmoothOfRelativeDimension (genericPoint C.scheme)
  have hU : U = ⊤ := by
    apply top_unique
    intro y _
    have heq : y = C.toBase (genericPoint C.scheme) := Subsingleton.elim _ _
    rw [heq]
    exact e hη
  subst U
  refine ⟨V, hV, ⟨⟨_, hη⟩⟩, ?_⟩
  change RingHom.IsStandardSmoothOfRelativeDimension 1 (chartConstants C V).hom
  have hh := hf.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv)
  change RingHom.IsStandardSmoothOfRelativeDimension (1 + 0)
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ C.toBase.appLE ⊤ V e).hom) at hh
  rw [show chartConstants C V =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ C.toBase.appLE ⊤ V e from
    Category.assoc _ _ _]
  exact hh

private def pointEvaluation {X : Over ComplexBase} (p : ComplexPoint X) (U : X.left.Opens)
    (hp : pointValue p ∈ U) : Γ(X.left, U) →+* ℂ :=
  (X.left.presheaf.germ U (pointValue p) hp ≫ Scheme.stalkClosedPointTo p.left).hom

private theorem pointEvaluation_ne_zero {X : Over ComplexBase} (p : ComplexPoint X)
    (U : X.left.Opens) (hp : pointValue p ∈ U) (r : Γ(X.left, U)) :
    pointEvaluation p U hp r ≠ 0 ↔ pointValue p ∈ X.left.basicOpen r := by
  rw [X.left.mem_basicOpen r (pointValue p) hp]
  change (Scheme.stalkClosedPointTo p.left).hom
    (X.left.presheaf.germ U (pointValue p) hp r) ≠ 0 ↔
      IsUnit (X.left.presheaf.germ U (pointValue p) hp r)
  change ¬ _ = (0 : ℂ) ↔ _
  exact isUnit_iff_ne_zero.symm.trans
    (isUnit_map_iff (Scheme.stalkClosedPointTo p.left).hom _)

private theorem pointEvaluation_natural {X Y : Over ComplexBase} (f : X ⟶ Y)
    (p : ComplexPoint X) (U : Y.left.Opens) (V : X.left.Opens) (e : V ≤ f.left ⁻¹ᵁ U)
    (hp : pointValue p ∈ V) (r : Γ(Y.left, U)) :
    pointEvaluation p V hp (f.left.appLE U V e r) =
      pointEvaluation (p ≫ f) U (e hp) r := by
  let x : X.left := p.left (IsLocalRing.closedPoint ℂ)
  change (f.left.appLE U V e ≫ X.left.presheaf.germ V x hp ≫
    Scheme.stalkClosedPointTo p.left) r =
    (Y.left.presheaf.germ U (f.left x) (e hp) ≫
      Scheme.stalkClosedPointTo (p.left ≫ f.left)) r
  apply congrArg (fun q : Γ(Y.left, U) ⟶ CommRingCat.of ℂ => q r)
  rw [Scheme.Hom.appLE, Category.assoc]
  have hr := TopCat.Presheaf.germ_res'_assoc X.left.presheaf (homOfLE e).op x hp
    (Scheme.stalkClosedPointTo p.left)
  rw [hr]
  have hm := Scheme.Hom.germ_stalkMap_assoc f.left U x (e hp)
    (Scheme.stalkClosedPointTo p.left)
  rw [← hm]
  rw [Scheme.stalkClosedPointTo_comp]

private def chartEvaluation (C : Curve) (p : ComplexPoint C.over)
    (U : C.scheme.Opens) (hp : pointValue p ∈ U) : Γ(C.scheme, U) →ₐ[ℂ] ℂ where
  __ := pointEvaluation p U hp
  commutes' c := by
    have h : chartConstants C U ≫ C.scheme.presheaf.germ U (pointValue p) hp ≫
        Scheme.stalkClosedPointTo p.left = 𝟙 (CommRingCat.of ℂ) := by
      let φ : ComplexBase ⟶ C.scheme := p.left
      let x : C.scheme := φ (IsLocalRing.closedPoint (CommRingCat.of ℂ))
      have hx : x ∈ U := hp
      change chartConstants C U ≫ C.scheme.presheaf.germ U x hx ≫
        Scheme.stalkClosedPointTo φ = 𝟙 (CommRingCat.of ℂ)
      rw [← Category.assoc, chart_germ_constants C U x hx, localConstants, globalConstants]
      simp only [Category.assoc, Scheme.Hom.appTop]
      have hm := Scheme.Hom.germ_stalkMap_assoc C.toBase ⊤ x (by trivial)
        (Scheme.stalkClosedPointTo φ)
      change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        C.toBase.app ⊤ ≫ C.scheme.presheaf.germ (C.toBase ⁻¹ᵁ ⊤) x trivial ≫
          Scheme.stalkClosedPointTo φ = _
      rw [← hm]
      have hc := Scheme.stalkClosedPointTo_comp (f := φ) C.toBase
      rw [← show _ = C.toBase.stalkMap x ≫ Scheme.stalkClosedPointTo φ from hc]
      have hcomp : φ ≫ C.toBase = 𝟙 ComplexBase := p.w
      let evaluate (f : ComplexBase ⟶ ComplexBase) : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ :=
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
          ComplexBase.presheaf.germ ⊤ (f (IsLocalRing.closedPoint (CommRingCat.of ℂ))) trivial ≫
            Scheme.stalkClosedPointTo f
      change evaluate (φ ≫ C.toBase) = _
      rw [hcomp]
      rw [← show Spec.map (𝟙 (CommRingCat.of ℂ)) = 𝟙 ComplexBase from Spec.map_id _]
      dsimp only [evaluate]
      rw [Scheme.germ_stalkClosedPointTo_Spec (𝟙 (CommRingCat.of ℂ)),
        Category.comp_id, Iso.inv_hom_id]
    exact congrArg (fun q : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => q c) h

private theorem nonemptyOpen_complexPoint (X : Over ComplexBase) [LocallyOfFiniteType X.hom]
    (U : Set X.left) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ p : ComplexPoint X, pointValue p ∈ U := by
  haveI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hne hU.isLocallyClosed
  have hclosed : IsClosed ({x} : Set X.left) := hxc
  let p : ComplexPoint X := Over.homMk (pointOfClosedPoint X.hom x hclosed)
    (pointOfClosedPoint_comp X.hom x hclosed)
  refine ⟨p, ?_⟩
  change pointOfClosedPoint X.hom x hclosed (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ U
  exact (pointOfClosedPoint_apply X.hom x hclosed _).symm ▸ hx

private theorem moduliOpen_univ (g : ℕ) : ModuliOpen (Set.univ : Set (GenusCurve g)) := by
  constructor
  · simp
  · intro S hS X f hs hp hi hf
    refine ⟨Set.univ, isOpen_univ, fun p => ?_⟩
    simpa using hf p

private theorem moduliDense_univ (g : ℕ) : ModuliDense (Set.univ : Set (GenusCurve g)) := by
  intro V _ hV
  simpa only [Set.univ_inter] using hV

private abbrev power (X : Over ComplexBase) (n : ℕ) :=
  ∏ᶜ fun _ : Fin n => X

private def powerSucc (X : Over ComplexBase) (n : ℕ) :
    power X (n + 1) ≅ X ⨯ power X n where
  hom := prod.lift (Pi.π (fun _ : Fin (n + 1) => X) 0)
    (Pi.lift fun i : Fin n => Pi.π (fun _ : Fin (n + 1) => X) i.succ)
  inv := Pi.lift (Fin.cases (prod.fst : X ⨯ power X n ⟶ X)
    fun i => prod.snd ≫ Pi.π (fun _ : Fin n => X) i)
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Category.assoc, Pi.lift_π, Fin.cases_zero, prod.lift_fst, Category.id_comp]
    · simp only [Category.assoc, Pi.lift_π, Fin.cases_succ, prod.lift_snd_assoc, Category.id_comp]
  inv_hom_id := by
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, Pi.lift_π, Fin.cases_zero, Category.id_comp]
    · apply Pi.hom_ext
      intro i
      simp only [Category.assoc, prod.lift_snd_assoc, Pi.lift_π, Fin.cases_succ, Category.id_comp]

private theorem power_lft (X : Over ComplexBase) [LocallyOfFiniteType X.hom] (n : ℕ) :
    LocallyOfFiniteType (power X n).hom := by
  induction n with
  | zero =>
    let Y := power X 0
    have ht : IsTerminal Y := by
      apply IsTerminal.ofUniqueHom (fun Z => Pi.lift (fun j : Fin 0 => j.elim0))
      exact fun Z f => Pi.hom_ext _ _ fun j => j.elim0
    let e : Y ≅ Over.mk (𝟙 ComplexBase) := ht.uniqueUpToIso Over.mkIdTerminal
    have h : e.hom.left = Y.hom := by simpa using e.hom.w
    haveI : IsIso e.hom.left := (Over.forget ComplexBase).map_isIso e.hom
    rw [← h]
    infer_instance
  | succ n ih =>
    let Y := power X n
    let e := powerSucc X n
    let i := Over.prodLeftIsoPullback X Y
    have h : (power X (n + 1)).hom = e.hom.left ≫ i.hom ≫ pullback.snd X.hom Y.hom ≫ Y.hom := by
      rw [← Category.assoc i.hom, Over.prodLeftIsoPullback_hom_snd,
        (prod.snd : X ⨯ Y ⟶ Y).w]
      exact e.hom.w.symm
    haveI : IsIso e.hom.left := (Over.forget ComplexBase).map_isIso e.hom
    haveI : LocallyOfFiniteType Y.hom := ih
    rw [h]
    infer_instance

private def replaceCoordinate (C : Curve) {n : ℕ}
    (p : ComplexPoint (power C.over n)) (i : Fin n) : C.over ⟶ power C.over n :=
  Pi.lift fun j => if j = i then 𝟙 C.over else
    Over.mkIdTerminal.from C.over ≫ p ≫ Pi.π (fun _ : Fin n => C.over) j

private theorem replaceCoordinate_comp (C : Curve) {n : ℕ} (p : ComplexPoint (power C.over n))
    (i : Fin n) (q : ComplexPoint C.over) (j : Fin n) :
    q ≫ replaceCoordinate C p i ≫ Pi.π (fun _ : Fin n => C.over) j =
      if j = i then q else p ≫ Pi.π (fun _ : Fin n => C.over) j := by
  have hq : q ≫ Over.mkIdTerminal.from C.over = 𝟙 _ :=
    Over.mkIdTerminal.hom_ext _ _
  by_cases h : j = i <;> simp [replaceCoordinate, h, ← Category.assoc, hq]

private theorem replaceCoordinate_old (C : Curve) {n : ℕ}
    (p : ComplexPoint (power C.over n)) (i : Fin n) :
    (p ≫ Pi.π (fun _ : Fin n => C.over) i) ≫ replaceCoordinate C p i = p := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, replaceCoordinate_comp]
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

private theorem shrink_weights {n g : ℕ} (a : Fin n → ℕ) (ha : g ≤ ∑ i, a i) :
    ∃ b : Fin n → ℕ, (∀ i, b i ≤ a i) ∧ (∑ i, b i) = g := by
  induction n generalizing g with
  | zero =>
    have hg : g = 0 := by simpa using ha
    exact ⟨a, fun _ => le_rfl, by simp [hg]⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at ha
    have ht : g - a 0 ≤ ∑ i : Fin n, a i.succ := by omega
    obtain ⟨b, hb, hbs⟩ := ih (a ∘ Fin.succ) ht
    refine ⟨Fin.cons (min g (a 0)) b, fun i => ?_, ?_⟩
    · exact Fin.cases (min_le_right _ _) hb i
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      change min g (a 0) + (∑ i, (b i)) = g
      rw [hbs]
      omega

local instance (C : Curve) (x : C.scheme) :
    IsScalarTower ℂ (C.scheme.presheaf.stalk x) C.scheme.functionField := by
  apply IsScalarTower.of_algebraMap_eq'
  change (localConstants C _).hom = (localConstants C x ≫
    C.scheme.presheaf.stalkSpecializes ((genericPoint_spec C.scheme).specializes trivial)).hom
  apply congrArg CommRingCat.Hom.hom
  unfold localConstants
  rw [Category.assoc]
  exact congrArg (globalConstants C ≫ ·)
    (C.scheme.presheaf.germ_stalkSpecializes
      (U := ⊤) (TopologicalSpace.Opens.mem_top x)
      ((genericPoint_spec C.scheme).specializes trivial)).symm

private structure CurveJets (C : Curve) [Module.Finite ℂ (regularDifferentials C)] where
  U : C.scheme.Opens
  nonempty : Nonempty U
  d : Derivation ℂ Γ(C.scheme, U) Γ(C.scheme, U)
  f : regularDifferentials C →ₗ[ℂ] Γ(C.scheme, U)
  parameter : Γ(C.scheme, U)
  parameter_ne_const : ∀ c : ℂ, parameter ≠ algebraMap ℂ Γ(C.scheme, U) c
  vanishing_jets : ∀ (p : ComplexPoint C.over) (hp : pointValue p ∈ U)
    (m : ℕ) (w : regularDifferentials C), w.val ∈ vanishingAt C (pointValue p) m →
      jets d m (chartEvaluation C p U hp) (f w) = 0
  rank_jets : ∀ (S : Submodule ℂ (regularDifferentials C)) (m : ℕ),
    ∃ u : Γ(C.scheme, U), u ≠ 0 ∧ ∀ (p : ComplexPoint C.over) (hp : pointValue p ∈ U),
      chartEvaluation C p U hp u ≠ 0 →
      Module.finrank ℂ (LinearMap.ker ((jets d m (chartEvaluation C p U hp)).comp
        (f.comp S.subtype))) ≤ Module.finrank ℂ S - m

private theorem curveJets_nonempty (C : Curve) [Module.Finite ℂ (regularDifferentials C)] :
    Nonempty (CurveJets C) := by
  classical
  obtain ⟨U, hU, hne, hsm⟩ := exists_smooth_chart C
  letI := hne
  letI := hsm
  let A := Γ(C.scheme, U)
  let K := C.scheme.functionField
  haveI : IsFractionRing A K := functionField_isFractionRing_of_isAffineOpen C.scheme U hU
  haveI : Algebra.IsStandardSmooth ℂ A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have he : Nonempty (A ≃ₗ[A] KaehlerDifferential ℂ A) :=
    Module.nonempty_linearEquiv_iff_rank_eq_one.2
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1)
  let e : KaehlerDifferential ℂ A ≃ₗ[A] A := he.some.symm
  haveI : Algebra.FormallyEtale A K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  haveI : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  haveI : Algebra.EssFiniteType ℂ K := Algebra.EssFiniteType.comp ℂ A K
  let eK : KaehlerDifferential ℂ K ≃ₗ[K] K := localizedCoordinate e
  let L : regularDifferentials C →ₗ[ℂ] K :=
    (eK.toLinearMap.restrictScalars ℂ).comp (regularDifferentials C).subtype
  have hL : Function.Injective L := eK.injective.comp Subtype.val_injective
  obtain ⟨s, _, f, hf, hF⟩ := clear_denominators (A := A) L hL
  let d := e.toLinearMap.compDer (KaehlerDifferential.D ℂ A)
  let D := eK.toLinearMap.compDer (KaehlerDifferential.D ℂ K)
  have hnonconst : ∃ x, d x ≠ 0 := by
    by_contra! hn
    have hbot : (⊤ : Submodule A (KaehlerDifferential ℂ A)) ≤ ⊥ := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact e.injective (by simpa [d] using hn x)
    have hzero : e.symm 1 = 0 := hbot trivial
    have hezero : (1 : A) = 0 := by
      simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg e hzero
    exact one_ne_zero hezero
  obtain ⟨t, ht⟩ := hnonconst
  refine ⟨⟨U, hne, d, f, t, fun c hc => ht ?_, ?_, ?_⟩⟩
  · rw [hc, d.map_algebraMap]
  · intro p hp m w hw
    let x : U := ⟨pointValue p, hp⟩
    let B := C.scheme.presheaf.stalk x
    letI : Algebra A B := TopCat.Presheaf.algebra_section_stalk C.scheme.presheaf x
    haveI : IsScalarTower ℂ A B := by
      apply IsScalarTower.of_algebraMap_eq'
      exact congrArg CommRingCat.Hom.hom (chart_germ_constants C U x x.2).symm
    haveI : IsScalarTower A B K := functionField_isScalarTower C.scheme U x
    haveI : IsLocalization (hU.primeIdealOf x).asIdeal.primeCompl B :=
      hU.isLocalization_stalk x
    haveI : Algebra.FormallyEtale A B :=
      Algebra.FormallyEtale.of_isLocalization (hU.primeIdealOf x).asIdeal.primeCompl
    let eB : KaehlerDifferential ℂ B ≃ₗ[B] B := localizedCoordinate e
    let dB := eB.toLinearMap.compDer (KaehlerDifferential.D ℂ B)
    let ev := (Scheme.stalkClosedPointTo p.left).hom
    let I := IsLocalRing.maximalIdeal B
    change w.val ∈ ((I ^ m • (⊤ : Submodule B (KaehlerDifferential ℂ B))).map
      (KaehlerDifferential.map ℂ ℂ B K)).restrictScalars ℂ at hw
    obtain ⟨v, hv, hvw⟩ := hw
    have hB : eB v ∈ I ^ m := by
      refine Submodule.smul_induction_on hv (fun a ha v _ => ?_) (fun x y hx hy => ?_)
      · rw [eB.map_smul, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ ha
      · rw [map_add]
        exact Ideal.add_mem _ hx hy
    have heq : algebraMap A B (f w) = algebraMap A B s * eB v := by
      apply IsFractionRing.injective B K
      rw [map_mul, ← IsScalarTower.algebraMap_apply A B K, ← IsScalarTower.algebraMap_apply A B K,
        hF]
      have hwEq : L w = algebraMap B K (eB v) := by
        change eK w.val = algebraMap B K (eB v)
        rw [← hvw]
        exact localizedCoordinate_tower e v
      rw [hwEq]
    have hmem : algebraMap A B (f w) ∈ I ^ m := by
      rw [heq]
      exact Ideal.mul_mem_left _ _ hB
    have hcomm (j : ℕ) (r : A) :
        algebraMap A B ((d^[j]) r) = (dB^[j]) (algebraMap A B r) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have h₁ (y : A) : algebraMap A B (d y) = dB (algebraMap A B y) := by
          change algebraMap A B (e (KaehlerDifferential.D ℂ A y)) =
            eB (KaehlerDifferential.D ℂ B (algebraMap A B y))
          rw [← KaehlerDifferential.map_D ℂ ℂ A B y]
          exact (localizedCoordinate_map e _).symm
        rw [h₁, ih]
    funext j
    rw [jets_apply]
    change ev (algebraMap A B ((d^[j.val]) (f w))) = 0
    rw [hcomm]
    have hM := dB.iterate_mem_maximalIdeal hmem j.isLt
    have hM' : ¬IsUnit ((dB^[j.val]) (algebraMap A B (f w))) :=
      IsLocalRing.mem_maximalIdeal _ |>.mp hM
    by_contra he
    exact hM' ((isUnit_map_iff ev _).mp (isUnit_iff_ne_zero.mpr he))
  · intro S m
    have he (x : A) : (IsScalarTower.toAlgHom ℂ A K) (d x) =
        D ((IsScalarTower.toAlgHom ℂ A K) x) := by
      change algebraMap A K (e (KaehlerDifferential.D ℂ A x)) =
        eK (KaehlerDifferential.D ℂ K (algebraMap A K x))
      rw [← KaehlerDifferential.map_D ℂ ℂ A K x]
      exact (localizedCoordinate_map e _).symm
    obtain ⟨u, hu, hu'⟩ := jet_rank d D (IsScalarTower.toAlgHom ℂ A K)
      (show Function.Injective (IsScalarTower.toAlgHom ℂ A K) from
        IsFractionRing.injective A K) he
      (fun x hx => universal_derivation_constant x (eK.injective (by simpa [D] using hx)))
      (f.comp S.subtype) (hf.comp Subtype.val_injective) m
    exact ⟨u, hu, fun p hp => hu' (chartEvaluation C p U hp)⟩

private def CurveJets.pointJet {C : Curve} [Module.Finite ℂ (regularDifferentials C)]
    (J : CurveJets C) (m : ℕ) (p : ComplexPoint C.over) :
    regularDifferentials C →ₗ[ℂ] (Fin m → ℂ) := by
  classical
  exact if hp : pointValue p ∈ J.U then (jets J.d m (chartEvaluation C p J.U hp)).comp J.f else 0

private def CurveJets.pointParameter {C : Curve} [Module.Finite ℂ (regularDifferentials C)]
    (J : CurveJets C) (p : ComplexPoint C.over) : ℂ := by
  classical
  exact if hp : pointValue p ∈ J.U then chartEvaluation C p J.U hp J.parameter else 0

private theorem curve_basicOpen_nonempty (C : Curve) (U : C.scheme.Opens) [Nonempty U]
    (r : Γ(C.scheme, U)) (hr : r ≠ 0) : (C.scheme.basicOpen r : Set C.scheme).Nonempty := by
  have hη : genericPoint C.scheme ∈ U :=
    ((genericPoint_spec C.scheme).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  refine ⟨genericPoint C.scheme, (C.scheme.mem_basicOpen r _ hη).mpr ?_⟩
  change IsUnit (C.scheme.germToFunctionField U r)
  exact isUnit_iff_ne_zero.mpr (fun h =>
    hr (C.scheme.germToFunctionField_injective U (h.trans (map_zero _).symm)))

-- Preserve the open neighborhood while fixing the coordinates in the chosen subset.
-- The residual space has dimension at most the original dimension minus the weight fixed so far.
private theorem CurveJets.choose_markings {C : Curve} [Module.Finite ℂ (regularDifferentials C)]
    (J : CurveJets C) {n : ℕ} (b : Fin n → ℕ)
    (O : Set (power C.over n).left) (hO : IsOpen O) (hnO : O.Nonempty) (s : Finset (Fin n)) :
    ∃ p : ComplexPoint (power C.over n), pointValue p ∈ O ∧
      (∀ i ∈ s, coordinate p i ∈ J.U) ∧
      Set.InjOn (fun i => J.pointParameter (p ≫ Pi.π (fun _ : Fin n => C.over) i)) s ∧
      Module.finrank ℂ (show Submodule ℂ (regularDifferentials C) from ⨅ i ∈ s, LinearMap.ker
        (J.pointJet (b i) (p ≫ Pi.π (fun _ : Fin n => C.over) i))) ≤
        Module.finrank ℂ (regularDifferentials C) - ∑ i ∈ s, b i := by
  classical
  haveI := J.nonempty
  haveI : IrreducibleSpace C.over.left := inferInstanceAs (IrreducibleSpace C.scheme)
  haveI : Smooth C.toBase := C.smooth.smooth
  haveI : LocallyOfFiniteType C.over.hom := by change LocallyOfFiniteType C.toBase; infer_instance
  haveI := power_lft C.over n
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p, hp⟩ := nonemptyOpen_complexPoint (power C.over n) O hO hnO
    exact ⟨p, hp, by simp, by simp [Set.InjOn], by simpa using Submodule.finrank_le _⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp, hsU, hsI, hsR⟩ := ih
    let P := fun j => p ≫ Pi.π (fun _ : Fin n => C.over) j
    let S := ⨅ j ∈ s, LinearMap.ker (J.pointJet (b j) (P j))
    obtain ⟨u, hu, hR⟩ := J.rank_jets S (b i)
    let v := fun j => J.parameter - algebraMap ℂ Γ(C.scheme, J.U) (J.pointParameter (P j))
    let r := u * ∏ j ∈ s, v j
    have hr : r ≠ 0 := mul_ne_zero hu (Finset.prod_ne_zero_iff.mpr
      (fun j _ => sub_ne_zero.mpr (J.parameter_ne_const (J.pointParameter (P j)))))
    let φ := replaceCoordinate C p i
    let W : Set C.scheme := φ.left ⁻¹' O
    have hW : IsOpen W := hO.preimage φ.left.continuous
    have hnW : W.Nonempty := by
      refine ⟨coordinate p i, ?_⟩
      change pointValue ((P i) ≫ φ) ∈ O
      rwa [replaceCoordinate_old]
    let N : Set C.scheme := C.scheme.basicOpen r
    have hnN : N.Nonempty := curve_basicOpen_nonempty C J.U r hr
    obtain ⟨q, hqW, hqN⟩ := nonemptyOpen_complexPoint C.over (W ∩ N)
      (hW.inter (C.scheme.basicOpen r).isOpen)
      (nonempty_preirreducible_inter hW (C.scheme.basicOpen r).isOpen hnW hnN)
    have hqU : pointValue q ∈ J.U := C.scheme.basicOpen_le r hqN
    let ev := chartEvaluation C q J.U hqU
    have hev : ev r ≠ 0 := (pointEvaluation_ne_zero q J.U hqU r).mpr hqN
    have hu' : ev u ≠ 0 := by
      rw [show r = u * ∏ j ∈ s, v j from rfl, map_mul] at hev
      exact (mul_ne_zero_iff.mp hev).1
    have hv : ∀ j ∈ s, ev J.parameter ≠ J.pointParameter (P j) := by
      intro j hj
      have h := (mul_ne_zero_iff.mp (show ev u * ev (∏ j ∈ s, v j) ≠ 0 by
        rwa [← map_mul])).2
      rw [map_prod] at h
      have hj' := (Finset.prod_ne_zero_iff.mp h) j hj
      simpa [v, sub_ne_zero] using hj'
    let p' := q ≫ φ
    let P' := fun j => p' ≫ Pi.π (fun _ : Fin n => C.over) j
    have hP'i : P' i = q := by simp [P', p', φ, Category.assoc, replaceCoordinate_comp]
    have hP's (j : Fin n) (hj : j ∈ s) : P' j = P j := by
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [P', p', φ, Category.assoc, replaceCoordinate_comp, hji, P]
    refine ⟨p', hqW, ?_, ?_, ?_⟩
    · intro j hj
      change pointValue (P' j) ∈ J.U
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [hP'i] using hqU
      · rw [hP's j hj]
        exact hsU j hj
    · intro j hj k hk he
      change J.pointParameter (P' j) = J.pointParameter (P' k) at he
      have hparam : J.pointParameter q = ev J.parameter := by simp [CurveJets.pointParameter, hqU, ev]
      rcases Finset.mem_insert.mp hj with hji | hj'
      · subst j
        rcases Finset.mem_insert.mp hk with hki | hk'
        · exact hki.symm
        · exact False.elim (hv k hk' (by simpa only [hP'i, hP's k hk', hparam] using he))
      · rcases Finset.mem_insert.mp hk with hki | hk'
        · subst k
          exact False.elim (hv j hj' (by simpa only [hP'i, hP's j hj', hparam] using he.symm))
        · exact hsI hj' hk' (by simpa only [hP's j hj', hP's k hk'] using he)
    · let T := LinearMap.ker (J.pointJet (b i) q)
      have heq : (⨅ j ∈ insert i s, LinearMap.ker (J.pointJet (b j) (P' j))) = T ⊓ S := by
        ext w
        simp only [Submodule.mem_iInf, Submodule.mem_inf, T, S]
        constructor
        · intro hw
          exact ⟨by simpa only [hP'i] using hw i (Finset.mem_insert_self _ _),
            fun j hj => by simpa only [hP's j hj] using hw j (Finset.mem_insert_of_mem hj)⟩
        · rintro ⟨hw, hs⟩ j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · simpa only [hP'i] using hw
          · simpa only [hP's j hj] using hs j hj
      change Module.finrank ℂ (show Submodule ℂ (regularDifferentials C) from
        ⨅ j ∈ insert i s, LinearMap.ker (J.pointJet (b j) (P' j))) ≤ _
      rw [heq, Finset.sum_insert hi]
      have heq' : (T ⊓ S).comap S.subtype =
          LinearMap.ker ((jets J.d (b i) ev).comp (J.f.comp S.subtype)) := by
        ext w
        simp [T, CurveJets.pointJet, hqU, ev, w.property]
      have hd := (Submodule.comapSubtypeEquivOfLe (inf_le_right : T ⊓ S ≤ S)).finrank_eq
      rw [heq'] at hd
      rw [← hd]
      exact (hR q hqU hu').trans (by
        rw [Nat.add_comm (b i), ← Nat.sub_sub]
        exact Nat.sub_le_sub_right hsR _)

private theorem det_ne_zero_iff_joint_kernel {k V α : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Fintype α] [DecidableEq α] (B : Module.Basis α k V) (f : α → V →ₗ[k] k) :
    (Matrix.of fun i j => f i (B j)).det ≠ 0 ↔ (∀ v, (∀ i, f i v = 0) → v = 0) := by
  let M : Matrix α α k := Matrix.of fun i j => f i (B j)
  change M.det ≠ 0 ↔ _
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective M.mulVecLin ↔ _
  rw [injective_iff_map_eq_zero]
  have h (v : V) (i : α) : M.mulVecLin (B.equivFun v) i = f i v := by
    have hv := congrArg (f i) (B.sum_equivFun v)
    simp only [map_sum, map_smul, smul_eq_mul] at hv
    simpa only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm] using hv
  constructor
  · intro hM v hv
    apply B.equivFun.injective
    rw [map_zero]
    exact hM _ (funext fun i => (h v i).trans (hv i))
  · intro hM c hc
    have hv := hM (B.equivFun.symm c) (fun i => by
      rw [← h, LinearEquiv.apply_symm_apply, hc]
      rfl)
    rw [← B.equivFun.apply_symm_apply c, hv, map_zero]

private theorem weaker_vanishing {C : Curve} (x : C.scheme) {m n : ℕ} (hmn : m ≤ n) :
    vanishingAt C x n ≤ vanishingAt C x m := by
  apply Submodule.map_mono
  exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn)

private theorem multiplicityAt_of_injective {C : Curve} {n : ℕ} (a : Fin n → ℕ)
    (q : Fin n → C.scheme) (hq : Function.Injective q) (i : Fin n) :
    multiplicityAt a q (q i) = a i := by
  classical
  unfold multiplicityAt
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [if_neg (fun h => hji (hq h))]
  · simp

private theorem nonspecial_of_joint_kernel {C : Curve} [Module.Finite ℂ (regularDifferentials C)]
    (J : CurveJets C) {n : ℕ} (a b : Fin n → ℕ) (hb : ∀ i, b i ≤ a i)
    (p : ComplexPoint (power C.over n)) (hcoord : Function.Injective (coordinate p))
    (hU : ∀ i, coordinate p i ∈ J.U)
    (hker : ∀ w : regularDifferentials C,
      (∀ i, J.pointJet (b i) (p ≫ Pi.π (fun _ : Fin n => C.over) i) w = 0) → w = 0) :
    NonSpecial a (coordinate p) := by
  intro ω hω
  have hreg : ω ∈ regularDifferentials C := by
    rw [regularDifferentials, Submodule.mem_iInf]
    exact fun x => weaker_vanishing (C := C) x (Nat.zero_le _) (hω x)
  let w : regularDifferentials C := ⟨ω, hreg⟩
  have hjets (i : Fin n) : J.pointJet (b i) (p ≫ Pi.π (fun _ : Fin n => C.over) i) w = 0 := by
    let q : ComplexPoint C.over := p ≫ Pi.π (fun _ : Fin n => C.over) i
    have hq : pointValue q ∈ J.U := hU i
    change J.pointJet (b i) q w = 0
    rw [CurveJets.pointJet, dif_pos hq]
    have hi : ω ∈ vanishingAt C (coordinate p i) (a i) := by
      have h := hω (coordinate p i)
      rwa [multiplicityAt_of_injective a _ hcoord i] at h
    exact J.vanishing_jets q hq (b i) w
      (weaker_vanishing (C := C) (coordinate p i) (hb i) hi)
  exact congrArg (fun z : regularDifferentials C => z.val) (hker w hjets)

-- The determinant of the joint jet map and the coordinate differences give one basic open.
set_option maxHeartbeats 400000 in
private theorem generic_markings_of_chart (C : Curve) [Module.Finite ℂ (regularDifferentials C)]
    (J : CurveJets C) {n : ℕ} (a b : Fin n → ℕ) (hb : ∀ i, b i ≤ a i)
    (hsum : ∑ i, b i = Module.finrank ℂ (regularDifferentials C)) : GenericMarkings C a := by
  classical
  haveI : Smooth C.toBase := C.smooth.smooth
  haveI : LocallyOfFiniteType C.toBase := inferInstance
  let P := power C.over n
  let π := fun i : Fin n => Pi.π (fun _ : Fin n => C.over) i
  let Q : P.left.Opens := ⨅ i, (π i).left ⁻¹ᵁ J.U
  have hQ (x : P.left) : x ∈ Q ↔ ∀ i, (π i).left x ∈ J.U := by
    change x ∈ (Q : Set P.left) ↔ _
    simp [Q, Opens.coe_iInf]
  let pull (i : Fin n) := (π i).left.appLE J.U Q (iInf_le _ i)
  let T : Fin n → Γ(P.left, Q) := fun i => pull i J.parameter
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij => ij.1 ≠ ij.2)
  let V : Γ(P.left, Q) := ∏ ij ∈ pairs, (T ij.1 - T ij.2)
  let R := Σ i : Fin n, Fin (b i)
  have hcard : Fintype.card R = Module.finrank ℂ (regularDifferentials C) := by
    simpa [R, Fintype.card_sigma] using hsum
  let B : Module.Basis R ℂ (regularDifferentials C) := (Module.finBasis ℂ (regularDifferentials C)).reindex
    (Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hcard.symm))
  let M : Matrix R R Γ(P.left, Q) := Matrix.of fun i l =>
    pull i.1 ((J.d^[i.2.val]) (J.f (B l)))
  let z : Γ(P.left, Q) := M.det * V
  let U : P.left.Opens := P.left.basicOpen z
  have main_equiv (p : ComplexPoint P) (hp : pointValue p ∈ Q) :
      pointValue p ∈ U ↔
      Function.Injective (fun i => J.pointParameter (p ≫ π i)) ∧
        ∀ w : regularDifferentials C, (∀ i, J.pointJet (b i) (p ≫ π i) w = 0) → w = 0 := by
    let ev := pointEvaluation p Q hp
    have hcoord (i : Fin n) : pointValue (p ≫ π i) ∈ J.U := (hQ _).mp hp i
    have hT (i : Fin n) : ev (T i) = J.pointParameter (p ≫ π i) := by
      rw [CurveJets.pointParameter, dif_pos (hcoord i)]
      exact pointEvaluation_natural (π i) p J.U Q (iInf_le _ i) hp J.parameter
    let F : R → regularDifferentials C →ₗ[ℂ] ℂ := fun i =>
      (LinearMap.proj i.2).comp (J.pointJet (b i.1) (p ≫ π i.1))
    have hM : ev.mapMatrix M = Matrix.of fun i l => F i (B l) := by
      ext i l
      change ev (pull i.1 ((J.d^[i.2.val]) (J.f (B l)))) =
        J.pointJet (b i.1) (p ≫ π i.1) (B l) i.2
      rw [CurveJets.pointJet, dif_pos (hcoord i.1)]
      change ev (pull i.1 ((J.d^[i.2.val]) (J.f (B l)))) =
        jets J.d (b i.1) (chartEvaluation C (p ≫ π i.1) J.U (hcoord i.1)) (J.f (B l)) i.2
      rw [jets_apply]
      exact pointEvaluation_natural (π i.1) p J.U Q (iInf_le _ i.1) hp _
    have hinj : ev V ≠ 0 ↔ Function.Injective (fun i => J.pointParameter (p ≫ π i)) := by
      simp only [V, map_prod, map_sub, hT, Finset.prod_ne_zero_iff, sub_ne_zero,
        pairs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i j hij
        by_contra hne
        exact h (i,j) hne hij
      · intro h ij hne he
        exact hne (h he)
    have hker : ev M.det ≠ 0 ↔
        ∀ w : regularDifferentials C, (∀ i, J.pointJet (b i) (p ≫ π i) w = 0) → w = 0 := by
      rw [RingHom.map_det, hM, det_ne_zero_iff_joint_kernel]
      have hF (w : regularDifferentials C) :
          (∀ i, F i w = 0) ↔ (∀ i, J.pointJet (b i) (p ≫ π i) w = 0) := by
        constructor
        · intro h i
          funext j
          exact h ⟨i,j⟩
        · intro h i
          exact congrFun (h i.1) i.2
      simp only [hF]
    have hz : ev z ≠ 0 ↔ ev M.det ≠ 0 ∧ ev V ≠ 0 := by
      rw [show z = M.det * V from rfl, map_mul, mul_ne_zero_iff]
    exact (pointEvaluation_ne_zero p Q hp z).symm.trans
      (hz.trans ((and_congr hker hinj).trans and_comm))
  refine ⟨U, U.isOpen, dense_iff_inter_open.mpr ?_, ?_⟩
  · intro O hO hne
    obtain ⟨p, hpO, hpQ, hpinj, hdim⟩ := J.choose_markings b O hO hne Finset.univ
    have hp : pointValue p ∈ Q := (hQ _).mpr fun i => hpQ i (Finset.mem_univ i)
    refine ⟨pointValue p, hpO, (main_equiv p hp).mpr ⟨?_, ?_⟩⟩
    · intro i j he
      exact hpinj (Finset.mem_univ i) (Finset.mem_univ j) he
    · intro w hw
      rw [hsum, Nat.sub_self] at hdim
      have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
      have hmem : w ∈ (show Submodule ℂ (regularDifferentials C) from
          ⨅ i ∈ Finset.univ, LinearMap.ker (J.pointJet (b i) (p ≫ π i))) := by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker]
        exact fun i _ => hw i
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
  · intro p hp
    have hpQ : pointValue p ∈ Q := P.left.basicOpen_le z hp
    obtain ⟨hinj, hker⟩ := (main_equiv p hpQ).mp hp
    have hcoord : Function.Injective (coordinate p) := by
      intro i j h
      apply hinj
      have he : p ≫ π i = p ≫ π j := by
        apply Over.OverMorphism.ext
        exact ext_of_apply_closedPoint_eq C.toBase (p ≫ π i).w (p ≫ π j).w h
      exact congrArg J.pointParameter he
    refine ⟨hcoord, nonspecial_of_joint_kernel J a b hb p hcoord ?_ hker⟩
    exact (hQ _).mp hpQ

end OMA.S_mo_380120

open OMA.S_mo_380120

theorem OMA.solution : type_of% @OMA.S_mo_380120.main := by
  intro g n a ha
  refine ⟨Set.univ, moduliOpen_univ g, moduliDense_univ g, ?_⟩
  intro C _
  haveI : Module.Finite ℂ (regularDifferentials C.val) := C.property.1
  obtain ⟨J⟩ := curveJets_nonempty C.val
  obtain ⟨b, hb, hs⟩ := shrink_weights a (by omega : g ≤ ∑ i, a i)
  exact generic_markings_of_chart C.val J a b hb (hs.trans C.property.2.symm)
