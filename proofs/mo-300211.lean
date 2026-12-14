import OMAStatements.S_mo_300211

/-
Crux: For every field K, finite type σ, t,d : ℕ, degrees : Fin t → ℕ,
a : TupleCoordinate σ degrees 0 →₀ K and b : TupleCoordinate σ degrees d →₀ K
with b ≠ 0, and every G : MvPolynomial σ K that is a gcd of degree d of
the tupleForm of a and satisfies tupleForm a i = tupleForm b i * G for every i,
every c : TupleCoordinate σ degrees d →₀ K satisfying
tupleForm a i * tupleForm c j = tupleForm a j * tupleForm c i for all i,j : Fin t
is λ • b for some λ : K.
-/

namespace OMA.Mo300211

open S_mo_300211 MvPolynomial
open scoped BigOperators

section Algebra

variable {K σ : Type*} [Field K] {t d : ℕ} {degrees : Fin t → ℕ}

private noncomputable def coordFintype [Finite σ] (degrees : Fin t → ℕ) (d : ℕ) :
    Fintype (TupleCoordinate σ degrees d) := by
  classical
  letI (i : Fin t) : Finite {e : σ →₀ ℕ // e.degree + d = degrees i} :=
    ((Finsupp.finite_of_degree_le (σ := σ) (degrees i)).subset
      (by intro e he; change e.degree + d = degrees i at he; exact Nat.le.intro he))
  exact Fintype.ofFinite _

private noncomputable def formsLM (d : ℕ) (i : Fin t) :
    (TupleCoordinate σ degrees d →₀ K) →ₗ[K] MvPolynomial σ K := by
  classical
  exact Finsupp.linearCombination K fun e =>
    if e.1 = i then monomial e.2.val 1 else 0

private theorem formsLM_apply (a : TupleCoordinate σ degrees d →₀ K) (i : Fin t) :
    formsLM d i a = tupleForm a i := by
  classical
  rw [formsLM, Finsupp.linearCombination_apply, tupleForm]
  apply Finsupp.sum_congr
  intro e _
  split <;> simp_all [smul_monomial]

private theorem tupleCoeff (a : TupleCoordinate σ degrees d →₀ K)
    (i : Fin t) (e : σ →₀ ℕ) :
    coeff e (tupleForm a i) = if h : e.degree + d = degrees i then a ⟨i, e, h⟩ else 0 := by
  classical
  rw [tupleForm, Finsupp.sum, coeff_sum]
  have hterm (k : TupleCoordinate σ degrees d) :
      coeff e (if k.1 = i then monomial k.2.val (a k) else 0) =
        if k.1 = i ∧ k.2.val = e then a k else 0 := by
    by_cases hki : k.1 = i <;> simp [hki, coeff_monomial]
  simp_rw [hterm]
  split_ifs with h
  · let k : TupleCoordinate σ degrees d := ⟨i, e, h⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro l _ hl
      have hh : ¬ (l.1 = i ∧ l.2.val = e) := by
        rintro ⟨h1, h2⟩
        apply hl
        rcases l with ⟨l, f, hf⟩
        dsimp at h1 h2
        subst l
        subst f
        rfl
      simp [hh]
    · intro hk
      have hz : a k = 0 := Finsupp.notMem_support_iff.mp hk
      simp [k] at hz ⊢
      exact hz
  · apply Finset.sum_eq_zero
    intro k _
    have hh : ¬ (k.1 = i ∧ k.2.val = e) := by
      rintro ⟨h1, h2⟩
      exact h (by simpa only [h1, h2] using k.2.property)
    simp [hh]

private theorem forms_injective :
    Function.Injective (fun a : TupleCoordinate σ degrees d →₀ K => tupleForm a) := by
  intro a b h
  ext k
  have hk := congrArg (fun A : Fin t → MvPolynomial σ K => coeff k.2.val (A k.1)) h
  simpa [tupleCoeff, k.2.property] using hk

private theorem forms_support (a : TupleCoordinate σ degrees d →₀ K)
    {i : Fin t} {e : σ →₀ ℕ} (he : coeff e (tupleForm a i) ≠ 0) :
    e.degree + d = degrees i := by
  classical
  by_contra h
  exact he (by simp [tupleCoeff, h])

private theorem forms_degree (a : TupleCoordinate σ degrees d →₀ K)
    {i : Fin t} (hi : tupleForm a i ≠ 0) :
    (tupleForm a i).totalDegree + d = degrees i := by
  have hh : (tupleForm a i).IsHomogeneous (degrees i - d) := by
    intro e he
    change Finsupp.weight (fun _ => 1) e = _
    rw [← Finsupp.degree_eq_weight_one]
    have := forms_support a he
    omega
  rw [hh.totalDegree hi]
  obtain ⟨e, he⟩ := exists_coeff_ne_zero hi
  have := forms_support a he
  omega

private theorem top_mul {f g : MvPolynomial σ K} {m n : ℕ}
    (hf : f.totalDegree ≤ m) (hg : g.totalDegree ≤ n) :
    homogeneousComponent (m + n) (f * g) =
      homogeneousComponent m f * homogeneousComponent n g := by
  classical
  ext e
  rw [coeff_homogeneousComponent]
  by_cases he : e.degree = m + n
  · rw [if_pos he, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro uv huv
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    have hs := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp huv)
    rw [map_add, he] at hs
    by_cases hu : uv.1.degree = m
    · have hv : uv.2.degree = n := by omega
      simp [hu, hv]
    · by_cases hh : m < uv.1.degree
      · have hz : coeff uv.1 f = 0 := coeff_eq_zero_of_totalDegree_lt (show f.totalDegree < uv.1.degree by omega)
        simp [hu, hz]
      · have hv : n < uv.2.degree := by omega
        have hz : coeff uv.2 g = 0 := coeff_eq_zero_of_totalDegree_lt (show g.totalDegree < uv.2.degree by omega)
        simp [hu, hz]
  · rw [if_neg he]
    exact ((homogeneousComponent_isHomogeneous _ _).mul
      (homogeneousComponent_isHomogeneous _ _)).coeff_eq_zero he |>.symm

private theorem cofactorKernel
    (a : TupleCoordinate σ degrees 0 →₀ K) (b : TupleCoordinate σ degrees d →₀ K)
    (hb : b ≠ 0) (G : MvPolynomial σ K)
    (hG : IsGCDOfDegree (tupleForm a) d G)
    (hab : ∀ i, tupleForm a i = tupleForm b i * G)
    (c : TupleCoordinate σ degrees d →₀ K)
    (hc : ∀ i j, tupleForm a i * tupleForm c j = tupleForm a j * tupleForm c i) :
    ∃ r : K, c = r • b := by
  classical
  let B := tupleForm b
  let C' := tupleForm c
  obtain ⟨j, hj⟩ : ∃ j, B j ≠ 0 := by
    by_contra! hh
    apply hb
    apply forms_injective
    funext i
    simpa [B, tupleForm] using hh i
  have hcross (i) : B j * C' i = C' j * B i := by
    have h := hc j i
    rw [hab, hab] at h
    apply mul_left_cancel₀ hG.1
    calc
      G * (B j * C' i) = (B j * G) * C' i := by ring
      _ = (B i * G) * C' j := h
      _ = G * (C' j * B i) := by ring
  letI : StrongNormalizationMonoid (MvPolynomial σ K) := UniqueFactorizationMonoid.normalizationMonoid
  letI : NormalizedGCDMonoid (MvPolynomial σ K) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  let D := Finset.univ.gcd B
  have hD : IsUnit D := by
    have hDG : G * D ∣ G := hG.2.2.2 _ (fun i => by
      rw [hab, mul_comm (B i) G]
      exact mul_dvd_mul_left _ (Finset.gcd_dvd (Finset.mem_univ i)))
    apply isUnit_of_dvd_one
    apply (mul_dvd_mul_iff_left hG.1).mp
    simpa using hDG
  have hdiv : B j ∣ C' j := by
    have hh : B j ∣ Finset.univ.gcd (fun i => C' j * B i) := by
      apply Finset.dvd_gcd_iff.mpr
      intro i _
      rw [← hcross]
      exact dvd_mul_right _ _
    have hh' := (Finset.gcd_mul_left' Finset.univ B (C' j)).dvd_iff_dvd_right.mp hh
    exact (hD.dvd_mul_right.mp hh')
  obtain ⟨q, hq⟩ := hdiv
  have hmul (i) : C' i = B i * q := by
    apply mul_left_cancel₀ hj
    rw [hcross, hq]
    ring
  by_cases hq0 : q = 0
  · refine ⟨0, forms_injective ?_⟩
    funext i
    simpa [hq0, C', tupleForm] using hmul i
  · have hcj : C' j ≠ 0 := by rw [hq]; exact mul_ne_zero hj hq0
    have hdegB := forms_degree b hj
    have hdegC := forms_degree c hcj
    change (C' j).totalDegree + d = degrees j at hdegC
    change (B j).totalDegree + d = degrees j at hdegB
    rw [hq, totalDegree_mul_of_isDomain hj hq0] at hdegC
    have hdq : q.totalDegree = 0 := by omega
    refine ⟨coeff 0 q, forms_injective ?_⟩
    funext i
    change C' i = tupleForm (coeff 0 q • b) i
    rw [← formsLM_apply (coeff 0 q • b), map_smul, formsLM_apply]
    rw [hmul, smul_eq_C_mul, mul_comm (B i) q]
    exact congrArg (fun z => z * B i) (totalDegree_eq_zero_iff_eq_C.mp hdq)


private theorem cofactor_exists [Fintype (TupleCoordinate σ degrees d)]
    (a : TupleCoordinate σ degrees 0 →₀ K) (ha : a ≠ 0) (G : MvPolynomial σ K)
    (hG : IsGCDOfDegree (tupleForm a) d G) :
    ∃ b : TupleCoordinate σ degrees d →₀ K, b ≠ 0 ∧
      ∃ H, IsGCDOfDegree (tupleForm a) d H ∧
        ∀ i, tupleForm a i = tupleForm b i * H := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, tupleForm a j ≠ 0 := by
    by_contra! hh
    apply ha
    apply forms_injective
    funext i
    simpa [tupleForm] using hh i
  choose q hq using hG.2.2.1
  let H := homogeneousComponent d G
  let B (i : Fin t) := if d ≤ degrees i then homogeneousComponent (degrees i - d) (q i) else 0
  have hAB (i) : tupleForm a i = B i * H := by
    by_cases hi : tupleForm a i = 0
    · have hqi : q i = 0 := (mul_eq_zero.mp ((hq i).symm.trans hi)).resolve_left hG.1
      simp [hi, B, hqi]
    · have hqi : q i ≠ 0 := by
        intro hh
        exact hi (by simp [hq i, hh])
      have hn : (tupleForm a i).totalDegree = degrees i := by simpa using forms_degree a hi
      have hdq : d + (q i).totalDegree = degrees i := by
        rw [← hG.2.1, ← totalDegree_mul_of_isDomain hG.1 hqi, ← hq i, hn]
      have hdq' : (q i).totalDegree = degrees i - d := by omega
      have hA : (tupleForm a i).IsHomogeneous (degrees i) := by
        intro e he
        change Finsupp.weight (fun _ => 1) e = _
        rw [← Finsupp.degree_eq_weight_one]
        simpa using forms_support a he
      have h' := top_mul (m := d) (n := degrees i - d)
        (f := G) (g := q i) hG.2.1.le hdq'.le
      rw [← hq i, show d + (degrees i - d) = degrees i by omega,
        homogeneousComponent_eq_self hA] at h'
      simpa [B, H, show d ≤ degrees i by omega, mul_comm] using h'
  have hH0 : H ≠ 0 := by
    intro hz
    exact hj (by simp [hAB j, hz])
  have hHd : H.totalDegree = d := (homogeneousComponent_isHomogeneous _ _).totalDegree hH0
  have hHdiv (i) : H ∣ tupleForm a i := ⟨B i, by rw [hAB, mul_comm]⟩
  obtain ⟨r, hr⟩ := hG.2.2.2 H hHdiv
  have hr0 : r ≠ 0 := by
    intro hz
    exact hG.1 (by simp [hr, hz])
  have hrd : r.totalDegree = 0 := by
    have hd := hG.2.1
    rw [hr, totalDegree_mul_of_isDomain hH0 hr0, hHd] at hd
    omega
  have hrc := totalDegree_eq_zero_iff_eq_C.mp hrd
  have hru : IsUnit r := by
    apply isUnit_iff_eq_C_of_isReduced.mpr
    refine ⟨r.coeff 0, isUnit_iff_ne_zero.mpr ?_, hrc⟩
    intro hz
    exact hr0 (by rw [hrc, hz, map_zero])
  have hGH : G ∣ H := by rw [hr, hru.mul_right_dvd]
  let b : TupleCoordinate σ degrees d →₀ K :=
    Finsupp.equivFunOnFinite.symm (fun k => coeff k.2.val (B k.1))
  have hbB (i) : tupleForm b i = B i := by
    ext e
    rw [tupleCoeff]
    split_ifs with h
    · rfl
    · by_cases hd : d ≤ degrees i
      · have hh : e.degree ≠ degrees i - d := by omega
        rw [show B i = homogeneousComponent (degrees i - d) (q i) by simp [B, hd]]
        exact ((homogeneousComponent_isHomogeneous _ _).coeff_eq_zero hh).symm
      · simp [B, hd]
  have hb : b ≠ 0 := by
    intro h
    have hz : B j = 0 := by rw [← hbB, h]; simp [tupleForm]
    exact hj (by simp [hAB j, hz])
  exact ⟨b, hb, H, ⟨hH0, hHd, hHdiv, fun D hD => (hG.2.2.2 D hD).trans hGH⟩,
    fun i => (hAB i).trans (by rw [hbB])⟩

private theorem projective_cofactor_exists [Fintype (TupleCoordinate σ degrees d)]
    (x : GCDStratum K σ degrees d) :
    ∃ z : CoordinateSpace K (TupleCoordinate σ degrees d),
      ∃ H, IsGCDOfDegree (tupleForm x.val.rep) d H ∧
        ∀ i, tupleForm x.val.rep i = tupleForm z.rep i * H := by
  classical
  obtain ⟨G, hG⟩ := x.property
  obtain ⟨b, hb, H, hH, hab⟩ := cofactor_exists x.val.rep x.val.rep_nonzero G hG
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K b hb
  let c : K := ↑u⁻¹
  have hc : c ≠ 0 := Units.ne_zero u⁻¹
  let H' := C c * H
  have hC : IsUnit (C c : MvPolynomial σ K) := (isUnit_iff_ne_zero.mpr hc).map C
  have hs (i) : tupleForm (Projectivization.mk K b hb).rep i = C (u : K) * tupleForm b i := by
    rw [← hu, ← formsLM_apply, Units.smul_def, map_smul, formsLM_apply]
    simp [Algebra.smul_def]
  refine ⟨Projectivization.mk K b hb, H', ⟨mul_ne_zero (C_ne_zero.mpr hc) hH.1, ?_, ?_, ?_⟩, ?_⟩
  · rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hc) hH.1, totalDegree_C, zero_add, hH.2.1]
  · intro i
    change C c * H ∣ _
    rw [mul_comm, hC.mul_right_dvd]
    exact hH.2.2.1 i
  · intro D hD
    exact (hH.2.2.2 D hD).trans (dvd_mul_left H (C c))
  · intro i
    rw [hs, hab]
    have huc : (u : K) * c = 1 := by simp [c]
    calc
      tupleForm b i * H = C ((u : K) * c) * (tupleForm b i * H) := by rw [huc, map_one, one_mul]
      _ = (C (u : K) * tupleForm b i) * H' := by rw [map_mul]; dsimp [H']; ring


end Algebra

open scoped Matrix

section Charts

variable {K : Type*} [Field K]

private theorem exists_nonzero_coordinate {ι : Type*} {a : ι →₀ K} (ha : a ≠ 0) :
    ∃ p, a p ≠ 0 := by
  by_contra! hz
  exact ha (Finsupp.ext hz)

private noncomputable def linearPolynomial {ι : Type*} [Fintype ι]
    (l : (ι →₀ K) →ₗ[K] K) : MvPolynomial ι K :=
  ∑ p, C (l (Finsupp.single p 1)) * X p

private theorem linearPolynomial_homogeneous {ι : Type*} [Fintype ι]
    (l : (ι →₀ K) →ₗ[K] K) :
    (linearPolynomial l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

private theorem eval_linearPolynomial {ι : Type*} [Fintype ι]
    (l : (ι →₀ K) →ₗ[K] K) (a : ι →₀ K) :
    eval (↑a) (linearPolynomial l) = l a := by
  classical
  have ha : (∑ i, a i • Finsupp.single i (1 : K)) = a := by
    ext i
    simp [Finsupp.single_apply, mul_ite, eq_comm]
  calc
    eval (↑a) (linearPolynomial l) = ∑ i, a i • l (Finsupp.single i 1) := by
      simp [linearPolynomial, smul_eq_mul, mul_comm]
    _ = l (∑ i, a i • Finsupp.single i 1) := by rw [map_sum]; simp_rw [map_smul]
    _ = l a := by rw [ha]

private theorem det_homogeneous {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix κ κ (MvPolynomial ι K)) (hP : ∀ i j, (P i j).IsHomogeneous 1) :
    P.det.IsHomogeneous (Fintype.card κ) := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro s _
  apply IsHomogeneous.C_mul
  simpa using IsHomogeneous.prod Finset.univ (fun i => P (s i) i) (fun _ => 1)
    (fun i _ => hP (s i) i)

private theorem morphism_of_kernel {ι κ W : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup W] [Module K W]
    {U : Set (CoordinateSpace K ι)} (f : U → CoordinateSpace K κ)
    (R : (ι →₀ K) →ₗ[K] (κ → K) →ₗ[K] W)
    (hR : ∀ (y : U) (b : κ → K), R y.val.rep b = 0 ↔
      ∃ r : K, b = r • (↑(f y).rep : κ → K)) :
    IsProjectiveMorphism f := by
  classical
  intro x
  obtain ⟨p, hp⟩ := exists_nonzero_coordinate x.val.rep_nonzero
  obtain ⟨j, hj⟩ := exists_nonzero_coordinate (f x).rep_nonzero
  let T : (ι →₀ K) →ₗ[K] (κ → K) →ₗ[K] K × W :=
    LinearMap.mk₂ K (fun a b => (a p * b j, R a b))
      (by intros; simp [add_mul])
      (by intros; simp [mul_assoc])
      (by intros; simp [mul_add])
      (by intros; simp [mul_left_comm])
  have hT : (T x.val.rep).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro b hb
    have hzero : R x.val.rep b = 0 := congrArg Prod.snd hb
    have hfirst : x.val.rep p * b j = 0 := congrArg Prod.fst hb
    obtain ⟨r, rfl⟩ := (hR x b).mp hzero
    have hr : r = 0 := by
      change x.val.rep p * (r * (f x).rep j) = 0 at hfirst
      exact ((mul_eq_zero.mp hfirst).resolve_left hp |> mul_eq_zero.mp).resolve_right hj
    simp [hr]
  obtain ⟨S, hS⟩ := (T x.val.rep).exists_leftInverse_of_injective hT
  let v := S (1, 0)
  let M (a : ι →₀ K) := (S.comp (T a)).toMatrix'
  have hMx : M x.val.rep = 1 := by
    change (S.comp (T x.val.rep)).toMatrix' = 1
    rw [hS, LinearMap.toMatrix'_id]
  let P : Matrix κ κ (MvPolynomial ι K) := Matrix.of fun i k =>
    linearPolynomial
      { toFun := fun a => M a i k
        map_add' := by intros; simp [M]
        map_smul' := by intros; simp [M] }
  have hP (i k) : (P i k).IsHomogeneous 1 := linearPolynomial_homogeneous _
  have hevP (a : ι →₀ K) : (eval (↑a)).mapMatrix P = M a := by
    ext i k
    exact eval_linearPolynomial _ _
  let Q (i : κ) : MvPolynomial ι K := C (v i) * X p
  have hQ (i) : (Q i).IsHomogeneous 1 := isHomogeneous_C_mul_X _ _
  let F (k : κ) := P.det * (P.updateCol k Q).det
  have hF (k) : (F k).IsHomogeneous (Fintype.card κ + Fintype.card κ) := by
    apply (det_homogeneous P hP).mul
    apply det_homogeneous
    intro i l
    rw [Matrix.updateCol_apply]
    split
    · exact hQ i
    · exact hP i l
  let B (y : U) : κ → K := ↑(f y).rep
  let w (y : U) : κ → K := y.val.rep p • v
  have hMB (y : U) : M y.val.rep *ᵥ B y = B y j • w y := by
    have hy : R y.val.rep (B y) = 0 :=
      (hR y (B y)).mpr ⟨1, (one_smul K _).symm⟩
    change (S.comp (T y.val.rep)).toMatrix' *ᵥ B y = _
    rw [LinearMap.toMatrix'_mulVec]
    change S (y.val.rep p * B y j, R y.val.rep (B y)) = _
    rw [hy, show (y.val.rep p * B y j, (0 : W)) = (B y j * y.val.rep p) • (1, 0) by
      simp [mul_comm]]
    rw [map_smul, mul_smul]
  have hEval (y : U) (k : κ) :
      eval (↑y.val.rep) (F k) = (M y.val.rep).det * (M y.val.rep).cramer (w y) k := by
    have hq : (eval (↑y.val.rep)) ∘ Q = w y := by
      funext i
      simp [Q, w, mul_comm]
    have hh : (eval (↑y.val.rep)).mapMatrix (P.updateCol k Q) =
        (M y.val.rep).updateCol k (w y) := by
      change (P.updateCol k Q).map (eval (↑y.val.rep)) = _
      rw [Matrix.map_updateCol, show P.map (eval (↑y.val.rep)) = M y.val.rep from hevP _, hq]
    change eval (↑y.val.rep) (P.det * (P.updateCol k Q).det) = _
    rw [map_mul, RingHom.map_det, RingHom.map_det, hevP, hh, Matrix.cramer_apply]
  have hCramer (y : U) :
      B y j • (M y.val.rep).cramer (w y) = (M y.val.rep).det • B y := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← Matrix.mulVec_smul, ← hMB,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨_, F, j, hF, ?_, ?_⟩
  · rw [hEval, hMx, Matrix.det_one, Matrix.cramer_one, one_mul]
    change w x j ≠ 0
    have h := congr_fun (hMB x) j
    rw [hMx, Matrix.one_mulVec] at h
    intro hz
    exact hj (h.trans (by simp [Pi.smul_apply, hz]))
  · intro y hy
    rw [hEval] at hy
    have hdet : (M y.val.rep).det ≠ 0 := (mul_ne_zero_iff.mp hy).1
    have hbj : B y j ≠ 0 := by
      intro hz
      have hh := hMB y
      rw [hz, zero_smul] at hh
      obtain ⟨k, hk⟩ := exists_nonzero_coordinate (f y).rep_nonzero
      exact hdet (Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
        hh (mem_nonZeroDivisors_of_ne_zero hk))
    refine ⟨Units.mk0 ((M y.val.rep).det * (M y.val.rep).det / B y j)
      (div_ne_zero (mul_ne_zero hdet hdet) hbj), ?_⟩
    intro k
    have hh := congr_fun (hCramer y) k
    change B y j * (M y.val.rep).cramer (w y) k = (M y.val.rep).det * B y k at hh
    have hsol := (eq_div_iff hbj).mpr (mul_comm _ _ |>.trans hh)
    rw [hEval, hsol]
    change (M y.val.rep).det * ((M y.val.rep).det * B y k / B y j) =
      ((M y.val.rep).det * (M y.val.rep).det / B y j) * B y k
    ring


end Charts

section Bridge

variable {K σ : Type*} [Field K] {t d : ℕ} {degrees : Fin t → ℕ}

private theorem cofactor_morphism
    [Fintype (TupleCoordinate σ degrees 0)] [Fintype (TupleCoordinate σ degrees d)]
    (f : GCDStratum K σ degrees d → CoordinateSpace K (TupleCoordinate σ degrees d))
    (hf : ∀ x, ∃ H, IsGCDOfDegree (tupleForm x.val.rep) d H ∧
      ∀ i, tupleForm x.val.rep i = tupleForm (f x).rep i * H) :
    IsProjectiveMorphism f := by
  classical
  let κ := TupleCoordinate σ degrees d
  let ι := TupleCoordinate σ degrees 0
  let E := Finsupp.linearEquivFunOnFinite K K κ
  let R : (ι →₀ K) →ₗ[K] (κ → K) →ₗ[K] (Fin t → Fin t → MvPolynomial σ K) :=
    LinearMap.mk₂ K
      (fun a b i j =>
        formsLM 0 i a * formsLM d j (E.symm b) - formsLM 0 j a * formsLM d i (E.symm b))
      (by
        intros
        funext i j
        simp only [map_add, Pi.add_apply, add_mul]
        abel)
      (by
        intros
        funext i j
        simp only [map_smul, Pi.smul_apply, smul_mul_assoc, smul_sub])
      (by
        intros
        funext i j
        simp only [map_add, Pi.add_apply, mul_add]
        abel)
      (by
        intros
        funext i j
        simp only [map_smul, Pi.smul_apply, mul_smul_comm, smul_sub])
  have hR (a : ι →₀ K) (b : κ → K) (i j : Fin t) :
      R a b i j =
        tupleForm a i * tupleForm (E.symm b) j - tupleForm a j * tupleForm (E.symm b) i := by
    simp [R, formsLM_apply]
  apply morphism_of_kernel f R
  intro y b
  obtain ⟨H, hH, hab⟩ := hf y
  constructor
  · intro h
    have hcross (i j : Fin t) :
        tupleForm y.val.rep i * tupleForm (E.symm b) j =
          tupleForm y.val.rep j * tupleForm (E.symm b) i := by
      apply sub_eq_zero.mp
      rw [← hR, h]
      rfl
    obtain ⟨r, hr⟩ :=
      cofactorKernel y.val.rep (f y).rep (f y).rep_nonzero H hH hab (E.symm b) hcross
    refine ⟨r, ?_⟩
    change b = r • E (f y).rep
    simpa only [LinearEquiv.apply_symm_apply, map_smul] using
      congrArg (fun p : κ →₀ K => E p) hr
  · rintro ⟨r, rfl⟩
    rw [map_smul]
    suffices R y.val.rep (↑(f y).rep) = 0 by rw [this, smul_zero]
    funext i j
    rw [hR, show E.symm (↑(f y).rep) = (f y).rep from E.symm_apply_apply _, hab i, hab j]
    change (tupleForm (f y).rep i * H) * tupleForm (f y).rep j -
      (tupleForm (f y).rep j * H) * tupleForm (f y).rep i = 0
    ring

end Bridge

end OMA.Mo300211

open OMA.Mo300211 OMA.S_mo_300211

theorem OMA.solution : type_of% @OMA.S_mo_300211.main := by
  classical
  intro K σ _ _ _ t degrees d
  letI : Fintype (TupleCoordinate σ degrees 0) := coordFintype degrees 0
  letI : Fintype (TupleCoordinate σ degrees d) := coordFintype degrees d
  choose f hf using (fun x : GCDStratum K σ degrees d => projective_cofactor_exists x)
  exact ⟨fun x => (x, f x), cofactor_morphism f hf, fun x => ⟨rfl, hf x⟩⟩
