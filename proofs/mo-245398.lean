import OMAStatements.S_mo_245398

/-
Crux (mass of a pair of extreme vertices).
For every n : ℕ, every vertices : Finset (Space n), and every a b : Space n such
that a ≠ b and both a and b belong to the set V of extreme vertices of the convex
hull of vertices, let
  p ε a x = Real.exp (inner ℝ a x / ε) / ∑ c ∈ V, Real.exp (inner ℝ c x / ε).
Then
  Tendsto (fun ε : ℝ => ∫ x in unitBall n, p ε a x * p ε b x / ε)
    (𝓝[>] (0 : ℝ))
    (𝓝 ((Measure.euclideanHausdorffMeasure (2 * n - 1)
      (dualCone V a b ∩ unitBall n)).toReal / dist a b)).
-/

namespace OMA.S_mo_245398

open Filter MeasureTheory Matrix
open scoped BigOperators Topology RealInnerProductSpace ContDiff


private noncomputable def laplacian {n : ℕ} (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i : Fin n × Fin 2, mixedPartial f x i i

private theorem sum_replaceColumn_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    (∑ j, (Matrix.of (fun i k => if k = j then A i k else B i k)).det) =
      (B.adjugate * A).trace := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply]
  have heq : Matrix.of (fun i k => if k = j then A i k else B i k) =
      B.updateCol j (fun i => A i j) := by
    ext i k
    by_cases h : k = j <;> simp [Matrix.updateCol_apply, h]
  rw [heq, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl


private theorem det_scalar_add_rankOne {m : ℕ} (a : ℂ)
    (u v : Fin (m + 2) → ℂ) (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) + Matrix.vecMulVec u v).det =
      a ^ (m + 1) * (a + v ⬝ᵥ u) := by
  have hfactor :
      a • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) + Matrix.vecMulVec u v =
        a • (1 + Matrix.vecMulVec (a⁻¹ • u) v) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, mul_add]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  rw [hfactor, Matrix.det_smul, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ a⁻¹, ← Finset.mul_sum]
  change a ^ (m + 1 + 1) * (1 + a⁻¹ * (v ⬝ᵥ u)) = _
  rw [pow_succ]
  field_simp [ha]
  rfl

private theorem adjugate_scalar_add_rankOne {m : ℕ} (a : ℂ)
    (u v : Fin (m + 2) → ℂ) :
    (a • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) + Matrix.vecMulVec u v).adjugate =
      a ^ m • ((a + v ⬝ᵥ u) • 1 - Matrix.vecMulVec u v) := by
  let I : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := 1
  let S := Matrix.vecMulVec u v
  let h := v ⬝ᵥ u
  change (a • I + S).adjugate = a ^ m • ((a + h) • I - S)
  have hS : S * S = h • S := by
    rw [show S = Matrix.vecMulVec u v from rfl, Matrix.vecMulVec_mul_vecMulVec]
    ext i j
    simp [h, Matrix.vecMulVec_apply, mul_left_comm]
  have hcont : Continuous (fun t : ℂ => (t • I + S).adjugate) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.adjugate_apply]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro k l
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact continuous_const
    · simp only [Matrix.updateRow_ne hk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
  have hcont' : Continuous (fun t : ℂ => t ^ m • ((t + h) • I - S)) :=
    (continuous_id.pow m).smul ((continuous_id.add continuous_const).smul continuous_const
      |>.sub continuous_const)
  have hfinite : ({0, -h} : Set ℂ).Finite := (Set.finite_singleton _).insert _
  have hdense := hfinite.countable.dense_compl ℂ
  apply congrFun (hcont.ext_on hdense hcont' ?_) a
  intro t ht
  have ht₀ : t ≠ 0 := fun he => ht (he ▸ Set.mem_insert _ _)
  have hth : t + h ≠ 0 := fun he => ht (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
    (eq_neg_of_add_eq_zero_left he)))
  let B := t • I + S
  have hd : B.det = t ^ (m + 1) * (t + h) := det_scalar_add_rankOne t u v ht₀
  have hunit : IsUnit B.det := by
    rw [isUnit_iff_ne_zero, hd]
    exact mul_ne_zero (pow_ne_zero _ ht₀) hth
  have hmul : B * ((t + h) • I - S) = (t * (t + h)) • I := by
    change (t • I + S) * ((t + h) • I - S) = _
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, hS]
    simp only [show I = 1 from rfl, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [add_smul]
    abel
  have heq : B * B.adjugate = B * (t ^ m • ((t + h) • I - S)) := by
    rw [Matrix.mul_smul, hmul, Matrix.mul_adjugate, hd, smul_smul, pow_succ]
    simpa only [I, mul_assoc]
  simpa only [Matrix.nonsing_inv_mul_cancel_left B _ hunit] using
    congrArg (fun M => B⁻¹ * M) heq


private noncomputable def complexCoord {n : ℕ} (x : Space n) (j : Fin n) : ℂ :=
  ⟨x (j, 0), x (j, 1)⟩

private theorem trace_ddcMatrix_re {n : ℕ} (f : Space n → ℝ) (x : Space n) :
    (ddcMatrix f x).trace.re = laplacian f x := by
  change Complex.reAddGroupHom (∑ j, ddcMatrix f x j j) = _
  rw [map_sum]
  simp [laplacian, ddcMatrix, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem mixedPartial_radial {n : ℕ} (g : Space n → ℝ) (G : ℝ → ℝ)
    (hg : ∀ y, g y = G (‖y‖ ^ 2))
    (hG : ∀ s > 0, ContDiffAt ℝ 2 G s)
    (x : Space n) (hx : 0 < ‖x‖ ^ 2) (i j : Fin n × Fin 2) :
    mixedPartial g x i j =
      2 * deriv G (‖x‖ ^ 2) * (if i = j then 1 else 0) +
        4 * deriv (deriv G) (‖x‖ ^ 2) * x i * x j := by
  let e := EuclideanSpace.basisFun (Fin n × Fin 2) ℝ
  have hD : (fun y => fderiv ℝ g y (e j)) =ᶠ[𝓝 x]
      (fun y => 2 * deriv G (‖y‖ ^ 2) * y j) := by
    filter_upwards [((continuousAt_const : ContinuousAt (fun _ : Space n => (0 : ℝ)) x)).eventually_lt
      (continuous_norm.pow 2 : Continuous (fun y : Space n => ‖y‖ ^ 2)).continuousAt hx] with y hy
    change 0 < ‖y‖ ^ 2 at hy
    have h := ((hG _ hy).differentiableAt two_ne_zero).hasDerivAt.comp_hasFDerivAt y
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have h' : g = G ∘ fun z : Space n => ‖z‖ ^ 2 := funext hg
    change HasFDerivAt (G ∘ fun z : Space n => ‖z‖ ^ 2) _ y at h
    rw [h', h.fderiv]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
    have he : inner ℝ y (e j) = y j := EuclideanSpace.inner_basisFun_real _ y j
    rw [he]
    simp [smul_eq_mul]
    ring
  have hderiv : HasDerivAt (deriv G) (deriv (deriv G) (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    (((hG _ hx).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have ha := (hderiv.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul 2
  have hb : HasFDerivAt (fun y : Space n => y j) (innerSL ℝ (e j)) x := by
    have he : (fun y : Space n => y j) = ⇑(innerSL ℝ (e j)) :=
      funext fun y => (EuclideanSpace.basisFun_inner _ _ y j).symm
    rw [he]
    exact (innerSL ℝ (e j)).hasFDerivAt
  change fderiv ℝ (fun y => fderiv ℝ g y (e j)) x (e i) = _
  rw [hD.fderiv_eq]
  have hab := (ha.mul hb).fderiv
  change fderiv ℝ (fun y : Space n => 2 * deriv G (‖y‖ ^ 2) * y j) x = _ at hab
  rw [hab]
  have hji : inner ℝ (e j) (e i) = if i = j then 1 else 0 := by
    rw [real_inner_comm]
    exact orthonormal_iff_ite.mp e.orthonormal i j
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, hji, Function.comp_apply]
  have hi : inner ℝ x (e i) = x i := EuclideanSpace.inner_basisFun_real _ x i
  rw [hi]
  simp [smul_eq_mul]
  ring

private theorem ddcMatrix_radial {n : ℕ} (g : Space n → ℝ) (G : ℝ → ℝ)
    (hg : ∀ y, g y = G (‖y‖ ^ 2))
    (hG : ∀ s > 0, ContDiffAt ℝ 2 G s)
    (x : Space n) (hx : 0 < ‖x‖ ^ 2) :
    ddcMatrix g x =
      (↑(4 * deriv G (‖x‖ ^ 2)) : ℂ) • 1 +
        Matrix.vecMulVec (fun j => (↑(4 * deriv (deriv G) (‖x‖ ^ 2)) : ℂ) *
          star (complexCoord x j)) (complexCoord x) := by
  ext j k
  apply Complex.ext
  all_goals
    simp only [ddcMatrix, mixedPartial_radial g G hg hG x hx, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.one_apply,
      complexCoord, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    by_cases hjk : j = k
    · subst k
      simp <;> ring
    · simp [hjk] <;> ring

private noncomputable abbrev basisVec {n : ℕ} (i : Fin n × Fin 2) : Space n :=
  EuclideanSpace.basisFun _ ℝ i

private noncomputable def complexPartial {n : ℕ} (j : Fin n)
    (h : Space n → ℂ) (x : Space n) : ℂ :=
  fderiv ℝ h x (basisVec (j, 0)) - Complex.I * fderiv ℝ h x (basisVec (j, 1))

private noncomputable def complexGradient {n : ℕ} (f : Space n → ℝ)
    (j : Fin n) (x : Space n) : ℂ :=
  (↑(fderiv ℝ f x (basisVec (j, 0))) : ℂ) +
    Complex.I * (↑(fderiv ℝ f x (basisVec (j, 1))) : ℂ)

private theorem contDiff_directional {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space n → F} {r : ℕ∞ω}
    (hf : ContDiff ℝ (r + 1) f) (v : Space n) :
    ContDiff ℝ r (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

private theorem contDiff_complexGradient {n : ℕ} {r : ℕ∞ω} {f : Space n → ℝ}
    (hf : ContDiff ℝ (r + 1) f) (j : Fin n) :
    ContDiff ℝ r (complexGradient f j) := by
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_directional hf _)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_directional hf _)))

private theorem contDiff_complexPartial {n : ℕ} {r : ℕ∞ω} {h : Space n → ℂ}
    (hh : ContDiff ℝ (r + 1) h) (j : Fin n) :
    ContDiff ℝ r (complexPartial j h) :=
  (contDiff_directional hh _).sub (contDiff_const.mul (contDiff_directional hh _))

private theorem complexPartial_gradient {n : ℕ} {f : Space n → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin n) (x : Space n) :
    complexPartial i (complexGradient f j) x = ddcMatrix f x i j := by
  have hd (a : Fin 2) : DifferentiableAt ℝ (fun y => fderiv ℝ f y (basisVec (j, a))) x :=
    (contDiff_directional (r := 1) hf _).differentiable one_ne_zero x
  have h0 := Complex.ofRealCLM.hasFDerivAt.comp x (hd 0).hasFDerivAt
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp x (hd 1).hasFDerivAt
  unfold complexPartial
  rw [show fderiv ℝ (complexGradient f j) x = _ from (h0.add (h1.const_mul Complex.I)).fderiv]
  apply Complex.ext <;>
    simp [ddcMatrix, mixedPartial, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring

private theorem fderiv_directional_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space n → F} {x : Space n}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v w : Space n) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [fderiv_clm_apply hf (differentiableAt_const w)]
  simp

private theorem complexPartial_comm {n : ℕ} {f : Space n → ℂ}
    (hf : ContDiff ℝ 2 f) (i j : Fin n) (x : Space n) :
    complexPartial i (complexPartial j f) x = complexPartial j (complexPartial i f) x := by
  have hd (a : Fin n × Fin 2) :
      DifferentiableAt ℝ (fun y => fderiv ℝ f y (basisVec a)) x :=
    (contDiff_directional (r := 1) hf _).differentiable one_ne_zero x
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hs := hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp [minSmoothness])
  have he (k : Fin n) (v : Space n) :
      fderiv ℝ (complexPartial k f) x v =
        fderiv ℝ (fderiv ℝ f) x v (basisVec (k, 0)) -
          Complex.I * fderiv ℝ (fderiv ℝ f) x v (basisVec (k, 1)) := by
    have hh := ((hd (k, 0)).hasFDerivAt.sub ((hd (k, 1)).hasFDerivAt.const_mul Complex.I)).fderiv
    change fderiv ℝ (complexPartial k f) x = _ at hh
    rw [hh]
    simp [smul_eq_mul, fderiv_directional_apply hfd]
  unfold complexPartial
  change fderiv ℝ (complexPartial j f) x _ - _ * fderiv ℝ (complexPartial j f) x _ =
    fderiv ℝ (complexPartial i f) x _ - _ * fderiv ℝ (complexPartial i f) x _
  simp only [he]
  rw [hs.eq (basisVec (j, 0)) (basisVec (i, 0)),
    hs.eq (basisVec (j, 0)) (basisVec (i, 1)),
    hs.eq (basisVec (j, 1)) (basisVec (i, 0)),
    hs.eq (basisVec (j, 1)) (basisVec (i, 1))]
  ring

private theorem complexPartial_sum {n : ℕ} {ι : Type*}
    (s : Finset ι) (h : ι → Space n → ℂ) (hd : ∀ i ∈ s, Differentiable ℝ (h i))
    (j : Fin n) (x : Space n) :
    complexPartial j (fun y => ∑ i ∈ s, h i y) x =
      ∑ i ∈ s, complexPartial j (h i) x := by
  unfold complexPartial
  rw [fderiv_fun_sum (fun i hi => hd i hi x)]
  simp [ContinuousLinearMap.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem complexPartial_const_mul {n : ℕ} (j : Fin n) (c : ℂ)
    (h : Space n → ℂ) (hd : Differentiable ℝ h) (x : Space n) :
    complexPartial j (fun y => c * h y) x = c * complexPartial j h x := by
  unfold complexPartial
  rw [((hd x).hasFDerivAt.const_mul c).fderiv]
  simp [smul_eq_mul]
  ring

private theorem complexPartial_finsetProd {n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (h : ι → Space n → ℂ) (hd : ∀ i ∈ s, Differentiable ℝ (h i))
    (j : Fin n) (x : Space n) :
    complexPartial j (fun y => ∏ i ∈ s, h i y) x =
      ∑ i ∈ s, (∏ l ∈ s.erase i, h l x) * complexPartial j (h i) x := by
  unfold complexPartial
  rw [fderiv_finsetProd (fun i hi => hd i hi x)]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem adjugate_perm_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (k j : ι) :
    B.adjugate k j =
      ∑ σ : Equiv.Perm ι, (if σ k = j then (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) else 0) *
        ∏ l ∈ Finset.univ.erase k, B (σ l) l := by
  have hadj : B.adjugate k j = (B.updateCol k (Pi.single j 1)).det := by
    change B.adjugateᵀ j k = _
    rw [Matrix.adjugate_transpose, Matrix.adjugate_apply,
      Matrix.updateRow_transpose, Matrix.det_transpose]
  rw [hadj, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [Matrix.updateCol_self, Pi.single_apply]
  have hp :
      (∏ l ∈ Finset.univ.erase k, B.updateCol k (Pi.single j 1) (σ l) l) =
        ∏ l ∈ Finset.univ.erase k, B (σ l) l := by
    exact Finset.prod_congr rfl fun l hl =>
      Matrix.updateCol_ne (Finset.ne_of_mem_erase hl)
  rw [hp]
  split_ifs with hj <;> simp [hj]

private theorem complexPartial_adjugate_sum_eq_zero {n : ℕ}
    (B : Space n → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ i j, Differentiable ℝ (fun x => B x i j))
    (hsymm : ∀ i j k x, complexPartial i (fun y => B y j k) x =
      complexPartial j (fun y => B y i k) x)
    (k : Fin n) (x : Space n) :
    (∑ j, complexPartial j (fun y => (B y).adjugate k j) x) = 0 := by
  classical
  let P (σ : Equiv.Perm (Fin n)) (y : Space n) := ∏ l ∈ Finset.univ.erase k, B y (σ l) l
  let c (j : Fin n) (σ : Equiv.Perm (Fin n)) : ℂ :=
    if σ k = j then (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) else 0
  have hP (σ : Equiv.Perm (Fin n)) : Differentiable ℝ (P σ) := fun y =>
    (HasFDerivAt.finsetProd (u := Finset.univ.erase k)
      (g := fun l (z : Space n) => B z (σ l) l)
      (fun l _ => (hB (σ l) l y).hasFDerivAt)).differentiableAt
  have hrep (j : Fin n) : (fun y => (B y).adjugate k j) =
      fun y => ∑ σ, c j σ * P σ y := funext fun y => adjugate_perm_sum (B y) k j
  have hexp (j : Fin n) : complexPartial j (fun y => (B y).adjugate k j) x =
      ∑ σ, c j σ * complexPartial j (P σ) x := by
    rw [hrep j, complexPartial_sum Finset.univ (fun σ y => c j σ * P σ y)
      (fun σ _ => (differentiable_const (c j σ)).mul (hP σ))]
    exact Finset.sum_congr rfl fun σ _ => complexPartial_const_mul j (c j σ) (P σ) (hP σ) x
  simp_rw [hexp]
  dsimp only [c]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hder (σ : Equiv.Perm (Fin n)) : complexPartial (σ k) (P σ) x =
      ∑ l ∈ Finset.univ.erase k,
        (∏ r ∈ (Finset.univ.erase k).erase l, B x (σ r) r) *
          complexPartial (σ k) (fun y => B y (σ l) l) x :=
    complexPartial_finsetProd _ _ (fun l _ => hB (σ l) l) _ _
  simp_rw [hder, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l hl
  have hlk := Finset.ne_of_mem_erase hl
  let swap : Equiv.Perm (Fin n) := Equiv.swap k l
  let term := fun σ : Equiv.Perm (Fin n) =>
    (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
      ((∏ r ∈ (Finset.univ.erase k).erase l, B x (σ r) r) *
        complexPartial (σ k) (fun y => B y (σ l) l) x)
  change (∑ σ, term σ) = 0
  have hsign (σ : Equiv.Perm (Fin n)) :
      (↑(↑(Equiv.Perm.sign (σ * swap)) : ℤ) : ℂ) =
        -(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) := by
    simp [swap, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hlk.symm]
  have hterm (σ : Equiv.Perm (Fin n)) : term (σ * swap) = -term σ := by
    dsimp only [term]
    rw [hsign, neg_mul]
    have hp : (∏ r ∈ (Finset.univ.erase k).erase l, B x ((σ * swap) r) r) =
        ∏ r ∈ (Finset.univ.erase k).erase l, B x (σ r) r := by
      apply Finset.prod_congr rfl
      intro r hr
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr)]
    rw [hp]
    simp only [Equiv.Perm.mul_apply, swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [hsymm (σ l) (σ k) l x]
  have heq : (∑ σ, term σ) = ∑ σ, -term σ := by
    simpa only [Equiv.coe_mulRight, hterm] using
      (Equiv.sum_comp (Equiv.mulRight swap) term).symm
  rw [Finset.sum_neg_distrib] at heq
  linear_combination heq / 2

private theorem integral_directionalDerivative_zero {n : ℕ}
    (f : Space n → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : Space n) :
    (∫ x, fderiv ℝ f x v) = 0 := by
  have hcs : HasCompactSupport (fun x => fderiv ℝ f x v) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Space n →L[ℝ] ℝ => L v) (by simp)
  have hI : Integrable (fun x => fderiv ℝ f x v) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport hcs
  simpa using
    (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ : Space n => (1 : ℝ)) (g := f) (v := v)
      (by simp) (by simpa using hI)
      (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
      (fun _ _ => differentiableAt_const _)
      (fun _ _ => hf.differentiable one_ne_zero _))

private theorem smoothTransition_deriv_zero_of_lt_zero {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => 0) :=
    (gt_mem_nhds ht).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
  rw [he.deriv_eq, deriv_const]

private theorem smoothTransition_deriv_zero_of_one_lt {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => 1) :=
    (lt_mem_nhds ht).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
  rw [he.deriv_eq, deriv_const]

private theorem smoothTransition_deriv_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |deriv Real.smoothTransition t| ≤ K := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max K 0, le_max_right .., fun t => ?_⟩
  by_cases ht₀ : t < 0
  · rw [smoothTransition_deriv_zero_of_lt_zero ht₀, abs_zero]
    exact le_max_right ..
  by_cases ht₁ : 1 < t
  · rw [smoothTransition_deriv_zero_of_one_lt ht₁, abs_zero]
    exact le_max_right ..
  exact (hK t ⟨le_of_not_gt ht₀, le_of_not_gt ht₁⟩).trans (le_max_left ..)

private theorem integral_divergence_eq_zero {n : ℕ} {ι : Type*} [Fintype ι]
    (e : ι → Space n) (v : ι → Space n → ℝ)
    (hv : ∀ i, ContDiff ℝ 1 (v i))
    (C : ℝ) (hC : 0 ≤ C)
    (hflux : ∀ x ∈ unitBall n,
      |∑ i, inner ℝ x (e i) * v i x| ≤ C * (1 - ‖x‖ ^ 2)) :
    (∫ x in unitBall n, ∑ i, fderiv ℝ (v i) x (e i)) = 0 := by
  classical
  let Kball := unitBall n
  let μ : Measure (Space n) := volume.restrict Kball
  let D : Space n → ℝ := fun x => ∑ i, fderiv ℝ (v i) x (e i)
  let P : Space n → ℝ := fun x => ∑ i, inner ℝ x (e i) * v i x
  let a : ℕ → ℝ := fun k => (k : ℝ) + 1
  let t := fun (k : ℕ) (x : Space n) => a k * (1 - ‖x‖ ^ 2)
  let cut := fun k x => Real.smoothTransition (t k x)
  let G := fun k (x : Space n) =>
    cut k x * D x - 2 * a k * deriv Real.smoothTransition (t k x) * P x
  have hmeas : MeasurableSet Kball := Metric.isClosed_closedBall.measurableSet
  have hcomp : IsCompact Kball := isCompact_closedBall _ _
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have hcut (k : ℕ) : ContDiff ℝ 1 (cut k) := by
    apply Real.smoothTransition.contDiff.comp
    exact contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  have hD : Continuous D := continuous_finsetSum _ fun i _ =>
    ((hv i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hP : Continuous P := continuous_finsetSum _ fun i _ =>
    (continuous_id.inner continuous_const).mul (hv i).continuous
  have hct (k : ℕ) : Continuous (t k) := by dsimp [t]; fun_prop
  have hG (k : ℕ) : Continuous (G k) :=
    ((hcut k).continuous.mul hD).sub
      ((continuous_const.mul
        (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
          (hct k))).mul hP)
  have hcut_zero (k : ℕ) (x : Space n) (hx : x ∉ Kball) : cut k x = 0 := by
    have hxn : 1 < ‖x‖ := lt_of_not_ge (by simpa [Kball, unitBall] using hx)
    exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (ha k).le (by nlinarith))
  have hGsupp (k : ℕ) : Function.support (G k) ⊆ Kball := by
    intro x hx
    by_contra hx'
    have hxn : 1 < ‖x‖ := lt_of_not_ge (by simpa [Kball, unitBall] using hx')
    have ht : t k x < 0 := mul_neg_of_pos_of_neg (ha k) (by nlinarith)
    exact hx (by simp [G, hcut_zero k x hx', smoothTransition_deriv_zero_of_lt_zero ht])
  have hGzero (k : ℕ) : ∫ x, G k x ∂μ = 0 := by
    let W := fun i x => cut k x * v i x
    have hWdiff (i : ι) : ContDiff ℝ 1 (W i) := (hcut k).mul (hv i)
    have hWsupp (i : ι) : HasCompactSupport (W i) := by
      apply HasCompactSupport.of_support_subset_isCompact hcomp
      intro x hx
      by_contra hx'
      exact hx (by simp [W, hcut_zero k x hx'])
    have hWderiv (i : ι) (x : Space n) :
        fderiv ℝ (W i) x (e i) =
          cut k x * fderiv ℝ (v i) x (e i) -
            (2 * a k * deriv Real.smoothTransition (t k x)) *
              (inner ℝ x (e i) * v i x) := by
      have ht' : HasFDerivAt (t k) ((-2 * a k) • innerSL ℝ x) x := by
        have hF : t k = fun y => a k - a k * ‖y‖ ^ 2 := by
          funext y
          dsimp [t]
          ring
        rw [hF]
        have h := (hasFDerivAt_const (a k) x).sub
          ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (a k))
        have hlin :
            (0 : Space n →L[ℝ] ℝ) - a k • ((2 : ℕ) • innerSL ℝ x) =
              (-2 * a k) • innerSL ℝ x := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
          ext y
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
          ring
        rw [← hlin]
        exact h
      have hc' := ((Real.smoothTransition.contDiff (n := 1)).differentiable
        one_ne_zero (t k x)).hasDerivAt.comp_hasFDerivAt x ht'
      have hWd := (hc'.mul ((hv i).differentiable one_ne_zero x).hasFDerivAt).fderiv
      change fderiv ℝ (W i) x = _ at hWd
      rw [hWd]
      simp [cut, smul_eq_mul]
      ring
    have hWsum (x : Space n) : G k x = ∑ i, fderiv ℝ (W i) x (e i) := by
      simp only [hWderiv, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    change (∫ x in Kball, G k x) = 0
    rw [← integral_indicator hmeas, Set.indicator_eq_self.mpr (hGsupp k)]
    simp_rw [hWsum]
    rw [integral_finsetSum]
    · simp [integral_directionalDerivative_zero _ (hWdiff _) (hWsupp _) (e _)]
    · intro i _
      refine ((hWdiff i).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport ?_
      exact ((hWsupp i).fderiv ℝ).comp_left (g := fun L : Space n →L[ℝ] ℝ => L (e i)) (by simp)
  obtain ⟨K, hK, hKbound⟩ := smoothTransition_deriv_bound
  have haa : ∀ᵐ x ∂μ, x ∈ Kball := ae_restrict_mem hmeas
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hD.continuousOn
  have hbound (k : ℕ) : ∀ᵐ x ∂μ, ‖G k x‖ ≤ M + 2 * K * C := by
    filter_upwards [haa] with x hx
    have hxnorm : ‖x‖ ≤ 1 := by simpa [Kball, unitBall] using hx
    have hfirst : |cut k x * D x| ≤ M := by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hM x hx)
    have hsecond : |2 * a k * deriv Real.smoothTransition (t k x) * P x| ≤ 2 * K * C := by
      by_cases ht : 1 < t k x
      · simp [smoothTransition_deriv_zero_of_one_lt ht, mul_nonneg, hK, hC]
      · have ht' : t k x ≤ 1 := le_of_not_gt ht
        have hT : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        calc
          |2 * a k * deriv Real.smoothTransition (t k x) * P x|
              = 2 * a k * |deriv Real.smoothTransition (t k x)| * |P x| := by
                simp only [abs_mul, abs_of_nonneg (ha k).le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ 2 * a k * K * (C * (1 - ‖x‖ ^ 2)) := by
            have h₁ : 2 * a k * |deriv Real.smoothTransition (t k x)| ≤ 2 * a k * K :=
              mul_le_mul_of_nonneg_left (hKbound _) (by positivity)
            exact mul_le_mul h₁ (hflux x hx) (abs_nonneg _) (by positivity)
          _ = (2 * K * C) * t k x := by dsimp [t]; ring
          _ ≤ 2 * K * C := mul_le_of_le_one_right (by positivity) ht'
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add hfirst hsecond)
  have hae' : ∀ᵐ x ∂μ, x ∉ Metric.sphere (0 : Space n) 1 := by
    apply ae_mono Measure.restrict_le_self
    exact ae_iff.mpr (by simpa only [not_not, Set.setOf_mem_eq] using
      (Measure.addHaar_sphere_of_ne_zero volume (0 : Space n) one_ne_zero))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => G k x) atTop (𝓝 (D x)) := by
    filter_upwards [haa, hae'] with x hx hxs
    have hxnorm : ‖x‖ < 1 := lt_of_le_of_ne
      (by simpa [Kball, unitBall] using hx) (by simpa using hxs)
    have hxpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have htlim : Tendsto (fun k => t k x) atTop atTop :=
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const hxpos
    have heq : (fun k => G k x) =ᶠ[atTop] fun _ => D x :=
      (htlim.eventually (eventually_gt_atTop 1)).mono fun k hk => by
        simp [G, cut, Real.smoothTransition.one_of_one_le hk.le,
          smoothTransition_deriv_zero_of_one_lt hk]
    exact tendsto_const_nhds.congr' heq.symm
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hcomp.measure_lt_top.ne
  have hI := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => M + 2 * K * C)
    (fun k => (hG k).aestronglyMeasurable) (integrable_const _) hbound hlim
  simp only [hGzero] at hI
  exact tendsto_nhds_unique hI tendsto_const_nhds

private theorem integral_divergence_of_zero_flux {n : ℕ} {ι : Type*} [Fintype ι]
    (e : ι → Space n) (v : ι → Space n → ℝ)
    (hv : ∀ i, ContDiff ℝ 1 (v i))
    (u : Space n) (hu : ‖u‖ = 1)
    (hflux : ∀ x : Space n, ‖x‖ = 1 → ∑ i, inner ℝ x (e i) * v i x = 0) :
    (∫ x in unitBall n, ∑ i, fderiv ℝ (v i) x (e i)) = 0 := by
  let P : Space n → ℝ := fun x => ∑ i, inner ℝ x (e i) * v i x
  have hP : ContDiff ℝ 1 P := ContDiff.sum fun i _ =>
    (contDiff_id.inner ℝ contDiff_const).mul (hv i)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn
    (hP.continuous_fderiv one_ne_zero).continuousOn
  refine integral_divergence_eq_zero e v hv (max C 0) (le_max_right _ _) ?_
  intro x hx
  have hnx : ‖x‖ ≤ 1 := by simpa [unitBall] using hx
  have H : ∃ y : Space n, ‖y‖ = 1 ∧ ‖x - y‖ = 1 - ‖x‖ := by
    by_cases h : x = 0
    · exact ⟨u, hu, by simp [h, hu]⟩
    · have hp : 0 < ‖x‖ := norm_pos_iff.mpr h
      refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
      · rw [show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul]]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (one_le_inv₀ hp |>.2 hnx))]
        field_simp [hp.ne']
        ring
  obtain ⟨y, hy, hdist⟩ := H
  have hyb : y ∈ unitBall n := by simpa [unitBall, hy]
  have hPy : P y = 0 := hflux _ hy
  have hL := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hP.differentiable one_ne_zero z)
    (fun z hz => (hC z hz).trans (le_max_left C 0)) (convex_closedBall _ _) hyb hx
  change |P x| ≤ _
  rw [hPy, sub_zero, hdist, Real.norm_eq_abs] at hL
  refine hL.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hnx)]


private theorem complexPartial_sub {n : ℕ} (j : Fin n)
    {f g : Space n → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Space n) :
    complexPartial j (fun y => f y - g y) x = complexPartial j f x - complexPartial j g x := by
  unfold complexPartial
  change fderiv ℝ (f - g) x _ - _ * fderiv ℝ (f - g) x _ = _
  rw [((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).fderiv]
  simp
  ring

private theorem complexPartial_mul {n : ℕ} (j : Fin n)
    {f g : Space n → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Space n) :
    complexPartial j (fun y => f y * g y) x =
      f x * complexPartial j g x + complexPartial j f x * g x := by
  unfold complexPartial
  change fderiv ℝ (f * g) x _ - _ * fderiv ℝ (f * g) x _ = _
  rw [((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv]
  simp [smul_eq_mul]
  ring

private theorem mixedDensity_adjugate {n : ℕ} (f g : Space n → ℝ) (x : Space n) :
    mixedDensity f g x =
      ((n - 1).factorial : ℝ) * ((ddcMatrix g x).adjugate * ddcMatrix f x).trace.re := by
  unfold mixedDensity
  apply congrArg (((n - 1).factorial : ℝ) * ·)
  change (∑ j, Complex.reAddGroupHom _) = Complex.reAddGroupHom _
  have H := congrArg Complex.reAddGroupHom (sum_replaceColumn_eq_trace (ddcMatrix f x) (ddcMatrix g x))
  rw [map_sum] at H
  exact H

private theorem adjugate_mulVec_rankOne {m : ℕ} (a b : ℂ)
    (u v : Fin (m + 2) → ℂ) :
    (a • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) + Matrix.vecMulVec (b • u) v).adjugate
      *ᵥ u = a ^ (m + 1) • u := by
  rw [adjugate_scalar_add_rankOne, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  have hv : v ⬝ᵥ (b • u) = b * (v ⬝ᵥ u) := by
    simp [dotProduct, Finset.mul_sum, mul_left_comm]
  rw [hv]
  ext j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, op_smul_eq_mul, pow_succ]
  ring

private noncomputable def stokesField {n : ℕ} (f g : Space n → ℝ) (c : ℝ)
    (j : Fin n) (x : Space n) : ℂ :=
  (∑ k, (ddcMatrix g x).adjugate k j * complexGradient f k x) -
    (c : ℂ) * complexGradient f j x

private theorem contDiff_adjugate_ddc {n : ℕ} {g : Space n → ℝ}
    (hg : ContDiff ℝ 3 g) (k j : Fin n) :
    ContDiff ℝ 1 (fun y => (ddcMatrix g y).adjugate k j) := by
  have h (i l : Fin n) : ContDiff ℝ 1 (fun y => ddcMatrix g y i l) := by
    simp_rw [← complexPartial_gradient (hg.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) i l]
    exact contDiff_complexPartial (contDiff_complexGradient hg l) i
  simp_rw [adjugate_perm_sum]
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prod fun l _ => h (σ l) l)

private theorem stokesField_divergence {n : ℕ} {f g : Space n → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 3 g) (c : ℝ) (x : Space n) :
    (∑ j, complexPartial j (stokesField f g c j) x).re =
      ((ddcMatrix g x).adjugate * ddcMatrix f x).trace.re - c * laplacian f x := by
  let B := ddcMatrix g
  let A := ddcMatrix f x
  let p := complexGradient f
  have hp (j : Fin n) : Differentiable ℝ (p j) :=
    (contDiff_complexGradient (r := 1) hf j).differentiable one_ne_zero
  have hB (i j : Fin n) : Differentiable ℝ (fun y => B y i j) := by
    simp_rw [B, ← complexPartial_gradient (hg.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) i j]
    exact (contDiff_complexPartial (r := 1) (contDiff_complexGradient hg j) i).differentiable one_ne_zero
  have hC (k j : Fin n) : Differentiable ℝ (fun y => (B y).adjugate k j) :=
    (contDiff_adjugate_ddc hg k j).differentiable one_ne_zero
  have hsymm (i j k : Fin n) (y : Space n) :
      complexPartial i (fun z => B z j k) y = complexPartial j (fun z => B z i k) y := by
    simp_rw [B, ← complexPartial_gradient (hg.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))]
    exact complexPartial_comm (contDiff_complexGradient hg k) i j y
  have hW (j : Fin n) : complexPartial j (stokesField f g c j) x =
      (∑ k, ((B x).adjugate k j * A j k +
        complexPartial j (fun y => (B y).adjugate k j) x * p k x)) -
        (c : ℂ) * A j j := by
    let Q : Fin n → Space n → ℂ := fun k y => (B y).adjugate k j * p k y
    have hQ (k : Fin n) : Differentiable ℝ (Q k) := (hC k j).mul (hp k)
    have hs := complexPartial_sub j (f := fun y => ∑ k, Q k y) (g := fun y => (c : ℂ) * p j y)
      (Differentiable.fun_sum fun k _ => hQ k) ((differentiable_const _).mul (hp j)) x
    change complexPartial j (fun y => (∑ k, Q k y) - (c : ℂ) * p j y) x = _
    rw [hs, complexPartial_sum Finset.univ Q (fun k _ => hQ k) j x,
      complexPartial_const_mul j _ (p j) (hp j) x]
    have hprod (k : Fin n) : complexPartial j (Q k) x =
        (B x).adjugate k j * A j k + complexPartial j (fun y => (B y).adjugate k j) x * p k x :=
      (complexPartial_mul j (hC k j) (hp k) x).trans (by
        rw [show complexPartial j (p k) x = A j k from complexPartial_gradient hf j k x])
    rw [show complexPartial j (p j) x = A j j from complexPartial_gradient hf j j x]
    simp_rw [hprod]
  have hzero : (∑ j, ∑ k, complexPartial j (fun y => (B y).adjugate k j) x * p k x) = 0 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _k : Fin n, (0 : ℂ) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_mul, complexPartial_adjugate_sum_eq_zero B hB hsymm, zero_mul]
      _ = _ := by simp
  have htrace : (∑ j, ∑ k, (B x).adjugate k j * A j k) = ((B x).adjugate * A).trace := by
    rw [Finset.sum_comm]
    rfl
  have hsum : (∑ j, complexPartial j (stokesField f g c j) x) =
      ((B x).adjugate * A).trace - (c : ℂ) * A.trace := by
    simp only [hW, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hzero, htrace, add_zero]
    rfl
  rw [hsum]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [trace_ddcMatrix_re]

private noncomputable def reImField {n : ℕ} (W : Fin n → Space n → ℂ)
    (i : Fin n × Fin 2) (x : Space n) : ℝ :=
  if i.2 = 0 then (W i.1 x).re else (W i.1 x).im

private theorem reImField_divergence {n : ℕ} (W : Fin n → Space n → ℂ)
    (hW : ∀ j, Differentiable ℝ (W j)) (x : Space n) :
    (∑ i, fderiv ℝ (reImField W i) x (basisVec i)) =
      (∑ j, complexPartial j (W j) x).re := by
  rw [Fintype.sum_prod_type]
  change _ = Complex.reAddGroupHom (∑ j, complexPartial j (W j) x)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  have h0 : reImField W (j, 0) = fun y => (W j y).re := by
    funext y
    simp [reImField]
  have h1 : reImField W (j, 1) = fun y => (W j y).im := by
    funext y
    simp [reImField]
  rw [h0, h1]
  change _ = (complexPartial j (W j) x).re
  rw [show fderiv ℝ (fun y => (W j y).re) x = _ from
    (Complex.reCLM.hasFDerivAt.comp x (hW j x).hasFDerivAt).fderiv,
    show fderiv ℝ (fun y => (W j y).im) x = _ from
    (Complex.imCLM.hasFDerivAt.comp x (hW j x).hasFDerivAt).fderiv]
  simp [complexPartial, Complex.mul_re] <;> ring

private theorem reImField_flux {n : ℕ} (W : Fin n → Space n → ℂ) (x : Space n) :
    (∑ i, inner ℝ x (basisVec i) * reImField W i x) =
      (∑ j, star (complexCoord x j) * W j x).re := by
  rw [Fintype.sum_prod_type]
  change _ = Complex.reAddGroupHom (∑ j, star (complexCoord x j) * W j x)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  have hi (a : Fin 2) : inner ℝ x (basisVec (j, a)) = x (j, a) :=
    EuclideanSpace.inner_basisFun_real _ x (j, a)
  rw [hi 0, hi 1]
  change _ = (star (complexCoord x j) * W j x).re
  simp [reImField, complexCoord, Complex.mul_re]

private theorem stokesField_normal_eq_zero {m : ℕ} (f g : Space (m + 2) → ℝ) (G : ℝ → ℝ)
    (hg : ∀ y, g y = G (‖y‖ ^ 2))
    (hG : ∀ s > 0, ContDiffAt ℝ 2 G s)
    (x : Space (m + 2)) (hx : ‖x‖ = 1) :
    (∑ j, star (complexCoord x j) * stokesField f g ((4 * deriv G 1) ^ (m + 1)) j x) = 0 := by
  let u := fun j => star (complexCoord x j)
  let c : ℝ := (4 * deriv G 1) ^ (m + 1)
  have he : (ddcMatrix g x).adjugate *ᵥ u = (c : ℂ) • u := by
    rw [ddcMatrix_radial g G hg hG x (by simp [hx]), hx, one_pow]
    push_cast [c]
    exact adjugate_mulVec_rankOne _ _ _ _
  change (∑ j, u j * stokesField f g c j x) = 0
  simp only [stokesField, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (k : Fin (m + 2)) :
      (∑ j, u j * ((ddcMatrix g x).adjugate k j * complexGradient f k x)) =
        ((ddcMatrix g x).adjugate *ᵥ u) k * complexGradient f k x := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hh, he, Pi.smul_apply, smul_eq_mul]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem smooth_radial_mass {n : ℕ} (hn : 0 < n)
    (f g : Space n → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 3 g)
    (G : ℝ → ℝ) (hr : ∀ y, g y = G (‖y‖ ^ 2))
    (hG : ∀ s > 0, ContDiffAt ℝ 2 G s) :
    (∫ x in unitBall n, mixedDensity f g x) =
      (4 * deriv G 1) ^ (n - 1) * ((n - 1).factorial : ℝ) *
        (∫ x in unitBall n, laplacian f x) := by
  rcases n with _ | _ | m
  · omega
  · norm_num only [Nat.zero_add, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [mixedDensity_adjugate, ← trace_ddcMatrix_re, Matrix.adjugate_fin_one, Matrix.one_mul]
    norm_num
  · let c : ℝ := (4 * deriv G 1) ^ (m + 1)
    let W := stokesField f g c
    let v := reImField W
    let T := fun x => ((ddcMatrix g x).adjugate * ddcMatrix f x).trace.re
    have hW (j : Fin (m + 2)) : ContDiff ℝ 1 (W j) :=
      (ContDiff.sum fun k _ => (contDiff_adjugate_ddc hg k j).mul
        (contDiff_complexGradient hf k)).sub (contDiff_const.mul (contDiff_complexGradient hf j))
    have hv (i : Fin (m + 2) × Fin 2) : ContDiff ℝ 1 (v i) := by
      by_cases hi : i.2 = 0
      · have he : v i = Complex.reCLM ∘ W i.1 := by funext x; simp [v, reImField, hi]
        rw [he]
        exact Complex.reCLM.contDiff.comp (hW i.1)
      · have he : v i = Complex.imCLM ∘ W i.1 := by funext x; simp [v, reImField, hi]
        rw [he]
        exact Complex.imCLM.contDiff.comp (hW i.1)
    have hD := integral_divergence_of_zero_flux basisVec v hv (basisVec (0, 0))
      ((EuclideanSpace.basisFun _ ℝ).orthonormal.1 (0, 0)) ?_
    · have hdiv (x : Space (m + 2)) :
          (∑ i, fderiv ℝ (v i) x (basisVec i)) = T x - c * laplacian f x :=
        (reImField_divergence W (fun j => (hW j).differentiable one_ne_zero) x).trans
          (stokesField_divergence hf hg c x)
      simp_rw [hdiv] at hD
      have hf' (i j : Fin (m + 2) × Fin 2) : Continuous (fun x => mixedPartial f x i j) :=
        (contDiff_directional (r := 0) (contDiff_directional (r := 1) hf _) _).continuous
      have hT : Continuous T := by
        simp only [T, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        change Continuous (fun x => Complex.reAddGroupHom
          (∑ j, ∑ k, (ddcMatrix g x).adjugate j k * ddcMatrix f x k j))
        simp_rw [map_sum]
        refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_
        have hA : Continuous (fun x => ddcMatrix f x k j) := by
          rw [show (fun x => ddcMatrix f x k j) = complexPartial k (complexGradient f j) from
            funext fun x => (complexPartial_gradient hf k j x).symm]
          exact (contDiff_complexPartial (r := 0) (contDiff_complexGradient hf j) k).continuous
        exact Complex.continuous_re.comp ((contDiff_adjugate_ddc hg j k).continuous.mul hA)
      have hL : Continuous (laplacian f) := continuous_finsetSum _ fun i _ => hf' i i
      have hTc : IntegrableOn T (unitBall (m + 2)) :=
        hT.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space (m + 2)) 1)
      have hLc : IntegrableOn (fun x => c * laplacian f x) (unitBall (m + 2)) :=
        ((continuous_const (y := c)).mul hL).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Space (m + 2)) 1)
      rw [integral_sub hTc hLc, integral_const_mul, sub_eq_zero] at hD
      simp_rw [mixedDensity_adjugate, integral_const_mul]
      change ((m + 1).factorial : ℝ) * (∫ x in unitBall (m + 2), T x) = _
      rw [hD]
      change ((m + 1).factorial : ℝ) * (c * _) = c * ((m + 1).factorial : ℝ) * _
      ring
    · intro x hx
      rw [reImField_flux, stokesField_normal_eq_zero f g G hr hG x hx]
      rfl

open scoped Convolution

private theorem contDiff_bump {n : ℕ} {k : ℕ∞} : ContDiff ℝ k (@bump n) :=
  expNegInvGlue.contDiff.comp
    (contDiff_const.sub (contDiff_id.norm_sq ℝ))

private theorem bump_nonneg {n : ℕ} (y : Space n) : 0 ≤ bump y :=
  expNegInvGlue.nonneg _

private theorem bump_eq_zero_of_one_le {n : ℕ} (y : Space n) (hy : 1 ≤ ‖y‖) : bump y = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith)

private theorem hasCompactSupport_bump {n : ℕ} : HasCompactSupport (@bump n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) 1)
  intro y hy
  by_contra hn
  exact hy (bump_eq_zero_of_one_le y (le_of_lt (by simpa using hn)))

private theorem integral_bump_pos {n : ℕ} : 0 < ∫ y : Space n, bump y := by
  have hc := (contDiff_bump (n := n) (k := 0)).continuous
  exact integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport hasCompactSupport_bump) bump_nonneg
    (x := 0) (by exact (expNegInvGlue.pos_of_pos (by simp : 0 < 1 - ‖(0 : Space n)‖ ^ 2)).ne')

private theorem continuous_support {n : ℕ} (vertices : Finset (Space n))
    (hv : vertices.Nonempty) : Continuous (support vertices) := by
  have h (x : Space n) : support vertices x = vertices.sup' hv (fun v => inner ℝ x v) :=
    (Finset.sup'_eq_csSup_image vertices hv _).symm
  rw [funext h]
  exact Continuous.finset_sup'_apply hv fun v _ => continuous_id.inner continuous_const

private theorem contDiff_mollify {n : ℕ} {f : Space n → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ∞} :
    ContDiff ℝ k (mollify f ε) := by
  let b : Space n → ℝ := fun y => bump (ε⁻¹ • y)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hb : HasCompactSupport b := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) ε)
    intro y hy
    by_contra h
    have he : ε < ‖y‖ := by simpa using h
    apply hy
    apply bump_eq_zero_of_one_le
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div]
    exact (le_div_iff₀ hε).2 (by simpa using he.le)
  have hs : ContDiff ℝ k b := contDiff_bump.comp (show ContDiff ℝ k (fun y : Space n => ε⁻¹ • y) from
    (ContinuousLinearMap.lsmul ℝ ℝ ε⁻¹ : Space n →L[ℝ] Space n).contDiff)
  have hconv := hb.contDiff_convolution_left (μ := volume) L hs hf.locallyIntegrable
  have hm (x : Space n) :
      mollify f ε x = ((ε ^ Module.finrank ℝ (Space n))⁻¹ * (b ⋆[L, volume] f) x) /
        (∫ y : Space n, bump y) := by
    have H := Measure.integral_comp_smul_of_nonneg
      (volume : Measure (Space n)) (fun y => b y * f (x - y)) ε (hR := hε.le)
    unfold mollify
    congr 1
    simpa [b, convolution, L, smul_smul, hε.ne', smul_eq_mul] using H
  rw [funext hm]
  exact (contDiff_const.mul hconv).div_const _

private theorem mollify_norm_linearIsometry {n : ℕ} (ε : ℝ)
    (e : Space n ≃ₗᵢ[ℝ] Space n) (x : Space n) :
    mollify (fun y : Space n => ‖y‖) ε (e x) = mollify (fun y : Space n => ‖y‖) ε x := by
  unfold mollify
  congr 1
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  simp only [Function.comp_apply, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
  simp [bump]

private theorem mollify_norm_eq_of_norm_eq {n : ℕ} (ε : ℝ) {x y : Space n}
    (h : ‖x‖ = ‖y‖) :
    mollify (fun z : Space n => ‖z‖) ε x = mollify (fun z : Space n => ‖z‖) ε y := by
  let e := Submodule.reflection (Submodule.span ℝ {x - y})ᗮ
  have he : e x = y := Submodule.reflection_sub h
  simpa only [he] using (mollify_norm_linearIsometry ε e x).symm

private noncomputable def normProfile {n : ℕ} (ε : ℝ) (u : Space n) (s : ℝ) : ℝ :=
  mollify (fun z : Space n => ‖z‖) ε (Real.sqrt s • u)

private theorem mollify_norm_profile {n : ℕ} (ε : ℝ) (u : Space n) (hu : ‖u‖ = 1) (x : Space n) :
    mollify (fun z : Space n => ‖z‖) ε x = normProfile ε u (‖x‖ ^ 2) := by
  apply mollify_norm_eq_of_norm_eq
  simp [norm_smul, hu, Real.sqrt_sq (norm_nonneg x), Real.norm_of_nonneg (norm_nonneg x)]

private theorem contDiffAt_normProfile {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u : Space n)
    {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ 2 (normProfile ε u) s := by
  exact (contDiff_mollify (f := fun x : Space n => ‖x‖) continuous_norm hε (k := 2)).contDiffAt.comp _
    ((contDiffAt_id.sqrt (by exact hs.ne')).smul contDiffAt_const)

private theorem integrable_bump_mul {n : ℕ} {f : Space n → ℝ} (hf : Continuous f) :
    Integrable (fun y => bump y * f y) := by
  exact ((contDiff_bump (k := 0)).continuous.mul hf).integrable_of_hasCompactSupport
    (hasCompactSupport_bump.mul_right)

private theorem mollify_norm_close {n : ℕ} (x : Space n) {ε : ℝ} (hε : 0 ≤ ε) :
    |mollify (fun y : Space n => ‖y‖) ε x - ‖x‖| ≤ ε := by
  let d := ∫ y : Space n, bump y
  have hd : 0 < d := integral_bump_pos
  have hb : Integrable (@bump n) :=
    (contDiff_bump (k := 0)).continuous.integrable_of_hasCompactSupport hasCompactSupport_bump
  have hi : Integrable (fun y : Space n => bump y * ‖x - ε • y‖) :=
    integrable_bump_mul (by fun_prop)
  have hc (c : ℝ) : (∫ y : Space n, bump y * c) = d * c := integral_mul_const _ _
  have H (y : Space n) : |‖x - ε • y‖ - ‖x‖| ≤ ε * ‖y‖ := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε] using
      (abs_norm_sub_norm_le (x - ε • y) x)
  have h (y : Space n) :
      bump y * (‖x‖ - ε) ≤ bump y * ‖x - ε • y‖ ∧
        bump y * ‖x - ε • y‖ ≤ bump y * (‖x‖ + ε) := by
    by_cases hy : 1 ≤ ‖y‖
    · simp [bump_eq_zero_of_one_le y hy]
    have hh := (H y).trans (by simpa using mul_le_mul_of_nonneg_left (le_of_not_ge hy) hε)
    rw [abs_le] at hh
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [hh.1]) (bump_nonneg y),
      mul_le_mul_of_nonneg_left (by linarith [hh.2]) (bump_nonneg y)⟩
  have h₁ := integral_mono (hb.mul_const (‖x‖ - ε)) hi fun y => (h y).1
  have h₂ := integral_mono hi (hb.mul_const (‖x‖ + ε)) fun y => (h y).2
  rw [hc] at h₁ h₂
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    exact (div_le_iff₀ hd).2 (by linarith [h₂])
  · have H := (le_div_iff₀ hd).2 (show (‖x‖ - ε) * d ≤
        ∫ y : Space n, bump y * ‖x - ε • y‖ by linarith [h₁])
    change ‖x‖ - mollify (fun y : Space n => ‖y‖) ε x ≤ ε
    change ‖x‖ - ε ≤ mollify (fun y : Space n => ‖y‖) ε x at H
    linarith [H]

private theorem convexOn_mollify_norm_line {n : ℕ} (ε : ℝ) (u : Space n) :
    ConvexOn ℝ Set.univ (fun r : ℝ => mollify (fun y : Space n => ‖y‖) ε (r • u)) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ p q hp hq hpq
  let F : ℝ → Space n → ℝ := fun r y => bump y * ‖r • u - ε • y‖
  let d := ∫ y : Space n, bump y
  have hd : 0 < d := integral_bump_pos
  have hi (r : ℝ) : Integrable (F r) := integrable_bump_mul (by fun_prop)
  have hab (y : Space n) :
      (p * a + q * b) • u - ε • y = p • (a • u - ε • y) + q • (b • u - ε • y) := by
    have H : p • (ε • y) + q • (ε • y) = ε • y := by rw [← add_smul, hpq, one_smul]
    calc
      _ = (p * a) • u + (q * b) • u - (p • (ε • y) + q • (ε • y)) := by rw [H, add_smul]
      _ = _ := by rw [smul_sub, smul_sub, smul_smul p a, smul_smul q b]; abel
  have hh (y : Space n) : F (p * a + q * b) y ≤ p * F a y + q * F b y := by
    have H := norm_add_le (p • (a • u - ε • y)) (q • (b • u - ε • y))
    rw [← hab, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hp, abs_of_nonneg hq] at H
    have H' := mul_le_mul_of_nonneg_left H (bump_nonneg y)
    dsimp [F]
    convert H' using 1 <;> first | ring | rfl
  have H := integral_mono (hi _) (((hi a).const_mul p).add ((hi b).const_mul q)) hh
  change _ ≤ (∫ y, p * F a y + q * F b y) at H
  rw [integral_add ((hi a).const_mul p) ((hi b).const_mul q), integral_const_mul,
    integral_const_mul] at H
  change (∫ y, F (p * a + q * b) y) / d ≤
    p * ((∫ y, F a y) / d) + q * ((∫ y, F b y) / d)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right H hd.le

private theorem tendsto_normProfile_deriv {n : ℕ} (u : Space n) (hu : ‖u‖ = 1) :
    Tendsto (fun ε => 4 * deriv (normProfile ε u) 1) (𝓝[Set.Ioi 0] 0) (𝓝 2) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun ε : ℝ => 8 * ε)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let F : ℝ → ℝ := fun r => mollify (fun z : Space n => ‖z‖) ε (r • u)
    have hF : ContDiff ℝ 1 F :=
      (contDiff_mollify continuous_norm hε (k := 1)).comp (contDiff_id.smul contDiff_const)
    have hd : DifferentiableAt ℝ F 1 := hF.differentiable one_ne_zero 1
    have hs : HasDerivAt Real.sqrt (1 / 2) 1 := by
      simpa using Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0)
    have hd' : HasDerivAt F (deriv F 1) (Real.sqrt 1) := by simpa only [Real.sqrt_one] using hd.hasDerivAt
    have H := hd'.comp 1 hs
    have he : deriv (normProfile ε u) 1 = deriv F 1 * (1 / 2) := by
      exact H.deriv
    have hconv := convexOn_mollify_norm_line ε u
    have hLo := hconv.slope_le_deriv (x := (1 / 2 : ℝ)) (y := 1)
      (Set.mem_univ _) (Set.mem_univ _) (by norm_num) hd
    have hHi := hconv.deriv_le_slope (x := (1 : ℝ)) (y := 3 / 2)
      (Set.mem_univ _) (Set.mem_univ _) (by norm_num) hd
    have hClose (r : ℝ) (hr : 0 ≤ r) : |F r - r| ≤ ε := by
      simpa [F, norm_smul, hu, Real.norm_of_nonneg hr] using
        mollify_norm_close (r • u) hε.le
    have h₁ := abs_le.mp (hClose (1 / 2) (by norm_num))
    have h₂ := abs_le.mp (hClose 1 (by norm_num))
    have h₃ := abs_le.mp (hClose (3 / 2) (by norm_num))
    change slope F (1 / 2) 1 ≤ deriv F 1 at hLo
    change deriv F 1 ≤ slope F 1 (3 / 2) at hHi
    norm_num [slope_def_module, smul_eq_mul] at hLo hHi
    rw [Real.norm_eq_abs, abs_le, he]
    constructor <;> linarith [h₁.2, h₁.1, h₂.2, h₂.1, h₃.2, h₃.1]
  · simpa using tendsto_const_nhds.mul
      (tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))))


private theorem tendsto_regularizedMass_of_laplacian {n : ℕ} (hn : 0 < n)
    (vertices : Finset (Space n)) (hv : vertices.Nonempty) {L : ℝ}
    (hL : Tendsto (fun ε => ∫ x in unitBall n, laplacian (mollify (support vertices) ε) x)
      (𝓝[Set.Ioi 0] 0) (𝓝 L)) :
    Tendsto (regularizedMass vertices) (𝓝[Set.Ioi 0] 0)
      (𝓝 ((2 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) * L)) := by
  have hn' : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let u : Space n := basisVec (Classical.choice hn', 0)
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun _ ℝ).orthonormal.1 _
  refine (((tendsto_normProfile_deriv u hu).pow (n - 1)).mul
    tendsto_const_nhds |>.mul hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (smooth_radial_mass hn _ _ (contDiff_mollify (continuous_support vertices hv) hε (k := 2))
    (contDiff_mollify continuous_norm hε (k := 3)) (normProfile ε u)
    (mollify_norm_profile ε u hu) (fun _ hs => contDiffAt_normProfile hε u hs)).symm


open Set

/- Exposed faces and the reduction to extreme vertices. -/

private theorem support_eq_sup' {n : ℕ} (s : Finset (Space n)) (hs : s.Nonempty)
    (x : Space n) : support s x = s.sup' hs (fun v => inner ℝ x v) :=
  (Finset.sup'_eq_csSup_image s hs _).symm

private theorem inner_le_support {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty)
    {x v : Space n} (hv : v ∈ convexHull ℝ (s : Set (Space n))) :
    inner ℝ x v ≤ support s x := by
  apply convexHull_min _ (convex_halfSpace_le (innerSL ℝ x).toLinearMap.isLinear (support s x)) hv
  intro v hv
  change inner ℝ x v ≤ support s x
  rw [support_eq_sup' s hs]
  exact Finset.le_sup' _ hv

private theorem support_eq_of_hull_eq {n : ℕ} {s t : Finset (Space n)}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (h : convexHull ℝ (s : Set (Space n)) = convexHull ℝ (t : Set (Space n))) :
    support s = support t := by
  funext x
  apply le_antisymm
  · rw [support_eq_sup' s hs]
    exact Finset.sup'_le _ _ fun v hv =>
      inner_le_support ht (h ▸ subset_convexHull ℝ (s : Set (Space n)) hv)
  · rw [support_eq_sup' t ht]
    exact Finset.sup'_le _ _ fun v hv =>
      inner_le_support hs (h.symm ▸ subset_convexHull ℝ (t : Set (Space n)) hv)

private theorem dualCone_eq_of_hull_eq {n : ℕ} {s t : Finset (Space n)}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (h : convexHull ℝ (s : Set (Space n)) = convexHull ℝ (t : Set (Space n))) (a b : Space n) :
    dualCone s a b = dualCone t a b := by
  ext x
  have aux (r : Finset (Space n)) (hr : r.Nonempty) :
      (∀ v ∈ r, inner ℝ x v ≤ inner ℝ x a) ↔ support r x ≤ inner ℝ x a := by
    rw [support_eq_sup' r hr, Finset.sup'_le_iff]
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [aux s hs, aux t ht, support_eq_of_hull_eq hs ht h]

private theorem exposedFace_isExtreme {n : ℕ} {s : Finset (Space n)}
    (hs : s.Nonempty) (x : Space n) :
    IsExtreme ℝ (convexHull ℝ (s : Set (Space n))) (exposedFace s x) := by
  refine ⟨fun _ hu => hu.1, ?_⟩
  intro a ha b hb y hy hyab
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hyab
  refine ⟨ha, le_antisymm (inner_le_support hs ha) ?_⟩
  have H := hy.2
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at H
  by_contra! hlt
  have H₁ := mul_lt_mul_of_pos_left hlt hp
  have H₂ := mul_le_mul_of_nonneg_left (inner_le_support (x := x) hs hb) hq.le
  nlinarith only [H, H₁, H₂, congrArg (fun r : ℝ => r * support s x) hpq]

private theorem edge_mem_extremePoints {n : ℕ} {s : Finset (Space n)}
    (hs : s.Nonempty) {a b : Space n} (hab : IsEdge s a b) :
    a ∈ (convexHull ℝ (s : Set (Space n))).extremePoints ℝ ∧
    b ∈ (convexHull ℝ (s : Set (Space n))).extremePoints ℝ := by
  obtain ⟨hab, x, hx⟩ := hab
  have h := exposedFace_isExtreme hs x
  rw [hx] at h
  have hl (p q : Space n) (hpq : p ≠ q) : p ∈ (segment ℝ p q).extremePoints ℝ := by
    refine mem_extremePoints_iff_forall_segment.mpr ⟨left_mem_segment ℝ _ _, ?_⟩
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ htu
    rw [← image_segment ℝ, Set.mem_image] at htu
    obtain ⟨z, hz, he⟩ := htu
    have hz₀ : z = 0 := AffineMap.lineMap_injective ℝ hpq (he.trans (AffineMap.lineMap_apply_zero _ _).symm)
    subst z
    have h0 : (0 : ℝ) ∈ (Icc (0 : ℝ) 1).extremePoints ℝ := by
      rw [Set.extremePoints_Icc zero_le_one]
      simp
    rcases (mem_extremePoints_iff_forall_segment.mp h0).2 t ht u hu hz with h | h
    · left; simp [h]
    · right; simp [h]
  have hr := hl b a hab.symm
  rw [segment_symm ℝ b a] at hr
  exact ⟨h.extremePoints_subset_extremePoints (hl a b hab),
    h.extremePoints_subset_extremePoints hr⟩

private noncomputable def extremeVertices {n : ℕ} (s : Finset (Space n)) :
    Finset (Space n) := by
  classical
  exact s.filter (fun v => v ∈ (convexHull ℝ (s : Set (Space n))).extremePoints ℝ)

private theorem coe_extremeVertices {n : ℕ} (s : Finset (Space n)) :
    (extremeVertices s : Set (Space n)) = (convexHull ℝ (s : Set (Space n))).extremePoints ℝ := by
  classical
  ext y
  change y ∈ s.filter _ ↔ _
  rw [Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨extremePoints_convexHull_subset h, h⟩⟩

private theorem hull_extremeVertices {n : ℕ} (s : Finset (Space n)) :
    convexHull ℝ (extremeVertices s : Set (Space n)) = convexHull ℝ (s : Set (Space n)) := by
  rw [coe_extremeVertices]
  have h := closure_convexHull_extremePoints
    (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ (s : Set (Space n)))
  have hc : (convexHull ℝ (s : Set (Space n))).extremePoints ℝ |>.Finite :=
    s.finite_toSet.subset extremePoints_convexHull_subset
  rwa [(hc.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at h

private theorem extremeVertices_nonempty {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty) :
    (extremeVertices s).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hh := hull_extremeVertices s
  rw [h, Finset.coe_empty, convexHull_empty] at hh
  obtain ⟨x, hx⟩ := hs
  have hx' := subset_convexHull ℝ (s : Set (Space n)) hx
  rw [← hh] at hx'
  exact hx'

private theorem edgeSum_extremeVertices {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty) :
    edgeSum (extremeVertices s) = edgeSum s := by
  classical
  let t := extremeVertices s
  have ht : t.Nonempty := extremeVertices_nonempty hs
  have h := hull_extremeVertices s
  have hF (x : Space n) : exposedFace t x = exposedFace s x := by
    unfold exposedFace
    rw [h, support_eq_of_hull_eq ht hs h]
  have he : IsEdge t = IsEdge s := by
    funext a b
    unfold IsEdge
    simp_rw [hF]
  have hp : (t ×ˢ t).filter (fun p => IsEdge s p.1 p.2) =
      (s ×ˢ s).filter (fun p => IsEdge s p.1 p.2) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨⟨Finset.mem_filter.mp ha |>.1, Finset.mem_filter.mp hb |>.1⟩, hab⟩
    · rintro ⟨_, hab⟩
      have H := edge_mem_extremePoints hs hab
      refine ⟨⟨?_, ?_⟩, hab⟩
      · change a ∈ (extremeVertices s : Set (Space n))
        rw [coe_extremeVertices]
        exact H.1
      · change b ∈ (extremeVertices s : Set (Space n))
        rw [coe_extremeVertices]
        exact H.2
  change _ = edgeSum s
  unfold edgeSum
  change (∑ p ∈ (t ×ˢ t).filter (fun p => IsEdge t p.1 p.2), _) / 2 = _
  rw [he, hp]
  have hd (a b : Space n) : dualCone t a b = dualCone s a b :=
    dualCone_eq_of_hull_eq ht hs h a b
  apply congrArg (fun q : ℝ => q / 2)
  apply Finset.sum_congr rfl
  intro p _
  rw [show dualCone (extremeVertices s) p.1 p.2 = dualCone s p.1 p.2 from hd p.1 p.2]

private theorem exposedFace_eq_convexHull_filter {n : ℕ} (s : Finset (Space n))
    (hs : s.Nonempty) (x : Space n) :
    exposedFace s x = convexHull ℝ ((s : Set (Space n)) ∩ {v | inner ℝ x v = support s x}) := by
  classical
  let t := s.filter fun v => inner ℝ x v = support s x
  have ht : (t : Set (Space n)) =
      (s : Set (Space n)) ∩ {v | inner ℝ x v = support s x} := Finset.coe_filter _ _
  rw [← ht]
  apply subset_antisymm
  · intro y hy
    obtain ⟨hy, hxy⟩ := hy
    obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.mp hy
    simp only [inner_sum, real_inner_smul_right] at hxy
    have hz : ∑ v ∈ s, w v * (support s x - inner ℝ x v) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, hxy, sub_self]
    have hwzero (v : Space n) (hv : v ∈ s) (hvt : v ∉ t) : w v = 0 := by
      have H := (Finset.sum_eq_zero_iff_of_nonneg (s := s)
        (fun v hv => mul_nonneg (hw v hv)
          (sub_nonneg.mpr (inner_le_support hs (subset_convexHull ℝ (s : Set (Space n)) hv))))).mp hz v hv
      have hne : support s x - inner ℝ x v ≠ 0 := by
        rintro h
        exact hvt (Finset.mem_filter.mpr ⟨hv, (sub_eq_zero.mp h).symm⟩)
      exact (mul_eq_zero.mp H).resolve_right hne
    refine Finset.mem_convexHull'.mpr ⟨w, fun v hv => hw v (Finset.mem_filter.mp hv).1, ?_, ?_⟩
    · rw [← hw₁]
      exact Finset.sum_subset (Finset.filter_subset _ _) hwzero
    · exact Finset.sum_subset (Finset.filter_subset _ _) fun v hv hvt => by simp [hwzero v hv hvt]
  · intro y hy
    obtain ⟨w, _, hw₁, rfl⟩ := Finset.mem_convexHull'.mp hy
    constructor
    · apply convexHull_mono (s := (t : Set (Space n))) _ hy
      exact Finset.filter_subset _ _
    · simp_rw [inner_sum, real_inner_smul_right]
      rw [show (∑ v ∈ t, w v * inner ℝ x v) = ∑ v ∈ t, w v * support s x from
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2],
        ← Finset.sum_mul, hw₁, one_mul]

private theorem isEdge_of_strict_dual {n : ℕ} {s : Finset (Space n)}
    {a b x : Space n} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hx : inner ℝ x a = inner ℝ x b)
    (h : ∀ c ∈ s, c ≠ a → c ≠ b → inner ℝ x c < inner ℝ x a) :
    IsEdge s a b := by
  have hs : s.Nonempty := ⟨a, ha⟩
  have hh : support s x = inner ℝ x a := by
    rw [support_eq_sup' s hs]
    refine le_antisymm (Finset.sup'_le _ _ fun c hc => ?_) (Finset.le_sup' _ ha)
    by_cases H : c = a
    · simp [H]
    by_cases H' : c = b
    · simp [H', hx]
    · exact (h c hc H H').le
  refine ⟨hab, x, ?_⟩
  rw [exposedFace_eq_convexHull_filter s hs, hh, ← convexHull_pair]
  congr 1
  ext c
  simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_setOf_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, he⟩
    by_contra! H
    exact (h c hc H.1 H.2).ne he
  · rintro (rfl | rfl)
    · exact ⟨ha, rfl⟩
    · exact ⟨hb, hx.symm⟩

private theorem not_collinear_extreme {n : ℕ} {s : Finset (Space n)} {a b c : Space n}
    (ha : a ∈ extremeVertices s) (hb : b ∈ extremeVertices s) (hc : c ∈ extremeVertices s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set (Space n)) := by
  have member (x : Space n) (hx : x ∈ extremeVertices s) :
      x ∈ (convexHull ℝ (s : Set (Space n))).extremePoints ℝ := by
    rw [← coe_extremeVertices]
    exact hx
  have A := mem_extremePoints_iff_forall_segment.mp (member a ha)
  have B := mem_extremePoints_iff_forall_segment.mp (member b hb)
  have C := mem_extremePoints_iff_forall_segment.mp (member c hc)
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact (B.2 a A.1 c C.1 h.mem_segment).elim hab hbc.symm
  · exact (C.2 b B.1 a A.1 h.mem_segment).elim hbc hac
  · exact (A.2 c C.1 b B.1 h.mem_segment).elim hac.symm hab.symm

/- The Laplacian of the smooth maximum. -/

private noncomputable def softExp {n : ℕ} (ε : ℝ) (a x : Space n) : ℝ :=
  Real.exp (inner ℝ a x / ε)

private noncomputable def softZ {n : ℕ} (s : Finset (Space n)) (ε : ℝ) (x : Space n) : ℝ :=
  ∑ a ∈ s, softExp ε a x

private noncomputable def softWeight {n : ℕ} (s : Finset (Space n)) (ε : ℝ) (a x : Space n) : ℝ :=
  softExp ε a x / softZ s ε x

private noncomputable def softMax {n : ℕ} (s : Finset (Space n)) (ε : ℝ) (x : Space n) : ℝ :=
  ε * Real.log (softZ s ε x)

private theorem softZ_pos {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty)
    (ε : ℝ) (x : Space n) : 0 < softZ s ε x := by
  exact Finset.sum_pos (fun a _ => Real.exp_pos _) hs

private theorem contDiff_softMax {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty)
    (ε : ℝ) {k : ℕ∞ω} : ContDiff ℝ k (softMax s ε) := by
  have hz : ContDiff ℝ k (softZ s ε) :=
    ContDiff.sum fun a _ => (((innerSL ℝ a).contDiff).div_const ε).exp
  exact contDiff_const.mul (hz.log fun x => (softZ_pos hs ε x).ne')

private theorem hasDerivAt_softExp_line {n : ℕ} (ε : ℝ) (a x u : Space n) :
    HasDerivAt (fun t : ℝ => softExp ε a (x + t • u))
      (softExp ε a x * (inner ℝ a u / ε)) 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) (inner ℝ a x)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ a u))).div_const ε
  simpa [softExp, inner_add_right, real_inner_smul_right] using h.exp

private theorem hasDerivAt_softSum_line {n : ℕ} (s : Finset (Space n))
    (ε : ℝ) (c : Space n → ℝ) (x u : Space n) :
    HasDerivAt (fun t : ℝ => ∑ a ∈ s, c a * softExp ε a (x + t • u))
      ((∑ a ∈ s, (c a * inner ℝ a u) * softExp ε a x) / ε) 0 := by
  have H := HasDerivAt.fun_sum (u := s) (fun a _ =>
    (hasDerivAt_softExp_line ε a x u).const_mul (c a))
  have he : (∑ a ∈ s, (c a * inner ℝ a u) * softExp ε a x) / ε =
      ∑ a ∈ s, c a * (softExp ε a x * (inner ℝ a u / ε)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [he]
  exact H

private theorem hasDerivAt_softZ_line {n : ℕ} (s : Finset (Space n))
    (ε : ℝ) (x u : Space n) :
    HasDerivAt (fun t : ℝ => softZ s ε (x + t • u))
      ((∑ a ∈ s, inner ℝ a u * softExp ε a x) / ε) 0 := by
  simpa only [softZ, one_mul] using hasDerivAt_softSum_line s ε (fun _ => 1) x u

private theorem fderiv_along_line {n : ℕ} {f : Space n → ℝ} {x : Space n}
    (h : DifferentiableAt ℝ f x) (u : Space n) :
    HasDerivAt (fun t : ℝ => f (x + t • u)) (fderiv ℝ f x u) 0 := by
  have hx : x + (0 : ℝ) • u = x := by simp
  have hf : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • u) := by rw [hx]; exact h.hasFDerivAt
  have hu : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const u |>.const_add x
  exact hf.comp_hasDerivAt 0 hu

private theorem fderiv_softMax {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) (x u : Space n) :
    fderiv ℝ (softMax s ε) x u = (∑ a ∈ s, inner ℝ a u * softExp ε a x) / softZ s ε x := by
  have H := fderiv_along_line ((contDiff_softMax (k := 1) hs ε).differentiable one_ne_zero x) u
  have hp : softZ s ε (x + (0 : ℝ) • u) ≠ 0 := (softZ_pos hs ε _).ne'
  have H' := ((hasDerivAt_softZ_line s ε x u).log hp).const_mul ε
  rw [H.unique H']
  simp only [zero_smul, add_zero]
  field_simp

private theorem second_softMax {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) (x u : Space n) :
    fderiv ℝ (fun y => fderiv ℝ (softMax s ε) y u) x u =
      ((∑ a ∈ s, softWeight s ε a x * (inner ℝ a u) ^ 2) -
        (∑ a ∈ s, softWeight s ε a x * inner ℝ a u) ^ 2) / ε := by
  let c := fun a => inner ℝ a u
  let V := fun y => ∑ a ∈ s, c a * softExp ε a y
  let Z := softZ s ε
  have hV : ContDiff ℝ 1 V :=
    ContDiff.sum fun a _ => contDiff_const.mul (((innerSL ℝ a).contDiff.div_const ε).exp)
  have hZ : ContDiff ℝ 1 Z :=
    ContDiff.sum fun a _ => ((innerSL ℝ a).contDiff.div_const ε).exp
  have hQ : DifferentiableAt ℝ (fun y => V y / Z y) x := by
    have hZi := (hZ.differentiable one_ne_zero x).inv
      (show Z x ≠ 0 from (softZ_pos hs ε x).ne')
    simp only [div_eq_mul_inv]
    change DifferentiableAt ℝ (V * Z⁻¹) x
    exact (hV.differentiable one_ne_zero x).mul hZi
  rw [show (fun y => fderiv ℝ (softMax s ε) y u) = (fun y => V y / Z y) from
    funext fun y => fderiv_softMax hs hε y u]
  change fderiv ℝ (fun y => V y / Z y) x u = _
  have H := fderiv_along_line hQ u
  have H' := (hasDerivAt_softSum_line s ε c x u).div (hasDerivAt_softZ_line s ε x u)
    (softZ_pos hs ε (x + (0 : ℝ) • u)).ne'
  rw [H.unique H']
  simp only [zero_smul, add_zero]
  have h₁ (a : Space n) : softWeight s ε a x * (inner ℝ a u) ^ 2 =
      (c a * inner ℝ a u * softExp ε a x) / Z x := by unfold softWeight c Z; ring
  have h₂ (a : Space n) : softWeight s ε a x * inner ℝ a u =
      (c a * softExp ε a x) / Z x := by unfold softWeight c Z; ring
  simp_rw [h₁, h₂, ← Finset.sum_div]
  change (((∑ a ∈ s, c a * inner ℝ a u * softExp ε a x) / ε) * Z x -
    V x * (V x / ε)) / (Z x) ^ 2 = _
  field_simp [(softZ_pos hs ε x).ne']
  rfl

private theorem sum_softWeight {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty)
    (ε : ℝ) (x : Space n) : ∑ a ∈ s, softWeight s ε a x = 1 := by
  simp only [softWeight, ← Finset.sum_div]
  change softZ s ε x / softZ s ε x = 1
  exact div_self (softZ_pos hs ε x).ne'

private theorem variance_eq_sum_pairs {ι : Type*} (s : Finset ι)
    (p c : ι → ℝ) (hp : ∑ a ∈ s, p a = 1) :
    (∑ a ∈ s, p a * c a ^ 2) - (∑ a ∈ s, p a * c a) ^ 2 =
      (∑ a ∈ s, ∑ b ∈ s, p a * p b * (c a - c b) ^ 2) / 2 := by
  have h (a b : ι) : p a * p b * (c a - c b) ^ 2 =
      (p a * c a ^ 2) * p b + p a * (p b * c b ^ 2) -
        2 * ((p a * c a) * (p b * c b)) := by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hp]
  ring

private theorem laplacian_softMax {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty)
    {ε : ℝ} (hε : ε ≠ 0) (x : Space n) :
    laplacian (softMax s ε) x =
      (∑ a ∈ s, ∑ b ∈ s, softWeight s ε a x * softWeight s ε b x * dist a b ^ 2) / (2 * ε) := by
  simp only [laplacian, mixedPartial]
  simp_rw [second_softMax hs hε, variance_eq_sum_pairs _ _ _ (sum_softWeight hs ε x)]
  simp_rw [div_div, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_sub_left, EuclideanSpace.inner_basisFun_real]


/- Comparison of Laplacian masses by radial derivatives. -/

private theorem integral_divergence_nonneg_aux {n : ℕ} {ι : Type*} [Fintype ι]
    (e : ι → Space n) (v : ι → Space n → ℝ)
    (hv : ∀ i, ContDiff ℝ 1 (v i))
    (C : ℝ) (hC : 0 ≤ C)
    (hflux : ∀ x ∈ unitBall n,
      -(C * (1 - ‖x‖ ^ 2)) ≤ ∑ i, inner ℝ x (e i) * v i x) :
    0 ≤ ∫ x in unitBall n, ∑ i, fderiv ℝ (v i) x (e i) := by
  classical
  let Kball := unitBall n
  let μ : Measure (Space n) := volume.restrict Kball
  let D : Space n → ℝ := fun x => ∑ i, fderiv ℝ (v i) x (e i)
  let P : Space n → ℝ := fun x => ∑ i, inner ℝ x (e i) * v i x
  let a : ℕ → ℝ := fun k => (k : ℝ) + 1
  let t := fun (k : ℕ) (x : Space n) => a k * (1 - ‖x‖ ^ 2)
  let cut := fun k x => Real.smoothTransition (t k x)
  let G := fun k (x : Space n) =>
    cut k x * D x - 2 * a k * deriv Real.smoothTransition (t k x) * P x
  have hmeas : MeasurableSet Kball := Metric.isClosed_closedBall.measurableSet
  have hcomp : IsCompact Kball := isCompact_closedBall _ _
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have hcut (k : ℕ) : ContDiff ℝ 1 (cut k) := by
    apply Real.smoothTransition.contDiff.comp
    exact contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  have hD : Continuous D := continuous_finsetSum _ fun i _ =>
    ((hv i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hP : Continuous P := continuous_finsetSum _ fun i _ =>
    (continuous_id.inner continuous_const).mul (hv i).continuous
  have hct (k : ℕ) : Continuous (t k) := by dsimp [t]; fun_prop
  have hG (k : ℕ) : Continuous (G k) :=
    ((hcut k).continuous.mul hD).sub
      ((continuous_const.mul
        (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
          (hct k))).mul hP)
  have hcut_zero (k : ℕ) (x : Space n) (hx : x ∉ Kball) : cut k x = 0 := by
    have hxn : 1 < ‖x‖ := lt_of_not_ge (by simpa [Kball, unitBall] using hx)
    exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (ha k).le (by nlinarith))
  have hGsupp (k : ℕ) : Function.support (G k) ⊆ Kball := by
    intro x hx
    by_contra hx'
    have hxn : 1 < ‖x‖ := lt_of_not_ge (by simpa [Kball, unitBall] using hx')
    have ht : t k x < 0 := mul_neg_of_pos_of_neg (ha k) (by nlinarith)
    exact hx (by simp [G, hcut_zero k x hx', smoothTransition_deriv_zero_of_lt_zero ht])
  have hGzero (k : ℕ) : ∫ x, G k x ∂μ = 0 := by
    let W := fun i x => cut k x * v i x
    have hWdiff (i : ι) : ContDiff ℝ 1 (W i) := (hcut k).mul (hv i)
    have hWsupp (i : ι) : HasCompactSupport (W i) := by
      apply HasCompactSupport.of_support_subset_isCompact hcomp
      intro x hx
      by_contra hx'
      exact hx (by simp [W, hcut_zero k x hx'])
    have hWderiv (i : ι) (x : Space n) :
        fderiv ℝ (W i) x (e i) =
          cut k x * fderiv ℝ (v i) x (e i) -
            (2 * a k * deriv Real.smoothTransition (t k x)) *
              (inner ℝ x (e i) * v i x) := by
      have ht' : HasFDerivAt (t k) ((-2 * a k) • innerSL ℝ x) x := by
        have hF : t k = fun y => a k - a k * ‖y‖ ^ 2 := by
          funext y
          dsimp [t]
          ring
        rw [hF]
        have h := (hasFDerivAt_const (a k) x).sub
          ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (a k))
        have hlin :
            (0 : Space n →L[ℝ] ℝ) - a k • ((2 : ℕ) • innerSL ℝ x) =
              (-2 * a k) • innerSL ℝ x := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
          ext y
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
          ring
        rw [← hlin]
        exact h
      have hc' := ((Real.smoothTransition.contDiff (n := 1)).differentiable
        one_ne_zero (t k x)).hasDerivAt.comp_hasFDerivAt x ht'
      have hWd := (hc'.mul ((hv i).differentiable one_ne_zero x).hasFDerivAt).fderiv
      change fderiv ℝ (W i) x = _ at hWd
      rw [hWd]
      simp [cut, smul_eq_mul]
      ring
    have hWsum (x : Space n) : G k x = ∑ i, fderiv ℝ (W i) x (e i) := by
      simp only [hWderiv, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    change (∫ x in Kball, G k x) = 0
    rw [← integral_indicator hmeas, Set.indicator_eq_self.mpr (hGsupp k)]
    simp_rw [hWsum]
    rw [integral_finsetSum]
    · simp [integral_directionalDerivative_zero _ (hWdiff _) (hWsupp _) (e _)]
    · intro i _
      refine ((hWdiff i).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport ?_
      exact ((hWsupp i).fderiv ℝ).comp_left (g := fun L : Space n →L[ℝ] ℝ => L (e i)) (by simp)
  obtain ⟨K, hK, hKbound⟩ := smoothTransition_deriv_bound
  have haa : ∀ᵐ x ∂μ, x ∈ Kball := ae_restrict_mem hmeas
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hD.continuousOn
  let Q (k : ℕ) (x : Space n) := max (G k x) (cut k x * D x)
  have hQ (k : ℕ) : Continuous (Q k) := (hG k).max ((hcut k).continuous.mul hD)
  have hI (k : ℕ) : 0 ≤ ∫ x, Q k x ∂μ := by
    rw [← hGzero k]
    exact integral_mono ((hG k).continuousOn.integrableOn_compact hcomp)
      ((hQ k).continuousOn.integrableOn_compact hcomp) fun x => le_max_left _ _
  have hbound (k : ℕ) : ∀ᵐ x ∂μ, ‖Q k x‖ ≤ M + 2 * K * C := by
    filter_upwards [haa] with x hx
    have hxnorm : ‖x‖ ≤ 1 := by simpa [Kball, unitBall] using hx
    have hfirst : |cut k x * D x| ≤ M := by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hM x hx)
    have hn : 0 ≤ deriv Real.smoothTransition (t k x) := Real.smoothTransition.monotone.deriv_nonneg
    have hsecond : -(2 * a k * deriv Real.smoothTransition (t k x) * P x) ≤ 2 * K * C := by
      by_cases ht : 1 < t k x
      · simp [smoothTransition_deriv_zero_of_one_lt ht, mul_nonneg, hK, hC]
      · have ht' : t k x ≤ 1 := le_of_not_gt ht
        have hT : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        calc
          -(2 * a k * deriv Real.smoothTransition (t k x) * P x)
              = 2 * a k * deriv Real.smoothTransition (t k x) * (-P x) := by ring
          _ ≤ 2 * a k * K * (C * (1 - ‖x‖ ^ 2)) := by
            have h₁ := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (hKbound (t k x)))
              (show 0 ≤ 2 * a k by positivity)
            have h₂ : -P x ≤ C * (1 - ‖x‖ ^ 2) := by
              have HH := hflux x hx
              change -(C * (1 - ‖x‖ ^ 2)) ≤ P x at HH
              linarith only [HH]
            exact (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by positivity) hn)).trans
              (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hC hT))
          _ = (2 * K * C) * t k x := by dsimp [t]; ring
          _ ≤ 2 * K * C := mul_le_of_le_one_right (by positivity) ht'
    have hk : 0 ≤ 2 * K * C := by positivity
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h := (abs_le.mp hfirst).1
      exact (show -(M + 2 * K * C) ≤ -M by linarith only [hk]).trans (h.trans (le_max_right _ _))
    · apply max_le
      · change cut k x * D x - 2 * a k * deriv Real.smoothTransition (t k x) * P x ≤ _
        linarith only [(abs_le.mp hfirst).2, hsecond]
      · linarith only [(abs_le.mp hfirst).2, hk]
  have hae' : ∀ᵐ x ∂μ, x ∉ Metric.sphere (0 : Space n) 1 := by
    apply ae_mono Measure.restrict_le_self
    exact ae_iff.mpr (by simpa only [not_not, Set.setOf_mem_eq] using
      (Measure.addHaar_sphere_of_ne_zero volume (0 : Space n) one_ne_zero))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => Q k x) atTop (𝓝 (D x)) := by
    filter_upwards [haa, hae'] with x hx hxs
    have hxnorm : ‖x‖ < 1 := lt_of_le_of_ne
      (by simpa [Kball, unitBall] using hx) (by simpa using hxs)
    have hxpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have htlim : Tendsto (fun k => t k x) atTop atTop :=
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const hxpos
    have heq : (fun k => Q k x) =ᶠ[atTop] fun _ => D x :=
      (htlim.eventually (eventually_gt_atTop 1)).mono fun k hk => by
        simp [Q, G, cut, Real.smoothTransition.one_of_one_le hk.le,
          smoothTransition_deriv_zero_of_one_lt hk]
    exact tendsto_const_nhds.congr' heq.symm
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hcomp.measure_lt_top.ne
  have hL := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => M + 2 * K * C)
    (fun k => (hQ k).aestronglyMeasurable) (integrable_const _) hbound hlim
  exact ge_of_tendsto' hL hI

private theorem integral_divergence_of_nonneg_flux {n : ℕ} {ι : Type*} [Fintype ι]
    (e : ι → Space n) (v : ι → Space n → ℝ)
    (hv : ∀ i, ContDiff ℝ 1 (v i))
    (u : Space n) (hu : ‖u‖ = 1)
    (hflux : ∀ x : Space n, ‖x‖ = 1 → 0 ≤ ∑ i, inner ℝ x (e i) * v i x) :
    0 ≤ ∫ x in unitBall n, ∑ i, fderiv ℝ (v i) x (e i) := by
  let P : Space n → ℝ := fun x => ∑ i, inner ℝ x (e i) * v i x
  have hP : ContDiff ℝ 1 P := ContDiff.sum fun i _ =>
    (contDiff_id.inner ℝ contDiff_const).mul (hv i)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn
    (hP.continuous_fderiv one_ne_zero).continuousOn
  refine integral_divergence_nonneg_aux e v hv (max C 0) (le_max_right _ _) ?_
  intro x hx
  have hnx : ‖x‖ ≤ 1 := by simpa [unitBall] using hx
  have H : ∃ y : Space n, ‖y‖ = 1 ∧ ‖x - y‖ = 1 - ‖x‖ := by
    by_cases h : x = 0
    · exact ⟨u, hu, by simp [h, hu]⟩
    · have hp : 0 < ‖x‖ := norm_pos_iff.mpr h
      refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
      · rw [show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul]]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (one_le_inv₀ hp |>.2 hnx))]
        field_simp [hp.ne']
        ring
  obtain ⟨y, hy, hdist⟩ := H
  have hyb : y ∈ unitBall n := by simpa [unitBall, hy]
  have hPy : 0 ≤ P y := hflux _ hy
  have hL := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hP.differentiable one_ne_zero z)
    (fun z hz => (hC z hz).trans (le_max_left C 0)) (convex_closedBall _ _) hyb hx
  rw [hdist, Real.norm_eq_abs] at hL
  have H : 1 - ‖x‖ ≤ 1 - ‖x‖ ^ 2 := by
    nlinarith only [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hnx)]
  have H' := mul_le_mul_of_nonneg_left H (le_max_right C 0)
  have hlow := (abs_le.mp hL).1
  change -(max C 0 * (1 - ‖x‖ ^ 2)) ≤ P x
  linarith only [hPy, H', hlow]


private theorem convexOn_support {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty) :
    ConvexOn ℝ univ (support s) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq _ => ?_⟩
  rw [support_eq_sup' s hs]
  apply Finset.sup'_le
  intro v hv
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (inner_le_support hs (subset_convexHull ℝ _ hv)) hp)
    (mul_le_mul_of_nonneg_left (inner_le_support hs (subset_convexHull ℝ _ hv)) hq)

private theorem support_smul_nonneg {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (x : Space n) : support s (r • x) = r * support s x := by
  rw [support_eq_sup' s hs, support_eq_sup' s hs]
  obtain ⟨v, hv, hV⟩ := Finset.exists_mem_eq_sup' hs (fun v => inner ℝ x v)
  apply le_antisymm
  · apply Finset.sup'_le
    intro w hw
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ hw) hr
  · rw [hV, ← real_inner_smul_left]
    exact Finset.le_sup' _ hv

private theorem support_lipschitz_bound {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x y : Space n, |support s x - support s y| ≤ R * ‖x - y‖ := by
  let R := s.sup' hs (fun a => ‖a‖)
  have hR (a : Space n) (ha : a ∈ s) : ‖a‖ ≤ R := Finset.le_sup' _ ha
  obtain ⟨c, hc⟩ := hs
  have hR₀ : 0 ≤ R := (norm_nonneg c).trans (hR c hc)
  have aux (u v : Space n) : support s u - support s v ≤ R * ‖u - v‖ := by
    rw [sub_le_iff_le_add, support_eq_sup' s ⟨c, hc⟩]
    apply Finset.sup'_le
    intro a ha
    have ih := (le_abs_self (inner ℝ (u - v) a)).trans (abs_real_inner_le_norm (u - v) a) |>.trans
      (mul_le_mul_of_nonneg_left (hR a ha) (norm_nonneg _))
    rw [inner_sub_left] at ih
    have hv : inner ℝ v a ≤ support s v := inner_le_support ⟨c, hc⟩ (subset_convexHull ℝ _ ha)
    rw [mul_comm] at ih
    linarith only [ih, hv]
  exact ⟨R, hR₀, fun x y =>
    abs_sub_le_iff.mpr ⟨aux x y, by simpa only [norm_sub_rev y x] using aux y x⟩⟩


private theorem mollify_close_of_bound {n : ℕ} {f : Space n → ℝ} (hf : Continuous f)
    {R : ℝ} (hR : 0 ≤ R) (hL : ∀ x y, |f x - f y| ≤ R * ‖x - y‖)
    (x : Space n) {ε : ℝ} (hε : 0 ≤ ε) :
    |mollify f ε x - f x| ≤ R * ε := by
  let d := ∫ y : Space n, bump y
  have hd : 0 < d := integral_bump_pos
  have hb : Integrable (@bump n) :=
    (contDiff_bump (k := 0)).continuous.integrable_of_hasCompactSupport hasCompactSupport_bump
  have hi : Integrable (fun y : Space n => bump y * f (x - ε • y)) :=
    integrable_bump_mul (hf.comp (by fun_prop))
  have hc (c : ℝ) : (∫ y : Space n, bump y * c) = d * c := integral_mul_const _ _
  have h (y : Space n) :
      bump y * (f x - R * ε) ≤ bump y * f (x - ε • y) ∧
        bump y * f (x - ε • y) ≤ bump y * (f x + R * ε) := by
    by_cases hy : 1 ≤ ‖y‖
    · simp [bump_eq_zero_of_one_le y hy]
    have he : ‖x - ε • y - x‖ = ε * ‖y‖ := by
      simp [show x - ε • y - x = -(ε • y) from by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hε]
    have hh : |f (x - ε • y) - f x| ≤ R * ε := (hL (x - ε • y) x).trans (by
      rw [he, ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hR hε) (le_of_not_ge hy))
    rw [abs_le] at hh
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hh.1]) (bump_nonneg y),
      mul_le_mul_of_nonneg_left (by linarith only [hh.2]) (bump_nonneg y)⟩
  have h₁ := integral_mono (hb.mul_const (f x - R * ε)) hi fun y => (h y).1
  have h₂ := integral_mono hi (hb.mul_const (f x + R * ε)) fun y => (h y).2
  rw [hc] at h₁ h₂
  rw [abs_le]
  have ha := (le_div_iff₀ hd).2 (show (f x - R * ε) * d ≤ (∫ y : Space n, bump y * f (x - ε • y)) by linarith only [h₁])
  have hb' := (div_le_iff₀ hd).2 (show (∫ y : Space n, bump y * f (x - ε • y)) ≤
    (f x + R * ε) * d by linarith only [h₂])
  change f x - R * ε ≤ mollify f ε x at ha
  change mollify f ε x ≤ f x + R * ε at hb'
  exact ⟨by linarith only [ha], by linarith only [hb']⟩

private theorem convexOn_mollify_line {n : ℕ} {f : Space n → ℝ} (hf : Continuous f)
    (hconv : ConvexOn ℝ univ f) (ε : ℝ) (u : Space n) :
    ConvexOn ℝ univ (fun r : ℝ => mollify f ε (r • u)) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ p q hp hq hpq
  let F : ℝ → Space n → ℝ := fun r y => bump y * f (r • u - ε • y)
  let d := ∫ y : Space n, bump y
  have hd : 0 < d := integral_bump_pos
  have hi (r : ℝ) : Integrable (F r) := integrable_bump_mul (hf.comp (by fun_prop))
  have hab (y : Space n) :
      (p * a + q * b) • u - ε • y = p • (a • u - ε • y) + q • (b • u - ε • y) := by
    have H : p • (ε • y) + q • (ε • y) = ε • y := by rw [← add_smul, hpq, one_smul]
    calc
      _ = (p * a) • u + (q * b) • u - (p • (ε • y) + q • (ε • y)) := by rw [H, add_smul]
      _ = _ := by rw [smul_sub, smul_sub, smul_smul p a, smul_smul q b]; abel
  have hh (y : Space n) : F (p * a + q * b) y ≤ p * F a y + q * F b y := by
    have H := hconv.2 (mem_univ (a • u - ε • y)) (mem_univ (b • u - ε • y)) hp hq hpq
    rw [← hab] at H
    have H' := mul_le_mul_of_nonneg_left H (bump_nonneg y)
    dsimp [F]
    convert H' using 1 <;> first | ring | rfl
  have H := integral_mono (hi _) (((hi a).const_mul p).add ((hi b).const_mul q)) hh
  change _ ≤ (∫ y, p * F a y + q * F b y) at H
  rw [integral_add ((hi a).const_mul p) ((hi b).const_mul q), integral_const_mul,
    integral_const_mul] at H
  change (∫ y, F (p * a + q * b) y) / d ≤
    p * ((∫ y, F a y) / d) + q * ((∫ y, F b y) / d)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right H hd.le

private theorem radial_deriv_mollify_close {n : ℕ} {s : Finset (Space n)}
    (hs : s.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hL : ∀ x y, |support s x - support s y| ≤ R * ‖x - y‖)
    {ε : ℝ} (hε : 0 < ε) (u : Space n) :
    |fderiv ℝ (mollify (support s) ε) u u - support s u| ≤ 4 * R * ε := by
  let F : ℝ → ℝ := fun r => mollify (support s) ε (r • u)
  have hF : ContDiff ℝ 1 F :=
    (contDiff_mollify (continuous_support s hs) hε (k := 1)).comp (contDiff_id.smul contDiff_const)
  have hd : DifferentiableAt ℝ F 1 := hF.differentiable one_ne_zero 1
  have hconv := convexOn_mollify_line (continuous_support s hs) (convexOn_support hs) ε u
  have hLo := hconv.slope_le_deriv (x := (1 / 2 : ℝ)) (y := 1)
    (Set.mem_univ _) (Set.mem_univ _) (by norm_num) hd
  have hHi := hconv.deriv_le_slope (x := (1 : ℝ)) (y := 3 / 2)
    (Set.mem_univ _) (Set.mem_univ _) (by norm_num) hd
  have hClose (r : ℝ) (hr : 0 ≤ r) : |F r - r * support s u| ≤ R * ε := by
    simpa [F, support_smul_nonneg hs hr] using
      mollify_close_of_bound (continuous_support s hs) hR hL (r • u) hε.le
  have h₁ := abs_le.mp (hClose (1 / 2) (by norm_num))
  have h₂ := abs_le.mp (hClose 1 (by norm_num))
  have h₃ := abs_le.mp (hClose (3 / 2) (by norm_num))
  change slope F (1 / 2) 1 ≤ deriv F 1 at hLo
  change deriv F 1 ≤ slope F 1 (3 / 2) at hHi
  norm_num [slope_def_module, smul_eq_mul] at hLo hHi
  have hD : HasDerivAt (fun r : ℝ => r • u) u 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const u
  have hMu := (contDiff_mollify (continuous_support s hs) hε (k := 1)).differentiable one_ne_zero u
  have hD' : HasFDerivAt (mollify (support s) ε) (fderiv ℝ (mollify (support s) ε) u) ((1 : ℝ) • u) := by
    rw [one_smul]
    exact hMu.hasFDerivAt
  rw [← (hD'.comp_hasDerivAt 1 hD).deriv, abs_le]
  change _ ≤ deriv F 1 - _ ∧ deriv F 1 - _ ≤ _
  exact ⟨by linarith [h₁.2, h₂.1], by linarith [h₂.1, h₃.2]⟩

private theorem radial_deriv_softMax_close {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (u : Space n) :
    |fderiv ℝ (softMax s ε) u u - support s u| ≤ (s.card : ℝ) * ε := by
  let H := support s u
  have hF := fderiv_softMax hs hε.ne' u u
  have hF' : fderiv ℝ (softMax s ε) u u =
      ∑ a ∈ s, softWeight s ε a u * inner ℝ u a := by
    rw [hF, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    rw [real_inner_comm, softWeight]
    ring
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' hs (fun a => inner ℝ u a)
  rw [← support_eq_sup' s hs] at he
  have hZ : Real.exp (H / ε) ≤ softZ s ε u := by
    change Real.exp (support s u / ε) ≤ _
    rw [he, real_inner_comm]
    exact Finset.single_le_sum (fun b _ => (Real.exp_pos (inner ℝ b u / ε)).le) ha
  have hT (b : Space n) (hb : b ∈ s) :
      0 ≤ softWeight s ε b u * (H - inner ℝ u b) ∧
      softWeight s ε b u * (H - inner ℝ u b) ≤ ε := by
    have hgap : 0 ≤ H - inner ℝ u b := sub_nonneg.mpr
      (inner_le_support hs (subset_convexHull ℝ _ hb))
    have hP : 0 ≤ softWeight s ε b u :=
      div_nonneg (Real.exp_pos _).le (softZ_pos hs ε u).le
    refine ⟨mul_nonneg hP hgap, ?_⟩
    have H₁ : softWeight s ε b u ≤ (Real.exp ((H - inner ℝ u b) / ε))⁻¹ := by
      rw [softWeight, softExp, sub_div, Real.exp_sub, inv_div, real_inner_comm]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ
    have H₂ : (H - inner ℝ u b) / ε ≤ Real.exp ((H - inner ℝ u b) / ε) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have H₃ : (Real.exp ((H - inner ℝ u b) / ε))⁻¹ * (H - inner ℝ u b) ≤ ε := by
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp H₂
    exact (mul_le_mul_of_nonneg_right H₁ hgap).trans H₃
  have hsum : (∑ b ∈ s, softWeight s ε b u * (H - inner ℝ u b)) =
      H - fderiv ℝ (softMax s ε) u u := by
    rw [hF']
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softWeight hs, one_mul]
  have h₁ := Finset.sum_nonneg fun b hb => (hT b hb).1
  have h₂ := Finset.sum_le_sum fun b hb => (hT b hb).2
  rw [hsum] at h₁ h₂
  change |_ - H| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp h₁)), neg_sub]
  simpa [nsmul_eq_mul] using h₂

private theorem integral_laplacian_le_of_radial {n : ℕ} (hn : 0 < n)
    {f g : Space n → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (δ : ℝ)
    (h : ∀ x : Space n, ‖x‖ = 1 → fderiv ℝ f x x ≤ fderiv ℝ g x x + δ) :
    (∫ x in unitBall n, laplacian f x) ≤
      (∫ x in unitBall n, laplacian g x) +
        δ * (Fintype.card (Fin n × Fin 2) : ℝ) * (volume (unitBall n)).toReal := by
  let ι := Fin n × Fin 2
  let e : OrthonormalBasis ι ℝ (Space n) := EuclideanSpace.basisFun _ _
  let v (i : ι) (x : Space n) := fderiv ℝ g x (e i) - fderiv ℝ f x (e i) + δ * inner ℝ (e i) x
  have hf' (i : ι) := contDiff_directional (r := 1) hf (e i)
  have hg' (i : ι) := contDiff_directional (r := 1) hg (e i)
  have hv (i : ι) : ContDiff ℝ 1 (v i) :=
    ((hg' i).sub (hf' i)).add (contDiff_const.mul (innerSL ℝ (e i)).contDiff)
  let u := e (⟨0, hn⟩, 0)
  have hD := integral_divergence_of_nonneg_flux (fun i => e i) v hv u (e.orthonormal.1 _) ?_
  · have hv' (x : Space n) (i : ι) :
        fderiv ℝ (v i) x (e i) = mixedPartial g x i i - mixedPartial f x i i + δ := by
      have hG := ((hg' i).differentiable one_ne_zero x).hasFDerivAt
      have hF := ((hf' i).differentiable one_ne_zero x).hasFDerivAt
      have hA := ((innerSL ℝ (e i)).hasFDerivAt (x := x)).const_mul δ
      rw [show fderiv ℝ (v i) x = _ from ((hG.sub hF).add hA).fderiv]
      simp [mixedPartial, e, e.orthonormal.1]
    simp_rw [hv', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hD
    change 0 ≤ ∫ x in unitBall n, (laplacian g x - laplacian f x) +
      (Fintype.card ι : ℝ) * δ at hD
    have hI (k : Space n → ℝ) (hk : ContDiff ℝ 2 k) : IntegrableOn (laplacian k) (unitBall n) := by
      have HC : Continuous (laplacian k) := continuous_finsetSum _ fun i _ =>
        (contDiff_directional (r := 0) (contDiff_directional (r := 1) hk (e i)) (e i)).continuous
      exact HC.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hConst : IntegrableOn (fun _ : Space n => (Fintype.card ι : ℝ) * δ) (unitBall n) :=
      continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hSub : IntegrableOn (fun x => laplacian g x - laplacian f x) (unitBall n) :=
      (hI g hg).sub (hI f hf)
    rw [integral_add hSub hConst, integral_sub (hI g hg) (hI f hf),
      setIntegral_const, smul_eq_mul, Measure.real] at hD
    simp only [ι] at hD
    linarith [hD]
  · intro x hx
    have hV (L : Space n →L[ℝ] ℝ) :
        ∑ i : ι, inner ℝ x (e i) * L (e i) = L x := by
      conv_rhs => rw [← e.sum_repr' x]
      simp_rw [map_sum, map_smul, smul_eq_mul, real_inner_comm x]
    have hB : (∑ i : ι, inner ℝ x (e i) * inner ℝ (e i) x) = 1 := by
      have H := hV (innerSL ℝ x)
      simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, hx, one_pow] at H
      simpa only [real_inner_comm (e _) x] using H
    have he (i : ι) : inner ℝ x (e i) * v i x =
        inner ℝ x (e i) * fderiv ℝ g x (e i) - inner ℝ x (e i) * fderiv ℝ f x (e i) +
          δ * (inner ℝ x (e i) * inner ℝ (e i) x) := by dsimp [v]; ring
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hV, hB, mul_one]
    linarith only [h x hx]



/- Orthogonal coordinates normal to the tie hyperplane. -/

private noncomputable abbrev hyperplane {n : ℕ} (u : Space n) : Submodule ℝ (Space n) :=
  (ℝ ∙ u)ᗮ

private noncomputable def orthogonalLine {n : ℕ} (u : Space n) (hu : ‖u‖ = 1) :
    ℝ ≃ₗᵢ[ℝ] (hyperplane u)ᗮ := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  let e : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u) :=
    { toLinearEquiv := LinearEquiv.toSpanNonzeroSingleton ℝ (Space n) u hn
      norm_map' := by intro t; change ‖t • u‖ = ‖t‖; rw [norm_smul, hu, mul_one] }
  exact e.trans (LinearIsometryEquiv.ofEq (ℝ ∙ u) (hyperplane u)ᗮ ((ℝ ∙ u).orthogonal_orthogonal.symm))

private theorem coe_orthogonalLine {n : ℕ} (u : Space n) (hu : ‖u‖ = 1) (t : ℝ) :
    (orthogonalLine u hu t : Space n) = t • u := rfl

private noncomputable def lineCoordinates {n : ℕ} (u : Space n) (hu : ‖u‖ = 1) :
    hyperplane u × ℝ ≃ᵐ Space n :=
  ((MeasurableEquiv.refl _).prodCongr (orthogonalLine u hu).toMeasurableEquiv).trans
    ((MeasurableEquiv.toLp 2 _).trans (hyperplane u).orthogonalDecomposition.symm.toMeasurableEquiv)

private theorem lineCoordinates_apply {n : ℕ} (u : Space n) (hu : ‖u‖ = 1)
    (z : hyperplane u × ℝ) : lineCoordinates u hu z = (z.1 : Space n) + z.2 • u := by
  rw [lineCoordinates, MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply]
  change (hyperplane u).orthogonalDecomposition.symm
    (WithLp.toLp 2 (z.1, orthogonalLine u hu z.2)) = _
  rw [Submodule.orthogonalDecomposition_symm_apply]
  exact congrArg (fun y => (z.1 : Space n) + y) (coe_orthogonalLine u hu z.2)

private theorem measurePreserving_lineCoordinates {n : ℕ} (u : Space n) (hu : ‖u‖ = 1) :
    MeasurePreserving (lineCoordinates u hu) volume volume := by
  apply MeasurePreserving.trans
  · exact (MeasurePreserving.id volume).prod (orthogonalLine u hu).measurePreserving
  apply MeasurePreserving.trans
  · exact WithLp.volume_preserving_toLp _ _
  exact (hyperplane u).orthogonalDecomposition.symm.measurePreserving

private theorem integral_hyperplane_line_scaled {n : ℕ} (u : Space n) (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 < ε) {f : Space n → ℝ} (hf : Integrable f)
    (hf' : Integrable (fun z : hyperplane u × ℝ => f ((z.1 : Space n) + (ε * z.2) • u))) :
    (∫ x, f x / ε) = ∫ z : hyperplane u × ℝ, f ((z.1 : Space n) + (ε * z.2) • u) := by
  let e := lineCoordinates u hu
  have he : MeasurePreserving e volume volume := measurePreserving_lineCoordinates u hu
  let g : hyperplane u × ℝ → ℝ := f ∘ e
  let m : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ ε hε.ne').toMeasurableEquiv
  let h : hyperplane u × ℝ ≃ᵐ hyperplane u × ℝ := (MeasurableEquiv.refl _).prodCongr m
  have hg : Integrable g := he.integrable_comp_of_integrable hf
  have hEq (z : hyperplane u × ℝ) :
      (g ∘ h) z = f ((z.1 : Space n) + (ε * z.2) • u) := by
    change f (lineCoordinates u hu (z.1, ε * z.2)) = _
    rw [lineCoordinates_apply]
  have hh : Integrable (g ∘ h) := (funext hEq).symm ▸ hf'
  rw [integral_div, ← he.integral_comp' f]
  simp_rw [← hEq]
  change (∫ z, g z) / ε = ∫ z, (g ∘ h) z
  change (∫ z, g z ∂(volume.prod volume)) / ε = ∫ z, (g ∘ h) z ∂(volume.prod volume)
  rw [integral_prod g hg, integral_prod _ hh, ← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  change (∫ t : ℝ, g (z, t)) / ε = ∫ t : ℝ, g (z, ε * t)
  rw [Measure.integral_comp_mul_left (fun t => g (z, t)) ε, abs_of_pos (inv_pos.mpr hε),
    smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem norm_le_norm_along {n : ℕ} (u : Space n) (z : hyperplane u) (t : ℝ) :
    ‖z‖ ≤ ‖(z : Space n) + t • u‖ := by
  have hz : inner ℝ (z : Space n) u = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self u) z.property
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (z : Space n) (t • u)
    (by rw [real_inner_smul_right, hz, mul_zero])
  change ‖(z : Space n)‖ ≤ _
  nlinarith [norm_nonneg ((z : Space n) + t • u), norm_nonneg (z : Space n),
    sq_nonneg ‖t • u‖]


private noncomputable def logisticDensity (d t : ℝ) : ℝ :=
  Real.exp (d * t) / (1 + Real.exp (d * t)) ^ 2

private theorem logisticDensity_le (d t : ℝ) (hd : 0 < d)
    {D : ℝ} (h₁ : 1 ≤ D) (h₂ : Real.exp (d * t) ≤ D) :
    Real.exp (d * t) / D ^ 2 ≤ Real.exp (-d * |t|) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, neg_mul, Real.exp_neg]
    have hp : 0 < Real.exp (d * t) := Real.exp_pos _
    apply (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le h₁))).mpr
    rw [inv_mul_eq_div, le_div_iff₀ hp]
    simpa only [pow_two] using pow_le_pow_left₀ hp.le h₂ 2
  · rw [abs_of_neg ht, mul_neg, neg_mul, neg_neg]
    apply (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le h₁))).mpr
    conv_lhs => rw [← mul_one (Real.exp _)]
    gcongr
    exact one_le_pow₀ h₁

private theorem integrable_exp_neg_abs {d : ℝ} (hd : 0 < d) :
    Integrable (fun t : ℝ => Real.exp (-d * |t|)) := by
  have h₁ : IntegrableOn (fun t : ℝ => Real.exp (-d * |t|)) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic hd 0).congr_fun _ measurableSet_Iic
    intro t ht
    simp [abs_of_nonpos (mem_Iic.mp ht)]
  have h₂ : IntegrableOn (fun t : ℝ => Real.exp (-d * |t|)) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).congr_fun _ measurableSet_Ioi
    intro t ht
    simp [abs_of_pos (mem_Ioi.mp ht)]
  simpa [Iic_union_Ioi] using h₁.union h₂

private theorem integral_logisticDensity {d : ℝ} (hd : 0 < d) :
    (∫ t, logisticDensity d t) = 1 / d := by
  have hne (t : ℝ) : 1 + Real.exp (d * t) ≠ 0 := by positivity
  have hE : Continuous (fun t : ℝ => Real.exp (d * t)) := by fun_prop
  have hc : Continuous (logisticDensity d) :=
    hE.div ((continuous_const.add hE).pow 2)
      (fun t => pow_ne_zero _ (hne t))
  have hi : Integrable (logisticDensity d) := by
    apply (integrable_exp_neg_abs hd).mono' hc.aestronglyMeasurable
    filter_upwards with t
    have hp : 0 < Real.exp (d * t) := Real.exp_pos _
    have hpos : 0 ≤ logisticDensity d t := by unfold logisticDensity; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact logisticDensity_le d t hd (le_add_of_nonneg_right hp.le) (le_add_of_nonneg_left zero_le_one)
  let F : ℝ → ℝ := fun t => (1 + Real.exp (d * t))⁻¹
  have hD (t : ℝ) : HasDerivAt F (-d * logisticDensity d t) t := by
    have H := ((hasDerivAt_id t).const_mul d).exp.const_add 1
    have H' := H.inv (hne t)
    have he : -d * logisticDensity d t =
        -(Real.exp (d * t) * (d * 1)) / (1 + Real.exp (d * t)) ^ 2 := by
      unfold logisticDensity
      ring
    rw [he]
    exact H' 
  have hbot : Tendsto F atBot (𝓝 1) := by
    have h := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hd).2 tendsto_id)
    simpa [F] using (tendsto_const_nhds.add h).inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
  have htop : Tendsto F atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hd).2 tendsto_id)
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 h)
  have h := integral_of_hasDerivAt_of_tendsto hD (hi.const_mul (-d)) hbot htop
  rw [integral_const_mul] at h
  apply (eq_div_iff hd.ne').mpr
  linarith only [h]


private theorem tendsto_exp_div_of_neg {r : ℝ} (hr : r < 0) (q : ℝ) :
    Tendsto (fun ε : ℝ => Real.exp (r / ε + q)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => r * ε⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
    (tendsto_const_mul_atBot_of_neg hr).2 tendsto_inv_nhdsGT_zero
  simpa only [div_eq_mul_inv, Function.comp_def] using Real.tendsto_exp_atBot.comp
    (tendsto_atBot_add_const_right _ q h)

private theorem tendsto_exp_div_of_pos {r : ℝ} (hr : 0 < r) (q : ℝ) :
    Tendsto (fun ε : ℝ => Real.exp (r / ε + q)) (𝓝[>] (0 : ℝ)) atTop := by
  have h : Tendsto (fun ε : ℝ => r * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_const_mul_atTop_of_pos hr).2 tendsto_inv_nhdsGT_zero
  simpa only [div_eq_mul_inv, Function.comp_def] using Real.tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_right _ q h)

private theorem finiteLogits_tendsto {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (r q : ι → ℝ) (hRa : r a = 0) (hRb : r b = 0) (hQa : q a = 0)
    (hn : ∀ c ∈ s, c ≠ a → c ≠ b → r c ≠ 0) :
    Tendsto (fun ε : ℝ => Real.exp (q b) / (∑ c ∈ s, Real.exp (r c / ε + q c)) ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (if ∀ c ∈ s, r c ≤ 0 then Real.exp (q b) / (1 + Real.exp (q b)) ^ 2 else 0)) := by
  classical
  split_ifs with H
  · have he (ε : ℝ) :
        (∑ c ∈ s, Real.exp (r c / ε + q c)) =
          (∑ c ∈ (s.erase a).erase b, Real.exp (r c / ε + q c)) + Real.exp (q b) + 1 := by
      rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        hRa, hRb, hQa]
      simp
    simp_rw [he]
    have H₁ : Tendsto (fun ε : ℝ => ∑ c ∈ (s.erase a).erase b, Real.exp (r c / ε + q c))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      suffices H' : Tendsto (fun ε : ℝ => ∑ c ∈ (s.erase a).erase b, Real.exp (r c / ε + q c))
          (𝓝[>] (0 : ℝ)) (𝓝 (∑ _c ∈ (s.erase a).erase b, (0 : ℝ))) by simpa using H'
      apply tendsto_finsetSum
      intro c hc
      have hb' := Finset.mem_erase.mp hc
      have ha' := Finset.mem_erase.mp hb'.2
      exact tendsto_exp_div_of_neg ((H c ha'.2).lt_of_ne (hn c ha'.2 ha'.1 hb'.1)) _
    have HH := (tendsto_const_nhds (x := Real.exp (q b))).div (((H₁.add_const (Real.exp (q b))).add_const 1).pow 2)
      (show (0 + Real.exp (q b) + 1) ^ 2 ≠ 0 by positivity)
    simpa only [Pi.div_def, zero_add, add_comm (Real.exp (q b)) 1] using HH
  · push_neg at H
    obtain ⟨c, hc, hp⟩ := H
    have H₁ : Tendsto (fun ε : ℝ => ∑ i ∈ s, Real.exp (r i / ε + q i))
        (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_atTop_mono (fun ε => Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) hc)
        (tendsto_exp_div_of_pos hp _)
    have H₂ := tendsto_inv_atTop_zero.comp H₁
    simpa only [Function.comp_def, zero_pow (by decide : 2 ≠ 0), mul_zero, div_eq_mul_inv, inv_pow] using
      (H₂.pow 2).const_mul (Real.exp (q b))

private noncomputable def edgeNormal {n : ℕ} (a b : Space n) : Space n :=
  (dist a b)⁻¹ • (b - a)

private theorem norm_edgeNormal {n : ℕ} {a b : Space n} (hab : a ≠ b) :
    ‖edgeNormal a b‖ = 1 := by
  rw [edgeNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (dist_pos.mpr hab)),
    ← dist_eq_norm, dist_comm b a, inv_mul_cancel₀ (dist_ne_zero.mpr hab)]

private theorem span_edgeNormal {n : ℕ} {a b : Space n} (hab : a ≠ b) :
    ℝ ∙ edgeNormal a b = ℝ ∙ (b - a) := by
  unfold edgeNormal
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (dist_ne_zero.mpr hab))) _

private theorem edgeNormal_inner {n : ℕ} {a b : Space n} (hab : a ≠ b) :
    inner ℝ (b - a) (edgeNormal a b) = dist a b := by
  rw [edgeNormal, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ← dist_eq_norm, dist_comm b a]
  field_simp

private theorem edgePlane_tie {n : ℕ} {a b : Space n} (hab : a ≠ b)
    (z : hyperplane (edgeNormal a b)) : inner ℝ (z : Space n) a = inner ℝ (z : Space n) b := by
  have hz := z.property
  change (z : Space n) ∈ (ℝ ∙ edgeNormal a b)ᗮ at hz
  rw [span_edgeNormal hab, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right] at hz
  exact (sub_eq_zero.mp hz).symm

private theorem dualCone_subset_edgePlane {n : ℕ} {s : Finset (Space n)} {a b : Space n}
    (hab : a ≠ b) : dualCone s a b ⊆ (hyperplane (edgeNormal a b) : Set (Space n)) := by
  intro z hz
  change z ∈ (ℝ ∙ edgeNormal a b)ᗮ
  rw [span_edgeNormal hab, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hz.1, sub_self]

private theorem finrank_edgePlane {n : ℕ} {a b : Space n} (hab : a ≠ b) :
    Module.finrank ℝ (hyperplane (edgeNormal a b)) = 2 * n - 1 := by
  have hv : edgeNormal a b ≠ 0 := by
    intro H
    simpa [H] using norm_edgeNormal hab
  have H := (ℝ ∙ edgeNormal a b).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv] at H
  have he : Module.finrank ℝ (Space n) = 2 * n := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  rw [he] at H
  change Module.finrank ℝ (ℝ ∙ edgeNormal a b)ᗮ = _
  omega

private theorem volume_edgePlane_eq_Hausdorff {n : ℕ} {s : Finset (Space n)}
    {a b : Space n} (hab : a ≠ b) :
    volume (Subtype.val ⁻¹' (dualCone s a b ∩ unitBall n) :
      Set (hyperplane (edgeNormal a b))) =
      Measure.euclideanHausdorffMeasure (2 * n - 1) (dualCone s a b ∩ unitBall n) := by
  have he : Subtype.val '' (Subtype.val ⁻¹' (dualCone s a b ∩ unitBall n) :
      Set (hyperplane (edgeNormal a b))) = dualCone s a b ∩ unitBall n := by
    apply image_preimage_eq_of_subset
    rintro x ⟨hx, _⟩
    exact ⟨⟨x, dualCone_subset_edgePlane hab hx⟩, rfl⟩
  conv_rhs => rw [← he, isometry_subtype_coe.euclideanHausdorffMeasure_image, ← finrank_edgePlane hab,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

private theorem ae_ne_tie_plane {n : ℕ} {s : Finset (Space n)} {a b c : Space n}
    (ha : a ∈ extremeVertices s) (hb : b ∈ extremeVertices s) (hc : c ∈ extremeVertices s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ᵐ z : hyperplane (edgeNormal a b) ∂volume,
      inner ℝ (z : Space n) c ≠ inner ℝ (z : Space n) a := by
  let K := hyperplane (edgeNormal a b)
  let L : K →ₗ[ℝ] ℝ := (innerSL ℝ (c - a)).toLinearMap.comp K.subtype
  have hn : L.ker ≠ ⊤ := by
    intro h
    have hca : c - a ∈ Kᗮ := by
      apply (Submodule.mem_orthogonal' K _).mpr
      intro z hz
      have H : (⟨z, hz⟩ : K) ∈ L.ker := h ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp H
    change c - a ∈ (ℝ ∙ edgeNormal a b)ᗮᗮ at hca
    rw [Submodule.orthogonal_orthogonal, span_edgeNormal hab, Submodule.mem_span_singleton] at hca
    obtain ⟨t, ht⟩ := hca
    apply not_collinear_extreme ha hb hc hab hac hbc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b - a, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨t, by rw [ht]; simp⟩
  apply ae_iff.mpr
  change volume {z : K | ¬ inner ℝ (z : Space n) c ≠ inner ℝ (z : Space n) a} = 0
  have he : {z : K | ¬ inner ℝ (z : Space n) c ≠ inner ℝ (z : Space n) a} = (L.ker : Set K) := by
    ext z
    simp [L, inner_sub_left, real_inner_comm c (z : Space n), real_inner_comm a (z : Space n), sub_eq_zero]
  rw [he]
  exact Measure.addHaar_submodule (volume : Measure K) L.ker hn

private theorem isClosed_dualCone {n : ℕ} (s : Finset (Space n)) (a b : Space n) :
    IsClosed (dualCone s a b) := by
  have E (v : Space n) : Continuous (fun x : Space n => inner ℝ x v) :=
    continuous_id.inner continuous_const
  have h : dualCone s a b = {x | inner ℝ x a = inner ℝ x b} ∩
      ⋂ v ∈ (s : Set (Space n)), {x | inner ℝ x v ≤ inner ℝ x a} := by
    ext; simp [dualCone]
  rw [h]
  exact (isClosed_eq (E a) (E b)).inter (isClosed_biInter fun v _ => isClosed_le (E v) (E a))

private theorem softWeight_centered {n : ℕ} {s : Finset (Space n)}
    (hs : s.Nonempty) (ε : ℝ) (a c x : Space n) :
    softWeight s ε c x =
      Real.exp (inner ℝ (c - a) x / ε) / (∑ v ∈ s, Real.exp (inner ℝ (v - a) x / ε)) := by
  have he (v : Space n) : Real.exp (inner ℝ (v - a) x / ε) =
      softExp ε v x / softExp ε a x := by rw [inner_sub_left, sub_div, Real.exp_sub]; rfl
  simp_rw [he, ← Finset.sum_div]
  unfold softWeight softZ
  have ha : softExp ε a x ≠ 0 := Real.exp_ne_zero _
  have hz : ∑ v ∈ s, softExp ε v x ≠ 0 := (softZ_pos hs ε x).ne'
  field_simp

private theorem softWeight_pair_along {n : ℕ} {s : Finset (Space n)}
    (hs : s.Nonempty) {a b : Space n} (hab : a ≠ b) {ε : ℝ} (hε : ε ≠ 0)
    (z : hyperplane (edgeNormal a b)) (t : ℝ) :
    let x := (z : Space n) + (ε * t) • edgeNormal a b
    softWeight s ε a x * softWeight s ε b x =
      Real.exp (dist a b * t) /
        (∑ c ∈ s, Real.exp (inner ℝ (c - a) (z : Space n) / ε +
          t * inner ℝ (c - a) (edgeNormal a b))) ^ 2 := by
  dsimp only
  have hlog (c : Space n) :
      inner ℝ (c - a) ((z : Space n) + (ε * t) • edgeNormal a b) / ε =
        inner ℝ (c - a) (z : Space n) / ε + t * inner ℝ (c - a) (edgeNormal a b) := by
    rw [inner_add_right, real_inner_smul_right]
    field_simp
  simp_rw [softWeight_centered hs ε a, hlog]
  have hz : inner ℝ (b - a) (z : Space n) = 0 := by
    rw [real_inner_comm, inner_sub_right, edgePlane_tie hab z, sub_self]
  rw [hz, edgeNormal_inner hab]
  simp only [sub_self, inner_zero_left, zero_div, mul_zero, add_zero, zero_add, Real.exp_zero]
  rw [mul_comm t (dist a b)]
  ring

private theorem softWeight_pair_bound {n : ℕ} {s : Finset (Space n)}
    {a b : Space n} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {ε : ℝ} (hε : ε ≠ 0)
    (z : hyperplane (edgeNormal a b)) (t : ℝ) :
    let x := (z : Space n) + (ε * t) • edgeNormal a b
    softWeight s ε a x * softWeight s ε b x ≤ Real.exp (-dist a b * |t|) := by
  dsimp only
  rw [softWeight_pair_along ⟨a, ha⟩ hab hε]
  apply logisticDensity_le _ _ (dist_pos.mpr hab)
  · have H := Finset.single_le_sum
      (f := fun c => Real.exp (inner ℝ (c - a) (z : Space n) / ε +
                         t * inner ℝ (c - a) (edgeNormal a b)))
      (fun i _ => (Real.exp_pos _).le) ha
    simpa using H
  · have hz : inner ℝ (b - a) (z : Space n) = 0 := by
      rw [real_inner_comm, inner_sub_right, edgePlane_tie hab z, sub_self]
    have H := Finset.single_le_sum
      (f := fun c => Real.exp (inner ℝ (c - a) (z : Space n) / ε +
                         t * inner ℝ (c - a) (edgeNormal a b)))
      (fun i _ => (Real.exp_pos _).le) hb
    simpa [hz, edgeNormal_inner hab, mul_comm t (dist a b)] using H

private theorem softWeight_pair_tendsto_along {n : ℕ} {s : Finset (Space n)}
    {a b : Space n} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (z : hyperplane (edgeNormal a b)) (t : ℝ)
    (hz : ∀ c ∈ s, c ≠ a → c ≠ b → inner ℝ (z : Space n) c ≠ inner ℝ (z : Space n) a) :
    Tendsto (fun ε : ℝ =>
      let x := (z : Space n) + (ε * t) • edgeNormal a b
      softWeight s ε a x * softWeight s ε b x)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((dualCone s a b).indicator (fun _ => logisticDensity (dist a b) t) (z : Space n))) := by
  classical
  let r (c : Space n) := inner ℝ (c - a) (z : Space n)
  let q (c : Space n) := t * inner ℝ (c - a) (edgeNormal a b)
  have hRa : r a = 0 := by simp [r]
  have hRb : r b = 0 := by
    change inner ℝ (b - a) (z : Space n) = 0
    rw [real_inner_comm, inner_sub_right, edgePlane_tie hab z, sub_self]
  have hQa : q a = 0 := by simp [q]
  have hQb : q b = dist a b * t := by
    change t * inner ℝ (b - a) (edgeNormal a b) = _
    rw [edgeNormal_inner hab, mul_comm]
  have hn (c : Space n) (hc : c ∈ s) (hca : c ≠ a) (hcb : c ≠ b) : r c ≠ 0 := by
    change inner ℝ (c - a) (z : Space n) ≠ 0
    rw [real_inner_comm, inner_sub_right, sub_ne_zero]
    exact hz c hc hca hcb
  have H := finiteLogits_tendsto s ha hb hab r q hRa hRb hQa hn
  have hcone : (∀ c ∈ s, r c ≤ 0) ↔ (z : Space n) ∈ dualCone s a b := by
    change _ ↔ _ ∧ _
    constructor
    · intro H
      refine ⟨edgePlane_tie hab z, fun c hc => ?_⟩
      have hh := H c hc
      simpa only [r, inner_sub_left, sub_nonpos, real_inner_comm _ (z : Space n)] using hh
    · rintro ⟨_, H⟩ c hc
      simpa only [r, inner_sub_left, sub_nonpos, real_inner_comm _ (z : Space n)] using H c hc
  have he : (if ∀ c ∈ s, r c ≤ 0 then Real.exp (q b) / (1 + Real.exp (q b)) ^ 2 else 0) =
      (dualCone s a b).indicator (fun _ => logisticDensity (dist a b) t) (z : Space n) := by
    by_cases hc : ∀ c ∈ s, r c ≤ 0
    · rw [if_pos hc, Set.indicator_of_mem (hcone.mp hc), hQb, logisticDensity]
    · rw [if_neg hc, Set.indicator_of_notMem (mt hcone.mpr hc)]
  rw [he] at H
  simp_rw [hQb] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (softWeight_pair_along ⟨a, ha⟩ hab hε.ne' z t).symm

private theorem continuous_softWeight {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty)
    (ε : ℝ) (a : Space n) : Continuous (softWeight s ε a) := by
  have hE (v : Space n) : Continuous (softExp ε v) :=
    Real.continuous_exp.comp (((innerSL ℝ v).continuous).div_const ε)
  have hZ : Continuous (softZ s ε) := continuous_finsetSum _ fun v _ => hE v
  exact (hE a).div hZ fun x => (softZ_pos hs ε x).ne'

private theorem ae_generic_edgePlane {n : ℕ} {s : Finset (Space n)}
    {a b : Space n} (ha : a ∈ extremeVertices s) (hb : b ∈ extremeVertices s)
    (hab : a ≠ b) :
    ∀ᵐ z : hyperplane (edgeNormal a b) ∂volume,
      ∀ c ∈ extremeVertices s, c ≠ a → c ≠ b →
        inner ℝ (z : Space n) c ≠ inner ℝ (z : Space n) a := by
  classical
  let t := ((extremeVertices s).erase a).erase b
  have h : ∀ c : t, ∀ᵐ z : hyperplane (edgeNormal a b) ∂volume,
      inner ℝ (z : Space n) (c : Space n) ≠ inner ℝ (z : Space n) a := by
    intro c
    have h₁ := Finset.mem_erase.mp c.property
    have h₂ := Finset.mem_erase.mp h₁.2
    exact ae_ne_tie_plane ha hb h₂.2 hab h₂.1.symm h₁.1.symm
  filter_upwards [ae_all_iff.mpr h] with z hz c hc hca hcb
  exact hz ⟨c, Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, hc⟩⟩⟩

private theorem edgePlane_volume_zero_of_not_isEdge {n : ℕ} {s : Finset (Space n)}
    {a b : Space n} (ha : a ∈ extremeVertices s) (hb : b ∈ extremeVertices s)
    (hab : a ≠ b) (he : ¬ IsEdge (extremeVertices s) a b) :
    volume (Subtype.val ⁻¹' (dualCone (extremeVertices s) a b ∩ unitBall n) :
      Set (hyperplane (edgeNormal a b))) = 0 := by
  let C : Set (hyperplane (edgeNormal a b)) :=
    Subtype.val ⁻¹' (dualCone (extremeVertices s) a b ∩ unitBall n)
  suffices h : ∀ᵐ z ∂(volume : Measure (hyperplane (edgeNormal a b))), z ∉ C by
    simpa only [not_not, Set.setOf_mem_eq] using ae_iff.mp h
  filter_upwards [ae_generic_edgePlane ha hb hab] with z hz
  rintro ⟨h, _⟩
  exact he (isEdge_of_strict_dual ha hb hab h.1 fun c hc hca hcb =>
    (h.2 c hc).lt_of_ne (hz c hc hca hcb))

private theorem tendsto_softWeight_pair_mass {n : ℕ} {s : Finset (Space n)}
    {a b : Space n} (ha : a ∈ extremeVertices s) (hb : b ∈ extremeVertices s) (hab : a ≠ b) :
    Tendsto (fun ε : ℝ => ∫ x in unitBall n,
      softWeight (extremeVertices s) ε a x * softWeight (extremeVertices s) ε b x / ε)
      (𝓝[>] (0 : ℝ)) (𝓝
        ((Measure.euclideanHausdorffMeasure (2 * n - 1)
          (dualCone (extremeVertices s) a b ∩ unitBall n)).toReal / dist a b)) := by
  classical
  let v := extremeVertices s
  have hv : v.Nonempty := ⟨a, ha⟩
  let u := edgeNormal a b
  let K := hyperplane u
  let d := dist a b
  have hd : 0 < d := dist_pos.mpr hab
  let C : Set K := Subtype.val ⁻¹' (dualCone v a b ∩ unitBall n)
  have hC : MeasurableSet C :=
    (((isClosed_dualCone v a b).inter Metric.isClosed_closedBall).preimage continuous_subtype_val).measurableSet
  let W (ε : ℝ) (x : Space n) := softWeight v ε a x * softWeight v ε b x
  have hW (ε : ℝ) : Continuous (W ε) :=
    (continuous_softWeight hv ε a).mul (continuous_softWeight hv ε b)
  have hW₀ (ε : ℝ) (x : Space n) : 0 ≤ W ε x := by
    unfold W softWeight softExp
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (softZ_pos hv _ _).le)
      (div_nonneg (Real.exp_pos _).le (softZ_pos hv _ _).le)
  have hB : MeasurableSet (unitBall n) := Metric.isClosed_closedBall.measurableSet
  let F (ε : ℝ) (z : K × ℝ) :=
    (unitBall n).indicator (W ε) ((z.1 : Space n) + (ε * z.2) • u)
  let M (z : K × ℝ) := (Metric.closedBall (0 : K) 1).indicator (fun _ => (1 : ℝ)) z.1 *
    Real.exp (-d * |z.2|)
  have hM : Integrable M := by
    change Integrable M ((volume : Measure K).prod (volume : Measure ℝ))
    have hk : Integrable ((Metric.closedBall (0 : K) 1).indicator (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    exact hk.mul_prod (integrable_exp_neg_abs hd)
  have hF (ε : ℝ) : AEStronglyMeasurable (F ε) := by
    apply Measurable.aestronglyMeasurable
    exact ((hW ε).measurable.indicator hB).comp
      ((continuous_subtype_val.comp continuous_fst).add
        (((continuous_const (y := ε)).mul continuous_snd).smul continuous_const)).measurable
  have hFM {ε : ℝ} (hε : 0 < ε) (z : K × ℝ) : ‖F ε z‖ ≤ M z := by
    by_cases hx : (z.1 : Space n) + (ε * z.2) • u ∈ unitBall n
    · have hz : z.1 ∈ Metric.closedBall (0 : K) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_norm_along u z.1 _).trans (by simpa [unitBall] using hx)
      dsimp only [F, M]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hz, one_mul,
        Real.norm_eq_abs, abs_of_nonneg (hW₀ _ _)]
      exact softWeight_pair_bound ha hb hab hε.ne' z.1 z.2
    · dsimp only [F, M]
      rw [Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) z.1) (Real.exp_pos _).le
  have hFI {ε : ℝ} (hε : 0 < ε) : Integrable (F ε) :=
    hM.mono' (hF ε) (ae_of_all _ (hFM hε))
  have hz₁ : ∀ᵐ z : K ∂volume, ‖z‖ ≠ 1 := by
    apply ae_iff.mpr
    simpa only [not_not, Metric.sphere, dist_zero_right] using
      Measure.addHaar_sphere_of_ne_zero volume (0 : K) one_ne_zero
  have hz₂ : ∀ᵐ z : K ∂volume, ∀ c ∈ v, c ≠ a → c ≠ b →
      inner ℝ (z : Space n) c ≠ inner ℝ (z : Space n) a := ae_generic_edgePlane ha hb hab
  let L (z : K × ℝ) := C.indicator (fun _ => (1 : ℝ)) z.1 * logisticDensity d z.2
  have hlim : ∀ᵐ z : K × ℝ ∂volume, Tendsto (fun ε => F ε z) (𝓝[>] (0 : ℝ)) (𝓝 (L z)) := by
    change ∀ᵐ z : K × ℝ ∂(volume.prod volume), _
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz₁, Measure.quasiMeasurePreserving_fst.ae hz₂] with z hzs hzt
    have hx : Tendsto (fun ε : ℝ => (z.1 : Space n) + (ε * z.2) • u) (𝓝[>] (0 : ℝ))
        (𝓝 (z.1 : Space n)) := by
      have hc : Continuous (fun r : ℝ => (z.1 : Space n) + (r * z.2) • u) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hw := softWeight_pair_tendsto_along ha hb hab z.1 z.2 hzt
    rcases lt_or_gt_of_ne hzs with hi | ho
    · have HE : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          (z.1 : Space n) + (ε * z.2) • u ∈ unitBall n :=
        (hx.norm.eventually (gt_mem_nhds hi)).mono fun ε hε => by
          simpa [unitBall] using hε.le
      have hEq : (fun ε => W ε ((z.1 : Space n) + (ε * z.2) • u)) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun ε => F ε z) := HE.mono fun ε hε => (Set.indicator_of_mem hε (W ε)).symm
      have HH := hw.congr' hEq
      change Tendsto (fun ε => F ε z) (𝓝[>] (0 : ℝ))
        (𝓝 ((dualCone v a b).indicator (fun _ => logisticDensity d z.2) (z.1 : Space n))) at HH
      by_cases H : (z.1 : Space n) ∈ dualCone v a b
      · have HC : z.1 ∈ C := ⟨H, by simpa [unitBall] using hi.le⟩
        simpa [L, Set.indicator_of_mem HC, Set.indicator_of_mem H] using HH
      · have HC : z.1 ∉ C := fun h => H h.1
        simpa [L, Set.indicator_of_notMem HC, Set.indicator_of_notMem H] using HH
    · have HC : z.1 ∉ C := fun h => ho.not_ge (by simpa [unitBall, C] using h.2)
      have HE : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (z.1 : Space n) + (ε * z.2) • u ∉ unitBall n :=
        (hx.norm.eventually (lt_mem_nhds ho)).mono fun ε hε => by
          simpa [unitBall] using not_le.mpr hε
      simpa [L, Set.indicator_of_notMem HC] using
        (tendsto_const_nhds (x := (0 : ℝ))).congr'
          (HE.mono fun ε hε => (Set.indicator_of_notMem hε (W ε)).symm)
  have hI := tendsto_integral_filter_of_dominated_convergence M
    (Eventually.of_forall hF) ((show ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).mono
      fun ε hε => ae_of_all _ (hFM hε)) hM hlim
  have hL : (∫ z, L z) = (volume C).toReal / d := by
    change (∫ z : K × ℝ, L z ∂(volume.prod volume)) = _
    rw [integral_prod_mul]
    change (∫ x : K, C.indicator (1 : K → ℝ) x) * _ = _
    rw [integral_indicator_one hC, integral_logisticDensity hd]
    simp [Measure.real, div_eq_mul_inv]
  rw [hL] at hI
  rw [show volume C = _ from volume_edgePlane_eq_Hausdorff hab (s := v)] at hI
  apply hI.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← integral_hyperplane_line_scaled u (norm_edgeNormal hab) hε
    ((integrable_indicator_iff hB).mpr
      ((hW ε).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space n) 1))) (hFI hε)]
  rw [integral_div, integral_indicator hB, ← integral_div]

private theorem tendsto_soft_laplacian {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty) :
    Tendsto (fun ε => ∫ x in unitBall n, laplacian (softMax (extremeVertices s) ε) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (edgeSum s)) := by
  classical
  let v := extremeVertices s
  have hv : v.Nonempty := extremeVertices_nonempty hs
  let A (p : Space n × Space n) := (Measure.euclideanHausdorffMeasure (2 * n - 1)
    (dualCone v p.1 p.2 ∩ unitBall n)).toReal
  let J (ε : ℝ) (p : Space n × Space n) (x : Space n) :=
    dist p.1 p.2 ^ 2 * (softWeight v ε p.1 x * softWeight v ε p.2 x / ε)
  let F (ε : ℝ) (p : Space n × Space n) :=
    dist p.1 p.2 ^ 2 * (∫ x in unitBall n, softWeight v ε p.1 x * softWeight v ε p.2 x / ε)
  let L (p : Space n × Space n) := if IsEdge v p.1 p.2 then dist p.1 p.2 * A p else 0
  have H : ∀ p ∈ v ×ˢ v, Tendsto (fun ε => F ε p) (𝓝[>] (0 : ℝ)) (𝓝 (L p)) := by
    rintro ⟨a,b⟩ hp
    rw [Finset.mem_product] at hp
    by_cases hab : a = b
    · subst b
      have he : ¬ IsEdge v a a := fun hh => hh.1 rfl
      simpa [F, L, he] using (tendsto_const_nhds (x := (0 : ℝ)) :
        Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    have HP := (tendsto_softWeight_pair_mass hp.1 hp.2 hab).const_mul (dist a b ^ 2)
    change Tendsto (fun ε => F ε (a,b)) (𝓝[>] (0 : ℝ))
      (𝓝 (dist a b ^ 2 * (A (a,b) / dist a b))) at HP
    have hnorm : dist a b ^ 2 * (A (a,b) / dist a b) = dist a b * A (a,b) := by
      field_simp [dist_ne_zero.mpr hab]
    rw [hnorm] at HP
    by_cases he : IsEdge v a b
    · simpa [L, he] using HP
    · have hzero := edgePlane_volume_zero_of_not_isEdge hp.1 hp.2 hab he
      rw [volume_edgePlane_eq_Hausdorff hab] at hzero
      have hA : A (a,b) = 0 := by
        dsimp [A]
        rw [hzero, ENNReal.toReal_zero]
      simpa [L, he, hA] using HP
  have HL : (∑ p ∈ v ×ˢ v, L p) / 2 = edgeSum s := by
    rw [← edgeSum_extremeVertices hs]
    unfold edgeSum
    rw [Finset.sum_filter]
  have HF := (tendsto_finsetSum (v ×ˢ v) H).div_const 2
  rw [HL] at HF
  apply HF.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hEq (x : Space n) : laplacian (softMax v ε) x = (∑ p ∈ v ×ˢ v, J ε p x) / 2 := by
    rw [laplacian_softMax hv hε.ne', Finset.sum_product]
    rw [show 2 * ε = ε * 2 by ring, ← div_div, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [J]
    ring
  have hJ (p : Space n × Space n) : IntegrableOn (J ε p) (unitBall n) := by
    have h : Continuous (J ε p) := continuous_const.mul
      (((continuous_softWeight hv ε p.1).mul (continuous_softWeight hv ε p.2)).div_const ε)
    exact h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  change (∑ p ∈ v ×ˢ v, F ε p) / 2 = ∫ x in unitBall n, laplacian (softMax v ε) x
  simp_rw [hEq]
  rw [integral_div, integral_finsetSum _ (fun p _ => hJ p)]
  simp_rw [J, integral_const_mul, F]


private theorem tendsto_mollify_laplacian {n : ℕ} (hn : 0 < n)
    {s : Finset (Space n)} (hs : s.Nonempty) :
    Tendsto (fun ε => ∫ x in unitBall n, laplacian (mollify (support s) ε) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (edgeSum s)) := by
  let v := extremeVertices s
  have hv : v.Nonempty := extremeVertices_nonempty hs
  have hS : support v = support s := support_eq_of_hull_eq hv hs (hull_extremeVertices s)
  rw [← hS]
  let F (ε : ℝ) := ∫ x in unitBall n, laplacian (mollify (support v) ε) x
  let G (ε : ℝ) := ∫ x in unitBall n, laplacian (softMax v ε) x
  obtain ⟨R, hR, hbound⟩ := support_lipschitz_bound hv
  let C : ℝ := 4 * R + (v.card : ℝ)
  let K : ℝ := C * (Fintype.card (Fin n × Fin 2) : ℝ) * (volume (unitBall n)).toReal
  have hFG {ε : ℝ} (hε : 0 < ε) : |F ε - G ε| ≤ ε * K := by
    have h (x : Space n) :
        |fderiv ℝ (mollify (support v) ε) x x - fderiv ℝ (softMax v ε) x x| ≤ ε * C := by
      have h₁ := abs_le.mp (radial_deriv_mollify_close hv hR hbound hε x)
      have h₂ := abs_le.mp (radial_deriv_softMax_close hv hε x)
      dsimp only [C]
      rw [abs_le]
      constructor <;> nlinarith only [h₁.1, h₁.2, h₂.1, h₂.2]
    have h₁ := integral_laplacian_le_of_radial hn
      (contDiff_mollify (continuous_support v hv) hε (k := 2))
      (contDiff_softMax hv ε (k := 2)) (ε * C) fun x _ => by linarith only [(abs_le.mp (h x)).2]
    have h₂ := integral_laplacian_le_of_radial hn
      (contDiff_softMax hv ε (k := 2))
      (contDiff_mollify (continuous_support v hv) hε (k := 2)) (ε * C)
      fun x _ => by linarith only [(abs_le.mp (h x)).1]
    have h₁' : F ε ≤ G ε + ε * K := by simpa only [F, G, K, mul_assoc] using h₁
    have h₂' : G ε ≤ F ε + ε * K := by simpa only [F, G, K, mul_assoc] using h₂
    rw [abs_le]
    constructor <;> linarith only [h₁', h₂']
  have hdiff : Tendsto (fun ε => F ε - G ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (g := fun ε => ε * K)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.norm_eq_abs]
      exact hFG hε
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mul_const K
  have hG : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (edgeSum s)) := tendsto_soft_laplacian hs
  simpa only [F, sub_add_cancel, zero_add] using hdiff.add hG

end OMA.S_mo_245398

theorem OMA.solution : type_of% @OMA.S_mo_245398.main := by
  intro n vertices hn hv
  exact OMA.S_mo_245398.tendsto_regularizedMass_of_laplacian hn vertices hv
    (OMA.S_mo_245398.tendsto_mollify_laplacian hn hv)
