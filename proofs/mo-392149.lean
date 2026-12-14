import OMAStatements.S_mo_392149

noncomputable section
open Set Filter Topology InnerProductSpace MeasureTheory MeasureTheory.Measure ComplexOrder
open scoped Topology InnerProductSpace ComplexConjugate
namespace OMA.S_mo_392149

section
def p : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => p n t + (t - (p n t)^2)/2

theorem continuous_p (n : ℕ) : Continuous (p n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.add ((continuous_id.sub (ih.pow 2)).div_const 2)

theorem scalar_bounds (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 ≤ p n t ∧ p n t ≤ Real.sqrt t := by
  have hs := Real.sqrt_nonneg t
  have h1 : Real.sqrt t ≤ 1 := (Real.sqrt_le_one).2 ht.2
  have hsq := Real.sq_sqrt ht.1
  induction n with
  | zero => exact ⟨le_rfl,hs⟩
  | succ n ih =>
    change 0 ≤ p n t + (t-(p n t)^2)/2 ∧ _ ≤ _
    have hp := ih.1; have hq := ih.2
    have hsq' := pow_le_pow_left₀ hp hq 2
    refine ⟨by nlinarith,?_⟩
    change p n t + (t-(p n t)^2)/2 ≤ Real.sqrt t
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 2 - (Real.sqrt t + p n t) by linarith)]

theorem scalar_error (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    Real.sqrt t - p n t ≤ 2 / ((n:ℝ)+2) := by
  have hs := Real.sqrt_nonneg t
  have h1 : Real.sqrt t ≤ 1 := (Real.sqrt_le_one).2 ht.2
  have hs2 := Real.sq_sqrt ht.1
  induction n with
  | zero => simpa [p] using h1
  | succ n ih =>
    obtain ⟨hp,hq⟩ := scalar_bounds n ht
    let e := Real.sqrt t - p n t
    let b := 2/((n:ℝ)+2)
    have eb : e ≤ b := ih
    have e0 : 0 ≤ e := sub_nonneg.mpr hq
    have b1 : b ≤ 1 := by dsimp [b]; apply (div_le_iff₀ (by positivity)).2; linarith [Nat.cast_nonneg (α := ℝ) n]
    have e1 : e ≤ 1 := eb.trans b1
    have decrease : Real.sqrt t - p (n+1) t ≤ e - e^2/2 := by
      dsimp [e,p]
      nlinarith [mul_nonneg hp e0]
    have inc : e - e^2/2 ≤ b - b^2/2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr eb) (show 0 ≤ 2-(e+b) by linarith)]
    apply (decrease.trans inc).trans
    dsimp [b]; push_cast
    field_simp
    nlinarith
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def iterate (Q : Op H) : ℕ → Op H
  | 0 => 0
  | n+1 => iterate Q n + (1/2:ℝ) • (Q - (iterate Q n)^2)

theorem iterate_eq (Q : Op H) (hQ : 0 ≤ Q) (n : ℕ) : cfc (p n) Q = iterate Q n := by
  have ha : IsSelfAdjoint Q := IsSelfAdjoint.of_nonneg hQ
  induction n with
  | zero => exact cfc_zero ℝ Q
  | succ n ih =>
    have eqf : p (n+1) = fun t => p n t + (1/2:ℝ) * (t-(p n t)^2) := by
      funext t; dsimp [p]; ring
    rw [eqf,cfc_add (a:=Q) (p n) (fun t => (1/2:ℝ) * (t-(p n t)^2)) (continuous_p n).continuousOn
      ((continuous_const.mul (continuous_id.sub ((continuous_p n).pow 2))).continuousOn),
      cfc_const_mul (1/2:ℝ) (fun t => t - (p n t)^2) Q ((continuous_id.sub ((continuous_p n).pow 2)).continuousOn),
      cfc_sub (fun t : ℝ => t) (fun t => (p n t)^2) Q continuous_id.continuousOn ((continuous_p n).pow 2).continuousOn,
      cfc_id' ℝ Q ha,cfc_pow (p n) 2 Q (continuous_p n).continuousOn,ih]
    rfl

theorem spectrum_unit {Q : Op H} (hp : 0 ≤ Q) (hb : ‖Q‖ ≤ 1) {t : ℝ} (ht : t ∈ spectrum ℝ Q) :
    t ∈ Icc (0:ℝ) 1 := by
  have h0 := spectrum_nonneg_of_nonneg hp ht
  refine ⟨h0,?_⟩
  have h := spectrum.norm_le_norm_mul_of_mem ht
  rw [Real.norm_of_nonneg h0] at h
  exact h.trans <| (mul_le_of_le_one_right (norm_nonneg Q) ContinuousLinearMap.norm_id_le).trans hb

theorem root_cfc (Q : Op H) (hp : 0 ≤ Q) : CFC.sqrt Q = cfc Real.sqrt Q := by
  rw [CFC.sqrt_eq_real_sqrt Q hp,cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]

theorem iterate_le {Q : Op H} (hp : 0 ≤ Q) (hb : ‖Q‖ ≤ 1) (n : ℕ) :
    iterate Q n ≤ CFC.sqrt Q := by
  rw [←iterate_eq Q hp,root_cfc Q hp]
  exact cfc_mono (fun t ht => (scalar_bounds n (spectrum_unit hp hb ht)).2)
    (continuous_p n).continuousOn Real.continuous_sqrt.continuousOn

theorem norm_error {Q : Op H} (hp : 0 ≤ Q) (hb : ‖Q‖ ≤ 1) (n : ℕ) :
    ‖CFC.sqrt Q - iterate Q n‖ ≤ 2/((n:ℝ)+2) := by
  rw [←iterate_eq Q hp,root_cfc Q hp,←cfc_sub Real.sqrt (p n) Q
    Real.continuous_sqrt.continuousOn (continuous_p n).continuousOn]
  apply norm_cfc_le (by positivity)
  intro t ht
  have ht' := spectrum_unit hp hb ht
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (scalar_bounds n ht').2)]
  exact scalar_error n ht'

theorem iterate_tendsto {Q : Op H} (hp : 0 ≤ Q) (hb : ‖Q‖ ≤ 1) :
    Tendsto (iterate Q) atTop (𝓝 (CFC.sqrt Q)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Tendsto (fun n : ℕ => 2 / ((n:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  apply squeeze_zero (fun _ => dist_nonneg) _ h
  intro n; rw [dist_comm,dist_eq_norm]; exact norm_error hp hb n
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def testsBounded {ι : Type*} (b : HilbertBasis ι ℂ H) (Q : Op H) : Prop :=
  ∃ C : ℝ, ∀ (s : Finset ι) (n : ℕ), ∑ i ∈ s, diag (iterate Q n) (b i) ≤ C

theorem diag_mono {A B : Op H} (h : A ≤ B) (x : H) : diag A x ≤ diag B x := by
  have hp := ((B-A).nonneg_iff_isPositive.mp (sub_nonneg.mpr h)).re_inner_nonneg_right x
  simpa [diag,inner_sub_right,sub_nonneg] using hp

theorem diag_pos {A : Op H} (h : 0 ≤ A) (x : H) : 0 ≤ diag A x :=
  (A.nonneg_iff_isPositive.mp h).re_inner_nonneg_right x

theorem diag_cont (x : H) : Continuous (fun A : Op H => diag A x) := by
  exact Complex.continuous_re.comp <| continuous_const.inner (𝕜:=ℂ)
    (ContinuousLinearMap.apply ℂ H x).continuous

theorem diag_real (r : ℝ) (A : Op H) (x : H) : diag (r • A) x = r * diag A x := by
  change (inner ℂ x (r • A x)).re = _
  rw [←Complex.coe_smul,inner_smul_right]; simp [diag]

theorem class_smul {ι : Type*} (b : HilbertBasis ι ℂ H) (A : Op H) {z : ℂ} (hz : z ≠ 0) :
    traceClassOn b (z • A) ↔ traceClassOn b A := by
  simp only [traceClassOn,CFC.abs_smul,diag_real]
  constructor
  · intro h
    have hh := h.mul_left ‖z‖⁻¹
    simpa [←mul_assoc,norm_ne_zero_iff.mpr hz] using hh
  · exact fun h => h.mul_left _

set_option maxHeartbeats 1000000 in
theorem criterion {ι : Type*} (b : HilbertBasis ι ℂ H) (T : Op H) (hb : ‖T‖ ≤ 1) :
    traceClassOn b T ↔ testsBounded b (star T * T) := by
  let Q : Op H := star T * T
  have hp : 0 ≤ Q := star_mul_self_nonneg _
  have hq : ‖Q‖ ≤ 1 := (norm_mul_le _ _).trans (by rw [norm_star]; nlinarith [mul_nonneg (sub_nonneg.mpr hb) (norm_nonneg T)])
  change Summable (fun i => diag (CFC.sqrt Q) (b i)) ↔ _
  have nonneg (i : ι) : 0 ≤ diag (CFC.sqrt Q) (b i) := diag_pos (CFC.sqrt_nonneg _) _
  constructor
  · intro h
    refine ⟨∑' i, diag (CFC.sqrt Q) (b i),?_⟩
    intro s n
    exact (Finset.sum_le_sum fun i _ => diag_mono (iterate_le hp hq n) (b i)).trans
      (h.sum_le_tsum s fun i _ => nonneg i)
  · rintro ⟨C,hC⟩
    apply summable_of_sum_le nonneg (c:=C)
    intro s
    have ht : Tendsto (fun n => ∑ i ∈ s, diag (iterate Q n) (b i)) atTop
        (𝓝 (∑ i ∈ s, diag (CFC.sqrt Q) (b i))) :=
      tendsto_finsetSum _ fun i _ => (diag_cont (b i)).continuousAt.tendsto.comp (iterate_tendsto hp hq)
    exact le_of_tendsto' ht (hC s)
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

def entry (b : HilbertBasis ι ℂ H) (A : Op H) (i j : ι) : ℂ := inner ℂ (b i) (A (b j))

theorem entry_star (b : HilbertBasis ι ℂ H) (A : Op H) (i j : ι) :
    entry b (star A) i j = conj (entry b A j i) := by
  change inner ℂ (b i) (ContinuousLinearMap.adjoint A (b j)) = _
  rw [ContinuousLinearMap.adjoint_inner_right,entry,inner_conj_symm]

theorem entry_composition (b : HilbertBasis ι ℂ H) (A B : Op H) (i j : ι) :
    HasSum (fun k => entry b A i k * entry b B k j) (entry b (A*B) i j) := by
  have h := b.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint A (b i)) (B (b j))
  simp_rw [ContinuousLinearMap.adjoint_inner_left] at h
  exact h

theorem gram_eq (b : HilbertBasis ι ℂ H) (A : Op H) :
    gram (entry b A) = entry b (star A * A) := by
  funext i j
  have h := (entry_composition b (star A) A i j).tsum_eq
  simp_rw [entry_star] at h
  exact h

theorem steps_eq (b : HilbertBasis ι ℂ H) (Q : Op H) (n : ℕ) :
    steps (entry b Q) n = entry b (iterate Q n) := by
  induction n with
  | zero => funext i j; simp [steps,iterate,entry]
  | succ n ih =>
    funext i j
    rw [steps,ih,(entry_composition b _ _ i j).tsum_eq]
    simp only [iterate,entry,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,inner_add_right,←Complex.coe_smul,inner_smul_right,
      inner_sub_right,pow_two]
    push_cast; ring

theorem coefficient_criterion (b : HilbertBasis ι ℂ H) (T : Op H) (hT : ‖T‖ ≤ 1) :
    traceClassOn b T ↔ coefficientTest (entry b T) := by
  rw [criterion b T hT]
  simp only [coefficientTest,gram_eq,steps_eq]
  rfl

theorem coefficients_summable (b : HilbertBasis ι ℂ H) (T : Op H) (n : ℕ) (i j : ι) :
    Summable (fun k => ‖conj (entry b T k i) * entry b T k j‖) ∧
    Summable (fun k => ‖steps (gram (entry b T)) n i k * steps (gram (entry b T)) n k j‖) := by
  constructor
  · have h := (entry_composition b (star T) T i j).summable.norm
    simp_rw [entry_star] at h
    exact h
  · simp only [gram_eq,steps_eq]
    exact (entry_composition b _ _ i j).summable.norm
end

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

def productFn (g f : Space μ) (z : X × X) : ℂ := g z.1 * conj (f z.2)

theorem prod_mem (g f : Space μ) : MemLp (productFn g f) 2 (μ.prod μ) := by
  have hm : AEStronglyMeasurable (productFn g f) (μ.prod μ) :=
    ((Lp.aestronglyMeasurable g).aemeasurable.comp_fst.mul
      (Complex.continuous_conj.measurable.comp_aemeasurable (Lp.aestronglyMeasurable f).aemeasurable.comp_snd)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  have hg := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  simpa [productFn,norm_mul,mul_pow] using hg.mul_prod hf

def productVec (g f : Space μ) : Space (μ.prod μ) := (prod_mem g f).toLp (productFn g f)

theorem product_ae (g f : Space μ) : ⇑(productVec g f) =ᵐ[μ.prod μ] productFn g f :=
  (prod_mem g f).coeFn_toLp

theorem square_integral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (g : Space ν) :
    (∫ x, ‖g x‖^2 ∂ν) = ‖g‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) g
  rw [MeasureTheory.L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  change (∫ x, (‖g x‖:ℂ)^2 ∂ν) = (‖g‖:ℂ)^2 at h
  simp only [← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal (μ:=ν) (f:=fun x => ‖g x‖^2)] at h
  exact_mod_cast h

theorem product_norm (g f : Space μ) : ‖productVec g f‖ = ‖g‖ * ‖f‖ := by
  have h : ‖productVec g f‖^2 = (‖g‖*‖f‖)^2 := by
    rw [←square_integral,mul_pow,←square_integral g,←square_integral f,←integral_prod_mul]
    apply integral_congr_ae
    filter_upwards [product_ae g f] with z hz
    simp [hz,productFn,mul_pow]
  nlinarith [norm_nonneg (productVec g f),mul_nonneg (norm_nonneg g) (norm_nonneg f)]

theorem product_add_left (g h f : Space μ) : productVec (g+h) f = productVec g f + productVec h f := by
  apply Lp.ext
  filter_upwards [product_ae (g+h) f,product_ae g f,product_ae h f,
    Lp.coeFn_add (productVec g f) (productVec h f), (quasiMeasurePreserving_fst (ν:=μ)).ae (Lp.coeFn_add g h)] with z h1 h2 h3 h4 h5
  change (g+h) z.1 = g z.1 + h z.1 at h5
  rw [h1,h4]; simp only [Pi.add_apply,h2,h3,productFn,h5,add_mul]

theorem product_add_right (g f h : Space μ) : productVec g (f+h) = productVec g f + productVec g h := by
  apply Lp.ext
  filter_upwards [product_ae g (f+h),product_ae g f,product_ae g h,
    Lp.coeFn_add (productVec g f) (productVec g h), (quasiMeasurePreserving_snd (μ:=μ)).ae (Lp.coeFn_add f h)] with z h1 h2 h3 h4 h5
  change (f+h) z.2 = f z.2 + h z.2 at h5
  rw [h1,h4]; simp only [Pi.add_apply,h2,h3,productFn,h5,map_add,mul_add]

theorem product_smul_left (c : ℂ) (g f : Space μ) : productVec (c • g) f = c • productVec g f := by
  apply Lp.ext
  filter_upwards [product_ae (c • g) f,product_ae g f,Lp.coeFn_smul c (productVec g f),
    (quasiMeasurePreserving_fst (ν:=μ)).ae (Lp.coeFn_smul c g)] with z h1 h2 h3 h4
  change (c • g) z.1 = c*g z.1 at h4
  rw [h1,h3]; simp only [Pi.smul_apply,h2,productFn,h4,smul_eq_mul,mul_assoc]

theorem product_smul_right (c : ℂ) (g f : Space μ) : productVec g (c • f) = conj c • productVec g f := by
  apply Lp.ext
  filter_upwards [product_ae g (c • f),product_ae g f,Lp.coeFn_smul (conj c) (productVec g f),
    (quasiMeasurePreserving_snd (μ:=μ)).ae (Lp.coeFn_smul c f)] with z h1 h2 h3 h4
  change (c • f) z.2 = c*f z.2 at h4
  rw [h1,h3]; simp only [Pi.smul_apply,h2,productFn,h4,smul_eq_mul,map_mul,mul_left_comm]
end

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

def form (K : Space (μ.prod μ)) : Space μ →ₗ⋆[ℂ] Space μ →ₗ[ℂ] ℂ where
  toFun g := {
    toFun := fun f => inner ℂ (productVec g f) K
    map_add' := by intro a b; rw [product_add_right,inner_add_left]
    map_smul' := by intro c a; simp [product_smul_right,inner_smul_left] }
  map_add' := by intro a b; ext y; exact (congrArg (fun u => inner ℂ u K) (product_add_left a b y)).trans (inner_add_left _ _ _)
  map_smul' := by
    intro c a; ext y
    change inner ℂ (productVec (c • a) y) K = conj c * inner ℂ (productVec a y) K
    rw [product_smul_left,inner_smul_left]

theorem form_bound (K : Space (μ.prod μ)) (g f : Space μ) : ‖form K g f‖ ≤ ‖K‖*‖g‖*‖f‖ := by
  calc
    _ ≤ ‖productVec g f‖ * ‖K‖ := norm_inner_le_norm _ _
    _ = _ := by rw [product_norm]; ring

def operator (K : Space (μ.prod μ)) : Space μ →L[ℂ] Space μ :=
  ContinuousLinearMap.adjoint <| continuousLinearMapOfBilin <|
    (form K).mkContinuous₂ ‖K‖ (form_bound K)

theorem operator_form (K : Space (μ.prod μ)) (g f : Space μ) :
    inner ℂ g (operator K f) = inner ℂ (productVec g f) K := by
  rw [operator,ContinuousLinearMap.adjoint_inner_right,continuousLinearMapOfBilin_apply]; rfl

theorem pair_integral (K : Space (μ.prod μ)) (g f : Space μ) :
    inner ℂ g (operator K f) =
    ∫ z : X × X, conj (g z.1) * K z * f z.2 ∂(μ.prod μ) := by
  rw [operator_form,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [product_ae g f] with z hz
  rw [hz,RCLike.inner_apply']; simp [productFn,mul_comm,mul_left_comm]

theorem operator_bound (K : Space (μ.prod μ)) : ‖operator K‖ ≤ ‖K‖ := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (norm_nonneg K)
  intro x y hx hy
  rw [inner_re_symm,operator_form]
  apply (Complex.re_le_norm _).trans
  calc
    _ ≤ ‖productVec y x‖ * ‖K‖ := norm_inner_le_norm _ _
    _ = ‖K‖ := by rw [product_norm,hx,hy,one_mul,one_mul]

theorem unique_operator (K : Space (μ.prod μ)) (A : Space μ →L[ℂ] Space μ)
    (h : ∀ g f : Space μ, inner ℂ g (A f) =
      ∫ z : X × X, conj (g z.1) * K z * f z.2 ∂(μ.prod μ)) : A = operator K := by
  apply ContinuousLinearMap.ext; intro f; apply ext_inner_left ℂ; intro g; rw [h,pair_integral]
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem parseval {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (b i) x‖^2) (‖x‖^2) := by
  have h := lp.hasSum_norm (p:=2) (by norm_num) (b.repr x)
  simpa [HilbertBasis.repr_apply_apply] using h

theorem positive_diag {A : Op H} (hn : 0 ≤ A) (x : H) :
    diag A x = ‖CFC.sqrt A x‖^2 := by
  let D : Op H := CFC.sqrt A
  have hd : IsSelfAdjoint D := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
  have he : D*D=A := (pow_two D).symm.trans (CFC.sq_sqrt A hn)
  have hi : inner ℂ x (A x)=inner ℂ (D x) (D x) := by
    rw [←he]; change inner ℂ x (D (D x)) = _
    exact hd.isSymmetric x (D x) |>.symm
  rw [diag,hi,inner_self_eq_norm_sq_to_K]; change (((‖D x‖:ℂ)^2).re) = ‖D x‖^2
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

set_option maxHeartbeats 1200000 in
theorem basis_transfer {ι κ : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (A : Op H) (hp : 0 ≤ A) (h : Summable fun i => diag A (b i)) :
    Summable fun j => diag A (c j) := by
  let D : Op H := CFC.sqrt A
  have hd : IsSelfAdjoint D := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
  let w := fun z : ι × κ => ‖inner ℂ (c z.2) (D (b z.1))‖^2
  have row (i : ι) : HasSum (fun j => w (i,j)) (diag A (b i)) := by
    rw [positive_diag hp]; exact parseval c (D (b i))
  have col (j : κ) : HasSum (fun i => w (i,j)) (diag A (c j)) := by
    rw [positive_diag hp]
    convert (parseval b (D (c j))) using 1
    funext i; dsimp [w]
    have eq : inner ℂ (c j) (D (b i)) = inner ℂ (D (c j)) (b i) := (hd.isSymmetric (c j) (b i)).symm
    rw [eq,norm_inner_symm]
  have hn : 0 ≤ w := fun _ => sq_nonneg _
  have hs : Summable w := (summable_prod_of_nonneg hn).2 ⟨fun i => (row i).summable,by
    simpa only [fun i => (row i).tsum_eq] using h⟩
  have sw : Summable (fun z : κ × ι => w (z.2,z.1)) := (Equiv.prodComm κ ι).summable_iff.mpr hs
  have hc := ((summable_prod_of_nonneg (fun z : κ × ι => show 0 ≤ w (z.2,z.1) from hn _)).1 sw).2
  simpa only [fun j => (col j).tsum_eq] using hc

theorem basis_independent {ι κ : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (A : Op H) :
    traceClassOn b A ↔ traceClassOn c A :=
  ⟨basis_transfer b c _ (CFC.abs_nonneg _),basis_transfer c b _ (CFC.abs_nonneg _)⟩
end

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

def scalar (K : Space (μ.prod μ)) : ℂ := (((1 + ‖K‖)⁻¹ : ℝ) : ℂ)

theorem scalar_ne (K : Space (μ.prod μ)) : scalar K ≠ 0 := by
  dsimp [scalar]; exact_mod_cast (inv_ne_zero (by positivity : 1+‖K‖ ≠ 0))

theorem scaled_bound (K : Space (μ.prod μ)) : ‖scalar K • operator K‖ ≤ 1 := by
  rw [norm_smul]
  have h : 0 < 1+‖K‖ := by positivity
  have hz : ‖scalar K‖ = (1+‖K‖)⁻¹ := by
    rw [scalar,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
  rw [hz,inv_mul_eq_div,div_le_one h]
  linarith [operator_bound K]

theorem input_eq {ι : Type*} (K : Space (μ.prod μ)) (b : HilbertBasis ι ℂ (Space μ)) :
    input K b = entry b (scalar K • operator K) := by
  funext i j
  change _ = inner ℂ (b i) (scalar K • operator K (b j))
  rw [inner_smul_right,pair_integral]; rfl
end

section
theorem full : ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (K : Space (μ.prod μ)), ∃ A : Op (Space μ),
    represents K A ∧ (∀ B : Op (Space μ), represents K B → B = A) ∧ ‖A‖ ≤ ‖K‖ ∧
    ∀ (ι : Type*) (b : HilbertBasis ι ℂ (Space μ)),
      (∀ (κ : Type*) (c : HilbertBasis κ ℂ (Space μ)),
        traceClassOn c A ↔ coefficientTest (input K b)) ∧
      (∀ n i j, Summable (fun k => ‖conj (input K b k i) * input K b k j‖) ∧
        Summable (fun k => ‖steps (gram (input K b)) n i k * steps (gram (input K b)) n k j‖)) := by
  intro X _ μ _ K
  refine ⟨operator K,pair_integral K,unique_operator K,operator_bound K,?_⟩
  intro ι b
  have hT := scaled_bound K
  rw [input_eq K b]
  refine ⟨?_,coefficients_summable b _⟩
  intro κ c
  exact (basis_independent c b _).trans <| (class_smul b (operator K) (scalar_ne K)).symm.trans
    (coefficient_criterion b _ hT)
end

end OMA.S_mo_392149

theorem OMA.solution : type_of% @OMA.S_mo_392149.main := by
  exact OMA.S_mo_392149.full
