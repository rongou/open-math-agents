import OMAStatements.S_mo_464402

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology Convolution

namespace OMA.S_mo_464402

section
variable {n : ℕ}
variable {V W : Space n → Space n} {f g : Space n → ℝ}

private lemma smooth_direction (hf : ContDiff ℝ ∞ f) (V : Space n) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x V) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma smooth_along (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (along V f) :=
  (hf.fderiv_right (by simp)).clm_apply hV

private lemma smooth_val (hV : ContDiff ℝ ∞ V) (i : Fin n) :
    ContDiff ℝ ∞ (fun x => V x i) :=
  (contDiff_pi.mp hV) i

private lemma smooth_negativeAdjoint (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (negativeAdjoint V g) := by
  unfold negativeAdjoint
  exact ContDiff.sum fun i _ => smooth_direction (hg.mul (smooth_val hV i)) (coord n i)

private lemma support_along (hf : HasCompactSupport f) : HasCompactSupport (along V f) :=
  (hf.fderiv (𝕜 := ℝ)).mono (by intro x hx h; exact hx (by simp [along, h]))

private lemma support_deriv_apply {h : Space n → ℝ} (hh : HasCompactSupport h) (c : Space n) :
    HasCompactSupport (fun x => fderiv ℝ h x c) :=
  (hh.fderiv (𝕜 := ℝ)).mono (by intro x hx hd; exact hx (by simp [hd]))

private lemma sum_coord (x : Space n) : ∑ i, x i • coord n i = x := by
  ext i
  simp [coord, Finset.sum_apply, Pi.single_apply]

private lemma along_sum (V : Space n → Space n) (f : Space n → ℝ) (x : Space n) :
    along V f x = ∑ i, V x i * fderiv ℝ f x (coord n i) := by
  conv_lhs => rw [along, ← sum_coord (V x), map_sum]
  simp

private lemma negativeAdjoint_pair (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport f) :
    (∫ x, f x * negativeAdjoint V g x) = -(∫ x, along V f x * g x) := by
  classical
  simp only [negativeAdjoint, Finset.mul_sum, along_sum, Finset.sum_mul]
  have A (i : Fin n) : Integrable (fun x => f x * fderiv ℝ (fun y => g y * V y i) x (coord n i)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hf.continuous.mul (smooth_direction (hg.mul (smooth_val hV i)) _).continuous
    · exact hs.mono (by intro x hx h; exact hx (by simp [h]))
  have B (i : Fin n) :
      Integrable (fun x => fderiv ℝ f x (coord n i) * (g x * V x i)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (smooth_direction hf _).continuous.mul (hg.mul (smooth_val hV i)).continuous
    · exact (support_deriv_apply hs (coord n i)).mono
        (by intro x hx h; exact hx (by simp [h]))
  have C (i : Fin n) : Integrable (fun x => V x i * fderiv ℝ f x (coord n i) * g x) := by
    convert B i using 1
    ext x
    ring
  have D (i : Fin n) : Integrable (fun x => f x * (g x * V x i)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hf.continuous.mul (hg.mul (smooth_val hV i)).continuous
    · exact hs.mono (by intro x hx h; exact hx (by simp [h]))
  rw [integral_finsetSum _ (fun i _ => A i), integral_finsetSum _ (fun i _ => C i),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (B i) (A i) (D i)
    (fun x _ => (hf.differentiable (by simp)).differentiableAt)
    (fun x _ => ((hg.mul (smooth_val hV i)).differentiable (by simp)).differentiableAt)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

private lemma smooth_bracket (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (VectorField.lieBracket ℝ V W) :=
  hV.lieBracket_vectorField hW (by simp)

/-- Negative adjoints preserve the commutator, by duality on smooth tests. -/
private lemma negativeAdjoint_bracket (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hg : ContDiff ℝ ∞ g) :
    negativeAdjoint (VectorField.lieBracket ℝ V W) g =
      negativeAdjoint V (negativeAdjoint W g) - negativeAdjoint W (negativeAdjoint V g) := by
  have hL := smooth_negativeAdjoint (smooth_bracket hV hW) hg
  have hR := (smooth_negativeAdjoint hV (smooth_negativeAdjoint hW hg)).sub
    (smooth_negativeAdjoint hW (smooth_negativeAdjoint hV hg))
  apply Measure.eq_of_ae_eq (μ := (volume : Measure (Space n))) _ hL.continuous hR.continuous
  apply ae_eq_of_integral_contDiff_smul_eq hL.continuous.locallyIntegrable hR.continuous.locallyIntegrable
  intro f hf hs
  change (∫ x, f x * negativeAdjoint (VectorField.lieBracket ℝ V W) g x) =
    ∫ x, f x * (negativeAdjoint V (negativeAdjoint W g) x - negativeAdjoint W (negativeAdjoint V g) x)
  have intA {g' : Space n → ℝ} (hg' : ContDiff ℝ ∞ g') : Integrable (fun x => f x * g' x) :=
    (hf.continuous.mul hg'.continuous).integrable_of_hasCompactSupport
      (hs.mono (by intro x hx h; exact hx (by simp [h])))
  rw [negativeAdjoint_pair (smooth_bracket hV hW) hf hg hs]
  simp_rw [mul_sub]
  rw [integral_sub (intA (smooth_negativeAdjoint hV (smooth_negativeAdjoint hW hg)))
      (intA (smooth_negativeAdjoint hW (smooth_negativeAdjoint hV hg))),
    negativeAdjoint_pair hV hf (smooth_negativeAdjoint hW hg) hs,
    negativeAdjoint_pair hW hf (smooth_negativeAdjoint hV hg) hs,
    negativeAdjoint_pair hW (smooth_along hV hf) hg (support_along hs),
    negativeAdjoint_pair hV (smooth_along hW hf) hg (support_along hs)]
  have hb (x : Space n) :
      along (VectorField.lieBracket ℝ V W) f x =
        along V (along W f) x - along W (along V f) x := by
    exact VectorField.fderiv_apply_lieBracket hf.contDiffAt (by norm_num [minSmoothness]; exact WithTop.coe_le_coe.mpr le_top)
      ((hW.differentiable (by simp)).differentiableAt)
      ((hV.differentiable (by simp)).differentiableAt)
  have B {f' : Space n → ℝ} (hf' : ContDiff ℝ ∞ f') (hs' : HasCompactSupport f') :
      Integrable (fun x => f' x * g x) :=
    (hf'.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hs'.mono (by intro x hx h; exact hx (by simp [h])))
  simp_rw [hb, sub_mul]
  rw [integral_sub (B (smooth_along hV (smooth_along hW hf)) (support_along (support_along hs)))
      (B (smooth_along hW (smooth_along hV hf)) (support_along (support_along hs)))]
  ring

end

section Span

open Set

variable {n m : ℕ} {Ω : Set (Space n)} {f : Space n → ℝ}
variable {V W : Space n → Space n}

/-- Vanishing weak derivative on tests smooth across the boundary. -/
private def Annihilates (Ω : Set (Space n)) (f : Space n → ℝ) (V : Space n → Space n) : Prop :=
  ContDiff ℝ ∞ V ∧ ∀ g, ContDiff ℝ ∞ g → ∫ x in Ω, f x * negativeAdjoint V g x = 0

private lemma mul_int (hK : IsCompact (closure Ω)) (hf : IntegrableOn f Ω)
    {g : Space n → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x => f x * g x) Ω := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  apply Integrable.mul_bdd hf hg.aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae_restrict_of_subset subset_closure
    (ae_restrict_mem (μ := (volume : Measure (Space n))) isClosed_closure.measurableSet)] with x hx
  exact hC x hx

private lemma ann_zero : Annihilates Ω f (0 : Space n → Space n) := by
  refine ⟨contDiff_const, fun g hg => ?_⟩
  simp [negativeAdjoint]

private lemma negativeAdjoint_add (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    {g : Space n → ℝ} (hg : ContDiff ℝ ∞ g) :
    negativeAdjoint (V + W) g = negativeAdjoint V g + negativeAdjoint W g := by
  funext x
  simp only [negativeAdjoint, Pi.add_apply, mul_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (fun y => g y * V y i + g y * W y i) =
      (fun y => g y * V y i) + (fun y => g y * W y i) from rfl,
    fderiv_add ((hg.mul (smooth_val hV i)).differentiable (by simp)).differentiableAt
      ((hg.mul (smooth_val hW i)).differentiable (by simp)).differentiableAt]
  rfl

private lemma ann_add (hK : IsCompact (closure Ω)) (hf : IntegrableOn f Ω)
    (hV : Annihilates Ω f V) (hW : Annihilates Ω f W) : Annihilates Ω f (V + W) := by
  refine ⟨hV.1.add hW.1, fun g hg => ?_⟩
  rw [negativeAdjoint_add hV.1 hW.1 hg]
  simp only [Pi.add_apply, mul_add]
  rw [integral_add (mul_int hK hf (smooth_negativeAdjoint hV.1 hg).continuous)
      (mul_int hK hf (smooth_negativeAdjoint hW.1 hg).continuous), hV.2 _ hg, hW.2 _ hg, add_zero]

private lemma ann_smul {a : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hV : Annihilates Ω f V) :
    Annihilates Ω f (fun x => a x • V x) := by
  refine ⟨ha.smul hV.1, fun g hg => ?_⟩
  have he : negativeAdjoint (fun x => a x • V x) g = negativeAdjoint V (fun x => g x * a x) := by
    funext x
    simp only [negativeAdjoint, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [he]
  exact hV.2 _ (hg.mul ha)

private lemma ann_bracket (hK : IsCompact (closure Ω)) (hf : IntegrableOn f Ω)
    (hV : Annihilates Ω f V) (hW : Annihilates Ω f W) :
    Annihilates Ω f (VectorField.lieBracket ℝ V W) := by
  refine ⟨smooth_bracket hV.1 hW.1, fun g hg => ?_⟩
  rw [negativeAdjoint_bracket hV.1 hW.1 hg]
  simp only [Pi.sub_apply, mul_sub]
  rw [integral_sub (mul_int hK hf (smooth_negativeAdjoint hV.1 (smooth_negativeAdjoint hW.1 hg)).continuous)
    (mul_int hK hf (smooth_negativeAdjoint hW.1 (smooth_negativeAdjoint hV.1 hg)).continuous),
    hV.2 _ (smooth_negativeAdjoint hW.1 hg), hW.2 _ (smooth_negativeAdjoint hV.1 hg), sub_self]

private lemma ann_sum {ι : Type*} (s : Finset ι) (U : ι → Space n → Space n)
    (hK : IsCompact (closure Ω)) (hf : IntegrableOn f Ω)
    (h : ∀ i ∈ s, Annihilates Ω f (U i)) : Annihilates Ω f (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ann_zero (Ω := Ω) (f := f))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ann_add hK hf (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma ann_words {X : Fin m → Space n → Space n}
    (hK : IsCompact (closure Ω)) (hf : IntegrableOn f Ω) (hX : ∀ i, Annihilates Ω f (X i))
    (A : BracketWord m) : Annihilates Ω f (A.eval X) := by
  induction A with
  | field i => exact hX i
  | bracket A B hA hB => exact ann_bracket hK hf hA hB

/-- At a point, lift each coordinate vector to a finite combination of bracket fields. -/
private lemma ann_frame {X : Fin m → Space n → Space n}
    (hK : IsCompact (closure Ω)) (hf : IntegrableOn f Ω) (hX : ∀ i, Annihilates Ω f (X i))
    (hH : Hormander X) (x : Space n) :
    ∃ U : Fin n → Space n → Space n, (∀ i, Annihilates Ω f (U i)) ∧ ∀ i, U i x = coord n i := by
  classical
  have hh (i : Fin n) : coord n i ∈ Submodule.span ℝ
      (Set.range (fun A : BracketWord m => A.eval X x)) := by rw [hH.2 x]; trivial
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (hh i)
  let U (i : Fin n) := ∑ A ∈ (c i).support, fun y => c i A • A.eval X y
  refine ⟨U, fun i => ann_sum _ _ hK hf (fun A _ => ann_smul contDiff_const
    (ann_words hK hf hX A)), fun i => ?_⟩
  simpa [U, Finset.sum_apply, Finsupp.linearCombination_apply, Finsupp.sum] using hc i

private lemma smooth_det {M : Space n → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)) :
    ContDiff ℝ ∞ (fun x => (M x).det) := by
  classical
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun p _ => ?_
  have hp : ContDiff ℝ ∞ (fun x => ∏ i : Fin n, M x (p i) i) :=
    contDiff_prod fun i _ => h (p i) i
  exact hp.const_smul (Equiv.Perm.sign p)

private lemma ann_det (U : Fin n → Space n → Space n) (hU : ∀ i, Annihilates Ω f (U i))
    (hK : IsCompact (closure Ω)) (hf : IntegrableOn f Ω) (c : Space n) :
    Annihilates Ω f (fun x => (Matrix.of (fun i j => U j x i)).det • c) := by
  classical
  let M (x : Space n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => U j x i)
  let a (i : Fin n) (x : Space n) := (M x).cramer c i
  have ha (i : Fin n) : ContDiff ℝ ∞ (a i) := by
    simp only [a, Matrix.cramer_apply]
    apply smooth_det
    intro j k
    by_cases hki : k = i
    · subst k
      simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Space n => c j))
    · simpa [Matrix.updateCol_ne, hki, M] using smooth_val (hU k).1 j
  have hId : (fun x => (M x).det • c) = ∑ i : Fin n, fun x => a i x • U i x := by
    funext x
    ext j
    have hh := congrFun (Matrix.mulVec_cramer (M x) c) j
    simpa [M, a, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hh.symm
  change Annihilates Ω f (fun x => (M x).det • c)
  rw [hId]
  exact ann_sum Finset.univ _ hK hf (fun i _ => ann_smul (ha i) (hU i))

/-- Recover every constant direction using Cramer's rule and a finite cover. -/
private lemma ann_const {X : Fin m → Space n → Space n} (hΩ : IsOpen Ω)
    (hK : IsCompact (closure Ω)) (hf : IntegrableOn f Ω) (hX : ∀ i, Annihilates Ω f (X i))
    (hH : Hormander X) (c : Space n) : Annihilates Ω f (fun _ => c) := by
  classical
  choose U hU hUx using fun x => ann_frame hK hf hX hH x
  let d (z x : Space n) := (Matrix.of (fun i j => U z j x i)).det
  have hd (z : Space n) : ContDiff ℝ ∞ (d z) :=
    smooth_det (fun i j => smooth_val (hU z j).1 i)
  have hd1 (x : Space n) : d x x = 1 := by
    have h : Matrix.of (fun i j => U x j x i) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp [hUx, coord, Matrix.one_apply, Pi.single_apply]
    simp [d, h]
  let O (z : Space n) := {x | (1/2 : ℝ) < d z x}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O (fun z => isOpen_lt continuous_const (hd z).continuous)
    (fun x _ => mem_iUnion.2 ⟨x, by norm_num [O, hd1]⟩)
  let D (x : Space n) := ∑ z ∈ s, (d z x)^2
  have hD : ContDiff ℝ ∞ D := ContDiff.sum (fun z _ => (hd z).pow _)
  have hDpos (x : Space n) : 0 ≤ D x := Finset.sum_nonneg (fun z _ => sq_nonneg (d z x))
  have hDb (x : Space n) (hx : x ∈ closure Ω) : (1/4 : ℝ) ≤ D x := by
    have hh := hs hx
    simp only [mem_iUnion, O, mem_ofPred_eq] at hh
    obtain ⟨z, hz, hzx⟩ := hh
    have hh' : (d z x)^2 ≤ D x := Finset.single_le_sum (fun k _ => sq_nonneg (d k x)) hz
    nlinarith
  -- The correction makes the denominator positive everywhere and vanishes on the domain.
  let r (x : Space n) := D x + Real.smoothTransition ((1/4 : ℝ) - D x)
  have hr : ContDiff ℝ ∞ r := hD.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub hD))
  have hr0 (x : Space n) : r x ≠ 0 := by
    have h := Real.smoothTransition.nonneg ((1/4 : ℝ) - D x)
    by_cases hx : D x = 0
    · simp [r, hx, Real.smoothTransition.zero_iff_nonpos]
    · have hdpos := lt_of_le_of_ne (hDpos x) (Ne.symm hx)
      unfold r
      linarith
  have hra : ContDiff ℝ ∞ (fun x => (r x)⁻¹) := hr.inv hr0
  have han : Annihilates Ω f (fun x => (r x)⁻¹ • D x • c) := by
    apply ann_smul hra
    have ae (z : Space n) : Annihilates Ω f (fun x => (d z x)^2 • c) := by
      simpa [pow_two, mul_smul] using ann_smul (hd z) (ann_det (U z) (hU z) hK hf c)
    have eh : (fun x => D x • c) = ∑ z ∈ s, fun x => (d z x)^2 • c := by
      funext x
      simp [D, Finset.sum_smul, Finset.sum_apply]
    rw [eh]
    exact ann_sum s _ hK hf (fun z _ => ae z)
  have he : EqOn (fun x => (r x)⁻¹ • D x • c) (fun _ => c) Ω := by
    intro x hx
    have hb := hDb x (subset_closure hx)
    have hrx : r x = D x := by
      change D x + Real.smoothTransition ((1/4 : ℝ) - D x) = D x
      rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hb), add_zero]
    change (r x)⁻¹ • D x • c = c
    rw [hrx, ← mul_smul, inv_mul_cancel₀ (hrx ▸ hr0 x), one_smul]
  refine ⟨contDiff_const, fun g hg => ?_⟩
  rw [← han.2 g hg]
  apply setIntegral_congr_fun hΩ.measurableSet
  intro x hx
  change f x * negativeAdjoint (fun _ => c) g x =
    f x * negativeAdjoint (fun y => (r y)⁻¹ • D y • c) g x
  congr 1
  unfold negativeAdjoint
  apply Finset.sum_congr rfl
  intro i _
  have hh : (fun y => g y * ((r y)⁻¹ • D y • c) i) =ᶠ[𝓝 x] fun y => g y * c i := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [show (r y)⁻¹ • D y • c = c from he hy]
  rw [hh.fderiv_eq]

end Span
section Limit

variable {n : ℕ} {Ω : Set (Space n)} {p : ℝ≥0∞}

private lemma weighted_limit (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) (hp : 1 ≤ p)
    [IsFiniteMeasure ((volume : Measure (Space n)).restrict Ω)]
    {s : ℕ → Space n → ℝ} {f g : Space n → ℝ}
    (hs : ∀ k, Continuous (s k)) (hf : MemLp f p (volume.restrict Ω)) (hg : Continuous g)
    (ht : Tendsto (fun k => eLpNorm (s k - f) p (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in Ω, s k x * g x) atTop (𝓝 (∫ x in Ω, f x * g x)) := by
  let μ : Measure (Space n) := volume.restrict Ω
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have ha : ∀ᵐ x ∂μ, ‖g x‖ ≤ C :=
    (ae_restrict_iff' hΩ.measurableSet).2
      (Eventually.of_forall fun x hx => hC x (subset_closure hx))
  have hgTop : MemLp g ⊤ μ := memLp_top_of_bound hg.aestronglyMeasurable C ha
  let B := μ Set.univ ^ ((1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hexp : 0 ≤ (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    simp only [ENNReal.toReal_one, div_one]
    by_cases htop : p = ⊤
    · simp [htop]
    · have hp' : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
      exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hp')).2 hp')
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _)
  have hmul := ENNReal.Tendsto.mul_const ht (Or.inr hgTop.eLpNorm_lt_top.ne)
  have hupper : Tendsto (fun k => (eLpNorm (s k - f) p μ * eLpNorm g ⊤ μ) * B) atTop (𝓝 0) := by
    have hmul' : Tendsto (fun k => eLpNorm (s k - f) p μ * eLpNorm g ⊤ μ) atTop (𝓝 0) := by
      simpa only [zero_mul] using hmul
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hmul' (Or.inr hB)
  apply tendsto_integral_of_L1' (fun x => f x * g x)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall (fun k => (hs k |>.mul hg).continuousOn.integrableOn_compact
      hK |>.mono_set subset_closure))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => zero_le)
  intro k
  have hm : AEStronglyMeasurable (s k - f) μ :=
    (hs k).aestronglyMeasurable.sub hf.aestronglyMeasurable
  have hme : AEStronglyMeasurable (fun x => (s k x - f x) * g x) μ :=
    hm.mul hg.aestronglyMeasurable
  have hEq : (fun x => s k x * g x) - (fun x => f x * g x) =
      fun x => (s k x - f x) * g x := by ext x; simp [sub_mul]
  change eLpNorm ((fun x => s k x * g x) - (fun x => f x * g x)) 1 μ ≤
    eLpNorm (s k - f) p μ * eLpNorm g ⊤ μ * B
  rw [hEq]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hme).trans ?_
  gcongr
  simpa using (eLpNorm_le_eLpNorm_mul_eLpNorm_top p hm g (· * ·) 1
    (Eventually.of_forall fun x => by simp [nnnorm_mul]))

/-- Pass integration by parts for the approximants to the zero-boundary limit. -/
private lemma initial_ann {V : Space n → Space n} {f w : Space n → ℝ}
    (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) (hp : 1 ≤ p)
    [IsFiniteMeasure ((volume : Measure (Space n)).restrict Ω)]
    (hV : ContDiff ℝ ∞ V) (hf : MemLp f p (volume.restrict Ω))
    (hw : MemLp w p (volume.restrict Ω)) (hw0 : eLpNorm w p (volume.restrict Ω) = 0)
    {s : ℕ → Space n → ℝ}
    (hs : ∀ k, ContDiff ℝ ∞ (s k) ∧ HasCompactSupport (s k) ∧ tsupport (s k) ⊆ Ω)
    (hfs : Tendsto (fun k => eLpNorm (s k - f) p (volume.restrict Ω)) atTop (𝓝 0))
    (hws : Tendsto (fun k => eLpNorm (along V (s k) - w) p (volume.restrict Ω)) atTop (𝓝 0)) :
    Annihilates Ω f V := by
  refine ⟨hV, fun g hg => ?_⟩
  have hf_lim := weighted_limit hΩ hK hp (fun k => (hs k).1.continuous) hf
    (smooth_negativeAdjoint hV hg).continuous hfs
  have hw_lim := weighted_limit hΩ hK hp (fun k => (smooth_along hV (hs k).1).continuous)
    hw hg.continuous hws
  have hpair (k : ℕ) :
      (∫ x in Ω, s k x * negativeAdjoint V g x) = -(∫ x in Ω, along V (s k) x * g x) := by
    have hss : ∀ x ∉ Ω, s k x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun hm => hx ((hs k).2.2 hm))
    have hsv : ∀ x ∉ Ω, along V (s k) x = 0 := fun x hx => by
      have hh : x ∉ tsupport (s k) := fun hh => hx ((hs k).2.2 hh)
      simp [along, fderiv_of_notMem_tsupport ℝ hh]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [hss x hx]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp [hsv x hx])]
    exact negativeAdjoint_pair hV (hs k).1 hg (hs k).2.1
  have hw_ae : w =ᵐ[volume.restrict Ω] 0 :=
    (eLpNorm_eq_zero_iff hw.aestronglyMeasurable (ne_of_gt (zero_lt_one.trans_le hp))).mp hw0
  have hzero : (∫ x in Ω, w x * g x) = 0 := by
    rw [← integral_zero (α := Space n) (G := ℝ) (μ := volume.restrict Ω)]
    apply integral_congr_ae
    filter_upwards [hw_ae] with x hx
    simp [hx]
  rw [hzero] at hw_lim
  have hw_lim' := hw_lim.neg
  simp only [neg_zero] at hw_lim'
  simp_rw [← hpair] at hw_lim'
  exact tendsto_nhds_unique hf_lim hw_lim'

private lemma negativeAdjoint_const (c : Space n) {g : Space n → ℝ} (hg : ContDiff ℝ ∞ g) (x : Space n) :
    negativeAdjoint (fun _ => c) g x = fderiv ℝ g x c := by
  rw [show fderiv ℝ g x c = along (fun _ => c) g x from rfl, along_sum]
  simp only [negativeAdjoint, fderiv_mul_const ((hg.differentiable (by simp)).differentiableAt)]
  simp

private lemma has_compact_extension {f : Space n → ℝ} (hK : IsCompact (closure Ω)) :
    HasCompactSupport (Ω.indicator f) :=
  hK.of_isClosed_subset isClosed_closure <|
    closure_mono Set.support_indicator_subset

/-- Every smooth compactly supported convolution of the zero extension is constant. -/
private lemma eq_zero_of_ann_const (hn : 0 < n) (hΩ : IsOpen Ω)
    (hK : IsCompact (closure Ω)) {f : Space n → ℝ} (hf : IntegrableOn f Ω)
    (ha : ∀ c : Space n, Annihilates Ω f (fun _ => c)) :
    f =ᵐ[volume.restrict Ω] 0 := by
  classical
  let u : Space n → ℝ := Ω.indicator f
  have hu : Integrable u := (integrable_indicator_iff hΩ.measurableSet).2 hf
  have hus : HasCompactSupport u := has_compact_extension hK
  have hd (c : Space n) (g : Space n → ℝ) (hg : ContDiff ℝ ∞ g) :
      (∫ x, u x * fderiv ℝ g x c) = 0 := by
    have he : (fun x => u x * fderiv ℝ g x c) =
        Ω.indicator (fun x => f x * fderiv ℝ g x c) := by
      funext x
      by_cases h : x ∈ Ω <;> simp [u, h]
    rw [he, integral_indicator hΩ.measurableSet]
    simpa only [negativeAdjoint_const c hg] using (ha c).2 g hg
  have hc (g : Space n → ℝ) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
      (u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) = 0 := by
    let L := ContinuousLinearMap.mul ℝ ℝ
    let H := u ⋆[L, volume] g
    change H = 0
    have hHD (x : Space n) := hgs.hasFDerivAt_convolution_right L hu.locallyIntegrable
      (hg.of_le (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))) x
    have Hdiff : Differentiable ℝ H := fun x => (hHD x).differentiableAt
    have Hder (x : Space n) : fderiv ℝ H x = 0 := by
      rw [(hHD x).fderiv]
      ext c
      rw [convolution_precompR_apply L hu.locallyIntegrable (hgs.fderiv (𝕜 := ℝ))
        (hg.continuous_fderiv (by simp))]
      change (∫ y, u y * fderiv ℝ g (x - y) c) = 0
      have hz := hd c (fun y => g (x - y)) (hg.comp (contDiff_const.sub contDiff_id))
      have he (y : Space n) :
          fderiv ℝ (fun z => g (x - z)) y c = -(fderiv ℝ g (x - y) c) := by
        have h1 := ((hg.differentiable (by simp)).differentiableAt (x := x - y)).hasFDerivAt
        have h2 := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
        have hh := congrArg (fun l : Space n →L[ℝ] ℝ => l c) (h1.comp y h2).fderiv
        simpa [Function.comp_def] using hh
      simp_rw [he, mul_neg, integral_neg, neg_eq_zero] at hz
      exact hz
    have hHs : HasCompactSupport H := hus.convolution L hgs
    have hnc : ¬ IsCompact (univ : Set (Space n)) := by
      intro h
      let j : Fin n := ⟨0, hn⟩
      have he : (fun x : Space n => x j) '' univ = (univ : Set ℝ) :=
        Set.image_univ_of_surjective fun r => ⟨fun _ => r, rfl⟩
      exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ))
        ⟨he ▸ h.image (continuous_apply j)⟩
    have hz : ∃ y, y ∉ tsupport H := by
      by_contra! h
      exact hnc ((Set.eq_univ_of_forall h) ▸ hHs)
    obtain ⟨y, hy⟩ := hz
    funext x
    exact (is_const_of_fderiv_eq_zero Hdiff Hder x y).trans (image_eq_zero_of_notMem_tsupport hy)
  have hu0 : ∀ᵐ x ∂volume, u x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hu.locallyIntegrable
    intro g hg hgs
    let g' : Space n → ℝ := fun x => g (-x)
    have hg' : ContDiff ℝ ∞ g' := hg.comp contDiff_neg
    have hgs' : HasCompactSupport g' := hgs.comp_homeomorph (Homeomorph.neg _)
    have h := congrFun (hc g' hg' hgs') 0
    change (∫ y, u y * g (-(0 - y))) = 0 at h
    simpa [smul_eq_mul, mul_comm] using h
  filter_upwards [ae_restrict_of_ae hu0, ae_restrict_mem hΩ.measurableSet] with x hx hxo
  simpa [u, hxo] using hx

end Limit

end OMA.S_mo_464402

open OMA.S_mo_464402 in
theorem OMA.solution : type_of% @OMA.S_mo_464402.main := by
  intro n m hn hm p hp X hX Ω ho hc hb v w hv hw
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  let : IsFiniteMeasure ((volume : Measure (Space n)).restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hb.measure_lt_top (μ := volume)⟩
  obtain ⟨hf, hg, s, hs, hfs, hws⟩ := hv
  have hzero (i : Fin m) : eLpNorm (w i) p (volume.restrict Ω) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp hw i (Finset.mem_univ _)
  have hAn (i : Fin m) : Annihilates Ω v (X i) :=
    initial_ann ho hK hp (hX.1 i) hf (hg i).1 (hzero i) hs hfs (hws i)
  have hfi := hf.integrable hp
  exact eq_zero_of_ann_const hn ho hK hfi (ann_const ho hK hfi hAn hX)
