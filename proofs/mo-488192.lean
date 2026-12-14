import OMAStatements.S_mo_488192

/-
Crux: For every normed complex vector space E with separable underlying topology,
there exists a bounded complex-linear map T : E → hardyInfinity such that
for every x : E, ‖x‖ ≤ 2 * ‖T x‖. Construct analytic polynomials p_n with
p_n(c_n) = 1, ‖p_n(t)‖ ≤ 1 for all t, and ‖p_n(t)‖ ≤ 2^(-n-3) for every
t outside U_n, where the U_n are pairwise disjoint open neighborhoods of c_n.
The pointwise series with countably norming functional coefficients yields T.
-/

noncomputable section

namespace OMA.HardyCounterexample

open OMA.S_mo_488192
open MeasureTheory Set Filter Topology TopologicalSpace Function
open scoped ENNReal NNReal BigOperators

private abbrev C₁ := AddCircle (1 : ℝ)
private abbrev X := CircleL1 ⧸ hardyOneZero

private lemma character_norm (k : ℤ) (t : C₁) : ‖fourier k t‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma character_mul (n m : ℤ) :
    (fourier n * fourier m : C(C₁, ℂ)) = fourier (n + m) := by
  ext t
  exact fourier_add.symm

private def analyticPolynomials : Subalgebra ℂ C(C₁, ℂ) :=
  Algebra.adjoin ℂ (range fun n : ℕ => (fourier (n : ℤ) : C(C₁, ℂ)))

private lemma analyticPolynomials_span : analyticPolynomials.toSubmodule =
    Submodule.span ℂ (range fun n : ℕ => (fourier (n : ℤ) : C(C₁, ℂ))) := by
  let S : Submonoid C(C₁, ℂ) :=
    { carrier := range fun n : ℕ => fourier (n : ℤ)
      one_mem' := ⟨0, by ext t; exact fourier_zero⟩
      mul_mem' := by
        rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
        exact ⟨n + m, by push_cast; exact (character_mul _ _).symm⟩ }
  apply Algebra.adjoin_eq_span_of_subset
  have h : Submonoid.closure (range fun n : ℕ => fourier (T := 1) (n : ℤ)) ≤ S :=
    Submonoid.closure_le.mpr (by rfl)
  exact (show _ ⊆ (S : Set C(C₁, ℂ)) from h).trans Submodule.subset_span

private lemma analytic_coeff_zero {p : C(C₁, ℂ)}
    (hp : p ∈ analyticPolynomials) {k : ℤ} (hk : k < 0) :
    fourierCoeff p k = 0 := by
  let L : C(C₁, ℂ) →ₗ[ℂ] ℂ :=
    (boundaryFourierCoeff k).comp
      (ContinuousMap.toLp ∞ circleMeasure ℂ).toLinearMap
  have hL (q : C(C₁, ℂ)) : L q = fourierCoeff q k :=
    congrFun (fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp circleMeasure q)) k
  rw [← hL]
  apply (show p ∈ L.ker from ?_)
  change p ∈ analyticPolynomials.toSubmodule at hp
  rw [analyticPolynomials_span] at hp
  refine Submodule.span_le.mpr ?_ hp
  rintro _ ⟨n, rfl⟩
  change (fourier (T := 1) (n : ℤ)) ∈ L.ker
  rw [LinearMap.mem_ker, hL, fourierCoeff_fourier]
  have hn : k ≠ (n : ℤ) := by omega
  simp [hn]

private def peakBase (c : C₁) : C(C₁, ℂ) :=
  (2 : ℂ)⁻¹ • (1 + fourier 1 (-c) • fourier 1)

private lemma peakBase_mem (c : C₁) : peakBase c ∈ analyticPolynomials := by
  have h : (fourier 1 : C(C₁, ℂ)) ∈ analyticPolynomials :=
    Algebra.subset_adjoin ⟨1, rfl⟩
  exact analyticPolynomials.smul_mem (analyticPolynomials.add_mem
    analyticPolynomials.one_mem (analyticPolynomials.smul_mem h _)) _

private lemma peakBase_apply (c t : C₁) :
    peakBase c t = (1 + fourier 1 (t - c)) / 2 := by
  have h : fourier (1 : ℤ) (t - c) = fourier 1 t * fourier 1 (-c) := by
    simp only [fourier_one, sub_eq_add_neg, AddCircle.toCircle_add, Circle.coe_mul]
  simp [peakBase, div_eq_mul_inv, h, mul_comm, mul_add]

private lemma peakBase_self (c : C₁) : peakBase c c = 1 := by
  rw [peakBase_apply, sub_self, fourier_eval_zero]
  norm_num

private lemma peakBase_norm_le (c t : C₁) : ‖peakBase c t‖ ≤ 1 := by
  rw [peakBase_apply, norm_div]
  have h := norm_add_le (1 : ℂ) (fourier (1 : ℤ) (t - c))
  rw [norm_one, character_norm] at h
  norm_num [Complex.norm_ofNat] at *
  linarith

private lemma peakBase_norm_lt {c t : C₁} (ht : t ≠ c) : ‖peakBase c t‖ < 1 := by
  refine lt_of_le_of_ne (peakBase_norm_le c t) ?_
  intro he
  rw [peakBase_apply, norm_div] at he
  have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hn, div_eq_iff (by norm_num)] at he
  have h : (1 : ℂ) = fourier 1 (t - c) := eq_of_norm_eq_of_norm_add_eq
    (by rw [norm_one, character_norm]) (by rw [norm_one, character_norm]; linarith)
  apply ht
  apply sub_eq_zero.mp
  apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
  apply Subtype.ext
  rw [← fourier_one, ← fourier_one, ← h, fourier_eval_zero]

private lemma exists_peak {U : Set C₁} (hU : IsOpen U) {c : C₁} (hc : c ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : C(C₁, ℂ), p ∈ analyticPolynomials ∧ p c = 1 ∧
      (∀ t, ‖p t‖ ≤ 1) ∧ ∀ t ∉ U, ‖p t‖ ≤ ε := by
  by_cases h : Uᶜ.Nonempty
  · obtain ⟨t₀, ht₀, hm⟩ :=
      hU.isClosed_compl.isCompact.exists_isMaxOn h (peakBase c).continuous.norm.continuousOn
    have ht : t₀ ≠ c := fun he => ht₀ (he ▸ hc)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (peakBase_norm_lt ht)
    refine ⟨peakBase c ^ N, analyticPolynomials.pow_mem (peakBase_mem c) _, ?_, ?_, ?_⟩
    · simp [peakBase_self]
    · intro t
      simp only [ContinuousMap.pow_apply, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (peakBase_norm_le c t)
    · intro t ht
      simp only [ContinuousMap.pow_apply, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hm ht) N).trans hN.le
  · refine ⟨1, analyticPolynomials.one_mem, by simp, by simp, ?_⟩
    exact fun t ht => (h ⟨t, ht⟩).elim

private lemma exists_hardy_embedding (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [SeparableSpace E] :
    ∃ T : E →L[ℂ] hardyInfinity, ∀ x, ‖x‖ ≤ 2 * ‖T x‖ := by
  classical
  obtain ⟨d, hd⟩ := exists_dense_seq E
  choose φ hφ hφd using fun n => exists_dual_vector'' ℂ (d n)
  have hφle (n : ℕ) (x : E) : ‖φ n x‖ ≤ ‖x‖ :=
    (φ n).le_opNorm x |>.trans (by nlinarith [hφ n, norm_nonneg x])
  have hnorming (x : E) (M : ℝ) (hM : ∀ n, ‖φ n x‖ ≤ M) : ‖x‖ ≤ M := by
    have hclosed : IsClosed {y : E | ‖y‖ ≤ M + ‖y - x‖} :=
      isClosed_le continuous_norm (continuous_const.add ((continuous_id.sub continuous_const).norm))
    have hsub : range d ⊆ {y : E | ‖y‖ ≤ M + ‖y - x‖} := by
      rintro _ ⟨n, rfl⟩
      have hh := (norm_add_le (φ n x) (φ n (d n - x))).trans
        (add_le_add (hM n) (hφle n (d n - x)))
      simpa [map_sub, hφd] using hh
    have hx := closure_minimal hsub hclosed (hd x)
    simpa using hx
  have : Nontrivial Circle := ⟨⟨Circle.exp Real.pi, 1, Circle.exp_pi_ne_one⟩⟩
  have : Nontrivial C₁ :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.injective.nontrivial
  have : Infinite C₁ := PreconnectedSpace.infinite
  obtain ⟨U, hUinf, hUopen, hUdisj⟩ := exists_seq_infinite_isOpen_pairwise_disjoint C₁
  choose c hc using fun i => (hUinf i).nonempty
  let ε (i : ℕ) : ℝ := (1 / 8) * (1 / 2) ^ i
  have hεpos (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  have hε : Summable ε := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num)).mul_left _
  have hεsum : ∑' i, ε i = 1 / 4 := by
    unfold ε
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : (1/2 : ℝ) < 1)]
    norm_num
  choose p hp hpc hpbound hpsmall using
    fun i => exists_peak (hUopen i) (hc i) (hεpos i)
  let term (x : E) (i : ℕ) (t : C₁) : ℂ := φ i x * p i t
  have hterm (x : E) (i : ℕ) (t : C₁) : ‖term x i t‖ ≤ ‖x‖ * ‖p i t‖ := by
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hφle i x) (norm_nonneg _))
  have hsmall (x : E) (i : ℕ) (t : C₁) (ht : t ∉ U i) :
      ‖term x i t‖ ≤ ‖x‖ * ε i :=
    (hterm x i t).trans (mul_le_mul_of_nonneg_left (hpsmall i t ht) (norm_nonneg _))
  have hmajor (x : E) (t : C₁) :
      Summable (fun i => ‖term x i t‖) ∧ (∑' i, ‖term x i t‖) ≤ (5 / 4) * ‖x‖ := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ∀ i, i ≠ j → t ∉ U i := by
      by_cases ht : ∃ j, t ∈ U j
      · obtain ⟨j, hj⟩ := ht
        exact ⟨j, fun i hij hi => Set.disjoint_left.mp (hUdisj hij) hi hj⟩
      · exact ⟨0, fun i _ hi => ht ⟨i, hi⟩⟩
    let major (i : ℕ) := ‖x‖ * ε i + if i = j then ‖x‖ else 0
    have hsingle : HasSum (fun i => if i = j then ‖x‖ else 0) ‖x‖ :=
      hasSum_ite_eq j ‖x‖
    have hmaj : HasSum major ((5 / 4) * ‖x‖) := by
      have he : (∑' i, ‖x‖ * ε i) + ‖x‖ = (5 / 4) * ‖x‖ := by
        rw [tsum_mul_left, hεsum]
        ring
      rw [← he]
      exact (hε.mul_left ‖x‖).hasSum.add hsingle
    have hle (i : ℕ) : ‖term x i t‖ ≤ major i := by
      by_cases hi : i = j
      · have hh := (hterm x i t).trans
          ((mul_le_mul_of_nonneg_left (hpbound i t) (norm_nonneg x)).trans_eq (mul_one _))
        simpa [major, hi] using hh.trans
          (le_add_of_nonneg_left (mul_nonneg (norm_nonneg x) (hεpos i).le))
      · simpa [major, hi] using hsmall x i t (hj i hi)
    have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hle hmaj.summable
    exact ⟨hs, (hs.tsum_le_tsum hle hmaj.summable).trans_eq hmaj.tsum_eq⟩
  let g (x : E) (t : C₁) := ∑' i, term x i t
  have hbound (x : E) (t : C₁) : ‖g x t‖ ≤ (5 / 4) * ‖x‖ :=
    (norm_tsum_le_tsum_norm (hmajor x t).1).trans (hmajor x t).2
  have hmeas (x : E) (i : ℕ) : Continuous (term x i) :=
    continuous_const.mul (p i).continuous
  have hg (x : E) : MemLp (g x) ∞ circleMeasure :=
    memLp_top_of_bound (Measurable.tsum (fun i => (hmeas x i).measurable)).aestronglyMeasurable
      _ (ae_of_all _ (hbound x))
  let L : E →ₗ[ℂ] CircleLInf :=
    { toFun := fun x => (hg x).toLp (g x)
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [(hg (x + y)).coeFn_toLp, Lp.coeFn_add ((hg x).toLp _) ((hg y).toLp _),
          (hg x).coeFn_toLp, (hg y).coeFn_toLp] with t ht hxy hx hy
        rw [ht, hxy, Pi.add_apply, hx, hy]
        change (∑' i, term (x + y) i t) = _
        simp only [term, map_add, add_mul]
        exact ((hmajor x t).1.of_norm).tsum_add ((hmajor y t).1.of_norm)
      map_smul' := by
        intro a x
        apply Lp.ext
        filter_upwards [(hg (a • x)).coeFn_toLp, Lp.coeFn_smul a ((hg x).toLp _),
          (hg x).coeFn_toLp] with t ht hax hx
        simp only [RingHom.id_apply]
        rw [ht, hax, Pi.smul_apply, hx]
        change (∑' i, term (a • x) i t) = a * ∑' i, term x i t
        simp only [term, map_smul, smul_eq_mul, mul_assoc]
        exact tsum_mul_left }
  have hL (x : E) : ‖L x‖ ≤ (5 / 4) * ‖x‖ := by
    have hb := Lp.norm_le_of_ae_bound (by positivity : 0 ≤ (5 / 4) * ‖x‖)
      ((hg x).coeFn_toLp.mono fun t ht => ht ▸ hbound x t)
    change ‖L x‖ ≤ _ at hb
    rw [show (∞ : ℝ≥0∞).toReal⁻¹ = 0 by simp, Real.rpow_zero, one_mul] at hb
    exact hb
  have hHardy (x : E) : L x ∈ hardyInfinity := by
    simp only [hardyInfinity, Submodule.mem_iInf, LinearMap.mem_ker]
    intro n
    let k : ℤ := -((n : ℤ) + 1)
    change fourierCoeff (⇑((hg x).toLp (g x))) k = 0
    rw [congrFun (fourierCoeff_congr_ae (hg x).coeFn_toLp) k]
    let F (i : ℕ) (t : C₁) := fourier (-k) t * term x i t
    have hsum := hasSum_integral_of_dominated_convergence (μ := circleMeasure)
      (fun i t => ‖term x i t‖) (F := F) (f := fun t => fourier (-k) t * g x t)
      (fun i => ((fourier (T := 1) (-k)).continuous.mul (hmeas x i)).aestronglyMeasurable)
      (fun i => ae_of_all _ fun t => by simp only [F, norm_mul, character_norm, one_mul, le_refl])
      (ae_of_all _ fun t => (hmajor x t).1)
      ((integrable_const ((5 / 4) * ‖x‖)).mono'
        (Measurable.tsum (fun i => (hmeas x i).norm.measurable)).aestronglyMeasurable
        (ae_of_all _ fun t => by simpa [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
          using (hmajor x t).2))
      (ae_of_all _ fun t => ((hmajor x t).1.of_norm.hasSum).mul_left _)
    have hzero (i : ℕ) : ∫ t, F i t ∂circleMeasure = 0 := by
      change fourierCoeff (fun t => φ i x * p i t) k = 0
      rw [fourierCoeff.const_mul, analytic_coeff_zero (hp i) (by dsimp [k]; omega), mul_zero]
    simpa only [fourierCoeff, smul_eq_mul] using hsum.unique (by simp [hzero] : HasSum
      (fun i => ∫ t, F i t ∂circleMeasure) 0)
  let T := (L.mkContinuous (5 / 4) hL).codRestrict hardyInfinity hHardy
  refine ⟨T, ?_⟩
  intro x
  have hae : ∀ᵐ t ∂circleMeasure, ‖g x t‖ ≤ ‖L x‖ := by
    change ∀ᵐ t ∂circleMeasure, ‖g x t‖ ≤ ‖(hg x).toLp (g x)‖
    simpa only [Lp.norm_toLp, ← toReal_eLpNorm (hg x).aestronglyMeasurable] using
      ae_le_lpNorm_exponent_top (hg x)
  have hcoords (i : ℕ) : ‖φ i x‖ ≤ ‖L x‖ + ‖x‖ / 4 := by
    have hlocal (t : C₁) (ht : t ∈ U i) :
        ‖term x i t‖ ≤ ‖g x t‖ + ‖x‖ / 4 := by
      let tail (j : ℕ) : ℂ := if j = i then 0 else term x j t
      have htail (j : ℕ) : ‖tail j‖ ≤ ‖x‖ * ε j := by
        by_cases hj : j = i
        · simp only [tail, hj, if_true, norm_zero]
          exact mul_nonneg (norm_nonneg x) (hεpos i).le
        · simpa [tail, hj] using
            hsmall x j t (fun h => Set.disjoint_left.mp (hUdisj hj) h ht)
      have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg (tail j)) htail (hε.mul_left ‖x‖)
      have hr := (norm_tsum_le_tsum_norm hs).trans
        (hs.tsum_le_tsum htail (hε.mul_left ‖x‖))
      rw [tsum_mul_left, hεsum] at hr
      have he : g x t = term x i t + ∑' j, tail j :=
        (hmajor x t).1.of_norm.tsum_eq_add_tsum_ite i
      have htri := norm_sub_le (g x t) (∑' j, tail j)
      rw [he, add_sub_cancel_right] at htri
      rw [← he] at htri
      linarith only [htri, hr]
    have hdense := circleMeasure.dense_of_ae hae
    have hc' : c i ∈ closure ({t | ‖g x t‖ ≤ ‖L x‖} ∩ U i) := by
      refine mem_closure_iff.2 fun o ho hco => ?_
      obtain ⟨t, ⟨hto, htU⟩, htg⟩ := mem_closure_iff.1 (hdense (c i))
        (o ∩ U i) (ho.inter (hUopen i)) ⟨hco, hc i⟩
      exact ⟨t, hto, htg, htU⟩
    have hclosed : IsClosed {t : C₁ | ‖term x i t‖ ≤ ‖L x‖ + ‖x‖ / 4} :=
      isClosed_le (hmeas x i).norm continuous_const
    have hsub : {t | ‖g x t‖ ≤ ‖L x‖} ∩ U i ⊆
        {t | ‖term x i t‖ ≤ ‖L x‖ + ‖x‖ / 4} := by
      intro t ht
      exact (hlocal t ht.2).trans
        (add_le_add (show ‖g x t‖ ≤ ‖L x‖ from ht.1) le_rfl)
    have hci := closure_minimal hsub hclosed hc'
    simpa [term, hpc] using hci
  have hx := hnorming x _ hcoords
  change ‖x‖ ≤ 2 * ‖L x‖
  linarith only [hx, norm_nonneg (L x)]

private lemma hardyQuotient_separable : SeparableSpace X := by
  let f : ℤ → CircleL1 := fourierLp 1
  have hS : IsSeparable (Submodule.span ℂ (range f) : Set CircleL1) :=
    (countable_range f).isSeparable.span
  have hd : Dense (Submodule.span ℂ (range f) : Set CircleL1) := by
    rw [dense_iff_closure_eq]
    change ((Submodule.span ℂ (range f)).topologicalClosure : Set CircleL1) = univ
    rw [span_fourierLp_closure_eq_top (by norm_num : (1 : ℝ≥0∞) ≠ ∞)]
    rfl
  have : SeparableSpace CircleL1 := hd.isSeparable_iff.mp hS
  exact hardyOneZero.mkQ_surjective.denseRange.separableSpace hardyOneZero.mkQL.continuous

private def coeffOne (k : ℤ) : CircleL1 →L[ℂ] ℂ :=
  (show CircleL1 →ₗ[ℂ] ℂ from
    { toFun := fun f => fourierCoeff (⇑f) k
      map_add' := by
        intro f g
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_add f g)) k,
          fourierCoeff.add ((Lp.memLp f).integrable (by simp))
            ((Lp.memLp g).integrable (by simp))]
        rfl
      map_smul' := by
        intro a f
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul a f)) k]
        exact fourierCoeff.const_smul _ a k }).mkContinuous 1 (by
          intro f
          change ‖fourierCoeff (⇑f) k‖ ≤ 1 * ‖f‖
          rw [one_mul, L1.norm_eq_integral_norm, fourierCoeff]
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          simp only [norm_smul, character_norm, one_mul])

private lemma coeffOne_apply (k : ℤ) (f : CircleL1) :
    coeffOne k f = fourierCoeff (⇑f) k := rfl

private lemma coeffOne_bound (k : ℤ) (f : CircleL1) : ‖coeffOne k f‖ ≤ ‖f‖ := by
  rw [coeffOne_apply, L1.norm_eq_integral_norm, fourierCoeff]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, character_norm, one_mul]

private lemma coeffOne_character (k j : ℤ) :
    coeffOne k (fourierLp 1 j) = Pi.single (M := fun _ : ℤ => ℂ) j 1 k := by
  rw [coeffOne_apply, congrFun (fourierCoeff_congr_ae (coeFn_fourierLp 1 j)) k,
    fourierCoeff_fourier]

private def negMode (n : ℕ) : ℤ := -((n : ℤ) + 1)

private def quotientCoeff (n : ℕ) : X →L[ℂ] ℂ :=
  hardyOneZero.liftQL (coeffOne (negMode n)) (by
    change _ ≤ (coeffOne (negMode n)).toLinearMap.ker
    refine Submodule.topologicalClosure_minimal _ ?_ (coeffOne (negMode n)).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change coeffOne (negMode n) (fourierLp 1 ((i : ℤ) + 1)) = 0
    have h : negMode n ≠ (i : ℤ) + 1 := by unfold negMode; omega
    simp [coeffOne_character, h])

private lemma quotientCoeff_apply (n : ℕ) (f : CircleL1) :
    quotientCoeff n (hardyOneZero.mkQL f) = coeffOne (negMode n) f := rfl

private lemma no_constant_coefficients (f : CircleL1) :
    ¬ ∀ n, coeffOne (negMode n) f = 1 := by
  let P : Submodule ℂ CircleL1 :=
    { carrier := {g | ∀ᶠ n in atTop, coeffOne (negMode n) g = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        filter_upwards [hx, hy] with n hx hy
        simp [map_add, hx, hy]
      smul_mem' := by
        intro a x hx
        filter_upwards [hx] with n hx
        simp [map_smul, hx] }
  let Q : Submodule ℂ CircleL1 := Submodule.span ℂ (range fun j : ℤ => fourierLp 1 j)
  have hP : Q ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change ∀ᶠ n : ℕ in atTop, coeffOne (negMode n) (fourierLp 1 j) = 0
    filter_upwards [eventually_gt_atTop j.natAbs] with n hn
    have h : negMode n ≠ j := by unfold negMode; omega
    simp [coeffOne_character, h]
  have hdQ : Dense (Q : Set CircleL1) := by
    have hQ : Q.topologicalClosure = ⊤ :=
      span_fourierLp_closure_eq_top (T := 1) (p := 1) (by norm_num)
    rw [dense_iff_closure_eq]
    change (Q.topologicalClosure : Set CircleL1) = univ
    rw [hQ]
    rfl
  have hd : Dense (P : Set CircleL1) := hdQ.mono (fun _ hg => hP hg)
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp (hd f) (1 / 2) (by norm_num)
  change ∀ᶠ n in atTop, coeffOne (negMode n) g = 0 at hg
  obtain ⟨n, hn⟩ := hg.exists
  intro hall
  have h := coeffOne_bound (negMode n) (f - g)
  rw [map_sub, hall n, hn, sub_zero, norm_one] at h
  rw [dist_eq_norm] at hfg
  linarith

private def circleBall (n : ℕ) : Set C₁ :=
  Metric.ball 0 (1 / ((n : ℝ) + 1))

private lemma circleBall_meas (n : ℕ) : MeasurableSet (circleBall n) :=
  Metric.isOpen_ball.measurableSet

private lemma circleBall_pos (n : ℕ) : 0 < circleMeasure.real (circleBall n) := by
  apply ENNReal.toReal_pos
  · exact Metric.measure_ball_pos circleMeasure _ (by positivity) |>.ne'
  · exact measure_ne_top _ _

private def averageDensity (n : ℕ) : CircleL1 :=
  indicatorConstLp 1 (circleBall_meas n) (measure_ne_top circleMeasure (circleBall n))
    ((circleMeasure.real (circleBall n))⁻¹ : ℝ)

private lemma averageDensity_norm (n : ℕ) : ‖averageDensity n‖ = 1 := by
  rw [averageDensity, norm_indicatorConstLp (by norm_num) (by simp)]
  simp [abs_of_pos (circleBall_pos n), (circleBall_pos n).ne']

private lemma averageDensity_coeff (k : ℤ) :
    Tendsto (fun n => coeffOne k (averageDensity n)) atTop (𝓝 1) := by
  have hform (n : ℕ) : coeffOne k (averageDensity n) =
      ((circleMeasure.real (circleBall n))⁻¹ : ℝ) •
        ∫ t in circleBall n, fourier (-k) t ∂circleMeasure := by
    have ha : ⇑(averageDensity n) =ᵐ[circleMeasure]
        (circleBall n).indicator (fun _ => (↑((circleMeasure.real (circleBall n))⁻¹ : ℝ) : ℂ)) :=
      indicatorConstLp_coeFn
    rw [coeffOne_apply, congrFun (fourierCoeff_congr_ae ha) k]
    rw [fourierCoeff, ← integral_smul]
    rw [← integral_indicator (circleBall_meas n)]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    by_cases ht : t ∈ circleBall n <;> simp [ht, Algebra.smul_def, mul_comm]
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hc := Metric.continuousAt_iff.mp ((fourier (T := 1) (-k)).continuous.continuousAt
    (x := (0 : C₁))) (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hcδ⟩ := hc
  have hrad := (tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 δ hδ
  filter_upwards [hrad] with n hn
  rw [hform, dist_eq_norm]
  have hconst : ((circleMeasure.real (circleBall n))⁻¹ : ℝ) •
      (∫ _ : C₁ in circleBall n, (1 : ℂ) ∂circleMeasure) = 1 := by
    simp [integral_const, (circleBall_pos n).ne']
  have hinteg : IntegrableOn (fun t : C₁ => fourier (-k) t) (circleBall n) circleMeasure :=
    (Continuous.integrable_of_hasCompactSupport (fourier (T := 1) (-k)).continuous
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hle := norm_setIntegral_le_of_norm_le_const (μ := circleMeasure)
    (f := fun t : C₁ => fourier (-k) t - 1) (measure_lt_top _ (circleBall n))
    (C := ε / 2) (fun t ht => by
      have hh := hcδ (lt_trans (Metric.mem_ball.mp ht) hn)
      simpa [dist_eq_norm, fourier_eval_zero] using hh.le)
  conv_lhs => rw [← hconst, ← smul_sub, ← integral_sub hinteg (integrable_const _)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (circleMeasure.real (circleBall n))⁻¹ *
        ((ε / 2) * circleMeasure.real (circleBall n)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ε / 2 := by field_simp [(circleBall_pos n).ne']
    _ < ε := by linarith

private lemma no_hilbert_embedding {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : X →L[ℂ] H)
    (C : ℝ) (hA : ∀ x, ‖x‖ ≤ C * ‖A x‖) : False := by
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hanti : AntilipschitzWith K A := A.antilipschitz_of_bound
    fun x => (hA x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hclosed := hanti.isClosed_range A.uniformContinuous
  have : CompleteSpace A.range := hclosed.completeSpace_coe
  let e := A.equivRange hanti.injective hclosed
  let u (n : ℕ) : WeakDual ℂ A.range :=
    StrongDual.toWeakDual (InnerProductSpace.toDual ℂ A.range
      (e (hardyOneZero.mkQL (averageDensity n))))
  have hub : ∀ n, u n ∈ (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ A.range) ‖A‖) := by
    intro n
    change dist (WeakDual.toStrongDual (u n)) (0 : StrongDual ℂ A.range) ≤ ‖A‖
    have hdist : dist (WeakDual.toStrongDual (u n)) (0 : StrongDual ℂ A.range) =
        ‖WeakDual.toStrongDual (u n)‖ := dist_zero_right (WeakDual.toStrongDual (u n))
    have hnorm : ‖WeakDual.toStrongDual (u n)‖ = ‖A (hardyOneZero.mkQL (averageDensity n))‖ := by
      change ‖InnerProductSpace.toDual ℂ A.range (e (hardyOneZero.mkQL (averageDensity n)))‖ = _
      rw [LinearIsometryEquiv.norm_map]
      rfl
    refine (hdist.trans hnorm).trans_le ((A.le_opNorm _).trans ?_)
    have hq : ‖hardyOneZero.mkQL (averageDensity n)‖ ≤ 1 :=
      (Submodule.Quotient.norm_mk_le hardyOneZero _).trans_eq (averageDensity_norm n)
    simpa using mul_le_mul_of_nonneg_left hq (norm_nonneg A)
  obtain ⟨z, _, hz⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℂ A.range) ‖A‖)
    |>.exists_mapClusterPt (f := atTop) (u := u)
      (le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hub)))
  let y : A.range := (InnerProductSpace.toDual ℂ A.range).symm (WeakDual.toStrongDual z)
  have hcoeff (n : ℕ) : quotientCoeff n (e.symm y) = 1 := by
    let l : StrongDual ℂ A.range := (quotientCoeff n).comp e.symm.toContinuousLinearMap
    let v : A.range := (InnerProductSpace.toDual ℂ A.range).symm l
    let eval (w : WeakDual ℂ A.range) := star (w v)
    have hcont : Continuous eval := continuous_star.comp (WeakDual.eval_continuous v)
    have hcalc (a : A.range) :
        eval (StrongDual.toWeakDual (InnerProductSpace.toDual ℂ A.range a)) = l a := by
      change star (InnerProductSpace.toDual ℂ A.range a v) = l a
      rw [InnerProductSpace.toDual_apply_apply]
      change starRingEnd ℂ (inner ℂ a v) = l a
      rw [inner_conj_symm]
      exact InnerProductSpace.toDual_symm_apply
    have hz' : MapClusterPt (eval z) atTop (eval ∘ u) := hz.continuousAt_comp hcont.continuousAt
    have ht : Tendsto (eval ∘ u) atTop (𝓝 1) := by
      refine (averageDensity_coeff (negMode n)).congr fun j => ?_
      change coeffOne (negMode n) (averageDensity j) =
        eval (StrongDual.toWeakDual (InnerProductSpace.toDual ℂ A.range
          (e (hardyOneZero.mkQL (averageDensity j)))))
      rw [hcalc]
      change _ = quotientCoeff n (e.symm (e (hardyOneZero.mkQL (averageDensity j))))
      rw [e.symm_apply_apply, quotientCoeff_apply]
    have he : eval z = 1 := by
      exact eq_of_nhds_neBot (hz'.clusterPt.mono ht).neBot
    have hzy : StrongDual.toWeakDual (InnerProductSpace.toDual ℂ A.range y) = z := by
      simp [y]
    change l y = 1
    rw [← hcalc, hzy, he]
  obtain ⟨f, hf⟩ := hardyOneZero.mkQ_surjective (e.symm y)
  exact no_constant_coefficients f fun n => by
    rw [← quotientCoeff_apply]
    exact hf ▸ hcoeff n

end OMA.HardyCounterexample

open OMA.S_mo_488192 OMA.HardyCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488192.main) := by
  intro h
  have := hardyQuotient_separable
  obtain ⟨T, hT⟩ := exists_hardy_embedding (CircleL1 ⧸ hardyOneZero)
  obtain ⟨H, hnorm, hip, hcomplete, A, B, hBA⟩ := h T
  apply no_hilbert_embedding A (2 * ‖B‖)
  intro x
  rw [mul_assoc]
  refine (hT x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have he := DFunLike.congr_fun hBA x
  rw [← he]
  exact B.le_opNorm (A x)
