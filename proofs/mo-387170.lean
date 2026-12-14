import OMAStatements.S_mo_387170

namespace OMA.P_mo_387170

open OMA.S_mo_387170 MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators

section SpectralCalculus

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Part 1: Basic properties of projection-valued spectral measures -/

private lemma proj_idem {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    {S : Set ℝ} (hS : MeasurableSet S) (x : H) : E S (E S x) = E S x := by
  have hidem := congrArg (· x) (hE.proj S hS).isIdempotentElem
  simpa [ContinuousLinearMap.mul_def] using hidem

private lemma proj_adjoint {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    {S : Set ℝ} (hS : MeasurableSet S) : (E S).adjoint = E S :=
  (hE.proj S hS).isSelfAdjoint

private lemma proj_inner_self {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    ⟪x, E S x⟫_ℂ = ((‖E S x‖ ^ 2 : ℝ) : ℂ) := by
  calc ⟪x, E S x⟫_ℂ
      = ⟪x, E S (E S x)⟫_ℂ := by rw [proj_idem hE hS]
    _ = ⟪(E S).adjoint x, E S x⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪E S x, E S x⟫_ℂ := by rw [proj_adjoint hE hS]
    _ = ((‖E S x‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          norm_cast

private lemma proj_inter_apply {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) (x : H) :
    E (S ∩ T) x = E S (E T x) := by
  have h := congrArg (· x) (hE.inter S T hS hT)
  simpa [ContinuousLinearMap.mul_def] using h

private lemma proj_disjoint_apply {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T) (x : H) :
    E S (E T x) = 0 := by
  rw [← proj_inter_apply hE hS hT, hST.inter_eq, hE.empty]
  rfl

private lemma proj_disjoint_inner {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T) (x y : H) :
    ⟪E S x, E T y⟫_ℂ = 0 := by
  calc ⟪E S x, E T y⟫_ℂ
      = ⟪(E S).adjoint x, E T y⟫_ℂ := by rw [proj_adjoint hE hS]
    _ = ⟪x, E S (E T y)⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_left]
    _ = 0 := by rw [proj_disjoint_apply hE hS hT hST, inner_zero_right]

private lemma proj_union_disjoint {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T) :
    E (S ∪ T) = E S + E T := by
  ext x
  let f : ℕ → Set ℝ := fun n => match n with | 0 => S | 1 => T | _ + 2 => ∅
  have hf : ∀ n, MeasurableSet (f n) := by
    intro n; match n with | 0 => exact hS | 1 => exact hT | _ + 2 => exact MeasurableSet.empty
  have hdisj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, 1 => exact hST
    | 1, 0 => exact hST.symm
    | 1, 1 => exact absurd rfl hij
    | 0, _ + 2 => exact Set.disjoint_empty _
    | 1, _ + 2 => exact Set.disjoint_empty _
    | _ + 2, 0 => exact Set.empty_disjoint _
    | _ + 2, 1 => exact Set.empty_disjoint _
    | _ + 2, _ + 2 => exact Set.empty_disjoint _
  have hU : (⋃ n, f n) = S ∪ T := by
    ext t; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      match n with
      | 0 => exact Or.inl hn
      | 1 => exact Or.inr hn
      | _ + 2 => exact False.elim hn
    · rintro (ht | ht)
      · exact ⟨0, ht⟩
      · exact ⟨1, ht⟩
  have hsum := hE.countAdd f hf hdisj x
  rw [hU] at hsum
  have hfin : HasSum (fun n => E (f n) x) (E S x + E T x) := by
    have h0 : ∀ n ∉ ({0, 1} : Finset ℕ), E (f n) x = 0 := by
      intro n hn
      match n with
      | 0 => simp at hn
      | 1 => simp at hn
      | _ + 2 => simp [f, hE.empty]
    have hs : HasSum (fun n => E (f n) x) (∑ n ∈ ({0, 1} : Finset ℕ), E (f n) x) :=
      hasSum_sum_of_ne_finset_zero h0
    simpa [f] using hs
  exact hsum.unique hfin

private lemma proj_compl {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    {S : Set ℝ} (hS : MeasurableSet S) : E Sᶜ = 1 - E S := by
  have h1 : E (S ∪ Sᶜ) = E S + E Sᶜ :=
    proj_union_disjoint hE hS hS.compl disjoint_compl_right
  rw [Set.union_compl_self, hE.univ] at h1
  ext x
  have hx : x = E S x + E Sᶜ x := by simpa using congrArg (· x) h1
  change E Sᶜ x = x - E S x
  exact eq_sub_of_add_eq' hx.symm

private lemma proj_biUnion_finset {ι : Type*} {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (s : Finset ι) {S : ι → Set ℝ} (hS : ∀ i ∈ s, MeasurableSet (S i))
    (hdisj : Set.Pairwise (s : Set ι) (Function.onFun Disjoint S)) :
    E (⋃ i ∈ s, S i) = ∑ i ∈ s, E (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hE.empty]
  | insert a s ha ih =>
    have hSa : MeasurableSet (S a) := hS a (Finset.mem_insert_self a s)
    have hSs : ∀ i ∈ s, MeasurableSet (S i) := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have hdisj_s : Set.Pairwise (s : Set ι) (Function.onFun Disjoint S) :=
      hdisj.mono (by intro i hi; exact Finset.mem_insert_of_mem hi)
    have hdisj_a : Disjoint (S a) (⋃ i ∈ s, S i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hU : (⋃ i ∈ insert a s, S i) = S a ∪ (⋃ i ∈ s, S i) := by
      ext t; simp
    rw [hU, proj_union_disjoint hE hSa (Finset.measurableSet_biUnion s hSs) hdisj_a,
      ih hSs hdisj_s, Finset.sum_insert ha]

private lemma spectralMeasure_apply {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (x : H) {S : Set ℝ} (hS : MeasurableSet S) :
    spectralMeasure hE x S = ENNReal.ofReal (‖E S x‖ ^ 2) := by
  unfold spectralMeasure
  rw [Measure.ofMeasurable_apply S hS]

private lemma spectralMeasure_univ {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E) (x : H) :
    spectralMeasure hE x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [spectralMeasure_apply hE x MeasurableSet.univ, hE.univ]
  rfl

private lemma spectralMeasure_isFiniteMeasure {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (x : H) : IsFiniteMeasure (spectralMeasure hE x) :=
  ⟨by rw [spectralMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

private lemma spectralMeasure_real_apply {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (x : H) {S : Set ℝ} (hS : MeasurableSet S) :
    (spectralMeasure hE x).real S = ‖E S x‖ ^ 2 := by
  rw [Measure.real, spectralMeasure_apply hE x hS, ENNReal.toReal_ofReal (sq_nonneg _)]

private lemma spectralMeasure_proj {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (x : H) {S : Set ℝ} (hS : MeasurableSet S) :
    spectralMeasure hE (E S x) = (spectralMeasure hE x).restrict S := by
  ext U hU
  rw [Measure.restrict_apply hU, spectralMeasure_apply hE (E S x) hU,
    spectralMeasure_apply hE x (hU.inter hS), proj_inter_apply hE hU hS]

private lemma spectralMeasure_restrict_eq_of_proj_eq {E : Set ℝ → (H →L[ℂ] H)}
    (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) {x y : H}
    (hxy : E S x = E S y) :
    (spectralMeasure hE x).restrict S = (spectralMeasure hE y).restrict S := by
  rw [← spectralMeasure_proj hE x hS, ← spectralMeasure_proj hE y hS, hxy]

private lemma proj_Icc_tendsto {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E) (x : H) :
    Tendsto (fun N : ℕ => E (Set.Icc (-(N : ℝ)) (N : ℝ)) x) atTop (𝓝 x) := by
  have : IsFiniteMeasure (spectralMeasure hE x) := spectralMeasure_isFiniteMeasure hE x
  let C : ℕ → Set ℝ := fun N => (Set.Icc (-(N : ℝ)) (N : ℝ))ᶜ
  have hCm : ∀ N, MeasurableSet (C N) := fun N => measurableSet_Icc.compl
  have hCanti : Antitone C := by
    intro m n hmn t ht hm
    apply ht
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hCempty : (⋂ N : ℕ, C N) = ∅ := by
    ext t; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_compl_iff, not_not, Set.mem_Icc]
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    refine ⟨N, ?_, ?_⟩
    · have := neg_abs_le t; linarith
    · have := le_abs_self t; linarith
  have htend : Tendsto (fun N => spectralMeasure hE x (C N)) atTop
      (𝓝 (spectralMeasure hE x (⋂ N, C N))) :=
    tendsto_measure_iInter_atTop (fun N => (hCm N).nullMeasurableSet) hCanti
      ⟨0, measure_ne_top _ _⟩
  rw [hCempty, measure_empty] at htend
  have htend_real : Tendsto (fun N : ℕ => (spectralMeasure hE x (C N)).toReal) atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend
  have hnorm_sq : ∀ N : ℕ, ‖E (Set.Icc (-(N : ℝ)) (N : ℝ)) x - x‖ ^ 2 =
      (spectralMeasure hE x (C N)).toReal := by
    intro N
    have h1 : E (Set.Icc (-(N : ℝ)) (N : ℝ)) x - x = -(E (C N) x) := by
      have hc : E (C N) x = x - E (Set.Icc (-(N : ℝ)) (N : ℝ)) x := by
        simpa [C] using congrArg (· x)
          (proj_compl hE (S := Set.Icc (-(N : ℝ)) (N : ℝ)) measurableSet_Icc)
      rw [hc]; abel
    rw [h1, norm_neg, ← spectralMeasure_real_apply hE x (hCm N), Measure.real]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun N : ℕ => ‖E (Set.Icc (-(N : ℝ)) (N : ℝ)) x - x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hnorm_sq] using htend_real
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
  exact hsqrt.congr (fun N => Real.sqrt_sq (norm_nonneg _))

/-! ### Part 2: Polarization form and bounded Borel functional calculus -/

private noncomputable def specForm {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (x y : H) (f : ℝ → ℂ) : ℂ :=
  (1 / 4 : ℂ) * ((∫ t, f t ∂spectralMeasure hE (x + y)) -
    (∫ t, f t ∂spectralMeasure hE (x - y)) -
    Complex.I * (∫ t, f t ∂spectralMeasure hE (x + Complex.I • y)) +
    Complex.I * (∫ t, f t ∂spectralMeasure hE (x - Complex.I • y)))

omit [CompleteSpace H] in
private lemma polarization_linear (A : H →ₗ.[ℂ] H) (x y : A.domain) :
    ⟪(x : H), A y⟫_ℂ =
      (1 / 4 : ℂ) * (⟪((x + y : A.domain) : H), A (x + y)⟫_ℂ -
        ⟪((x - y : A.domain) : H), A (x - y)⟫_ℂ -
        Complex.I * ⟪((x + Complex.I • y : A.domain) : H), A (x + Complex.I • y)⟫_ℂ +
        Complex.I * ⟪((x - Complex.I • y : A.domain) : H), A (x - Complex.I • y)⟫_ℂ) := by
  change ⟪(x : H), A.toFun y⟫_ℂ =
    (1 / 4 : ℂ) * (⟪((x + y : A.domain) : H), A.toFun (x + y)⟫_ℂ -
      ⟪((x - y : A.domain) : H), A.toFun (x - y)⟫_ℂ -
      Complex.I * ⟪((x + Complex.I • y : A.domain) : H), A.toFun (x + Complex.I • y)⟫_ℂ +
      Complex.I * ⟪((x - Complex.I • y : A.domain) : H), A.toFun (x - Complex.I • y)⟫_ℂ)
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

omit [CompleteSpace H] in
private lemma polarization_clm (T : H →L[ℂ] H) (x y : H) :
    ⟪x, T y⟫_ℂ =
      (1 / 4 : ℂ) * (⟪x + y, T (x + y)⟫_ℂ -
        ⟪x - y, T (x - y)⟫_ℂ -
        Complex.I * ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ +
        Complex.I * ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ) := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma integral_indicator_one_complex {μ : Measure ℝ} [IsFiniteMeasure μ]
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ t, S.indicator (fun _ => (1 : ℂ)) t ∂μ) = (μ.real S : ℂ) := by
  rw [integral_indicator hS, integral_const, Complex.real_smul, mul_one,
    Measure.real, Measure.restrict_apply_univ, Measure.real]

private lemma specForm_indicator_one {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (x y : H) {S : Set ℝ} (hS : MeasurableSet S) :
    specForm hE x y (S.indicator (fun _ => (1 : ℂ))) = ⟪x, E S y⟫_ℂ := by
  have := spectralMeasure_isFiniteMeasure hE (x + y)
  have := spectralMeasure_isFiniteMeasure hE (x - y)
  have := spectralMeasure_isFiniteMeasure hE (x + Complex.I • y)
  have := spectralMeasure_isFiniteMeasure hE (x - Complex.I • y)
  unfold specForm
  simp only [integral_indicator_one_complex hS, spectralMeasure_real_apply hE _ hS,
    ← proj_inner_self hE hS]
  exact (polarization_clm (E S) x y).symm

/-- A finite Borel partition of `ℝ` equipped with complex constant values. -/
private structure PartSimple where
  m : ℕ
  sets : Fin m → Set ℝ
  vals : Fin m → ℂ
  meas : ∀ i, MeasurableSet (sets i)
  disj : Pairwise (Function.onFun Disjoint sets)
  cover : (⋃ i, sets i) = Set.univ

private noncomputable def PartSimple.eval (p : PartSimple) (t : ℝ) : ℂ :=
  ∑ i : Fin p.m, (p.sets i).indicator (fun _ => p.vals i) t

private noncomputable def PartSimple.op (E : Set ℝ → (H →L[ℂ] H)) (p : PartSimple) : H →L[ℂ] H :=
  ∑ i : Fin p.m, p.vals i • E (p.sets i)

private lemma PartSimple.eval_of_mem (p : PartSimple) {i : Fin p.m} {t : ℝ} (ht : t ∈ p.sets i) :
    p.eval t = p.vals i := by
  unfold PartSimple.eval
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem ht]
  · intro j _ hji
    have hnot : t ∉ p.sets j := Set.disjoint_left.mp (p.disj hji.symm) ht
    simp [Set.indicator_of_notMem hnot]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma PartSimple.exists_mem (p : PartSimple) (t : ℝ) : ∃ i : Fin p.m, t ∈ p.sets i := by
  have ht : t ∈ ⋃ i, p.sets i := by rw [p.cover]; trivial
  exact Set.mem_iUnion.mp ht

private lemma PartSimple.measurable_eval (p : PartSimple) : Measurable p.eval := by
  unfold PartSimple.eval
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (p.meas i)

omit [CompleteSpace H] in
private lemma PartSimple.op_apply (E : Set ℝ → (H →L[ℂ] H)) (p : PartSimple) (x : H) :
    p.op E x = ∑ i : Fin p.m, p.vals i • E (p.sets i) x := by
  unfold PartSimple.op
  simp

private lemma PartSimple.sum_proj_eq_one {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p : PartSimple) : (∑ i : Fin p.m, E (p.sets i)) = 1 := by
  have h := proj_biUnion_finset hE Finset.univ (fun i _ => p.meas i)
    (fun i _ j _ hij => p.disj hij)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin p.m)), p.sets i) = Set.univ := by
    simpa using p.cover
  rw [hU, hE.univ] at h
  exact h.symm

private lemma PartSimple.sum_norm_sq_proj {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p : PartSimple) (x : H) : ∑ i : Fin p.m, ‖E (p.sets i) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h1 : (∑ i : Fin p.m, E (p.sets i) x) = x := by
    have := congrArg (· x) (p.sum_proj_eq_one hE)
    simpa using this
  have h2 : ⟪x, x⟫_ℂ = ∑ i : Fin p.m, ((‖E (p.sets i) x‖ ^ 2 : ℝ) : ℂ) := by
    calc ⟪x, x⟫_ℂ
        = ⟪x, ∑ i : Fin p.m, E (p.sets i) x⟫_ℂ := by rw [h1]
      _ = ∑ i : Fin p.m, ⟪x, E (p.sets i) x⟫_ℂ := inner_sum _ _ _
      _ = ∑ i : Fin p.m, ((‖E (p.sets i) x‖ ^ 2 : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun i _ => proj_inner_self hE (p.meas i) x
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h2
  exact Complex.ofReal_injective (by push_cast at h2 ⊢; exact h2.symm)

private lemma PartSimple.norm_sq_op_apply {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p : PartSimple) (x : H) :
    ‖p.op E x‖ ^ 2 = ∑ i : Fin p.m, ‖p.vals i‖ ^ 2 * ‖E (p.sets i) x‖ ^ 2 := by
  rw [PartSimple.op_apply]
  have hinner : ⟪∑ i : Fin p.m, p.vals i • E (p.sets i) x,
      ∑ j : Fin p.m, p.vals j • E (p.sets j) x⟫_ℂ =
      ∑ i : Fin p.m, ((‖p.vals i‖ ^ 2 * ‖E (p.sets i) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      rw [← mul_assoc, Complex.conj_mul']
      push_cast; rfl
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right,
        proj_disjoint_inner hE (p.meas i) (p.meas j) (p.disj hji.symm)]
      simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinner
  exact Complex.ofReal_injective (by push_cast at hinner ⊢; exact hinner)

private lemma PartSimple.norm_op_le {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p : PartSimple) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ t, ‖p.eval t‖ ≤ M) :
    ‖p.op E‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  have hsq : ‖p.op E x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [p.norm_sq_op_apply hE, mul_pow, ← p.sum_norm_sq_proj hE, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hne : (p.sets i).Nonempty
    · obtain ⟨t, ht⟩ := hne
      have hvi : ‖p.vals i‖ ≤ M := by rw [← p.eval_of_mem ht]; exact hbd t
      have hvi2 : ‖p.vals i‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (p.vals i)]
      exact mul_le_mul_of_nonneg_right hvi2 (sq_nonneg _)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, hE.empty]
      simp
  nlinarith [norm_nonneg (p.op E x), mul_nonneg hM (norm_nonneg x)]

private lemma PartSimple.inner_self_eq {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p : PartSimple) (x : H) :
    ⟪x, p.op E x⟫_ℂ = ∫ t, p.eval t ∂spectralMeasure hE x := by
  have := spectralMeasure_isFiniteMeasure hE x
  rw [p.op_apply, inner_sum]
  unfold PartSimple.eval
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, proj_inner_self hE (p.meas i),
      integral_indicator (p.meas i), integral_const, Complex.real_smul,
      Measure.real, Measure.restrict_apply_univ, ← Measure.real,
      spectralMeasure_real_apply hE x (p.meas i), mul_comm]
  · intro i _
    exact (integrable_const (p.vals i)).indicator (p.meas i)

private lemma PartSimple.inner_eq_specForm {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p : PartSimple) (x y : H) :
    ⟪x, p.op E y⟫_ℂ = specForm hE x y p.eval := by
  rw [polarization_clm (p.op E) x y]
  simp only [p.inner_self_eq hE]
  rfl

private lemma PartSimple.norm_sq_eq_integral {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p : PartSimple) (x : H) :
    ‖p.op E x‖ ^ 2 = ∫ t, ‖p.eval t‖ ^ 2 ∂spectralMeasure hE x := by
  have := spectralMeasure_isFiniteMeasure hE x
  rw [p.norm_sq_op_apply hE]
  have hfun : (fun t => ‖p.eval t‖ ^ 2) =
      fun t => ∑ i : Fin p.m, (p.sets i).indicator (fun _ => ‖p.vals i‖ ^ 2) t := by
    ext t
    obtain ⟨i, hi⟩ := p.exists_mem t
    rw [p.eval_of_mem hi, Finset.sum_eq_single i]
    · simp [Set.indicator_of_mem hi]
    · intro j _ hji
      have hnot : t ∉ p.sets j := Set.disjoint_left.mp (p.disj hji.symm) hi
      simp [Set.indicator_of_notMem hnot]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator (p.meas i), integral_const, smul_eq_mul,
      Measure.real, Measure.restrict_apply_univ, ← Measure.real,
      spectralMeasure_real_apply hE x (p.meas i), mul_comm]
  · intro i _
    exact (integrable_const (‖p.vals i‖ ^ 2)).indicator (p.meas i)

private def PartSimple.combine (p q : PartSimple) (opC : ℂ → ℂ → ℂ) : PartSimple where
  m := p.m * q.m
  sets := fun k => p.sets (finProdFinEquiv.symm k).1 ∩ q.sets (finProdFinEquiv.symm k).2
  vals := fun k => opC (p.vals (finProdFinEquiv.symm k).1) (q.vals (finProdFinEquiv.symm k).2)
  meas := fun k => (p.meas _).inter (q.meas _)
  disj := by
    intro k₁ k₂ hk
    have hne : finProdFinEquiv.symm k₁ ≠ finProdFinEquiv.symm k₂ :=
      fun h => hk (finProdFinEquiv.symm.injective h)
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro t ⟨hp1, hq1⟩ ⟨hp2, hq2⟩
    apply hne
    apply Prod.ext
    · by_contra h1; exact Set.disjoint_left.mp (p.disj h1) hp1 hp2
    · by_contra h2; exact Set.disjoint_left.mp (q.disj h2) hq1 hq2
  cover := by
    ext t; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := p.exists_mem t
    obtain ⟨j, hj⟩ := q.exists_mem t
    exact ⟨finProdFinEquiv (i, j), by simpa using hi, by simpa using hj⟩

private lemma PartSimple.combine_eval (p q : PartSimple) (opC : ℂ → ℂ → ℂ) (t : ℝ) :
    (p.combine q opC).eval t = opC (p.eval t) (q.eval t) := by
  obtain ⟨i, hi⟩ := p.exists_mem t
  obtain ⟨j, hj⟩ := q.exists_mem t
  have hmem : t ∈ (p.combine q opC).sets (finProdFinEquiv (i, j)) := by
    simp [PartSimple.combine, hi, hj]
  rw [(p.combine q opC).eval_of_mem hmem, p.eval_of_mem hi, q.eval_of_mem hj]
  simp [PartSimple.combine]

private lemma PartSimple.op_combine_add {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p q : PartSimple) : (p.combine q (· + ·)).op E = p.op E + q.op E := by
  unfold PartSimple.op PartSimple.combine
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum]
    have hq : (∑ j : Fin q.m, E (p.sets i ∩ q.sets j)) = E (p.sets i) := by
      have h1 : ∀ j : Fin q.m, E (p.sets i ∩ q.sets j) = E (p.sets i) * E (q.sets j) :=
        fun j => hE.inter _ _ (p.meas i) (q.meas j)
      simp_rw [h1, ← Finset.mul_sum, q.sum_proj_eq_one hE, mul_one]
    rw [hq]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    have hp : (∑ i : Fin p.m, E (p.sets i ∩ q.sets j)) = E (q.sets j) := by
      have h1 : ∀ i : Fin p.m, E (p.sets i ∩ q.sets j) = E (p.sets i) * E (q.sets j) :=
        fun i => hE.inter _ _ (p.meas i) (q.meas j)
      simp_rw [h1, ← Finset.sum_mul, p.sum_proj_eq_one hE, one_mul]
    rw [hp]

private lemma PartSimple.op_combine_sub {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p q : PartSimple) : (p.combine q (· - ·)).op E = p.op E - q.op E := by
  unfold PartSimple.op PartSimple.combine
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, sub_smul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum]
    have hq : (∑ j : Fin q.m, E (p.sets i ∩ q.sets j)) = E (p.sets i) := by
      have h1 : ∀ j : Fin q.m, E (p.sets i ∩ q.sets j) = E (p.sets i) * E (q.sets j) :=
        fun j => hE.inter _ _ (p.meas i) (q.meas j)
      simp_rw [h1, ← Finset.mul_sum, q.sum_proj_eq_one hE, mul_one]
    rw [hq]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    have hp : (∑ i : Fin p.m, E (p.sets i ∩ q.sets j)) = E (q.sets j) := by
      have h1 : ∀ i : Fin p.m, E (p.sets i ∩ q.sets j) = E (p.sets i) * E (q.sets j) :=
        fun i => hE.inter _ _ (p.meas i) (q.meas j)
      simp_rw [h1, ← Finset.sum_mul, p.sum_proj_eq_one hE, one_mul]
    rw [hp]

private lemma PartSimple.op_combine_mul {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p q : PartSimple) : (p.combine q (· * ·)).op E = p.op E * q.op E := by
  unfold PartSimple.op PartSimple.combine
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply, hE.inter _ _ (p.meas i) (q.meas j),
    smul_mul_smul_comm]

private def PartSimple.smulC (c : ℂ) (p : PartSimple) : PartSimple where
  m := p.m
  sets := p.sets
  vals := fun i => c * p.vals i
  meas := p.meas
  disj := p.disj
  cover := p.cover

private lemma PartSimple.smulC_eval (c : ℂ) (p : PartSimple) (t : ℝ) :
    (p.smulC c).eval t = c * p.eval t := by
  obtain ⟨i, hi⟩ := p.exists_mem t
  rw [(p.smulC c).eval_of_mem hi, p.eval_of_mem hi]; rfl

omit [CompleteSpace H] in
private lemma PartSimple.op_smulC (E : Set ℝ → (H →L[ℂ] H)) (c : ℂ) (p : PartSimple) :
    (p.smulC c).op E = c • p.op E := by
  unfold PartSimple.op PartSimple.smulC
  simp [Finset.smul_sum, mul_smul]

private def PartSimple.conjC (p : PartSimple) : PartSimple where
  m := p.m
  sets := p.sets
  vals := fun i => star (p.vals i)
  meas := p.meas
  disj := p.disj
  cover := p.cover

private lemma PartSimple.conjC_eval (p : PartSimple) (t : ℝ) :
    p.conjC.eval t = star (p.eval t) := by
  obtain ⟨i, hi⟩ := p.exists_mem t
  rw [p.conjC.eval_of_mem hi, p.eval_of_mem hi]; rfl

private lemma PartSimple.op_conjC {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p : PartSimple) : p.conjC.op E = (p.op E).adjoint := by
  unfold PartSimple.op PartSimple.conjC
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, proj_adjoint hE (p.meas i)]
  rfl

private def PartSimple.ofIndicator {S : Set ℝ} (hS : MeasurableSet S) : PartSimple where
  m := 2
  sets := fun i => if i.val = 0 then S else Sᶜ
  vals := fun i => if i.val = 0 then 1 else 0
  meas := fun i => by
    fin_cases i
    · simpa using hS
    · simpa using hS.compl
  disj := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hij
  cover := by
    ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases ht : t ∈ S
    · exact ⟨⟨0, by decide⟩, by simp [ht]⟩
    · exact ⟨⟨1, by decide⟩, by simp [ht]⟩

private lemma PartSimple.ofIndicator_eval {S : Set ℝ} (hS : MeasurableSet S) (t : ℝ) :
    (PartSimple.ofIndicator hS).eval t = S.indicator (fun _ => (1 : ℂ)) t := by
  by_cases ht : t ∈ S
  · have hmem : t ∈ (PartSimple.ofIndicator hS).sets ⟨0, Nat.zero_lt_two⟩ := by
      simp [PartSimple.ofIndicator, ht]
    rw [(PartSimple.ofIndicator hS).eval_of_mem hmem, Set.indicator_of_mem ht]
    simp [PartSimple.ofIndicator]
  · have hmem : t ∈ (PartSimple.ofIndicator hS).sets ⟨1, Nat.one_lt_two⟩ := by
      simp [PartSimple.ofIndicator, ht]
    rw [(PartSimple.ofIndicator hS).eval_of_mem hmem, Set.indicator_of_notMem ht]
    simp [PartSimple.ofIndicator]

omit [CompleteSpace H] in
private lemma PartSimple.ofIndicator_op (E : Set ℝ → (H →L[ℂ] H)) {S : Set ℝ}
    (hS : MeasurableSet S) : (PartSimple.ofIndicator hS).op E = E S := by
  unfold PartSimple.op PartSimple.ofIndicator
  rw [Fin.sum_univ_two]
  simp

private lemma PartSimple.norm_op_sub_le {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (p q : PartSimple) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ t, ‖p.eval t - q.eval t‖ ≤ M) :
    ‖p.op E - q.op E‖ ≤ M := by
  rw [← PartSimple.op_combine_sub hE p q]
  exact (p.combine q (· - ·)).norm_op_le hE hM (fun t => by simpa [PartSimple.combine_eval] using hbd t)

/-- Uniform approximation of any bounded measurable function `ℝ → ℂ` by partition-simple functions. -/
private lemma exists_partSimple_approx {f : ℝ → ℂ} (hf : Measurable f)
    {M : ℝ} (hbd : ∀ t, ‖f t‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : PartSimple, ∀ t, ‖p.eval t - f t‖ ≤ ε := by
  let L : ℕ := Nat.ceil (max M 0) + 1
  let N : ℕ := Nat.ceil (2 / ε) + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hM_le_L : M ≤ (L : ℝ) := by
    have h1 : M ≤ max M 0 := le_max_left _ _
    have h2 : max M 0 ≤ (Nat.ceil (max M 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max M 0) : ℝ) ≤ (L : ℝ) := by simp [L]
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2N : (2 : ℝ) / (N : ℝ) ≤ ε := by
    have h1 : 2 / ε ≤ (N : ℝ) := by
      have := Nat.le_ceil (2 / ε)
      have h2 : (Nat.ceil (2 / ε) : ℝ) ≤ (N : ℝ) := by simp [N]
      linarith
    rw [div_le_iff₀ hN_pos]
    have := (div_le_iff₀ hε).mp h1
    linarith
  let K : ℕ := 2 * L * N + 1
  let q : ℝ → Fin K := fun u =>
    ⟨min (2 * L * N) (Int.toNat ⌊(u + (L : ℝ)) * (N : ℝ)⌋),
      Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  have hq_meas : Measurable q := by
    have h1 : Measurable (fun u : ℝ => (u + (L : ℝ)) * (N : ℝ)) :=
      (measurable_id.add measurable_const).mul measurable_const
    have h2 : Measurable (fun u : ℝ => Int.toNat ⌊(u + (L : ℝ)) * (N : ℝ)⌋) :=
      (measurable_from_top (f := Int.toNat)).comp (Int.measurable_floor.comp h1)
    let toFin : ℕ → Fin K := fun k => ⟨min (2 * L * N) k, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    exact (measurable_from_top (f := toFin)).comp h2
  have hq_err : ∀ u : ℝ, |u| ≤ (L : ℝ) → |((q u).val : ℝ) / (N : ℝ) - (L : ℝ) - u| ≤ 1 / (N : ℝ) := by
    intro u hu
    have hu1 : -(L : ℝ) ≤ u := (abs_le.mp hu).1
    have hu2 : u ≤ (L : ℝ) := (abs_le.mp hu).2
    have hnonneg : (0 : ℝ) ≤ (u + (L : ℝ)) * (N : ℝ) := by nlinarith
    have hle_top : (u + (L : ℝ)) * (N : ℝ) ≤ ((2 * L * N : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hfl_nonneg : (0 : ℤ) ≤ ⌊(u + (L : ℝ)) * (N : ℝ)⌋ := Int.floor_nonneg.mpr hnonneg
    have hfl_le : ⌊(u + (L : ℝ)) * (N : ℝ)⌋ ≤ ((2 * L * N : ℕ) : ℤ) :=
      Int.floor_le_iff.mpr (by push_cast at hle_top ⊢; linarith)
    have htoNat : (Int.toNat ⌊(u + (L : ℝ)) * (N : ℝ)⌋ : ℤ) = ⌊(u + (L : ℝ)) * (N : ℝ)⌋ :=
      Int.toNat_of_nonneg hfl_nonneg
    have hmin_eq : min (2 * L * N) (Int.toNat ⌊(u + (L : ℝ)) * (N : ℝ)⌋) =
        Int.toNat ⌊(u + (L : ℝ)) * (N : ℝ)⌋ :=
      min_eq_right (by omega)
    have hq_cast : ((q u).val : ℝ) = (⌊(u + (L : ℝ)) * (N : ℝ)⌋ : ℝ) := by
      change ((min (2 * L * N) (Int.toNat ⌊(u + (L : ℝ)) * (N : ℝ)⌋) : ℕ) : ℝ) = _
      rw [hmin_eq]
      exact_mod_cast htoNat
    rw [hq_cast]
    have h1 := Int.floor_le ((u + (L : ℝ)) * (N : ℝ))
    have h2 := Int.lt_floor_add_one ((u + (L : ℝ)) * (N : ℝ))
    rw [abs_le]
    constructor
    · have h3 : ((u + (L : ℝ)) * (N : ℝ) - 1) / (N : ℝ) ≤ (⌊(u + (L : ℝ)) * (N : ℝ)⌋ : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hN_pos.le
      have h4 : ((u + (L : ℝ)) * (N : ℝ) - 1) / (N : ℝ) = u + (L : ℝ) - 1 / (N : ℝ) := by
        field_simp [hN_pos.ne']
      linarith
    · have h3 : (⌊(u + (L : ℝ)) * (N : ℝ)⌋ : ℝ) / (N : ℝ) ≤ ((u + (L : ℝ)) * (N : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right h1 hN_pos.le
      have h4 : ((u + (L : ℝ)) * (N : ℝ)) / (N : ℝ) = u + (L : ℝ) := by
        field_simp [hN_pos.ne']
      have h5 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
  let idx : ℝ → Fin (K * K) := fun t => finProdFinEquiv (q (f t).re, q (f t).im)
  have hidx_meas : Measurable idx :=
    (measurable_of_countable (finProdFinEquiv : Fin K × Fin K → Fin (K * K))).comp
      ((hq_meas.comp (Complex.continuous_re.measurable.comp hf)).prodMk
        (hq_meas.comp (Complex.continuous_im.measurable.comp hf)))
  let val : Fin (K * K) → ℂ := fun k =>
    let ab := finProdFinEquiv.symm k
    ⟨(ab.1.val : ℝ) / (N : ℝ) - (L : ℝ), (ab.2.val : ℝ) / (N : ℝ) - (L : ℝ)⟩
  let p : PartSimple := {
    m := K * K
    sets := fun k => idx ⁻¹' {k}
    vals := val
    meas := fun k => hidx_meas (MeasurableSet.singleton k)
    disj := by
      intro k₁ k₂ hk
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro t ht1 ht2
      exact hk ((Set.mem_singleton_iff.mp ht1).symm.trans (Set.mem_singleton_iff.mp ht2))
    cover := by
      ext t; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      exact ⟨idx t, rfl⟩
  }
  refine ⟨p, fun t => ?_⟩
  have hmem : t ∈ p.sets (idx t) := rfl
  rw [p.eval_of_mem hmem]
  have hre_bd : |(f t).re| ≤ (L : ℝ) := le_trans (Complex.abs_re_le_norm (f t)) (le_trans (hbd t) hM_le_L)
  have him_bd : |(f t).im| ≤ (L : ℝ) := le_trans (Complex.abs_im_le_norm (f t)) (le_trans (hbd t) hM_le_L)
  have hre_err := hq_err (f t).re hre_bd
  have him_err := hq_err (f t).im him_bd
  have hre_eq : (p.vals (idx t) - f t).re = ((q (f t).re).val : ℝ) / (N : ℝ) - (L : ℝ) - (f t).re := by
    simp only [Complex.sub_re, p, val, idx, Equiv.symm_apply_apply]
  have him_eq : (p.vals (idx t) - f t).im = ((q (f t).im).val : ℝ) / (N : ℝ) - (L : ℝ) - (f t).im := by
    simp only [Complex.sub_im, p, val, idx, Equiv.symm_apply_apply]
  calc ‖p.vals (idx t) - f t‖
      ≤ |(p.vals (idx t) - f t).re| + |(p.vals (idx t) - f t).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / (N : ℝ) + 1 / (N : ℝ) := by rw [hre_eq, him_eq]; linarith
    _ = 2 / (N : ℝ) := by ring
    _ ≤ ε := h2N

/-- A bounded Borel function `ℝ → ℂ`. -/
private structure BoundedBorel where
  fn : ℝ → ℂ
  meas : Measurable fn
  bdd : ∃ M : ℝ, ∀ t, ‖fn t‖ ≤ M

private lemma BoundedBorel.integrable {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f : BoundedBorel) (x : H) : Integrable f.fn (spectralMeasure hE x) := by
  have := spectralMeasure_isFiniteMeasure hE x
  obtain ⟨M, hM⟩ := f.bdd
  exact Integrable.of_bound f.meas.aestronglyMeasurable M (Eventually.of_forall hM)

private lemma BoundedBorel.integrable_norm_sq {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f : BoundedBorel) (x : H) :
    Integrable (fun t => ‖f.fn t‖ ^ 2) (spectralMeasure hE x) := by
  have := spectralMeasure_isFiniteMeasure hE x
  obtain ⟨M, hM⟩ := f.bdd
  refine Integrable.of_bound ((f.meas.norm.pow_const 2).aestronglyMeasurable) (max M 0 ^ 2)
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖f.fn t‖ ≤ max M 0 := le_trans (hM t) (le_max_left _ _)
  nlinarith [norm_nonneg (f.fn t), le_max_right M 0]

private noncomputable def BoundedBorel.approxSeq (f : BoundedBorel) (n : ℕ) : PartSimple :=
  Classical.choose (exists_partSimple_approx f.meas (Classical.choose_spec f.bdd)
    (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))

private lemma BoundedBorel.approxSeq_spec (f : BoundedBorel) (n : ℕ) (t : ℝ) :
    ‖(f.approxSeq n).eval t - f.fn t‖ ≤ 1 / ((n : ℝ) + 1) :=
  Classical.choose_spec (exists_partSimple_approx f.meas (Classical.choose_spec f.bdd)
    (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) t

private noncomputable def funcCalc {E : Set ℝ → (H →L[ℂ] H)} (_hE : IsSpectralMeasure E)
    (f : BoundedBorel) : H →L[ℂ] H :=
  Filter.atTop.limUnder (fun n => (f.approxSeq n).op E)

private lemma funcCalc_cauchy {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f : BoundedBorel) : CauchySeq (fun n => (f.approxSeq n).op E) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hbd : ∀ t, ‖(f.approxSeq m).eval t - (f.approxSeq n).eval t‖ ≤
      1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
    intro t
    have h1 := f.approxSeq_spec m t
    have h2 := f.approxSeq_spec n t
    calc ‖(f.approxSeq m).eval t - (f.approxSeq n).eval t‖
        = ‖((f.approxSeq m).eval t - f.fn t) - ((f.approxSeq n).eval t - f.fn t)‖ := by ring_nf
      _ ≤ ‖(f.approxSeq m).eval t - f.fn t‖ + ‖(f.approxSeq n).eval t - f.fn t‖ := norm_sub_le _ _
      _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_le_add h1 h2
  have hop := PartSimple.norm_op_sub_le hE (f.approxSeq m) (f.approxSeq n) (by positivity) hbd
  have h1m : 1 / ((m : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ hm_pos]
    have hN' : 2 / ε < (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have := (div_lt_iff₀ hε).mp hN'
    linarith
  have h1n : 1 / ((n : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have hN' : 2 / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have := (div_lt_iff₀ hε).mp hN'
    linarith
  linarith

private lemma funcCalc_tendsto_approx {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f : BoundedBorel) :
    Tendsto (fun n => (f.approxSeq n).op E) atTop (𝓝 (funcCalc hE f)) :=
  (funcCalc_cauchy hE f).tendsto_limUnder

private lemma funcCalc_tendsto_of_unif {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f : BoundedBorel) (q : ℕ → PartSimple)
    (hq : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t, ‖(q n).eval t - f.fn t‖ ≤ ε) :
    Tendsto (fun n => (q n).op E) atTop (𝓝 (funcCalc hE f)) := by
  have hdiff : Tendsto (fun n => (q n).op E - (f.approxSeq n).op E) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hq (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / ε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [dist_zero_right]
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : 1 / ((n : ℝ) + 1) < ε / 3 := by
      rw [div_lt_iff₀ hn_pos]
      have h3 : 3 / ε < (n : ℝ) + 1 := by linarith
      have := (div_lt_iff₀ hε).mp h3
      linarith
    have hbd : ∀ t, ‖(q n).eval t - (f.approxSeq n).eval t‖ ≤ ε / 3 + 1 / ((n : ℝ) + 1) := by
      intro t
      calc ‖(q n).eval t - (f.approxSeq n).eval t‖
          = ‖((q n).eval t - f.fn t) - ((f.approxSeq n).eval t - f.fn t)‖ := by ring_nf
        _ ≤ ‖(q n).eval t - f.fn t‖ + ‖(f.approxSeq n).eval t - f.fn t‖ := norm_sub_le _ _
        _ ≤ ε / 3 + 1 / ((n : ℝ) + 1) := add_le_add (h1 t) (f.approxSeq_spec n t)
    have hop := PartSimple.norm_op_sub_le hE (q n) (f.approxSeq n) (by positivity) hbd
    linarith
  have hsum := hdiff.add (funcCalc_tendsto_approx hE f)
  simpa using hsum

private noncomputable def BoundedBorel.ofIndicator {S : Set ℝ} (hS : MeasurableSet S) : BoundedBorel where
  fn := S.indicator (fun _ => (1 : ℂ))
  meas := measurable_const.indicator hS
  bdd := ⟨1, fun t => by by_cases ht : t ∈ S <;> simp [ht]⟩

private lemma funcCalc_indicator {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    {S : Set ℝ} (hS : MeasurableSet S) :
    funcCalc hE (BoundedBorel.ofIndicator hS) = E S := by
  have ht := funcCalc_tendsto_of_unif hE (BoundedBorel.ofIndicator hS)
    (fun _ => PartSimple.ofIndicator hS)
    (fun ε hε => ⟨0, fun _ _ t => by
      simp [BoundedBorel.ofIndicator, PartSimple.ofIndicator_eval hS, hε.le]⟩)
  simp only [PartSimple.ofIndicator_op] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private def BoundedBorel.mul (f g : BoundedBorel) : BoundedBorel where
  fn := fun t => f.fn t * g.fn t
  meas := f.meas.mul g.meas
  bdd := by
    obtain ⟨M₁, hM₁⟩ := f.bdd
    obtain ⟨M₂, hM₂⟩ := g.bdd
    refine ⟨max M₁ 0 * max M₂ 0, fun t => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (le_trans (hM₁ t) (le_max_left _ _))
      (le_trans (hM₂ t) (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

private lemma funcCalc_mul {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f g : BoundedBorel) :
    funcCalc hE (f.mul g) = funcCalc hE f * funcCalc hE g := by
  obtain ⟨M₁, hM₁⟩ := f.bdd
  obtain ⟨M₂, hM₂⟩ := g.bdd
  let M : ℝ := max (max M₁ 0) (max M₂ 0) + 1
  have hM_pos : 0 < M := by positivity
  have hf_le : ∀ t, ‖f.fn t‖ ≤ M := fun t => by
    have := hM₁ t; linarith [le_max_left M₁ 0, le_max_left (max M₁ 0) (max M₂ 0)]
  have hg_le : ∀ t, ‖g.fn t‖ ≤ M := fun t => by
    have := hM₂ t; linarith [le_max_left M₂ 0, le_max_right (max M₁ 0) (max M₂ 0)]
  have hprod_t : Tendsto (fun n => ((f.approxSeq n).combine (g.approxSeq n) (· * ·)).op E)
      atTop (𝓝 (funcCalc hE (f.mul g))) := by
    refine funcCalc_tendsto_of_unif hE (f.mul g)
      (fun n => (f.approxSeq n).combine (g.approxSeq n) (· * ·)) ?_
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M + 1) / ε)
    refine ⟨N, fun n hn t => ?_⟩
    rw [PartSimple.combine_eval]
    have hfn := f.approxSeq_spec n t
    have hgn := g.approxSeq_spec n t
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hfn_bd : ‖(f.approxSeq n).eval t‖ ≤ M + 1 := by
      have : ‖(f.approxSeq n).eval t‖ ≤ ‖(f.approxSeq n).eval t - f.fn t‖ + ‖f.fn t‖ := by
        simpa [sub_eq_add_neg] using norm_add_le ((f.approxSeq n).eval t - f.fn t) (f.fn t)
      linarith [hf_le t]
    have hdiff : (f.approxSeq n).eval t * (g.approxSeq n).eval t - f.fn t * g.fn t =
        (f.approxSeq n).eval t * ((g.approxSeq n).eval t - g.fn t) +
        ((f.approxSeq n).eval t - f.fn t) * g.fn t := by ring
    have hbound : ‖(f.approxSeq n).eval t * (g.approxSeq n).eval t - f.fn t * g.fn t‖ ≤
        (2 * M + 1) * (1 / ((n : ℝ) + 1)) := by
      rw [hdiff]
      calc ‖(f.approxSeq n).eval t * ((g.approxSeq n).eval t - g.fn t) +
            ((f.approxSeq n).eval t - f.fn t) * g.fn t‖
          ≤ ‖(f.approxSeq n).eval t‖ * ‖(g.approxSeq n).eval t - g.fn t‖ +
            ‖(f.approxSeq n).eval t - f.fn t‖ * ‖g.fn t‖ := by
              simpa [norm_mul] using norm_add_le
                ((f.approxSeq n).eval t * ((g.approxSeq n).eval t - g.fn t))
                (((f.approxSeq n).eval t - f.fn t) * g.fn t)
        _ ≤ (M + 1) * (1 / ((n : ℝ) + 1)) + (1 / ((n : ℝ) + 1)) * M := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul hfn_bd hgn (norm_nonneg _) (by positivity)
              · exact mul_le_mul hfn (hg_le t) (norm_nonneg _) (by positivity)
        _ = (2 * M + 1) * (1 / ((n : ℝ) + 1)) := by ring
    have hstep : (2 * M + 1) * (1 / ((n : ℝ) + 1)) ≤ ε := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have hn' : (2 * M + 1) / ε < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      linarith [(div_lt_iff₀ hε).mp hn']
    exact le_trans hbound hstep
  have hmul_t : Tendsto (fun n => (f.approxSeq n).op E * (g.approxSeq n).op E)
      atTop (𝓝 (funcCalc hE f * funcCalc hE g)) :=
    (funcCalc_tendsto_approx hE f).mul (funcCalc_tendsto_approx hE g)
  simp_rw [PartSimple.op_combine_mul hE] at hprod_t
  exact tendsto_nhds_unique hprod_t hmul_t

private def BoundedBorel.sub (f g : BoundedBorel) : BoundedBorel where
  fn := fun t => f.fn t - g.fn t
  meas := f.meas.sub g.meas
  bdd := by
    obtain ⟨M₁, hM₁⟩ := f.bdd
    obtain ⟨M₂, hM₂⟩ := g.bdd
    exact ⟨M₁ + M₂, fun t => le_trans (norm_sub_le _ _) (add_le_add (hM₁ t) (hM₂ t))⟩

private lemma funcCalc_sub {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f g : BoundedBorel) :
    funcCalc hE (f.sub g) = funcCalc hE f - funcCalc hE g := by
  have h1 : Tendsto (fun n => ((f.approxSeq n).combine (g.approxSeq n) (· - ·)).op E)
      atTop (𝓝 (funcCalc hE (f.sub g))) := by
    refine funcCalc_tendsto_of_unif hE (f.sub g)
      (fun n => (f.approxSeq n).combine (g.approxSeq n) (· - ·)) ?_
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn t => ?_⟩
    rw [PartSimple.combine_eval]
    have hstep : 2 / ((n : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hlt' : 2 / ε < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      linarith [(div_lt_iff₀ hε).mp hlt']
    calc ‖(f.approxSeq n).eval t - (g.approxSeq n).eval t - (f.fn t - g.fn t)‖
        = ‖((f.approxSeq n).eval t - f.fn t) - ((g.approxSeq n).eval t - g.fn t)‖ := by ring_nf
      _ ≤ ‖(f.approxSeq n).eval t - f.fn t‖ + ‖(g.approxSeq n).eval t - g.fn t‖ := norm_sub_le _ _
      _ ≤ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) :=
          add_le_add (f.approxSeq_spec n t) (g.approxSeq_spec n t)
      _ = 2 / ((n : ℝ) + 1) := by ring
      _ ≤ ε := hstep
  simp_rw [PartSimple.op_combine_sub hE] at h1
  exact tendsto_nhds_unique h1 ((funcCalc_tendsto_approx hE f).sub (funcCalc_tendsto_approx hE g))

private def BoundedBorel.smul (c : ℂ) (f : BoundedBorel) : BoundedBorel where
  fn := fun t => c * f.fn t
  meas := measurable_const.mul f.meas
  bdd := by
    obtain ⟨M, hM⟩ := f.bdd
    exact ⟨‖c‖ * max M 0, fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (le_trans (hM t) (le_max_left _ _)) (norm_nonneg c)⟩

private lemma funcCalc_smul {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (c : ℂ) (f : BoundedBorel) :
    funcCalc hE (f.smul c) = c • funcCalc hE f := by
  have h1 : Tendsto (fun n => ((f.approxSeq n).smulC c).op E)
      atTop (𝓝 (funcCalc hE (f.smul c))) := by
    refine funcCalc_tendsto_of_unif hE (f.smul c) (fun n => (f.approxSeq n).smulC c) ?_
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((‖c‖ + 1) / ε)
    refine ⟨N, fun n hn t => ?_⟩
    rw [PartSimple.smulC_eval]
    change ‖c * (f.approxSeq n).eval t - c * f.fn t‖ ≤ ε
    rw [← mul_sub, norm_mul]
    have hstep : (‖c‖ + 1) / ((n : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hlt' : (‖c‖ + 1) / ε < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      linarith [(div_lt_iff₀ hε).mp hlt']
    calc ‖c‖ * ‖(f.approxSeq n).eval t - f.fn t‖
        ≤ (‖c‖ + 1) * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul (by linarith) (f.approxSeq_spec n t) (norm_nonneg _) (by positivity)
      _ = (‖c‖ + 1) / ((n : ℝ) + 1) := by ring
      _ ≤ ε := hstep
  simp_rw [PartSimple.op_smulC] at h1
  exact tendsto_nhds_unique h1 ((funcCalc_tendsto_approx hE f).const_smul c)

private def BoundedBorel.conj (f : BoundedBorel) : BoundedBorel where
  fn := fun t => star (f.fn t)
  meas := continuous_star.measurable.comp f.meas
  bdd := by
    obtain ⟨M, hM⟩ := f.bdd
    exact ⟨M, fun t => by simpa using hM t⟩

private lemma funcCalc_adjoint {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f : BoundedBorel) :
    (funcCalc hE f).adjoint = funcCalc hE f.conj := by
  have h1 : Tendsto (fun n => (f.approxSeq n).conjC.op E)
      atTop (𝓝 (funcCalc hE f.conj)) := by
    refine funcCalc_tendsto_of_unif hE f.conj (fun n => (f.approxSeq n).conjC) ?_
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn t => ?_⟩
    rw [PartSimple.conjC_eval]
    change ‖star ((f.approxSeq n).eval t) - star (f.fn t)‖ ≤ ε
    rw [← star_sub, norm_star]
    have hstep : 1 / ((n : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hlt' : 1 / ε < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      linarith [(div_lt_iff₀ hε).mp hlt']
    exact le_trans (f.approxSeq_spec n t) hstep
  simp_rw [PartSimple.op_conjC hE] at h1
  have hadj_t : Tendsto (fun n => ((f.approxSeq n).op E).adjoint)
      atTop (𝓝 (funcCalc hE f).adjoint) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto _).comp (funcCalc_tendsto_approx hE f)
  exact tendsto_nhds_unique hadj_t h1

private lemma funcCalc_congr {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    {f g : BoundedBorel} (hfg : ∀ t, f.fn t = g.fn t) :
    funcCalc hE f = funcCalc hE g := by
  have ht : Tendsto (fun n => (f.approxSeq n).op E) atTop (𝓝 (funcCalc hE g)) := by
    refine funcCalc_tendsto_of_unif hE g f.approxSeq ?_
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn t => ?_⟩
    rw [← hfg t]
    have hstep : 1 / ((n : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hlt' : 1 / ε < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      linarith [(div_lt_iff₀ hε).mp hlt']
    exact le_trans (f.approxSeq_spec n t) hstep
  exact tendsto_nhds_unique (funcCalc_tendsto_approx hE f) ht

private lemma funcCalc_inner_self {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f : BoundedBorel) (x : H) :
    ⟪x, funcCalc hE f x⟫_ℂ = ∫ t, f.fn t ∂spectralMeasure hE x := by
  have := spectralMeasure_isFiniteMeasure hE x
  obtain ⟨M, hM⟩ := f.bdd
  have h1 : Tendsto (fun n => ⟪x, (f.approxSeq n).op E x⟫_ℂ) atTop (𝓝 ⟪x, funcCalc hE f x⟫_ℂ) :=
    ((innerSL ℂ x).continuous.comp ((ContinuousLinearMap.apply ℂ H x).continuous)).tendsto _
      |>.comp (funcCalc_tendsto_approx hE f)
  simp_rw [PartSimple.inner_self_eq hE] at h1
  have h2 : Tendsto (fun n => ∫ t, (f.approxSeq n).eval t ∂spectralMeasure hE x)
      atTop (𝓝 (∫ t, f.fn t ∂spectralMeasure hE x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => max M 0 + 1)
      (fun n => (f.approxSeq n).measurable_eval.aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      refine Eventually.of_forall fun t => ?_
      have hsn := f.approxSeq_spec n t
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have htri : ‖(f.approxSeq n).eval t‖ ≤ ‖(f.approxSeq n).eval t - f.fn t‖ + ‖f.fn t‖ := by
        simpa [sub_eq_add_neg] using norm_add_le ((f.approxSeq n).eval t - f.fn t) (f.fn t)
      linarith [hM t, le_max_left M 0]
    · refine Eventually.of_forall fun t => ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have hstep : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hlt' : 1 / ε < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        linarith [(div_lt_iff₀ hε).mp hlt']
      exact lt_of_le_of_lt (f.approxSeq_spec n t) hstep
  exact tendsto_nhds_unique h1 h2

private lemma funcCalc_inner {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f : BoundedBorel) (x y : H) :
    ⟪x, funcCalc hE f y⟫_ℂ = specForm hE x y f.fn := by
  rw [polarization_clm (funcCalc hE f) x y]
  simp only [funcCalc_inner_self hE]
  rfl

private lemma funcCalc_norm_sq {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f : BoundedBorel) (x : H) :
    ‖funcCalc hE f x‖ ^ 2 = ∫ t, ‖f.fn t‖ ^ 2 ∂spectralMeasure hE x := by
  have := spectralMeasure_isFiniteMeasure hE x
  obtain ⟨M, hM⟩ := f.bdd
  have h1 : Tendsto (fun n => ‖(f.approxSeq n).op E x‖ ^ 2) atTop (𝓝 (‖funcCalc hE f x‖ ^ 2)) :=
    ((continuous_norm.pow 2).comp (ContinuousLinearMap.apply ℂ H x).continuous).tendsto _
      |>.comp (funcCalc_tendsto_approx hE f)
  simp_rw [PartSimple.norm_sq_eq_integral hE] at h1
  have h2 : Tendsto (fun n => ∫ t, ‖(f.approxSeq n).eval t‖ ^ 2 ∂spectralMeasure hE x)
      atTop (𝓝 (∫ t, ‖f.fn t‖ ^ 2 ∂spectralMeasure hE x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (max M 0 + 1) ^ 2)
      (fun n => ((f.approxSeq n).measurable_eval.norm.pow_const 2).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsn := f.approxSeq_spec n t
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have htri : ‖(f.approxSeq n).eval t‖ ≤ ‖(f.approxSeq n).eval t - f.fn t‖ + ‖f.fn t‖ := by
        simpa [sub_eq_add_neg] using norm_add_le ((f.approxSeq n).eval t - f.fn t) (f.fn t)
      have hle : ‖(f.approxSeq n).eval t‖ ≤ max M 0 + 1 := by linarith [hM t, le_max_left M 0]
      nlinarith [norm_nonneg ((f.approxSeq n).eval t), le_max_right M 0]
    · refine Eventually.of_forall fun t => ?_
      have ht : Tendsto (fun n => (f.approxSeq n).eval t) atTop (𝓝 (f.fn t)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_eq_norm]
        have hstep : 1 / ((n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hlt' : 1 / ε < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          linarith [(div_lt_iff₀ hε).mp hlt']
        exact lt_of_le_of_lt (f.approxSeq_spec n t) hstep
      exact ((continuous_norm.pow 2).tendsto _).comp ht
  exact tendsto_nhds_unique h1 h2

private lemma spectralMeasure_funcCalc {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (f : BoundedBorel) (x : H) :
    spectralMeasure hE (funcCalc hE f x) =
      (spectralMeasure hE x).withDensity (fun t => ENNReal.ofReal (‖f.fn t‖ ^ 2)) := by
  have := spectralMeasure_isFiniteMeasure hE x
  ext S hS
  rw [spectralMeasure_apply hE _ hS,
    withDensity_apply _ hS]
  have hmul : E S (funcCalc hE f x) =
      funcCalc hE ((BoundedBorel.ofIndicator hS).mul f) x := by
    rw [funcCalc_mul hE, funcCalc_indicator hE hS]
    rfl
  rw [hmul, funcCalc_norm_sq hE]
  have hfun : (fun t => ‖((BoundedBorel.ofIndicator hS).mul f).fn t‖ ^ 2) =
      S.indicator (fun t => ‖f.fn t‖ ^ 2) := by
    ext t
    by_cases ht : t ∈ S <;> simp [BoundedBorel.mul, BoundedBorel.ofIndicator, ht]
  rw [hfun, integral_indicator hS]
  have hint : IntegrableOn (fun t => ‖f.fn t‖ ^ 2) S (spectralMeasure hE x) :=
    (f.integrable_norm_sq hE x).integrableOn
  exact ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)

/-! ### Part 3: Unbounded operator `A`, cutoff `E([-N, N])`, and resolvent `R(z)` -/

private lemma A_symm {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)}
    (hres : IsSpectralResolution E A) (u v : A.domain) :
    ⟪(u : H), A v⟫_ℂ = ⟪A u, (v : H)⟫_ℂ := by
  have hreal : ∀ w : A.domain, star ⟪(w : H), A w⟫_ℂ = ⟪(w : H), A w⟫_ℂ := by
    intro w
    rw [hres.inner_apply_eq w]
    have hcoe : (∫ t : ℝ, (t : ℂ) ∂spectralMeasure hres.measure w) =
        ((∫ t : ℝ, t ∂spectralMeasure hres.measure w : ℝ) : ℂ) :=
      integral_ofReal
    rw [hcoe, RCLike.star_def, Complex.conj_ofReal]
  rw [polarization_linear A u v]
  have hr : ⟪A u, (v : H)⟫_ℂ = star ⟪(v : H), A u⟫_ℂ := by
    rw [RCLike.star_def, inner_conj_symm]
  rw [hr, polarization_linear A v u]
  simp only [map_mul, map_add, map_sub, RCLike.star_def]
  have h1 : (starRingEnd ℂ) (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
    rw [map_div₀, map_one, map_ofNat]
  have h2 : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  have h3 : (starRingEnd ℂ) ⟪((v + u : A.domain) : H), A (v + u)⟫_ℂ =
      ⟪((u + v : A.domain) : H), A (u + v)⟫_ℂ := by
    rw [add_comm v u]; exact hreal (u + v)
  have h4 : (starRingEnd ℂ) ⟪((v - u : A.domain) : H), A (v - u)⟫_ℂ =
      ⟪((u - v : A.domain) : H), A (u - v)⟫_ℂ := by
    have hneg : v - u = -(u - v) := (neg_sub u v).symm
    rw [hneg, Submodule.coe_neg]
    change (starRingEnd ℂ) ⟪-↑(u - v), A.toFun (-(u - v))⟫_ℂ = _
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
    exact hreal (u - v)
  have h5 : (starRingEnd ℂ) ⟪((v + Complex.I • u : A.domain) : H), A (v + Complex.I • u)⟫_ℂ =
      ⟪((u - Complex.I • v : A.domain) : H), A (u - Complex.I • v)⟫_ℂ := by
    have heq : v + Complex.I • u = Complex.I • (u - Complex.I • v) := by
      ext; simp [smul_sub, smul_smul, Complex.I_mul_I]; abel
    rw [heq, Submodule.coe_smul_of_tower]
    change (starRingEnd ℂ) ⟪Complex.I • ((u - Complex.I • v : A.domain) : H),
      A.toFun (Complex.I • (u - Complex.I • v))⟫_ℂ = _
    rw [map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_I, ← mul_assoc]
    have hII : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [hII, one_mul]
    exact hreal (u - Complex.I • v)
  have h6 : (starRingEnd ℂ) ⟪((v - Complex.I • u : A.domain) : H), A (v - Complex.I • u)⟫_ℂ =
      ⟪((u + Complex.I • v : A.domain) : H), A (u + Complex.I • v)⟫_ℂ := by
    have heq : v - Complex.I • u = (-Complex.I) • (u + Complex.I • v) := by
      ext; simp [smul_add, smul_smul, Complex.I_mul_I]; abel
    rw [heq, Submodule.coe_smul_of_tower]
    change (starRingEnd ℂ) ⟪(-Complex.I) • ((u + Complex.I • v : A.domain) : H),
      A.toFun ((-Complex.I) • (u + Complex.I • v))⟫_ℂ = _
    rw [map_smul, inner_smul_left, inner_smul_right]
    have hII : (starRingEnd ℂ) (-Complex.I) * (-Complex.I) = 1 := by
      simp [Complex.conj_I, Complex.I_mul_I]
    rw [← mul_assoc, hII, one_mul]
    exact hreal (u + Complex.I • v)
  rw [h1, h2, h3, h4, h5, h6]
  ring

private lemma proj_Icc_mem_domain {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)}
    (hres : IsSpectralResolution E A) (N : ℕ) (x : H) :
    E (Set.Icc (-(N : ℝ)) (N : ℝ)) x ∈ A.domain := by
  rw [hres.mem_domain_iff, spectralMeasure_proj hres.measure x measurableSet_Icc]
  have := spectralMeasure_isFiniteMeasure hres.measure x
  refine Integrable.of_bound ((measurable_id.pow_const 2).aestronglyMeasurable) ((N : ℝ) ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [ht.1, ht.2]

private noncomputable def cutoffFun (N : ℕ) : BoundedBorel where
  fn := (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun t => (t : ℂ))
  meas := Complex.continuous_ofReal.measurable.indicator measurableSet_Icc
  bdd := ⟨(N : ℝ), fun t => by
    by_cases ht : t ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
    · rw [Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ht
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact Nat.cast_nonneg N⟩

private lemma integrable_ofReal_of_mem_domain {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)}
    (hres : IsSpectralResolution E A) {x : H} (hx : x ∈ A.domain) :
    Integrable (fun t : ℝ => (t : ℂ)) (spectralMeasure hres.measure x) := by
  have := spectralMeasure_isFiniteMeasure hres.measure x
  have hsq : Integrable (fun t : ℝ => t ^ 2) (spectralMeasure hres.measure x) :=
    (hres.mem_domain_iff x).mp hx
  have h1 : Integrable (fun t : ℝ => t ^ 2 + 1) (spectralMeasure hres.measure x) :=
    hsq.add (integrable_const 1)
  refine h1.mono' Complex.continuous_ofReal.measurable.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  nlinarith [sq_abs t, sq_nonneg (|t| - 1)]

private lemma A_proj_Icc_eq {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)}
    (hres : IsSpectralResolution E A) (N : ℕ) (x : H) :
    A ⟨E (Set.Icc (-(N : ℝ)) (N : ℝ)) x, proj_Icc_mem_domain hres N x⟩ =
      funcCalc hres.measure (cutoffFun N) x := by
  let I_N : Set ℝ := Set.Icc (-(N : ℝ)) (N : ℝ)
  have hIN : MeasurableSet I_N := measurableSet_Icc
  let u₁ : A.domain := ⟨E I_N x, proj_Icc_mem_domain hres N x⟩
  have hinner_dom : ∀ v : A.domain,
      ⟪(v : H), A u₁⟫_ℂ = ⟪(v : H), funcCalc hres.measure (cutoffFun N) x⟫_ℂ := by
    intro v
    have hpol : ⟪(v : H), A u₁⟫_ℂ = specForm hres.measure (v : H) (u₁ : H) (fun t => (t : ℂ)) := by
      rw [polarization_linear A v u₁]
      simp only [hres.inner_apply_eq]
      rfl
    have hcompl_eq : ∀ α : ℂ,
        ∫ t in I_Nᶜ, (t : ℂ) ∂spectralMeasure hres.measure ((v : H) + α • (u₁ : H)) =
        ∫ t in I_Nᶜ, (t : ℂ) ∂spectralMeasure hres.measure (v : H) := by
      intro α
      have hproj : E I_Nᶜ ((v : H) + α • (u₁ : H)) = E I_Nᶜ (v : H) := by
        rw [map_add, map_smul]
        have hz : E I_Nᶜ (u₁ : H) = 0 :=
          proj_disjoint_apply hres.measure hIN.compl hIN disjoint_compl_left x
        rw [hz, smul_zero, add_zero]
      rw [spectralMeasure_restrict_eq_of_proj_eq hres.measure hIN.compl hproj]
    have hsplit : ∀ α : ℂ,
        ∫ t, (t : ℂ) ∂spectralMeasure hres.measure ((v : H) + α • (u₁ : H)) =
        (∫ t, (cutoffFun N).fn t ∂spectralMeasure hres.measure ((v : H) + α • (u₁ : H))) +
        ∫ t in I_Nᶜ, (t : ℂ) ∂spectralMeasure hres.measure (v : H) := by
      intro α
      have hmem : (v : H) + α • (u₁ : H) ∈ A.domain :=
        A.domain.add_mem v.2 (A.domain.smul_mem α u₁.2)
      have hint := integrable_ofReal_of_mem_domain hres hmem
      have hadd := integral_add_compl hIN hint
      rw [← hadd, hcompl_eq α]
      congr 1
      change ∫ t in I_N, (t : ℂ) ∂_ = ∫ t, I_N.indicator (fun t : ℝ => (t : ℂ)) t ∂_
      rw [integral_indicator hIN]
    have hform_eq : specForm hres.measure (v : H) (u₁ : H) (fun t => (t : ℂ)) =
        specForm hres.measure (v : H) (u₁ : H) (cutoffFun N).fn := by
      unfold specForm
      have h1 := hsplit 1
      have h2 := hsplit (-1)
      have h3 := hsplit Complex.I
      have h4 := hsplit (-Complex.I)
      simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      ring
    have hcut_mul : funcCalc hres.measure (cutoffFun N) (u₁ : H) =
        funcCalc hres.measure (cutoffFun N) x := by
      change (funcCalc hres.measure (cutoffFun N) * E I_N) x = _
      rw [← funcCalc_indicator hres.measure hIN, ← funcCalc_mul hres.measure]
      congr 1
      refine funcCalc_congr hres.measure fun t => ?_
      by_cases ht : t ∈ I_N <;> simp [BoundedBorel.mul, BoundedBorel.ofIndicator, cutoffFun, I_N, ht]
    rw [hpol, hform_eq, ← funcCalc_inner hres.measure, hcut_mul]
  refine ext_inner_left ℂ fun w => ?_
  have hL : Tendsto (fun M : ℕ => ⟪E (Set.Icc (-(M : ℝ)) (M : ℝ)) w, A u₁⟫_ℂ)
      atTop (𝓝 ⟪w, A u₁⟫_ℂ) :=
    (Continuous.inner continuous_id continuous_const).tendsto w
      |>.comp (proj_Icc_tendsto hres.measure w)
  have hR : Tendsto (fun M : ℕ =>
      ⟪E (Set.Icc (-(M : ℝ)) (M : ℝ)) w, funcCalc hres.measure (cutoffFun N) x⟫_ℂ)
      atTop (𝓝 ⟪w, funcCalc hres.measure (cutoffFun N) x⟫_ℂ) :=
    (Continuous.inner continuous_id continuous_const).tendsto w
      |>.comp (proj_Icc_tendsto hres.measure w)
  have heq : (fun M : ℕ => ⟪E (Set.Icc (-(M : ℝ)) (M : ℝ)) w, A u₁⟫_ℂ) =
      fun M : ℕ => ⟪E (Set.Icc (-(M : ℝ)) (M : ℝ)) w, funcCalc hres.measure (cutoffFun N) x⟫_ℂ := by
    ext M
    exact hinner_dom ⟨E (Set.Icc (-(M : ℝ)) (M : ℝ)) w, proj_Icc_mem_domain hres M w⟩
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

private lemma norm_sub_ofReal_ge_abs_im (t : ℝ) (z : ℂ) : |z.im| ≤ ‖(t : ℂ) - z‖ := by
  have h := Complex.abs_im_le_norm ((t : ℂ) - z)
  simpa using h

private lemma ofReal_sub_ne_zero {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : (t : ℂ) - z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  exact hz him

private noncomputable def resolventFun (z : ℂ) (hz : z.im ≠ 0) : BoundedBorel where
  fn := fun t => ((t : ℂ) - z)⁻¹
  meas := (Complex.continuous_ofReal.measurable.sub measurable_const).inv
  bdd := ⟨|z.im|⁻¹, fun t => by
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.mpr hz) (norm_sub_ofReal_ge_abs_im t z)⟩

private noncomputable def resolvent {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (z : ℂ) (hz : z.im ≠ 0) : H →L[ℂ] H :=
  funcCalc hE (resolventFun z hz)

private lemma resolvent_adjoint {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (z : ℂ) (hz : z.im ≠ 0) :
    (resolvent hE z hz).adjoint =
      resolvent hE (star z) (by simpa [RCLike.star_def] using neg_ne_zero.mpr hz) := by
  unfold resolvent
  rw [funcCalc_adjoint hE]
  refine funcCalc_congr hE fun t => ?_
  simp [BoundedBorel.conj, resolventFun]

private lemma resolvent_mem_domain {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)}
    (hres : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    resolvent hres.measure z hz x ∈ A.domain := by
  have := spectralMeasure_isFiniteMeasure hres.measure x
  rw [hres.mem_domain_iff, resolvent, spectralMeasure_funcCalc hres.measure]
  rw [integrable_withDensity_iff
    (f := fun t => ENNReal.ofReal (‖(resolventFun z hz).fn t‖ ^ 2))
    (ENNReal.measurable_ofReal.comp ((resolventFun z hz).meas.norm.pow_const 2))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hmeas : Measurable (fun t : ℝ => t ^ 2 * (ENNReal.ofReal (‖(resolventFun z hz).fn t‖ ^ 2)).toReal) :=
    (measurable_id.pow_const 2).mul
      (ENNReal.measurable_toReal.comp
        (ENNReal.measurable_ofReal.comp ((resolventFun z hz).meas.norm.pow_const 2)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 + 2 * z.re ^ 2 / z.im ^ 2)
    (Eventually.of_forall fun t => ?_)
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hden : ‖(t : ℂ) - z‖ ^ 2 = (t - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hden_pos : 0 < (t - z.re) ^ 2 + z.im ^ 2 := by
    have : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz
    linarith [sq_nonneg (t - z.re)]
  have hfn : ‖(resolventFun z hz).fn t‖ ^ 2 = ((t - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
    simp [resolventFun, norm_inv, hden]
  rw [hfn, ← div_eq_mul_inv, div_le_iff₀ hden_pos]
  have him2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz
  have haux : t ^ 2 ≤ 2 * (t - z.re) ^ 2 + 2 * z.re ^ 2 := by
    nlinarith [sq_nonneg (t - 2 * z.re)]
  have h1 : (2 + 2 * z.re ^ 2 / z.im ^ 2) * ((t - z.re) ^ 2 + z.im ^ 2) =
      2 * (t - z.re) ^ 2 + 2 * z.re ^ 2 + 2 * z.im ^ 2 +
        (2 * z.re ^ 2 / z.im ^ 2) * (t - z.re) ^ 2 := by
    field_simp [him2.ne']; ring
  rw [h1]
  have h2 : 0 ≤ (2 * z.re ^ 2 / z.im ^ 2) * (t - z.re) ^ 2 := by positivity
  linarith

private lemma A_sub_smul_resolvent {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)}
    (hres : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    A ⟨resolvent hres.measure z hz x, resolvent_mem_domain hres hz x⟩ -
      z • resolvent hres.measure z hz x = x := by
  let y : A.domain := ⟨resolvent hres.measure z hz x, resolvent_mem_domain hres hz x⟩
  refine ext_inner_left ℂ fun u => ?_
  have hN : ∀ N : ℕ, ⟪E (Set.Icc (-(N : ℝ)) (N : ℝ)) u, A y - z • (y : H)⟫_ℂ =
      ⟪E (Set.Icc (-(N : ℝ)) (N : ℝ)) u, x⟫_ℂ := by
    intro N
    let I_N : Set ℝ := Set.Icc (-(N : ℝ)) (N : ℝ)
    have hIN : MeasurableSet I_N := measurableSet_Icc
    let u_N : A.domain := ⟨E I_N u, proj_Icc_mem_domain hres N u⟩
    have hterm1 : ⟪(u_N : H), A y⟫_ℂ =
        ⟪u, funcCalc hres.measure ((cutoffFun N).mul (resolventFun z hz)) x⟫_ℂ := by
      rw [A_symm hres u_N y, A_proj_Icc_eq hres N u]
      change ⟪funcCalc hres.measure (cutoffFun N) u, resolvent hres.measure z hz x⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, funcCalc_adjoint hres.measure]
      have hconj_eq : funcCalc hres.measure (cutoffFun N).conj = funcCalc hres.measure (cutoffFun N) := by
        refine funcCalc_congr hres.measure fun t => ?_
        by_cases ht : t ∈ I_N
        · simp [BoundedBorel.conj, cutoffFun, I_N, ht]
        · simp [BoundedBorel.conj, cutoffFun, I_N, ht]
      rw [hconj_eq, resolvent, funcCalc_mul hres.measure]
      rfl
    have hterm2 : ⟪(u_N : H), z • (y : H)⟫_ℂ =
        ⟪u, funcCalc hres.measure (((BoundedBorel.ofIndicator hIN).mul (resolventFun z hz)).smul z) x⟫_ℂ := by
      rw [inner_smul_right]
      change z * ⟪E I_N u, resolvent hres.measure z hz x⟫_ℂ = _
      rw [← proj_adjoint hres.measure hIN, ContinuousLinearMap.adjoint_inner_left,
        ← inner_smul_right, resolvent, funcCalc_smul hres.measure, funcCalc_mul hres.measure,
        funcCalc_indicator hres.measure hIN]
      rfl
    rw [inner_sub_right, hterm1, hterm2, ← inner_sub_right]
    change ⟪u, (funcCalc hres.measure ((cutoffFun N).mul (resolventFun z hz)) -
      funcCalc hres.measure (((BoundedBorel.ofIndicator hIN).mul (resolventFun z hz)).smul z)) x⟫_ℂ = _
    rw [← funcCalc_sub hres.measure]
    have hcancel : funcCalc hres.measure
        (((cutoffFun N).mul (resolventFun z hz)).sub
          (((BoundedBorel.ofIndicator hIN).mul (resolventFun z hz)).smul z)) =
        funcCalc hres.measure (BoundedBorel.ofIndicator hIN) := by
      refine funcCalc_congr hres.measure fun t => ?_
      by_cases ht : t ∈ I_N
      · have ht' : t ∈ Set.Icc (-(N : ℝ)) (N : ℝ) := ht
        simp only [BoundedBorel.sub, BoundedBorel.mul, BoundedBorel.smul,
          BoundedBorel.ofIndicator, cutoffFun, resolventFun, Set.indicator_of_mem ht,
          Set.indicator_of_mem ht', one_mul]
        have hne := ofReal_sub_ne_zero hz t
        field_simp [hne]
      · simp [BoundedBorel.sub, BoundedBorel.mul, BoundedBorel.smul,
          BoundedBorel.ofIndicator, cutoffFun, I_N, ht]
    rw [hcancel, funcCalc_indicator hres.measure hIN,
      ← ContinuousLinearMap.adjoint_inner_left, proj_adjoint hres.measure hIN]
  have hL : Tendsto (fun N : ℕ => ⟪E (Set.Icc (-(N : ℝ)) (N : ℝ)) u, A y - z • (y : H)⟫_ℂ)
      atTop (𝓝 ⟪u, A y - z • (y : H)⟫_ℂ) :=
    (Continuous.inner continuous_id continuous_const).tendsto u
      |>.comp (proj_Icc_tendsto hres.measure u)
  have hR : Tendsto (fun N : ℕ => ⟪E (Set.Icc (-(N : ℝ)) (N : ℝ)) u, x⟫_ℂ)
      atTop (𝓝 ⟪u, x⟫_ℂ) :=
    (Continuous.inner continuous_id continuous_const).tendsto u
      |>.comp (proj_Icc_tendsto hres.measure u)
  simp_rw [hN] at hL
  exact tendsto_nhds_unique hL hR

private lemma resolvent_A_sub_smul {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)}
    (hres : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0) (y : A.domain) :
    resolvent hres.measure z hz (A y - z • (y : H)) = (y : H) := by
  have hz' : (star z).im ≠ 0 := by simpa [RCLike.star_def] using neg_ne_zero.mpr hz
  refine ext_inner_left ℂ fun u => ?_
  let w : A.domain := ⟨resolvent hres.measure (star z) hz' u, resolvent_mem_domain hres hz' u⟩
  calc ⟪u, resolvent hres.measure z hz (A y - z • (y : H))⟫_ℂ
      = ⟪(resolvent hres.measure z hz).adjoint u, A y - z • (y : H)⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪(w : H), A y - z • (y : H)⟫_ℂ := by rw [resolvent_adjoint hres.measure z hz]
    _ = ⟪(w : H), A y⟫_ℂ - z * ⟪(w : H), (y : H)⟫_ℂ := by rw [inner_sub_right, inner_smul_right]
    _ = ⟪A w, (y : H)⟫_ℂ - ⟪(star z) • (w : H), (y : H)⟫_ℂ := by
          rw [A_symm hres w y, inner_smul_left, starRingEnd_apply, star_star]
    _ = ⟪A w - (star z) • (w : H), (y : H)⟫_ℂ := by rw [inner_sub_left]
    _ = ⟪u, (y : H)⟫_ℂ := by rw [A_sub_smul_resolvent hres hz' u]

private lemma comm_resolvent {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)} {B : H →L[ℂ] H}
    (hres : IsSpectralResolution E A)
    (hcomm : ∀ x : A.domain, ∃ hx : B (x : H) ∈ A.domain, B (A x) = A ⟨B (x : H), hx⟩)
    (z : ℂ) (hz : z.im ≠ 0) :
    B * resolvent hres.measure z hz = resolvent hres.measure z hz * B := by
  ext x
  let y : A.domain := ⟨resolvent hres.measure z hz x, resolvent_mem_domain hres hz x⟩
  obtain ⟨hBy, hBA⟩ := hcomm y
  have h1 : A ⟨B (y : H), hBy⟩ - z • B (y : H) = B x := by
    rw [← hBA, ← map_smul, ← map_sub, A_sub_smul_resolvent hres hz x]
  have h2 := resolvent_A_sub_smul hres hz ⟨B (y : H), hBy⟩
  rw [h1] at h2
  exact h2.symm

/-! ### Part 4: Stieltjes / Poisson inversion from resolvents to `E (Set.Iio b)` -/

private noncomputable def poissonKernel (a b ε t : ℝ) : ℝ :=
  (Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε)) / Real.pi

private lemma poissonKernel_bounds {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) (t : ℝ) :
    0 ≤ poissonKernel a b ε t ∧ poissonKernel a b ε t ≤ 1 := by
  unfold poissonKernel
  have h1 : (a - t) / ε ≤ (b - t) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
  have h2 : Real.arctan ((a - t) / ε) ≤ Real.arctan ((b - t) / ε) := Real.arctan_mono h1
  have h3 := Real.arctan_lt_pi_div_two ((b - t) / ε)
  have h4 := Real.neg_pi_div_two_lt_arctan ((a - t) / ε)
  constructor
  · exact div_nonneg (by linarith) Real.pi_pos.le
  · rw [div_le_one Real.pi_pos]; linarith

private lemma poissonKernel_eq_intervalIntegral {a b ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (poissonKernel a b ε t : ℂ) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ s in a..b,
          (((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I))⁻¹ -
            ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I))⁻¹) := by
  have hreal_int : ∫ s in a..b, ε / ((s - t) ^ 2 + ε ^ 2) =
      Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.arctan ((s - t) / ε)) ?_ ?_
    · intro s _
      have hd1 : HasDerivAt (fun s : ℝ => (s - t) / ε) (1 / ε) s := by
        simpa using ((hasDerivAt_id s).sub_const t).div_const ε
      have hd2 := (Real.hasDerivAt_arctan ((s - t) / ε)).comp s hd1
      refine hd2.congr_deriv ?_
      have hpos : (s - t) ^ 2 + ε ^ 2 ≠ 0 := by positivity
      field_simp [hε.ne', hpos]
      ring
    · refine Continuous.intervalIntegrable ?_ a b
      refine continuous_const.div ?_ (fun s => by positivity)
      exact ((continuous_id.sub continuous_const).pow 2).add continuous_const
  have hpoint : ∀ s : ℝ,
      ((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I))⁻¹ -
        ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I))⁻¹ =
      2 * Complex.I * ((ε / ((s - t) ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    intro s
    have h1 : (t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h2 : (t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hprod : ((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I)) *
        ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I)) = (((s - t) ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(ε : ℂ) ^ 2 * hI
    have hpos : (((s - t) ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (s - t) ^ 2 + ε ^ 2 ≠ 0 by positivity)
    rw [inv_sub_inv h1 h2, hprod]
    push_cast
    field_simp [hpos]
    ring
  simp_rw [hpoint, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hreal_int]
  unfold poissonKernel
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]

private lemma integral_poissonKernel_swap {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (w : H) {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    ∫ t, (poissonKernel a b ε t : ℂ) ∂spectralMeasure hE w =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ s in a..b,
          ∫ t, (((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I))⁻¹ -
            ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I))⁻¹) ∂spectralMeasure hE w := by
  have := spectralMeasure_isFiniteMeasure hE w
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let K : ℝ → ℝ → ℂ := fun t s =>
    ((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I))⁻¹ -
      ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I))⁻¹
  have hK_cont : Continuous (Function.uncurry K) := by
    refine Continuous.sub ?_ ?_
    · refine Continuous.inv₀ ?_ ?_
      · exact (Complex.continuous_ofReal.comp continuous_fst).sub
          ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
      · intro p h; have := congrArg Complex.im h; simp at this; linarith
    · refine Continuous.inv₀ ?_ ?_
      · exact (Complex.continuous_ofReal.comp continuous_fst).sub
          ((Complex.continuous_ofReal.comp continuous_snd).sub continuous_const)
      · intro p h; have := congrArg Complex.im h; simp at this; linarith
  have hK_bd : ∀ p : ℝ × ℝ, ‖Function.uncurry K p‖ ≤ 2 / ε := by
    intro ⟨t, s⟩
    change ‖((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I))⁻¹ -
      ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I))⁻¹‖ ≤ 2 / ε
    have h1 : ‖((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I))⁻¹‖ ≤ 1 / ε := by
      rw [norm_inv, one_div]
      refine inv_anti₀ hε ?_
      have := norm_sub_ofReal_ge_abs_im t ((s : ℂ) + (ε : ℂ) * Complex.I)
      simpa [abs_of_pos hε] using this
    have h2 : ‖((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I))⁻¹‖ ≤ 1 / ε := by
      rw [norm_inv, one_div]
      refine inv_anti₀ hε ?_
      have := norm_sub_ofReal_ge_abs_im t ((s : ℂ) - (ε : ℂ) * Complex.I)
      simpa [abs_of_pos hε] using this
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ 1 / ε + 1 / ε := add_le_add h1 h2
      _ = 2 / ε := by ring
  have hint : Integrable (Function.uncurry K)
      ((spectralMeasure hE w).prod (volume.restrict (Set.Ioc a b))) :=
    Integrable.of_bound hK_cont.aestronglyMeasurable (2 / ε) (Eventually.of_forall hK_bd)
  have hswap := MeasureTheory.integral_integral_swap hint
  simp_rw [poissonKernel_eq_intervalIntegral hε, intervalIntegral.integral_of_le hab]
  rw [integral_const_mul, hswap]

private lemma comm_poisson {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)} {B : H →L[ℂ] H}
    (hres : IsSpectralResolution E A)
    (hcomm : ∀ x : A.domain, ∃ hx : B (x : H) ∈ A.domain, B (A x) = A ⟨B (x : H), hx⟩)
    (x y : H) {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    specForm hres.measure (B.adjoint x) y (fun t => (poissonKernel a b ε t : ℂ)) =
      specForm hres.measure x (B y) (fun t => (poissonKernel a b ε t : ℂ)) := by
  let K : ℝ → ℝ → ℂ := fun s t =>
    ((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I))⁻¹ -
      ((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I))⁻¹
  have hK_eq_spec : ∀ s : ℝ,
      specForm hres.measure (B.adjoint x) y (K s) = specForm hres.measure x (B y) (K s) := by
    intro s
    have hp : ((s : ℂ) + (ε : ℂ) * Complex.I).im ≠ 0 := by simp; exact hε.ne'
    have hm : ((s : ℂ) - (ε : ℂ) * Complex.I).im ≠ 0 := by simp; exact hε.ne'
    let g : BoundedBorel := (resolventFun _ hp).sub (resolventFun _ hm)
    have hg_fn : g.fn = K s := rfl
    rw [← hg_fn, ← funcCalc_inner hres.measure g, ← funcCalc_inner hres.measure g,
      ContinuousLinearMap.adjoint_inner_left]
    have hBg : B * funcCalc hres.measure g = funcCalc hres.measure g * B := by
      change B * funcCalc hres.measure ((resolventFun _ hp).sub (resolventFun _ hm)) = _
      rw [funcCalc_sub hres.measure, mul_sub, sub_mul]
      have h1 := comm_resolvent hres hcomm _ hp
      have h2 := comm_resolvent hres hcomm _ hm
      unfold resolvent at h1 h2
      rw [h1, h2]
    have happly := congrArg (· y) hBg
    simpa [ContinuousLinearMap.mul_def] using congrArg (fun v => ⟪x, v⟫_ℂ) happly
  have hspec_int : ∀ u v : H,
      specForm hres.measure u v (fun t => (poissonKernel a b ε t : ℂ)) =
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∫ s in a..b, specForm hres.measure u v (K s) := by
    intro u v
    have hII : ∀ w : H, IntervalIntegrable (fun s => ∫ t, K s t ∂spectralMeasure hres.measure w)
        volume a b := by
      intro w
      have := spectralMeasure_isFiniteMeasure hres.measure w
      refine Continuous.intervalIntegrable ?_ a b
      refine continuous_of_dominated
        (bound := fun _ => 2 / ε) ?_ ?_ (integrable_const _) ?_
      · intro s
        have hp : ((s : ℂ) + (ε : ℂ) * Complex.I).im ≠ 0 := by simp; exact hε.ne'
        have hm : ((s : ℂ) - (ε : ℂ) * Complex.I).im ≠ 0 := by simp; exact hε.ne'
        exact ((resolventFun _ hp).sub (resolventFun _ hm)).meas.aestronglyMeasurable
      · intro s
        refine Eventually.of_forall fun t => ?_
        have h1 : ‖((t : ℂ) - ((s : ℂ) + (ε : ℂ) * Complex.I))⁻¹‖ ≤ 1 / ε := by
          rw [norm_inv, one_div]; refine inv_anti₀ hε ?_
          simpa [abs_of_pos hε] using norm_sub_ofReal_ge_abs_im t ((s : ℂ) + (ε : ℂ) * Complex.I)
        have h2 : ‖((t : ℂ) - ((s : ℂ) - (ε : ℂ) * Complex.I))⁻¹‖ ≤ 1 / ε := by
          rw [norm_inv, one_div]; refine inv_anti₀ hε ?_
          simpa [abs_of_pos hε] using norm_sub_ofReal_ge_abs_im t ((s : ℂ) - (ε : ℂ) * Complex.I)
        calc ‖K s t‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ 1 / ε + 1 / ε := add_le_add h1 h2
          _ = 2 / ε := by ring
      · refine Eventually.of_forall fun t => ?_
        refine Continuous.sub ?_ ?_
        · refine Continuous.inv₀ ?_ (fun s h => by have := congrArg Complex.im h; simp at this; linarith)
          exact continuous_const.sub (Complex.continuous_ofReal.add continuous_const)
        · refine Continuous.inv₀ ?_ (fun s h => by have := congrArg Complex.im h; simp at this; linarith)
          exact continuous_const.sub (Complex.continuous_ofReal.sub continuous_const)
    unfold specForm
    simp_rw [integral_poissonKernel_swap hres.measure _ hab hε]
    have hi1 := hII (u + v)
    have hi2 := hII (u - v)
    have hi3 := hII (u + Complex.I • v)
    have hi4 := hII (u - Complex.I • v)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hi1.sub hi2).sub (hi3.const_mul _)) (hi4.const_mul _),
      intervalIntegral.integral_sub (hi1.sub hi2) (hi3.const_mul _),
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hspec_int (B.adjoint x) y, hspec_int x (B y)]
  congr 1
  exact intervalIntegral.integral_congr fun s _ => hK_eq_spec s

private noncomputable def midInd (a b t : ℝ) : ℂ :=
  if t ∈ Set.Ioo a b then 1 else if t = a ∨ t = b then (1 / 2 : ℂ) else 0

private lemma poissonKernel_tendsto_midInd {a b : ℝ} (hab : a < b) (t : ℝ) :
    Tendsto (fun k : ℕ => (poissonKernel a b (1 / ((k : ℝ) + 1)) t : ℂ))
      atTop (𝓝 (midInd a b t)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpos_mul : ∀ {c : ℝ}, 0 < c →
      Tendsto (fun k : ℕ => c / (1 / ((k : ℝ) + 1))) atTop atTop := by
    intro c hc
    have heq : (fun k : ℕ => c / (1 / ((k : ℝ) + 1))) = fun k : ℕ => c * ((k : ℝ) + 1) := by
      ext k; field_simp
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop hc
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hneg_mul : ∀ {c : ℝ}, c < 0 →
      Tendsto (fun k : ℕ => c / (1 / ((k : ℝ) + 1))) atTop atBot := by
    intro c hc
    have heq : (fun k : ℕ => c / (1 / ((k : ℝ) + 1))) = fun k : ℕ => c * ((k : ℝ) + 1) := by
      ext k; field_simp
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop_of_neg hc
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have harc_top := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop)
  have harc_bot := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot)
  have hreal : Tendsto (fun k : ℕ => poissonKernel a b (1 / ((k : ℝ) + 1)) t) atTop
      (𝓝 (if t ∈ Set.Ioo a b then (1 : ℝ) else if t = a ∨ t = b then (1 / 2 : ℝ) else 0)) := by
    unfold poissonKernel
    by_cases h1 : t ∈ Set.Ioo a b
    · rw [if_pos h1]
      have hb : Tendsto (fun k : ℕ => Real.arctan ((b - t) / (1 / ((k : ℝ) + 1)))) atTop
          (𝓝 (Real.pi / 2)) := harc_top.comp (hpos_mul (sub_pos.mpr h1.2))
      have ha : Tendsto (fun k : ℕ => Real.arctan ((a - t) / (1 / ((k : ℝ) + 1)))) atTop
          (𝓝 (-(Real.pi / 2))) := harc_bot.comp (hneg_mul (sub_neg.mpr h1.1))
      have hsub := (hb.sub ha).div_const Real.pi
      have hval : (Real.pi / 2 - -(Real.pi / 2)) / Real.pi = 1 := by field_simp [hpi]; ring
      rwa [hval] at hsub
    · rw [if_neg h1]
      by_cases h2 : t = a ∨ t = b
      · rw [if_pos h2]
        rcases h2 with rfl | rfl
        · have hb : Tendsto (fun k : ℕ => Real.arctan ((b - t) / (1 / ((k : ℝ) + 1)))) atTop
              (𝓝 (Real.pi / 2)) := harc_top.comp (hpos_mul (sub_pos.mpr hab))
          have ha : Tendsto (fun k : ℕ => Real.arctan ((t - t) / (1 / ((k : ℝ) + 1)))) atTop
              (𝓝 0) := by simp [Real.arctan_zero]
          have hsub := (hb.sub ha).div_const Real.pi
          have hval : (Real.pi / 2 - 0) / Real.pi = 1 / 2 := by field_simp [hpi]; ring
          rwa [hval] at hsub
        · have hb : Tendsto (fun k : ℕ => Real.arctan ((t - t) / (1 / ((k : ℝ) + 1)))) atTop
              (𝓝 0) := by simp [Real.arctan_zero]
          have ha : Tendsto (fun k : ℕ => Real.arctan ((a - t) / (1 / ((k : ℝ) + 1)))) atTop
              (𝓝 (-(Real.pi / 2))) := harc_bot.comp (hneg_mul (sub_neg.mpr hab))
          have hsub := (hb.sub ha).div_const Real.pi
          have hval : (0 - -(Real.pi / 2)) / Real.pi = 1 / 2 := by field_simp [hpi]; ring
          rwa [hval] at hsub
      · rw [if_neg h2]
        have hlt_or_gt : t < a ∨ b < t := by
          push Not at h2
          rcases lt_or_gt_of_ne h2.1 with hta | hat
          · exact Or.inl hta
          · rcases lt_or_gt_of_ne h2.2 with htb | hbt
            · exact absurd ⟨hat, htb⟩ h1
            · exact Or.inr hbt
        rcases hlt_or_gt with hta | hbt
        · have hb := harc_top.comp (hpos_mul (show 0 < b - t by linarith))
          have ha := harc_top.comp (hpos_mul (show 0 < a - t by linarith))
          have hsub := (hb.sub ha).div_const Real.pi
          simpa using hsub
        · have hb := harc_bot.comp (hneg_mul (show b - t < 0 by linarith))
          have ha := harc_bot.comp (hneg_mul (show a - t < 0 by linarith))
          have hsub := (hb.sub ha).div_const Real.pi
          simpa using hsub
  have hcast := (Complex.continuous_ofReal.tendsto _).comp hreal
  have heq : (↑(if t ∈ Set.Ioo a b then (1 : ℝ) else if t = a ∨ t = b then (1 / 2 : ℝ) else 0) : ℂ) =
      midInd a b t := by
    unfold midInd
    split_ifs <;> norm_num
  simp only [Function.comp_def] at hcast
  rwa [heq] at hcast

private lemma specForm_tendsto_of_dominated {E : Set ℝ → (H →L[ℂ] H)} (hE : IsSpectralMeasure E)
    (u v : H) (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ)
    (hmeas : ∀ k, Measurable (F k))
    (hbd : ∀ k t, ‖F k t‖ ≤ 1)
    (htend : ∀ t, Tendsto (fun k => F k t) atTop (𝓝 (f t))) :
    Tendsto (fun k => specForm hE u v (F k)) atTop (𝓝 (specForm hE u v f)) := by
  have hint : ∀ w : H, Tendsto (fun k => ∫ t, F k t ∂spectralMeasure hE w)
      atTop (𝓝 (∫ t, f t ∂spectralMeasure hE w)) := by
    intro w
    have := spectralMeasure_isFiniteMeasure hE w
    exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (hmeas k).aestronglyMeasurable) (integrable_const 1)
      (fun k => Eventually.of_forall (hbd k)) (Eventually.of_forall htend)
  unfold specForm
  exact (((((hint (u + v)).sub (hint (u - v))).sub
    ((hint (u + Complex.I • v)).const_mul Complex.I)).add
    ((hint (u - Complex.I • v)).const_mul Complex.I)).const_mul (1 / 4 : ℂ))

private lemma comm_midInd {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)} {B : H →L[ℂ] H}
    (hres : IsSpectralResolution E A)
    (hcomm : ∀ x : A.domain, ∃ hx : B (x : H) ∈ A.domain, B (A x) = A ⟨B (x : H), hx⟩)
    (x y : H) {a b : ℝ} (hab : a < b) :
    specForm hres.measure (B.adjoint x) y (midInd a b) =
      specForm hres.measure x (B y) (midInd a b) := by
  let F : ℕ → ℝ → ℂ := fun k t => (poissonKernel a b (1 / ((k : ℝ) + 1)) t : ℂ)
  have hmeas : ∀ k, Measurable (F k) := fun k => by
    refine Complex.continuous_ofReal.measurable.comp ?_
    unfold poissonKernel
    exact ((Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const _)).sub
      (Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const _))).div_const _
      |>.measurable
  have hbd : ∀ k t, ‖F k t‖ ≤ 1 := fun k t => by
    have h := poissonKernel_bounds hab.le (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) t
    rw [Complex.norm_real, Real.norm_of_nonneg h.1]
    exact h.2
  have hL := specForm_tendsto_of_dominated hres.measure (B.adjoint x) y F (midInd a b)
    hmeas hbd (poissonKernel_tendsto_midInd hab)
  have hR := specForm_tendsto_of_dominated hres.measure x (B y) F (midInd a b)
    hmeas hbd (poissonKernel_tendsto_midInd hab)
  have heq : (fun k => specForm hres.measure (B.adjoint x) y (F k)) =
      fun k => specForm hres.measure x (B y) (F k) := by
    ext k
    exact comm_poisson hres hcomm x y hab.le (by positivity)
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

private lemma comm_Ioo {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)} {B : H →L[ℂ] H}
    (hres : IsSpectralResolution E A)
    (hcomm : ∀ x : A.domain, ∃ hx : B (x : H) ∈ A.domain, B (A x) = A ⟨B (x : H), hx⟩)
    (x y : H) {a b : ℝ} (hab : a < b) :
    specForm hres.measure (B.adjoint x) y ((Set.Ioo a b).indicator (fun _ => (1 : ℂ))) =
      specForm hres.measure x (B y) ((Set.Ioo a b).indicator (fun _ => (1 : ℂ))) := by
  let δ : ℕ → ℝ := fun k => (b - a) / (2 * ((k : ℝ) + 2))
  have hδ_pos : ∀ k, 0 < δ k := fun k => by
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  have hlt : ∀ k, a + δ k < b - δ k := fun k => by
    have h1 : 0 < b - a := sub_pos.mpr hab
    have h2 : 2 * δ k < b - a := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  let F : ℕ → ℝ → ℂ := fun k => midInd (a + δ k) (b - δ k)
  have hmeas : ∀ k, Measurable (F k) := fun k => by
    unfold F midInd
    refine Measurable.ite measurableSet_Ioo measurable_const ?_
    exact Measurable.ite ((measurableSet_singleton _).union (measurableSet_singleton _))
      measurable_const measurable_const
  have hbd : ∀ k t, ‖F k t‖ ≤ 1 := fun k t => by
    unfold F midInd
    split_ifs <;> norm_num
  have htend : ∀ t, Tendsto (fun k => F k t) atTop
      (𝓝 ((Set.Ioo a b).indicator (fun _ => (1 : ℂ)) t)) := by
    intro t
    by_cases ht : t ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem ht]
      have hδ0 : Tendsto δ atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (2 : ℝ) * ((k : ℝ) + 2)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num)
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa [δ] using tendsto_const_nhds.div_atTop h1
      have hev : ∀ᶠ k in atTop, δ k < min (t - a) (b - t) :=
        hδ0.eventually (gt_mem_nhds (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      have hmem : t ∈ Set.Ioo (a + δ k) (b - δ k) := by
        have h1 := lt_of_lt_of_le hk (min_le_left _ _)
        have h2 := lt_of_lt_of_le hk (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      simp [F, midInd, hmem]
    · rw [Set.indicator_of_notMem ht]
      refine tendsto_const_nhds.congr fun k => ?_
      have hnot1 : t ∉ Set.Ioo (a + δ k) (b - δ k) := by
        intro h; exact ht ⟨by linarith [h.1, hδ_pos k], by linarith [h.2, hδ_pos k]⟩
      have hnot2 : ¬ (t = a + δ k ∨ t = b - δ k) := by
        rintro (rfl | rfl)
        · exact ht ⟨by linarith [hδ_pos k], by linarith [hlt k, hδ_pos k]⟩
        · exact ht ⟨by linarith [hlt k, hδ_pos k], by linarith [hδ_pos k]⟩
      simp [F, midInd, hnot1, hnot2]
  have hL := specForm_tendsto_of_dominated hres.measure (B.adjoint x) y F _ hmeas hbd htend
  have hR := specForm_tendsto_of_dominated hres.measure x (B y) F _ hmeas hbd htend
  have heq : (fun k => specForm hres.measure (B.adjoint x) y (F k)) =
      fun k => specForm hres.measure x (B y) (F k) := by
    ext k; exact comm_midInd hres hcomm x y (hlt k)
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

private lemma comm_Iio {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)} {B : H →L[ℂ] H}
    (hres : IsSpectralResolution E A)
    (hcomm : ∀ x : A.domain, ∃ hx : B (x : H) ∈ A.domain, B (A x) = A ⟨B (x : H), hx⟩)
    (b : ℝ) : B * E (Set.Iio b) = E (Set.Iio b) * B := by
  ext y
  refine ext_inner_left ℂ fun x => ?_
  change ⟪x, B (E (Set.Iio b) y)⟫_ℂ = ⟪x, E (Set.Iio b) (B y)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,
    ← specForm_indicator_one hres.measure (B.adjoint x) y measurableSet_Iio,
    ← specForm_indicator_one hres.measure x (B y) measurableSet_Iio]
  let F : ℕ → ℝ → ℂ := fun k => (Set.Ioo (b - ((k : ℝ) + 1)) b).indicator (fun _ => (1 : ℂ))
  have hmeas : ∀ k, Measurable (F k) := fun k => measurable_const.indicator measurableSet_Ioo
  have hbd : ∀ k t, ‖F k t‖ ≤ 1 := fun k t => by
    by_cases ht : t ∈ Set.Ioo (b - ((k : ℝ) + 1)) b <;> simp [F, ht]
  have htend : ∀ t, Tendsto (fun k => F k t) atTop
      (𝓝 ((Set.Iio b).indicator (fun _ => (1 : ℂ)) t)) := by
    intro t
    by_cases ht : t ∈ Set.Iio b
    · rw [Set.indicator_of_mem ht]
      obtain ⟨N, hN⟩ := exists_nat_gt (b - t)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hmem : t ∈ Set.Ioo (b - ((k : ℝ) + 1)) b := ⟨by linarith, ht⟩
      simp [F, hmem]
    · rw [Set.indicator_of_notMem ht]
      refine tendsto_const_nhds.congr fun k => ?_
      have hnot : t ∉ Set.Ioo (b - ((k : ℝ) + 1)) b := fun h => ht h.2
      simp [F, hnot]
  have hL := specForm_tendsto_of_dominated hres.measure (B.adjoint x) y F _ hmeas hbd htend
  have hR := specForm_tendsto_of_dominated hres.measure x (B y) F _ hmeas hbd htend
  have heq : (fun k => specForm hres.measure (B.adjoint x) y (F k)) =
      fun k => specForm hres.measure x (B y) (F k) := by
    ext k
    exact comm_Ioo hres hcomm x y (by linarith : b - ((k : ℝ) + 1) < b)
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-! ### Part 5: Dynkin π-λ extension to all Borel sets -/

private lemma comm_all_borel {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)} {B : H →L[ℂ] H}
    (hres : IsSpectralResolution E A)
    (hcomm : ∀ x : A.domain, ∃ hx : B (x : H) ∈ A.domain, B (A x) = A ⟨B (x : H), hx⟩)
    (S : Set ℝ) (hS : MeasurableSet S) : B * E S = E S * B := by
  have hgen : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (Set.range (Set.Iio : ℝ → Set ℝ)) :=
    (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iio ℝ)
  have hpi : IsPiSystem (Set.range (Set.Iio : ℝ → Set ℝ)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨min a b, Set.Iio_inter_Iio.symm⟩
  refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ S hS
  · simp [hres.measure.empty]
  · rintro _ ⟨b, rfl⟩
    exact comm_Iio hres hcomm b
  · intro T hT ih
    rw [proj_compl hres.measure hT, mul_sub, sub_mul, mul_one, one_mul, ih]
  · intro f hdisj hfm ih
    ext x
    change B (E (⋃ i, f i) x) = E (⋃ i, f i) (B x)
    have h1 : HasSum (fun i => B (E (f i) x)) (B (E (⋃ i, f i) x)) :=
      B.hasSum (hres.measure.countAdd f hfm hdisj x)
    have h2 : HasSum (fun i => E (f i) (B x)) (E (⋃ i, f i) (B x)) :=
      hres.measure.countAdd f hfm hdisj (B x)
    have hfun : (fun i => B (E (f i) x)) = fun i => E (f i) (B x) := by
      ext i
      have hi := congrArg (· x) (ih i)
      simpa [ContinuousLinearMap.mul_def] using hi
    rw [hfun] at h1
    exact h1.unique h2

end SpectralCalculus

end OMA.P_mo_387170

theorem OMA.solution : type_of% @OMA.S_mo_387170.main := by
  intro H _ _ _ A E B _ hres hcomm S hS
  exact OMA.P_mo_387170.comm_all_borel hres hcomm S hS
