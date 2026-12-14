import OMAReductions.R_wp_hilbert_arnold_problem_R1_H1_R1_H2_R1

/- Adapts the earlier Antigravity formalization of jets, flows and guarded
returns, with the density proof repaired and the chart coverage and nearby
orbit intersections proved here. The underlying result is classical. See
Ilyashenko and Yakovenko, Lectures on Analytic Differential Equations. -/

namespace WP_HA_R1_H1

open Set Filter Topology Metric
open OMA.S_wp_hilbert_arnold_problem
open scoped ContDiff RealInnerProductSpace BigOperators NNReal
open Set Filter Topology Metric MeasureTheory intervalIntegral
open Set Filter Topology Metric MeasureTheory
open Set Filter Topology Metric TopologicalSpace

noncomputable section

lemma isOpen_parameterRegion {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U) :
    IsOpen (parameterRegion U) :=
  hU.preimage continuous_fst

lemma smoothTopology_gen_isOpen {n : ℕ} {U : Set (Parameters n)}
    (F : Family n U) {K : Set (Ambient n)} (hK : IsCompact K) (hKU : K ⊆ parameterRegion U)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    @IsOpen (Family n U) (smoothTopology n U)
      {G | ∀ j ≤ m, ∀ z ∈ K,
        ‖iteratedFDerivWithin ℝ j F.field (parameterRegion U) z -
          iteratedFDerivWithin ℝ j G.field (parameterRegion U) z‖ < ε} := by
  let _ := smoothTopology n U
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact ⟨F, K, m, ε, hK, hKU, hε, rfl⟩

lemma smoothTopology_ball_isOpen {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U)
    (F : Family n U) {K : Set (Ambient n)} (hK : IsCompact K) (hKU : K ⊆ parameterRegion U)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    @IsOpen (Family n U) (smoothTopology n U)
      {G | ∀ j ≤ m, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ j F.field z - iteratedFDeriv ℝ j G.field z‖ < ε} := by
  have heq : {G : Family n U | ∀ j ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j F.field z - iteratedFDeriv ℝ j G.field z‖ < ε} =
      {G : Family n U | ∀ j ≤ m, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ j F.field (parameterRegion U) z -
        iteratedFDerivWithin ℝ j G.field (parameterRegion U) z‖ < ε} := by
    ext G
    refine forall₂_congr fun j _ => forall₂_congr fun z hz => ?_
    have hzU : z ∈ parameterRegion U := hKU hz
    rw [iteratedFDerivWithin_of_isOpen j (isOpen_parameterRegion hU) hzU,
      iteratedFDerivWithin_of_isOpen j (isOpen_parameterRegion hU) hzU]
  rw [heq]
  exact smoothTopology_gen_isOpen F hK hKU m hε

lemma nhds_basis_smoothTopology {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U)
    {W : Set (Family n U)} (hW : @IsOpen (Family n U) (smoothTopology n U) W)
    (F₀ : Family n U) (hF₀ : F₀ ∈ W) :
    ∃ (K : Set (Ambient n)) (m : ℕ) (δ : ℝ),
      IsCompact K ∧ K ⊆ parameterRegion U ∧ 0 < δ ∧
      ∀ G : Family n U,
        (∀ j ≤ m, ∀ z ∈ K, ‖iteratedFDeriv ℝ j F₀.field z - iteratedFDeriv ℝ j G.field z‖ < δ) →
        G ∈ W := by
  revert F₀
  induction hW with
  | basic O hO =>
    rcases hO with ⟨F₁, K, m, ε, hK, hKU, hε, rfl⟩
    intro F₀ hF₀
    have hopen := isOpen_parameterRegion hU
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · refine ⟨∅, m, 1, isCompact_empty, empty_subset _, zero_lt_one, fun G _ _ _ z hz => ?_⟩
      exact False.elim hz
    · have hgap_j : ∀ j ≤ m, ∃ δ_j > 0, ∀ z ∈ K,
          ‖iteratedFDeriv ℝ j F₁.field z - iteratedFDeriv ℝ j F₀.field z‖ + δ_j < ε := by
        intro j hj
        have hcont1 : ContinuousOn (iteratedFDerivWithin ℝ j F₁.field (parameterRegion U))
            (parameterRegion U) :=
          F₁.smooth.continuousOn_iteratedFDerivWithin (mod_cast le_top) hopen.uniqueDiffOn
        have hcont0 : ContinuousOn (iteratedFDerivWithin ℝ j F₀.field (parameterRegion U))
            (parameterRegion U) :=
          F₀.smooth.continuousOn_iteratedFDerivWithin (mod_cast le_top) hopen.uniqueDiffOn
        have hcont : ContinuousOn
            (fun z => ‖iteratedFDeriv ℝ j F₁.field z - iteratedFDeriv ℝ j F₀.field z‖) K := by
          refine ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
          · exact (hcont1.mono hKU).congr fun z hz =>
              (iteratedFDerivWithin_of_isOpen j hopen (hKU hz)).symm
          · exact (hcont0.mono hKU).congr fun z hz =>
              (iteratedFDerivWithin_of_isOpen j hopen (hKU hz)).symm
        obtain ⟨z_max, hz_max, hmax⟩ := hK.exists_isMaxOn hK_ne hcont
        have hlt : ‖iteratedFDeriv ℝ j F₁.field z_max - iteratedFDeriv ℝ j F₀.field z_max‖ < ε := by
          have := hF₀ j hj z_max hz_max
          rwa [iteratedFDerivWithin_of_isOpen j hopen (hKU hz_max),
            iteratedFDerivWithin_of_isOpen j hopen (hKU hz_max)] at this
        refine ⟨(ε - ‖iteratedFDeriv ℝ j F₁.field z_max - iteratedFDeriv ℝ j F₀.field z_max‖) / 2,
          by linarith, fun z hz => ?_⟩
        have hle : ‖iteratedFDeriv ℝ j F₁.field z - iteratedFDeriv ℝ j F₀.field z‖ ≤
            ‖iteratedFDeriv ℝ j F₁.field z_max - iteratedFDeriv ℝ j F₀.field z_max‖ := hmax hz
        linarith
      classical
      choose δ_fn hδ_pos hδ_lt using fun j : Fin (m + 1) => hgap_j j (Nat.lt_succ_iff.mp j.isLt)
      obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ δ_fn Finset.univ_nonempty
      refine ⟨K, m, δ_fn j_min, hK, hKU, hδ_pos j_min, fun G hG j hj z hz => ?_⟩
      rw [iteratedFDerivWithin_of_isOpen j hopen (hKU hz),
        iteratedFDerivWithin_of_isOpen j hopen (hKU hz)]
      let jf : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
      have h1 := hG j hj z hz
      have h2 := hj_min jf (Finset.mem_univ jf)
      have h3 := hδ_lt jf z hz
      have htri : ‖iteratedFDeriv ℝ j F₁.field z - iteratedFDeriv ℝ j G.field z‖ ≤
          ‖iteratedFDeriv ℝ j F₁.field z - iteratedFDeriv ℝ j F₀.field z‖ +
          ‖iteratedFDeriv ℝ j F₀.field z - iteratedFDeriv ℝ j G.field z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
  | univ =>
    intro F₀ _
    exact ⟨∅, 0, 1, isCompact_empty, empty_subset _, zero_lt_one, fun _ _ => trivial⟩
  | inter U₁ U₂ _ _ ih₁ ih₂ =>
    intro F₀ hF₀
    obtain ⟨K₁, m₁, δ₁, hK₁, hKU₁, hδ₁, h₁⟩ := ih₁ F₀ hF₀.1
    obtain ⟨K₂, m₂, δ₂, hK₂, hKU₂, hδ₂, h₂⟩ := ih₂ F₀ hF₀.2
    refine ⟨K₁ ∪ K₂, max m₁ m₂, min δ₁ δ₂, hK₁.union hK₂, union_subset hKU₁ hKU₂,
      lt_min hδ₁ hδ₂, fun G hG => ⟨h₁ G fun j hj z hz => ?_, h₂ G fun j hj z hz => ?_⟩⟩
    · exact lt_of_lt_of_le (hG j (le_trans hj (le_max_left _ _)) z (mem_union_left _ hz))
        (min_le_left _ _)
    · exact lt_of_lt_of_le (hG j (le_trans hj (le_max_right _ _)) z (mem_union_right _ hz))
        (min_le_right _ _)
  | sUnion S _ ih =>
    intro F₀ hF₀
    rcases mem_sUnion.mp hF₀ with ⟨V, hVS, hFV⟩
    obtain ⟨K, m, δ, hK, hKU, hδ, hV⟩ := ih V hVS F₀ hFV
    exact ⟨K, m, δ, hK, hKU, hδ, fun G hG => mem_sUnion.mpr ⟨V, hVS, hV G hG⟩⟩

def TendstoJet {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : Filter ι) (m : ℕ) (K : Set E) (f : ι → E → F) (f₀ : E → F) : Prop :=
  ∀ j ≤ m, TendstoUniformlyOn (fun i x => iteratedFDeriv ℝ j (f i) x)
    (iteratedFDeriv ℝ j f₀) l K

lemma tendstoJet_mono_order {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {K : Set E} {f : ι → E → F} {f₀ : E → F}
    (h : TendstoJet l m₂ K f f₀) : TendstoJet l m₁ K f f₀ :=
  fun j hj => h j (le_trans hj hm)

lemma tendstoJet_mono_set {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {m : ℕ} {K₁ K₂ : Set E} (hK : K₁ ⊆ K₂) {f : ι → E → F} {f₀ : E → F}
    (h : TendstoJet l m K₂ f f₀) : TendstoJet l m K₁ f f₀ :=
  fun j hj => (h j hj).mono hK

lemma tendstoJet_zero_iff {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {K : Set E} {f : ι → E → F} {f₀ : E → F} :
    TendstoJet l 0 K f f₀ ↔ TendstoUniformlyOn f f₀ l K := by
  simp only [TendstoJet, Nat.le_zero, forall_eq, Metric.tendstoUniformlyOn_iff, dist_eq_norm]
  refine forall₂_congr fun ε _ => Filter.eventually_congr (Eventually.of_forall fun i => ?_)
  refine forall₂_congr fun x _ => ?_
  have hsub : iteratedFDeriv ℝ 0 f₀ x - iteratedFDeriv ℝ 0 (f i) x =
      (continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x - f i x) := by
    ext
    simp [iteratedFDeriv_zero_eq_comp]
  rw [hsub, LinearIsometryEquiv.norm_map]

lemma tendstoJet_succ_iff {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {m : ℕ} {K : Set E} {f : ι → E → F} {f₀ : E → F} :
    TendstoJet l (m + 1) K f f₀ ↔
      TendstoUniformlyOn f f₀ l K ∧
      TendstoJet l m K (fun i => fderiv ℝ (f i)) (fderiv ℝ f₀) := by
  have hnorm_eq : ∀ (j : ℕ) (a b : E → F) (x : E),
      ‖iteratedFDeriv ℝ (j + 1) a x - iteratedFDeriv ℝ (j + 1) b x‖ =
      ‖iteratedFDeriv ℝ j (fderiv ℝ a) x - iteratedFDeriv ℝ j (fderiv ℝ b) x‖ := by
    intro j a b x
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply]
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  constructor
  · intro h
    refine ⟨tendstoJet_zero_iff.mp (tendstoJet_mono_order (Nat.zero_le _) h), fun j hj => ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h (j + 1) (Nat.add_le_add_right hj 1)) ε hε]
      with i hi x hx
    simpa [dist_eq_norm, hnorm_eq] using hi x hx
  · rintro ⟨h0, hf⟩ j hj
    rcases j with _ | j
    · exact tendstoJet_zero_iff.mpr h0 0 le_rfl
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (hf j (Nat.le_of_succ_le_succ hj)) ε hε] with i hi x hx
      simpa [dist_eq_norm, hnorm_eq] using hi x hx

lemma tendstoJet_const {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : Filter ι) (m : ℕ) (K : Set E) (f₀ : E → F) :
    TendstoJet l m K (fun _ => f₀) f₀ := by
  intro j _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Eventually.of_forall fun _ _ _ => by simpa using hε

lemma tendstoJet_congr_eventually {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {m : ℕ} {K U₀ : Set E} (hU₀ : IsOpen U₀) (hKU₀ : K ⊆ U₀)
    {f g : ι → E → F} {f₀ g₀ : E → F}
    (hfg : ∀ᶠ i in l, EqOn (f i) (g i) U₀) (hfg₀ : EqOn f₀ g₀ U₀)
    (hf : TendstoJet l m K f f₀) : TendstoJet l m K g g₀ := by
  intro j hj
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hfg, Metric.tendstoUniformlyOn_iff.mp (hf j hj) ε hε] with i hi hdist x hx
  have hx_nhds : U₀ ∈ 𝓝 x := hU₀.mem_nhds (hKU₀ hx)
  have heq_i : iteratedFDeriv ℝ j (g i) x = iteratedFDeriv ℝ j (f i) x :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ (Filter.eventuallyEq_of_mem hx_nhds hi.symm) j).eq_of_nhds
  have heq_0 : iteratedFDeriv ℝ j g₀ x = iteratedFDeriv ℝ j f₀ x :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ
      (Filter.eventuallyEq_of_mem hx_nhds hfg₀.symm) j).eq_of_nhds
  rw [heq_i, heq_0]
  exact hdist x hx

lemma tendstoJet_clm_postcomp {ι E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {m : ℕ} {K U₀ : Set E} (hU₀ : IsOpen U₀) (hKU₀ : K ⊆ U₀)
    (L : F →L[ℝ] G) {f : ι → E → F} {f₀ : E → F}
    (hf_cd : ∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀)
    (hf₀_cd : ContDiffOn ℝ m f₀ U₀)
    (hf : TendstoJet l m K f f₀) :
    TendstoJet l m K (fun i x => L (f i x)) (fun x => L (f₀ x)) := by
  intro j hj
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hf_cd, Metric.tendstoUniformlyOn_iff.mp (hf j hj) (ε / (‖L‖ + 1))
    (div_pos hε (by positivity))] with i hfi hi x hx
  have hx_nhds : U₀ ∈ 𝓝 x := hU₀.mem_nhds (hKU₀ hx)
  have h1 : iteratedFDeriv ℝ j (⇑L ∘ f₀) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f₀ x) :=
    L.iteratedFDeriv_comp_left (hf₀_cd.contDiffAt hx_nhds) (mod_cast hj)
  have h2 : iteratedFDeriv ℝ j (⇑L ∘ f i) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f i) x) :=
    L.iteratedFDeriv_comp_left (hfi.contDiffAt hx_nhds) (mod_cast hj)
  change dist ((iteratedFDeriv ℝ j (⇑L ∘ f₀)) x) ((iteratedFDeriv ℝ j (⇑L ∘ f i)) x) < ε
  rw [dist_eq_norm, h1, h2]
  have hsub : L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f₀ x) -
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f i) x) =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f₀ x - iteratedFDeriv ℝ j (f i) x) := by
    ext v
    simp
  rw [hsub]
  calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f₀ x - iteratedFDeriv ℝ j (f i) x)‖
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f₀ x - iteratedFDeriv ℝ j (f i) x‖ :=
      L.norm_compContinuousMultilinearMap_le _
    _ ≤ (‖L‖ + 1) * ‖iteratedFDeriv ℝ j f₀ x - iteratedFDeriv ℝ j (f i) x‖ := by
      gcongr; linarith
    _ < (‖L‖ + 1) * (ε / (‖L‖ + 1)) := by
      have hdist := hi x hx
      rw [dist_eq_norm] at hdist
      exact mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

lemma tendstoJet_add {ι E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {m : ℕ} {K U₀ : Set E} (hU₀ : IsOpen U₀) (hKU₀ : K ⊆ U₀)
    {f g : ι → E → F} {f₀ g₀ : E → F}
    (hf_cd : ∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀)
    (hg_cd : ∀ᶠ i in l, ContDiffOn ℝ m (g i) U₀)
    (hf₀_cd : ContDiffOn ℝ m f₀ U₀)
    (hg₀_cd : ContDiffOn ℝ m g₀ U₀)
    (hf : TendstoJet l m K f f₀) (hg : TendstoJet l m K g g₀) :
    TendstoJet l m K (fun i x => f i x + g i x) (fun x => f₀ x + g₀ x) := by
  intro j hj
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hf_cd, hg_cd,
    Metric.tendstoUniformlyOn_iff.mp (hf j hj) (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (hg j hj) (ε / 2) (half_pos hε)]
    with i hfi hgi hif hig x hx
  have hx_nhds : U₀ ∈ 𝓝 x := hU₀.mem_nhds (hKU₀ hx)
  have h_add0 : iteratedFDeriv ℝ j (fun y => f₀ y + g₀ y) x =
      iteratedFDeriv ℝ j f₀ x + iteratedFDeriv ℝ j g₀ x :=
    iteratedFDeriv_add_apply ((hf₀_cd.contDiffAt hx_nhds).of_le (mod_cast hj))
      ((hg₀_cd.contDiffAt hx_nhds).of_le (mod_cast hj))
  have h_addi : iteratedFDeriv ℝ j (fun y => f i y + g i y) x =
      iteratedFDeriv ℝ j (f i) x + iteratedFDeriv ℝ j (g i) x :=
    iteratedFDeriv_add_apply ((hfi.contDiffAt hx_nhds).of_le (mod_cast hj))
      ((hgi.contDiffAt hx_nhds).of_le (mod_cast hj))
  rw [dist_eq_norm, h_add0, h_addi, add_sub_add_comm]
  have h1 := hif x hx
  have h2 := hig x hx
  rw [dist_eq_norm] at h1 h2
  linarith [norm_add_le (iteratedFDeriv ℝ j f₀ x - iteratedFDeriv ℝ j (f i) x)
    (iteratedFDeriv ℝ j g₀ x - iteratedFDeriv ℝ j (g i) x)]

lemma tendstoJet_prodMk {ι E F₁ F₂ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {l : Filter ι} {m : ℕ} {K U₀ : Set E} (hU₀ : IsOpen U₀) (hKU₀ : K ⊆ U₀)
    {f : ι → E → F₁} {g : ι → E → F₂} {f₀ : E → F₁} {g₀ : E → F₂}
    (hf_cd : ∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀)
    (hg_cd : ∀ᶠ i in l, ContDiffOn ℝ m (g i) U₀)
    (hf₀_cd : ContDiffOn ℝ m f₀ U₀)
    (hg₀_cd : ContDiffOn ℝ m g₀ U₀)
    (hf : TendstoJet l m K f f₀) (hg : TendstoJet l m K g g₀) :
    TendstoJet l m K (fun i x => (f i x, g i x)) (fun x => (f₀ x, g₀ x)) := by
  have hsum := tendstoJet_add hU₀ hKU₀
    (by filter_upwards [hf_cd] with i hi
        exact (ContinuousLinearMap.inl ℝ F₁ F₂).contDiff.comp_contDiffOn hi)
    (by filter_upwards [hg_cd] with i hi
        exact (ContinuousLinearMap.inr ℝ F₁ F₂).contDiff.comp_contDiffOn hi)
    ((ContinuousLinearMap.inl ℝ F₁ F₂).contDiff.comp_contDiffOn hf₀_cd)
    ((ContinuousLinearMap.inr ℝ F₁ F₂).contDiff.comp_contDiffOn hg₀_cd)
    (tendstoJet_clm_postcomp hU₀ hKU₀ (ContinuousLinearMap.inl ℝ F₁ F₂) hf_cd hf₀_cd hf)
    (tendstoJet_clm_postcomp hU₀ hKU₀ (ContinuousLinearMap.inr ℝ F₁ F₂) hg_cd hg₀_cd hg)
  refine tendstoJet_congr_eventually hU₀ hKU₀ ?_ ?_ hsum
  · exact Eventually.of_forall fun i x _ => Prod.ext (by simp) (by simp)
  · exact fun x _ => Prod.ext (by simp) (by simp)

lemma tendstoUniformlyOn_bilin {ι E F₁ F₂ G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : F₁ × F₂ → G} (hB : IsBoundedBilinearMap ℝ B)
    {l : Filter ι} {K : Set E} (hK : IsCompact K)
    {f : ι → E → F₁} {g : ι → E → F₂} {f₀ : E → F₁} {g₀ : E → F₂}
    (hf₀ : ContinuousOn f₀ K) (hg₀ : ContinuousOn g₀ K)
    (hf : TendstoUniformlyOn f f₀ l K) (hg : TendstoUniformlyOn g g₀ l K) :
    TendstoUniformlyOn (fun i x => B (f i x, g i x)) (fun x => B (f₀ x, g₀ x)) l K := by
  obtain ⟨C, hC_pos, hB_le⟩ := hB.bound
  obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn hf₀
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn hg₀
  let M : ℝ := max 1 (max Mf Mg + 1)
  have hM_pos : 0 < M := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := min 1 (ε / (2 * C * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf δ hδ_pos,
    Metric.tendstoUniformlyOn_iff.mp hg δ hδ_pos] with i hfi hgi x hx
  have hdf : ‖f i x - f₀ x‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hfi x hx
  have hdg : ‖g i x - g₀ x‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hgi x hx
  have hfi_norm : ‖f i x‖ ≤ M := by
    have h1 := hMf x hx
    have h2 : ‖f i x‖ ≤ ‖f₀ x‖ + ‖f i x - f₀ x‖ := norm_le_insert' _ _
    have h3 : δ ≤ 1 := min_le_left _ _
    have h4a : Mf ≤ max Mf Mg := le_max_left _ _
    have h4b : max Mf Mg + 1 ≤ M := le_max_right _ _
    linarith
  have hg₀_norm : ‖g₀ x‖ ≤ M := by
    have h1 := hMg x hx
    have h4a : Mg ≤ max Mf Mg := le_max_right _ _
    have h4b : max Mf Mg + 1 ≤ M := le_max_right _ _
    linarith
  have hsplit : B (f₀ x, g₀ x) - B (f i x, g i x) =
      B (f₀ x - f i x, g₀ x) + B (f i x, g₀ x - g i x) := by
    simp only [hB.map_sub_left, hB.map_sub_right, sub_add_sub_cancel]
  rw [dist_eq_norm, hsplit]
  have hb1 : ‖B (f₀ x - f i x, g₀ x)‖ ≤ C * ‖f₀ x - f i x‖ * ‖g₀ x‖ := hB_le _ _
  have hb2 : ‖B (f i x, g₀ x - g i x)‖ ≤ C * ‖f i x‖ * ‖g₀ x - g i x‖ := hB_le _ _
  rw [norm_sub_rev (f₀ x) (f i x)] at hb1
  rw [norm_sub_rev (g₀ x) (g i x)] at hb2
  have hδ_le : δ ≤ ε / (2 * C * M) := min_le_right _ _
  have hterm1 : C * ‖f i x - f₀ x‖ * ‖g₀ x‖ < ε / 2 := by
    calc C * ‖f i x - f₀ x‖ * ‖g₀ x‖
      _ ≤ C * ‖f i x - f₀ x‖ * M := by gcongr
      _ < C * δ * M := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdf hC_pos) hM_pos
      _ ≤ C * (ε / (2 * C * M)) * M := by gcongr
      _ = ε / 2 := by field_simp
  have hterm2 : C * ‖f i x‖ * ‖g i x - g₀ x‖ < ε / 2 := by
    calc C * ‖f i x‖ * ‖g i x - g₀ x‖
      _ ≤ C * M * ‖g i x - g₀ x‖ := by gcongr
      _ < C * M * δ := mul_lt_mul_of_pos_left hdg (mul_pos hC_pos hM_pos)
      _ ≤ C * M * (ε / (2 * C * M)) := by gcongr
      _ = ε / 2 := by field_simp
  linarith [norm_add_le (B (f₀ x - f i x, g₀ x)) (B (f i x, g₀ x - g i x))]

lemma tendstoJet_bilin {m : ℕ} :
    ∀ {ι E F₁ F₂ G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {B : F₁ × F₂ → G}, IsBoundedBilinearMap ℝ B →
      ∀ {l : Filter ι} {K U₀ : Set E}, IsCompact K → IsOpen U₀ → K ⊆ U₀ →
      ∀ {f : ι → E → F₁} {g : ι → E → F₂} {f₀ : E → F₁} {g₀ : E → F₂},
      (∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀) →
      (∀ᶠ i in l, ContDiffOn ℝ m (g i) U₀) →
      ContDiffOn ℝ m f₀ U₀ →
      ContDiffOn ℝ m g₀ U₀ →
      TendstoJet l m K f f₀ → TendstoJet l m K g g₀ →
      TendstoJet l m K (fun i x => B (f i x, g i x)) (fun x => B (f₀ x, g₀ x)) := by
  induction m with
  | zero =>
    intro ι E F₁ F₂ G _ _ _ _ _ _ _ _ B hB l K U₀ hK _ hKU₀ f g f₀ g₀ _ _ hf₀_cd hg₀_cd hf hg
    exact tendstoJet_zero_iff.mpr (tendstoUniformlyOn_bilin hB hK
      (hf₀_cd.continuousOn.mono hKU₀) (hg₀_cd.continuousOn.mono hKU₀)
      (tendstoJet_zero_iff.mp hf) (tendstoJet_zero_iff.mp hg))
  | succ m ih =>
    intro ι E F₁ F₂ G _ _ _ _ _ _ _ _ B hB l K U₀ hK hU₀ hKU₀ f g f₀ g₀
      hf_cd hg_cd hf₀_cd hg₀_cd hf hg
    rw [tendstoJet_succ_iff]
    obtain ⟨hf0, hfd⟩ := tendstoJet_succ_iff.mp hf
    obtain ⟨hg0, hgd⟩ := tendstoJet_succ_iff.mp hg
    refine ⟨tendstoUniformlyOn_bilin hB hK (hf₀_cd.continuousOn.mono hKU₀)
      (hg₀_cd.continuousOn.mono hKU₀) hf0 hg0, ?_⟩
    let B₁ : F₁ × (E →L[ℝ] F₂) → (E →L[ℝ] G) := fun p =>
      (hB.toContinuousLinearMap p.1).comp p.2
    let B₂ : (E →L[ℝ] F₁) × F₂ → (E →L[ℝ] G) := fun p =>
      (hB.toContinuousLinearMap.flip p.2).comp p.1
    have hB₁ : IsBoundedBilinearMap ℝ B₁ :=
      (ContinuousLinearMap.compL ℝ E F₂ G ∘L hB.toContinuousLinearMap).isBoundedBilinearMap
    have hB₂ : IsBoundedBilinearMap ℝ B₂ :=
      { add_left := fun x₁ x₂ y => by ext v; simp [B₂]
        smul_left := fun c x y => by ext v; simp [B₂]
        add_right := fun x y₁ y₂ => by ext v; simp [B₂]
        smul_right := fun c x y => by ext v; simp [B₂]
        bound := ⟨‖hB.toContinuousLinearMap.flip‖ + 1, by positivity, fun x y => by
          calc ‖(hB.toContinuousLinearMap.flip y).comp x‖
            _ ≤ ‖hB.toContinuousLinearMap.flip y‖ * ‖x‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (‖hB.toContinuousLinearMap.flip‖ * ‖y‖) * ‖x‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ ((‖hB.toContinuousLinearMap.flip‖ + 1) * ‖y‖) * ‖x‖ := by
              gcongr; linarith
            _ = (‖hB.toContinuousLinearMap.flip‖ + 1) * ‖x‖ * ‖y‖ := by ring⟩ }
    have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
    have hfderiv_eq : ∀ (a : E → F₁) (b : E → F₂),
        ContDiffOn ℝ (m + 1 : ℕ) a U₀ → ContDiffOn ℝ (m + 1 : ℕ) b U₀ →
        EqOn (fun x => B₁ (a x, fderiv ℝ b x) + B₂ (fderiv ℝ a x, b x))
          (fderiv ℝ (fun x => B (a x, b x))) U₀ := by
      intro a b ha hb x hx
      have hx_nhds : U₀ ∈ 𝓝 x := hU₀.mem_nhds hx
      have hda : HasFDerivAt a (fderiv ℝ a x) x :=
        ((ha.contDiffAt hx_nhds).differentiableAt hne).hasFDerivAt
      have hdb : HasFDerivAt b (fderiv ℝ b x) x :=
        ((hb.contDiffAt hx_nhds).differentiableAt hne).hasFDerivAt
      have hdB : HasFDerivAt (fun y => B (a y, b y)) (hB.deriv (a x, b x) ∘L
          (fderiv ℝ a x).prod (fderiv ℝ b x)) x :=
        (hB.hasFDerivAt (a x, b x)).comp x (hda.prodMk hdb)
      rw [hdB.fderiv]
      ext v
      simp [B₁, B₂, IsBoundedBilinearMap.deriv]
    have hf_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀ := by
      filter_upwards [hf_cd] with i hi; exact hi.of_le (by norm_cast; omega)
    have hg_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (g i) U₀ := by
      filter_upwards [hg_cd] with i hi; exact hi.of_le (by norm_cast; omega)
    have hfd_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (fderiv ℝ (f i)) U₀ := by
      filter_upwards [hf_cd] with i hi
      exact hi.fderiv_of_isOpen hU₀ (by norm_cast)
    have hgd_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (fderiv ℝ (g i)) U₀ := by
      filter_upwards [hg_cd] with i hi
      exact hi.fderiv_of_isOpen hU₀ (by norm_cast)
    have hf₀_cd_m : ContDiffOn ℝ m f₀ U₀ := hf₀_cd.of_le (by norm_cast; omega)
    have hg₀_cd_m : ContDiffOn ℝ m g₀ U₀ := hg₀_cd.of_le (by norm_cast; omega)
    have hfd₀_cd_m : ContDiffOn ℝ m (fderiv ℝ f₀) U₀ :=
      hf₀_cd.fderiv_of_isOpen hU₀ (by norm_cast)
    have hgd₀_cd_m : ContDiffOn ℝ m (fderiv ℝ g₀) U₀ :=
      hg₀_cd.fderiv_of_isOpen hU₀ (by norm_cast)
    have hj1 := ih hB₁ hK hU₀ hKU₀ hf_cd_m hgd_cd_m hf₀_cd_m hgd₀_cd_m
      (tendstoJet_mono_order (Nat.le_succ m) hf) hgd
    have hj2 := ih hB₂ hK hU₀ hKU₀ hfd_cd_m hg_cd_m hfd₀_cd_m hg₀_cd_m
      hfd (tendstoJet_mono_order (Nat.le_succ m) hg)
    have hsum := tendstoJet_add hU₀ hKU₀
      (by filter_upwards [hf_cd_m, hgd_cd_m] with i ha hb
          exact hB₁.contDiff.comp_contDiffOn (ha.prodMk hb))
      (by filter_upwards [hfd_cd_m, hg_cd_m] with i ha hb
          exact hB₂.contDiff.comp_contDiffOn (ha.prodMk hb))
      (hB₁.contDiff.comp_contDiffOn (hf₀_cd_m.prodMk hgd₀_cd_m))
      (hB₂.contDiff.comp_contDiffOn (hfd₀_cd_m.prodMk hg₀_cd_m))
      hj1 hj2
    refine tendstoJet_congr_eventually hU₀ hKU₀ ?_ (hfderiv_eq f₀ g₀ hf₀_cd hg₀_cd) hsum
    filter_upwards [hf_cd, hg_cd] with i hfi hgi
    exact hfderiv_eq (f i) (g i) hfi hgi

lemma tendstoUniformlyOn_comp {ι E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {K : Set E} {K' : Set F}
    (hK : IsCompact K) (hK' : IsCompact K')
    {f : ι → E → F} {f₀ : E → F} {g : ι → F → G} {g₀ : F → G}
    (hf₀_cont : ContinuousOn f₀ K) (hg₀_cont : ContinuousOn g₀ K')
    (hmap : f₀ '' K ⊆ interior K')
    (hf : TendstoUniformlyOn f f₀ l K) (hg : TendstoUniformlyOn g g₀ l K') :
    TendstoUniformlyOn (fun i x => g i (f i x)) (fun x => g₀ (f₀ x)) l K := by
  have hev_mem : ∀ᶠ i in l, ∀ x ∈ K, f i x ∈ K' := by
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact Eventually.of_forall fun _ _ hx => False.elim hx
    · obtain ⟨δ, hδ, hthick⟩ := (hK.image_of_continuousOn hf₀_cont).exists_thickening_subset_open
        isOpen_interior hmap
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf δ hδ] with i hi x hx
      have hmem_th : f i x ∈ Metric.thickening δ (f₀ '' K) :=
        Metric.mem_thickening_iff.mpr ⟨f₀ x, mem_image_of_mem f₀ hx, by
          simpa [dist_comm] using hi x hx⟩
      exact interior_subset (hthick hmem_th)
  have huc : UniformContinuousOn g₀ K' := hK'.uniformContinuousOn_of_continuous hg₀_cont
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  filter_upwards [hev_mem,
    Metric.tendstoUniformlyOn_iff.mp hf δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hg (ε / 2) (half_pos hε)] with i hmem hfi hgi x hx
  have hfx_K' : f₀ x ∈ K' := interior_subset (hmap (mem_image_of_mem f₀ hx))
  have hfix_K' : f i x ∈ K' := hmem x hx
  have h1 : dist (g₀ (f₀ x)) (g₀ (f i x)) < ε / 2 :=
    huc_δ (f₀ x) hfx_K' (f i x) hfix_K' (hfi x hx)
  have h2 : dist (g₀ (f i x)) (g i (f i x)) < ε / 2 := hgi (f i x) hfix_K'
  linarith [dist_triangle (g₀ (f₀ x)) (g₀ (f i x)) (g i (f i x))]

lemma tendstoJet_comp {m : ℕ} :
    ∀ {ι E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {l : Filter ι} {K U₀ : Set E} {K' U' : Set F},
      IsCompact K → IsOpen U₀ → K ⊆ U₀ →
      IsCompact K' → IsOpen U' → K' ⊆ U' →
      ∀ {f : ι → E → F} {f₀ : E → F} {g : ι → F → G} {g₀ : F → G},
      (∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀) →
      ContDiffOn ℝ m f₀ U₀ →
      (∀ᶠ i in l, ContDiffOn ℝ m (g i) U') →
      ContDiffOn ℝ m g₀ U' →
      (∀ᶠ i in l, MapsTo (f i) U₀ U') →
      MapsTo f₀ U₀ U' →
      f₀ '' K ⊆ interior K' →
      TendstoJet l m K f f₀ → TendstoJet l m K' g g₀ →
      TendstoJet l m K (fun i x => g i (f i x)) (fun x => g₀ (f₀ x)) := by
  induction m with
  | zero =>
    intro ι E F G _ _ _ _ _ _ l K _ K' _ hK _ hKU₀ hK' _ hK'U' f f₀ g g₀
      _ hf₀_cd _ hg₀_cd _ _ hmap hf hg
    exact tendstoJet_zero_iff.mpr (tendstoUniformlyOn_comp hK hK'
      (hf₀_cd.continuousOn.mono hKU₀) (hg₀_cd.continuousOn.mono hK'U') hmap
      (tendstoJet_zero_iff.mp hf) (tendstoJet_zero_iff.mp hg))
  | succ m ih =>
    intro ι E F G _ _ _ _ _ _ l K U₀ K' U' hK hU₀ hKU₀ hK' hU' hK'U' f f₀ g g₀
      hf_cd hf₀_cd hg_cd hg₀_cd hmap_U hmap₀_U hmap hf hg
    rw [tendstoJet_succ_iff]
    obtain ⟨hf0, hfd⟩ := tendstoJet_succ_iff.mp hf
    obtain ⟨hg0, hgd⟩ := tendstoJet_succ_iff.mp hg
    refine ⟨tendstoUniformlyOn_comp hK hK' (hf₀_cd.continuousOn.mono hKU₀)
      (hg₀_cd.continuousOn.mono hK'U') hmap hf0 hg0, ?_⟩
    have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
    have hf_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀ := by
      filter_upwards [hf_cd] with i hi; exact hi.of_le (by norm_cast; omega)
    have hfd_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (fderiv ℝ (f i)) U₀ := by
      filter_upwards [hf_cd] with i hi; exact hi.fderiv_of_isOpen hU₀ (by norm_cast)
    have hgd_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (fderiv ℝ (g i)) U' := by
      filter_upwards [hg_cd] with i hi; exact hi.fderiv_of_isOpen hU' (by norm_cast)
    have hf₀_cd_m : ContDiffOn ℝ m f₀ U₀ := hf₀_cd.of_le (by norm_cast; omega)
    have hfd₀_cd_m : ContDiffOn ℝ m (fderiv ℝ f₀) U₀ :=
      hf₀_cd.fderiv_of_isOpen hU₀ (by norm_cast)
    have hgd₀_cd_m : ContDiffOn ℝ m (fderiv ℝ g₀) U' :=
      hg₀_cd.fderiv_of_isOpen hU' (by norm_cast)
    have hcomp_inner := ih hK hU₀ hKU₀ hK' hU' hK'U' hf_cd_m hf₀_cd_m hgd_cd_m hgd₀_cd_m
      hmap_U hmap₀_U hmap (tendstoJet_mono_order (Nat.le_succ m) hf) hgd
    have hbilin := tendstoJet_bilin isBoundedBilinearMap_comp hK hU₀ hKU₀
      (by filter_upwards [hgd_cd_m, hf_cd_m, hmap_U] with i hgi hfi hmi
          exact hgi.comp hfi hmi)
      hfd_cd_m
      (hgd₀_cd_m.comp hf₀_cd_m hmap₀_U)
      hfd₀_cd_m
      hcomp_inner hfd
    have hchain : ∀ (a : E → F) (b : F → G),
        ContDiffOn ℝ (m + 1 : ℕ) a U₀ → ContDiffOn ℝ (m + 1 : ℕ) b U' → MapsTo a U₀ U' →
        EqOn (fun x => (fderiv ℝ b (a x)).comp (fderiv ℝ a x))
          (fderiv ℝ (fun x => b (a x))) U₀ := by
      intro a b ha hb hma x hx
      have hx_nhds : U₀ ∈ 𝓝 x := hU₀.mem_nhds hx
      have hax_nhds : U' ∈ 𝓝 (a x) := hU'.mem_nhds (hma hx)
      exact (fderiv_comp x ((hb.contDiffAt hax_nhds).differentiableAt hne)
        ((ha.contDiffAt hx_nhds).differentiableAt hne)).symm
    refine tendstoJet_congr_eventually hU₀ hKU₀ ?_ (hchain f₀ g₀ hf₀_cd hg₀_cd hmap₀_U) hbilin
    filter_upwards [hf_cd, hg_cd, hmap_U] with i hfi hgi hmi
    exact hchain (f i) (g i) hfi hgi hmi

lemma tendstoJet_comp_proper {ι E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {m : ℕ} {K U₀ : Set E} {K' U' : Set F}
    (hK : IsCompact K) (hU₀ : IsOpen U₀) (hKU₀ : K ⊆ U₀)
    (hK' : IsCompact K') (hU' : IsOpen U') (hK'U' : K' ⊆ U')
    {f : ι → E → F} {f₀ : E → F} {g : ι → F → G} {g₀ : F → G}
    (hf_cd : ∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀)
    (hf₀_cd : ContDiffOn ℝ m f₀ U₀)
    (hg_cd : ∀ᶠ i in l, ContDiffOn ℝ m (g i) U')
    (hg₀_cd : ContDiffOn ℝ m g₀ U')
    (hmap : f₀ '' K ⊆ interior K')
    (hf : TendstoJet l m U₀ f f₀) (hg : TendstoJet l m K' g g₀) :
    TendstoJet l m K (fun i x => g i (f i x)) (fun x => g₀ (f₀ x)) := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · intro j _
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun _ _ => Eventually.of_forall fun _ _ hx => False.elim hx
  · have hV : IsOpen (U₀ ∩ f₀ ⁻¹' interior K') :=
      hf₀_cd.continuousOn.isOpen_inter_preimage hU₀ isOpen_interior
    have hKV : K ⊆ U₀ ∩ f₀ ⁻¹' interior K' := fun x hx => ⟨hKU₀ hx, hmap (mem_image_of_mem f₀ hx)⟩
    obtain ⟨r, hr_pos, hcth⟩ := hK.exists_cthickening_subset_open hV hKV
    let U₁ := Metric.thickening r K
    let K₁ := Metric.cthickening r K
    have hU₁_open : IsOpen U₁ := Metric.isOpen_thickening
    have hK₁_compact : IsCompact K₁ := hK.cthickening
    have hKU₁ : K ⊆ U₁ := Metric.self_subset_thickening hr_pos K
    have hU₁K₁ : U₁ ⊆ K₁ := Metric.thickening_subset_cthickening r K
    have hK₁U₀ : K₁ ⊆ U₀ := fun x hx => (hcth hx).1
    have hU₁U₀ : U₁ ⊆ U₀ := hU₁K₁.trans hK₁U₀
    have hf₀_K₁ : f₀ '' K₁ ⊆ interior K' := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hcth hx).2
    obtain ⟨δ, hδ_pos, hth_K'⟩ := (hK₁_compact.image_of_continuousOn
      (hf₀_cd.continuousOn.mono hK₁U₀)).exists_thickening_subset_open isOpen_interior hf₀_K₁
    have hf_U₁ := tendstoJet_mono_set hK₁U₀ hf
    have hf0_K₁ := tendstoJet_zero_iff.mp (tendstoJet_mono_order (Nat.zero_le m) hf_U₁)
    have hmap_U₁ : ∀ᶠ i in l, MapsTo (f i) U₁ U' := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf0_K₁ δ hδ_pos] with i hi x hx
      have hxK₁ : x ∈ K₁ := hU₁K₁ hx
      have hth : f i x ∈ Metric.thickening δ (f₀ '' K₁) :=
        Metric.mem_thickening_iff.mpr ⟨f₀ x, mem_image_of_mem f₀ hxK₁, by
          simpa [dist_comm] using hi x hxK₁⟩
      exact hK'U' (interior_subset (hth_K' hth))
    have hmap₀_U₁ : MapsTo f₀ U₁ U' := fun x hx =>
      hK'U' (interior_subset (hf₀_K₁ (mem_image_of_mem f₀ (hU₁K₁ hx))))
    exact tendstoJet_comp hK hU₁_open hKU₁ hK' hU' hK'U'
      (by filter_upwards [hf_cd] with i hi; exact hi.mono hU₁U₀)
      (hf₀_cd.mono hU₁U₀) hg_cd hg₀_cd hmap_U₁ hmap₀_U₁ hmap
      (tendstoJet_mono_set hKU₀ hf) hg

lemma partial_iteratedDeriv_eq {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {g : P × ℝ → ℝ} {U₀ : Set (P × ℝ)} (hU₀ : IsOpen U₀)
    {m : ℕ} (hg : ContDiffOn ℝ m g U₀) {b : P} {u : ℝ} (hbu : (b, u) ∈ U₀)
    {j : ℕ} (hj : j ≤ m) :
    iteratedDeriv j (fun w => g (b, w)) u =
      iteratedFDeriv ℝ j g (b, u) (fun _ => ((0 : P), (1 : ℝ))) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU₀ (b, u) hbu
  let β : ContDiffBump (b, u) := ⟨r / 3, r / 2, by linarith, by linarith⟩
  let g_glob : P × ℝ → ℝ := fun z => β z * g z
  have hg_glob_cd : ContDiff ℝ m g_glob := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : dist z (b, u) < 2 * r / 3
    · have hzU : z ∈ U₀ := hr_sub (by simpa using lt_trans hz (by linarith))
      exact β.contDiffAt.mul (hg.contDiffAt (hU₀.mem_nhds hzU))
    · have hzero : g_glob =ᶠ[𝓝 z] 0 := by
        have hopen_out : IsOpen {y : P × ℝ | r / 2 < dist y (b, u)} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        have hz_out : r / 2 < dist z (b, u) := by linarith [not_lt.mp hz]
        filter_upwards [hopen_out.mem_nhds hz_out] with y hy
        simp [g_glob, β.zero_of_le_dist (le_of_lt hy)]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hev_bu : g_glob =ᶠ[𝓝 (b, u)] g := by
    filter_upwards [Metric.ball_mem_nhds (b, u) (by linarith : 0 < r / 3)] with z hz
    have hone : β z = 1 := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp [g_glob, hone]
  have hev_u : (fun w => g_glob (b, w)) =ᶠ[𝓝 u] (fun w => g (b, w)) := by
    have hcont : ContinuousAt (fun w : ℝ => (b, w)) u := by fun_prop
    exact hcont.eventually hev_bu
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have h1 : iteratedFDeriv ℝ j (fun w => g (b, w)) u =
      iteratedFDeriv ℝ j (fun w => g_glob (b, w)) u :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ hev_u.symm j).eq_of_nhds
  have h2 : iteratedFDeriv ℝ j g (b, u) = iteratedFDeriv ℝ j g_glob (b, u) :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ hev_bu.symm j).eq_of_nhds
  rw [h1, h2]
  let L : ℝ →L[ℝ] P × ℝ := ContinuousLinearMap.inr ℝ P ℝ
  let h_shift : P × ℝ → ℝ := fun z => g_glob ((b, 0) + z)
  have hshift_cd : ContDiff ℝ m h_shift :=
    hg_glob_cd.comp (contDiff_const.add contDiff_id)
  have hfun : (fun w => g_glob (b, w)) = h_shift ∘ ⇑L := by
    funext w; simp [h_shift, L]
  rw [hfun, L.iteratedFDeriv_comp_right hshift_cd u (mod_cast hj)]
  have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g_glob) j (b, (0 : ℝ)) (L u)
  have hbu_eq : (b, (0 : ℝ)) + L u = (b, u) := by simp [L]
  rw [hbu_eq] at hadd
  change ((iteratedFDeriv ℝ j (fun z => g_glob ((b, 0) + z)) (L u)).compContinuousLinearMap
    fun _ => L) (fun _ => 1) = _
  rw [hadd]
  simp [L]

lemma norm_partial_iteratedDeriv_sub_le {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {g₁ g₂ : P × ℝ → ℝ} {U₀ : Set (P × ℝ)} (hU₀ : IsOpen U₀)
    {m : ℕ} (hg₁ : ContDiffOn ℝ m g₁ U₀) (hg₂ : ContDiffOn ℝ m g₂ U₀)
    {b : P} {u : ℝ} (hbu : (b, u) ∈ U₀) {j : ℕ} (hj : j ≤ m) :
    ‖iteratedDeriv j (fun w => g₁ (b, w)) u - iteratedDeriv j (fun w => g₂ (b, w)) u‖ ≤
      ‖iteratedFDeriv ℝ j g₁ (b, u) - iteratedFDeriv ℝ j g₂ (b, u)‖ := by
  rw [partial_iteratedDeriv_eq hU₀ hg₁ hbu hj, partial_iteratedDeriv_eq hU₀ hg₂ hbu hj]
  let v₀ : P × ℝ := (0, 1)
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀, Prod.norm_def]
  change ‖(iteratedFDeriv ℝ j g₁ (b, u) - iteratedFDeriv ℝ j g₂ (b, u)) (fun _ => v₀)‖ ≤ _
  calc ‖(iteratedFDeriv ℝ j g₁ (b, u) - iteratedFDeriv ℝ j g₂ (b, u)) (fun _ => v₀)‖
    _ ≤ ‖iteratedFDeriv ℝ j g₁ (b, u) - iteratedFDeriv ℝ j g₂ (b, u)‖ * ∏ _ : Fin j, ‖v₀‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ j g₁ (b, u) - iteratedFDeriv ℝ j g₂ (b, u)‖ := by simp [hv₀]

lemma iteratedDeriv_comp_eq_of_sub_id_eq_zero {m : ℕ} :
    ∀ {B h : ℝ → ℝ} {u : ℝ},
      ContDiffAt ℝ m B u → ContDiffAt ℝ m h u →
      (∀ k ≤ m, iteratedDeriv k (fun w => h w - w) u = 0) →
      ∀ k ≤ m, iteratedDeriv k (B ∘ h) u = iteratedDeriv k B u := by
  induction m with
  | zero =>
    intro B h u _ _ hjet k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    have h0 : h u - u = 0 := by simpa using hjet 0 le_rfl
    have hu : h u = u := sub_eq_zero.mp h0
    simp [hu]
  | succ m ih =>
    intro B h u hB hh hjet k hk
    have h0 : h u = u := sub_eq_zero.mp (by simpa using hjet 0 (Nat.zero_le _))
    rcases k with _ | k
    · simp [h0]
    · have hk_le : k ≤ m := Nat.le_of_succ_le_succ hk
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      
      obtain ⟨U_B, hUB_mem, hB_on⟩ := hB.contDiffOn (m := (m + 1 : ℕ)) le_rfl (by simp)
      obtain ⟨U_h, hUh_mem, hh_on⟩ := hh.contDiffOn (m := (m + 1 : ℕ)) le_rfl (by simp)
      let V_B := interior U_B
      let V_h := interior U_h ∩ h ⁻¹' V_B
      have hVB_nhds : V_B ∈ 𝓝 u := interior_mem_nhds.mpr hUB_mem
      have hVh_nhds : V_h ∈ 𝓝 u := Filter.inter_mem (interior_mem_nhds.mpr hUh_mem)
        (hh.continuousAt.preimage_mem_nhds (by rwa [h0]))
      have hderiv_ev : deriv (B ∘ h) =ᶠ[𝓝 u] fun w => deriv B (h w) * deriv h w := by
        filter_upwards [hVh_nhds] with w hw
        have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
        have hdB : DifferentiableAt ℝ B (h w) :=
          ((hB_on.contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hw.2)
            interior_subset)).differentiableAt hne)
        have hdh : DifferentiableAt ℝ h w :=
          ((hh_on.contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hw.1)
            interior_subset)).differentiableAt hne)
        exact deriv_comp w hdB hdh
      have heq_d : iteratedDeriv k (deriv (B ∘ h)) u =
          iteratedDeriv k (fun w => deriv B (h w) * deriv h w) u := by
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
          (Filter.EventuallyEq.iteratedFDeriv ℝ hderiv_ev k).eq_of_nhds]
      rw [heq_d]
      have hdB_at : ContDiffAt ℝ m (deriv B) u :=
        ((hB_on.mono interior_subset).deriv_of_isOpen isOpen_interior (by norm_cast)).contDiffAt
          hVB_nhds
      have hdh_at : ContDiffAt ℝ m (deriv h) u :=
        ((hh_on.mono interior_subset).deriv_of_isOpen isOpen_interior (by norm_cast)).contDiffAt
          (interior_mem_nhds.mpr hUh_mem)
      have hdBh_at : ContDiffAt ℝ m (deriv B ∘ h) u := by
        refine (ContDiffAt.comp u ?_ (hh.of_le (by norm_cast; omega)))
        rwa [h0]
      have hprod := iteratedDeriv_mul (x := u) (n := k)
        (hdBh_at.of_le (mod_cast hk_le)) (hdh_at.of_le (mod_cast hk_le))
      change iteratedDeriv k ((deriv B ∘ h) * deriv h) u = iteratedDeriv k (deriv B) u
      rw [hprod]
      
      have hdh_jet : ∀ j ≤ m, iteratedDeriv j (deriv h) u = if j = 0 then 1 else 0 := by
        intro j hj
        have hsub_ev : (fun w => deriv h w - 1) =ᶠ[𝓝 u] deriv (fun w => h w - w) := by
          filter_upwards [interior_mem_nhds.mpr hUh_mem] with w hw
          have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
          have hdh_w : DifferentiableAt ℝ h w :=
            ((hh_on.contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hw)
              interior_subset)).differentiableAt hne)
          change deriv h w - 1 = deriv (h - id) w
          rw [deriv_sub hdh_w differentiableAt_id, deriv_id]
        have hzero : iteratedDeriv j (fun w => deriv h w - 1) u = 0 := by
          have h1 : iteratedDeriv j (fun w => deriv h w - 1) u =
              iteratedDeriv j (deriv (fun w => h w - w)) u := by
            rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
              (Filter.EventuallyEq.iteratedFDeriv ℝ hsub_ev j).eq_of_nhds]
          rw [h1, ← iteratedDeriv_succ']
          exact hjet (j + 1) (Nat.add_le_add_right hj 1)
        have hsub_j : iteratedDeriv j (fun w => deriv h w - 1) u =
            iteratedDeriv j (deriv h) u - iteratedDeriv j (fun _ : ℝ => (1 : ℝ)) u :=
          iteratedDeriv_sub (x := u) (n := j)
            (hdh_at.of_le (mod_cast hj)) (contDiffAt_const (c := (1 : ℝ)))
        rcases j with _ | j
        · simp only [if_true, iteratedDeriv_zero] at hzero ⊢
          linarith
        · simp only [Nat.succ_ne_zero, if_false]
          have hc : iteratedDeriv (j + 1) (fun _ : ℝ => (1 : ℝ)) u = 0 := by
            rw [iteratedDeriv_succ']
            have hd0 : deriv (fun _ : ℝ => (1 : ℝ)) = 0 := by ext; exact deriv_const _ 1
            rw [hd0]
            simp
          linarith
      have hsum_eq : ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i (deriv B ∘ h) u * iteratedDeriv (k - i) (deriv h) u =
          iteratedDeriv k (deriv B ∘ h) u := by
        rw [Finset.sum_eq_single k]
        · have h0' := hdh_jet 0 (Nat.zero_le m)
          simp [h0']
        · intro i hi hik
          have hi_lt : i < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hik
          have hki_pos : k - i ≠ 0 := Nat.sub_ne_zero_of_lt hi_lt
          have hki_le : k - i ≤ m := le_trans (Nat.sub_le k i) hk_le
          rw [hdh_jet (k - i) hki_le, if_neg hki_pos, mul_zero]
        · intro hk_not
          exact False.elim (hk_not (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      rw [hsum_eq]
      exact ih hdB_at (hh.of_le (by norm_cast; omega))
        (fun j hj => hjet j (le_trans hj (Nat.le_succ m))) k hk_le

def IsNiceVF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) : Prop :=
  ContDiff ℝ ∞ V ∧ HasCompactSupport V

lemma isNiceVF_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} (hV : IsNiceVF V) : IsNiceVF (-V) :=
  ⟨hV.1.neg, hV.2.neg⟩

lemma isNiceVF_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} (hV : IsNiceVF V) :
    ∃ (M L : ℝ≥0), (∀ x, ‖V x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ V x‖ ≤ L) ∧ LipschitzWith L V := by
  obtain ⟨M₀, hM₀⟩ := hV.2.exists_bound_of_continuous hV.1.continuous
  have hf_supp : HasCompactSupport (fderiv ℝ V) := hV.2.fderiv ℝ
  have hf_cont : Continuous (fderiv ℝ V) :=
    (hV.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero
  obtain ⟨L₀, hL₀⟩ := hf_supp.exists_bound_of_continuous hf_cont
  let M : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  have hM : ∀ x, ‖V x‖ ≤ M := fun x => le_trans (hM₀ x) (le_max_left _ _)
  have hL : ∀ x, ‖fderiv ℝ V x‖ ≤ L := fun x => le_trans (hL₀ x) (le_max_left _ _)
  have hLip : LipschitzWith L V :=
    lipschitzWith_of_nnnorm_fderiv_le (hV.1.differentiable (by simp)) fun x => hL x
  exact ⟨M, L, hM, hL, hLip⟩

lemma lipschitzWith_neg_vf {E : Type} [NormedAddCommGroup E] {L : ℝ≥0} {V : E → E}
    (hLip : LipschitzWith L V) : LipschitzWith L (-V) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Pi.neg_apply, dist_neg_neg] using hLip.dist_le_mul x y

lemma iteratedFDeriv_zero_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (0 : E → F) x = 0 :=
  congr_fun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := E) (F := F) (n := j)) x

def globalFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) (p : E × ℝ) : E :=
  by
    classical
    exact if h : ∃ γ : ℝ → E, γ 0 = p.1 ∧ ∀ t, HasDerivAt γ (V (γ t)) t
      then Classical.choose h p.2 else p.1

lemma exists_global_integral_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  obtain ⟨M, L, hM, _, hLip⟩ := isNiceVF_bounds hV
  have hlocal : ∀ N : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Ioo (-(N + 2 : ℝ)) (N + 2 : ℝ), HasDerivAt α (V (α t)) t := by
    intro N
    let T : ℝ := N + 2
    have hT_pos : 0 < T := by positivity
    let t₀ : Icc (-T) T := ⟨0, by linarith, by linarith⟩
    let TN : ℝ≥0 := ⟨T, hT_pos.le⟩
    let a : ℝ≥0 := M * TN + 1
    have hpl : IsPicardLindelof (fun _ : ℝ => V) t₀ x₀ a 0 M L :=
      { lipschitzOnWith := fun _ _ => hLip.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hM x
        mul_max_le := by
          change (M : ℝ) * max (T - 0) (0 - -T) ≤ (a : ℝ) - 0
          have hmax : max (T - 0) (0 - -T) = T := by
            simp only [sub_zero, zero_sub, neg_neg, max_self]
          rw [hmax]
          change (M : ℝ) * T ≤ (M : ℝ) * T + 1 - 0
          linarith }
    obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨α, hα0, fun t ht => ?_⟩
    exact (hαd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  choose α hα0 hαd using hlocal
  have h_agree : ∀ (N₁ N₂ : ℕ), N₁ ≤ N₂ →
      EqOn (α N₁) (α N₂) (Ioo (-(N₁ + 2 : ℝ)) (N₁ + 2 : ℝ)) := by
    intro N₁ N₂ hle
    have hpos1 : (0 : ℝ) < (N₁ : ℝ) + 2 := by positivity
    have h0_mem : (0 : ℝ) ∈ Ioo (-(N₁ + 2 : ℝ)) (N₁ + 2 : ℝ) := ⟨by linarith, hpos1⟩
    have hsub : Ioo (-(N₁ + 2 : ℝ)) (N₁ + 2 : ℝ) ⊆ Ioo (-(N₂ + 2 : ℝ)) (N₂ + 2 : ℝ) := by
      intro s hs
      have hleR : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hle
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun _ _ => hLip.lipschitzOnWith) h0_mem
      (fun s hs => ⟨hαd N₁ s hs, trivial⟩)
      (fun s hs => ⟨hαd N₂ s (hsub hs), trivial⟩)
      ((hα0 N₁).trans (hα0 N₂).symm)
  let γ : ℝ → E := fun t => α ⌊|t|⌋₊ t
  refine ⟨γ, ?_, fun t => ?_⟩
  · simp [γ, hα0 0]
  · let N : ℕ := ⌊|t|⌋₊ + 1
    have ht_lt : |t| < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one |t|
    have ht_Ioo : t ∈ Ioo (-(N : ℝ)) (N : ℝ) := abs_lt.mp ht_lt
    have hIoo_sub : Ioo (-(N : ℝ)) (N : ℝ) ⊆ Ioo (-(N + 2 : ℝ)) (N + 2 : ℝ) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hev : γ =ᶠ[𝓝 t] α N := by
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
      have hs_abs : |s| < (N : ℝ) := abs_lt.mpr hs
      have hs_floor : ⌊|s|⌋₊ ≤ N := Nat.floor_le_of_le hs_abs.le
      have hs_mem_floor : s ∈ Ioo (-(⌊|s|⌋₊ + 2 : ℝ)) (⌊|s|⌋₊ + 2 : ℝ) := by
        have hlt_s : |s| < (⌊|s|⌋₊ : ℝ) + 2 := by
          linarith [Nat.lt_floor_add_one |s|]
        exact abs_lt.mp hlt_s
      exact h_agree ⌊|s|⌋₊ N hs_floor hs_mem_floor
    have hdN : HasDerivAt (α N) (V (α N t)) t := hαd N t (hIoo_sub ht_Ioo)
    have hγt : γ t = α N t := hev.eq_of_nhds
    rw [hγt]
    exact hdN.congr_of_eventuallyEq hev

lemma globalFlow_spec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x₀ : E) :
    globalFlow V (x₀, 0) = x₀ ∧
    ∀ t, HasDerivAt (fun s => globalFlow V (x₀, s)) (V (globalFlow V (x₀, t))) t := by
  classical
  have hex := exists_global_integral_curve hV x₀
  have hfun : ∀ s, globalFlow V (x₀, s) = Classical.choose hex s := by
    intro s
    simp [globalFlow, hex]
  have hfun_eq : (fun s => globalFlow V (x₀, s)) = Classical.choose hex := funext hfun
  refine ⟨(hfun 0).trans (Classical.choose_spec hex).1, fun t => ?_⟩
  rw [hfun t, hfun_eq]
  exact (Classical.choose_spec hex).2 t

lemma globalFlow_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x₀ : E) :
    globalFlow V (x₀, 0) = x₀ :=
  (globalFlow_spec hV x₀).1

lemma hasDerivAt_globalFlow_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s => globalFlow V (x₀, s)) (V (globalFlow V (x₀, t))) t :=
  (globalFlow_spec hV x₀).2 t

lemma globalFlow_eq_of_sol_Icc_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) {γ : ℝ → E} {t₀ T : ℝ}
    (hcont : ContinuousOn γ (Icc t₀ T))
    (hderiv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt γ (V (γ t)) (Ici t) t) :
    ∀ t ∈ Icc t₀ T, γ t = globalFlow V (γ t₀, t - t₀) := by
  obtain ⟨_, L, _, _, hLip⟩ := isNiceVF_bounds hV
  let g : ℝ → E := fun t => globalFlow V (γ t₀, t - t₀)
  have hg_deriv : ∀ t, HasDerivAt g (V (g t)) t := by
    intro t
    have h1 := hasDerivAt_globalFlow_time hV (γ t₀) (t - t₀)
    have h2 : HasDerivAt (fun s => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    exact (h1.scomp t h2).congr_deriv (one_smul ℝ _)
  have hg_cont : ContinuousOn g (Icc t₀ T) :=
    (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
  have heq0 : γ t₀ = g t₀ := by simp [g, globalFlow_zero hV]
  exact ODE_solution_unique (fun _ => hLip) hcont hderiv hg_cont
    (fun t _ => (hg_deriv t).hasDerivWithinAt) heq0

lemma globalFlow_eq_of_sol_Icc_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) {γ : ℝ → E} {t₀ T : ℝ}
    (hcont : ContinuousOn γ (Icc T t₀))
    (hderiv : ∀ t ∈ Ioc T t₀, HasDerivWithinAt γ (V (γ t)) (Iic t) t) :
    ∀ t ∈ Icc T t₀, γ t = globalFlow V (γ t₀, t - t₀) := by
  obtain ⟨_, L, _, _, hLip⟩ := isNiceVF_bounds hV
  let g : ℝ → E := fun t => globalFlow V (γ t₀, t - t₀)
  have hg_deriv : ∀ t, HasDerivAt g (V (g t)) t := by
    intro t
    have h1 := hasDerivAt_globalFlow_time hV (γ t₀) (t - t₀)
    have h2 : HasDerivAt (fun s => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    exact (h1.scomp t h2).congr_deriv (one_smul ℝ _)
  have hg_cont : ContinuousOn g (Icc T t₀) :=
    (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
  have heq0 : γ t₀ = g t₀ := by simp [g, globalFlow_zero hV]
  exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
    (fun _ _ => hLip.lipschitzOnWith) hcont hderiv (fun _ _ => trivial)
    hg_cont (fun t _ => (hg_deriv t).hasDerivWithinAt) (fun _ _ => trivial) heq0

lemma globalFlow_eq_of_sol_univ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) {γ : ℝ → E}
    (hderiv : ∀ t, HasDerivAt γ (V (γ t)) t) (t : ℝ) :
    γ t = globalFlow V (γ 0, t) := by
  obtain ⟨_, L, _, _, hLip⟩ := isNiceVF_bounds hV
  have heq := ODE_solution_unique_univ (s := fun _ => univ) (t₀ := 0)
    (fun _ => hLip.lipschitzOnWith)
    (fun s => ⟨hderiv s, trivial⟩)
    (fun s => ⟨hasDerivAt_globalFlow_time hV (γ 0) s, trivial⟩)
    (globalFlow_zero hV (γ 0)).symm
  exact congr_fun heq t

lemma globalFlow_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x : E) (s t : ℝ) :
    globalFlow V (globalFlow V (x, s), t) = globalFlow V (x, s + t) := by
  let γ : ℝ → E := fun r => globalFlow V (x, s + r)
  have hderiv : ∀ r, HasDerivAt γ (V (γ r)) r := by
    intro r
    have h1 := hasDerivAt_globalFlow_time hV x (s + r)
    have h2 : HasDerivAt (fun u => s + u) 1 r := (hasDerivAt_id r).const_add s
    exact (h1.scomp r h2).congr_deriv (by simp [γ])
  have h0 : γ 0 = globalFlow V (x, s) := by simp [γ]
  have := globalFlow_eq_of_sol_univ hV hderiv t
  simpa [γ, h0] using this.symm

lemma globalFlow_neg_vf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x : E) (t : ℝ) :
    globalFlow (-V) (x, t) = globalFlow V (x, -t) := by
  let γ : ℝ → E := fun r => globalFlow V (x, -r)
  have hderiv : ∀ r, HasDerivAt γ ((-V) (γ r)) r := by
    intro r
    have h1 := hasDerivAt_globalFlow_time hV x (-r)
    have h2 : HasDerivAt (fun u : ℝ => -u) (-1) r := hasDerivAt_neg r
    exact (h1.scomp r h2).congr_deriv (by simp [γ])
  have h0 : γ 0 = x := by simp [γ, globalFlow_zero hV]
  have := globalFlow_eq_of_sol_univ (isNiceVF_neg hV) hderiv t
  simpa [γ, h0] using this.symm

lemma globalFlow_dist_le_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V W : E → E} (hV : IsNiceVF V) (hW : IsNiceVF W)
    {L : ℝ≥0} (hLipV : LipschitzWith L V) (ε : ℝ)
    (hdiff : ∀ z, ‖W z - V z‖ ≤ ε) (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (globalFlow W (y, t)) (globalFlow V (x, t)) ≤
      gronwallBound (dist y x) L ε t := by
  let f : ℝ → E := fun s => globalFlow W (y, s)
  let g : ℝ → E := fun s => globalFlow V (x, s)
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_globalFlow_time hW y s).continuousAt).continuousOn
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_globalFlow_time hV x s).continuousAt).continuousOn
  have hbound := dist_le_of_approx_trajectories_ODE (v := fun _ => V) (K := L)
    (f := f) (g := g) (f' := fun s => W (f s)) (g' := fun s => V (g s))
    (εf := ε) (εg := 0) (δ := dist y x) (a := 0) (b := t)
    (fun _ => hLipV) hf_cont
    (fun s _ => (hasDerivAt_globalFlow_time hW y s).hasDerivWithinAt)
    (fun s _ => by simpa [dist_eq_norm] using hdiff (f s))
    hg_cont
    (fun s _ => (hasDerivAt_globalFlow_time hV x s).hasDerivWithinAt)
    (fun s _ => by simp)
    (by simp [f, g, globalFlow_zero hW, globalFlow_zero hV])
    t ⟨ht, le_rfl⟩
  simpa using hbound

lemma continuous_globalFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) :
    Continuous (globalFlow V) := by
  obtain ⟨M, L, hM, _, hLip⟩ := isNiceVF_bounds hV
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let T : ℝ := |t₀| + 2
  let C_exp : ℝ := Real.exp ((L : ℝ) * T)
  have hC_pos : 0 < C_exp := Real.exp_pos _
  let δ_x : ℝ := ε / (2 * C_exp)
  let δ_t : ℝ := min 1 (ε / (2 * ((M : ℝ) + 1)))
  have hδ_pos : 0 < min δ_x δ_t := lt_min (div_pos hε (by positivity))
    (lt_min zero_lt_one (div_pos hε (by positivity)))
  refine ⟨min δ_x δ_t, hδ_pos, ?_⟩
  rintro ⟨x, t⟩ hdist
  have hdx : dist x x₀ < δ_x := lt_of_le_of_lt (le_max_left _ _)
    (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdt : |t - t₀| < δ_t := by
    have : dist t t₀ < δ_t := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le hdist (min_le_right _ _))
    simpa [Real.dist_eq] using this
  have ht_abs : |t| ≤ T := by
    have : δ_t ≤ 1 := min_le_left _ _
    linarith [abs_sub_abs_le_abs_sub t t₀]
  have hstep1 : dist (globalFlow V (x, t)) (globalFlow V (x₀, t)) < ε / 2 := by
    rcases le_or_gt 0 t with ht_nonneg | ht_neg
    · have hb := globalFlow_dist_le_nonneg hV hV hLip (0 : ℝ)
        (fun z => by rw [sub_self, norm_zero]) x₀ x ht_nonneg
      rw [gronwallBound_ε0] at hb
      have hexp : Real.exp ((L : ℝ) * t) ≤ C_exp := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self t) ht_abs) L.coe_nonneg
      calc dist (globalFlow V (x, t)) (globalFlow V (x₀, t))
        _ ≤ dist x x₀ * Real.exp ((L : ℝ) * t) := hb
        _ ≤ dist x x₀ * C_exp := mul_le_mul_of_nonneg_left hexp dist_nonneg
        _ < δ_x * C_exp := mul_lt_mul_of_pos_right hdx hC_pos
        _ = ε / 2 := by have := hC_pos.ne'; simp only [δ_x]; field_simp
    · have ht_pos : 0 ≤ -t := by linarith
      have hLip_neg : LipschitzWith L (-V) := lipschitzWith_neg_vf hLip
      have hb := globalFlow_dist_le_nonneg (isNiceVF_neg hV) (isNiceVF_neg hV)
        hLip_neg (0 : ℝ) (fun z => by rw [sub_self, norm_zero]) x₀ x ht_pos
      rw [globalFlow_neg_vf hV, globalFlow_neg_vf hV, neg_neg, gronwallBound_ε0] at hb
      have hexp : Real.exp ((L : ℝ) * (-t)) ≤ C_exp := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (le_trans (neg_le_abs t) ht_abs) L.coe_nonneg
      calc dist (globalFlow V (x, t)) (globalFlow V (x₀, t))
        _ ≤ dist x x₀ * Real.exp ((L : ℝ) * (-t)) := hb
        _ ≤ dist x x₀ * C_exp := mul_le_mul_of_nonneg_left hexp dist_nonneg
        _ < δ_x * C_exp := mul_lt_mul_of_pos_right hdx hC_pos
        _ = ε / 2 := by have := hC_pos.ne'; simp only [δ_x]; field_simp
  have hstep2 : dist (globalFlow V (x₀, t)) (globalFlow V (x₀, t₀)) < ε / 2 := by
    have hLip_t : LipschitzWith M (fun s => globalFlow V (x₀, s)) := by
      refine lipschitzWith_of_nnnorm_deriv_le
        (fun s => (hasDerivAt_globalFlow_time hV x₀ s).differentiableAt) fun s => ?_
      rw [(hasDerivAt_globalFlow_time hV x₀ s).deriv]
      exact hM _
    calc dist (globalFlow V (x₀, t)) (globalFlow V (x₀, t₀))
      _ ≤ (M : ℝ) * dist t t₀ := hLip_t.dist_le_mul t t₀
      _ ≤ ((M : ℝ) + 1) * |t - t₀| := by
        rw [Real.dist_eq]
        gcongr
        linarith
      _ < ((M : ℝ) + 1) * δ_t := mul_lt_mul_of_pos_left hdt (by positivity)
      _ ≤ ((M : ℝ) + 1) * (ε / (2 * ((M : ℝ) + 1))) := by
        gcongr
        exact min_le_right _ _
      _ = ε / 2 := by field_simp
  linarith [dist_triangle (globalFlow V (x, t)) (globalFlow V (x₀, t)) (globalFlow V (x₀, t₀))]

lemma tendstoUniformlyOn_globalFlow {ι E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l : Filter ι} {K_supp : Set E}
    {W : ι → E → E} {V : E → E}
    (hW : ∀ᶠ i in l, IsNiceVF (W i) ∧ tsupport (W i) ⊆ K_supp)
    (hV : IsNiceVF V) (hV_supp : tsupport V ⊆ K_supp)
    (hconv : TendstoUniformlyOn W V l K_supp)
    (S : Set E) {T : ℝ} (_hT : 0 < T) :
    TendstoUniformlyOn (fun i => globalFlow (W i)) (globalFlow V) l (S ×ˢ Icc (-T) T) := by
  obtain ⟨_, L, _, _, hLip⟩ := isNiceVF_bounds hV
  let L₁ : ℝ≥0 := L + 1
  have hL₁_pos : (0 : ℝ) < L₁ := by positivity
  have hLip₁ : LipschitzWith L₁ V := hLip.weaken (by exact_mod_cast le_add_of_nonneg_right zero_le_one)
  have hLip₁_neg : LipschitzWith L₁ (-V) := lipschitzWith_neg_vf hLip₁
  let C_gr : ℝ := Real.exp ((L₁ : ℝ) * T) + 1
  have hC_pos : 0 < C_gr := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ := ε * (L₁ : ℝ) / (2 * C_gr)
  have hδ_pos : 0 < δ := div_pos (mul_pos hε hL₁_pos) (by positivity)
  filter_upwards [hW, Metric.tendstoUniformlyOn_iff.mp hconv δ hδ_pos] with i ⟨hWi, hWi_supp⟩ hWi_close
  rintro ⟨x, t⟩ ⟨_, ht⟩
  have hdiff_all : ∀ z : E, ‖W i z - V z‖ ≤ δ := by
    intro z
    by_cases hz : z ∈ K_supp
    · exact le_of_lt (by simpa [dist_eq_norm, norm_sub_rev] using hWi_close z hz)
    · have hWz : W i z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hWi_supp hm)
      have hVz : V z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hV_supp hm)
      simp [hWz, hVz, hδ_pos.le]
  have hgr_bound : ∀ s : ℝ, 0 ≤ s → s ≤ T → gronwallBound 0 L₁ δ s < ε := by
    intro s hs_nonneg hs_le
    rw [gronwallBound_of_K_ne_0 hL₁_pos.ne']
    simp only [zero_mul, zero_add]
    have hexp_le : Real.exp ((L₁ : ℝ) * s) - 1 ≤ C_gr := by
      have : Real.exp ((L₁ : ℝ) * s) ≤ Real.exp ((L₁ : ℝ) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le L₁.coe_nonneg)
      linarith
    calc δ / (L₁ : ℝ) * (Real.exp ((L₁ : ℝ) * s) - 1)
      _ ≤ δ / (L₁ : ℝ) * C_gr := mul_le_mul_of_nonneg_left hexp_le (div_nonneg hδ_pos.le hL₁_pos.le)
      _ = ε / 2 := by
        simp only [δ]
        field_simp
      _ < ε := half_lt_self hε
  rw [dist_comm]
  rcases le_or_gt 0 t with ht_nonneg | ht_neg
  · exact lt_of_le_of_lt
      (by simpa using globalFlow_dist_le_nonneg hV hWi hLip₁ δ hdiff_all x x ht_nonneg)
      (hgr_bound t ht_nonneg ht.2)
  · have ht_pos : 0 ≤ -t := by linarith
    have ht_le : -t ≤ T := by linarith [ht.1]
    have hdiff_neg : ∀ z : E, ‖(-W i) z - (-V) z‖ ≤ δ := by
      intro z
      have heq : (-W i) z - (-V) z = -(W i z - V z) := by simp [Pi.neg_apply]; abel
      rw [heq, norm_neg]
      exact hdiff_all z
    have hb := globalFlow_dist_le_nonneg (isNiceVF_neg hV) (isNiceVF_neg hWi)
      hLip₁_neg δ hdiff_neg x x ht_pos
    rw [globalFlow_neg_vf hWi, globalFlow_neg_vf hV, neg_neg, dist_self] at hb
    exact lt_of_le_of_lt hb (hgr_bound (-t) ht_pos ht_le)

def tangentCutoffVF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (R_x R_Y : ℝ) (hRx : 0 < R_x) (hRY : 0 < R_Y) (W : E → E) :
    E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
  let χ_x : ContDiffBump (0 : E) := ⟨R_x, 2 * R_x, hRx, by linarith⟩
  let χ_Y : ContDiffBump (0 : E →L[ℝ] E) := ⟨R_Y, 2 * R_Y, hRY, by linarith⟩
  fun p => (χ_x p.1 * χ_Y p.2) • (W p.1, (fderiv ℝ W p.1).comp p.2)

lemma isNiceVF_tangentCutoffVF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {R_x R_Y : ℝ} (hRx : 0 < R_x) (hRY : 0 < R_Y) {W : E → E} (hW : IsNiceVF W) :
    IsNiceVF (tangentCutoffVF R_x R_Y hRx hRY W) ∧
    tsupport (tangentCutoffVF R_x R_Y hRx hRY W) ⊆
      closedBall 0 (2 * R_x) ×ˢ closedBall 0 (2 * R_Y) := by
  let χ_x : ContDiffBump (0 : E) := ⟨R_x, 2 * R_x, hRx, by linarith⟩
  let χ_Y : ContDiffBump (0 : E →L[ℝ] E) := ⟨R_Y, 2 * R_Y, hRY, by linarith⟩
  have hcd_fderiv : ContDiff ℝ ∞ (fderiv ℝ W) :=
    hW.1.fderiv_right (m := ∞) (by simp)
  have hcd_comp : ContDiff ℝ ∞ (fun p : E × (E →L[ℝ] E) => (fderiv ℝ W p.1).comp p.2) :=
    (hcd_fderiv.comp contDiff_fst).clm_comp contDiff_snd
  have hcd_scalar : ContDiff ℝ ∞ (fun p : E × (E →L[ℝ] E) => χ_x p.1 * χ_Y p.2) :=
    (χ_x.contDiff.comp contDiff_fst).mul (χ_Y.contDiff.comp contDiff_snd)
  have hcd : ContDiff ℝ ∞ (tangentCutoffVF R_x R_Y hRx hRY W) :=
    hcd_scalar.smul ((hW.1.comp contDiff_fst).prodMk hcd_comp)
  have htsupp : tsupport (tangentCutoffVF R_x R_Y hRx hRY W) ⊆
      closedBall 0 (2 * R_x) ×ˢ closedBall 0 (2 * R_Y) := by
    refine closure_minimal ?_ (isClosed_closedBall.prod isClosed_closedBall)
    intro p hp
    have hne : χ_x p.1 * χ_Y p.2 ≠ 0 := by
      intro hz
      apply hp
      simp [tangentCutoffVF, χ_x, χ_Y, hz]
    have hx : p.1 ∈ closedBall 0 (2 * R_x) := by
      by_contra hnx
      have : 2 * R_x ≤ dist p.1 0 := le_of_lt (not_le.mp (by simpa [mem_closedBall] using hnx))
      exact hne (by simp [χ_x.zero_of_le_dist this])
    have hY : p.2 ∈ closedBall 0 (2 * R_Y) := by
      by_contra hnY
      have : 2 * R_Y ≤ dist p.2 0 := le_of_lt (not_le.mp (by simpa [mem_closedBall] using hnY))
      exact hne (by simp [χ_Y.zero_of_le_dist this])
    exact ⟨hx, hY⟩
  have hcomp : IsCompact (closedBall (0 : E) (2 * R_x) ×ˢ closedBall (0 : E →L[ℝ] E) (2 * R_Y)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  exact ⟨⟨hcd, hcomp.of_isClosed_subset (isClosed_tsupport _) htsupp⟩, htsupp⟩

lemma tangentCutoffVF_traj_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {W : E → E} (hW : IsNiceVF W) (M₁ L₁ : ℝ)
    (hM₁ : ∀ z, ‖W z‖ ≤ M₁) (hL₁ : ∀ z, ‖fderiv ℝ W z‖ ≤ L₁) (hM₁_pos : 0 ≤ M₁) (hL₁_pos : 0 < L₁)
    (r₀ T R_x R_Y : ℝ) (hT : 0 ≤ T)
    (hRx : 0 < R_x) (hRY : 0 < R_Y)
    (hRx_big : r₀ + M₁ * T ≤ R_x)
    (hRY_big : ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T) ≤ R_Y)
    {x : E} (hx : ‖x‖ ≤ r₀) :
    let TW := tangentCutoffVF R_x R_Y hRx hRY W
    let Z : ℝ → E × (E →L[ℝ] E) := fun t =>
      globalFlow TW ((x, ContinuousLinearMap.id ℝ E), t)
    (∀ t ∈ Icc (-T) T, (Z t).1 = globalFlow W (x, t)) ∧
    (∀ t ∈ Icc (-T) T, ‖(Z t).2‖ ≤ R_Y) ∧
    (∀ t ∈ Icc (-T) T,
      HasDerivAt (fun s => (Z s).2) ((fderiv ℝ W (globalFlow W (x, t))).comp (Z t).2) t) := by
  intro TW Z
  have hTW : IsNiceVF TW := (isNiceVF_tangentCutoffVF hRx hRY hW).1
  let χ_x : ContDiffBump (0 : E) := ⟨R_x, 2 * R_x, hRx, by linarith⟩
  let χ_Y : ContDiffBump (0 : E →L[ℝ] E) := ⟨R_Y, 2 * R_Y, hRY, by linarith⟩
  have hχ_le : ∀ p : E × (E →L[ℝ] E), ‖χ_x p.1 * χ_Y p.2‖ ≤ 1 := by
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg χ_x.nonneg χ_Y.nonneg)]
    exact mul_le_one₀ χ_x.le_one χ_Y.nonneg χ_Y.le_one
  have hZ0 : Z 0 = (x, ContinuousLinearMap.id ℝ E) := globalFlow_zero hTW _
  have hZd : ∀ t, HasDerivAt Z (TW (Z t)) t :=
    fun t => hasDerivAt_globalFlow_time hTW (x, ContinuousLinearMap.id ℝ E) t
  have hZ1d : ∀ t, HasDerivAt (fun s => (Z s).1) ((χ_x (Z t).1 * χ_Y (Z t).2) • W (Z t).1) t :=
    fun t => (hZd t).fst
  have hZ2d : ∀ t, HasDerivAt (fun s => (Z s).2)
      ((χ_x (Z t).1 * χ_Y (Z t).2) • (fderiv ℝ W (Z t).1).comp (Z t).2) t :=
    fun t => (hZd t).snd
  have hZ1_bound : ∀ t ∈ Icc (-T) T, ‖(Z t).1‖ ≤ R_x := by
    have hLip1 : LipschitzWith ⟨M₁, hM₁_pos⟩ (fun s => (Z s).1) := by
      refine lipschitzWith_of_nnnorm_deriv_le (fun s => (hZ1d s).differentiableAt) fun s => ?_
      rw [(hZ1d s).deriv]
      change ‖(χ_x (Z s).1 * χ_Y (Z s).2) • W (Z s).1‖ ≤ M₁
      rw [norm_smul]
      calc ‖χ_x (Z s).1 * χ_Y (Z s).2‖ * ‖W (Z s).1‖
        _ ≤ 1 * M₁ := mul_le_mul (hχ_le (Z s)) (hM₁ _) (norm_nonneg _) zero_le_one
        _ = M₁ := one_mul _
    intro t ht
    have hdist : dist ((Z t).1) ((Z 0).1) ≤ M₁ * dist t 0 := hLip1.dist_le_mul t 0
    have h01 : (Z 0).1 = x := congr_arg Prod.fst hZ0
    rw [h01, dist_eq_norm, Real.dist_eq, sub_zero] at hdist
    have habs : |t| ≤ T := abs_le.mpr ht
    have hnorm : ‖(Z t).1‖ ≤ ‖x‖ + ‖(Z t).1 - x‖ := norm_le_insert' _ _
    have hmt : M₁ * |t| ≤ M₁ * T := mul_le_mul_of_nonneg_left habs hM₁_pos
    linarith
  have hZ2_deriv_norm : ∀ t, ‖(χ_x (Z t).1 * χ_Y (Z t).2) • (fderiv ℝ W (Z t).1).comp (Z t).2‖ ≤
      L₁ * ‖(Z t).2‖ + 0 := by
    intro t
    rw [add_zero, norm_smul]
    calc ‖χ_x (Z t).1 * χ_Y (Z t).2‖ * ‖(fderiv ℝ W (Z t).1).comp (Z t).2‖
      _ ≤ 1 * (‖fderiv ℝ W (Z t).1‖ * ‖(Z t).2‖) :=
        mul_le_mul (hχ_le (Z t)) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ L₁ * ‖(Z t).2‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (hL₁ _) (norm_nonneg _)
  have hZ2_bound : ∀ t ∈ Icc (-T) T, ‖(Z t).2‖ ≤ R_Y := by
    intro t ht
    have h02 : (Z 0).2 = ContinuousLinearMap.id ℝ E := congr_arg Prod.snd hZ0
    rcases le_or_gt 0 t with ht_pos | ht_neg
    · have hcont2 : ContinuousOn (fun s => (Z s).2) (Icc 0 t) :=
        (continuous_iff_continuousAt.mpr fun s => (hZ2d s).continuousAt).continuousOn
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
        (δ := ‖ContinuousLinearMap.id ℝ E‖) (K := L₁) (ε := 0) hcont2
        (fun s _ => (hZ2d s).hasDerivWithinAt)
        (by rw [h02])
        (fun s _ => hZ2_deriv_norm s)
        t ⟨ht_pos, le_rfl⟩
      rw [sub_zero, gronwallBound_ε0] at hgr
      have hexp : Real.exp (L₁ * t) ≤ Real.exp (L₁ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL₁_pos.le)
      exact le_trans hgr (le_trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) hRY_big)
    · have ht_pos' : 0 ≤ -t := by linarith
      let Y_rev : ℝ → E →L[ℝ] E := fun s => (Z (-s)).2
      have hY_rev_d : ∀ s, HasDerivAt Y_rev
          (-((χ_x (Z (-s)).1 * χ_Y (Z (-s)).2) • (fderiv ℝ W (Z (-s)).1).comp (Z (-s)).2)) s := by
        intro s
        exact ((hZ2d (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
      have hcont2 : ContinuousOn Y_rev (Icc 0 (-t)) :=
        (continuous_iff_continuousAt.mpr fun s => (hY_rev_d s).continuousAt).continuousOn
      have hY0_eq : Y_rev 0 = ContinuousLinearMap.id ℝ E := by
        change (Z (-0)).2 = _
        rw [neg_zero, h02]
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
        (δ := ‖ContinuousLinearMap.id ℝ E‖) (K := L₁) (ε := 0) hcont2
        (fun s _ => (hY_rev_d s).hasDerivWithinAt)
        (by rw [hY0_eq])
        (fun s _ => by
          rw [norm_neg]
          exact hZ2_deriv_norm (-s))
        (-t) ⟨ht_pos', le_rfl⟩
      rw [sub_zero, gronwallBound_ε0] at hgr
      have hZt_eq : (Z t).2 = Y_rev (-t) := by simp [Y_rev]
      rw [hZt_eq]
      have hexp : Real.exp (L₁ * (-t)) ≤ Real.exp (L₁ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hL₁_pos.le)
      exact le_trans hgr (le_trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) hRY_big)
  have hχ_one : ∀ t ∈ Icc (-T) T, χ_x (Z t).1 * χ_Y (Z t).2 = 1 := by
    intro t ht
    have hx1 : χ_x (Z t).1 = 1 :=
      χ_x.one_of_mem_closedBall (by simpa using hZ1_bound t ht)
    have hY1 : χ_Y (Z t).2 = 1 :=
      χ_Y.one_of_mem_closedBall (by simpa using hZ2_bound t ht)
    rw [hx1, hY1, mul_one]
  have hZ1_eq : ∀ t ∈ Icc (-T) T, (Z t).1 = globalFlow W (x, t) := by
    have hZ1_d_on : ∀ t ∈ Icc (-T) T, HasDerivAt (fun s => (Z s).1) (W (Z t).1) t := by
      intro t ht
      have := hZ1d t
      rwa [hχ_one t ht, one_smul] at this
    have h01 : (Z 0).1 = x := congr_arg Prod.fst hZ0
    intro t ht
    rcases le_or_gt 0 t with ht_pos | ht_neg
    · have hcont : ContinuousOn (fun s => (Z s).1) (Icc 0 T) :=
        (continuous_iff_continuousAt.mpr fun s => (hZ1d s).continuousAt).continuousOn
      have := globalFlow_eq_of_sol_Icc_right hW hcont
        (fun s hs => (hZ1_d_on s ⟨by linarith [hs.1], hs.2.le⟩).hasDerivWithinAt)
        t ⟨ht_pos, ht.2⟩
      simpa [h01] using this
    · have hcont : ContinuousOn (fun s => (Z s).1) (Icc (-T) 0) :=
        (continuous_iff_continuousAt.mpr fun s => (hZ1d s).continuousAt).continuousOn
      have := globalFlow_eq_of_sol_Icc_left hW hcont
        (fun s hs => (hZ1_d_on s ⟨hs.1.le, by linarith [hs.2]⟩).hasDerivWithinAt)
        t ⟨ht.1, ht_neg.le⟩
      simpa [h01] using this
  refine ⟨hZ1_eq, hZ2_bound, fun t ht => ?_⟩
  have hd2 := hZ2d t
  rw [hχ_one t ht, one_smul, hZ1_eq t ht] at hd2
  exact hd2

lemma hasFDerivAt_globalFlow_space_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {W : E → E} (hW : IsNiceVF W) {Y : ℝ → E →L[ℝ] E} {x : E} {T : ℝ}
    (hY0 : Y 0 = ContinuousLinearMap.id ℝ E)
    (hYd : ∀ s ∈ Icc 0 T, HasDerivAt Y ((fderiv ℝ W (globalFlow W (x, s))).comp (Y s)) s) :
    ∀ t ∈ Icc 0 T, HasFDerivAt (fun y => globalFlow W (y, t)) (Y t) x := by
  obtain ⟨_, L, _, hL, hLip⟩ := isNiceVF_bounds hW
  let L₁ : ℝ := (L : ℝ) + 1
  have hL₁_pos : 0 < L₁ := by positivity
  let C_lip : ℝ := Real.exp ((L : ℝ) * max T 0)
  have hC_pos : 0 < C_lip := Real.exp_pos _
  have hf_uc : UniformContinuous (fderiv ℝ W) :=
    (hW.2.fderiv ℝ).uniformContinuous_of_continuous
      ((hW.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero)
  intro t ht
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc_pos
  let C_gr : ℝ := (Real.exp (L₁ * max T 0) + 1) / L₁
  have hCgr_pos : 0 < C_gr := by positivity
  let η : ℝ := c / (2 * C_lip * C_gr)
  have hη_pos : 0 < η := div_pos hc_pos (by positivity)
  obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := Metric.uniformContinuous_iff.mp hf_uc η hη_pos
  let δ_h : ℝ := δ_uc / (2 * C_lip)
  have hδ_h_pos : 0 < δ_h := div_pos hδ_uc_pos (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ_h_pos] with h hh_ball
  have hh_norm : ‖h‖ < δ_h := by simpa using hh_ball
  rcases eq_or_ne h 0 with rfl | hh_ne
  · simp
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
    let Δ : ℝ → E := fun s => globalFlow W (x + h, s) - globalFlow W (x, s) - Y s h
    have hΔ0 : Δ 0 = 0 := by
      simp [Δ, globalFlow_zero hW, hY0]
    have hΔ_deriv : ∀ s ∈ Icc 0 t, HasDerivAt Δ
        (W (globalFlow W (x + h, s)) - W (globalFlow W (x, s)) -
          fderiv ℝ W (globalFlow W (x, s)) (Y s h)) s := by
      intro s hs
      have hd1 := hasDerivAt_globalFlow_time hW (x + h) s
      have hd2 := hasDerivAt_globalFlow_time hW x s
      have hd3 : HasDerivAt (fun r => Y r h) (((fderiv ℝ W (globalFlow W (x, s))).comp (Y s)) h) s := by
        let evCLM : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E h
        exact evCLM.hasFDerivAt.comp_hasDerivAt s (hYd s ⟨hs.1, le_trans hs.2 ht.2⟩)
      exact (hd1.sub hd2).sub hd3
    have hΔ_cont : ContinuousOn Δ (Icc 0 t) :=
      fun s hs => (hΔ_deriv s hs).continuousAt.continuousWithinAt
    have hsep : ∀ s ∈ Icc 0 t,
        ‖globalFlow W (x + h, s) - globalFlow W (x, s)‖ ≤ C_lip * ‖h‖ := by
      intro s hs
      have hb := globalFlow_dist_le_nonneg hW hW hLip 0
        (fun z => by rw [sub_self, norm_zero]) x (x + h) hs.1
      rw [gronwallBound_ε0, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hb
      have hexp : Real.exp ((L : ℝ) * s) ≤ C_lip :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (le_trans (le_trans hs.2 ht.2) (le_max_left T 0)) L.coe_nonneg)
      calc ‖globalFlow W (x + h, s) - globalFlow W (x, s)‖
        _ ≤ ‖h‖ * Real.exp ((L : ℝ) * s) := hb
        _ ≤ ‖h‖ * C_lip := mul_le_mul_of_nonneg_left hexp (norm_nonneg h)
        _ = C_lip * ‖h‖ := mul_comm _ _
    have hrem : ∀ s ∈ Icc 0 t,
        ‖W (globalFlow W (x + h, s)) - W (globalFlow W (x, s)) -
          fderiv ℝ W (globalFlow W (x, s)) (globalFlow W (x + h, s) - globalFlow W (x, s))‖ ≤
        η * (C_lip * ‖h‖) := by
      intro s hs
      let y₀ := globalFlow W (x, s)
      let y₁ := globalFlow W (x + h, s)
      have hy_dist : ‖y₁ - y₀‖ < δ_uc := by
        calc ‖y₁ - y₀‖
          _ ≤ C_lip * ‖h‖ := hsep s hs
          _ < C_lip * δ_h := mul_lt_mul_of_pos_left hh_norm hC_pos
          _ = δ_uc / 2 := by simp only [δ_h]; field_simp
          _ < δ_uc := half_lt_self hδ_uc_pos
      let g_lin : E → E := fun z => W z - fderiv ℝ W y₀ z
      have hg_diff : Differentiable ℝ g_lin :=
        (hW.1.differentiable (by simp)).sub (fderiv ℝ W y₀).differentiable
      have hconv_ball : Convex ℝ (ball y₀ δ_uc) := convex_ball y₀ δ_uc
      have hy₀_mem : y₀ ∈ ball y₀ δ_uc := mem_ball_self hδ_uc_pos
      have hy₁_mem : y₁ ∈ ball y₀ δ_uc := by simpa [dist_eq_norm] using hy_dist
      have hfd_le : ∀ z ∈ ball y₀ δ_uc, ‖fderivWithin ℝ g_lin (ball y₀ δ_uc) z‖ ≤ η := by
        intro z hz
        rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz) (hg_diff z)]
        have hfg : fderiv ℝ g_lin z = fderiv ℝ W z - fderiv ℝ W y₀ := by
          have hdW : HasFDerivAt W (fderiv ℝ W z) z :=
            (hW.1.differentiable (by simp) z).hasFDerivAt
          exact (hdW.sub (fderiv ℝ W y₀).hasFDerivAt).fderiv
        rw [hfg]
        exact le_of_lt (by simpa [dist_eq_norm] using huc hz)
      have hmvt := hconv_ball.norm_image_sub_le_of_norm_fderivWithin_le
        hg_diff.differentiableOn hfd_le hy₀_mem hy₁_mem
      have hsimp : g_lin y₁ - g_lin y₀ = W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀) := by
        simp [g_lin, map_sub]
        abel
      rw [hsimp] at hmvt
      exact le_trans hmvt (mul_le_mul_of_nonneg_left (hsep s hs) hη_pos.le)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := 0) (K := L₁) (ε := η * (C_lip * ‖h‖)) hΔ_cont
      (fun s hs => (hΔ_deriv s ⟨hs.1, le_of_lt hs.2⟩).hasDerivWithinAt)
      (by simp [hΔ0])
      (fun s hs => by
        let y₀ := globalFlow W (x, s)
        let y₁ := globalFlow W (x + h, s)
        have hsplit : W y₁ - W y₀ - fderiv ℝ W y₀ (Y s h) =
            fderiv ℝ W y₀ (Δ s) + (W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀)) := by
          simp [Δ, y₀, y₁, map_sub]
        rw [hsplit]
        have h1 : ‖fderiv ℝ W y₀ (Δ s)‖ ≤ L₁ * ‖Δ s‖ := by
          calc ‖fderiv ℝ W y₀ (Δ s)‖
            _ ≤ ‖fderiv ℝ W y₀‖ * ‖Δ s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (L : ℝ) * ‖Δ s‖ := mul_le_mul_of_nonneg_right (hL y₀) (norm_nonneg _)
            _ ≤ L₁ * ‖Δ s‖ := by gcongr; linarith
        have h2 : ‖W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀)‖ ≤ η * (C_lip * ‖h‖) :=
          hrem s ⟨hs.1, le_of_lt hs.2⟩
        linarith [norm_add_le (fderiv ℝ W y₀ (Δ s)) (W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀))])
      t ⟨ht.1, le_rfl⟩
    rw [sub_zero, gronwallBound_of_K_ne_0 hL₁_pos.ne'] at hgr
    simp only [zero_mul, zero_add] at hgr
    have hexp_le : (Real.exp (L₁ * t) - 1) / L₁ ≤ C_gr := by
      have : Real.exp (L₁ * t) ≤ Real.exp (L₁ * max T 0) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (le_trans ht.2 (le_max_left T 0)) hL₁_pos.le)
      have : Real.exp (L₁ * t) - 1 ≤ Real.exp (L₁ * max T 0) + 1 := by linarith
      exact div_le_div_of_nonneg_right this hL₁_pos.le
    calc ‖Δ t‖
      _ ≤ η * (C_lip * ‖h‖) / L₁ * (Real.exp (L₁ * t) - 1) := hgr
      _ = η * C_lip * ‖h‖ * ((Real.exp (L₁ * t) - 1) / L₁) := by ring
      _ ≤ η * C_lip * ‖h‖ * C_gr :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (c / 2) * ‖h‖ := by
        simp only [η]
        field_simp
      _ ≤ c * ‖h‖ := by
        gcongr
        linarith

lemma hasStrictFDerivAt_globalFlow_via_tangent {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : E → E} (hW : IsNiceVF W) (M₁ L₁ : ℝ)
    (hM₁ : ∀ z, ‖W z‖ ≤ M₁) (hL₁ : ∀ z, ‖fderiv ℝ W z‖ ≤ L₁) (hM₁_pos : 0 ≤ M₁) (hL₁_pos : 0 < L₁)
    (r₀ T R_x R_Y : ℝ) (hT : 0 < T)
    (hRx : 0 < R_x) (hRY : 0 < R_Y)
    (hRx_big : r₀ + M₁ * T ≤ R_x)
    (hRY_big : ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T) ≤ R_Y) :
    let TW := tangentCutoffVF R_x R_Y hRx hRY W
    ∀ p ∈ ball (0 : E) r₀ ×ˢ Ioo (-T) T,
      HasStrictFDerivAt (globalFlow W)
        (((globalFlow TW ((p.1, ContinuousLinearMap.id ℝ E), p.2)).2).comp
            (ContinuousLinearMap.fst ℝ E ℝ) +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (W (globalFlow W p))).comp
            (ContinuousLinearMap.snd ℝ E ℝ)) p := by
  intro TW p hp
  have hTW : IsNiceVF TW := (isNiceVF_tangentCutoffVF hRx hRY hW).1
  let f₁ : E → ℝ → E →L[ℝ] E := fun x t =>
    (globalFlow TW ((x, ContinuousLinearMap.id ℝ E), t)).2
  let f₂ : E → ℝ → ℝ →L[ℝ] E := fun x t =>
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (W (globalFlow W (x, t)))
  have hdf₁ : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun x => globalFlow W (x, q.2)) (f₁ q.1 q.2) q.1 := by
    have hopen : IsOpen (ball (0 : E) r₀ ×ˢ Ioo (-T) T) := isOpen_ball.prod isOpen_Ioo
    filter_upwards [hopen.mem_nhds hp] with ⟨x, t⟩ ⟨hx_ball, ht_Ioo⟩
    have hx_le : ‖x‖ ≤ r₀ := le_of_lt (by simpa using hx_ball)
    obtain ⟨_, _, hYd⟩ := tangentCutoffVF_traj_eq hW M₁ L₁ hM₁ hL₁ hM₁_pos hL₁_pos r₀ T R_x R_Y
      hT.le hRx hRY hRx_big hRY_big hx_le
    rcases le_or_gt 0 t with ht_pos | ht_neg
    · exact hasFDerivAt_globalFlow_space_nonneg hW
        (congr_arg Prod.snd (globalFlow_zero hTW _))
        (fun s hs => hYd s ⟨by linarith [hs.1], hs.2⟩) t ⟨ht_pos, ht_Ioo.2.le⟩
    · have ht_pos' : 0 ≤ -t := by linarith
      let Y_neg : ℝ → E →L[ℝ] E := fun s => f₁ x (-s)
      have hY_neg0 : Y_neg 0 = ContinuousLinearMap.id ℝ E := by
        simp [Y_neg, f₁, globalFlow_zero hTW]
      have hY_negd : ∀ s ∈ Icc 0 T,
          HasDerivAt Y_neg ((fderiv ℝ (-W) (globalFlow (-W) (x, s))).comp (Y_neg s)) s := by
        intro s hs
        have hd_orig := hYd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hd_comp := hd_orig.scomp s (hasDerivAt_neg s)
        have hfn : fderiv ℝ (-W) (globalFlow (-W) (x, s)) = - fderiv ℝ W (globalFlow W (x, -s)) := by
          rw [globalFlow_neg_vf hW]
          exact fderiv_neg
        exact hd_comp.congr_deriv (by ext w; simp [Y_neg, f₁, hfn, TW])
      have hd_space := hasFDerivAt_globalFlow_space_nonneg (isNiceVF_neg hW)
        hY_neg0 hY_negd (-t) ⟨ht_pos', by linarith [ht_Ioo.1]⟩
      have heq_flow : (fun y => globalFlow (-W) (y, -t)) = (fun y => globalFlow W (y, t)) := by
        funext y
        rw [globalFlow_neg_vf hW, neg_neg]
      have heq_Y : Y_neg (-t) = f₁ x t := by simp [Y_neg]
      rwa [heq_flow, heq_Y] at hd_space
  have hdf₂ : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun t => globalFlow W (q.1, t)) (f₂ q.1 q.2) q.2 := by
    refine Eventually.of_forall fun ⟨x, t⟩ => ?_
    have hd := (hasDerivAt_globalFlow_time hW x t).hasFDerivAt
    have heq_clm : ContinuousLinearMap.toSpanSingleton ℝ (W (globalFlow W (x, t))) = f₂ x t :=
      ContinuousLinearMap.ext fun _ => by simp [f₂]
    rwa [← heq_clm]
  have hcf₁ : ContinuousAt (Function.uncurry f₁) p := by
    have hcont : Continuous (Function.uncurry f₁) := by
      have hc := continuous_globalFlow hTW
      exact continuous_snd.comp (hc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
    exact hcont.continuousAt
  have hcf₂ : ContinuousAt (Function.uncurry f₂) p := by
    let smulCLM : E →L[ℝ] (ℝ →L[ℝ] E) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)
    have hcont : Continuous (Function.uncurry f₂) :=
      smulCLM.continuous.comp (hW.1.continuous.comp (continuous_globalFlow hW))
    exact hcont.continuousAt
  have hstrict := hasStrictFDerivAt_uncurry_coprod (u := p)
    (f := fun x t => globalFlow W (x, t)) (f₁ := f₁) (f₂ := f₂) hdf₁ hdf₂ hcf₁ hcf₂
  have hcoprod_eq : (f₁ p.1 p.2).coprod (f₂ p.1 p.2) =
      (f₁ p.1 p.2).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (f₂ p.1 p.2).comp (ContinuousLinearMap.snd ℝ E ℝ) :=
    ContinuousLinearMap.ext fun ⟨dx, dt⟩ => by simp
  change HasStrictFDerivAt (globalFlow W) ((f₁ p.1 p.2).coprod (f₂ p.1 p.2)) p at hstrict
  rwa [hcoprod_eq] at hstrict

theorem globalFlow_contDiff_and_tendstoJet {m : ℕ} :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {V : E → E}, IsNiceVF V →
      ContDiff ℝ m (globalFlow V) ∧
      ∀ {ι : Type} {l : Filter ι} {K_supp K₀ : Set E} {T : ℝ} {W : ι → E → E},
        IsCompact K_supp → IsCompact K₀ → 0 < T →
        tsupport V ⊆ K_supp →
        (∀ᶠ i in l, IsNiceVF (W i) ∧ tsupport (W i) ⊆ K_supp) →
        TendstoJet l m K_supp W V →
        TendstoJet l m (K₀ ×ˢ Icc (-T) T) (fun i => globalFlow (W i)) (globalFlow V) := by
  induction m with
  | zero =>
    intro E _ _ _ V hV
    refine ⟨contDiff_zero.mpr (continuous_globalFlow hV), ?_⟩
    intro ι l K_supp K₀ T W _ _ hT hV_supp hW hjet
    exact tendstoJet_zero_iff.mpr (tendstoUniformlyOn_globalFlow hW hV hV_supp
      (tendstoJet_zero_iff.mp hjet) K₀ hT)
  | succ m ih =>
    intro E _ _ _ V hV
    obtain ⟨M₀, L₀, hM₀, hL₀, _⟩ := isNiceVF_bounds hV
    have hle_m_top : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hdiff_V : Differentiable ℝ (globalFlow V) := by
      intro p
      let r₀ : ℝ := ‖p.1‖ + 1
      let T₀ : ℝ := |p.2| + 1
      have hT₀ : 0 < T₀ := by positivity
      let M₁ : ℝ := (M₀ : ℝ) + 1
      let L₁ : ℝ := (L₀ : ℝ) + 1
      let R_x : ℝ := r₀ + M₁ * T₀ + 1
      let R_Y : ℝ := ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T₀) + 1
      have hRx : 0 < R_x := by positivity
      have hRY : 0 < R_Y := by positivity
      have hp_mem : p ∈ ball (0 : E) r₀ ×ˢ Ioo (-T₀) T₀ :=
        ⟨by simp [r₀], abs_lt.mp (by simp [T₀])⟩
      exact (hasStrictFDerivAt_globalFlow_via_tangent hV M₁ L₁
        (fun z => le_trans (hM₀ z) (by linarith))
        (fun z => le_trans (hL₀ z) (by linarith))
        (by positivity) (by positivity) r₀ T₀ R_x R_Y hT₀ hRx hRY
        (by linarith) (by linarith) p hp_mem).differentiableAt
    have hfderiv_cd : ContDiff ℝ m (fderiv ℝ (globalFlow V)) := by
      rw [contDiff_iff_contDiffAt]
      intro p
      let r₀ : ℝ := ‖p.1‖ + 1
      let T₀ : ℝ := |p.2| + 1
      have hT₀ : 0 < T₀ := by positivity
      let M₁ : ℝ := (M₀ : ℝ) + 1
      let L₁ : ℝ := (L₀ : ℝ) + 1
      let R_x : ℝ := r₀ + M₁ * T₀ + 1
      let R_Y : ℝ := ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T₀) + 1
      have hRx : 0 < R_x := by positivity
      have hRY : 0 < R_Y := by positivity
      let TW := tangentCutoffVF R_x R_Y hRx hRY V
      have hTW_nice : IsNiceVF TW := (isNiceVF_tangentCutoffVF hRx hRY hV).1
      have hTW_flow_cd : ContDiff ℝ m (globalFlow TW) := (ih hTW_nice).1
      have hV_flow_cd : ContDiff ℝ m (globalFlow V) := (ih hV).1
      let spanCLM : E →L[ℝ] (ℝ →L[ℝ] E) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)
      let compFst : (E →L[ℝ] E) →L[ℝ] (E × ℝ →L[ℝ] E) :=
        (ContinuousLinearMap.compL ℝ (E × ℝ) E E).flip (ContinuousLinearMap.fst ℝ E ℝ)
      let compSnd : (ℝ →L[ℝ] E) →L[ℝ] (E × ℝ →L[ℝ] E) :=
        (ContinuousLinearMap.compL ℝ (E × ℝ) ℝ E).flip (ContinuousLinearMap.snd ℝ E ℝ)
      let F_expr : E × ℝ → (E × ℝ →L[ℝ] E) := fun q =>
        compFst ((globalFlow TW ((q.1, ContinuousLinearMap.id ℝ E), q.2)).2) +
        compSnd (spanCLM (V (globalFlow V q)))
      have hF_cd : ContDiff ℝ m F_expr := by
        have h1 : ContDiff ℝ m (fun q : E × ℝ =>
            (globalFlow TW ((q.1, ContinuousLinearMap.id ℝ E), q.2)).2) :=
          contDiff_snd.comp (hTW_flow_cd.comp
            ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
        have h2 : ContDiff ℝ m (fun q : E × ℝ => spanCLM (V (globalFlow V q))) :=
          spanCLM.contDiff.comp ((hV.1.of_le hle_m_top).comp hV_flow_cd)
        exact (compFst.contDiff.comp h1).add (compSnd.contDiff.comp h2)
      have hp_mem : p ∈ ball (0 : E) r₀ ×ˢ Ioo (-T₀) T₀ :=
        ⟨by simp [r₀], abs_lt.mp (by simp [T₀])⟩
      have hev : fderiv ℝ (globalFlow V) =ᶠ[𝓝 p] F_expr := by
        filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hp_mem] with q hq
        exact (hasStrictFDerivAt_globalFlow_via_tangent hV M₁ L₁
          (fun z => le_trans (hM₀ z) (by linarith))
          (fun z => le_trans (hL₀ z) (by linarith))
          (by positivity) (by positivity) r₀ T₀ R_x R_Y hT₀ hRx hRY
          (by linarith) (by linarith) q hq).hasFDerivAt.fderiv
      exact hF_cd.contDiffAt.congr_of_eventuallyEq hev
    have hV_cd_succ : ContDiff ℝ (m + 1 : ℕ) (globalFlow V) := by
      change ContDiff ℝ ((m : WithTop ℕ∞) + 1) (globalFlow V)
      rw [contDiff_succ_iff_fderiv]
      exact ⟨hdiff_V, fun h => by simp at h, hfderiv_cd⟩
    refine ⟨hV_cd_succ, ?_⟩
    intro ι l K_supp K₀ T W hK_supp hK₀ hT hV_supp hW hjet
    obtain ⟨R₀_raw, hK₀_sub⟩ := hK₀.isBounded.subset_ball (0 : E)
    let r₀ : ℝ := max R₀_raw 1 + 1
    have hr₀_pos : 0 < r₀ := by positivity
    have hK₀_ball : K₀ ⊆ ball (0 : E) (r₀ - 1) := by
      intro x hx
      have hd : dist x 0 < R₀_raw := hK₀_sub hx
      have hle : R₀_raw ≤ r₀ - 1 := by simp [r₀]
      exact Metric.mem_ball.mpr (lt_of_lt_of_le hd hle)
    let T₁ : ℝ := T + 1
    have hT₁_pos : 0 < T₁ := by positivity
    let U₀ : Set (E × ℝ) := ball (0 : E) r₀ ×ˢ Ioo (-T₁) T₁
    have hU₀_open : IsOpen U₀ := isOpen_ball.prod isOpen_Ioo
    have hK_prod_U₀ : K₀ ×ˢ Icc (-T) T ⊆ U₀ := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have hx' : x ∈ ball (0 : E) (r₀ - 1) := hK₀_ball hx
      refine ⟨Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx') (by linarith)), ?_⟩
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let M₁ : ℝ := (M₀ : ℝ) + 1
    let L₁ : ℝ := (L₀ : ℝ) + 1
    let R_x : ℝ := r₀ + M₁ * T₁ + 1
    let R_Y : ℝ := ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T₁) + 1
    have hRx : 0 < R_x := by positivity
    have hRY : 0 < R_Y := by positivity
    obtain ⟨hW0, hWd⟩ := tendstoJet_succ_iff.mp hjet
    have hWd0 := tendstoJet_zero_iff.mp (tendstoJet_mono_order (Nat.zero_le m) hWd)
    have hW_bounds : ∀ᶠ i in l, (∀ z, ‖W i z‖ ≤ M₁) ∧ (∀ z, ‖fderiv ℝ (W i) z‖ ≤ L₁) := by
      filter_upwards [hW,
        Metric.tendstoUniformlyOn_iff.mp hW0 1 zero_lt_one,
        Metric.tendstoUniformlyOn_iff.mp hWd0 1 zero_lt_one] with i ⟨_, hWi_supp⟩ hc0 hc1
      refine ⟨fun z => ?_, fun z => ?_⟩
      · by_cases hz : z ∈ K_supp
        · have hd : ‖W i z - V z‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hc0 z hz
          have h1 := hM₀ z
          have h2 := norm_le_insert' (W i z) (V z)
          linarith
        · have hWz : W i z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hWi_supp hm)
          simp [hWz]; positivity
      · by_cases hz : z ∈ K_supp
        · have hd : ‖fderiv ℝ (W i) z - fderiv ℝ V z‖ < 1 := by
            simpa [dist_eq_norm, norm_sub_rev] using hc1 z hz
          have h1 := hL₀ z
          have h2 := norm_le_insert' (fderiv ℝ (W i) z) (fderiv ℝ V z)
          linarith
        · have hnot : z ∉ tsupport (W i) := fun hm => hz (hWi_supp hm)
          have hzero_ev : W i =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport (W i)).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          have hfd0 : fderiv ℝ (W i) z = 0 := by
            rw [hzero_ev.fderiv_eq]
            simp
          simp [hfd0]; positivity
    
    have hjet_any : ∀ S : Set E, TendstoJet l (m + 1) S W V := by
      intro S j hj
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hW, Metric.tendstoUniformlyOn_iff.mp (hjet j hj) ε hε]
        with i ⟨_, hWi_supp⟩ hji x _
      by_cases hx : x ∈ K_supp
      · exact hji x hx
      · have hzW : iteratedFDeriv ℝ j (W i) x = 0 := by
          have hev : W i =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport (W i)).isOpen_compl.mem_nhds
              (fun hm => hx (hWi_supp hm))] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds]
          exact iteratedFDeriv_zero_map j x
        have hzV : iteratedFDeriv ℝ j V x = 0 := by
          have hev : V =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds
              (fun hm => hx (hV_supp hm))] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds]
          exact iteratedFDeriv_zero_map j x
        simp [hzW, hzV, hε]
    rw [tendstoJet_succ_iff]
    refine ⟨tendstoUniformlyOn_globalFlow hW hV hV_supp hW0 K₀ hT, ?_⟩
    let K'_supp : Set (E × (E →L[ℝ] E)) :=
      closedBall (0 : E) (2 * R_x) ×ˢ closedBall (0 : E →L[ℝ] E) (2 * R_Y)
    have hK'_comp : IsCompact K'_supp := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    let TW_fn : ι → E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
      fun i => tangentCutoffVF R_x R_Y hRx hRY (W i)
    let TV : E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
      tangentCutoffVF R_x R_Y hRx hRY V
    let fstE : E × (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)
    have hjet_W_fst : TendstoJet l m K'_supp (fun i p => W i p.1) (fun p => V p.1) := by
      refine tendstoJet_comp hK'_comp isOpen_univ (subset_univ _)
        (isCompact_closedBall (0 : E) (2 * R_x + 1)) isOpen_univ (subset_univ _)
        (Eventually.of_forall fun _ => (fstE.contDiff (n := m)).contDiffOn)
        (fstE.contDiff (n := m)).contDiffOn
        (by filter_upwards [hW] with i hi; exact (hi.1.1.of_le hle_m_top).contDiffOn)
        (hV.1.of_le hle_m_top).contDiffOn
        (Eventually.of_forall fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
        ?_ (tendstoJet_const l m K'_supp fstE)
        (tendstoJet_mono_order (Nat.le_succ m) (hjet_any _))
      rintro _ ⟨p, hp, rfl⟩
      rw [interior_closedBall _ (by positivity)]
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hp.1) (by linarith))
    have hjet_fdW_fst : TendstoJet l m K'_supp
        (fun i p => fderiv ℝ (W i) p.1) (fun p => fderiv ℝ V p.1) := by
      refine tendstoJet_comp hK'_comp isOpen_univ (subset_univ _)
        (isCompact_closedBall (0 : E) (2 * R_x + 1)) isOpen_univ (subset_univ _)
        (Eventually.of_forall fun _ => (fstE.contDiff (n := m)).contDiffOn)
        (fstE.contDiff (n := m)).contDiffOn
        (by filter_upwards [hW] with i hi
            exact ((hi.1.1.fderiv_right (m := ∞) (by simp)).of_le hle_m_top).contDiffOn)
        ((hV.1.fderiv_right (m := ∞) (by simp)).of_le hle_m_top).contDiffOn
        (Eventually.of_forall fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
        ?_ (tendstoJet_const l m K'_supp fstE)
        (tendstoJet_succ_iff.mp (hjet_any _)).2
      rintro _ ⟨p, hp, rfl⟩
      rw [interior_closedBall _ (by positivity)]
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hp.1) (by linarith))
    let χ_x : ContDiffBump (0 : E) := ⟨R_x, 2 * R_x, hRx, by linarith⟩
    let χ_Y : ContDiffBump (0 : E →L[ℝ] E) := ⟨R_Y, 2 * R_Y, hRY, by linarith⟩
    let bump_fn : E × (E →L[ℝ] E) → ℝ := fun p => χ_x p.1 * χ_Y p.2
    have hbump_cd : ContDiffOn ℝ m bump_fn univ :=
      (((χ_x.contDiff.comp contDiff_fst).mul (χ_Y.contDiff.comp contDiff_snd)).of_le
        hle_m_top).contDiffOn
    have hcd_comp_fn : ∀ H : E → E, ContDiff ℝ ∞ H →
        ContDiffOn ℝ m (fun p : E × (E →L[ℝ] E) => (fderiv ℝ H p.1).comp p.2) univ := by
      intro H hH
      exact (((((hH.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_comp
        contDiff_snd)).of_le hle_m_top).contDiffOn
    have hjet_compY : TendstoJet l m K'_supp
        (fun i p => (fderiv ℝ (W i) p.1).comp p.2) (fun p => (fderiv ℝ V p.1).comp p.2) :=
      tendstoJet_bilin (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := E) (G := E))
        hK'_comp isOpen_univ (subset_univ _)
        (by filter_upwards [hW] with i hi
            exact (((hi.1.1.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).of_le
              hle_m_top).contDiffOn)
        (Eventually.of_forall fun _ => contDiff_snd.contDiffOn)
        (((hV.1.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).of_le
          hle_m_top).contDiffOn
        contDiff_snd.contDiffOn
        hjet_fdW_fst (tendstoJet_const l m K'_supp Prod.snd)
    have hjet_pair := tendstoJet_prodMk isOpen_univ (subset_univ K'_supp)
      (by filter_upwards [hW] with i hi
          exact ((hi.1.1.comp contDiff_fst).of_le hle_m_top).contDiffOn)
      (by filter_upwards [hW] with i hi; exact hcd_comp_fn (W i) hi.1.1)
      ((hV.1.comp contDiff_fst).of_le hle_m_top).contDiffOn
      (hcd_comp_fn V hV.1)
      hjet_W_fst hjet_compY
    have hjet_TW : TendstoJet l m K'_supp TW_fn TV :=
      tendstoJet_bilin isBoundedBilinearMap_smul hK'_comp isOpen_univ (subset_univ _)
        (Eventually.of_forall fun _ => hbump_cd)
        (by filter_upwards [hW] with i hi
            exact (((hi.1.1.comp contDiff_fst).of_le hle_m_top).contDiffOn).prodMk
              (hcd_comp_fn (W i) hi.1.1))
        hbump_cd
        ((((hV.1.comp contDiff_fst).of_le hle_m_top).contDiffOn).prodMk (hcd_comp_fn V hV.1))
        (tendstoJet_const l m K'_supp bump_fn) hjet_pair
    have hTV_nice := isNiceVF_tangentCutoffVF hRx hRY hV
    have hTW_nice_ev : ∀ᶠ i in l, IsNiceVF (TW_fn i) ∧ tsupport (TW_fn i) ⊆ K'_supp := by
      filter_upwards [hW] with i hi
      exact isNiceVF_tangentCutoffVF hRx hRY hi.1
    let emb : E × ℝ → (E × (E →L[ℝ] E)) × ℝ := fun q => ((q.1, ContinuousLinearMap.id ℝ E), q.2)
    have hemb_cd : ContDiff ℝ ∞ emb :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    let K₀_T_fat : Set (E × (E →L[ℝ] E)) :=
      closedBall (0 : E) (r₀ + 1) ×ˢ closedBall (ContinuousLinearMap.id ℝ E) 1
    have hK₀_T_fat_comp : IsCompact K₀_T_fat :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hflow_TW_fat : TendstoJet l m (K₀_T_fat ×ˢ Icc (-T₁) T₁)
        (fun i => globalFlow (TW_fn i)) (globalFlow TV) :=
      (ih hTV_nice.1).2 hK'_comp hK₀_T_fat_comp hT₁_pos hTV_nice.2 hTW_nice_ev hjet_TW
    have hemb_int : emb '' (K₀ ×ˢ Icc (-T) T) ⊆ interior (K₀_T_fat ×ˢ Icc (-T₁) T₁) := by
      rw [interior_prod_eq, interior_prod_eq, interior_closedBall _ (by positivity),
        interior_closedBall _ one_ne_zero, interior_Icc]
      rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have hx_b : x ∈ ball (0 : E) (r₀ - 1) := hK₀_ball hx
      refine ⟨⟨Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx_b) (by linarith)),
        mem_ball_self zero_lt_one⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hY_jet : TendstoJet l m (K₀ ×ˢ Icc (-T) T)
        (fun i q => (globalFlow (TW_fn i) (emb q)).2)
        (fun q => (globalFlow TV (emb q)).2) := by
      have h1 := tendstoJet_comp (hK₀.prod isCompact_Icc) hU₀_open hK_prod_U₀
        (hK₀_T_fat_comp.prod isCompact_Icc) isOpen_univ (subset_univ _)
        (Eventually.of_forall fun _ => (hemb_cd.of_le hle_m_top).contDiffOn)
        (hemb_cd.of_le hle_m_top).contDiffOn
        (by filter_upwards [hTW_nice_ev] with i hi; exact (ih hi.1).1.contDiffOn)
        (ih hTV_nice.1).1.contDiffOn
        (Eventually.of_forall fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
        hemb_int (tendstoJet_const l m (K₀ ×ˢ Icc (-T) T) emb) hflow_TW_fat
      exact tendstoJet_clm_postcomp hU₀_open hK_prod_U₀
        (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))
        (by filter_upwards [hTW_nice_ev] with i hi
            exact ((ih hi.1).1.comp (hemb_cd.of_le hle_m_top)).contDiffOn)
        ((ih hTV_nice.1).1.comp (hemb_cd.of_le hle_m_top)).contDiffOn h1
    have hflow_W_m : TendstoJet l m (closedBall (0 : E) r₀ ×ˢ Icc (-T₁) T₁)
        (fun i => globalFlow (W i)) (globalFlow V) :=
      (ih hV).2 hK_supp (isCompact_closedBall _ _) hT₁_pos hV_supp hW
        (tendstoJet_mono_order (Nat.le_succ m) hjet)
    obtain ⟨R_im, hR_im⟩ := (((isCompact_closedBall (0 : E) r₀).prod isCompact_Icc).image
      (continuous_globalFlow hV)).isBounded.subset_ball (0 : E)
    let R_out : ℝ := max R_im 1 + 1
    have hWV_jet : TendstoJet l m (K₀ ×ˢ Icc (-T) T)
        (fun i q => W i (globalFlow (W i) q))
        (fun q => V (globalFlow V q)) := by
      refine tendstoJet_comp (hK₀.prod isCompact_Icc) hU₀_open hK_prod_U₀
        (isCompact_closedBall (0 : E) R_out) isOpen_univ (subset_univ _)
        (by filter_upwards [hW] with i hi; exact (ih hi.1).1.contDiffOn)
        (ih hV).1.contDiffOn
        (by filter_upwards [hW] with i hi; exact (hi.1.1.of_le hle_m_top).contDiffOn)
        (hV.1.of_le hle_m_top).contDiffOn
        (Eventually.of_forall fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
        ?_ (tendstoJet_mono_set (hK_prod_U₀.trans
          (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)) hflow_W_m)
        (tendstoJet_mono_order (Nat.le_succ m) (hjet_any _))
      rintro _ ⟨q, hq, rfl⟩
      rw [interior_closedBall _ (by positivity)]
      have hq' : q ∈ closedBall (0 : E) r₀ ×ˢ Icc (-T₁) T₁ :=
        (hK_prod_U₀.trans (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)) hq
      have hd : dist (globalFlow V q) 0 < R_im := hR_im (mem_image_of_mem _ hq')
      have hle : R_im ≤ R_out := by dsimp [R_out]; linarith [le_max_left R_im 1]
      exact Metric.mem_ball.mpr (lt_of_lt_of_le hd hle)
    let spanCLM : E →L[ℝ] (ℝ →L[ℝ] E) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)
    let compFst : (E →L[ℝ] E) →L[ℝ] (E × ℝ →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ (E × ℝ) E E).flip (ContinuousLinearMap.fst ℝ E ℝ)
    let compSnd : (ℝ →L[ℝ] E) →L[ℝ] (E × ℝ →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ (E × ℝ) ℝ E).flip (ContinuousLinearMap.snd ℝ E ℝ)
    have hterm1 := tendstoJet_clm_postcomp hU₀_open hK_prod_U₀ compFst
      (by filter_upwards [hTW_nice_ev] with i hi
          exact (contDiff_snd.comp ((ih hi.1).1.comp
            (hemb_cd.of_le hle_m_top))).contDiffOn)
      (contDiff_snd.comp ((ih hTV_nice.1).1.comp
        (hemb_cd.of_le hle_m_top))).contDiffOn
      hY_jet
    have hterm2 := tendstoJet_clm_postcomp hU₀_open hK_prod_U₀ (compSnd.comp spanCLM)
      (by filter_upwards [hW] with i hi
          exact ((hi.1.1.of_le hle_m_top).comp (ih hi.1).1).contDiffOn)
      ((hV.1.of_le hle_m_top).comp (ih hV).1).contDiffOn
      hWV_jet
    have hsum := tendstoJet_add hU₀_open hK_prod_U₀
      (by filter_upwards [hTW_nice_ev] with i hi
          exact ((compFst.contDiff (n := m)).comp
            (contDiff_snd.comp ((ih hi.1).1.comp (hemb_cd.of_le hle_m_top)))).contDiffOn)
      (by filter_upwards [hW] with i hi
          exact (((compSnd.comp spanCLM).contDiff (n := m)).comp
            ((hi.1.1.of_le hle_m_top).comp (ih hi.1).1)).contDiffOn)
      ((compFst.contDiff (n := m)).comp
        (contDiff_snd.comp ((ih hTV_nice.1).1.comp (hemb_cd.of_le hle_m_top)))).contDiffOn
      (((compSnd.comp spanCLM).contDiff (n := m)).comp
        ((hV.1.of_le hle_m_top).comp (ih hV).1)).contDiffOn
      hterm1 hterm2
    refine tendstoJet_congr_eventually hU₀_open hK_prod_U₀ ?_ ?_ hsum
    · filter_upwards [hW, hW_bounds] with i ⟨hWi, _⟩ ⟨hWi_M, hWi_L⟩ q hq
      exact (hasStrictFDerivAt_globalFlow_via_tangent hWi M₁ L₁ hWi_M hWi_L
        (by positivity) (by positivity) r₀ T₁ R_x R_Y hT₁_pos hRx hRY
        (by linarith) (by linarith) q hq).hasFDerivAt.fderiv.symm
    · intro q hq
      exact (hasStrictFDerivAt_globalFlow_via_tangent hV M₁ L₁
        (fun z => le_trans (hM₀ z) (by linarith))
        (fun z => le_trans (hL₀ z) (by linarith))
        (by positivity) (by positivity) r₀ T₁ R_x R_Y hT₁_pos hRx hRY
        (by linarith) (by linarith) q hq).hasFDerivAt.fderiv.symm

lemma contDiff_infty_globalFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → E} (hV : IsNiceVF V) :
    ContDiff ℝ ∞ (globalFlow V) :=
  contDiff_infty.mpr fun _ => (globalFlow_contDiff_and_tendstoJet hV).1

def shellBumpPar {n : ℕ} (a₀ : Parameters n) (r₀ : ℝ) (hr₀ : 0 < r₀) : ContDiffBump a₀ :=
  ⟨3 * r₀ / 2, 7 * r₀ / 4, by positivity, by linarith⟩

def shellBumpRad : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def shellField {n : ℕ} {U : Set (Parameters n)}
    (a₀ : Parameters n) (r₀ : ℝ) (hr₀ : 0 < r₀) (F : Family n U) : Ambient n → Point :=
  fun z =>
    by
      classical
      exact if z.1 ∈ ball a₀ (15 * r₀ / 8) ∧ (1 : ℝ) / 3 < ‖z.2‖ ^ 2 then
        (shellBumpPar a₀ r₀ hr₀ z.1 * shellBumpRad (‖z.2‖ ^ 2)) •
          (F.field z - (⟪z.2, F.field z⟫ / ‖z.2‖ ^ 2) • z.2)
      else 0

def augShellField {n : ℕ} {U : Set (Parameters n)}
    (a₀ : Parameters n) (r₀ : ℝ) (hr₀ : 0 < r₀) (F : Family n U) : Ambient n → Ambient n :=
  fun z => (0, shellField a₀ r₀ hr₀ F z)

def shellFlow {n : ℕ} {U : Set (Parameters n)}
    (a₀ : Parameters n) (r₀ : ℝ) (hr₀ : 0 < r₀) (F : Family n U)
    (p : Parameters n × Point × ℝ) : Point :=
  (globalFlow (augShellField a₀ r₀ hr₀ F) ((p.1, p.2.1), p.2.2)).2

lemma shellField_orthog {n : ℕ} {U : Set (Parameters n)}
    (a₀ : Parameters n) (r₀ : ℝ) (hr₀ : 0 < r₀) (F : Family n U) (b : Parameters n) (x : Point) :
    ⟪x, shellField a₀ r₀ hr₀ F (b, x)⟫ = 0 := by
  classical
  dsimp [shellField]
  split_ifs with h
  · rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by linarith [h.2]), sub_self, mul_zero]
  · simp

lemma shellField_eq_on_sphere {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) {b : Parameters n} (hb : b ∈ closedBall a₀ (3 * r₀ / 2))
    {x : Point} (hx : ‖x‖ = 1) :
    shellField a₀ r₀ hr₀ F (b, x) = F.field (b, x) := by
  classical
  dsimp [shellField]
  have hb_ball : b ∈ ball a₀ (15 * r₀ / 8) :=
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hb) (by linarith))
  have hx_sq : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  have hcond : b ∈ ball a₀ (15 * r₀ / 8) ∧ (1 : ℝ) / 3 < ‖x‖ ^ 2 := ⟨hb_ball, by linarith⟩
  rw [if_pos hcond]
  have hβ : shellBumpPar a₀ r₀ hr₀ b = 1 :=
    (shellBumpPar a₀ r₀ hr₀).one_of_mem_closedBall hb
  have hχ : shellBumpRad (‖x‖ ^ 2) = 1 := by
    rw [hx_sq]
    exact shellBumpRad.one_of_mem_closedBall (mem_closedBall_self shellBumpRad.rIn_pos.le)
  have hbU : b ∈ U := hballU (closedBall_subset_closedBall (by linarith) hb)
  have htan : ⟪x, F.field (b, x)⟫ = 0 := F.tangent b hbU x hx
  rw [hβ, hχ, htan]
  simp

lemma shellBump_zero_outside {n : ℕ} {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {y : Ambient n}
    (hy : y ∉ closedBall a₀ (7 * r₀ / 4) ×ˢ {x : Point | ‖x‖ ^ 2 ∈ Icc (1 / 2) (3 / 2)}) :
    shellBumpPar a₀ r₀ hr₀ y.1 * shellBumpRad (‖y.2‖ ^ 2) = 0 := by
  by_cases hb_le : dist y.1 a₀ ≤ 7 * r₀ / 4
  · have hx_not : ‖y.2‖ ^ 2 ∉ Icc ((1 : ℝ) / 2) (3 / 2) := fun hx_in =>
      hy ⟨Metric.mem_closedBall.mpr hb_le, hx_in⟩
    have hχ0 : shellBumpRad (‖y.2‖ ^ 2) = 0 := by
      apply shellBumpRad.zero_of_le_dist
      change (1 : ℝ) / 2 ≤ dist (‖y.2‖ ^ 2) 1
      rw [Real.dist_eq]
      by_contra hlt
      have habs := abs_lt.mp (not_le.mp hlt)
      exact hx_not ⟨by linarith, by linarith⟩
    rw [hχ0, mul_zero]
  · have hβ0 : shellBumpPar a₀ r₀ hr₀ y.1 = 0 :=
      (shellBumpPar a₀ r₀ hr₀).zero_of_le_dist (le_of_lt (not_le.mp hb_le))
    rw [hβ0, zero_mul]

lemma isNiceVF_augShellField {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) :
    IsNiceVF (augShellField a₀ r₀ hr₀ F) ∧
    tsupport (augShellField a₀ r₀ hr₀ F) ⊆
      closedBall a₀ (2 * r₀) ×ˢ closedBall (0 : Point) 2 := by
  let U_in : Set (Ambient n) := ball a₀ (15 * r₀ / 8) ×ˢ {x : Point | (1 : ℝ) / 3 < ‖x‖ ^ 2}
  have hU_in_open : IsOpen U_in :=
    isOpen_ball.prod (isOpen_lt continuous_const (continuous_norm.pow 2))
  have hU_in_sub : U_in ⊆ parameterRegion U := by
    rintro ⟨b, x⟩ ⟨hb, _⟩
    exact hballU (Metric.mem_closedBall.mpr (le_of_lt (lt_trans (Metric.mem_ball.mp hb) (by linarith))))
  let core : Ambient n → Point := fun z =>
    (shellBumpPar a₀ r₀ hr₀ z.1 * shellBumpRad (‖z.2‖ ^ 2)) •
      (F.field z - (⟪z.2, F.field z⟫ / ‖z.2‖ ^ 2) • z.2)
  have hcore_cd : ContDiffOn ℝ ∞ core U_in := by
    have hnorm_sq : ContDiff ℝ ∞ (fun x : Point => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    have hF_on : ContDiffOn ℝ ∞ F.field U_in := F.smooth.mono hU_in_sub
    have hbump : ContDiffOn ℝ ∞
        (fun z : Ambient n => shellBumpPar a₀ r₀ hr₀ z.1 * shellBumpRad (‖z.2‖ ^ 2)) U_in :=
      (((shellBumpPar a₀ r₀ hr₀).contDiff.comp contDiff_fst).mul
        (shellBumpRad.contDiff.comp (hnorm_sq.comp contDiff_snd))).contDiffOn
    have hinner : ContDiffOn ℝ ∞ (fun z : Ambient n => ⟪z.2, F.field z⟫) U_in :=
      contDiff_snd.contDiffOn.inner ℝ hF_on
    have hdiv : ContDiffOn ℝ ∞ (fun z : Ambient n => ⟪z.2, F.field z⟫ / ‖z.2‖ ^ 2) U_in :=
      hinner.div ((hnorm_sq.comp contDiff_snd).contDiffOn) fun z hz =>
        ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 3) hz.2)
    exact hbump.smul (hF_on.sub (hdiv.smul contDiff_snd.contDiffOn))
  have hshell_cd : ContDiff ℝ ∞ (shellField a₀ r₀ hr₀ F) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz_in : z.1 ∈ ball a₀ (29 * r₀ / 16) ∧ ‖z.2‖ ^ 2 ∈ Ioo ((5 : ℝ) / 12) (7 / 4)
    · have hz_U : z ∈ U_in :=
        ⟨Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hz_in.1) (by linarith)),
         lt_trans (by norm_num) hz_in.2.1⟩
      have hev : shellField a₀ r₀ hr₀ F =ᶠ[𝓝 z] core := by
        filter_upwards [hU_in_open.mem_nhds hz_U] with y hy
        classical
        change (if y.1 ∈ ball a₀ (15 * r₀ / 8) ∧ (1 : ℝ) / 3 < ‖y.2‖ ^ 2 then core y else 0) = core y
        exact if_pos hy
      exact (hcore_cd.contDiffAt (hU_in_open.mem_nhds hz_U)).congr_of_eventuallyEq hev
    · have hK_mid : IsClosed (closedBall a₀ (7 * r₀ / 4) ×ˢ {x : Point | ‖x‖ ^ 2 ∈ Icc (1 / 2) (3 / 2)}) :=
        isClosed_closedBall.prod (isClosed_Icc.preimage (continuous_norm.pow 2))
      have hz_out : z ∉ closedBall a₀ (7 * r₀ / 4) ×ˢ {x : Point | ‖x‖ ^ 2 ∈ Icc (1 / 2) (3 / 2)} := by
        rintro ⟨hz1, hz2⟩
        apply hz_in
        refine ⟨Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz1) (by linarith)), ?_⟩
        exact ⟨lt_of_lt_of_le (by norm_num) hz2.1, lt_of_le_of_lt hz2.2 (by norm_num)⟩
      have hev0 : shellField a₀ r₀ hr₀ F =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK_mid.isOpen_compl.mem_nhds hz_out] with y hy
        classical
        dsimp [shellField]
        split_ifs with hy_if
        · rw [shellBump_zero_outside hr₀ hy, zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have haug_cd : ContDiff ℝ ∞ (augShellField a₀ r₀ hr₀ F) :=
    contDiff_const.prodMk hshell_cd
  have htsupp : tsupport (augShellField a₀ r₀ hr₀ F) ⊆
      closedBall a₀ (2 * r₀) ×ˢ closedBall (0 : Point) 2 := by
    refine closure_minimal ?_ (isClosed_closedBall.prod isClosed_closedBall)
    rintro ⟨b, x⟩ hne
    have hsh_ne : shellField a₀ r₀ hr₀ F (b, x) ≠ 0 := by
      intro hz; apply hne; simp [augShellField, hz]
    have hmem_mid : ((b, x) : Ambient n) ∈
        closedBall a₀ (7 * r₀ / 4) ×ˢ {x : Point | ‖x‖ ^ 2 ∈ Icc (1 / 2) (3 / 2)} := by
      by_contra hnot
      apply hsh_ne
      classical
      dsimp [shellField]
      split_ifs
      · rw [shellBump_zero_outside hr₀ hnot, zero_smul]
      · rfl
    refine ⟨closedBall_subset_closedBall (by linarith) hmem_mid.1, ?_⟩
    have hx2 : ‖x‖ ≤ 2 := by nlinarith [hmem_mid.2.2, norm_nonneg x]
    simpa using hx2
  have hcomp : IsCompact (closedBall a₀ (2 * r₀) ×ˢ closedBall (0 : Point) 2) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  exact ⟨⟨haug_cd, hcomp.of_isClosed_subset (isClosed_tsupport _) htsupp⟩, htsupp⟩

lemma augShellField_fst_flow {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) (b : Parameters n) (x : Point) (t : ℝ) :
    (globalFlow (augShellField a₀ r₀ hr₀ F) ((b, x), t)).1 = b := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  let f : ℝ → Parameters n := fun s => (globalFlow (augShellField a₀ r₀ hr₀ F) ((b, x), s)).1
  have hfd : ∀ s, HasDerivAt f 0 s :=
    fun s => (hasDerivAt_globalFlow_time hnice (b, x) s).fst
  have hconst : ∀ s, f s = f 0 := fun s =>
    is_const_of_deriv_eq_zero (fun r => (hfd r).differentiableAt) (fun r => (hfd r).deriv) s 0
  have h0 : f 0 = b := congr_arg Prod.fst (globalFlow_zero hnice (b, x))
  exact (hconst t).trans h0

lemma shellFlow_zero {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) (b : Parameters n) (x : Point) :
    shellFlow a₀ r₀ hr₀ F (b, x, 0) = x := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  exact congr_arg Prod.snd (globalFlow_zero hnice (b, x))

lemma hasDerivAt_shellFlow_time {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) (b : Parameters n) (x : Point) (t : ℝ) :
    HasDerivAt (fun s => shellFlow a₀ r₀ hr₀ F (b, x, s))
      (shellField a₀ r₀ hr₀ F (b, shellFlow a₀ r₀ hr₀ F (b, x, t))) t := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  have hd := (hasDerivAt_globalFlow_time hnice (b, x) t).snd
  have hfst := augShellField_fst_flow hr₀ hballU F b x t
  have hpair : globalFlow (augShellField a₀ r₀ hr₀ F) ((b, x), t) =
      (b, shellFlow a₀ r₀ hr₀ F (b, x, t)) :=
    Prod.ext hfst rfl
  rw [hpair] at hd
  exact hd

lemma shellFlow_add {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) (b : Parameters n) (x : Point) (s t : ℝ) :
    shellFlow a₀ r₀ hr₀ F (b, shellFlow a₀ r₀ hr₀ F (b, x, s), t) =
      shellFlow a₀ r₀ hr₀ F (b, x, s + t) := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  have hfst := augShellField_fst_flow hr₀ hballU F b x s
  have hp : (b, (globalFlow (augShellField a₀ r₀ hr₀ F) ((b, x), s)).2) =
      globalFlow (augShellField a₀ r₀ hr₀ F) ((b, x), s) :=
    Prod.ext hfst.symm rfl
  dsimp [shellFlow]
  rw [hp, globalFlow_add hnice]

lemma shellFlow_norm_eq {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) (b : Parameters n) (x : Point) (t : ℝ) :
    ‖shellFlow a₀ r₀ hr₀ F (b, x, t)‖ = ‖x‖ := by
  let γ : ℝ → Point := fun s => shellFlow a₀ r₀ hr₀ F (b, x, s)
  let g : ℝ → ℝ := fun s => ‖γ s‖ ^ 2
  have hgd : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hdγ := hasDerivAt_shellFlow_time hr₀ hballU F b x s
    have hd_sq : HasDerivAt (fun r => ⟪γ r, γ r⟫)
        (⟪γ s, shellField a₀ r₀ hr₀ F (b, γ s)⟫ + ⟪shellField a₀ r₀ hr₀ F (b, γ s), γ s⟫) s :=
      hdγ.inner ℝ hdγ
    have hz1 : ⟪γ s, shellField a₀ r₀ hr₀ F (b, γ s)⟫ = 0 :=
      shellField_orthog a₀ r₀ hr₀ F b (γ s)
    have hz2 : ⟪shellField a₀ r₀ hr₀ F (b, γ s), γ s⟫ = 0 := by
      rw [real_inner_comm, hz1]
    rw [hz1, hz2, add_zero] at hd_sq
    have heq : g = fun r => ⟪γ r, γ r⟫ := by
      funext r; exact (real_inner_self_eq_norm_sq (γ r)).symm
    rwa [heq]
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hgd s).differentiableAt) (fun s => (hgd s).deriv) t 0
  have h0 : γ 0 = x := shellFlow_zero hr₀ hballU F b x
  have hsq : ‖γ t‖ ^ 2 = ‖x‖ ^ 2 := by simpa [g, h0] using hconst
  nlinarith [norm_nonneg (γ t), norm_nonneg x]

lemma contDiff_shellFlow {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) :
    ContDiff ℝ ∞ (shellFlow a₀ r₀ hr₀ F) := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  have hreassoc : ContDiff ℝ ∞ (fun p : Parameters n × Point × ℝ => ((p.1, p.2.1), p.2.2)) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  exact contDiff_snd.comp ((contDiff_infty_globalFlow hnice).comp hreassoc)

lemma tendstoJet_shellFlow_nhds {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U)
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F₀ : Family n U) (m : ℕ) {K_bx : Set (Ambient n)} (hK_bx : IsCompact K_bx)
    {T : ℝ} (hT : 0 < T) :
    letI := smoothTopology n U
    TendstoJet (𝓝 F₀) m (K_bx ×ˢ Icc (-T) T)
      (fun G p => shellFlow a₀ r₀ hr₀ G (p.1.1, p.1.2, p.2))
      (fun p => shellFlow a₀ r₀ hr₀ F₀ (p.1.1, p.1.2, p.2)) := by
  let _ := smoothTopology n U
  let K_supp : Set (Ambient n) := closedBall a₀ (2 * r₀) ×ˢ closedBall (0 : Point) 2
  have hK_supp_comp : IsCompact K_supp := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK_supp_U : K_supp ⊆ parameterRegion U := fun z hz => hballU hz.1
  let U_in : Set (Ambient n) := ball a₀ (15 * r₀ / 8) ×ˢ {x : Point | (1 : ℝ) / 3 < ‖x‖ ^ 2}
  have hU_in_open : IsOpen U_in :=
    isOpen_ball.prod (isOpen_lt continuous_const (continuous_norm.pow 2))
  let K_in : Set (Ambient n) := closedBall a₀ (29 * r₀ / 16) ×ˢ
    {x : Point | ‖x‖ ^ 2 ∈ Icc ((5 : ℝ) / 12) (7 / 4)}
  have hK_in_comp : IsCompact K_in := by
    refine (isCompact_closedBall _ _).prod ?_
    refine (isCompact_closedBall (0 : Point) 2).of_isClosed_subset
      (isClosed_Icc.preimage (continuous_norm.pow 2)) ?_
    intro x hx
    have : ‖x‖ ≤ 2 := by nlinarith [hx.2, norm_nonneg x]
    simpa using this
  have hK_in_U_in : K_in ⊆ U_in := by
    rintro ⟨b, x⟩ ⟨hb, hx⟩
    exact ⟨Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hb) (by linarith)),
      lt_of_lt_of_le (by norm_num) hx.1⟩
  have hjet_field : TendstoJet (𝓝 F₀) m K_supp (fun G => G.field) F₀.field := by
    intro j hj
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let W_open := {G : Family n U | ∀ k ≤ m, ∀ z ∈ K_supp,
      ‖iteratedFDeriv ℝ k F₀.field z - iteratedFDeriv ℝ k G.field z‖ < ε}
    have hW_open : IsOpen W_open := smoothTopology_ball_isOpen hU F₀ hK_supp_comp hK_supp_U m hε
    have hF₀_mem : F₀ ∈ W_open := fun _ _ _ _ => by simpa using hε
    filter_upwards [hW_open.mem_nhds hF₀_mem] with G hG z hz
    simpa [dist_eq_norm] using hG j hj z hz
  have hle_m_top : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
  let bump2 : Ambient n → ℝ := fun z =>
    shellBumpPar a₀ r₀ hr₀ z.1 * shellBumpRad (‖z.2‖ ^ 2)
  have hbump2_cd : ContDiffOn ℝ m bump2 U_in :=
    ((((shellBumpPar a₀ r₀ hr₀).contDiff.comp contDiff_fst).mul
      (shellBumpRad.contDiff.comp ((contDiff_norm_sq ℝ).comp contDiff_snd))).of_le
      hle_m_top).contDiffOn
  have hU_in_U : U_in ⊆ parameterRegion U := fun z hz =>
    hballU (Metric.mem_closedBall.mpr (le_of_lt (lt_trans (Metric.mem_ball.mp hz.1) (by linarith))))
  have hK_in_K_supp : K_in ⊆ K_supp := by
    rintro ⟨b, x⟩ ⟨hb, hx⟩
    refine ⟨closedBall_subset_closedBall (by linarith) hb, ?_⟩
    have : ‖x‖ ≤ 2 := by nlinarith [hx.2, norm_nonneg x]
    simpa using this
  have hjet_field_in := tendstoJet_mono_set hK_in_K_supp hjet_field
  have hinner_cd : ∀ H : Family n U, ContDiffOn ℝ m (fun z : Ambient n => ⟪z.2, H.field z⟫) U_in :=
    fun H => contDiff_snd.contDiffOn.inner ℝ ((H.smooth.mono hU_in_U).of_le hle_m_top)
  have hjet_inner : TendstoJet (𝓝 F₀) m K_in
      (fun G z => ⟪z.2, G.field z⟫) (fun z => ⟪z.2, F₀.field z⟫) :=
    tendstoJet_bilin (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Point))
      hK_in_comp hU_in_open hK_in_U_in
      (Eventually.of_forall fun _ => contDiff_snd.contDiffOn)
      (Eventually.of_forall fun G => (G.smooth.mono hU_in_U).of_le hle_m_top)
      contDiff_snd.contDiffOn
      ((F₀.smooth.mono hU_in_U).of_le hle_m_top)
      (tendstoJet_const _ m K_in Prod.snd) hjet_field_in
  let inv_norm_sq : Ambient n → ℝ := fun z => (‖z.2‖ ^ 2)⁻¹
  have hinv_cd : ContDiffOn ℝ m inv_norm_sq U_in :=
    (((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn.inv
      fun z hz => ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 3) hz.2)).of_le hle_m_top
  have hjet_div : TendstoJet (𝓝 F₀) m K_in
      (fun G z => ⟪z.2, G.field z⟫ * inv_norm_sq z)
      (fun z => ⟪z.2, F₀.field z⟫ * inv_norm_sq z) :=
    tendstoJet_bilin isBoundedBilinearMap_mul hK_in_comp hU_in_open hK_in_U_in
      (Eventually.of_forall hinner_cd)
      (Eventually.of_forall fun _ => hinv_cd)
      (hinner_cd F₀) hinv_cd
      hjet_inner (tendstoJet_const _ m K_in inv_norm_sq)
  have hjet_proj : TendstoJet (𝓝 F₀) m K_in
      (fun G z => -(⟪z.2, G.field z⟫ * inv_norm_sq z) • z.2)
      (fun z => -(⟪z.2, F₀.field z⟫ * inv_norm_sq z) • z.2) := by
    have hsmul := tendstoJet_bilin isBoundedBilinearMap_smul hK_in_comp hU_in_open hK_in_U_in
      (Eventually.of_forall fun G => (hinner_cd G).mul hinv_cd)
      (Eventually.of_forall fun _ => contDiff_snd.contDiffOn)
      ((hinner_cd F₀).mul hinv_cd)
      contDiff_snd.contDiffOn
      hjet_div (tendstoJet_const _ m K_in Prod.snd)
    have hneg_clm := tendstoJet_clm_postcomp hU_in_open hK_in_U_in (-ContinuousLinearMap.id ℝ Point)
      (Eventually.of_forall fun G => ((hinner_cd G).mul hinv_cd).smul contDiff_snd.contDiffOn)
      (((hinner_cd F₀).mul hinv_cd).smul contDiff_snd.contDiffOn)
      hsmul
    refine tendstoJet_congr_eventually hU_in_open hK_in_U_in
      (Eventually.of_forall fun _ _ _ => by simp) (fun _ _ => by simp) hneg_clm
  have hproj_cd : ∀ H : Family n U, ContDiffOn ℝ m
      (fun z : Ambient n => -(⟪z.2, H.field z⟫ * inv_norm_sq z) • z.2) U_in :=
    fun H => (((hinner_cd H).mul hinv_cd).neg).smul contDiff_snd.contDiffOn
  have hjet_tan := tendstoJet_add hU_in_open hK_in_U_in
    (Eventually.of_forall fun G => (G.smooth.mono hU_in_U).of_le hle_m_top)
    (Eventually.of_forall hproj_cd)
    ((F₀.smooth.mono hU_in_U).of_le hle_m_top)
    (hproj_cd F₀)
    hjet_field_in hjet_proj
  have hjet_core := tendstoJet_bilin isBoundedBilinearMap_smul hK_in_comp hU_in_open hK_in_U_in
    (Eventually.of_forall fun _ => hbump2_cd)
    (Eventually.of_forall fun G => ((G.smooth.mono hU_in_U).of_le hle_m_top).add (hproj_cd G))
    hbump2_cd
    (((F₀.smooth.mono hU_in_U).of_le hle_m_top).add (hproj_cd F₀))
    (tendstoJet_const _ m K_in bump2) hjet_tan
  have hjet_shell : TendstoJet (𝓝 F₀) m K_supp
      (fun G => shellField a₀ r₀ hr₀ G) (shellField a₀ r₀ hr₀ F₀) := by
    intro j hj
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hjet_core j hj) ε hε] with G hG z _
    by_cases hz_in : z ∈ K_in
    · have heq_H : ∀ (H : Family n U), ∀ y ∈ U_in, shellField a₀ r₀ hr₀ H y =
          bump2 y • (H.field y + -(⟪y.2, H.field y⟫ * inv_norm_sq y) • y.2) := by
        intro H y hy
        classical
        dsimp [shellField]
        rw [if_pos ⟨hy.1, hy.2⟩]
        simp [bump2, inv_norm_sq, div_eq_mul_inv, sub_eq_add_neg, neg_smul]
      have hz_nhds : U_in ∈ 𝓝 z := hU_in_open.mem_nhds (hK_in_U_in hz_in)
      have h1 : iteratedFDeriv ℝ j (shellField a₀ r₀ hr₀ G) z =
          iteratedFDeriv ℝ j (fun y => bump2 y • (G.field y + -(⟪y.2, G.field y⟫ * inv_norm_sq y) • y.2)) z :=
        (Filter.EventuallyEq.iteratedFDeriv ℝ (Filter.eventuallyEq_of_mem hz_nhds (heq_H G)) j).eq_of_nhds
      have h2 : iteratedFDeriv ℝ j (shellField a₀ r₀ hr₀ F₀) z =
          iteratedFDeriv ℝ j (fun y => bump2 y • (F₀.field y + -(⟪y.2, F₀.field y⟫ * inv_norm_sq y) • y.2)) z :=
        (Filter.EventuallyEq.iteratedFDeriv ℝ (Filter.eventuallyEq_of_mem hz_nhds (heq_H F₀)) j).eq_of_nhds
      rw [h1, h2]
      exact hG z hz_in
    · have hK_mid : IsClosed (closedBall a₀ (7 * r₀ / 4) ×ˢ {x : Point | ‖x‖ ^ 2 ∈ Icc (1 / 2) (3 / 2)}) :=
        isClosed_closedBall.prod (isClosed_Icc.preimage (continuous_norm.pow 2))
      have hz_out : z ∉ closedBall a₀ (7 * r₀ / 4) ×ˢ {x : Point | ‖x‖ ^ 2 ∈ Icc (1 / 2) (3 / 2)} := by
        rintro ⟨hz1, hz2⟩
        apply hz_in
        exact ⟨closedBall_subset_closedBall (by linarith) hz1,
          ⟨le_trans (by norm_num) hz2.1, le_trans hz2.2 (by norm_num)⟩⟩
      have hzero_any : ∀ H : Family n U, iteratedFDeriv ℝ j (shellField a₀ r₀ hr₀ H) z = 0 := by
        intro H
        have hev0 : shellField a₀ r₀ hr₀ H =ᶠ[𝓝 z] 0 := by
          filter_upwards [hK_mid.isOpen_compl.mem_nhds hz_out] with y hy
          classical
          dsimp [shellField]
          split_ifs
          · rw [shellBump_zero_outside hr₀ hy, zero_smul]
          · rfl
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev0 j).eq_of_nhds]
        exact iteratedFDeriv_zero_map j z
      simp [hzero_any G, hzero_any F₀, hε]
  have hjet_aug : TendstoJet (𝓝 F₀) m K_supp
      (fun G => augShellField a₀ r₀ hr₀ G) (augShellField a₀ r₀ hr₀ F₀) :=
    tendstoJet_clm_postcomp isOpen_univ (subset_univ K_supp)
      (ContinuousLinearMap.inr ℝ (Parameters n) Point)
      (Eventually.of_forall fun G =>
        (((isNiceVF_augShellField hr₀ hballU G).1.1.snd).of_le hle_m_top).contDiffOn)
      (((isNiceVF_augShellField hr₀ hballU F₀).1.1.snd).of_le hle_m_top).contDiffOn
      hjet_shell
  have hF₀_nice := isNiceVF_augShellField hr₀ hballU F₀
  have hflow_aug := (globalFlow_contDiff_and_tendstoJet hF₀_nice.1).2
    hK_supp_comp hK_bx hT hF₀_nice.2
    (Eventually.of_forall fun G => isNiceVF_augShellField hr₀ hballU G)
    hjet_aug
  exact tendstoJet_clm_postcomp isOpen_univ (subset_univ _)
    (ContinuousLinearMap.snd ℝ (Parameters n) Point)
    (Eventually.of_forall fun G =>
      ((contDiff_infty_globalFlow (isNiceVF_augShellField hr₀ hballU G).1).of_le
        hle_m_top).contDiffOn)
    ((contDiff_infty_globalFlow hF₀_nice.1).of_le hle_m_top).contDiffOn
    hflow_aug

def cross3 (x y : Point) : Point :=
  WithLp.toLp 2 ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

lemma point_inner_eq (x y : Point) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  ring

lemma point_norm_sq_eq (x : Point) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, point_inner_eq]
  ring

lemma inner_cross3_left (x y : Point) : ⟪x, cross3 x y⟫ = 0 := by
  rw [point_inner_eq]
  simp [cross3]
  ring

lemma inner_cross3_right (x y : Point) : ⟪y, cross3 x y⟫ = 0 := by
  rw [point_inner_eq]
  simp [cross3]
  ring

lemma norm_sq_cross3 (x y : Point) :
    ‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  rw [point_norm_sq_eq, point_norm_sq_eq, point_norm_sq_eq, point_inner_eq]
  simp [cross3]
  ring

structure IsONFrame (e₀ e₁ e₂ : Point) : Prop where
  norm₀ : ‖e₀‖ = 1
  norm₁ : ‖e₁‖ = 1
  norm₂ : ‖e₂‖ = 1
  orth₀₁ : ⟪e₀, e₁⟫ = 0
  orth₀₂ : ⟪e₀, e₂⟫ = 0
  orth₁₂ : ⟪e₁, e₂⟫ = 0

lemma isONFrame_cross3 {q₀ e_v : Point} (hq₀ : ‖q₀‖ = 1) (hev : ‖e_v‖ = 1) (horth : ⟪q₀, e_v⟫ = 0) :
    IsONFrame q₀ e_v (cross3 q₀ e_v) := by
  have hsq : ‖cross3 q₀ e_v‖ ^ 2 = 1 := by
    rw [norm_sq_cross3, hq₀, hev, horth]
    norm_num
  have hn : ‖cross3 q₀ e_v‖ = 1 := by nlinarith [norm_nonneg (cross3 q₀ e_v)]
  exact ⟨hq₀, hev, hn, horth, inner_cross3_left q₀ e_v, inner_cross3_right q₀ e_v⟩

lemma isONFrame_repr {e₀ e₁ e₂ : Point} (h : IsONFrame e₀ e₁ e₂) (x : Point) :
    x = ⟪e₀, x⟫ • e₀ + ⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ := by
  let v : Fin 3 → Point := ![e₀, e₁, e₂]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, h.norm₀, h.norm₁, h.norm₂, h.orth₀₁, h.orth₀₂, h.orth₁₂, real_inner_comm]
  let B : Module.Basis (Fin 3) ℝ Point :=
    basisOfOrthonormalOfCardEqFinrank horth (by simp)
  let y : Point := x - (⟪e₀, x⟫ • e₀ + ⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂)
  have hy_orth : ∀ i : Fin 3, ⟪v i, y⟫ = 0 := by
    have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm]; exact h.orth₀₁
    have h20 : ⟪e₂, e₀⟫ = 0 := by rw [real_inner_comm]; exact h.orth₀₂
    have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h.orth₁₂
    intro i
    fin_cases i <;>
      simp [v, y, inner_sub_right, inner_add_right, inner_smul_right,
        h.norm₀, h.norm₁, h.norm₂, h.orth₀₁, h.orth₀₂, h.orth₁₂, h10, h20, h21]
  have hBy : ∑ i : Fin 3, B.repr y i • v i = y := by
    have hsum := B.sum_repr y
    have hBi : ∀ i, B i = v i := fun i => congr_fun (coe_basisOfOrthonormalOfCardEqFinrank horth _) i
    simpa [hBi] using hsum
  have hy_orth' : ∀ i : Fin 3, ⟪y, v i⟫ = 0 := fun i => by rw [real_inner_comm]; exact hy_orth i
  have hy_self : ⟪y, y⟫ = 0 := by
    nth_rw 2 [← hBy]
    rw [Fin.sum_univ_three]
    simp [inner_add_right, inner_smul_right, hy_orth']
  have hy0 : y = 0 := inner_self_eq_zero.mp hy_self
  exact sub_eq_zero.mp hy0

def gcSection (q₀ e_u : Point) (u : ℝ) : Point :=
  Real.cos u • q₀ + Real.sin u • e_u

def gcSectionDeriv (q₀ e_u : Point) (u : ℝ) : Point :=
  -Real.sin u • q₀ + Real.cos u • e_u

lemma contDiff_gcSection (q₀ e_u : Point) : ContDiff ℝ ∞ (gcSection q₀ e_u) :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma hasDerivAt_gcSection (q₀ e_u : Point) (u : ℝ) :
    HasDerivAt (gcSection q₀ e_u) (gcSectionDeriv q₀ e_u u) u := by
  have h1 := (Real.hasDerivAt_cos u).smul_const q₀
  have h2 := (Real.hasDerivAt_sin u).smul_const e_u
  exact (h1.add h2).congr_deriv (by simp [gcSectionDeriv, neg_smul])

lemma gcSection_props {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u) (u : ℝ) :
    ‖gcSection q₀ e_u u‖ = 1 ∧
    ‖gcSectionDeriv q₀ e_u u‖ = 1 ∧
    ⟪e_v, gcSection q₀ e_u u⟫ = 0 ∧
    ⟪e_v, gcSectionDeriv q₀ e_u u⟫ = 0 ∧
    ⟪gcSection q₀ e_u u, gcSectionDeriv q₀ e_u u⟫ = 0 ∧
    ⟪q₀, gcSection q₀ e_u u⟫ = Real.cos u ∧
    ⟪e_u, gcSection q₀ e_u u⟫ = Real.sin u := by
  have hq_eu : ⟪e_u, q₀⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₂
  have hev_q : ⟪e_v, q₀⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₁
  have hnorm1_sq : ‖gcSection q₀ e_u u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [gcSection, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf.norm₀, hf.norm₂, hf.orth₀₂, hq_eu]
    linarith [Real.cos_sq_add_sin_sq u]
  have hnorm2_sq : ‖gcSectionDeriv q₀ e_u u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [gcSectionDeriv, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf.norm₀, hf.norm₂, hf.orth₀₂, hq_eu]
    linarith [Real.cos_sq_add_sin_sq u]
  refine ⟨by nlinarith [norm_nonneg (gcSection q₀ e_u u)],
    by nlinarith [norm_nonneg (gcSectionDeriv q₀ e_u u)], ?_, ?_, ?_, ?_, ?_⟩
  · simp [gcSection, inner_add_right, inner_smul_right, hev_q, hf.orth₁₂]
  · simp [gcSectionDeriv, inner_add_right, inner_smul_right, hev_q, hf.orth₁₂]
  · simp only [gcSection, gcSectionDeriv, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hf.norm₀, hf.norm₂, hf.orth₀₂, hq_eu]
    ring
  · simp [gcSection, inner_add_right, inner_smul_right, hf.norm₀, hf.orth₀₂]
  · simp [gcSection, inner_add_right, inner_smul_right, hf.norm₂, hq_eu]

lemma gcSection_injOn {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u) :
    InjOn (gcSection q₀ e_u) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hsin : Real.sin u₁ = Real.sin u₂ := by
    have h1 := (gcSection_props hf u₁).2.2.2.2.2.2
    have h2 := (gcSection_props hf u₂).2.2.2.2.2.2
    rw [← h1, ← h2, heq]
  have ha1 := Real.arcsin_sin hu₁.1 hu₁.2
  have ha2 := Real.arcsin_sin hu₂.1 hu₂.2
  rw [← ha1, ← ha2, hsin]

lemma gcSection_of_orthog {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u)
    {x : Point} (hx : ‖x‖ = 1) (hev : ⟪e_v, x⟫ = 0) (hq : 0 < ⟪q₀, x⟫) :
    x = gcSection q₀ e_u (Real.arcsin ⟪e_u, x⟫) := by
  have hrepr := isONFrame_repr hf x
  rw [hev, zero_smul, add_zero] at hrepr
  have hnorm_sq : ⟪q₀, x⟫ ^ 2 + ⟪e_u, x⟫ ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
    rw [← real_inner_self_eq_norm_sq] at h1
    nth_rw 1 [hrepr] at h1
    nth_rw 1 [hrepr] at h1
    have hq_eu : ⟪e_u, q₀⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₂
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf.norm₀, hf.orth₀₂, hq_eu] at *
    nlinarith
  have heu_le : |⟪e_u, x⟫| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg ⟪q₀, x⟫]
  have hsin : Real.sin (Real.arcsin ⟪e_u, x⟫) = ⟪e_u, x⟫ :=
    Real.sin_arcsin (abs_le.mp heu_le).1 (abs_le.mp heu_le).2
  have hcos : Real.cos (Real.arcsin ⟪e_u, x⟫) = ⟪q₀, x⟫ := by
    rw [Real.cos_arcsin]
    have hsq_eq : 1 - ⟪e_u, x⟫ ^ 2 = ⟪q₀, x⟫ ^ 2 := by linarith
    rw [hsq_eq, Real.sqrt_sq hq.le]
  rw [gcSection, hcos, hsin]
  exact hrepr

lemma periodicOrbit_eq_shellFlow {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) {b : Parameters n} (hb : b ∈ closedBall a₀ (3 * r₀ / 2))
    {γ : ℝ → Point} (hunit : ∀ t, ‖γ t‖ = 1)
    (hderiv : ∀ t, HasDerivAt γ (F.field (b, γ t)) t) (t : ℝ) :
    γ t = shellFlow a₀ r₀ hr₀ F (b, γ 0, t) := by
  have hnice := (isNiceVF_augShellField hr₀ hballU F).1
  let Γ : ℝ → Ambient n := fun s => (b, γ s)
  have hΓd : ∀ s, HasDerivAt Γ (augShellField a₀ r₀ hr₀ F (Γ s)) s := by
    intro s
    have hsh := shellField_eq_on_sphere hr₀ hballU F hb (hunit s)
    dsimp [augShellField, Γ]
    rw [hsh]
    exact (hasDerivAt_const s b).prodMk (hderiv s)
  have heq := globalFlow_eq_of_sol_univ hnice hΓd t
  exact congr_arg Prod.snd heq

lemma periodicOrbit_field_ne_zero {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) {b : Parameters n} (hb : b ∈ closedBall a₀ (3 * r₀ / 2))
    {C : Set Point} (hC : IsPeriodicOrbit (fun x => F.field (b, x)) C) :
    ∀ x ∈ C, F.field (b, x) ≠ 0 := by
  obtain ⟨γ, _, _, _, ⟨s₁, s₂, hne⟩, rfl, hγ⟩ := hC
  rintro _ ⟨t₀, rfl⟩ hz0
  let γ_sh : ℝ → Point := fun t => γ (t₀ + t)
  have hsh_unit : ∀ t, ‖γ_sh t‖ = 1 := fun t => (hγ (t₀ + t)).1
  have hsh_d : ∀ t, HasDerivAt γ_sh (F.field (b, γ_sh t)) t := fun t =>
    ((hγ (t₀ + t)).2.scomp t ((hasDerivAt_id t).const_add t₀)).congr_deriv (one_smul ℝ _)
  let c_const : ℝ → Point := fun _ => γ t₀
  have hc_unit : ∀ t, ‖c_const t‖ = 1 := fun _ => (hγ t₀).1
  have hc_d : ∀ t, HasDerivAt c_const (F.field (b, c_const t)) t := by
    intro t
    dsimp [c_const]
    rw [hz0]
    exact hasDerivAt_const t (γ t₀)
  have h_all : ∀ t, γ (t₀ + t) = γ t₀ := by
    intro t
    have h1 := periodicOrbit_eq_shellFlow hr₀ hballU F hb hsh_unit hsh_d t
    have h2 := periodicOrbit_eq_shellFlow hr₀ hballU F hb hc_unit hc_d t
    dsimp [γ_sh, c_const] at h1 h2
    rw [add_zero] at h1
    exact h1.trans h2.symm
  have hs1 : γ s₁ = γ t₀ := by simpa using h_all (s₁ - t₀)
  have hs2 : γ s₂ = γ t₀ := by simpa using h_all (s₂ - t₀)
  exact hne (hs1.trans hs2.symm)

lemma exists_minimal_period {n : ℕ} {U : Set (Parameters n)}
    {a₀ : Parameters n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hballU : closedBall a₀ (2 * r₀) ⊆ U)
    (F : Family n U) {b : Parameters n} (hb : b ∈ closedBall a₀ (3 * r₀ / 2))
    {C : Set Point} (hC : IsPeriodicOrbit (fun x => F.field (b, x)) C) :
    ∃ (γ : ℝ → Point) (T_min : ℝ),
      0 < T_min ∧ Function.Periodic γ T_min ∧ InjOn γ (Ico 0 T_min) ∧
      C = range γ ∧ ContDiff ℝ ∞ γ ∧
      (∀ t, γ t = shellFlow a₀ r₀ hr₀ F (b, γ 0, t)) ∧
      (∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (b, γ t)) t) := by
  have hne0_all := periodicOrbit_field_ne_zero hr₀ hballU F hb hC
  obtain ⟨γ, T, hT, hper, _, hC_eq, hγ⟩ := hC
  have hflow : ∀ t, γ t = shellFlow a₀ r₀ hr₀ F (b, γ 0, t) :=
    periodicOrbit_eq_shellFlow hr₀ hballU F hb (fun t => (hγ t).1) (fun t => (hγ t).2)
  have hγ_cd : ContDiff ℝ ∞ γ := by
    have hfun : γ = fun t : ℝ => shellFlow a₀ r₀ hr₀ F (b, γ 0, t) := funext hflow
    rw [hfun]
    exact (contDiff_shellFlow hr₀ hballU F).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  let v₀ : Point := F.field (b, γ 0)
  have hv₀_ne : v₀ ≠ 0 := hne0_all (γ 0) (hC_eq.symm ▸ mem_range_self 0)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  have hlo : (fun p : ℝ => γ p - γ 0 - p • v₀) =o[𝓝 0] (fun p : ℝ => p) := by
    have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp (hγ 0).2
    simpa [zero_add] using hd
  obtain ⟨δ₀, hδ₀_pos, hδ₀_err⟩ := Metric.eventually_nhds_iff_ball.mp
    (Asymptotics.isLittleO_iff.mp hlo (half_pos hv₀_pos))
  let P : Set ℝ := {p : ℝ | 0 < p ∧ Function.Periodic γ p}
  have hT_mem : T ∈ P := ⟨hT, hper⟩
  have hP_ne : P.Nonempty := ⟨T, hT_mem⟩
  have hP_lb : ∀ p ∈ P, δ₀ ≤ p := by
    intro p ⟨hp_pos, hp_per⟩
    by_contra hlt
    have hp_ball : p ∈ ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp_pos]
      exact not_le.mp hlt
    have herr := hδ₀_err p hp_ball
    rw [Real.norm_eq_abs, abs_of_pos hp_pos] at herr
    have hp_eq : γ p = γ 0 := by simpa using hp_per 0
    rw [hp_eq, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hp_pos] at herr
    nlinarith
  have hP_bdd : BddBelow P := ⟨δ₀, hP_lb⟩
  let T_min : ℝ := sInf P
  have hT_min_ge : δ₀ ≤ T_min := le_csInf hP_ne hP_lb
  have hT_min_pos : 0 < T_min := lt_of_lt_of_le hδ₀_pos hT_min_ge
  have hper_min : Function.Periodic γ T_min := by
    intro x
    apply eq_of_forall_dist_le
    intro ε hε
    have hcont : ContinuousAt γ (x + T_min) := (hγ (x + T_min)).2.continuousAt
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨p, hpP, hp_lt⟩ := exists_lt_of_csInf_lt hP_ne (lt_add_of_pos_right T_min hη_pos)
    have hp_ge : T_min ≤ p := csInf_le hP_bdd hpP
    have hdist_p : dist (x + p) (x + T_min) < η := by
      rw [Real.dist_eq]
      have hsub : x + p - (x + T_min) = p - T_min := by ring
      rw [hsub, abs_of_nonneg (sub_nonneg.mpr hp_ge)]
      linarith
    have hγ_xp : γ (x + p) = γ x := hpP.2 x
    rw [dist_comm, ← hγ_xp]
    exact le_of_lt (hη hdist_p)
  have h_eq_period : ∀ s₁ s₂ : ℝ, γ s₁ = γ s₂ → s₁ < s₂ → s₂ - s₁ ∈ P := by
    intro s₁ s₂ heq_s hlt_s
    refine ⟨sub_pos.mpr hlt_s, fun t => ?_⟩
    have h1 : γ (t + (s₂ - s₁)) = shellFlow a₀ r₀ hr₀ F (b, γ s₂, t - s₁) := by
      rw [hflow (t + (s₂ - s₁)), hflow s₂, shellFlow_add hr₀ hballU F]
      congr 1; congr 1; ring
    have h2 : γ t = shellFlow a₀ r₀ hr₀ F (b, γ s₁, t - s₁) := by
      rw [hflow t, hflow s₁, shellFlow_add hr₀ hballU F]
      congr 1; congr 1; ring
    rw [h1, ← heq_s, ← h2]
  have hinj : InjOn γ (Ico 0 T_min) := by
    intro s₁ hs₁ s₂ hs₂ heq_s
    by_contra hne_s
    rcases lt_or_gt_of_ne hne_s with hlt | hgt
    · have hpP := h_eq_period s₁ s₂ heq_s hlt
      have hge := csInf_le hP_bdd hpP
      dsimp [T_min] at hs₂
      linarith [hs₁.1, hs₂.2]
    · have hpP := h_eq_period s₂ s₁ heq_s.symm hgt
      have hge := csInf_le hP_bdd hpP
      dsimp [T_min] at hs₁
      linarith [hs₂.1, hs₁.2]
  exact ⟨γ, T_min, hT_min_pos, hper_min, hinj, hC_eq, hγ_cd, hflow, hγ⟩

lemma nonemptyCompacts_dist_lt_imp {D K : TopologicalSpace.NonemptyCompacts Point} {δ : ℝ}
    (hdist : dist D K < δ) :
    ((D : Set Point) ⊆ Metric.thickening δ (K : Set Point)) ∧
    (∀ x ∈ (K : Set Point), ∃ y ∈ (D : Set Point), dist y x < δ) := by
  have hsub : ∀ (A B : TopologicalSpace.NonemptyCompacts Point), dist A B < δ →
      (A : Set Point) ⊆ Metric.thickening δ (B : Set Point) := by
    intro A B hab z hz
    have hlip := (Metric.lipschitz_infDist_set z).dist_le_mul B A
    have hz0 : infDist z (A : Set Point) = 0 := infDist_zero_of_mem hz
    rw [Real.dist_eq, hz0, sub_zero, NNReal.coe_one, one_mul, dist_comm,
      abs_of_nonneg infDist_nonneg] at hlip
    obtain ⟨w, hw, hzw⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty z
    exact Metric.mem_thickening_iff.mpr ⟨w, hw, lt_of_eq_of_lt hzw.symm (lt_of_le_of_lt hlip hab)⟩
  refine ⟨hsub D K hdist, fun x hx => ?_⟩
  have hx_th := hsub K D (by rwa [dist_comm]) hx
  rcases Metric.mem_thickening_iff.mp hx_th with ⟨y, hy, hxy⟩
  exact ⟨y, hy, by rwa [dist_comm]⟩

def root1D {P : Type} (τ₀ δ_τ : ℝ) (h : P × ℝ → ℝ) (p : P) : ℝ :=
  by
    classical
    exact if hex : ∃ τ ∈ Ioo (τ₀ - δ_τ) (τ₀ + δ_τ), h (p, τ) = 0
      then Classical.choose hex else τ₀

lemma clm_real_isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (h1 : L 1 ≠ 0) :
    L.IsInvertible := by
  let c : ℝ := L 1
  have hc : c ≠ 0 := h1
  have hL_eq : ∀ t : ℝ, L t = t * c := by
    intro t
    have ht : t = t • (1 : ℝ) := by simp
    nth_rw 1 [ht]
    rw [L.map_smul, smul_eq_mul]
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := L.map_smul
      invFun := fun y => c⁻¹ * y
      left_inv := fun t => by
        dsimp
        rw [hL_eq t]
        field_simp [hc]
      right_inv := fun y => by
        dsimp
        rw [hL_eq (c⁻¹ * y)]
        field_simp [hc]
      continuous_toFun := L.continuous
      continuous_invFun := continuous_const.mul continuous_id }
  exact ⟨e, by ext; rfl⟩

lemma root1D_exists_unique {P : Type} {τ₀ δ_τ : ℝ} (hδ : 0 < δ_τ)
    {h : P × ℝ → ℝ} {p : P}
    (hcont : ContinuousOn (fun s => h (p, s)) (Icc (τ₀ - δ_τ) (τ₀ + δ_τ)))
    (hneg : h (p, τ₀ - δ_τ) < 0) (hpos : 0 < h (p, τ₀ + δ_τ))
    (hderiv_pos : ∀ s ∈ Ioo (τ₀ - δ_τ) (τ₀ + δ_τ), 0 < deriv (fun r => h (p, r)) s) :
    root1D τ₀ δ_τ h p ∈ Ioo (τ₀ - δ_τ) (τ₀ + δ_τ) ∧
    h (p, root1D τ₀ δ_τ h p) = 0 ∧
    ∀ τ ∈ Icc (τ₀ - δ_τ) (τ₀ + δ_τ), h (p, τ) = 0 → τ = root1D τ₀ δ_τ h p := by
  have hle : τ₀ - δ_τ ≤ τ₀ + δ_τ := by linarith
  have hmono : StrictMonoOn (fun s => h (p, s)) (Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun s hs => ?_
    rw [interior_Icc] at hs
    exact hderiv_pos s hs
  obtain ⟨τ_ex, hτ_Icc, hτ0⟩ :=
    intermediate_value_Icc hle hcont ⟨hneg.le, hpos.le⟩
  have hτ_gt : τ₀ - δ_τ < τ_ex := lt_of_le_of_ne hτ_Icc.1 fun heq => by
    rw [← heq] at hτ0; linarith
  have hτ_lt : τ_ex < τ₀ + δ_τ := lt_of_le_of_ne hτ_Icc.2 fun heq => by
    rw [heq] at hτ0; linarith
  have hex : ∃ τ ∈ Ioo (τ₀ - δ_τ) (τ₀ + δ_τ), h (p, τ) = 0 := ⟨τ_ex, ⟨hτ_gt, hτ_lt⟩, hτ0⟩
  have hr_eq : root1D τ₀ δ_τ h p = Classical.choose hex := by
    dsimp [root1D]
    rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  rw [← hr_eq] at hspec
  refine ⟨hspec.1, hspec.2, fun τ hτ_m hτ_z => ?_⟩
  exact hmono.injOn hτ_m ⟨hspec.1.1.le, hspec.1.2.le⟩ (hτ_z.trans hspec.2.symm)

lemma deriv_snd_eq_fderiv_inr {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {h : P × ℝ → ℝ} {p : P} {τ : ℝ} (hd : DifferentiableAt ℝ h (p, τ)) :
    deriv (fun s => h (p, s)) τ = (fderiv ℝ h (p, τ) ∘L ContinuousLinearMap.inr ℝ P ℝ) 1 := by
  have h1 : HasDerivAt (fun s : ℝ => (p, s)) (0, 1) τ :=
    (hasDerivAt_const τ p).prodMk (hasDerivAt_id τ)
  have h2 : HasDerivAt (fun s => h (p, s)) (fderiv ℝ h (p, τ) (0, 1)) τ :=
    hd.hasFDerivAt.comp_hasDerivAt τ h1
  rw [h2.deriv]
  rfl

lemma contDiffOn_root1D {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {V_p : Set P} (hVp : IsOpen V_p) {τ₀ δ_τ : ℝ} (hδ : 0 < δ_τ)
    {h : P × ℝ → ℝ} {W_box : Set (P × ℝ)} (hW_open : IsOpen W_box)
    (hsub_W : V_p ×ˢ Icc (τ₀ - δ_τ) (τ₀ + δ_τ) ⊆ W_box)
    (hh_cd : ContDiffOn ℝ ∞ h W_box)
    (hneg : ∀ p ∈ V_p, h (p, τ₀ - δ_τ) < 0)
    (hpos : ∀ p ∈ V_p, 0 < h (p, τ₀ + δ_τ))
    (hderiv : ∀ p ∈ V_p, ∀ s ∈ Icc (τ₀ - δ_τ) (τ₀ + δ_τ), 0 < deriv (fun r => h (p, r)) s) :
    ContDiffOn ℝ ∞ (root1D τ₀ δ_τ h) V_p ∧
    ∀ p ∈ V_p,
      fderiv ℝ (root1D τ₀ δ_τ h) p =
        (-(deriv (fun r => h (p, r)) (root1D τ₀ δ_τ h p))⁻¹) •
          (fderiv ℝ h (p, root1D τ₀ δ_τ h p) ∘L ContinuousLinearMap.inl ℝ P ℝ) := by
  have hspec_all : ∀ p ∈ V_p,
      root1D τ₀ δ_τ h p ∈ Ioo (τ₀ - δ_τ) (τ₀ + δ_τ) ∧
      h (p, root1D τ₀ δ_τ h p) = 0 ∧
      ∀ τ ∈ Icc (τ₀ - δ_τ) (τ₀ + δ_τ), h (p, τ) = 0 → τ = root1D τ₀ δ_τ h p := by
    intro p hp
    have hcont_s : ContinuousOn (fun s => h (p, s)) (Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) :=
      hh_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => hsub_W ⟨hp, hs⟩
    exact root1D_exists_unique hδ hcont_s (hneg p hp) (hpos p hp)
      fun s hs => hderiv p hp s ⟨hs.1.le, hs.2.le⟩
  have hcd_on : ContDiffOn ℝ ∞ (root1D τ₀ δ_τ h) V_p := by
    intro p₁ hp₁
    let τ₁ : ℝ := root1D τ₀ δ_τ h p₁
    obtain ⟨hτ₁_ioo, hτ₁_zero, _⟩ := hspec_all p₁ hp₁
    have hu_W : (p₁, τ₁) ∈ W_box := hsub_W ⟨hp₁, hτ₁_ioo.1.le, hτ₁_ioo.2.le⟩
    have hcd_at : ContDiffAt ℝ ∞ h (p₁, τ₁) := hh_cd.contDiffAt (hW_open.mem_nhds hu_W)
    have hdiff_at : DifferentiableAt ℝ h (p₁, τ₁) := hcd_at.differentiableAt (by simp)
    have hd_pos : 0 < deriv (fun r => h (p₁, r)) τ₁ :=
      hderiv p₁ hp₁ τ₁ ⟨hτ₁_ioo.1.le, hτ₁_ioo.2.le⟩
    have hinv : (fderiv ℝ h (p₁, τ₁) ∘L ContinuousLinearMap.inr ℝ P ℝ).IsInvertible := by
      apply clm_real_isInvertible_of_apply_one_ne_zero
      rw [← deriv_snd_eq_fderiv_inr hdiff_at]
      exact hd_pos.ne'
    have h_inf_ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let ψ : P → ℝ := hcd_at.implicitFunction h_inf_ne hinv
    have hψ_cd : ContDiffAt ℝ ∞ ψ p₁ := hcd_at.contDiffAt_implicitFunction h_inf_ne hinv
    have hψ_self : ψ p₁ = τ₁ := hcd_at.implicitFunction_apply_self h_inf_ne hinv
    have hψ_ev : ∀ᶠ p in 𝓝 p₁, h (p, ψ p) = h (p₁, τ₁) :=
      hcd_at.eventually_apply_implicitFunction h_inf_ne hinv
    have hψ_in_ioo : ∀ᶠ p in 𝓝 p₁, ψ p ∈ Ioo (τ₀ - δ_τ) (τ₀ + δ_τ) :=
      hψ_cd.continuousAt.eventually (by rw [hψ_self]; exact Ioo_mem_nhds hτ₁_ioo.1 hτ₁_ioo.2)
    have heq_ev : root1D τ₀ δ_τ h =ᶠ[𝓝 p₁] ψ := by
      filter_upwards [hVp.mem_nhds hp₁, hψ_ev, hψ_in_ioo] with p hp h_eq h_ioo
      rw [hτ₁_zero] at h_eq
      exact ((hspec_all p hp).2.2 (ψ p) ⟨h_ioo.1.le, h_ioo.2.le⟩ h_eq).symm
    exact (hψ_cd.congr_of_eventuallyEq heq_ev).contDiffWithinAt
  refine ⟨hcd_on, fun p hp => ?_⟩
  let ψ := root1D τ₀ δ_τ h
  obtain ⟨hτ_ioo, _, _⟩ := hspec_all p hp
  have hu_W : (p, ψ p) ∈ W_box := hsub_W ⟨hp, hτ_ioo.1.le, hτ_ioo.2.le⟩
  have hdiff_h : DifferentiableAt ℝ h (p, ψ p) :=
    (hh_cd.contDiffAt (hW_open.mem_nhds hu_W)).differentiableAt (by simp)
  have hdiff_ψ : DifferentiableAt ℝ ψ p :=
    (hcd_on.contDiffAt (hVp.mem_nhds hp)).differentiableAt (by simp)
  have hzero_ev : (fun q => h (q, ψ q)) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hVp.mem_nhds hp] with q hq
    exact (hspec_all q hq).2.1
  have hfd_comp : HasFDerivAt (fun q => h (q, ψ q))
      ((fderiv ℝ h (p, ψ p)).comp ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ ψ p))) p :=
    hdiff_h.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk hdiff_ψ.hasFDerivAt)
  have hfd_zero : HasFDerivAt (fun q => h (q, ψ q)) 0 p :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).congr_of_eventuallyEq hzero_ev
  have hclm_zero := hfd_comp.unique hfd_zero
  let c_p : ℝ := deriv (fun r => h (p, r)) (ψ p)
  have hcp_pos : 0 < c_p := hderiv p hp (ψ p) ⟨hτ_ioo.1.le, hτ_ioo.2.le⟩
  have hcp_eq : (fderiv ℝ h (p, ψ p) ∘L ContinuousLinearMap.inr ℝ P ℝ) 1 = c_p :=
    (deriv_snd_eq_fderiv_inr hdiff_h).symm
  ext dp
  have happ : ((fderiv ℝ h (p, ψ p)).comp ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ ψ p))) dp = 0 := by
    rw [hclm_zero]; simp
  have hsplit : (dp, fderiv ℝ ψ p dp) =
      ContinuousLinearMap.inl ℝ P ℝ dp + (fderiv ℝ ψ p dp) • ContinuousLinearMap.inr ℝ P ℝ 1 := by
    ext <;> simp
  change fderiv ℝ ψ p dp = (-(c_p)⁻¹) * (fderiv ℝ h (p, ψ p) (dp, 0))
  have happ2 : fderiv ℝ h (p, ψ p) (dp, 0) + (fderiv ℝ ψ p dp) * c_p = 0 := by
    change fderiv ℝ h (p, ψ p) (dp, fderiv ℝ ψ p dp) = 0 at happ
    rw [hsplit, map_add, map_smul] at happ
    change fderiv ℝ h (p, ψ p) (dp, 0) +
      (fderiv ℝ ψ p dp) • ((fderiv ℝ h (p, ψ p) ∘L ContinuousLinearMap.inr ℝ P ℝ) 1) = 0 at happ
    rwa [hcp_eq, smul_eq_mul] at happ
  have hcp_ne : c_p ≠ 0 := hcp_pos.ne'
  field_simp [hcp_ne]
  linarith

theorem tendstoJet_root1D {m : ℕ} :
    ∀ {ι P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      {l : Filter ι} {K_p V_p : Set P} {τ₀ δ_τ c₀ : ℝ} {W_box : Set (P × ℝ)}
      {H : ι → P × ℝ → ℝ} {H₀ : P × ℝ → ℝ},
      IsCompact K_p → IsOpen V_p → K_p ⊆ V_p →
      0 < δ_τ → 0 < c₀ →
      IsOpen W_box → V_p ×ˢ Icc (τ₀ - δ_τ) (τ₀ + δ_τ) ⊆ W_box →
      (∀ᶠ i in l, ContDiffOn ℝ ∞ (H i) W_box) →
      ContDiffOn ℝ ∞ H₀ W_box →
      (∀ p ∈ V_p, H₀ (p, τ₀ - δ_τ) < 0) →
      (∀ p ∈ V_p, 0 < H₀ (p, τ₀ + δ_τ)) →
      (∀ p ∈ V_p, ∀ s ∈ Icc (τ₀ - δ_τ) (τ₀ + δ_τ), c₀ ≤ deriv (fun r => H₀ (p, r)) s) →
      (∀ K_sub : Set P, IsCompact K_sub → K_sub ⊆ V_p →
        TendstoJet l (m + 1) (K_sub ×ˢ Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) H H₀) →
      TendstoJet l m K_p (fun i => root1D τ₀ δ_τ (H i)) (root1D τ₀ δ_τ H₀) := by
  induction m with
  | zero =>
    intro ι P _ _ _ l K_p V_p τ₀ δ_τ c₀ W_box H H₀ hKp hVp hKp_Vp hδ hc₀
      hW_open hsub_W hH_cd hH₀_cd hneg₀ hpos₀ hderiv₀ hjet_all
    rw [tendstoJet_zero_iff]
    rcases K_p.eq_empty_or_nonempty with rfl | hKp_ne
    · rw [Metric.tendstoUniformlyOn_iff]
      exact fun _ _ => Eventually.of_forall fun _ _ hp => False.elim hp
    · 
      have hcont_neg : ContinuousOn (fun p => H₀ (p, τ₀ - δ_τ)) K_p :=
        hH₀_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun p hp => hsub_W ⟨hKp_Vp hp, le_rfl, by linarith⟩
      have hcont_pos : ContinuousOn (fun p => H₀ (p, τ₀ + δ_τ)) K_p :=
        hH₀_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun p hp => hsub_W ⟨hKp_Vp hp, by linarith, le_rfl⟩
      obtain ⟨p_max, hp_max, hmax_neg⟩ := hKp.exists_isMaxOn hKp_ne hcont_neg
      obtain ⟨p_min, hp_min, hmin_pos⟩ := hKp.exists_isMinOn hKp_ne hcont_pos
      let η_end : ℝ := min (-H₀ (p_max, τ₀ - δ_τ)) (H₀ (p_min, τ₀ + δ_τ)) / 2
      have hη_pos : 0 < η_end := by
        have h1 := hneg₀ p_max (hKp_Vp hp_max)
        have h2 := hpos₀ p_min (hKp_Vp hp_min)
        dsimp [η_end]
        exact half_pos (lt_min (by linarith) h2)
      have hjet_Kp := hjet_all K_p hKp hKp_Vp
      obtain ⟨hH0_unif, hHd_jet⟩ := tendstoJet_succ_iff.mp hjet_Kp
      have hHd_unif := tendstoJet_zero_iff.mp hHd_jet
      
      have hev_good : ∀ᶠ i in l, ∀ p ∈ K_p,
          H i (p, τ₀ - δ_τ) < 0 ∧ 0 < H i (p, τ₀ + δ_τ) ∧
          ∀ s ∈ Icc (τ₀ - δ_τ) (τ₀ + δ_τ), c₀ / 2 ≤ deriv (fun r => H i (p, r)) s := by
        filter_upwards [hH_cd,
          Metric.tendstoUniformlyOn_iff.mp hH0_unif η_end hη_pos,
          Metric.tendstoUniformlyOn_iff.mp hHd_unif (c₀ / 2) (half_pos hc₀)]
          with i hHi_cd hHi_0 hHi_1 p hp
        refine ⟨?_, ?_, fun s hs => ?_⟩
        · have hd := hHi_0 (p, τ₀ - δ_τ) ⟨hp, le_rfl, by linarith⟩
          have hle_m : H₀ (p, τ₀ - δ_τ) ≤ H₀ (p_max, τ₀ - δ_τ) := hmax_neg hp
          have hη_le : η_end ≤ -H₀ (p_max, τ₀ - δ_τ) / 2 := by
            dsimp [η_end]; linarith [min_le_left (-H₀ (p_max, τ₀ - δ_τ)) (H₀ (p_min, τ₀ + δ_τ))]
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).1, hneg₀ p_max (hKp_Vp hp_max)]
        · have hd := hHi_0 (p, τ₀ + δ_τ) ⟨hp, by linarith, le_rfl⟩
          have hge_m : H₀ (p_min, τ₀ + δ_τ) ≤ H₀ (p, τ₀ + δ_τ) := hmin_pos hp
          have hη_le : η_end ≤ H₀ (p_min, τ₀ + δ_τ) / 2 := by
            dsimp [η_end]; linarith [min_le_right (-H₀ (p_max, τ₀ - δ_τ)) (H₀ (p_min, τ₀ + δ_τ))]
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).2, hpos₀ p_min (hKp_Vp hp_min)]
        · have hu_W : (p, s) ∈ W_box := hsub_W ⟨hKp_Vp hp, hs⟩
          have hd_i := deriv_snd_eq_fderiv_inr
            ((hHi_cd.contDiffAt (hW_open.mem_nhds hu_W)).differentiableAt (by simp))
          have hd_0 := deriv_snd_eq_fderiv_inr
            ((hH₀_cd.contDiffAt (hW_open.mem_nhds hu_W)).differentiableAt (by simp))
          have hdiff_d : |deriv (fun r => H₀ (p, r)) s - deriv (fun r => H i (p, r)) s| ≤
              ‖fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)‖ := by
            rw [hd_0, hd_i]
            change ‖((fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)) (0, 1))‖ ≤ _
            have hn01 : ‖((0 : P), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
            calc ‖(fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)) (0, 1)‖
              _ ≤ ‖fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)‖ * ‖((0 : P), (1 : ℝ))‖ :=
                ContinuousLinearMap.le_opNorm _ _
              _ = ‖fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)‖ := by rw [hn01, mul_one]
          have hclm_lt : ‖fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)‖ < c₀ / 2 := by
            simpa [dist_eq_norm] using hHi_1 (p, s) ⟨hp, hs⟩
          have hd0_ge := hderiv₀ p (hKp_Vp hp) s hs
          linarith [(abs_le.mp (le_trans hdiff_d hclm_lt.le)).2]
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hH_cd, hev_good,
        Metric.tendstoUniformlyOn_iff.mp hH0_unif (c₀ * ε / 2) (by positivity)]
        with i hHi_cd hgood hHi_close p hp
      obtain ⟨hneg_i, hpos_i, hd_i_ge⟩ := hgood p hp
      have hcont_i : ContinuousOn (fun s => H i (p, s)) (Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) :=
        hHi_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => hsub_W ⟨hKp_Vp hp, hs⟩
      have hcont_0 : ContinuousOn (fun s => H₀ (p, s)) (Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) :=
        hH₀_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => hsub_W ⟨hKp_Vp hp, hs⟩
      obtain ⟨hri_ioo, hri_zero, _⟩ := root1D_exists_unique hδ hcont_i hneg_i hpos_i
        fun s hs => lt_of_lt_of_le (half_pos hc₀) (hd_i_ge s ⟨hs.1.le, hs.2.le⟩)
      obtain ⟨hr0_ioo, hr0_zero, _⟩ := root1D_exists_unique hδ hcont_0
        (hneg₀ p (hKp_Vp hp)) (hpos₀ p (hKp_Vp hp))
        fun s hs => lt_of_lt_of_le hc₀ (hderiv₀ p (hKp_Vp hp) s ⟨hs.1.le, hs.2.le⟩)
      let t_i := root1D τ₀ δ_τ (H i) p
      let t_0 := root1D τ₀ δ_τ H₀ p
      
      have hmvt_lb : c₀ * |t_0 - t_i| ≤ |H₀ (p, t_0) - H₀ (p, t_i)| := by
        let g : ℝ → ℝ := fun s => c₀ * s - H₀ (p, s)
        have hgd : ∀ s ∈ Icc (τ₀ - δ_τ) (τ₀ + δ_τ),
            HasDerivAt g (c₀ - deriv (fun r => H₀ (p, r)) s) s := by
          intro s hs
          have hu_W : (p, s) ∈ W_box := hsub_W ⟨hKp_Vp hp, hs⟩
          have hdH : DifferentiableAt ℝ (fun r => H₀ (p, r)) s :=
            ((hH₀_cd.contDiffAt (hW_open.mem_nhds hu_W)).differentiableAt (by simp)).comp s
              ((differentiableAt_const p).prodMk differentiableAt_id)
          exact (((hasDerivAt_id s).const_mul c₀).congr_deriv (mul_one c₀)).sub hdH.hasDerivAt
        have hanti : AntitoneOn g (Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
            (fun s hs => (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              rw [(hgd s ⟨hs.1.le, hs.2.le⟩).deriv]
              linarith [hderiv₀ p (hKp_Vp hp) s ⟨hs.1.le, hs.2.le⟩])
        have hti_m : t_i ∈ Icc (τ₀ - δ_τ) (τ₀ + δ_τ) := ⟨hri_ioo.1.le, hri_ioo.2.le⟩
        have ht0_m : t_0 ∈ Icc (τ₀ - δ_τ) (τ₀ + δ_τ) := ⟨hr0_ioo.1.le, hr0_ioo.2.le⟩
        rcases le_total t_i t_0 with hle_t | hge_t
        · have hle_g := hanti hti_m ht0_m hle_t
          dsimp [g] at hle_g
          have hc_nonneg : 0 ≤ c₀ * (t_0 - t_i) := mul_nonneg hc₀.le (sub_nonneg.mpr hle_t)
          rw [abs_of_nonneg (sub_nonneg.mpr hle_t), abs_of_nonneg (by linarith)]
          linarith
        · have hle_g := hanti ht0_m hti_m hge_t
          dsimp [g] at hle_g
          have hc_nonpos : c₀ * (t_0 - t_i) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hc₀.le (sub_nonpos.mpr hge_t)
          rw [abs_of_nonpos (sub_nonpos.mpr hge_t), abs_of_nonpos (by linarith)]
          linarith
      have hdiff_H : |H₀ (p, t_0) - H₀ (p, t_i)| < c₀ * ε / 2 := by
        change |H₀ (p, root1D τ₀ δ_τ H₀ p) - H₀ (p, t_i)| < _
        rw [hr0_zero, zero_sub, abs_neg]
        have h1 := hHi_close (p, t_i) ⟨hp, hri_ioo.1.le, hri_ioo.2.le⟩
        rw [Real.dist_eq] at h1
        have hri0 : H i (p, t_i) = 0 := hri_zero
        rwa [hri0, sub_zero] at h1
      rw [Real.dist_eq]
      change |t_0 - t_i| < ε
      have hlt_mul : c₀ * |t_0 - t_i| < c₀ * (ε / 2) := by linarith
      have hlt_half : |t_0 - t_i| < ε / 2 := lt_of_mul_lt_mul_left hlt_mul hc₀.le
      linarith
  | succ m ih =>
    intro ι P _ _ _ l K_p V_p τ₀ δ_τ c₀ W_box H H₀ hKp hVp hKp_Vp hδ hc₀
      hW_open hsub_W hH_cd hH₀_cd hneg₀ hpos₀ hderiv₀ hjet_all
    rcases K_p.eq_empty_or_nonempty with rfl | hKp_ne
    · intro j _
      rw [Metric.tendstoUniformlyOn_iff]
      exact fun _ _ => Eventually.of_forall fun _ _ hp => False.elim hp
    · 
      obtain ⟨r_th, hr_th_pos, hK₁_sub⟩ := hKp.exists_cthickening_subset_open hVp hKp_Vp
      let U₁ : Set P := Metric.thickening r_th K_p
      let K₁ : Set P := Metric.cthickening r_th K_p
      have hU₁_open : IsOpen U₁ := Metric.isOpen_thickening
      have hK₁_comp : IsCompact K₁ := hKp.cthickening
      have hKp_U₁ : K_p ⊆ U₁ := Metric.self_subset_thickening hr_th_pos K_p
      have hU₁_K₁ : U₁ ⊆ K₁ := Metric.thickening_subset_cthickening r_th K_p
      have hU₁_Vp : U₁ ⊆ V_p := hU₁_K₁.trans hK₁_sub
      have hK₁_ne : K₁.Nonempty := hKp_ne.mono (hKp_U₁.trans hU₁_K₁)
      
      have hroot_m_K₁ : TendstoJet l m K₁ (fun i => root1D τ₀ δ_τ (H i)) (root1D τ₀ δ_τ H₀) :=
        ih hK₁_comp hVp hK₁_sub hδ hc₀ hW_open hsub_W hH_cd hH₀_cd hneg₀ hpos₀ hderiv₀
          fun K_s hKs hKs_V => tendstoJet_mono_order (Nat.le_succ _) (hjet_all K_s hKs hKs_V)
      rw [tendstoJet_succ_iff]
      refine ⟨tendstoJet_zero_iff.mp (tendstoJet_mono_order (Nat.zero_le m)
        (tendstoJet_mono_set (hKp_U₁.trans hU₁_K₁) hroot_m_K₁)), ?_⟩
      
      have hcont_neg : ContinuousOn (fun p => H₀ (p, τ₀ - δ_τ)) K₁ :=
        hH₀_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun p hp => hsub_W ⟨hK₁_sub hp, le_rfl, by linarith⟩
      have hcont_pos : ContinuousOn (fun p => H₀ (p, τ₀ + δ_τ)) K₁ :=
        hH₀_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun p hp => hsub_W ⟨hK₁_sub hp, by linarith, le_rfl⟩
      obtain ⟨p_max, hp_max, hmax_neg⟩ := hK₁_comp.exists_isMaxOn hK₁_ne hcont_neg
      obtain ⟨p_min, hp_min, hmin_pos⟩ := hK₁_comp.exists_isMinOn hK₁_ne hcont_pos
      let η_end : ℝ := min (-H₀ (p_max, τ₀ - δ_τ)) (H₀ (p_min, τ₀ + δ_τ)) / 2
      have hη_pos : 0 < η_end :=
        half_pos (lt_min (by linarith [hneg₀ p_max (hK₁_sub hp_max)]) (hpos₀ p_min (hK₁_sub hp_min)))
      have hjet_K₁ := hjet_all K₁ hK₁_comp hK₁_sub
      obtain ⟨hH0_K₁, hHd_K₁⟩ := tendstoJet_succ_iff.mp hjet_K₁
      have hHd0_K₁ := tendstoJet_zero_iff.mp (tendstoJet_mono_order (Nat.zero_le (m + 1)) hHd_K₁)
      have hev_U₁ : ∀ᶠ i in l,
          ContDiffOn ℝ ∞ (root1D τ₀ δ_τ (H i)) U₁ ∧
          ∀ p ∈ U₁, fderiv ℝ (root1D τ₀ δ_τ (H i)) p =
            (-(deriv (fun r => H i (p, r)) (root1D τ₀ δ_τ (H i) p))⁻¹) •
              (fderiv ℝ (H i) (p, root1D τ₀ δ_τ (H i) p) ∘L ContinuousLinearMap.inl ℝ P ℝ) := by
        filter_upwards [hH_cd,
          Metric.tendstoUniformlyOn_iff.mp hH0_K₁ η_end hη_pos,
          Metric.tendstoUniformlyOn_iff.mp hHd0_K₁ (c₀ / 2) (half_pos hc₀)]
          with i hHi_cd hHi_0 hHi_1
        refine contDiffOn_root1D hU₁_open hδ hW_open
          (fun q hq => hsub_W ⟨hU₁_Vp hq.1, hq.2⟩) hHi_cd (fun p hp => ?_) (fun p hp => ?_)
          (fun p hp s hs => ?_)
        · have hpK₁ := hU₁_K₁ hp
          have hd := hHi_0 (p, τ₀ - δ_τ) ⟨hpK₁, le_rfl, by linarith⟩
          have hle_m : H₀ (p, τ₀ - δ_τ) ≤ H₀ (p_max, τ₀ - δ_τ) := hmax_neg hpK₁
          have hη_le : η_end ≤ -H₀ (p_max, τ₀ - δ_τ) / 2 := by
            dsimp [η_end]; linarith [min_le_left (-H₀ (p_max, τ₀ - δ_τ)) (H₀ (p_min, τ₀ + δ_τ))]
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).1, hneg₀ p_max (hK₁_sub hp_max)]
        · have hpK₁ := hU₁_K₁ hp
          have hd := hHi_0 (p, τ₀ + δ_τ) ⟨hpK₁, by linarith, le_rfl⟩
          have hge_m : H₀ (p_min, τ₀ + δ_τ) ≤ H₀ (p, τ₀ + δ_τ) := hmin_pos hpK₁
          have hη_le : η_end ≤ H₀ (p_min, τ₀ + δ_τ) / 2 := by
            dsimp [η_end]; linarith [min_le_right (-H₀ (p_max, τ₀ - δ_τ)) (H₀ (p_min, τ₀ + δ_τ))]
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).2, hpos₀ p_min (hK₁_sub hp_min)]
        · have hpK₁ := hU₁_K₁ hp
          have hu_W : (p, s) ∈ W_box := hsub_W ⟨hU₁_Vp hp, hs⟩
          have hd_i := deriv_snd_eq_fderiv_inr
            ((hHi_cd.contDiffAt (hW_open.mem_nhds hu_W)).differentiableAt (by simp))
          have hd_0 := deriv_snd_eq_fderiv_inr
            ((hH₀_cd.contDiffAt (hW_open.mem_nhds hu_W)).differentiableAt (by simp))
          have hdiff_d : |deriv (fun r => H₀ (p, r)) s - deriv (fun r => H i (p, r)) s| ≤
              ‖fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)‖ := by
            rw [hd_0, hd_i]
            change ‖((fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)) (0, 1))‖ ≤ _
            have hn01 : ‖((0 : P), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
            calc ‖(fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)) (0, 1)‖
              _ ≤ ‖fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)‖ * ‖((0 : P), (1 : ℝ))‖ :=
                ContinuousLinearMap.le_opNorm _ _
              _ = ‖fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)‖ := by rw [hn01, mul_one]
          have hclm_lt : ‖fderiv ℝ H₀ (p, s) - fderiv ℝ (H i) (p, s)‖ < c₀ / 2 := by
            simpa [dist_eq_norm] using hHi_1 (p, s) ⟨hpK₁, hs⟩
          have hd0_ge := hderiv₀ p (hU₁_Vp hp) s hs
          linarith [(abs_le.mp (le_trans hdiff_d hclm_lt.le)).2, half_pos hc₀]
      have hroot₀_U₁ := contDiffOn_root1D hU₁_open hδ hW_open
        (fun q hq => hsub_W ⟨hU₁_Vp hq.1, hq.2⟩) hH₀_cd
        (fun p hp => hneg₀ p (hU₁_Vp hp)) (fun p hp => hpos₀ p (hU₁_Vp hp))
        (fun p hp s hs => lt_of_lt_of_le hc₀ (hderiv₀ p (hU₁_Vp hp) s hs))
      
      have hle_m_top : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
      have hgraph_jet : TendstoJet l m U₁
          (fun i p => (p, root1D τ₀ δ_τ (H i) p))
          (fun p => (p, root1D τ₀ δ_τ H₀ p)) :=
        tendstoJet_prodMk hU₁_open Subset.rfl
          (Eventually.of_forall fun _ => contDiff_id.contDiffOn)
          (by filter_upwards [hev_U₁] with i hi; exact hi.1.of_le hle_m_top)
          contDiff_id.contDiffOn
          (hroot₀_U₁.1.of_le hle_m_top)
          (tendstoJet_const l m U₁ id) (tendstoJet_mono_set hU₁_K₁ hroot_m_K₁)
      
      
      have hKp_int_K₁ : K_p ⊆ interior K₁ :=
        hKp_U₁.trans (interior_maximal hU₁_K₁ hU₁_open)
      have hgraph_int : (fun p => (p, root1D τ₀ δ_τ H₀ p)) '' K_p ⊆
          interior (K₁ ×ˢ Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) := by
        rw [interior_prod_eq, interior_Icc]
        rintro _ ⟨p, hp, rfl⟩
        have hcont_0 : ContinuousOn (fun s => H₀ (p, s)) (Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) :=
          hH₀_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs => hsub_W ⟨hKp_Vp hp, hs⟩
        have hr0_ioo := (root1D_exists_unique hδ hcont_0 (hneg₀ p (hKp_Vp hp))
          (hpos₀ p (hKp_Vp hp)) fun s hs =>
            lt_of_lt_of_le hc₀ (hderiv₀ p (hKp_Vp hp) s ⟨hs.1.le, hs.2.le⟩)).1
        exact ⟨hKp_int_K₁ hp, hr0_ioo⟩
      
      have hle_m1_top : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ :=
        mod_cast (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤)
      have hfderiv_H_cd : ∀ g : P × ℝ → ℝ, ContDiffOn ℝ ∞ g W_box →
          ContDiffOn ℝ m (fderiv ℝ g) W_box :=
        fun g hg => (hg.of_le hle_m1_top).fderiv_of_isOpen hW_open (by norm_cast)
      have hfd_comp_jet : TendstoJet l m K_p
          (fun i p => fderiv ℝ (H i) (p, root1D τ₀ δ_τ (H i) p))
          (fun p => fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p)) :=
        tendstoJet_comp_proper hKp hU₁_open hKp_U₁
          (hK₁_comp.prod isCompact_Icc) hW_open
          (fun q hq => hsub_W ⟨hK₁_sub hq.1, hq.2⟩)
          (by filter_upwards [hev_U₁] with i hi
              exact contDiff_id.contDiffOn.prodMk (hi.1.of_le hle_m_top))
          (contDiff_id.contDiffOn.prodMk (hroot₀_U₁.1.of_le hle_m_top))
          (by filter_upwards [hH_cd] with i hi; exact hfderiv_H_cd (H i) hi)
          (hfderiv_H_cd H₀ hH₀_cd)
          hgraph_int hgraph_jet
          (tendstoJet_mono_order (Nat.le_succ m) hHd_K₁)
      
      have hmap_open : IsOpen (U₁ ∩ (fun p => (p, root1D τ₀ δ_τ H₀ p)) ⁻¹' W_box) :=
        (continuousOn_id.prodMk hroot₀_U₁.1.continuousOn).isOpen_inter_preimage hU₁_open hW_open
      obtain ⟨r₂, hr₂_pos, hcth₂⟩ := hKp.exists_cthickening_subset_open hmap_open
        fun p hp => ⟨hKp_U₁ hp, hsub_W (by
          have := hgraph_int (mem_image_of_mem _ hp)
          have hsub_int := interior_subset this
          exact ⟨hK₁_sub hsub_int.1, hsub_int.2⟩)⟩
      let U₂ : Set P := Metric.thickening r₂ K_p
      let K₂ : Set P := Metric.cthickening r₂ K_p
      have hU₂_open : IsOpen U₂ := Metric.isOpen_thickening
      have hKp_U₂ : K_p ⊆ U₂ := Metric.self_subset_thickening hr₂_pos K_p
      have hU₂_K₂ : U₂ ⊆ K₂ := Metric.thickening_subset_cthickening r₂ K_p
      have hK₂_U₁ : K₂ ⊆ U₁ := fun p hp => (hcth₂ hp).1
      have hU₂_U₁ : U₂ ⊆ U₁ := hU₂_K₂.trans hK₂_U₁
      
      have hmaps_U₁_0 : MapsTo (fun p => (p, root1D τ₀ δ_τ H₀ p)) U₁ W_box := by
        intro p hp
        have hcont_0 : ContinuousOn (fun s => H₀ (p, s)) (Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) :=
          hH₀_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs => hsub_W ⟨hU₁_Vp hp, hs⟩
        have hr0_ioo := (root1D_exists_unique hδ hcont_0 (hneg₀ p (hU₁_Vp hp))
          (hpos₀ p (hU₁_Vp hp)) fun s hs =>
            lt_of_lt_of_le hc₀ (hderiv₀ p (hU₁_Vp hp) s ⟨hs.1.le, hs.2.le⟩)).1
        exact hsub_W ⟨hU₁_Vp hp, hr0_ioo.1.le, hr0_ioo.2.le⟩
      have hmaps_U₂_ev : ∀ᶠ i in l, MapsTo (fun p => (p, root1D τ₀ δ_τ (H i) p)) U₂ W_box := by
        
        have hr0_unif := tendstoJet_zero_iff.mp (tendstoJet_mono_order (Nat.zero_le m)
          (tendstoJet_mono_set (hK₂_U₁.trans hU₁_K₁) hroot_m_K₁))
        
        have hK₂_comp : IsCompact K₂ := hKp.cthickening
        have himg_K₂ : (fun p => (p, root1D τ₀ δ_τ H₀ p)) '' K₂ ⊆ W_box := by
          rintro _ ⟨p, hp, rfl⟩; exact (hcth₂ hp).2
        obtain ⟨δ_w, hδ_w_pos, hth_W⟩ := (hK₂_comp.image_of_continuousOn
          (continuousOn_id.prodMk (hroot₀_U₁.1.continuousOn.mono hK₂_U₁))).exists_thickening_subset_open
          hW_open himg_K₂
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hr0_unif δ_w hδ_w_pos] with i hi p hp
        have hpK₂ : p ∈ K₂ := hU₂_K₂ hp
        refine hth_W (Metric.mem_thickening_iff.mpr ⟨(p, root1D τ₀ δ_τ H₀ p),
          mem_image_of_mem _ hpK₂, ?_⟩)
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
        exact hi p hpK₂
      have hfd_comp_cd_ev : ∀ᶠ i in l,
          ContDiffOn ℝ m (fun p => fderiv ℝ (H i) (p, root1D τ₀ δ_τ (H i) p)) U₂ := by
        filter_upwards [hH_cd, hev_U₁, hmaps_U₂_ev] with i hHi_cd hi hmaps
        exact (hfderiv_H_cd (H i) hHi_cd).comp
          (contDiff_id.contDiffOn.prodMk ((hi.1.mono hU₂_U₁).of_le hle_m_top)) hmaps
      have hfd_comp_cd_0 : ContDiffOn ℝ m (fun p => fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p)) U₂ :=
        (hfderiv_H_cd H₀ hH₀_cd).comp
          (contDiff_id.contDiffOn.prodMk ((hroot₀_U₁.1.mono hU₂_U₁).of_le hle_m_top))
          (hmaps_U₁_0.mono_left hU₂_U₁)
      
      let eval01 : (P × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : P), (1 : ℝ))
      let compInl : (P × ℝ →L[ℝ] ℝ) →L[ℝ] (P →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ P (P × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ P ℝ)
      
      have hKp2_int : (fun p => (p, root1D τ₀ δ_τ H₀ p)) '' K₂ ⊆
          interior (K₁ ×ˢ Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) := by
        rw [interior_prod_eq, interior_Icc]
        rintro _ ⟨p, hp, rfl⟩
        have hpU₁ : p ∈ U₁ := hK₂_U₁ hp
        have hcont_0 : ContinuousOn (fun s => H₀ (p, s)) (Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) :=
          hH₀_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs => hsub_W ⟨hU₁_Vp hpU₁, hs⟩
        have hr0_ioo := (root1D_exists_unique hδ hcont_0 (hneg₀ p (hU₁_Vp hpU₁))
          (hpos₀ p (hU₁_Vp hpU₁)) fun s hs =>
            lt_of_lt_of_le hc₀ (hderiv₀ p (hU₁_Vp hpU₁) s ⟨hs.1.le, hs.2.le⟩)).1
        exact ⟨interior_maximal hU₁_K₁ hU₁_open hpU₁, hr0_ioo⟩
      have hfd_comp_jet_K₂ : TendstoJet l m K₂
          (fun i p => fderiv ℝ (H i) (p, root1D τ₀ δ_τ (H i) p))
          (fun p => fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p)) :=
        tendstoJet_comp_proper hKp.cthickening hU₁_open hK₂_U₁
          (hK₁_comp.prod isCompact_Icc) hW_open
          (fun q hq => hsub_W ⟨hK₁_sub hq.1, hq.2⟩)
          (by filter_upwards [hev_U₁] with i hi
              exact contDiff_id.contDiffOn.prodMk (hi.1.of_le hle_m_top))
          (contDiff_id.contDiffOn.prodMk (hroot₀_U₁.1.of_le hle_m_top))
          (by filter_upwards [hH_cd] with i hi; exact hfderiv_H_cd (H i) hi)
          (hfderiv_H_cd H₀ hH₀_cd)
          hKp2_int hgraph_jet
          (tendstoJet_mono_order (Nat.le_succ m) hHd_K₁)
      
      obtain ⟨r₃, hr₃_pos, hK₃_U₂⟩ := hKp.exists_cthickening_subset_open hU₂_open hKp_U₂
      let U₃ : Set P := Metric.thickening r₃ K_p
      have hU₃_open : IsOpen U₃ := Metric.isOpen_thickening
      have hKp_U₃ : K_p ⊆ U₃ := Metric.self_subset_thickening hr₃_pos K_p
      have hU₃_U₂ : U₃ ⊆ U₂ := (Metric.thickening_subset_cthickening r₃ K_p).trans hK₃_U₂
      have hdτ_jet_U₃ : TendstoJet l m U₃
          (fun i p => eval01 (fderiv ℝ (H i) (p, root1D τ₀ δ_τ (H i) p)))
          (fun p => eval01 (fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p))) :=
        tendstoJet_mono_set (Metric.thickening_subset_cthickening r₃ K_p)
          (tendstoJet_clm_postcomp hU₂_open hK₃_U₂ eval01 hfd_comp_cd_ev hfd_comp_cd_0
            (tendstoJet_mono_set (hK₃_U₂.trans hU₂_K₂) hfd_comp_jet_K₂))
      
      have hdτ0_cd_U₂ : ContDiffOn ℝ m (fun p => eval01 (fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p))) U₂ :=
        (eval01.contDiff (n := m)).comp_contDiffOn hfd_comp_cd_0
      obtain ⟨M_up, hM_up⟩ := hKp.exists_bound_of_continuousOn
        (hdτ0_cd_U₂.continuousOn.mono hKp_U₂)
      let R_up : ℝ := max M_up c₀ + 1
      let K_inv : Set ℝ := Icc (c₀ / 2) R_up
      let U_inv_dom : Set ℝ := Ioo (c₀ / 4) (R_up + 1)
      have hneginv_cd : ContDiffOn ℝ m (fun t : ℝ => -t⁻¹) U_inv_dom :=
        ((contDiffOn_id.inv fun t ht => (lt_trans (by positivity) ht.1).ne').neg).of_le hle_m_top
      have hmap_inv : (fun p => eval01 (fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p))) '' K_p ⊆
          interior K_inv := by
        rw [interior_Icc]
        rintro _ ⟨p, hp, rfl⟩
        have hpU₁ : p ∈ U₁ := hKp_U₁ hp
        have hu_W : (p, root1D τ₀ δ_τ H₀ p) ∈ W_box := hmaps_U₁_0 hpU₁
        have hdiff_0 : DifferentiableAt ℝ H₀ (p, root1D τ₀ δ_τ H₀ p) :=
          (hH₀_cd.contDiffAt (hW_open.mem_nhds hu_W)).differentiableAt (by simp)
        have heq_d : eval01 (fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p)) =
            deriv (fun r => H₀ (p, r)) (root1D τ₀ δ_τ H₀ p) :=
          (deriv_snd_eq_fderiv_inr hdiff_0).symm
        have hcont_0 : ContinuousOn (fun s => H₀ (p, s)) (Icc (τ₀ - δ_τ) (τ₀ + δ_τ)) :=
          hH₀_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs => hsub_W ⟨hKp_Vp hp, hs⟩
        have hr0_ioo := (root1D_exists_unique hδ hcont_0 (hneg₀ p (hKp_Vp hp))
          (hpos₀ p (hKp_Vp hp)) fun s hs =>
            lt_of_lt_of_le hc₀ (hderiv₀ p (hKp_Vp hp) s ⟨hs.1.le, hs.2.le⟩)).1
        have hge_c0 := hderiv₀ p (hKp_Vp hp) _ ⟨hr0_ioo.1.le, hr0_ioo.2.le⟩
        have hle_M := hM_up p hp
        rw [Real.norm_eq_abs] at hle_M
        refine ⟨by dsimp; rw [heq_d]; linarith, ?_⟩
        have := (abs_le.mp hle_M).2
        dsimp [R_up]
        linarith [le_max_left M_up c₀]
      have hneginv_jet : TendstoJet l m K_p
          (fun i p => -(eval01 (fderiv ℝ (H i) (p, root1D τ₀ δ_τ (H i) p)))⁻¹)
          (fun p => -(eval01 (fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p)))⁻¹) :=
        tendstoJet_comp_proper
          (f := fun i p => eval01 (fderiv ℝ (H i) (p, root1D τ₀ δ_τ (H i) p)))
          (f₀ := fun p => eval01 (fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p)))
          (g := fun _ t => -t⁻¹)
          (g₀ := fun t => -t⁻¹)
          hKp hU₃_open hKp_U₃
          (isCompact_Icc (a := c₀ / 2) (b := R_up))
          (isOpen_Ioo (a := c₀ / 4) (b := R_up + 1))
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (by filter_upwards [hfd_comp_cd_ev] with i hi
              exact ((eval01.contDiff (n := m)).comp_contDiffOn hi).mono hU₃_U₂)
          (hdτ0_cd_U₂.mono hU₃_U₂)
          (Eventually.of_forall fun _ => hneginv_cd)
          hneginv_cd
          hmap_inv hdτ_jet_U₃ (tendstoJet_const l m K_inv _)
      have hdp_jet : TendstoJet l m K_p
          (fun i p => compInl (fderiv ℝ (H i) (p, root1D τ₀ δ_τ (H i) p)))
          (fun p => compInl (fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p))) :=
        tendstoJet_clm_postcomp hU₂_open hKp_U₂ compInl hfd_comp_cd_ev hfd_comp_cd_0 hfd_comp_jet
      
      have hdτ_pos_open : IsOpen (U₃ ∩ (fun p => eval01 (fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p))) ⁻¹' Ioo (c₀ / 4) (R_up + 1)) :=
        (hdτ0_cd_U₂.continuousOn.mono hU₃_U₂).isOpen_inter_preimage hU₃_open isOpen_Ioo
      obtain ⟨r₄, hr₄_pos, hcth₄⟩ := hKp.exists_cthickening_subset_open hdτ_pos_open
        fun p hp => ⟨hKp_U₃ hp, by
          have hm := interior_subset (hmap_inv (mem_image_of_mem _ hp))
          exact ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
      let U₄ : Set P := Metric.thickening r₄ K_p
      have hU₄_open : IsOpen U₄ := Metric.isOpen_thickening
      have hKp_U₄ : K_p ⊆ U₄ := Metric.self_subset_thickening hr₄_pos K_p
      have hU₄_U₃ : U₄ ⊆ U₃ := (Metric.thickening_subset_cthickening r₄ K_p).trans fun p hp => (hcth₄ hp).1
      have hU₄_U₂ : U₄ ⊆ U₂ := hU₄_U₃.trans hU₃_U₂
      have hU₄_U₁ : U₄ ⊆ U₁ := hU₄_U₂.trans hU₂_U₁
      have hdτ_unif_U₃ := tendstoJet_zero_iff.mp (tendstoJet_mono_order (Nat.zero_le m) hdτ_jet_U₃)
      have hneginv_cd_U₄_clean : ∀ᶠ i in l,
          ContDiffOn ℝ m (fun p => -(eval01 (fderiv ℝ (H i) (p, root1D τ₀ δ_τ (H i) p)))⁻¹) U₄ := by
        filter_upwards [hfd_comp_cd_ev,
          Metric.tendstoUniformlyOn_iff.mp hdτ_unif_U₃ (c₀ / 8) (by positivity)] with i hi hcl
        refine ((((eval01.contDiff (n := m)).comp_contDiffOn hi).mono hU₄_U₂).inv fun p hp => ?_).neg
        have hp_c := Metric.thickening_subset_cthickening r₄ K_p hp
        have h0_gt : c₀ / 4 < eval01 (fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p)) := (hcth₄ hp_c).2.1
        have hd_lt := hcl p (hU₄_U₃ hp)
        rw [Real.dist_eq] at hd_lt
        have hpos_i : 0 < eval01 (fderiv ℝ (H i) (p, root1D τ₀ δ_τ (H i) p)) := by
          linarith [(abs_lt.mp hd_lt).2]
        exact hpos_i.ne'
      have hneginv_cd_U₄_0 :
          ContDiffOn ℝ m (fun p => -(eval01 (fderiv ℝ H₀ (p, root1D τ₀ δ_τ H₀ p)))⁻¹) U₄ := by
        refine ((hdτ0_cd_U₂.mono hU₄_U₂).inv fun p hp => ?_).neg
        have hp_c := Metric.thickening_subset_cthickening r₄ K_p hp
        exact (lt_trans (by positivity) (hcth₄ hp_c).2.1).ne'
      have hsmul_jet := tendstoJet_bilin (isBoundedBilinearMap_smul (𝕜 := ℝ) (E := P →L[ℝ] ℝ))
        hKp hU₄_open hKp_U₄
        hneginv_cd_U₄_clean
        (by filter_upwards [hfd_comp_cd_ev] with i hi
            exact ((compInl.contDiff (n := m)).comp_contDiffOn hi).mono hU₄_U₂)
        hneginv_cd_U₄_0
        (((compInl.contDiff (n := m)).comp_contDiffOn hfd_comp_cd_0).mono hU₄_U₂)
        hneginv_jet hdp_jet
      refine tendstoJet_congr_eventually hU₄_open hKp_U₄ ?_ ?_ hsmul_jet
      · filter_upwards [hH_cd, hev_U₁, hmaps_U₂_ev] with i hHi_cd hi hmaps p hp
        have hpU₁ : p ∈ U₁ := hU₄_U₁ hp
        have hu_W : (p, root1D τ₀ δ_τ (H i) p) ∈ W_box := hmaps (hU₄_U₂ hp)
        have hdiff_i : DifferentiableAt ℝ (H i) (p, root1D τ₀ δ_τ (H i) p) :=
          (hHi_cd.contDiffAt (hW_open.mem_nhds hu_W)).differentiableAt (by simp)
        have hd_eq := deriv_snd_eq_fderiv_inr hdiff_i
        rw [hi.2 p hpU₁, hd_eq]
        rfl
      · intro p hp
        have hpU₁ : p ∈ U₁ := hU₄_U₁ hp
        have hu_W : (p, root1D τ₀ δ_τ H₀ p) ∈ W_box := hmaps_U₁_0 hpU₁
        have hdiff_0 : DifferentiableAt ℝ H₀ (p, root1D τ₀ δ_τ H₀ p) :=
          (hH₀_cd.contDiffAt (hW_open.mem_nhds hu_W)).differentiableAt (by simp)
        have hd_eq := deriv_snd_eq_fderiv_inr hdiff_0
        rw [hroot₀_U₁.2 p hpU₁, hd_eq]
        rfl

abbrev KickSpace (n : ℕ) := (Parameters n × ℝ) × ℝ

def coeffOf {n : ℕ} (α : KickSpace n) (k : ℕ) : ℝ :=
  match k with
  | 0 => α.1.2
  | 1 => α.2
  | j + 2 => if h : j < n then α.1.1 ⟨j, h⟩ else 0

def packCoeff {n : ℕ} (c : ℕ → ℝ) : KickSpace n :=
  ((WithLp.toLp 2 (fun i : Fin n => c (i.1 + 2)), c 0), c 1)

lemma packCoeff_coeffOf {n : ℕ} (α : KickSpace n) :
    packCoeff (n := n) (coeffOf α) = α := by
  rcases α with ⟨⟨p, a₀⟩, a₁⟩
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  ext i
  change coeffOf ((p, a₀), a₁) (i.1 + 2) = p i
  simp [coeffOf, i.isLt]

lemma contDiff_coeffOf (n k : ℕ) : ContDiff ℝ ∞ (fun α : KickSpace n => coeffOf α k) := by
  rcases k with _ | _ | j
  · exact contDiff_snd.comp contDiff_fst
  · exact contDiff_snd
  · by_cases hj : j < n
    · have hproj : ContDiff ℝ ∞ (fun p : Parameters n => p ⟨j, hj⟩) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨j, hj⟩ : Fin n)).contDiff
      have heq : (fun α : KickSpace n => coeffOf α (j + 2)) =
          fun α : KickSpace n => α.1.1 ⟨j, hj⟩ := by
        funext α
        simp [coeffOf, hj]
      rw [heq]
      exact hproj.comp (contDiff_fst.comp contDiff_fst)
    · simpa [coeffOf, hj] using contDiff_const

lemma contDiffOn_packCoeff {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {c : E → ℕ → ℝ}
    (hc : ∀ k ≤ n + 1, ContDiffOn ℝ ∞ (fun x => c x k) W) :
    ContDiffOn ℝ ∞ (fun x => packCoeff (n := n) (c x)) W := by
  let equivLP : (Fin n → ℝ) ≃L[ℝ] Parameters n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hpi : ContDiffOn ℝ ∞ (fun x (i : Fin n) => c x (i.1 + 2)) W :=
    contDiffOn_pi.mpr fun i => hc (i.1 + 2) (by omega)
  have hp1 : ContDiffOn ℝ ∞ (fun x => equivLP (fun i : Fin n => c x (i.1 + 2))) W :=
    equivLP.contDiff.comp_contDiffOn hpi
  exact (hp1.prodMk (hc 0 (by omega))).prodMk (hc 1 (by omega))

def kickPoly {n : ℕ} (α : KickSpace n) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 2), coeffOf α k * w ^ k

lemma contDiff_kickPoly (n : ℕ) : ContDiff ℝ ∞ (fun p : KickSpace n × ℝ => kickPoly p.1 p.2) := by
  dsimp [kickPoly]
  exact ContDiff.sum fun k _ =>
    ((contDiff_coeffOf n k).comp contDiff_fst).mul (contDiff_snd.pow k)

lemma kickPoly_zero {n : ℕ} (w : ℝ) : kickPoly (0 : KickSpace n) w = 0 := by
  have hc0 : ∀ k, coeffOf (0 : KickSpace n) k = 0 := by
    intro k
    rcases k with _ | _ | j
    · rfl
    · rfl
    · by_cases hj : j < n <;> simp [coeffOf, hj]
  simp [kickPoly, hc0]

lemma iteratedDeriv_monomial {m : ℕ} :
    ∀ (j : ℕ) (w : ℝ),
      iteratedDeriv m (fun x : ℝ => x ^ j) w =
        if m ≤ j then (Nat.descFactorial j m : ℝ) * w ^ (j - m) else 0 := by
  induction m with
  | zero =>
    intro j w
    simp
  | succ m ih =>
    intro j w
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun x : ℝ => x ^ j) =
        fun y => if m ≤ j then (Nat.descFactorial j m : ℝ) * y ^ (j - m) else 0 :=
      funext (ih j)
    rw [hfun]
    by_cases hmj : m ≤ j
    · rw [show (fun y : ℝ => if m ≤ j then (Nat.descFactorial j m : ℝ) * y ^ (j - m) else 0) =
          fun y : ℝ => (Nat.descFactorial j m : ℝ) * y ^ (j - m) by simp [hmj]]
      by_cases hsucc : m + 1 ≤ j
      · rw [if_pos hsucc]
        have hpos_sub : 1 ≤ j - m := by omega
        have hd : HasDerivAt (fun y : ℝ => (Nat.descFactorial j m : ℝ) * y ^ (j - m))
            ((Nat.descFactorial j m : ℝ) * (((j - m : ℕ) : ℝ) * w ^ (j - m - 1))) w :=
          (hasDerivAt_pow (j - m) w).const_mul _
        rw [hd.deriv]
        have hsub_eq : j - m - 1 = j - (m + 1) := by omega
        have hdesc : Nat.descFactorial j (m + 1) = (j - m) * Nat.descFactorial j m :=
          Nat.descFactorial_succ j m
        rw [hsub_eq, hdesc]
        push_cast
        ring
      · rw [if_neg hsucc]
        have heq_mj : j - m = 0 := by omega
        rw [heq_mj]
        simp
    · rw [if_neg (by omega), show (fun y : ℝ => if m ≤ j then (Nat.descFactorial j m : ℝ) * y ^ (j - m) else 0) =
          fun _ : ℝ => (0 : ℝ) by simp [hmj]]
      simp

lemma iteratedDeriv_sum_pow_zero {N : ℕ} (b : ℕ → ℝ) {k : ℕ} (hk : k < N) :
    iteratedDeriv k (fun w : ℝ => ∑ j ∈ Finset.range N, b j * w ^ j) 0 =
      (k.factorial : ℝ) * b k := by
  have hlin : ∀ (s : Finset ℕ) (x : ℝ),
      iteratedDeriv k (fun w : ℝ => ∑ j ∈ s, b j * w ^ j) x =
        ∑ j ∈ s, b j * iteratedDeriv k (fun w : ℝ => w ^ j) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro x
      simp
    | insert j₀ s hj₀ ih =>
      intro x
      have hadd := iteratedDeriv_add (x := x) (n := k)
        (f := fun w : ℝ => b j₀ * w ^ j₀)
        (g := fun w : ℝ => ∑ j ∈ s, b j * w ^ j)
        (((contDiff_const (c := b j₀)).mul (contDiff_id.pow j₀)).contDiffAt (n := k))
        ((ContDiff.sum fun j _ => (contDiff_const (c := b j)).mul (contDiff_id.pow j)).contDiffAt (n := k))
      have hfun_eq : (fun w : ℝ => ∑ j ∈ insert j₀ s, b j * w ^ j) =
          (fun w : ℝ => b j₀ * w ^ j₀) + (fun w : ℝ => ∑ j ∈ s, b j * w ^ j) := by
        funext w
        simp [Finset.sum_insert hj₀]
      rw [hfun_eq, hadd, Finset.sum_insert hj₀, ← ih x]
      congr 1
      have hcmul := iteratedDeriv_const_mul (x := x) (n := k) (b j₀)
        ((contDiff_id.pow j₀).contDiffAt (n := k))
      exact hcmul
  rw [hlin (Finset.range N) 0, Finset.sum_eq_single k]
  · rw [iteratedDeriv_monomial k 0, if_pos le_rfl, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self]
    ring
  · intro j hj hjk
    rw [iteratedDeriv_monomial j 0]
    by_cases hkj : k ≤ j
    · have hpos : j - k ≠ 0 := by omega
      rw [if_pos hkj, zero_pow hpos, mul_zero, mul_zero]
    · rw [if_neg hkj, mul_zero]
  · intro hk_not
    exact False.elim (hk_not (Finset.mem_range.mpr hk))

lemma eq_zero_of_iteratedDeriv_eq_zero {M : ℕ} :
    ∀ {R : ℝ → ℝ} {u : ℝ},
      ContDiff ℝ ∞ R →
      (∀ w, iteratedDeriv M R w = 0) →
      (∀ m < M, iteratedDeriv m R u = 0) →
      ∀ w, R w = 0 := by
  induction M with
  | zero =>
    intro R _ _ hzero _ w
    simpa using hzero w
  | succ M ih =>
    intro R u hR htop hlow w
    have hdR_cd : ContDiff ℝ ∞ (deriv R) :=
      contDiff_infty.mpr fun k =>
        contDiffOn_univ.mp (((contDiff_infty.mp hR (k + 1)).contDiffOn).deriv_of_isOpen isOpen_univ
          (by norm_cast))
    have hd_top : ∀ x, iteratedDeriv M (deriv R) x = 0 := by
      intro x
      rw [← iteratedDeriv_succ']
      exact htop x
    have hd_low : ∀ m < M, iteratedDeriv m (deriv R) u = 0 := by
      intro m hm
      rw [← iteratedDeriv_succ']
      exact hlow (m + 1) (Nat.succ_lt_succ hm)
    have hd_zero : ∀ x, deriv R x = 0 := ih hdR_cd hd_top hd_low
    have hconst := is_const_of_deriv_eq_zero (hR.differentiable (by simp)) hd_zero w u
    have hRu : R u = 0 := by simpa using hlow 0 (Nat.zero_lt_succ M)
    exact hconst.trans hRu

lemma kickPoly_coeff_eq_of_iteratedDeriv {n : ℕ} (α : KickSpace n) (u : ℝ) :
    let d : ℕ → ℝ := fun m => iteratedDeriv m (kickPoly α) u
    ∀ k ≤ n + 1,
      coeffOf α k =
        ∑ m ∈ Finset.Ico k (n + 2),
          (d m / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) * (-u) ^ (m - k) := by
  intro d
  let Q : ℝ → ℝ := fun z => ∑ m ∈ Finset.range (n + 2), (d m / (m.factorial : ℝ)) * z ^ m
  let R : ℝ → ℝ := fun w => kickPoly α w - Q (w - u)
  have hP_cd : ContDiff ℝ ∞ (kickPoly α) :=
    (contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_id)
  have hQ_cd : ContDiff ℝ ∞ Q :=
    ContDiff.sum fun m _ => contDiff_const.mul (contDiff_id.pow m)
  have hR_cd : ContDiff ℝ ∞ R :=
    hP_cd.sub (hQ_cd.comp (contDiff_id.sub contDiff_const))
  
  have hdeg_vanish : ∀ (b : ℕ → ℝ) (x : ℝ),
      iteratedDeriv (n + 2) (fun w : ℝ => ∑ j ∈ Finset.range (n + 2), b j * w ^ j) x = 0 := by
    intro b x
    have hlin : ∀ (s : Finset ℕ),
        (∀ j ∈ s, j < n + 2) →
        iteratedDeriv (n + 2) (fun w : ℝ => ∑ j ∈ s, b j * w ^ j) x = 0 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert j₀ s hj₀ ih =>
        intro hlt
        have hadd := iteratedDeriv_add (x := x) (n := n + 2)
          (f := fun w : ℝ => b j₀ * w ^ j₀)
          (g := fun w : ℝ => ∑ j ∈ s, b j * w ^ j)
          (((contDiff_const (c := b j₀)).mul (contDiff_id.pow j₀)).contDiffAt (n := n + 2))
          ((ContDiff.sum fun j _ => (contDiff_const (c := b j)).mul (contDiff_id.pow j)).contDiffAt (n := n + 2))
        have hfun_eq : (fun w : ℝ => ∑ j ∈ insert j₀ s, b j * w ^ j) =
            (fun w : ℝ => b j₀ * w ^ j₀) + (fun w : ℝ => ∑ j ∈ s, b j * w ^ j) := by
          funext w; simp [Finset.sum_insert hj₀]
        rw [hfun_eq, hadd, ih (fun j hj => hlt j (Finset.mem_insert_of_mem hj)), add_zero]
        rw [iteratedDeriv_const_mul (f := fun w : ℝ => w ^ j₀) (b j₀)
            ((contDiff_id.pow j₀).contDiffAt (n := n + 2)),
          iteratedDeriv_monomial j₀ x, if_neg (not_le_of_gt (hlt j₀ (Finset.mem_insert_self j₀ s))),
          mul_zero]
    exact hlin (Finset.range (n + 2)) (fun _ hj => Finset.mem_range.mp hj)
  have hshift_gen : ∀ (m : ℕ) {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ w : ℝ,
      iteratedDeriv m (fun x => g (x - u)) w = iteratedDeriv m g (w - u) := by
    intro m
    induction m with
    | zero => intro g _ w; simp
    | succ m ihm =>
      intro g hg w
      have hdg_cd : ContDiff ℝ ∞ (deriv g) :=
        contDiff_infty.mpr fun k =>
          contDiffOn_univ.mp (((contDiff_infty.mp hg (k + 1)).contDiffOn).deriv_of_isOpen isOpen_univ
            (by norm_cast))
      have hderiv_eq : (deriv fun x => g (x - u)) = fun x => deriv g (x - u) := by
        funext x
        have hd1 : HasDerivAt g (deriv g (x - u)) (x - u) :=
          (hg.differentiable (by simp) (x - u)).hasDerivAt
        have hd2 : HasDerivAt (fun y : ℝ => y - u) 1 x :=
          ((hasDerivAt_id x).sub_const u)
        exact ((hd1.comp x hd2).congr_deriv (mul_one _)).deriv
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv_eq]
      exact ihm hdg_cd w
  have hshift_deriv : ∀ (m : ℕ) (w : ℝ),
      iteratedDeriv m (fun x => Q (x - u)) w = iteratedDeriv m Q (w - u) :=
    fun m w => hshift_gen m hQ_cd w
  have hR_top : ∀ w, iteratedDeriv (n + 2) R w = 0 := by
    intro w
    have hsub := iteratedDeriv_sub (x := w) (n := n + 2)
      (f := kickPoly α) (g := fun x => Q (x - u))
      ((contDiff_infty.mp hP_cd (n + 2)).contDiffAt)
      ((contDiff_infty.mp (hQ_cd.comp (contDiff_id.sub (contDiff_const (c := u)))) (n + 2)).contDiffAt)
    change iteratedDeriv (n + 2) (kickPoly α - fun x => Q (x - u)) w = 0
    rw [hsub, hshift_deriv (n + 2) w]
    unfold kickPoly
    dsimp [Q]
    rw [hdeg_vanish (coeffOf α) w,
      hdeg_vanish (fun m => d m / (m.factorial : ℝ)) (w - u), sub_zero]
  have hR_low : ∀ m < n + 2, iteratedDeriv m R u = 0 := by
    intro m hm
    have hsub := iteratedDeriv_sub (x := u) (n := m)
      (f := kickPoly α) (g := fun x => Q (x - u))
      ((contDiff_infty.mp hP_cd m).contDiffAt)
      ((contDiff_infty.mp (hQ_cd.comp (contDiff_id.sub (contDiff_const (c := u)))) m).contDiffAt)
    change iteratedDeriv m (kickPoly α - fun x => Q (x - u)) u = 0
    rw [hsub, hshift_deriv m u, sub_self]
    have hQ0 := iteratedDeriv_sum_pow_zero (fun j => d j / (j.factorial : ℝ)) hm
    change d m - iteratedDeriv m (fun z => ∑ j ∈ Finset.range (n + 2), (d j / ↑j.factorial) * z ^ j) 0 = 0
    rw [hQ0]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hfac_ne]
    ring
  have hR_eq0 := eq_zero_of_iteratedDeriv_eq_zero hR_cd hR_top hR_low
  
  let c_sol : ℕ → ℝ := fun k =>
    ∑ m ∈ Finset.Ico k (n + 2),
      (d m / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) * (-u) ^ (m - k)
  have hQ_expand : ∀ w : ℝ, Q (w - u) = ∑ k ∈ Finset.range (n + 2), c_sol k * w ^ k := by
    intro w
    dsimp [Q, c_sol]
    have hterm : ∀ m ∈ Finset.range (n + 2),
        (d m / (m.factorial : ℝ)) * (w - u) ^ m =
          ∑ k ∈ Finset.range (n + 2),
            (if k ≤ m then (d m / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) *
              (-u) ^ (m - k) * w ^ k else 0) := by
      intro m hm
      have hbw : (w - u) ^ m = ∑ k ∈ Finset.range (m + 1),
          w ^ k * (-u) ^ (m - k) * (m.choose k : ℝ) := by
        rw [sub_eq_add_neg, add_pow]
      rw [hbw, Finset.mul_sum]
      have hsub_r : Finset.range (m + 1) ⊆ Finset.range (n + 2) :=
        Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
      rw [← Finset.sum_subset hsub_r (fun k _ hk_not => by
        have hgt : m < k := by
          have := mt Finset.mem_range.mpr hk_not
          omega
        simp [not_le_of_gt hgt])]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [if_pos hkm]
      have hch : (m.choose k : ℝ) / (m.factorial : ℝ) =
          1 / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hkm
        have hcast : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
            (m.factorial : ℝ) := by exact_mod_cast hnat
        have hmk_ne : ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k)))
        have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        rw [div_eq_div_iff hm_ne hmk_ne, one_mul, ← mul_assoc]
        exact hcast
      calc (d m / (m.factorial : ℝ)) * (w ^ k * (-u) ^ (m - k) * (m.choose k : ℝ))
        _ = d m * ((m.choose k : ℝ) / (m.factorial : ℝ)) * (-u) ^ (m - k) * w ^ k := by ring
        _ = (d m / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) * (-u) ^ (m - k) * w ^ k := by
          rw [hch]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hite_mul : ∀ m ∈ Finset.range (n + 2),
        (if k ≤ m then (d m / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) *
          (-u) ^ (m - k) * w ^ k else 0) =
        (if k ≤ m then (d m / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) *
          (-u) ^ (m - k) else 0) * w ^ k := by
      intro m _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hite_mul, ← Finset.sum_mul, ← Finset.sum_filter]
    have hfilter : (Finset.range (n + 2)).filter (fun m => k ≤ m) = Finset.Ico k (n + 2) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      tauto
    rw [hfilter]
  have hpoly_eq : (fun w => kickPoly α w) = fun w => ∑ k ∈ Finset.range (n + 2), c_sol k * w ^ k := by
    funext w
    have h0 : kickPoly α w - Q (w - u) = 0 := hR_eq0 w
    rw [sub_eq_zero.mp h0, hQ_expand w]
  intro k hk
  have hk_lt : k < n + 2 := by omega
  have h1 := iteratedDeriv_sum_pow_zero (coeffOf α) hk_lt
  have h2 := iteratedDeriv_sum_pow_zero c_sol hk_lt
  change iteratedDeriv k (kickPoly α) 0 = (k.factorial : ℝ) * coeffOf α k at h1
  have hfun_P : kickPoly α = fun w => ∑ k ∈ Finset.range (n + 2), c_sol k * w ^ k := hpoly_eq
  rw [hfun_P] at h1
  have hfac_eq : (k.factorial : ℝ) * coeffOf α k = (k.factorial : ℝ) * c_sol k :=
    h1.symm.trans h2
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hfac_eq

def kickRamp (τ_kick t : ℝ) : ℝ :=
  Real.smoothTransition ((t - τ_kick / 4) / (τ_kick / 2))

lemma contDiff_kickRamp (τ_kick : ℝ) : ContDiff ℝ ∞ (kickRamp τ_kick) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma kickRamp_bounds (τ_kick t : ℝ) :
    0 ≤ kickRamp τ_kick t ∧ kickRamp τ_kick t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma kickRamp_zero_of_le {τ_kick t : ℝ} (hτ : 0 < τ_kick) (ht : t ≤ τ_kick / 4) :
    kickRamp τ_kick t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

lemma kickRamp_one_of_ge {τ_kick t : ℝ} (hτ : 0 < τ_kick) (ht : 3 * τ_kick / 4 ≤ t) :
    kickRamp τ_kick t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma deriv_kickRamp_zero_outside {τ_kick t : ℝ} (hτ : 0 < τ_kick)
    (ht : t < τ_kick / 4 ∨ 3 * τ_kick / 4 < t) :
    deriv (kickRamp τ_kick) t = 0 := by
  rcases ht with hlt | hgt
  · have hev : kickRamp τ_kick =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact kickRamp_zero_of_le hτ (le_of_lt hs)
    rw [hev.deriv_eq]
    simp
  · have hev : kickRamp τ_kick =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact kickRamp_one_of_ge hτ (le_of_lt hs)
    rw [hev.deriv_eq]
    simp

def kickInvEq {n : ℕ} (τ_kick : ℝ) (α : KickSpace n) (q : ( ℝ × ℝ ) × ℝ) : ℝ :=
  q.2 + kickRamp τ_kick q.1.2 * kickPoly α q.2 - q.1.1

def kickInv {n : ℕ} (τ_kick : ℝ) (α : KickSpace n) (wt : ℝ × ℝ) : ℝ :=
  root1D 0 2 (kickInvEq τ_kick α) wt

lemma exists_kickInv_ball {n : ℕ} {τ_kick : ℝ} (_hτ : 0 < τ_kick) :
    ∃ δ_α > 0,
      (∀ α ∈ ball (0 : KickSpace n) δ_α,
        ContDiffOn ℝ ∞ (kickInv τ_kick α) (Ioo (-3 / 2 : ℝ) (3 / 2) ×ˢ univ) ∧
        (∀ w ∈ Ioo (-3 / 2 : ℝ) (3 / 2), ∀ t : ℝ,
          kickInv τ_kick α (w, t) + kickRamp τ_kick t * kickPoly α (kickInv τ_kick α (w, t)) = w) ∧
        (∀ u ∈ Ioo (-2 : ℝ) 2, ∀ t : ℝ,
          u + kickRamp τ_kick t * kickPoly α u ∈ Ioo (-3 / 2 : ℝ) (3 / 2) →
          kickInv τ_kick α (u + kickRamp τ_kick t * kickPoly α u, t) = u)) ∧
      (∀ (m : ℕ) (K_wt : Set (ℝ × ℝ)),
        IsCompact K_wt → K_wt ⊆ Ioo (-3 / 2 : ℝ) (3 / 2) ×ˢ univ →
        TendstoJet (𝓝 (0 : KickSpace n)) m K_wt (fun α => kickInv τ_kick α) Prod.fst) := by
  have hpoly_jet_clean : ∀ (m : ℕ) (K_u : Set ℝ), IsCompact K_u →
      TendstoJet (𝓝 (0 : KickSpace n)) m K_u (fun α u => kickPoly α u) (fun _ => 0) := by
    intro m K_u hKu
    have hsum : ∀ s : Finset ℕ,
        TendstoJet (𝓝 (0 : KickSpace n)) m K_u
          (fun α u => ∑ k ∈ s, coeffOf α k * u ^ k)
          (fun u => ∑ _k ∈ s, (0 : ℝ) * u ^ _k) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simpa using tendstoJet_const (𝓝 (0 : KickSpace n)) m K_u (fun _ : ℝ => (0 : ℝ))
      | insert k₀ s hk₀ ih =>
        have hle_m_top : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
        have hcoeff_0 : TendstoJet (𝓝 (0 : KickSpace n)) m K_u
            (fun α (_ : ℝ) => coeffOf α k₀) (fun _ => (0 : ℝ)) := by
          intro j hj
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          rcases j with _ | j
          · have hcont : ContinuousAt (fun α : KickSpace n => coeffOf α k₀) 0 :=
              (contDiff_coeffOf n k₀).continuous.continuousAt
            have hz0 : coeffOf (0 : KickSpace n) k₀ = 0 := by
              rcases k₀ with _ | _ | j₀
              · rfl
              · rfl
              · by_cases hj₀ : j₀ < n <;> simp [coeffOf, hj₀]
            filter_upwards [(hcont.tendsto.eventually (Metric.ball_mem_nhds _ hε))] with α hα u _
            rw [hz0] at hα
            have hsub : iteratedFDeriv ℝ 0 (fun _ : ℝ => (0 : ℝ)) u -
                iteratedFDeriv ℝ 0 (fun _ : ℝ => coeffOf α k₀) u =
                (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm (0 - coeffOf α k₀) := by
              ext; simp [iteratedFDeriv_zero_eq_comp]
            rw [dist_eq_norm, hsub, LinearIsometryEquiv.norm_map]
            simpa [Real.dist_eq] using hα
          · refine Eventually.of_forall fun α u _ => ?_
            have hc1 : iteratedFDeriv ℝ (j + 1) (fun _ : ℝ => (0 : ℝ)) u = 0 :=
              iteratedFDeriv_zero_map (j + 1) u
            have hc2 : iteratedFDeriv ℝ (j + 1) (fun _ : ℝ => coeffOf α k₀) u = 0 := by
              rw [iteratedFDeriv_succ_eq_comp_right]
              simp
            simp [hc1, hc2, hε]
        have hterm := tendstoJet_bilin isBoundedBilinearMap_mul hKu isOpen_univ (subset_univ _)
          (Eventually.of_forall fun α => (contDiff_const (c := coeffOf α k₀)).contDiffOn)
          (Eventually.of_forall fun _ => ((contDiff_id.pow k₀).of_le hle_m_top).contDiffOn)
          (contDiff_const (c := (0 : ℝ))).contDiffOn
          (((contDiff_id.pow k₀).of_le hle_m_top).contDiffOn)
          hcoeff_0 (tendstoJet_const _ m K_u (fun u : ℝ => u ^ k₀))
        have hadd := tendstoJet_add isOpen_univ (subset_univ K_u)
          (f := fun α u => coeffOf α k₀ * u ^ k₀)
          (g := fun α u => ∑ k ∈ s, coeffOf α k * u ^ k)
          (f₀ := fun u => (0 : ℝ) * u ^ k₀)
          (g₀ := fun u => ∑ k ∈ s, (0 : ℝ) * u ^ k)
          (Eventually.of_forall fun α =>
            (((contDiff_const (c := coeffOf α k₀)).mul (contDiff_id.pow k₀)).of_le hle_m_top).contDiffOn)
          (Eventually.of_forall fun α =>
            ((ContDiff.sum fun k _ => (contDiff_const (c := coeffOf α k)).mul (contDiff_id.pow k)).of_le hle_m_top).contDiffOn)
          ((((contDiff_const (c := (0 : ℝ))).mul (contDiff_id.pow k₀)).of_le hle_m_top).contDiffOn)
          (((ContDiff.sum fun k _ => (contDiff_const (c := (0 : ℝ))).mul (contDiff_id.pow k)).of_le hle_m_top).contDiffOn)
          hterm ih
        refine tendstoJet_congr_eventually isOpen_univ (subset_univ K_u)
          (Eventually.of_forall fun _ _ _ => (Finset.sum_insert hk₀).symm)
          (fun _ _ => (Finset.sum_insert hk₀).symm) hadd
    simpa [kickPoly] using hsum (Finset.range (n + 2))
  
  obtain ⟨hP0, hPd⟩ := tendstoJet_succ_iff.mp (hpoly_jet_clean 1 (Icc (-2) 2) isCompact_Icc)
  have hPd0 := tendstoJet_zero_iff.mp hPd
  obtain ⟨δ_α, hδ_α_pos, hα_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((Metric.tendstoUniformlyOn_iff.mp hP0 (1 / 4) (by norm_num)).and
     (Metric.tendstoUniformlyOn_iff.mp hPd0 (1 / 2) (by norm_num)))
  have hα_bounds : ∀ α ∈ ball (0 : KickSpace n) δ_α, ∀ u ∈ Icc (-2 : ℝ) 2,
      |kickPoly α u| < 1 / 4 ∧ |deriv (kickPoly α) u| < 1 / 2 := by
    intro α hα u hu
    obtain ⟨hb0, hb1⟩ := hα_ball α hα
    have h0 := hb0 u hu
    have h1 := hb1 u hu
    rw [Real.dist_eq, zero_sub, abs_neg] at h0
    have hd_norm : |deriv (kickPoly α) u| ≤ ‖fderiv ℝ (fun _ : ℝ => (0 : ℝ)) u - fderiv ℝ (kickPoly α) u‖ := by
      have hf0 : fderiv ℝ (fun _ : ℝ => (0 : ℝ)) u = 0 := by simp
      rw [hf0, zero_sub, norm_neg]
      have hd_at : HasDerivAt (kickPoly α) (deriv (kickPoly α) u) u :=
        (((contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp) u).hasDerivAt
      have hfd1 : (fderiv ℝ (kickPoly α) u) 1 = deriv (kickPoly α) u := by
        rw [hd_at.hasFDerivAt.fderiv]
        simp
      rw [← hfd1, ← Real.norm_eq_abs]
      simpa using ContinuousLinearMap.le_opNorm (fderiv ℝ (kickPoly α) u) (1 : ℝ)
    rw [dist_eq_norm] at h1
    exact ⟨h0, lt_of_le_of_lt hd_norm h1⟩
  let V_wt : Set (ℝ × ℝ) := Ioo (-3 / 2 : ℝ) (3 / 2) ×ˢ univ
  have hV_wt_open : IsOpen V_wt := isOpen_Ioo.prod isOpen_univ
  have heq_cd : ∀ α : KickSpace n, ContDiffOn ℝ ∞ (kickInvEq τ_kick α) univ := by
    intro α
    change ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      q.2 + kickRamp τ_kick q.1.2 * kickPoly α q.2 - q.1.1) univ
    exact ((contDiff_snd.add
      (((contDiff_kickRamp τ_kick).comp (contDiff_snd.comp contDiff_fst)).mul
        (((contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_snd))))).sub
      (contDiff_fst.comp contDiff_fst)).contDiffOn
  have hsign_and_deriv : ∀ α ∈ ball (0 : KickSpace n) δ_α, ∀ wt ∈ V_wt,
      kickInvEq τ_kick α (wt, -2) < 0 ∧
      0 < kickInvEq τ_kick α (wt, 2) ∧
      ∀ s ∈ Icc (-2 : ℝ) 2, 1 / 2 ≤ deriv (fun r => kickInvEq τ_kick α (wt, r)) s := by
    intro α hα ⟨w, t⟩ ⟨hw, _⟩
    have hθ := kickRamp_bounds τ_kick t
    have hb_neg2 := hα_bounds α hα (-2) ⟨le_rfl, by norm_num⟩
    have hb_pos2 := hα_bounds α hα 2 ⟨by norm_num, le_rfl⟩
    refine ⟨?_, ?_, fun s hs => ?_⟩
    · dsimp [kickInvEq]
      have hmul : |kickRamp τ_kick t * kickPoly α (-2)| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_nonneg hθ.1]
        exact le_trans (mul_le_mul hθ.2 hb_neg2.1.le (abs_nonneg _) zero_le_one) (by norm_num)
      linarith [(abs_le.mp hmul).2, hw.1]
    · dsimp [kickInvEq]
      have hmul : |kickRamp τ_kick t * kickPoly α 2| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_nonneg hθ.1]
        exact le_trans (mul_le_mul hθ.2 hb_pos2.1.le (abs_nonneg _) zero_le_one) (by norm_num)
      linarith [(abs_le.mp hmul).1, hw.2]
    · have hdP : HasDerivAt (kickPoly α) (deriv (kickPoly α) s) s :=
        (((contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp) s).hasDerivAt
      have hd_eq : HasDerivAt (fun r => kickInvEq τ_kick α ((w, t), r))
          (1 + kickRamp τ_kick t * deriv (kickPoly α) s) s := by
        dsimp [kickInvEq]
        exact ((hasDerivAt_id s).add (hdP.const_mul (kickRamp τ_kick t))).sub_const w
      rw [hd_eq.deriv]
      have hbs := hα_bounds α hα s hs
      have hmul : |kickRamp τ_kick t * deriv (kickPoly α) s| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hθ.1]
        exact le_trans (mul_le_mul hθ.2 hbs.2.le (abs_nonneg _) zero_le_one) (by norm_num)
      linarith [(abs_le.mp hmul).1]
  refine ⟨δ_α, hδ_α_pos, ⟨fun α hα => ?_, fun m K_wt hK_wt hK_sub => ?_⟩⟩
  · have hcd_inv := (contDiffOn_root1D hV_wt_open (τ₀ := 0) (δ_τ := 2) (by norm_num) isOpen_univ
      (subset_univ _) (heq_cd α)
      (fun wt hwt => by simpa using (hsign_and_deriv α hα wt hwt).1)
      (fun wt hwt => by simpa using (hsign_and_deriv α hα wt hwt).2.1)
      (fun wt hwt s hs => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        ((hsign_and_deriv α hα wt hwt).2.2 s (by simpa using hs)))).1
    refine ⟨hcd_inv, fun w hw t => ?_, fun u hu t hw_in => ?_⟩
    · have hcont_s : ContinuousOn (fun s => kickInvEq τ_kick α ((w, t), s)) (Icc (0 - 2) (0 + 2)) :=
        (heq_cd α).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (mapsTo_univ _ _)
      have hsp := root1D_exists_unique (τ₀ := 0) (δ_τ := 2) (by norm_num) hcont_s
        (by simpa using (hsign_and_deriv α hα (w, t) ⟨hw, trivial⟩).1)
        (by simpa using (hsign_and_deriv α hα (w, t) ⟨hw, trivial⟩).2.1)
        (fun s hs => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
          ((hsign_and_deriv α hα (w, t) ⟨hw, trivial⟩).2.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      have hz := hsp.2.1
      dsimp [kickInvEq] at hz
      change kickInv τ_kick α (w, t) + kickRamp τ_kick t * kickPoly α (kickInv τ_kick α (w, t)) - w = 0 at hz
      linarith
    · let w := u + kickRamp τ_kick t * kickPoly α u
      have hcont_s : ContinuousOn (fun s => kickInvEq τ_kick α ((w, t), s)) (Icc (0 - 2) (0 + 2)) :=
        (heq_cd α).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (mapsTo_univ _ _)
      have hsp := root1D_exists_unique (τ₀ := 0) (δ_τ := 2) (by norm_num) hcont_s
        (by simpa using (hsign_and_deriv α hα (w, t) ⟨hw_in, trivial⟩).1)
        (by simpa using (hsign_and_deriv α hα (w, t) ⟨hw_in, trivial⟩).2.1)
        (fun s hs => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
          ((hsign_and_deriv α hα (w, t) ⟨hw_in, trivial⟩).2.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      exact (hsp.2.2 u ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by dsimp [kickInvEq, w]; ring)).symm
  · 
    have h0_eq_fst : EqOn (root1D 0 2 (kickInvEq τ_kick (0 : KickSpace n))) Prod.fst V_wt := by
      intro ⟨w, t⟩ ⟨hw, _⟩
      have hcont_s : ContinuousOn (fun s => kickInvEq τ_kick (0 : KickSpace n) ((w, t), s)) (Icc (0 - 2) (0 + 2)) :=
        (heq_cd 0).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (mapsTo_univ _ _)
      have hsp := root1D_exists_unique (τ₀ := 0) (δ_τ := 2) (by norm_num) hcont_s
        (by simpa using (hsign_and_deriv 0 (mem_ball_self hδ_α_pos) (w, t) ⟨hw, trivial⟩).1)
        (by simpa using (hsign_and_deriv 0 (mem_ball_self hδ_α_pos) (w, t) ⟨hw, trivial⟩).2.1)
        (fun s hs => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
          ((hsign_and_deriv 0 (mem_ball_self hδ_α_pos) (w, t) ⟨hw, trivial⟩).2.2 s
            ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      exact (hsp.2.2 w ⟨by linarith [hw.1], by linarith [hw.2]⟩
        (by simp [kickInvEq, kickPoly_zero])).symm
    have hroot_jet : TendstoJet (𝓝 (0 : KickSpace n)) m K_wt
        (fun α => root1D 0 2 (kickInvEq τ_kick α))
        (root1D 0 2 (kickInvEq τ_kick (0 : KickSpace n))) := by
      refine tendstoJet_root1D hK_wt hV_wt_open hK_sub (by norm_num) (c₀ := 1 / 2) (by norm_num)
        isOpen_univ (subset_univ _)
        (Eventually.of_forall heq_cd) (heq_cd 0)
        (fun wt hwt => by simpa using (hsign_and_deriv 0 (mem_ball_self hδ_α_pos) wt hwt).1)
        (fun wt hwt => by simpa using (hsign_and_deriv 0 (mem_ball_self hδ_α_pos) wt hwt).2.1)
        (fun wt hwt s hs => (hsign_and_deriv 0 (mem_ball_self hδ_α_pos) wt hwt).2.2 s
          (by simpa using hs))
        fun K_sub hKs _ => ?_
      
      let K_box := K_sub ×ˢ Icc ((0 : ℝ) - 2) (0 + 2)
      have hK_box_comp : IsCompact K_box := hKs.prod isCompact_Icc
      have hle_m1 : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤)
      have hpoly_box : TendstoJet (𝓝 (0 : KickSpace n)) (m + 1) K_box
          (fun α (q : (ℝ × ℝ) × ℝ) => kickPoly α q.2) (fun _ => 0) :=
        tendstoJet_comp hK_box_comp isOpen_univ (subset_univ _)
          (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) isOpen_univ (subset_univ _)
          (Eventually.of_forall fun _ => contDiff_snd.contDiffOn)
          contDiff_snd.contDiffOn
          (Eventually.of_forall fun α =>
            (((contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_id)).of_le hle_m1).contDiffOn)
          (contDiff_const (c := (0 : ℝ))).contDiffOn
          (Eventually.of_forall fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
          (by
            rw [interior_Icc]
            rintro _ ⟨q, hq, rfl⟩
            exact ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
          (tendstoJet_const _ (m + 1) K_box Prod.snd)
          (hpoly_jet_clean (m + 1) (Icc (-3 : ℝ) 3) isCompact_Icc)
      have hramp_cd : ContDiffOn ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × ℝ => kickRamp τ_kick q.1.2) univ :=
        (((contDiff_kickRamp τ_kick).comp (contDiff_snd.comp contDiff_fst)).of_le hle_m1).contDiffOn
      have hmul_jet := tendstoJet_bilin isBoundedBilinearMap_mul hK_box_comp isOpen_univ (subset_univ _)
        (Eventually.of_forall fun _ => hramp_cd)
        (Eventually.of_forall fun α =>
          ((((contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_snd)).of_le hle_m1).contDiffOn))
        hramp_cd (contDiff_const (c := (0 : ℝ))).contDiffOn
        (tendstoJet_const _ (m + 1) K_box _) hpoly_box
      have hbase_cd : ContDiffOn ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × ℝ => q.2 - q.1.1) univ :=
        (contDiff_snd.sub (contDiff_fst.comp contDiff_fst)).contDiffOn
      have hsum_jet := tendstoJet_add isOpen_univ (subset_univ K_box)
        (f := fun _ (q : (ℝ × ℝ) × ℝ) => q.2 - q.1.1)
        (g := fun α (q : (ℝ × ℝ) × ℝ) => kickRamp τ_kick q.1.2 * kickPoly α q.2)
        (f₀ := fun q : (ℝ × ℝ) × ℝ => q.2 - q.1.1)
        (g₀ := fun q : (ℝ × ℝ) × ℝ => kickRamp τ_kick q.1.2 * (0 : ℝ))
        (Eventually.of_forall fun _ => hbase_cd)
        (Eventually.of_forall fun α => hramp_cd.mul
          ((((contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_snd)).of_le hle_m1).contDiffOn))
        hbase_cd (hramp_cd.mul (contDiff_const (c := (0 : ℝ))).contDiffOn)
        (tendstoJet_const _ (m + 1) K_box _) hmul_jet
      refine tendstoJet_congr_eventually isOpen_univ (subset_univ K_box) ?_ ?_ hsum_jet
      · exact Eventually.of_forall fun α q _ => by dsimp [kickInvEq]; ring
      · exact fun q _ => by dsimp [kickInvEq]; simp [kickPoly_zero]
    exact tendstoJet_congr_eventually hV_wt_open hK_sub
      (Eventually.of_forall fun _ _ _ => rfl) h0_eq_fst hroot_jet

def smoothArcsin : ℝ → ℝ :=
  root1D 0 1 (fun q : ℝ × ℝ => Real.sin q.2 - q.1)

lemma sin_one_gt_half : (1 : ℝ) / 2 < Real.sin 1 := by
  let g : ℝ → ℝ := fun s => Real.sin s - s / 2
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn
  have hg_mono : StrictMonoOn g (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg_cont fun s hs => ?_
    rw [interior_Icc] at hs
    have hd : HasDerivAt g (Real.cos s - 1 / 2) s := by
      have h1 := Real.hasDerivAt_sin s
      have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) s := by
        simpa using (hasDerivAt_id s).div_const (2 : ℝ)
      exact h1.sub h2
    rw [hd.deriv]
    have hsq : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := s)
    linarith
  have hlt := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  dsimp [g] at hlt
  rw [Real.sin_zero] at hlt
  linarith

lemma contDiffOn_smoothArcsin :
    ContDiffOn ℝ ∞ smoothArcsin (Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
    ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      smoothArcsin y ∈ Ioo (-1 : ℝ) 1 ∧
      Real.sin (smoothArcsin y) = y ∧
      smoothArcsin y = Real.arcsin y := by
  let H : ℝ × ℝ → ℝ := fun q => Real.sin q.2 - q.1
  have hH_cd : ContDiffOn ℝ ∞ H univ :=
    ((Real.contDiff_sin.comp contDiff_snd).sub contDiff_fst).contDiffOn
  have hsin1 := sin_one_gt_half
  have hneg : ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2), H (y, 0 - 1) < 0 := by
    intro y hy
    dsimp [H]
    have hsn : Real.sin (0 - 1) = -Real.sin 1 := by
      have : (0 : ℝ) - 1 = -1 := by norm_num
      rw [this, Real.sin_neg]
    linarith [hy.1]
  have hpos : ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2), 0 < H (y, 0 + 1) := by
    intro y hy
    dsimp [H]
    have hsp : Real.sin (0 + 1) = Real.sin 1 := by simp
    linarith [hy.2]
  have hderiv : ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ∀ s ∈ Icc ((0 : ℝ) - 1) (0 + 1),
      (1 : ℝ) / 2 ≤ deriv (fun r => H (y, r)) s := by
    intro y _ s hs
    have hd : HasDerivAt (fun r => H (y, r)) (Real.cos s) s :=
      (Real.hasDerivAt_sin s).sub_const y
    rw [hd.deriv]
    have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    linarith [Real.one_sub_sq_div_two_le_cos (x := s)]
  have hcd := (contDiffOn_root1D isOpen_Ioo (by norm_num : (0 : ℝ) < 1) isOpen_univ
    (subset_univ _) hH_cd hneg hpos
    (fun y hy s hs => lt_of_lt_of_le (by norm_num) (hderiv y hy s hs))).1
  refine ⟨hcd, fun y hy => ?_⟩
  have hcont_s : ContinuousOn (fun s => H (y, s)) (Icc (0 - 1) (0 + 1)) :=
    hH_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (mapsTo_univ _ _)
  have hsp := root1D_exists_unique (by norm_num : (0 : ℝ) < 1) hcont_s (hneg y hy) (hpos y hy)
    (fun s hs => lt_of_lt_of_le (by norm_num) (hderiv y hy s ⟨hs.1.le, hs.2.le⟩))
  have hioo : smoothArcsin y ∈ Ioo (-1 : ℝ) 1 := by
    simpa [smoothArcsin] using hsp.1
  have hsin_eq : Real.sin (smoothArcsin y) = y := by
    have hz : Real.sin (smoothArcsin y) - y = 0 := hsp.2.1
    linarith
  have harcsin : smoothArcsin y = Real.arcsin y := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nth_rw 2 [← hsin_eq]
    rw [Real.arcsin_sin (by linarith [hioo.1]) (by linarith [hioo.2])]
  exact ⟨hioo, hsin_eq, harcsin⟩

lemma gcSection_zero (q₀ e_u : Point) : gcSection q₀ e_u 0 = q₀ := by
  simp [gcSection]

lemma gcSection_dist_le {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u) (u₁ u₂ : ℝ) :
    dist (gcSection q₀ e_u u₁) (gcSection q₀ e_u u₂) ≤ |u₁ - u₂| := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 1)
    (fun s _ => (hasDerivAt_gcSection q₀ e_u s).differentiableAt)
    (fun s _ => by rw [(hasDerivAt_gcSection q₀ e_u s).deriv, (gcSection_props hf s).2.1])
    (mem_univ u₂) (mem_univ u₁)
  simpa [dist_eq_norm, Real.norm_eq_abs] using hmvt

lemma gcSection_of_near_q0 {q₀ e_v e_u : Point} (hf : IsONFrame q₀ e_v e_u)
    {x : Point} (hx : ‖x‖ = 1) (hev : ⟪e_v, x⟫ = 0) (hdist : dist x q₀ < 1 / 2) :
    ⟪e_u, x⟫ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧
    x = gcSection q₀ e_u (smoothArcsin ⟪e_u, x⟫) := by
  have hq_eu : ⟪e_u, q₀⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₂
  have heu_abs : |⟪e_u, x⟫| < 1 / 2 := by
    have hsub : ⟪e_u, x⟫ = ⟪e_u, x - q₀⟫ := by simp [inner_sub_right, hq_eu]
    rw [hsub, ← Real.norm_eq_abs]
    calc ‖⟪e_u, x - q₀⟫‖
      _ ≤ ‖e_u‖ * ‖x - q₀‖ := norm_inner_le_norm _ _
      _ = dist x q₀ := by rw [hf.norm₂, one_mul, dist_eq_norm]
      _ < 1 / 2 := hdist
  have heu_ioo : ⟪e_u, x⟫ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    obtain ⟨h1, h2⟩ := abs_lt.mp heu_abs
    exact ⟨by linarith, h2⟩
  have hq_pos : 0 < ⟪q₀, x⟫ := by
    have hnsq : ‖x - q₀‖ ^ 2 < (1 / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (x - q₀)]) (by simpa [dist_eq_norm] using hdist)
    rw [← real_inner_self_eq_norm_sq] at hnsq
    have hxq : ⟪x, q₀⟫ = ⟪q₀, x⟫ := real_inner_comm q₀ x
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hx, hf.norm₀, hxq] at hnsq
    linarith
  have hsec := gcSection_of_orthog hf hx hev hq_pos
  have harc := (contDiffOn_smoothArcsin.2 ⟪e_u, x⟫ heu_ioo).2.2
  rw [← harc] at hsec
  exact ⟨heu_ioo, hsec⟩

def ratParam {n : ℕ} (q : Fin n → ℚ) : Parameters n :=
  WithLp.toLp 2 (fun i => (q i : ℝ))

def ratPoint (q : Fin 3 → ℚ) : Point :=
  WithLp.toLp 2 (fun i => (q i : ℝ))

lemma denseRange_ratEuclidean (k : ℕ) :
    DenseRange (fun q : Fin k → ℚ => (WithLp.toLp 2 (fun i => (q i : ℝ)) : EuclideanSpace ℝ (Fin k))) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  have hδ : 0 < ε / ((k : ℝ) + 1) := div_pos hε (by positivity)
  have hex : ∀ i : Fin k, ∃ qi : ℚ, |(qi : ℝ) - x i| < ε / ((k : ℝ) + 1) := by
    intro i
    obtain ⟨qi, hqi⟩ := exists_rat_btwn (show x i - ε / ((k : ℝ) + 1) < x i + ε / ((k : ℝ) + 1) by linarith)
    exact ⟨qi, abs_lt.mpr ⟨by linarith [hqi.1], by linarith [hqi.2]⟩⟩
  choose q hq using hex
  refine ⟨q, ?_⟩
  let y : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i => (q i : ℝ))
  rw [dist_comm, dist_eq_norm]
  have hsq : ‖y - x‖ ^ 2 ≤ (k : ℝ) * (ε / ((k : ℝ) + 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin k, ‖(y - x) i‖ ^ 2
      _ ≤ ∑ _i : Fin k, (ε / ((k : ℝ) + 1)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : ‖(y - x) i‖ ≤ ε / ((k : ℝ) + 1) := by
          change |(q i : ℝ) - x i| ≤ _
          exact (hq i).le
        exact sq_le_sq' (by linarith [norm_nonneg ((y - x) i)]) hi
      _ = (k : ℝ) * (ε / ((k : ℝ) + 1)) ^ 2 := by simp
  have hstrict : (k : ℝ) * (ε / ((k : ℝ) + 1)) ^ 2 < ε ^ 2 := by
    have hden_pos : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
    have hk_lt : (k : ℝ) < ((k : ℝ) + 1) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    calc (k : ℝ) * (ε / ((k : ℝ) + 1)) ^ 2
      _ = ε ^ 2 * ((k : ℝ) / ((k : ℝ) + 1) ^ 2) := by field_simp
      _ < ε ^ 2 * 1 := by
        refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos hε)
        rwa [div_lt_one hden_pos]
      _ = ε ^ 2 := mul_one _
  have hlt_sq : ‖y - x‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt hsq hstrict
  nlinarith [norm_nonneg (y - x)]

lemma denseRange_ratParam (n : ℕ) : DenseRange (ratParam (n := n)) :=
  denseRange_ratEuclidean n

lemma denseRange_ratPoint : DenseRange ratPoint :=
  denseRange_ratEuclidean 3

abbrev Config (n : ℕ) :=
  (Fin n → ℚ) × ℚ × (Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ

def cfg_a {n : ℕ} (cfg : Config n) : Parameters n := ratParam cfg.1

def cfg_r {n : ℕ} (cfg : Config n) : ℝ := cfg.2.1

def cfg_pt_raw {n : ℕ} (cfg : Config n) : Point := ratPoint cfg.2.2.1

def cfg_v_raw {n : ℕ} (cfg : Config n) : Point := ratPoint cfg.2.2.2.1

def cfg_ru {n : ℕ} (cfg : Config n) : ℝ := cfg.2.2.2.2.1

def cfg_c {n : ℕ} (cfg : Config n) : ℝ := cfg.2.2.2.2.2.1

def cfg_M {n : ℕ} (cfg : Config n) : ℝ := cfg.2.2.2.2.2.2.1

def cfg_Tlo {n : ℕ} (cfg : Config n) : ℝ := cfg.2.2.2.2.2.2.2.1

def cfg_Thi {n : ℕ} (cfg : Config n) : ℝ := cfg.2.2.2.2.2.2.2.2.1

def cfg_dsep {n : ℕ} (cfg : Config n) : ℝ := cfg.2.2.2.2.2.2.2.2.2

def cfg_q0 {n : ℕ} (cfg : Config n) : Point :=
  ‖cfg_pt_raw cfg‖⁻¹ • cfg_pt_raw cfg

def cfg_vtan {n : ℕ} (cfg : Config n) : Point :=
  cfg_v_raw cfg - ⟪cfg_q0 cfg, cfg_v_raw cfg⟫ • cfg_q0 cfg

def cfg_ev {n : ℕ} (cfg : Config n) : Point :=
  ‖cfg_vtan cfg‖⁻¹ • cfg_vtan cfg

def cfg_eu {n : ℕ} (cfg : Config n) : Point :=
  cross3 (cfg_q0 cfg) (cfg_ev cfg)

def cfg_tau_sep {n : ℕ} (cfg : Config n) : ℝ :=
  cfg_ru cfg / (8 * cfg_M cfg)

def cfg_sec {n : ℕ} (cfg : Config n) (u : ℝ) : Point :=
  gcSection (cfg_q0 cfg) (cfg_eu cfg) u

structure ValidConfig {n : ℕ} (U : Set (Parameters n)) (cfg : Config n) : Prop where
  r_pos : 0 < cfg_r cfg
  ball_sub_U : closedBall (cfg_a cfg) (2 * cfg_r cfg) ⊆ U
  pt_ne : cfg_pt_raw cfg ≠ 0
  vtan_ne : cfg_vtan cfg ≠ 0
  ru_pos : 0 < cfg_ru cfg
  ru_le : cfg_ru cfg ≤ 1 / 16
  c_pos : 0 < cfg_c cfg
  M_ge_one : 1 ≤ cfg_M cfg
  Tlo_gt : 4 * cfg_tau_sep cfg < cfg_Tlo cfg
  Tlo_le_Thi : cfg_Tlo cfg ≤ cfg_Thi cfg
  dsep_pos : 0 < cfg_dsep cfg

lemma ValidConfig.M_pos {n : ℕ} {U : Set (Parameters n)} {cfg : Config n}
    (h : ValidConfig U cfg) : 0 < cfg_M cfg :=
  lt_of_lt_of_le zero_lt_one h.M_ge_one

lemma ValidConfig.tau_sep_pos {n : ℕ} {U : Set (Parameters n)} {cfg : Config n}
    (h : ValidConfig U cfg) : 0 < cfg_tau_sep cfg :=
  div_pos h.ru_pos (mul_pos (by norm_num) h.M_pos)

lemma ValidConfig.frame {n : ℕ} {U : Set (Parameters n)} {cfg : Config n}
    (h : ValidConfig U cfg) :
    IsONFrame (cfg_q0 cfg) (cfg_ev cfg) (cfg_eu cfg) := by
  have hp_pos : 0 < ‖cfg_pt_raw cfg‖ := norm_pos_iff.mpr h.pt_ne
  have hq0 : ‖cfg_q0 cfg‖ = 1 := by
    dsimp [cfg_q0]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
  have hv_pos : 0 < ‖cfg_vtan cfg‖ := norm_pos_iff.mpr h.vtan_ne
  have hev : ‖cfg_ev cfg‖ = 1 := by
    dsimp [cfg_ev]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  have horth_vtan : ⟪cfg_q0 cfg, cfg_vtan cfg⟫ = 0 := by
    dsimp [cfg_vtan]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hq0]
    ring
  have horth : ⟪cfg_q0 cfg, cfg_ev cfg⟫ = 0 := by
    dsimp [cfg_ev]
    rw [inner_smul_right, horth_vtan, mul_zero]
  exact isONFrame_cross3 hq0 hev horth

def Guard {n : ℕ} (cfg : Config n) {U : Set (Parameters n)} (F : Family n U) : Prop :=
  (∀ b ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2),
    ∀ z ∈ closedBall (cfg_q0 cfg) (4 * cfg_ru cfg),
      cfg_c cfg ≤ ⟪cfg_ev cfg, F.field (b, z)⟫) ∧
  (∀ b ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2),
    ∀ z ∈ closedBall (0 : Point) 2,
      ‖F.field (b, z)‖ ≤ cfg_M cfg)

def BadSet {n : ℕ} {U : Set (Parameters n)} (cfg : Config n) (hcfg : ValidConfig U cfg)
    (F : Family n U) : Set (Parameters n × ℝ × ℝ) :=
  { q : Parameters n × ℝ × ℝ |
    let b := q.1
    let u := q.2.1
    let T := q.2.2
    b ∈ closedBall (cfg_a cfg) (cfg_r cfg) ∧
    u ∈ Icc (-cfg_ru cfg) (cfg_ru cfg) ∧
    T ∈ Icc (cfg_Tlo cfg) (cfg_Thi cfg) ∧
    shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, cfg_sec cfg u, T) = cfg_sec cfg u ∧
    (∀ t ∈ Icc (cfg_tau_sep cfg) (T - cfg_tau_sep cfg),
      ∀ w ∈ Icc (-3 * cfg_ru cfg / 2) (3 * cfg_ru cfg / 2),
        cfg_dsep cfg ≤ dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, cfg_sec cfg u, t))
          (cfg_sec cfg w)) ∧
    (∃ (τ_loc u_loc : ℝ → ℝ),
      ContDiffAt ℝ (n + 1 : ℕ) u_loc u ∧
      ContinuousAt τ_loc u ∧
      τ_loc u = T ∧
      (∀ᶠ w in 𝓝 u,
        shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, cfg_sec cfg w, τ_loc w) =
          cfg_sec cfg (u_loc w)) ∧
      (∀ m ≤ n + 1, iteratedDeriv m (fun w => u_loc w - w) u = 0)) }

def openSetOfConfig {n : ℕ} (U : Set (Parameters n)) (cfg : Config n) : Set (Family n U) :=
  by
    classical
    exact if hcfg : ValidConfig U cfg then
      { F : Family n U | ¬ Guard cfg F ∨ BadSet cfg hcfg F = ∅ }
    else
      univ

lemma cfg_traj_near_and_trans {n : ℕ} {U : Set (Parameters n)} {cfg : Config n}
    (hcfg : ValidConfig U cfg) {F : Family n U} (hG : Guard cfg F)
    {b : Parameters n} (hb : b ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2))
    {z₀ : Point} (hz₀ : ‖z₀‖ = 1) (hz₀_near : dist z₀ (cfg_q0 cfg) ≤ 5 * cfg_ru cfg / 2)
    {t : ℝ} (ht : t ∈ Icc (-4 * cfg_tau_sep cfg) (4 * cfg_tau_sep cfg)) :
    let z_t := shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, z₀, t)
    ‖z_t‖ = 1 ∧
    dist z_t z₀ ≤ cfg_M cfg * |t| ∧
    dist z_t (cfg_q0 cfg) ≤ 3 * cfg_ru cfg ∧
    HasDerivAt (fun s => ⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, z₀, s)⟫)
      ⟪cfg_ev cfg, F.field (b, z_t)⟫ t ∧
    cfg_c cfg ≤ ⟪cfg_ev cfg, F.field (b, z_t)⟫ := by
  intro z_t
  have hnorm_s : ∀ s : ℝ, ‖shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, z₀, s)‖ = 1 :=
    fun s => (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U F b z₀ s).trans hz₀
  have hderiv_s : ∀ s : ℝ,
      HasDerivAt (fun r => shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, z₀, r))
        (F.field (b, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, z₀, s))) s := by
    intro s
    have hd := hasDerivAt_shellFlow_time hcfg.r_pos hcfg.ball_sub_U F b z₀ s
    rwa [shellField_eq_on_sphere hcfg.r_pos hcfg.ball_sub_U F hb (hnorm_s s)] at hd
  have hnorm_field : ∀ s : ℝ,
      ‖F.field (b, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, z₀, s))‖ ≤ cfg_M cfg := by
    intro s
    apply hG.2 b hb
    rw [Metric.mem_closedBall, dist_zero_right, hnorm_s s]
    norm_num
  have hdist_z0 : dist z_t z₀ ≤ cfg_M cfg * |t| := by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := cfg_M cfg)
      (fun s _ => (hderiv_s s).differentiableAt)
      (fun s _ => by rw [(hderiv_s s).deriv]; exact hnorm_field s)
      (mem_univ 0) (mem_univ t)
    rw [shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F b z₀, sub_zero, Real.norm_eq_abs] at hmvt
    simpa [z_t, dist_eq_norm] using hmvt
  have habs_t : |t| ≤ 4 * cfg_tau_sep cfg := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hM_mul : cfg_M cfg * |t| ≤ cfg_ru cfg / 2 := by
    have hM_pos := hcfg.M_pos
    calc cfg_M cfg * |t|
      _ ≤ cfg_M cfg * (4 * cfg_tau_sep cfg) := mul_le_mul_of_nonneg_left habs_t hM_pos.le
      _ = cfg_M cfg * (4 * (cfg_ru cfg / (8 * cfg_M cfg))) := rfl
      _ = cfg_ru cfg / 2 := by field_simp [hM_pos.ne']; ring
  have hdist_q0 : dist z_t (cfg_q0 cfg) ≤ 3 * cfg_ru cfg := by
    calc dist z_t (cfg_q0 cfg)
      _ ≤ dist z_t z₀ + dist z₀ (cfg_q0 cfg) := dist_triangle _ _ _
      _ ≤ cfg_ru cfg / 2 + 5 * cfg_ru cfg / 2 := add_le_add (le_trans hdist_z0 hM_mul) hz₀_near
      _ = 3 * cfg_ru cfg := by ring
  have hd_inner :
      HasDerivAt (fun s => ⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, z₀, s)⟫)
        ⟪cfg_ev cfg, F.field (b, z_t)⟫ t :=
    ((hasDerivAt_const t (cfg_ev cfg)).inner ℝ (hderiv_s t)).congr_deriv (by simp [z_t])
  have hc_le : cfg_c cfg ≤ ⟪cfg_ev cfg, F.field (b, z_t)⟫ :=
    hG.1 b hb z_t (Metric.mem_closedBall.mpr (le_trans hdist_q0 (by linarith [hcfg.ru_pos])))
  exact ⟨hnorm_s t, hdist_z0, hdist_q0, hd_inner, hc_le⟩

lemma cfg_ev_sign_of_sec {n : ℕ} {U : Set (Parameters n)} {cfg : Config n}
    (hcfg : ValidConfig U cfg) {F : Family n U} (hG : Guard cfg F)
    {b : Parameters n} (hb : b ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2))
    {w : ℝ} (hw : w ∈ Icc (-2 * cfg_ru cfg) (2 * cfg_ru cfg))
    {t : ℝ} (ht : t ∈ Icc (-4 * cfg_tau_sep cfg) (4 * cfg_tau_sep cfg)) :
    let val := ⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, cfg_sec cfg w, t)⟫
    (t < 0 → val < 0) ∧ (0 < t → 0 < val) ∧ (val = 0 ↔ t = 0) := by
  intro val
  have hf := hcfg.frame
  have hw_norm : ‖cfg_sec cfg w‖ = 1 := (gcSection_props hf w).1
  have hw_dist : dist (cfg_sec cfg w) (cfg_q0 cfg) ≤ 5 * cfg_ru cfg / 2 := by
    have hd := gcSection_dist_le hf w 0
    rw [gcSection_zero, sub_zero] at hd
    have hw_abs : |w| ≤ 2 * cfg_ru cfg := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
    exact le_trans hd (by linarith [hcfg.ru_pos])
  let g : ℝ → ℝ := fun s =>
    ⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, cfg_sec cfg w, s)⟫
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F b (cfg_sec cfg w)]
    exact (gcSection_props hf w).2.2.1
  have hg_deriv : ∀ s ∈ Icc (-4 * cfg_tau_sep cfg) (4 * cfg_tau_sep cfg),
      0 < deriv g s := by
    intro s hs
    have htr := cfg_traj_near_and_trans hcfg hG hb hw_norm hw_dist hs
    rw [htr.2.2.2.1.deriv]
    exact lt_of_lt_of_le hcfg.c_pos htr.2.2.2.2
  have hg_cont : ContinuousOn g (Icc (-4 * cfg_tau_sep cfg) (4 * cfg_tau_sep cfg)) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.inner ((contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hg_mono : StrictMonoOn g (Icc (-4 * cfg_tau_sep cfg) (4 * cfg_tau_sep cfg)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont fun s hs => ?_
    rw [interior_Icc] at hs
    exact hg_deriv s ⟨hs.1.le, hs.2.le⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-4 * cfg_tau_sep cfg) (4 * cfg_tau_sep cfg) :=
    ⟨by linarith [hcfg.tau_sep_pos], by linarith [hcfg.tau_sep_pos]⟩
  have hneg : t < 0 → val < 0 := fun hlt => by
    have := hg_mono ht h0_mem hlt
    rwa [hg0] at this
  have hpos : 0 < t → 0 < val := fun hgt => by
    have := hg_mono h0_mem ht hgt
    rwa [hg0] at this
  refine ⟨hneg, hpos, ⟨fun hz => ?_, fun ht0 => by subst ht0; exact hg0⟩⟩
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · linarith [hneg hlt]
  · rfl
  · linarith [hpos hgt]

lemma cfg_flowbox_inj {n : ℕ} {U : Set (Parameters n)} {cfg : Config n}
    (hcfg : ValidConfig U cfg) {F : Family n U} (hG : Guard cfg F)
    {b : Parameters n} (hb : b ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2))
    {w₁ w₂ t₁ t₂ : ℝ}
    (hw₁ : w₁ ∈ Icc (-2 * cfg_ru cfg) (2 * cfg_ru cfg))
    (hw₂ : w₂ ∈ Icc (-2 * cfg_ru cfg) (2 * cfg_ru cfg))
    (ht₁ : t₁ ∈ Icc (-2 * cfg_tau_sep cfg) (2 * cfg_tau_sep cfg))
    (ht₂ : t₂ ∈ Icc (-2 * cfg_tau_sep cfg) (2 * cfg_tau_sep cfg))
    (heq : shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, cfg_sec cfg w₁, t₁) =
           shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, cfg_sec cfg w₂, t₂)) :
    w₁ = w₂ ∧ t₁ = t₂ := by
  have hsh : cfg_sec cfg w₁ =
      shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, cfg_sec cfg w₂, t₂ - t₁) := by
    have h1 := congr_arg (fun z => shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, z, -t₁)) heq
    rw [shellFlow_add hcfg.r_pos hcfg.ball_sub_U F, add_neg_cancel,
      shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F,
      shellFlow_add hcfg.r_pos hcfg.ball_sub_U F, ← sub_eq_add_neg] at h1
    exact h1
  have hdiff_mem : t₂ - t₁ ∈ Icc (-4 * cfg_tau_sep cfg) (4 * cfg_tau_sep cfg) :=
    ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
  have hev0 : ⟪cfg_ev cfg,
      shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (b, cfg_sec cfg w₂, t₂ - t₁)⟫ = 0 := by
    rw [← hsh]
    exact (gcSection_props hcfg.frame w₁).2.2.1
  have ht_eq0 : t₂ - t₁ = 0 := (cfg_ev_sign_of_sec hcfg hG hb hw₂ hdiff_mem).2.2.mp hev0
  have ht12 : t₁ = t₂ := by linarith
  rw [ht_eq0, shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F] at hsh
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hw12 : w₁ = w₂ := gcSection_injOn hcfg.frame
    ⟨by linarith [hw₁.1, hcfg.ru_le], by linarith [hw₁.2, hcfg.ru_le]⟩
    ⟨by linarith [hw₂.1, hcfg.ru_le], by linarith [hw₂.2, hcfg.ru_le]⟩ hsh
  exact ⟨hw12, ht12⟩

lemma exists_local_return_chart {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U)
    {cfg : Config n} (hcfg : ValidConfig U cfg) {F₀ : Family n U} (hG₀ : Guard cfg F₀)
    {b₀ : Parameters n} (hb₀ : b₀ ∈ closedBall (cfg_a cfg) (cfg_r cfg))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (-cfg_ru cfg) (cfg_ru cfg))
    {T₀ : ℝ} (hT₀_pos : 0 < T₀)
    (hret₀ : shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, T₀) =
      cfg_sec cfg u₀) :
    letI := smoothTopology n U
    ∃ (r_bu : ℝ) (τ_ret u_ret : Family n U → Parameters n × ℝ → ℝ),
      0 < r_bu ∧
      ball (b₀, u₀) (2 * r_bu) ⊆
        ball (cfg_a cfg) (11 * cfg_r cfg / 8) ×ˢ Ioo (-3 * cfg_ru cfg / 2) (3 * cfg_ru cfg / 2) ∧
      τ_ret F₀ (b₀, u₀) = T₀ ∧
      u_ret F₀ (b₀, u₀) = u₀ ∧
      (let good : Family n U → Prop := fun G =>
          ContDiffOn ℝ ∞ (τ_ret G) (ball (b₀, u₀) (2 * r_bu)) ∧
          ContDiffOn ℝ ∞ (u_ret G) (ball (b₀, u₀) (2 * r_bu)) ∧
          (∀ p ∈ ball (b₀, u₀) (2 * r_bu),
            τ_ret G p ∈ Ioo (T₀ - cfg_tau_sep cfg) (T₀ + cfg_tau_sep cfg) ∧
            |u_ret G p| < 1 ∧
            shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p) =
              cfg_sec cfg (u_ret G p) ∧
            (∀ s ∈ Icc (T₀ - cfg_tau_sep cfg) (T₀ + cfg_tau_sep cfg),
              ⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, s)⟫ = 0 →
              s = τ_ret G p))
       good F₀ ∧ ∀ᶠ G in 𝓝 F₀, good G) ∧
      (∀ m : ℕ,
        TendstoJet (𝓝 F₀) m (closedBall (b₀, u₀) r_bu)
          (fun G p => u_ret G p - p.2) (fun p => u_ret F₀ p - p.2)) := by
  let _ := smoothTopology n U
  have hf := hcfg.frame
  let δ_T : ℝ := cfg_tau_sep cfg
  have hδ_T : 0 < δ_T := hcfg.tau_sep_pos
  let H_fwd : Family n U → (Parameters n × ℝ) × ℝ → ℝ := fun G q =>
    ⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (q.1.1, cfg_sec cfg q.1.2, q.2)⟫
  have hH_cd : ∀ G : Family n U, ContDiffOn ℝ ∞ (H_fwd G) univ := by
    intro G
    refine (contDiff_const.inner ℝ ?_).contDiffOn
    exact (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U G).comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        (((contDiff_gcSection _ _).comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))
  
  have hb₀_32 : b₀ ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2) :=
    closedBall_subset_closedBall (by linarith [hcfg.r_pos]) hb₀
  have hu₀_2 : u₀ ∈ Icc (-2 * cfg_ru cfg) (2 * cfg_ru cfg) :=
    ⟨by linarith [hu₀.1, hcfg.ru_pos], by linarith [hu₀.2, hcfg.ru_pos]⟩
  have hshift_b0 : ∀ s : ℝ,
      shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, s) =
      shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, s - T₀) := by
    intro s
    have hsplit : s = T₀ + (s - T₀) := by ring
    nth_rw 1 [hsplit]
    rw [← shellFlow_add hcfg.r_pos hcfg.ball_sub_U F₀, hret₀]
  have hneg_at_0 : H_fwd F₀ ((b₀, u₀), T₀ - δ_T) < 0 := by
    dsimp [H_fwd]
    rw [hshift_b0 (T₀ - δ_T)]
    have hsub : T₀ - δ_T - T₀ = -δ_T := by ring
    rw [hsub]
    exact (cfg_ev_sign_of_sec hcfg hG₀ hb₀_32 hu₀_2
      ⟨by linarith, by linarith⟩).1 (by linarith)
  have hpos_at_0 : 0 < H_fwd F₀ ((b₀, u₀), T₀ + δ_T) := by
    dsimp [H_fwd]
    rw [hshift_b0 (T₀ + δ_T)]
    have hsub : T₀ + δ_T - T₀ = δ_T := by ring
    rw [hsub]
    exact (cfg_ev_sign_of_sec hcfg hG₀ hb₀_32 hu₀_2
      ⟨by linarith, by linarith⟩).2.1 hδ_T
  have hdist_at_0 : ∀ s ∈ Icc (T₀ - δ_T) (T₀ + δ_T),
      dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, s))
        (cfg_q0 cfg) < 2 * cfg_ru cfg := by
    intro s hs
    rw [hshift_b0 s]
    have hs_mem : s - T₀ ∈ Icc (-4 * cfg_tau_sep cfg) (4 * cfg_tau_sep cfg) :=
      ⟨by dsimp [δ_T] at hs; linarith [hs.1], by dsimp [δ_T] at hs; linarith [hs.2]⟩
    have htr := cfg_traj_near_and_trans hcfg hG₀ hb₀_32 (gcSection_props hf u₀).1
      (by
        have hd := gcSection_dist_le hf u₀ 0
        rw [gcSection_zero, sub_zero] at hd
        exact le_trans hd (by linarith [abs_le.mpr hu₀, hcfg.ru_pos])) hs_mem
    have hM_mul : cfg_M cfg * |s - T₀| ≤ cfg_ru cfg / 8 := by
      have habs : |s - T₀| ≤ cfg_tau_sep cfg := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hMp := hcfg.M_pos
      calc cfg_M cfg * |s - T₀|
        _ ≤ cfg_M cfg * cfg_tau_sep cfg := mul_le_mul_of_nonneg_left habs hMp.le
        _ = cfg_M cfg * (cfg_ru cfg / (8 * cfg_M cfg)) := rfl
        _ = cfg_ru cfg / 8 := by field_simp [hMp.ne']
    have hd_u0 : dist (cfg_sec cfg u₀) (cfg_q0 cfg) ≤ cfg_ru cfg := by
      have hd := gcSection_dist_le hf u₀ 0
      rw [gcSection_zero, sub_zero] at hd
      exact le_trans hd (abs_le.mpr hu₀)
    calc dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, s - T₀)) (cfg_q0 cfg)
      _ ≤ dist _ (cfg_sec cfg u₀) + dist (cfg_sec cfg u₀) (cfg_q0 cfg) := dist_triangle _ _ _
      _ ≤ cfg_ru cfg / 8 + cfg_ru cfg := add_le_add (le_trans htr.2.1 hM_mul) hd_u0
      _ < 2 * cfg_ru cfg := by linarith [hcfg.ru_pos]
  
  have hflow_cont : Continuous (fun q : (Parameters n × ℝ) × ℝ =>
      shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (q.1.1, cfg_sec cfg q.1.2, q.2)) :=
    (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (((contDiff_gcSection _ _).continuous.comp (continuous_snd.comp continuous_fst)).prodMk
          continuous_snd))
  have hopen_slice : IsOpen { q : (Parameters n × ℝ) × ℝ |
      dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (q.1.1, cfg_sec cfg q.1.2, q.2))
        (cfg_q0 cfg) < 2 * cfg_ru cfg } :=
    isOpen_lt (hflow_cont.dist continuous_const) continuous_const
  
  have hK_slice : IsCompact ({(b₀, u₀)} ×ˢ Icc (T₀ - δ_T) (T₀ + δ_T)) :=
    isCompact_singleton.prod isCompact_Icc
  obtain ⟨r_tube, hr_tube_pos, htube_sub⟩ := hK_slice.exists_thickening_subset_open hopen_slice
    (by
      rintro ⟨p, s⟩ ⟨hp_eq, hs⟩
      have hp' : p = (b₀, u₀) := mem_singleton_iff.mp hp_eq
      subst hp'
      exact hdist_at_0 s hs)
  have hneg_cont : Continuous (fun p : Parameters n × ℝ => H_fwd F₀ (p, T₀ - δ_T)) :=
    (hH_cd F₀).continuousOn.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => trivial)
  have hpos_cont : Continuous (fun p : Parameters n × ℝ => H_fwd F₀ (p, T₀ + δ_T)) :=
    (hH_cd F₀).continuousOn.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => trivial)
  have hopen_p : IsOpen { p : Parameters n × ℝ |
      p ∈ ball (cfg_a cfg) (11 * cfg_r cfg / 8) ×ˢ Ioo (-3 * cfg_ru cfg / 2) (3 * cfg_ru cfg / 2) ∧
      H_fwd F₀ (p, T₀ - δ_T) < 0 ∧
      0 < H_fwd F₀ (p, T₀ + δ_T) } :=
    (isOpen_ball.prod isOpen_Ioo).inter
      ((isOpen_lt hneg_cont continuous_const).inter (isOpen_lt continuous_const hpos_cont))
  have hb0u0_mem : (b₀, u₀) ∈ { p : Parameters n × ℝ |
      p ∈ ball (cfg_a cfg) (11 * cfg_r cfg / 8) ×ˢ Ioo (-3 * cfg_ru cfg / 2) (3 * cfg_ru cfg / 2) ∧
      H_fwd F₀ (p, T₀ - δ_T) < 0 ∧
      0 < H_fwd F₀ (p, T₀ + δ_T) } := by
    refine ⟨⟨Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hb₀) (by linarith [hcfg.r_pos])),
      ⟨by linarith [hu₀.1, hcfg.ru_pos], by linarith [hu₀.2, hcfg.ru_pos]⟩⟩, hneg_at_0, hpos_at_0⟩
  obtain ⟨r_sign, hr_sign_pos, hrsign_sub⟩ := Metric.isOpen_iff.mp hopen_p (b₀, u₀) hb0u0_mem
  let r_bu : ℝ := min r_tube r_sign / 4
  have hr_bu_pos : 0 < r_bu := by positivity
  let U_big : Set (Parameters n × ℝ) := ball (b₀, u₀) (3 * r_bu)
  let K_mid : Set (Parameters n × ℝ) := closedBall (b₀, u₀) (5 * r_bu / 2)
  let U_out : Set (Parameters n × ℝ) := ball (b₀, u₀) (2 * r_bu)
  let K_in : Set (Parameters n × ℝ) := closedBall (b₀, u₀) r_bu
  have hU_big_sub_sign : U_big ⊆ ball (b₀, u₀) r_sign :=
    ball_subset_ball (by dsimp [r_bu]; linarith [min_le_right r_tube r_sign])
  have hU_big_sub_tube : U_big ⊆ ball (b₀, u₀) r_tube :=
    ball_subset_ball (by dsimp [r_bu]; linarith [min_le_left r_tube r_sign])
  have hU_out_box : U_out ⊆
      ball (cfg_a cfg) (11 * cfg_r cfg / 8) ×ˢ Ioo (-3 * cfg_ru cfg / 2) (3 * cfg_ru cfg / 2) :=
    fun p hp => (hrsign_sub (hU_big_sub_sign (ball_subset_ball (by linarith) hp))).1
  have hF₀_near : ∀ p ∈ U_big, ∀ s ∈ Icc (T₀ - δ_T) (T₀ + δ_T),
      dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, s))
        (cfg_q0 cfg) < 2 * cfg_ru cfg := by
    intro p hp s hs
    have hmem : (p, s) ∈ Metric.thickening r_tube ({(b₀, u₀)} ×ˢ Icc (T₀ - δ_T) (T₀ + δ_T)) := by
      refine Metric.mem_thickening_iff.mpr ⟨((b₀, u₀), s), ⟨rfl, hs⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact Metric.mem_ball.mp (hU_big_sub_tube hp)
    have hres := htube_sub hmem
    dsimp at hres
    exact hres
  have hF₀_deriv : ∀ p ∈ U_big, ∀ s ∈ Icc (T₀ - δ_T) (T₀ + δ_T),
      cfg_c cfg ≤ deriv (fun r => H_fwd F₀ (p, r)) s := by
    intro p hp s hs
    have hp_box := (hrsign_sub (hU_big_sub_sign hp)).1
    have hb_32 : p.1 ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2) :=
      Metric.mem_closedBall.mpr (le_of_lt (lt_trans (Metric.mem_ball.mp hp_box.1) (by linarith [hcfg.r_pos])))
    have hnorm1 : ‖shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, s)‖ = 1 :=
      (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U F₀ p.1 (cfg_sec cfg p.2) s).trans
        (gcSection_props hf p.2).1
    have hd_sh := hasDerivAt_shellFlow_time hcfg.r_pos hcfg.ball_sub_U F₀ p.1 (cfg_sec cfg p.2) s
    rw [shellField_eq_on_sphere hcfg.r_pos hcfg.ball_sub_U F₀ hb_32 hnorm1] at hd_sh
    have hd_H : HasDerivAt (fun r => H_fwd F₀ (p, r))
        ⟪cfg_ev cfg, F₀.field (p.1, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, s))⟫ s :=
      ((hasDerivAt_const s (cfg_ev cfg)).inner ℝ hd_sh).congr_deriv (by simp)
    rw [hd_H.deriv]
    exact hG₀.1 p.1 hb_32 _ (Metric.mem_closedBall.mpr
      (le_of_lt (lt_trans (hF₀_near p hp s hs) (by linarith [hcfg.ru_pos]))))
  let τ_ret : Family n U → Parameters n × ℝ → ℝ := fun G => root1D T₀ δ_T (H_fwd G)
  let u_ret : Family n U → Parameters n × ℝ → ℝ := fun G p =>
    smoothArcsin ⟪cfg_eu cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G
      (p.1, cfg_sec cfg p.2, τ_ret G p)⟫
  
  let T_bound : ℝ := |T₀| + δ_T + 1
  have hT_bound_pos : 0 < T_bound := by positivity
  let K_bx_glob : Set (Ambient n) :=
    closedBall (cfg_a cfg) (2 * cfg_r cfg) ×ˢ closedBall (0 : Point) 2
  have hK_bx_comp : IsCompact K_bx_glob := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hH_jet_all : ∀ (k : ℕ) (K_sub : Set (Parameters n × ℝ)),
      IsCompact K_sub → K_sub ⊆ U_big →
      TendstoJet (𝓝 F₀) k (K_sub ×ˢ Icc (T₀ - δ_T) (T₀ + δ_T)) H_fwd (H_fwd F₀) := by
    intro k K_sub hK_sub hKs_U
    let K_box := K_sub ×ˢ Icc (T₀ - δ_T) (T₀ + δ_T)
    have hK_box_comp : IsCompact K_box := hK_sub.prod isCompact_Icc
    have hle_k_top : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
    let embed_map : (Parameters n × ℝ) × ℝ → Ambient n × ℝ := fun q =>
      ((q.1.1, cfg_sec cfg q.1.2), q.2)
    have hembed_cd : ContDiffOn ℝ k embed_map univ :=
      (((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_gcSection _ _).comp (contDiff_snd.comp contDiff_fst))).prodMk
        contDiff_snd).of_le hle_k_top |>.contDiffOn
    have hflow_jet := tendstoJet_shellFlow_nhds hU hcfg.r_pos hcfg.ball_sub_U F₀ k
      hK_bx_comp hT_bound_pos
    have hcomp_flow : TendstoJet (𝓝 F₀) k K_box
        (fun G q => shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (q.1.1, cfg_sec cfg q.1.2, q.2))
        (fun q => shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (q.1.1, cfg_sec cfg q.1.2, q.2)) :=
      tendstoJet_comp_proper
        (f := fun _ => embed_map) (f₀ := embed_map)
        (g := fun G r => shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (r.1.1, r.1.2, r.2))
        (g₀ := fun r => shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (r.1.1, r.1.2, r.2))
        hK_box_comp isOpen_univ (subset_univ _)
        (hK_bx_comp.prod isCompact_Icc) isOpen_univ (subset_univ _)
        (Eventually.of_forall fun _ => hembed_cd) hembed_cd
        (Eventually.of_forall fun G =>
          (((contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U G).comp
            ((contDiff_fst.comp contDiff_fst).prodMk
              ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))).of_le hle_k_top).contDiffOn)
        ((((contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).comp
            ((contDiff_fst.comp contDiff_fst).prodMk
              ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))).of_le hle_k_top).contDiffOn)
        (by
          rw [interior_prod_eq, interior_prod_eq,
            interior_closedBall _ (mul_pos two_pos hcfg.r_pos).ne',
            interior_closedBall _ (by norm_num : (2 : ℝ) ≠ 0), interior_Icc]
          rintro _ ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩
          have hp_box := (hrsign_sub (hU_big_sub_sign (hKs_U hp))).1
          refine ⟨⟨Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hp_box.1) (by linarith [hcfg.r_pos])),
            ?_⟩, ?_⟩
          · rw [Metric.mem_ball, dist_zero_right]
            change ‖cfg_sec cfg p.2‖ < 2
            dsimp [cfg_sec]
            rw [(gcSection_props hf p.2).1]
            norm_num
          · dsimp [T_bound]
            exact ⟨by linarith [hs.1, le_abs_self T₀, neg_le_abs T₀],
              by linarith [hs.2, le_abs_self T₀]⟩)
        (tendstoJet_const _ k univ embed_map) hflow_jet
    let ev_clm : Point →L[ℝ] ℝ := innerSL ℝ (cfg_ev cfg)
    exact tendstoJet_clm_postcomp isOpen_univ (subset_univ K_box) ev_clm
      (Eventually.of_forall fun G =>
        (((contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U G).comp
          ((contDiff_fst.comp contDiff_fst).prodMk
            (((contDiff_gcSection _ _).comp (contDiff_snd.comp contDiff_fst)).prodMk
              contDiff_snd))).of_le hle_k_top).contDiffOn)
      ((((contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).comp
          ((contDiff_fst.comp contDiff_fst).prodMk
            (((contDiff_gcSection _ _).comp (contDiff_snd.comp contDiff_fst)).prodMk
              contDiff_snd))).of_le hle_k_top).contDiffOn)
      hcomp_flow
  
  have hτ_jet_all : ∀ (k : ℕ) (K_sub : Set (Parameters n × ℝ)),
      IsCompact K_sub → K_sub ⊆ U_big →
      TendstoJet (𝓝 F₀) k K_sub τ_ret (τ_ret F₀) := by
    intro k K_sub hKs hKs_U
    exact tendstoJet_root1D hKs isOpen_ball hKs_U hδ_T hcfg.c_pos isOpen_univ (subset_univ _)
      (Eventually.of_forall hH_cd) (hH_cd F₀)
      (fun p hp => (hrsign_sub (hU_big_sub_sign hp)).2.1)
      (fun p hp => (hrsign_sub (hU_big_sub_sign hp)).2.2)
      hF₀_deriv
      (fun K_s hKs' hKs'_U => hH_jet_all (k + 1) K_s hKs' hKs'_U)
  
  have hK_mid_comp : IsCompact K_mid := isCompact_closedBall _ _
  have hK_mid_U_big : K_mid ⊆ U_big :=
    closedBall_subset_ball (by linarith)
  have hU_out_K_mid : U_out ⊆ K_mid :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hcont_neg_K : ContinuousOn (fun p => H_fwd F₀ (p, T₀ - δ_T)) K_mid :=
    hneg_cont.continuousOn
  have hcont_pos_K : ContinuousOn (fun p => H_fwd F₀ (p, T₀ + δ_T)) K_mid :=
    hpos_cont.continuousOn
  have hK_mid_ne : K_mid.Nonempty := ⟨(b₀, u₀), mem_closedBall_self (by positivity)⟩
  obtain ⟨p_max, hp_max, hmax_neg⟩ := hK_mid_comp.exists_isMaxOn hK_mid_ne hcont_neg_K
  obtain ⟨p_min, hp_min, hmin_pos⟩ := hK_mid_comp.exists_isMinOn hK_mid_ne hcont_pos_K
  let η_sign : ℝ := min (-H_fwd F₀ (p_max, T₀ - δ_T)) (H_fwd F₀ (p_min, T₀ + δ_T)) / 2
  have hη_sign_pos : 0 < η_sign := by
    have h1 := (hrsign_sub (hU_big_sub_sign (hK_mid_U_big hp_max))).2.1
    have h2 := (hrsign_sub (hU_big_sub_sign (hK_mid_U_big hp_min))).2.2
    exact half_pos (lt_min (by linarith) h2)
  have hgood_from_bounds : ∀ G : Family n U,
      (∀ p ∈ U_out, H_fwd G (p, T₀ - δ_T) < 0) →
      (∀ p ∈ U_out, 0 < H_fwd G (p, T₀ + δ_T)) →
      (∀ p ∈ U_out, ∀ s ∈ Icc (T₀ - δ_T) (T₀ + δ_T), 0 < deriv (fun r => H_fwd G (p, r)) s) →
      (∀ p ∈ U_out, ∀ s ∈ Icc (T₀ - δ_T) (T₀ + δ_T),
        dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, s))
          (cfg_q0 cfg) < 3 * cfg_ru cfg) →
      ContDiffOn ℝ ∞ (τ_ret G) U_out ∧
      ContDiffOn ℝ ∞ (u_ret G) U_out ∧
      (∀ p ∈ U_out,
        τ_ret G p ∈ Ioo (T₀ - δ_T) (T₀ + δ_T) ∧
        |u_ret G p| < 1 ∧
        shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p) =
          cfg_sec cfg (u_ret G p) ∧
        (∀ s ∈ Icc (T₀ - δ_T) (T₀ + δ_T),
          ⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, s)⟫ = 0 →
          s = τ_ret G p)) := by
    intro G hGn hGp hGd hGdist
    have hτ_cd := (contDiffOn_root1D isOpen_ball hδ_T isOpen_univ (subset_univ _)
      (hH_cd G) hGn hGp hGd).1
    have hp_spec : ∀ p ∈ U_out,
        τ_ret G p ∈ Ioo (T₀ - δ_T) (T₀ + δ_T) ∧
        H_fwd G (p, τ_ret G p) = 0 ∧
        ∀ s ∈ Icc (T₀ - δ_T) (T₀ + δ_T), H_fwd G (p, s) = 0 → s = τ_ret G p := by
      intro p hp
      have hcs : ContinuousOn (fun s => H_fwd G (p, s)) (Icc (T₀ - δ_T) (T₀ + δ_T)) :=
        (hH_cd G).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (mapsTo_univ _ _)
      exact root1D_exists_unique hδ_T hcs (hGn p hp) (hGp p hp)
        fun s hs => hGd p hp s ⟨hs.1.le, hs.2.le⟩
    have hpt_cd : ContDiffOn ℝ ∞
        (fun p : Parameters n × ℝ =>
          shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p)) U_out :=
      (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U G).contDiffOn.comp
        (contDiff_fst.contDiffOn.prodMk
          (((contDiff_gcSection _ _).comp contDiff_snd).contDiffOn.prodMk hτ_cd))
        (mapsTo_univ _ _)
    have hsec_all : ∀ p ∈ U_out,
        ⟪cfg_eu cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p)⟫ ∈
          Ioo (-1 / 2 : ℝ) (1 / 2) ∧
        shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p) =
          cfg_sec cfg (u_ret G p) := by
      intro p hp
      obtain ⟨hτ_ioo, hτ_z, _⟩ := hp_spec p hp
      have hnorm1 : ‖shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p)‖ = 1 :=
        (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U G p.1 (cfg_sec cfg p.2) (τ_ret G p)).trans
          (gcSection_props hf p.2).1
      have hd_lt : dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p))
          (cfg_q0 cfg) < 1 / 2 :=
        lt_of_lt_of_le (hGdist p hp _ ⟨hτ_ioo.1.le, hτ_ioo.2.le⟩) (by linarith [hcfg.ru_le])
      exact gcSection_of_near_q0 hf hnorm1 hτ_z hd_lt
    have hu_cd : ContDiffOn ℝ ∞ (u_ret G) U_out :=
      contDiffOn_smoothArcsin.1.comp (contDiff_const.contDiffOn.inner ℝ hpt_cd)
        fun p hp => (hsec_all p hp).1
    refine ⟨hτ_cd, hu_cd, fun p hp => ?_⟩
    obtain ⟨hτ_ioo, _, hτ_uniq⟩ := hp_spec p hp
    obtain ⟨heu_ioo, hsec_eq⟩ := hsec_all p hp
    have hu_abs : |u_ret G p| < 1 := abs_lt.mpr (contDiffOn_smoothArcsin.2 _ heu_ioo).1
    exact ⟨hτ_ioo, hu_abs, hsec_eq, hτ_uniq⟩
  have hgood_F₀ := hgood_from_bounds F₀
    (fun p hp => (hrsign_sub (hU_big_sub_sign (hU_out_K_mid.trans hK_mid_U_big hp))).2.1)
    (fun p hp => (hrsign_sub (hU_big_sub_sign (hU_out_K_mid.trans hK_mid_U_big hp))).2.2)
    (fun p hp s hs => lt_of_lt_of_le hcfg.c_pos (hF₀_deriv p (hU_out_K_mid.trans hK_mid_U_big hp) s hs))
    (fun p hp s hs => lt_trans (hF₀_near p (hU_out_K_mid.trans hK_mid_U_big hp) s hs) (by linarith [hcfg.ru_pos]))
  have hgood_ev : ∀ᶠ G in 𝓝 F₀,
      ContDiffOn ℝ ∞ (τ_ret G) U_out ∧
      ContDiffOn ℝ ∞ (u_ret G) U_out ∧
      (∀ p ∈ U_out,
        τ_ret G p ∈ Ioo (T₀ - δ_T) (T₀ + δ_T) ∧
        |u_ret G p| < 1 ∧
        shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p) =
          cfg_sec cfg (u_ret G p) ∧
        (∀ s ∈ Icc (T₀ - δ_T) (T₀ + δ_T),
          ⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, s)⟫ = 0 →
          s = τ_ret G p)) := by
    obtain ⟨hH0_unif, hHd_jet⟩ := tendstoJet_succ_iff.mp (hH_jet_all 1 K_mid hK_mid_comp hK_mid_U_big)
    have hHd_unif := tendstoJet_zero_iff.mp hHd_jet
    have hflow0_unif := tendstoJet_zero_iff.mp
      (tendstoJet_shellFlow_nhds hU hcfg.r_pos hcfg.ball_sub_U F₀ 0 hK_bx_comp hT_bound_pos)
    filter_upwards [
      Metric.tendstoUniformlyOn_iff.mp hH0_unif η_sign hη_sign_pos,
      Metric.tendstoUniformlyOn_iff.mp hHd_unif (cfg_c cfg / 2) (half_pos hcfg.c_pos),
      Metric.tendstoUniformlyOn_iff.mp hflow0_unif (cfg_ru cfg / 2) (half_pos hcfg.ru_pos)]
      with G hH0 hHd hfl0
    refine hgood_from_bounds G (fun p hp => ?_) (fun p hp => ?_) (fun p hp s hs => ?_) (fun p hp s hs => ?_)
    · have hpK := hU_out_K_mid hp
      have hd := hH0 (p, T₀ - δ_T) ⟨hpK, le_rfl, by linarith⟩
      have hle_m : H_fwd F₀ (p, T₀ - δ_T) ≤ H_fwd F₀ (p_max, T₀ - δ_T) := hmax_neg hpK
      have hη_le : η_sign ≤ -H_fwd F₀ (p_max, T₀ - δ_T) / 2 := by
        dsimp [η_sign]
        linarith [min_le_left (-H_fwd F₀ (p_max, T₀ - δ_T)) (H_fwd F₀ (p_min, T₀ + δ_T))]
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1, (hrsign_sub (hU_big_sub_sign (hK_mid_U_big hp_max))).2.1]
    · have hpK := hU_out_K_mid hp
      have hd := hH0 (p, T₀ + δ_T) ⟨hpK, by linarith, le_rfl⟩
      have hge_m : H_fwd F₀ (p_min, T₀ + δ_T) ≤ H_fwd F₀ (p, T₀ + δ_T) := hmin_pos hpK
      have hη_le : η_sign ≤ H_fwd F₀ (p_min, T₀ + δ_T) / 2 := by
        dsimp [η_sign]
        linarith [min_le_right (-H_fwd F₀ (p_max, T₀ - δ_T)) (H_fwd F₀ (p_min, T₀ + δ_T))]
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2, (hrsign_sub (hU_big_sub_sign (hK_mid_U_big hp_min))).2.2]
    · have hpK := hU_out_K_mid hp
      have hd_G := deriv_snd_eq_fderiv_inr (p := p) (τ := s)
        (((hH_cd G).contDiffAt (isOpen_univ.mem_nhds trivial)).differentiableAt (by simp))
      have hd_0 := deriv_snd_eq_fderiv_inr (p := p) (τ := s)
        (((hH_cd F₀).contDiffAt (isOpen_univ.mem_nhds trivial)).differentiableAt (by simp))
      have hdiff_le : |deriv (fun r => H_fwd F₀ (p, r)) s - deriv (fun r => H_fwd G (p, r)) s| ≤
          ‖fderiv ℝ (H_fwd F₀) (p, s) - fderiv ℝ (H_fwd G) (p, s)‖ := by
        rw [hd_0, hd_G]
        change ‖((fderiv ℝ (H_fwd F₀) (p, s) - fderiv ℝ (H_fwd G) (p, s)) (0, 1))‖ ≤ _
        have hn01 : ‖((0 : Parameters n × ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        calc ‖(fderiv ℝ (H_fwd F₀) (p, s) - fderiv ℝ (H_fwd G) (p, s)) (0, 1)‖
          _ ≤ ‖fderiv ℝ (H_fwd F₀) (p, s) - fderiv ℝ (H_fwd G) (p, s)‖ *
              ‖((0 : Parameters n × ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (H_fwd F₀) (p, s) - fderiv ℝ (H_fwd G) (p, s)‖ := by rw [hn01, mul_one]
      have hclm_lt : ‖fderiv ℝ (H_fwd F₀) (p, s) - fderiv ℝ (H_fwd G) (p, s)‖ < cfg_c cfg / 2 := by
        simpa [dist_eq_norm] using hHd (p, s) ⟨hpK, hs⟩
      have hd0_ge := hF₀_deriv p (hK_mid_U_big hpK) s hs
      linarith [(abs_le.mp (le_trans hdiff_le hclm_lt.le)).2, hcfg.c_pos]
    · have hp_box := hU_out_box hp
      have hmem_bx : ((p.1, cfg_sec cfg p.2), s) ∈ K_bx_glob ×ˢ Icc (-T_bound) T_bound := by
        refine ⟨⟨Metric.mem_closedBall.mpr (le_of_lt (lt_trans (Metric.mem_ball.mp hp_box.1)
          (by linarith [hcfg.r_pos]))), ?_⟩, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          change ‖cfg_sec cfg p.2‖ ≤ 2
          dsimp [cfg_sec]
          rw [(gcSection_props hf p.2).1]
          norm_num
        · dsimp [T_bound]
          exact ⟨by linarith [hs.1, le_abs_self T₀, neg_le_abs T₀],
            by linarith [hs.2, le_abs_self T₀]⟩
      have hd_fl := hfl0 ((p.1, cfg_sec cfg p.2), s) hmem_bx
      have hd_0 := hF₀_near p (hK_mid_U_big (hU_out_K_mid hp)) s hs
      calc dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, s)) (cfg_q0 cfg)
        _ ≤ dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, s))
              (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, s)) +
            dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, s)) (cfg_q0 cfg) :=
          dist_triangle _ _ _
        _ < cfg_ru cfg / 2 + 2 * cfg_ru cfg := add_lt_add (by rwa [dist_comm]) hd_0
        _ < 3 * cfg_ru cfg := by linarith [hcfg.ru_pos]
  
  have h0_in_out : (b₀, u₀) ∈ U_out := mem_ball_self (by positivity)
  have hτ_at_0 : τ_ret F₀ (b₀, u₀) = T₀ :=
    ((hgood_F₀.2.2 (b₀, u₀) h0_in_out).2.2.2 T₀ ⟨by linarith, by linarith⟩
      (by rw [hret₀]; exact (gcSection_props hf u₀).2.2.1)).symm
  have hu_at_0 : u_ret F₀ (b₀, u₀) = u₀ := by
    have hsec_eq := (hgood_F₀.2.2 (b₀, u₀) h0_in_out).2.2.1
    rw [hτ_at_0, hret₀] at hsec_eq
    have hu_abs := (hgood_F₀.2.2 (b₀, u₀) h0_in_out).2.1
    have hpi : 3 < Real.pi := Real.pi_gt_three
    exact (gcSection_injOn hf
      ⟨by linarith [hu₀.1, hcfg.ru_le], by linarith [hu₀.2, hcfg.ru_le]⟩
      ⟨by linarith [(abs_lt.mp hu_abs).1], by linarith [(abs_lt.mp hu_abs).2]⟩ hsec_eq).symm
  refine ⟨r_bu, τ_ret, u_ret, hr_bu_pos, hU_out_box, hτ_at_0, hu_at_0, ⟨hgood_F₀, hgood_ev⟩, ?_⟩
  
  intro m
  have hle_m_top : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
  let U_mid : Set (Parameters n × ℝ) := ball (b₀, u₀) (3 * r_bu / 2)
  let K_32 : Set (Parameters n × ℝ) := closedBall (b₀, u₀) (3 * r_bu / 2)
  have hK_32_comp : IsCompact K_32 := isCompact_closedBall _ _
  have hK_32_U_out : K_32 ⊆ U_out := closedBall_subset_ball (by linarith)
  have hU_mid_K_32 : U_mid ⊆ K_32 := ball_subset_closedBall
  have hU_mid_U_out : U_mid ⊆ U_out := hU_mid_K_32.trans hK_32_U_out
  have hK_in_U_mid : K_in ⊆ U_mid := closedBall_subset_ball (by linarith)
  have hK_in_comp : IsCompact K_in := isCompact_closedBall _ _
  
  have hbx_cd : ContDiffOn ℝ m (fun p : Parameters n × ℝ => (p.1, cfg_sec cfg p.2)) U_out :=
    (contDiff_fst.prodMk ((contDiff_gcSection _ _).comp contDiff_snd)).of_le hle_m_top |>.contDiffOn
  have hτ_jet_U_out : TendstoJet (𝓝 F₀) m U_out τ_ret (τ_ret F₀) :=
    tendstoJet_mono_set hU_out_K_mid (hτ_jet_all m K_mid hK_mid_comp hK_mid_U_big)
  have hgraph_jet : TendstoJet (𝓝 F₀) m U_out
      (fun G p => ((p.1, cfg_sec cfg p.2), τ_ret G p))
      (fun p => ((p.1, cfg_sec cfg p.2), τ_ret F₀ p)) :=
    tendstoJet_prodMk isOpen_ball Subset.rfl
      (Eventually.of_forall fun _ => hbx_cd)
      (by filter_upwards [hgood_ev] with G hG; exact hG.1.of_le hle_m_top)
      hbx_cd (hgood_F₀.1.of_le hle_m_top)
      (tendstoJet_const _ m U_out _) hτ_jet_U_out
  have hpt_jet_K32 : TendstoJet (𝓝 F₀) m K_32
      (fun G p => shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p))
      (fun p => shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, τ_ret F₀ p)) :=
    tendstoJet_comp_proper
      (f := fun G p => ((p.1, cfg_sec cfg p.2), τ_ret G p))
      (f₀ := fun p => ((p.1, cfg_sec cfg p.2), τ_ret F₀ p))
      (g := fun G r => shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (r.1.1, r.1.2, r.2))
      (g₀ := fun r => shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (r.1.1, r.1.2, r.2))
      hK_32_comp isOpen_ball hK_32_U_out
      (hK_bx_comp.prod isCompact_Icc) isOpen_univ (subset_univ _)
      (by filter_upwards [hgood_ev] with G hG
          exact hbx_cd.prodMk (hG.1.of_le hle_m_top))
      (hbx_cd.prodMk (hgood_F₀.1.of_le hle_m_top))
      (Eventually.of_forall fun G =>
        (((contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U G).comp
          ((contDiff_fst.comp contDiff_fst).prodMk
            ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))).of_le hle_m_top).contDiffOn)
      ((((contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).comp
          ((contDiff_fst.comp contDiff_fst).prodMk
            ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))).of_le hle_m_top).contDiffOn)
      (by
        rw [interior_prod_eq, interior_prod_eq,
          interior_closedBall _ (mul_pos two_pos hcfg.r_pos).ne',
          interior_closedBall _ (by norm_num : (2 : ℝ) ≠ 0), interior_Icc]
        rintro _ ⟨p, hp, rfl⟩
        have hp_out := hK_32_U_out hp
        have hp_box := hU_out_box hp_out
        have hτ_ioo := (hgood_F₀.2.2 p hp_out).1
        refine ⟨⟨Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hp_box.1) (by linarith [hcfg.r_pos])),
          ?_⟩, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          change ‖cfg_sec cfg p.2‖ < 2
          dsimp [cfg_sec]
          rw [(gcSection_props hf p.2).1]
          norm_num
        · dsimp [T_bound]
          exact ⟨by linarith [hτ_ioo.1, le_abs_self T₀, neg_le_abs T₀],
            by linarith [hτ_ioo.2, le_abs_self T₀]⟩)
      hgraph_jet
      (tendstoJet_shellFlow_nhds hU hcfg.r_pos hcfg.ball_sub_U F₀ m hK_bx_comp hT_bound_pos)
  let eu_clm : Point →L[ℝ] ℝ := innerSL ℝ (cfg_eu cfg)
  have hpt_cd_ev : ∀ᶠ G in 𝓝 F₀,
      ContDiffOn ℝ m
        (fun p : Parameters n × ℝ =>
          shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p)) U_out := by
    filter_upwards [hgood_ev] with G hG
    exact (((contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U G).of_le hle_m_top).contDiffOn).comp
      (contDiff_fst.contDiffOn.prodMk
        ((((contDiff_gcSection _ _).comp contDiff_snd).of_le hle_m_top).contDiffOn.prodMk
          (hG.1.of_le hle_m_top)))
      (mapsTo_univ _ _)
  have hpt_cd_0 : ContDiffOn ℝ m
      (fun p : Parameters n × ℝ =>
        shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, τ_ret F₀ p)) U_out :=
    (((contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).of_le hle_m_top).contDiffOn).comp
      (contDiff_fst.contDiffOn.prodMk
        ((((contDiff_gcSection _ _).comp contDiff_snd).of_le hle_m_top).contDiffOn.prodMk
          (hgood_F₀.1.of_le hle_m_top)))
      (mapsTo_univ _ _)
  have heu_jet_U_mid : TendstoJet (𝓝 F₀) m U_mid
      (fun G p => eu_clm (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p)))
      (fun p => eu_clm (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, τ_ret F₀ p))) :=
    tendstoJet_mono_set hU_mid_K_32
      (tendstoJet_clm_postcomp isOpen_ball hK_32_U_out eu_clm hpt_cd_ev hpt_cd_0 hpt_jet_K32)
  have hu_jet_Kin : TendstoJet (𝓝 F₀) m K_in u_ret (u_ret F₀) :=
    tendstoJet_comp_proper
      (f := fun G p => eu_clm (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (p.1, cfg_sec cfg p.2, τ_ret G p)))
      (f₀ := fun p => eu_clm (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, τ_ret F₀ p)))
      (g := fun _ y => smoothArcsin y)
      (g₀ := smoothArcsin)
      hK_in_comp isOpen_ball hK_in_U_mid
      (isCompact_Icc (a := (-3 / 8 : ℝ)) (b := 3 / 8))
      (isOpen_Ioo (a := (-1 / 2 : ℝ)) (b := 1 / 2))
      (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (by filter_upwards [hpt_cd_ev] with G hG
          exact ((eu_clm.contDiff (n := m)).comp_contDiffOn hG).mono hU_mid_U_out)
      (((eu_clm.contDiff (n := m)).comp_contDiffOn hpt_cd_0).mono hU_mid_U_out)
      (Eventually.of_forall fun _ => contDiffOn_smoothArcsin.1.of_le hle_m_top)
      (contDiffOn_smoothArcsin.1.of_le hle_m_top)
      (by
        rw [interior_Icc]
        rintro _ ⟨p, hp, rfl⟩
        have hp_out := hU_mid_U_out (hK_in_U_mid hp)
        have hτ_ioo := (hgood_F₀.2.2 p hp_out).1
        have hd_q0 := hF₀_near p (hK_mid_U_big (hU_out_K_mid hp_out)) (τ_ret F₀ p) ⟨hτ_ioo.1.le, hτ_ioo.2.le⟩
        have hq_eu : ⟪cfg_eu cfg, cfg_q0 cfg⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₂
        let z_p := shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, τ_ret F₀ p)
        have heu_abs : |⟪cfg_eu cfg, z_p⟫| < 3 / 8 := by
          have hsub : ⟪cfg_eu cfg, z_p⟫ = ⟪cfg_eu cfg, z_p - cfg_q0 cfg⟫ := by simp [inner_sub_right, hq_eu]
          rw [hsub, ← Real.norm_eq_abs]
          calc ‖⟪cfg_eu cfg, z_p - cfg_q0 cfg⟫‖
            _ ≤ ‖cfg_eu cfg‖ * ‖z_p - cfg_q0 cfg‖ := norm_inner_le_norm _ _
            _ = dist z_p (cfg_q0 cfg) := by rw [hf.norm₂, one_mul, dist_eq_norm]
            _ < 2 * cfg_ru cfg := hd_q0
            _ ≤ 3 / 8 := by linarith [hcfg.ru_le]
        obtain ⟨h1, h2⟩ := abs_lt.mp heu_abs
        exact ⟨by dsimp [eu_clm]; linarith, by dsimp [eu_clm]; linarith⟩)
      heu_jet_U_mid (tendstoJet_const _ m _ smoothArcsin)
  have hsub_jet := tendstoJet_add isOpen_ball (hK_in_U_mid.trans hU_mid_U_out)
    (f := u_ret) (g := fun _ (p : Parameters n × ℝ) => -p.2)
    (f₀ := u_ret F₀) (g₀ := fun p : Parameters n × ℝ => -p.2)
    (by filter_upwards [hgood_ev] with G hG; exact hG.2.1.of_le hle_m_top)
    (Eventually.of_forall fun _ => contDiff_snd.neg.contDiffOn)
    (hgood_F₀.2.1.of_le hle_m_top)
    contDiff_snd.neg.contDiffOn
    hu_jet_Kin (tendstoJet_const _ m K_in _)
  exact tendstoJet_congr_eventually isOpen_ball (hK_in_U_mid.trans hU_mid_U_out)
    (Eventually.of_forall fun _ _ _ => (sub_eq_add_neg _ _).symm)
    (fun _ _ => (sub_eq_add_neg _ _).symm) hsub_jet

theorem isOpen_openSetOfConfig {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U)
    (cfg : Config n) :
    letI := smoothTopology n U
    IsOpen (openSetOfConfig U cfg) := by
  let _ := smoothTopology n U
  classical
  dsimp [openSetOfConfig]
  split_ifs with hcfg
  · rw [isOpen_iff_mem_nhds]
    intro F₀ hF₀
    by_cases hG₀ : Guard cfg F₀
    · have hbad₀ : BadSet cfg hcfg F₀ = ∅ := hF₀.resolve_left (not_not.mpr hG₀)
      let K_box : Set (Parameters n × ℝ × ℝ) :=
        closedBall (cfg_a cfg) (cfg_r cfg) ×ˢ
          (Icc (-cfg_ru cfg) (cfg_ru cfg) ×ˢ Icc (cfg_Tlo cfg) (cfg_Thi cfg))
      have hK_box_comp : IsCompact K_box :=
        (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
      
      let T_glob : ℝ := cfg_Thi cfg + 2 * cfg_tau_sep cfg + 1
      have hT_glob_pos : 0 < T_glob :=
        by have := hcfg.tau_sep_pos; have := hcfg.Tlo_gt; have := hcfg.Tlo_le_Thi; linarith
      let K_bx_glob : Set (Ambient n) :=
        closedBall (cfg_a cfg) (2 * cfg_r cfg) ×ˢ closedBall (0 : Point) 2
      have hK_bx_comp : IsCompact K_bx_glob :=
        (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      have hflow0_unif := tendstoJet_zero_iff.mp
        (tendstoJet_shellFlow_nhds hU hcfg.r_pos hcfg.ball_sub_U F₀ 0 hK_bx_comp hT_glob_pos)
      have hlocal : ∀ q : K_box,
          ∃ W : Set (Parameters n × ℝ × ℝ),
            IsOpen W ∧ (q : Parameters n × ℝ × ℝ) ∈ W ∧
            ∀ᶠ G in 𝓝 F₀, ∀ p ∈ W, p ∉ BadSet cfg hcfg G := by
        rintro ⟨⟨b₀, u₀, T₀⟩, hb₀, hu₀, hT₀⟩
        have hnot_bad : (b₀, u₀, T₀) ∉ BadSet cfg hcfg F₀ := by rw [hbad₀]; exact notMem_empty _
        
        by_cases hB1 : shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, T₀) =
            cfg_sec cfg u₀
        · 
          by_cases hB2 : ∀ t ∈ Icc (cfg_tau_sep cfg) (T₀ - cfg_tau_sep cfg),
              ∀ w ∈ Icc (-3 * cfg_ru cfg / 2) (3 * cfg_ru cfg / 2),
                cfg_dsep cfg ≤ dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, t))
                  (cfg_sec cfg w)
          · 
            have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (lt_trans (by positivity [hcfg.tau_sep_pos]) hcfg.Tlo_gt) hT₀.1
            obtain ⟨r_bu, τ_ret, u_ret, hr_bu_pos, _, hτ_at_0, _, ⟨hgood_F₀, hgood_ev⟩, hu_jet⟩ :=
              exists_local_return_chart hU hcfg hG₀ hb₀ hu₀ hT₀_pos hB1
            have hnot_B3 : ¬ (∀ m ≤ n + 1, iteratedDeriv m (fun w => u_ret F₀ (b₀, w) - w) u₀ = 0) := by
              intro hall_zero
              apply hnot_bad
              refine ⟨hb₀, hu₀, hT₀, hB1, hB2, fun w => τ_ret F₀ (b₀, w), fun w => u_ret F₀ (b₀, w), ?_⟩
              have h0_mem : (b₀, u₀) ∈ ball (b₀, u₀) (2 * r_bu) := mem_ball_self (by positivity)
              have hu_cd_at : ContDiffAt ℝ ∞ (fun w => u_ret F₀ (b₀, w)) u₀ :=
                (hgood_F₀.2.1.contDiffAt (isOpen_ball.mem_nhds h0_mem)).comp u₀
                  (contDiffAt_const.prodMk contDiffAt_id)
              have hτ_cont_at : ContinuousAt (fun w => τ_ret F₀ (b₀, w)) u₀ :=
                (hgood_F₀.1.continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem)).comp
                  (continuousAt_const.prodMk continuousAt_id)
              have hev_w : ∀ᶠ w in 𝓝 u₀, (b₀, w) ∈ ball (b₀, u₀) (2 * r_bu) :=
                (continuousAt_const.prodMk continuousAt_id).eventually (isOpen_ball.mem_nhds h0_mem)
              refine ⟨hu_cd_at.of_le (mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤)),
                hτ_cont_at, hτ_at_0, ?_, hall_zero⟩
              filter_upwards [hev_w] with w hw
              exact (hgood_F₀.2.2 (b₀, w) hw).2.2.1
            push Not at hnot_B3
            obtain ⟨m_star, hm_le, hm_ne⟩ := hnot_B3
            let c_jet : ℝ := ‖iteratedDeriv m_star (fun w => u_ret F₀ (b₀, w) - w) u₀‖
            have hc_jet_pos : 0 < c_jet := norm_pos_iff.mpr hm_ne
            
            let ΔF₀ : Parameters n × ℝ → ℝ := fun p => u_ret F₀ p - p.2
            have hΔF₀_cd : ContDiffOn ℝ ∞ ΔF₀ (ball (b₀, u₀) (2 * r_bu)) :=
              hgood_F₀.2.1.sub contDiff_snd.contDiffOn
            let eval_v : ((Parameters n × ℝ) [×m_star]→L[ℝ] ℝ) →L[ℝ] ℝ :=
              ContinuousMultilinearMap.apply ℝ (fun _ : Fin m_star => Parameters n × ℝ) ℝ
                (fun _ => ((0 : Parameters n), (1 : ℝ)))
            have hpart_cont : ContinuousOn
                (fun p => eval_v (iteratedFDeriv ℝ m_star ΔF₀ p)) (ball (b₀, u₀) (2 * r_bu)) := by
              have hc_within : ContinuousOn
                  (iteratedFDerivWithin ℝ m_star ΔF₀ (ball (b₀, u₀) (2 * r_bu)))
                  (ball (b₀, u₀) (2 * r_bu)) :=
                hΔF₀_cd.continuousOn_iteratedFDerivWithin (mod_cast le_top) isOpen_ball.uniqueDiffOn
              have hc_ifd : ContinuousOn (iteratedFDeriv ℝ m_star ΔF₀) (ball (b₀, u₀) (2 * r_bu)) :=
                hc_within.congr fun z hz =>
                  (iteratedFDerivWithin_of_isOpen m_star isOpen_ball hz).symm
              exact eval_v.continuous.comp_continuousOn hc_ifd
            have h0_mem_2 : (b₀, u₀) ∈ ball (b₀, u₀) (2 * r_bu) := mem_ball_self (by positivity)
            have hle_m_n1 : ((m_star : ℕ) : WithTop ℕ∞) ≤ (n + 1 : ℕ) := mod_cast hm_le
            have hle_n1_top : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤)
            have hval_0 : ‖eval_v (iteratedFDeriv ℝ m_star ΔF₀ (b₀, u₀))‖ = c_jet := by
              have hp_eq := partial_iteratedDeriv_eq isOpen_ball (hΔF₀_cd.of_le hle_n1_top) h0_mem_2 hm_le
              dsimp [eval_v, ΔF₀, c_jet]
              rw [← hp_eq]
            have hopen_jet : IsOpen { p ∈ ball (b₀, u₀) r_bu |
                2 * c_jet / 3 < ‖eval_v (iteratedFDeriv ℝ m_star ΔF₀ p)‖ } :=
              (hpart_cont.mono (ball_subset_ball (by linarith))).norm.isOpen_inter_preimage
                isOpen_ball isOpen_Ioi
            obtain ⟨r_in, hr_in_pos, hr_in_sub⟩ := Metric.isOpen_iff.mp hopen_jet (b₀, u₀)
              ⟨mem_ball_self hr_bu_pos, by rw [hval_0]; linarith⟩
            let W_q : Set (Parameters n × ℝ × ℝ) :=
              { p | (p.1, p.2.1) ∈ ball (b₀, u₀) r_in ∧
                    p.2.2 ∈ Ioo (T₀ - cfg_tau_sep cfg) (T₀ + cfg_tau_sep cfg) }
            have hW_q_open : IsOpen W_q := by
              have h1 : IsOpen { p : Parameters n × ℝ × ℝ | (p.1, p.2.1) ∈ ball (b₀, u₀) r_in } :=
                (isOpen_ball (x := (b₀, u₀)) (ε := r_in)).preimage
                  (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
              have h2 : IsOpen { p : Parameters n × ℝ × ℝ |
                  p.2.2 ∈ Ioo (T₀ - cfg_tau_sep cfg) (T₀ + cfg_tau_sep cfg) } :=
                isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
              exact h1.inter h2
            have hq_in_W : (b₀, u₀, T₀) ∈ W_q :=
              ⟨mem_ball_self hr_in_pos, ⟨by linarith [hcfg.tau_sep_pos], by linarith [hcfg.tau_sep_pos]⟩⟩
            refine ⟨W_q, hW_q_open, hq_in_W, ?_⟩
            have hjet_m := (hu_jet (n + 1)) m_star hm_le
            filter_upwards [hgood_ev,
              Metric.tendstoUniformlyOn_iff.mp hjet_m (c_jet / 3) (by positivity)]
              with G hG hG_jet ⟨b, u, T⟩ ⟨hbu_in, hT_in⟩ hbad_G
            obtain ⟨_, hu_m_bad, _, _, _, τ_loc, u_loc, hu_loc_cd, hτ_loc_cont, hτ_loc_u, hev_loc, hjet_zero⟩ := hbad_G
            have hbu_rbu : (b, u) ∈ ball (b₀, u₀) r_bu := (hr_in_sub hbu_in).1
            have hbu_2r : (b, u) ∈ ball (b₀, u₀) (2 * r_bu) := ball_subset_ball (by linarith) hbu_rbu
            
            have hu_loc_u : u_loc u = u :=
              sub_eq_zero.mp (by simpa using hjet_zero 0 (Nat.zero_le _))
            have hu_loc_cont : ContinuousAt u_loc u :=
              (hu_loc_cd.of_le (by norm_cast)).continuousAt
            have hev_bw : ∀ᶠ w in 𝓝 u, (b, w) ∈ ball (b₀, u₀) (2 * r_bu) :=
              (continuousAt_const.prodMk continuousAt_id).eventually (isOpen_ball.mem_nhds hbu_2r)
            have hev_τ : ∀ᶠ w in 𝓝 u, τ_loc w ∈ Ioo (T₀ - cfg_tau_sep cfg) (T₀ + cfg_tau_sep cfg) :=
              hτ_loc_cont.eventually (by rw [hτ_loc_u]; exact isOpen_Ioo.mem_nhds hT_in)
            have hev_uloc : ∀ᶠ w in 𝓝 u, |u_loc w| < 1 := by
              have hu_lt1 : |u_loc u| < 1 := by
                rw [hu_loc_u]
                have hu_in_icc : u ∈ Icc (-cfg_ru cfg) (cfg_ru cfg) := hu_m_bad
                exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hu_in_icc.1], hu_in_icc.2⟩) (by linarith [hcfg.ru_le])
              exact (continuous_abs.continuousAt.comp hu_loc_cont).eventually (Iio_mem_nhds hu_lt1)
            have heq_uloc : u_loc =ᶠ[𝓝 u] fun w => u_ret G (b, w) := by
              filter_upwards [hev_loc, hev_bw, hev_τ, hev_uloc] with w hloc_eq hbw hτw hulw
              have hG_sp := hG.2.2 (b, w) hbw
              have hev_z : ⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G
                  (b, cfg_sec cfg w, τ_loc w)⟫ = 0 := by
                rw [hloc_eq]
                exact (gcSection_props hcfg.frame (u_loc w)).2.2.1
              have hτ_eq : τ_loc w = τ_ret G (b, w) :=
                hG_sp.2.2.2 (τ_loc w) ⟨hτw.1.le, hτw.2.le⟩ hev_z
              rw [hτ_eq, hG_sp.2.2.1] at hloc_eq
              have hpi : 3 < Real.pi := Real.pi_gt_three
              exact (gcSection_injOn hcfg.frame
                ⟨by linarith [(abs_lt.mp hG_sp.2.1).1], by linarith [(abs_lt.mp hG_sp.2.1).2]⟩
                ⟨by linarith [(abs_lt.mp hulw).1], by linarith [(abs_lt.mp hulw).2]⟩ hloc_eq).symm
            have heq_sub : (fun w => u_loc w - w) =ᶠ[𝓝 u] (fun w => u_ret G (b, w) - w) := by
              filter_upwards [heq_uloc] with w hw; rw [hw]
            have hderiv_G_zero : iteratedDeriv m_star (fun w => u_ret G (b, w) - w) u = 0 := by
              have hcongr : iteratedDeriv m_star (fun w => u_loc w - w) u =
                  iteratedDeriv m_star (fun w => u_ret G (b, w) - w) u := by
                rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
                  (Filter.EventuallyEq.iteratedFDeriv ℝ heq_sub m_star).eq_of_nhds]
              rw [← hcongr]
              exact hjet_zero m_star hm_le
            
            have hnorm_F₀_gt : 2 * c_jet / 3 < ‖iteratedDeriv m_star (fun w => u_ret F₀ (b, w) - w) u‖ := by
              have hgt := (hr_in_sub hbu_in).2
              have hp_eq := partial_iteratedDeriv_eq isOpen_ball (hΔF₀_cd.of_le hle_n1_top) hbu_2r hm_le
              dsimp [eval_v, ΔF₀] at hgt
              rwa [← hp_eq] at hgt
            have hdiff_le := norm_partial_iteratedDeriv_sub_le isOpen_ball
              (hΔF₀_cd.of_le hle_n1_top)
              ((hG.2.1.sub contDiff_snd.contDiffOn).of_le hle_n1_top)
              hbu_2r hm_le
            have hjet_lt : ‖iteratedFDeriv ℝ m_star ΔF₀ (b, u) -
                iteratedFDeriv ℝ m_star (fun p => u_ret G p - p.2) (b, u)‖ < c_jet / 3 := by
              simpa [dist_eq_norm, ΔF₀] using hG_jet (b, u) (ball_subset_closedBall hbu_rbu)
            dsimp [ΔF₀] at hdiff_le hjet_lt
            rw [hderiv_G_zero, sub_zero] at hdiff_le
            simp only [Real.norm_eq_abs] at hnorm_F₀_gt hdiff_le
            linarith
          · 
            push Not at hB2
            obtain ⟨t₀, ht₀_mem, w₀, hw₀_mem, hd_lt⟩ := hB2
            let η : ℝ := (cfg_dsep cfg -
              dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, t₀))
                (cfg_sec cfg w₀)) / 2
            have hη_pos : 0 < η := half_pos (sub_pos.mpr hd_lt)
            let t_cl : ℝ → ℝ := fun T => max (cfg_tau_sep cfg) (min t₀ (T - cfg_tau_sep cfg))
            have ht_cl_cont : Continuous t_cl :=
              continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
            have ht_cl_T0 : t_cl T₀ = t₀ := by
              dsimp [t_cl]
              rw [min_eq_left ht₀_mem.2, max_eq_right ht₀_mem.1]
            have hf_cont : Continuous (fun p : Parameters n × ℝ × ℝ =>
                dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2.1, t_cl p.2.2))
                  (cfg_sec cfg w₀)) :=
              ((contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).continuous.comp
                (continuous_fst.prodMk
                  (((contDiff_gcSection _ _).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
                    (ht_cl_cont.comp (continuous_snd.comp continuous_snd))))).dist continuous_const
            let W_q : Set (Parameters n × ℝ × ℝ) :=
              { p | dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀
                      (p.1, cfg_sec cfg p.2.1, t_cl p.2.2)) (cfg_sec cfg w₀) < cfg_dsep cfg - η }
            have hW_q_open : IsOpen W_q := isOpen_lt hf_cont continuous_const
            have hq_in_W : (b₀, u₀, T₀) ∈ W_q := by
              dsimp [W_q]
              rw [ht_cl_T0]
              dsimp [η]
              linarith
            refine ⟨W_q, hW_q_open, hq_in_W, ?_⟩
            filter_upwards [Metric.tendstoUniformlyOn_iff.mp hflow0_unif (η / 2) (half_pos hη_pos)]
              with G hfl0 ⟨b, u, T⟩ hW_mem hbad_G
            obtain ⟨hb_m, _, hT_m, _, hB2_G, _⟩ := hbad_G
            have ht_cl_mem : t_cl T ∈ Icc (cfg_tau_sep cfg) (T - cfg_tau_sep cfg) := by
              dsimp [t_cl]
              have hle_T : cfg_tau_sep cfg ≤ T - cfg_tau_sep cfg := by
                have := hcfg.Tlo_gt; linarith [hT_m.1, hcfg.tau_sep_pos]
              exact ⟨le_max_left _ _, max_le hle_T (min_le_right _ _)⟩
            have hmem_glob : ((b, cfg_sec cfg u), t_cl T) ∈ K_bx_glob ×ˢ Icc (-T_glob) T_glob := by
              refine ⟨⟨closedBall_subset_closedBall (by linarith [hcfg.r_pos]) hb_m, ?_⟩, ?_⟩
              · rw [Metric.mem_closedBall, dist_zero_right]
                change ‖cfg_sec cfg u‖ ≤ 2
                dsimp [cfg_sec]
                rw [(gcSection_props hcfg.frame u).1]
                norm_num
              · dsimp [T_glob]
                exact ⟨by linarith [ht_cl_mem.1, hT_glob_pos, hcfg.tau_sep_pos],
                  by linarith [ht_cl_mem.2, hT_m.2, hcfg.tau_sep_pos]⟩
            have hd_fl := hfl0 ((b, cfg_sec cfg u), t_cl T) hmem_glob
            have hd_B2 := hB2_G (t_cl T) ht_cl_mem w₀ hw₀_mem
            have hd_tri := dist_triangle
              (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (b, cfg_sec cfg u, t_cl T))
              (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg u, t_cl T))
              (cfg_sec cfg w₀)
            rw [dist_comm] at hd_fl
            dsimp [W_q] at hW_mem
            linarith
        · 
          let d₀ : ℝ := dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, T₀))
            (cfg_sec cfg u₀)
          have hd₀_pos : 0 < d₀ := dist_pos.mpr hB1
          have hf_cont : Continuous (fun p : Parameters n × ℝ × ℝ =>
              dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2.1, p.2.2))
                (cfg_sec cfg p.2.1)) :=
            ((contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).continuous.comp
              (continuous_fst.prodMk
                (((contDiff_gcSection _ _).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
                  (continuous_snd.comp continuous_snd)))).dist
              ((contDiff_gcSection _ _).continuous.comp (continuous_fst.comp continuous_snd))
          let W_q : Set (Parameters n × ℝ × ℝ) :=
            { p | d₀ / 2 < dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀
                    (p.1, cfg_sec cfg p.2.1, p.2.2)) (cfg_sec cfg p.2.1) }
          have hW_q_open : IsOpen W_q := isOpen_lt continuous_const hf_cont
          have hq_in_W : (b₀, u₀, T₀) ∈ W_q := by dsimp [W_q, d₀]; linarith
          refine ⟨W_q, hW_q_open, hq_in_W, ?_⟩
          filter_upwards [Metric.tendstoUniformlyOn_iff.mp hflow0_unif (d₀ / 4) (by positivity)]
            with G hfl0 ⟨b, u, T⟩ hW_mem hbad_G
          obtain ⟨hb_m, _, hT_m, hB1_G, _⟩ := hbad_G
          have hmem_glob : ((b, cfg_sec cfg u), T) ∈ K_bx_glob ×ˢ Icc (-T_glob) T_glob := by
            refine ⟨⟨closedBall_subset_closedBall (by linarith [hcfg.r_pos]) hb_m, ?_⟩, ?_⟩
            · rw [Metric.mem_closedBall, dist_zero_right]
              change ‖cfg_sec cfg u‖ ≤ 2
              dsimp [cfg_sec]
              rw [(gcSection_props hcfg.frame u).1]
              norm_num
            · dsimp [T_glob]
              have hT_pos : 0 < T := lt_of_lt_of_le (lt_trans (by positivity [hcfg.tau_sep_pos]) hcfg.Tlo_gt) hT_m.1
              exact ⟨by linarith, by linarith [hT_m.2, hcfg.tau_sep_pos]⟩
          have hd_fl := hfl0 ((b, cfg_sec cfg u), T) hmem_glob
          have hd_fl' : dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg u, T))
              (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (b, cfg_sec cfg u, T)) < d₀ / 4 := hd_fl
          have hB1_G' : shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos G (b, cfg_sec cfg u, T) = cfg_sec cfg u := hB1_G
          rw [hB1_G'] at hd_fl'
          dsimp [W_q] at hW_mem
          linarith
      choose W_q hWq_open hWq_mem hWq_ev using hlocal
      obtain ⟨J, hJ_cov⟩ := hK_box_comp.elim_finite_subcover W_q hWq_open
        fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hWq_mem ⟨q, hq⟩⟩
      have hev_fin : ∀ S : Finset K_box,
          ∀ᶠ G in 𝓝 F₀, ∀ i ∈ S, ∀ p ∈ W_q i, p ∉ BadSet cfg hcfg G := by
        intro S
        induction S using Finset.induction_on with
        | empty => exact Eventually.of_forall fun _ _ hi => False.elim (Finset.notMem_empty _ hi)
        | insert i₀ s _ ih =>
          filter_upwards [hWq_ev i₀, ih] with G hi₀ hs i hi
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact hi₀
          · exact hs i his
      have hev_all := hev_fin J
      filter_upwards [hev_all] with G hG
      refine Or.inr (eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
      have hp_box : p ∈ K_box := ⟨hp.1, hp.2.1, hp.2.2.1⟩
      obtain ⟨i, hiJ, hpW⟩ := mem_iUnion₂.mp (hJ_cov hp_box)
      exact hG i hiJ p hpW hp
    · 
      dsimp [Guard] at hG₀
      push Not at hG₀
      by_cases h1 : ∃ b ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2),
          ∃ z ∈ closedBall (cfg_q0 cfg) (4 * cfg_ru cfg),
            ⟪cfg_ev cfg, F₀.field (b, z)⟫ < cfg_c cfg
      · obtain ⟨b₀, hb₀, z₀, hz₀, hlt⟩ := h1
        let ε : ℝ := (cfg_c cfg - ⟪cfg_ev cfg, F₀.field (b₀, z₀)⟫) / 2
        have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
        have hK_sub : ({(b₀, z₀)} : Set (Ambient n)) ⊆ parameterRegion U := by
          intro p hp
          rw [mem_singleton_iff.mp hp]
          exact hcfg.ball_sub_U (closedBall_subset_closedBall (by linarith [hcfg.r_pos]) hb₀)
        let W_open := { G : Family n U | ∀ j ≤ 0, ∀ z ∈ ({(b₀, z₀)} : Set (Ambient n)),
          ‖iteratedFDeriv ℝ j F₀.field z - iteratedFDeriv ℝ j G.field z‖ < ε }
        have hW_open : IsOpen W_open :=
          smoothTopology_ball_isOpen hU F₀ isCompact_singleton hK_sub 0 hε
        have hF₀_W : F₀ ∈ W_open := fun _ _ _ _ => by simpa using hε
        filter_upwards [hW_open.mem_nhds hF₀_W] with G hG
        refine Or.inl fun hGG => ?_
        have h0 := hG 0 le_rfl (b₀, z₀) (mem_singleton _)
        have hsub_eq : iteratedFDeriv ℝ 0 F₀.field (b₀, z₀) - iteratedFDeriv ℝ 0 G.field (b₀, z₀) =
            (continuousMultilinearCurryFin0 ℝ (Ambient n) Point).symm
              (F₀.field (b₀, z₀) - G.field (b₀, z₀)) := by
          ext; simp [iteratedFDeriv_zero_eq_comp]
        rw [hsub_eq, LinearIsometryEquiv.norm_map] at h0
        have hinner_diff : |⟪cfg_ev cfg, F₀.field (b₀, z₀)⟫ - ⟪cfg_ev cfg, G.field (b₀, z₀)⟫| ≤
            ‖F₀.field (b₀, z₀) - G.field (b₀, z₀)‖ := by
          rw [← inner_sub_right, ← Real.norm_eq_abs]
          calc ‖⟪cfg_ev cfg, F₀.field (b₀, z₀) - G.field (b₀, z₀)⟫‖
            _ ≤ ‖cfg_ev cfg‖ * ‖F₀.field (b₀, z₀) - G.field (b₀, z₀)‖ := norm_inner_le_norm _ _
            _ = ‖F₀.field (b₀, z₀) - G.field (b₀, z₀)‖ := by rw [hcfg.frame.norm₁, one_mul]
        have hge := hGG.1 b₀ hb₀ z₀ hz₀
        have hle_diff := (abs_le.mp (le_trans hinner_diff h0.le)).1
        dsimp [ε] at hle_diff
        linarith
      · push Not at h1
        obtain ⟨b₀, hb₀, z₀, hz₀, hgt⟩ := hG₀ h1
        let ε : ℝ := (‖F₀.field (b₀, z₀)‖ - cfg_M cfg) / 2
        have hε : 0 < ε := half_pos (sub_pos.mpr hgt)
        have hK_sub : ({(b₀, z₀)} : Set (Ambient n)) ⊆ parameterRegion U := by
          intro p hp
          rw [mem_singleton_iff.mp hp]
          exact hcfg.ball_sub_U (closedBall_subset_closedBall (by linarith [hcfg.r_pos]) hb₀)
        let W_open := { G : Family n U | ∀ j ≤ 0, ∀ z ∈ ({(b₀, z₀)} : Set (Ambient n)),
          ‖iteratedFDeriv ℝ j F₀.field z - iteratedFDeriv ℝ j G.field z‖ < ε }
        have hW_open : IsOpen W_open :=
          smoothTopology_ball_isOpen hU F₀ isCompact_singleton hK_sub 0 hε
        have hF₀_W : F₀ ∈ W_open := fun _ _ _ _ => by simpa using hε
        filter_upwards [hW_open.mem_nhds hF₀_W] with G hG
        refine Or.inl fun hGG => ?_
        have h0 := hG 0 le_rfl (b₀, z₀) (mem_singleton _)
        have hsub_eq : iteratedFDeriv ℝ 0 F₀.field (b₀, z₀) - iteratedFDeriv ℝ 0 G.field (b₀, z₀) =
            (continuousMultilinearCurryFin0 ℝ (Ambient n) Point).symm
              (F₀.field (b₀, z₀) - G.field (b₀, z₀)) := by
          ext; simp [iteratedFDeriv_zero_eq_comp]
        rw [hsub_eq, LinearIsometryEquiv.norm_map] at h0
        have hle := hGG.2 b₀ hb₀ z₀ hz₀
        have htri := norm_le_insert' (F₀.field (b₀, z₀)) (G.field (b₀, z₀))
        dsimp [ε] at h0
        linarith
  · exact isOpen_univ

def flowboxMap {n : ℕ} {U : Set (Parameters n)} (cfg : Config n) (hcfg : ValidConfig U cfg)
    (F₀ : Family n U) (p : Parameters n × ℝ × ℝ) : Point :=
  shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2.1, p.2.2)

lemma contDiff_flowboxMap {n : ℕ} {U : Set (Parameters n)} (cfg : Config n)
    (hcfg : ValidConfig U cfg) (F₀ : Family n U) :
    ContDiff ℝ ∞ (flowboxMap cfg hcfg F₀) :=
  (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).comp
    (contDiff_fst.prodMk
      (((contDiff_gcSection _ _).comp (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)))

def dFlowbox_dw {n : ℕ} {U : Set (Parameters n)} (cfg : Config n) (hcfg : ValidConfig U cfg)
    (F₀ : Family n U) (p : Parameters n × ℝ × ℝ) : Point :=
  fderiv ℝ (flowboxMap cfg hcfg F₀) p ((0 : Parameters n), ((1 : ℝ), (0 : ℝ)))

lemma contDiff_dFlowbox_dw {n : ℕ} {U : Set (Parameters n)} (cfg : Config n)
    (hcfg : ValidConfig U cfg) (F₀ : Family n U) :
    ContDiff ℝ ∞ (dFlowbox_dw cfg hcfg F₀) := by
  let evCLM : ((Parameters n × ℝ × ℝ) →L[ℝ] Point) →L[ℝ] Point :=
    ContinuousLinearMap.apply ℝ Point ((0 : Parameters n), ((1 : ℝ), (0 : ℝ)))
  have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ (flowboxMap cfg hcfg F₀)) :=
    contDiff_infty.mpr fun k =>
      contDiffOn_univ.mp
        ((((contDiff_infty.mp (contDiff_flowboxMap cfg hcfg F₀) (k + 1)).contDiffOn).fderiv_of_isOpen
          isOpen_univ (by norm_cast)))
  exact evCLM.contDiff.comp hfd_cd

lemma flowboxMap_norm_one {n : ℕ} {U : Set (Parameters n)} (cfg : Config n)
    (hcfg : ValidConfig U cfg) (F₀ : Family n U) (p : Parameters n × ℝ × ℝ) :
    ‖flowboxMap cfg hcfg F₀ p‖ = 1 :=
  (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U F₀ p.1 (cfg_sec cfg p.2.1) p.2.2).trans
    (gcSection_props hcfg.frame p.2.1).1

lemma inner_flowboxMap_dFlowbox_dw {n : ℕ} {U : Set (Parameters n)} (cfg : Config n)
    (hcfg : ValidConfig U cfg) (F₀ : Family n U) (p : Parameters n × ℝ × ℝ) :
    ⟪flowboxMap cfg hcfg F₀ p, dFlowbox_dw cfg hcfg F₀ p⟫ = 0 := by
  let b := p.1
  let w := p.2.1
  let t := p.2.2
  have hp_eq : p = (b, (w, t)) := rfl
  let γ : ℝ → Point := fun s => flowboxMap cfg hcfg F₀ (b, (s, t))
  have hγ_deriv : HasDerivAt γ (dFlowbox_dw cfg hcfg F₀ p) w := by
    have h1 : HasDerivAt (fun s : ℝ => (b, (s, t))) ((0 : Parameters n), ((1 : ℝ), (0 : ℝ))) w :=
      (hasDerivAt_const w b).prodMk ((hasDerivAt_id w).prodMk (hasDerivAt_const w t))
    have h2 := ((contDiff_flowboxMap cfg hcfg F₀).differentiable (by simp) (b, (w, t))).hasFDerivAt
    exact h2.comp_hasDerivAt w h1
  have hsq_deriv : HasDerivAt (fun s => ⟪γ s, γ s⟫)
      (⟪γ w, dFlowbox_dw cfg hcfg F₀ p⟫ + ⟪dFlowbox_dw cfg hcfg F₀ p, γ w⟫) w :=
    hγ_deriv.inner ℝ hγ_deriv
  have hsq_const : (fun s => ⟪γ s, γ s⟫) = fun _ => (1 : ℝ) := by
    funext s
    rw [real_inner_self_eq_norm_sq, flowboxMap_norm_one]
    norm_num
  have hzero : ⟪γ w, dFlowbox_dw cfg hcfg F₀ p⟫ + ⟪dFlowbox_dw cfg hcfg F₀ p, γ w⟫ = 0 := by
    have hd0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 w := hasDerivAt_const w 1
    rw [← hsq_const] at hd0
    exact hsq_deriv.unique hd0
  have hcomm : ⟪dFlowbox_dw cfg hcfg F₀ p, γ w⟫ = ⟪γ w, dFlowbox_dw cfg hcfg F₀ p⟫ :=
    real_inner_comm _ _
  change ⟪γ w, dFlowbox_dw cfg hcfg F₀ p⟫ = 0
  linarith

lemma hasDerivAt_flowboxMap_curve {n : ℕ} {U : Set (Parameters n)} (cfg : Config n)
    (hcfg : ValidConfig U cfg) (F₀ : Family n U)
    {b : Parameters n} (hb : b ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2))
    (τ_kick u : ℝ) (α : KickSpace n) (t : ℝ) :
    let w_fn : ℝ → ℝ := fun s => u + kickRamp τ_kick s * kickPoly α u
    HasDerivAt (fun s => flowboxMap cfg hcfg F₀ (b, (w_fn s, s)))
      (F₀.field (b, flowboxMap cfg hcfg F₀ (b, (w_fn t, t))) +
        (deriv (kickRamp τ_kick) t * kickPoly α u) • dFlowbox_dw cfg hcfg F₀ (b, (w_fn t, t))) t := by
  intro w_fn
  let c_vel : ℝ := deriv (kickRamp τ_kick) t * kickPoly α u
  have hw_d : HasDerivAt w_fn c_vel t := by
    have hr_d : HasDerivAt (kickRamp τ_kick) (deriv (kickRamp τ_kick) t) t :=
      ((contDiff_kickRamp τ_kick).differentiable (by simp) t).hasDerivAt
    exact ((hr_d.mul_const (kickPoly α u)).const_add u)
  have hpath_d : HasDerivAt (fun s : ℝ => (b, (w_fn s, s)))
      ((0 : Parameters n), (c_vel, (1 : ℝ))) t :=
    (hasDerivAt_const t b).prodMk (hw_d.prodMk (hasDerivAt_id t))
  let p₀ : Parameters n × ℝ × ℝ := (b, (w_fn t, t))
  have hΨ_fd := ((contDiff_flowboxMap cfg hcfg F₀).differentiable (by simp) p₀).hasFDerivAt
  have hcomp := hΨ_fd.comp_hasDerivAt t hpath_d
  
  have ht_only_1 : HasDerivAt (fun s : ℝ => flowboxMap cfg hcfg F₀ (b, (w_fn t, s)))
      (fderiv ℝ (flowboxMap cfg hcfg F₀) p₀ ((0 : Parameters n), ((0 : ℝ), (1 : ℝ)))) t := by
    have hh : HasDerivAt (fun s : ℝ => (b, (w_fn t, s))) ((0 : Parameters n), ((0 : ℝ), (1 : ℝ))) t :=
      (hasDerivAt_const t b).prodMk ((hasDerivAt_const t (w_fn t)).prodMk (hasDerivAt_id t))
    exact hΨ_fd.comp_hasDerivAt t hh
  have ht_only_2 : HasDerivAt (fun s : ℝ => flowboxMap cfg hcfg F₀ (b, (w_fn t, s)))
      (F₀.field (b, flowboxMap cfg hcfg F₀ p₀)) t := by
    have hd := hasDerivAt_shellFlow_time hcfg.r_pos hcfg.ball_sub_U F₀ b (cfg_sec cfg (w_fn t)) t
    have hn1 : ‖flowboxMap cfg hcfg F₀ p₀‖ = 1 := flowboxMap_norm_one cfg hcfg F₀ p₀
    change HasDerivAt _ (shellField _ _ hcfg.r_pos F₀ (b, flowboxMap cfg hcfg F₀ p₀)) t at hd
    rwa [shellField_eq_on_sphere hcfg.r_pos hcfg.ball_sub_U F₀ hb hn1] at hd
  have hdt_eq : fderiv ℝ (flowboxMap cfg hcfg F₀) p₀ ((0 : Parameters n), ((0 : ℝ), (1 : ℝ))) =
      F₀.field (b, flowboxMap cfg hcfg F₀ p₀) :=
    ht_only_1.unique ht_only_2
  have hvec_split : ((0 : Parameters n), (c_vel, (1 : ℝ))) =
      ((0 : Parameters n), ((0 : ℝ), (1 : ℝ))) + c_vel • ((0 : Parameters n), ((1 : ℝ), (0 : ℝ))) := by
    ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [hvec_split, map_add, map_smul, hdt_eq]
  rfl

lemma measure_zero_kickChart {n : ℕ} (μ₁ : Measure (Parameters n × ℝ))
    [μ₁.IsAddHaarMeasure] [SFinite μ₁]
    {V_bu : Set (Parameters n × ℝ)} {Φ : Parameters n × ℝ → KickSpace n}
    (hcd : ContDiffOn ℝ ∞ Φ V_bu) :
    (μ₁.prod (volume : Measure ℝ)) (Φ '' V_bu) = 0 := by
  let μ : Measure (KickSpace n) := μ₁.prod (volume : Measure ℝ)
  have : μ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let S : Set (KickSpace n) := V_bu ×ˢ ({0} : Set ℝ)
  let Φ_ext : KickSpace n → KickSpace n := fun p => Φ p.1
  have himg : Φ '' V_bu = Φ_ext '' S := by
    ext α
    constructor
    · rintro ⟨bu, hbu, rfl⟩
      exact ⟨(bu, 0), ⟨hbu, rfl⟩, rfl⟩
    · rintro ⟨⟨bu, _⟩, ⟨hbu, _⟩, rfl⟩
      exact ⟨bu, hbu, rfl⟩
  have hdiff : DifferentiableOn ℝ Φ_ext S := by
    have hcd_ext : ContDiffOn ℝ ∞ Φ_ext (V_bu ×ˢ univ) :=
      hcd.comp contDiff_fst.contDiffOn fun p hp => hp.1
    exact ((hcd_ext.differentiableOn (by simp)).mono fun p hp => ⟨hp.1, trivial⟩)
  have hvol0 : μ S = 0 := by
    dsimp [μ, S]
    rw [Measure.prod_prod]
    simp
  rw [himg]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hdiff hvol0

lemma globalFlow_eq_on_closed_interval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) {γ : ℝ → E} {t₀ T : ℝ} (_ : t₀ ≤ T)
    (h : ∀ t ∈ Icc t₀ T, HasDerivAt γ (V (γ t)) t) :
    ∀ t ∈ Icc t₀ T, γ t = globalFlow V (γ t₀, t - t₀) :=
  globalFlow_eq_of_sol_Icc_right hV (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)

set_option maxHeartbeats 2000000 in
theorem dense_openSetOfConfig {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U)
    (cfg : Config n) :
    letI := smoothTopology n U
    Dense (openSetOfConfig U cfg) := by
  let _ := smoothTopology n U
  rw [dense_iff_inter_open]
  intro W_nhds hW_open hW_ne
  obtain ⟨F₀, hF₀_W⟩ := hW_ne
  classical
  dsimp [openSetOfConfig]
  split_ifs with hcfg
  · by_cases hG₀ : Guard cfg F₀
    · 
      have hf := hcfg.frame
      let τ_sep := cfg_tau_sep cfg
      have hτ_sep : 0 < τ_sep := hcfg.tau_sep_pos
      let τ_kick : ℝ := min (τ_sep / 2) (cfg_dsep cfg / (2 * cfg_M cfg))
      have hτ_kick_pos : 0 < τ_kick :=
        lt_min (half_pos hτ_sep) (div_pos hcfg.dsep_pos (mul_pos two_pos hcfg.M_pos))
      have hτ_kick_le_sep : τ_kick ≤ τ_sep / 2 := min_le_left _ _
      have hτ_kick_M_le : cfg_M cfg * τ_kick ≤ cfg_dsep cfg / 2 := by
        have hle := min_le_right (τ_sep / 2) (cfg_dsep cfg / (2 * cfg_M cfg))
        have hMp := hcfg.M_pos
        calc cfg_M cfg * τ_kick
          _ ≤ cfg_M cfg * (cfg_dsep cfg / (2 * cfg_M cfg)) :=
            mul_le_mul_of_nonneg_left hle hMp.le
          _ = cfg_dsep cfg / 2 := by field_simp [hMp.ne']
      
      let unitProj : Point → Point := fun z => ‖z‖⁻¹ • z
      have hunit_cd : ContDiffOn ℝ ∞ unitProj { z : Point | (1 : ℝ) / 2 < ‖z‖ } := by
        have hnorm_cd : ContDiffOn ℝ ∞ (fun z : Point => ‖z‖) { z : Point | (1 : ℝ) / 2 < ‖z‖ } := by
          intro z hz
          have hne : z ≠ 0 := by
            intro h0; have hh : (1 : ℝ) / 2 < ‖z‖ := hz; rw [h0, norm_zero] at hh; norm_num at hh
          exact (contDiffAt_norm ℝ hne).contDiffWithinAt
        exact (hnorm_cd.inv fun z hz => by dsimp at hz; linarith).smul contDiffOn_id
      let W_fb_box : Set (Ambient n × ℝ) := { q | (1 : ℝ) / 2 < ‖q.1.2‖ }
      have hW_fb_open : IsOpen W_fb_box :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp continuous_fst))
      let H_fb : Ambient n × ℝ → ℝ := fun q =>
        -⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀
          (q.1.1, unitProj q.1.2, -q.2)⟫
      have hH_fb_cd : ContDiffOn ℝ ∞ H_fb W_fb_box := by
        have hu_comp : ContDiffOn ℝ ∞ (fun q : Ambient n × ℝ => unitProj q.1.2) W_fb_box :=
          hunit_cd.comp (contDiff_snd.comp contDiff_fst).contDiffOn fun q hq => hq
        have hsh_comp : ContDiffOn ℝ ∞
            (fun q : Ambient n × ℝ =>
              shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (q.1.1, unitProj q.1.2, -q.2))
            W_fb_box :=
          (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).contDiffOn.comp
            ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
              (hu_comp.prodMk contDiff_snd.neg.contDiffOn))
            (mapsTo_univ _ _)
        exact (contDiff_const.contDiffOn.inner ℝ hsh_comp).neg
      let V_fb : Set (Ambient n) :=
        { p : Ambient n |
          p.1 ∈ ball (cfg_a cfg) (11 * cfg_r cfg / 8) ∧
          ‖p.2‖ ∈ Ioo (3 / 4 : ℝ) (5 / 4) ∧
          unitProj p.2 ∈ ball (cfg_q0 cfg) (2 * cfg_ru cfg) ∧
          H_fb (p, -2 * τ_sep) < 0 ∧
          0 < H_fb (p, 2 * τ_sep) }
      have hV_fb_open : IsOpen V_fb := by
        let U_pos : Set (Ambient n) := { p | (1 : ℝ) / 2 < ‖p.2‖ }
        have hU_pos_open : IsOpen U_pos :=
          isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
        have hV_sub_pos : V_fb ⊆ U_pos := fun p hp => lt_trans (by norm_num) hp.2.1.1
        have hu_cont : ContinuousOn (fun p : Ambient n => unitProj p.2) U_pos :=
          hunit_cd.continuousOn.comp continuous_snd.continuousOn fun p hp => hp
        have hH_neg_cont : ContinuousOn (fun p : Ambient n => H_fb (p, -2 * τ_sep)) U_pos :=
          hH_fb_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun p hp => hp
        have hH_pos_cont : ContinuousOn (fun p : Ambient n => H_fb (p, 2 * τ_sep)) U_pos :=
          hH_fb_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun p hp => hp
        have h1 : IsOpen { p : Ambient n | p.1 ∈ ball (cfg_a cfg) (11 * cfg_r cfg / 8) ∧
            ‖p.2‖ ∈ Ioo (3 / 4 : ℝ) (5 / 4) } :=
          (isOpen_ball.preimage continuous_fst).inter
            (isOpen_Ioo.preimage (continuous_norm.comp continuous_snd))
        have h2 : IsOpen (U_pos ∩ (fun p : Ambient n => unitProj p.2) ⁻¹' ball (cfg_q0 cfg) (2 * cfg_ru cfg)) :=
          hu_cont.isOpen_inter_preimage hU_pos_open isOpen_ball
        have h3 : IsOpen (U_pos ∩ (fun p : Ambient n => H_fb (p, -2 * τ_sep)) ⁻¹' Iio 0) :=
          hH_neg_cont.isOpen_inter_preimage hU_pos_open isOpen_Iio
        have h4 : IsOpen (U_pos ∩ (fun p : Ambient n => H_fb (p, 2 * τ_sep)) ⁻¹' Ioi 0) :=
          hH_pos_cont.isOpen_inter_preimage hU_pos_open isOpen_Ioi
        have heq_V : V_fb = { p : Ambient n | p.1 ∈ ball (cfg_a cfg) (11 * cfg_r cfg / 8) ∧
            ‖p.2‖ ∈ Ioo (3 / 4 : ℝ) (5 / 4) } ∩
            ((U_pos ∩ (fun p : Ambient n => unitProj p.2) ⁻¹' ball (cfg_q0 cfg) (2 * cfg_ru cfg)) ∩
             (U_pos ∩ (fun p : Ambient n => H_fb (p, -2 * τ_sep)) ⁻¹' Iio 0) ∩
             (U_pos ∩ (fun p : Ambient n => H_fb (p, 2 * τ_sep)) ⁻¹' Ioi 0)) := by
          ext p
          constructor
          · intro hp
            have hp_pos : p ∈ U_pos := hV_sub_pos hp
            exact ⟨⟨hp.1, hp.2.1⟩, ⟨⟨hp_pos, hp.2.2.1⟩, ⟨hp_pos, hp.2.2.2.1⟩⟩, ⟨hp_pos, hp.2.2.2.2⟩⟩
          · rintro ⟨⟨hp1, hp2⟩, ⟨⟨_, hp3⟩, ⟨_, hp4⟩⟩, ⟨_, hp5⟩⟩
            exact ⟨hp1, hp2, hp3, hp4, hp5⟩
        rw [heq_V]
        exact h1.inter ((h2.inter h3).inter h4)
      have hH_fb_deriv : ∀ p ∈ V_fb, ∀ s ∈ Icc (0 - 2 * τ_sep) (0 + 2 * τ_sep),
          cfg_c cfg ≤ deriv (fun r => H_fb (p, r)) s := by
        intro p hp s hs
        have hb_32 : p.1 ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2) :=
          Metric.mem_closedBall.mpr
            (le_of_lt (lt_trans (Metric.mem_ball.mp hp.1) (by linarith [hcfg.r_pos])))
        have hp2_pos : 0 < ‖p.2‖ := lt_trans (by norm_num) hp.2.1.1
        have hu_norm : ‖unitProj p.2‖ = 1 := by
          dsimp [unitProj]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp2_pos, inv_mul_cancel₀ hp2_pos.ne']
        have hu_near : dist (unitProj p.2) (cfg_q0 cfg) ≤ 5 * cfg_ru cfg / 2 :=
          le_of_lt (lt_trans (Metric.mem_ball.mp hp.2.2.1) (by linarith [hcfg.ru_pos]))
        have hms_mem : -s ∈ Icc (-4 * τ_sep) (4 * τ_sep) :=
          ⟨by linarith [hs.2, hτ_sep], by linarith [hs.1, hτ_sep]⟩
        have htr := cfg_traj_near_and_trans hcfg hG₀ hb_32 hu_norm hu_near hms_mem
        have hd_comp : HasDerivAt (fun r => H_fb (p, r))
            ⟪cfg_ev cfg, F₀.field (p.1, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀
              (p.1, unitProj p.2, -s))⟫ s := by
          have hd_in := (htr.2.2.2.1.scomp s (hasDerivAt_neg s)).neg
          exact hd_in.congr_deriv (by simp)
        rw [hd_comp.deriv]
        exact htr.2.2.2.2
      let τ_fb : Ambient n → ℝ := root1D 0 (2 * τ_sep) H_fb
      let p_sec : Ambient n → Point := fun p =>
        shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, unitProj p.2, -τ_fb p)
      let w_fb : Ambient n → ℝ := fun p => smoothArcsin ⟪cfg_eu cfg, p_sec p⟫
      have hτ_fb_cd : ContDiffOn ℝ ∞ τ_fb V_fb :=
        (contDiffOn_root1D hV_fb_open (mul_pos two_pos hτ_sep) hW_fb_open
          (fun q hq => lt_trans (by norm_num) hq.1.2.1.1) hH_fb_cd
          (fun p hp => by simpa using hp.2.2.2.1)
          (fun p hp => by simpa using hp.2.2.2.2)
          (fun p hp s hs => lt_of_lt_of_le hcfg.c_pos (hH_fb_deriv p hp s hs))).1
      have hτ_fb_spec : ∀ p ∈ V_fb,
          τ_fb p ∈ Ioo (-2 * τ_sep) (2 * τ_sep) ∧
          H_fb (p, τ_fb p) = 0 ∧
          ∀ s ∈ Icc (-2 * τ_sep) (2 * τ_sep), H_fb (p, s) = 0 → s = τ_fb p := by
        intro p hp
        have hcs : ContinuousOn (fun s => H_fb (p, s)) (Icc (0 - 2 * τ_sep) (0 + 2 * τ_sep)) :=
          hH_fb_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun _ _ => lt_trans (by norm_num) hp.2.1.1
        have hsp := root1D_exists_unique (mul_pos two_pos hτ_sep) hcs
          (by simpa using hp.2.2.2.1) (by simpa using hp.2.2.2.2)
          (fun s hs => lt_of_lt_of_le hcfg.c_pos (hH_fb_deriv p hp s ⟨hs.1.le, hs.2.le⟩))
        refine ⟨⟨by linarith [hsp.1.1], by linarith [hsp.1.2]⟩, hsp.2.1, fun s hs hz => ?_⟩
        exact hsp.2.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩ hz
      have hp_sec_cd : ContDiffOn ℝ ∞ p_sec V_fb := by
        have hu_V : ContDiffOn ℝ ∞ (fun p : Ambient n => unitProj p.2) V_fb :=
          hunit_cd.comp contDiff_snd.contDiffOn fun p hp => lt_trans (by norm_num) hp.2.1.1
        exact (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).contDiffOn.comp
          (contDiff_fst.contDiffOn.prodMk (hu_V.prodMk hτ_fb_cd.neg)) (mapsTo_univ _ _)
      have hV_fb_props : ∀ p ∈ V_fb,
          ⟪cfg_eu cfg, p_sec p⟫ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧
          w_fb p ∈ Ioo (-1 : ℝ) 1 ∧
          unitProj p.2 = flowboxMap cfg hcfg F₀ (p.1, (w_fb p, τ_fb p)) := by
        intro p hp
        obtain ⟨hτ_ioo, hτ_z, _⟩ := hτ_fb_spec p hp
        have hb_32 : p.1 ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2) :=
          Metric.mem_closedBall.mpr
            (le_of_lt (lt_trans (Metric.mem_ball.mp hp.1) (by linarith [hcfg.r_pos])))
        have hp2_pos : 0 < ‖p.2‖ := lt_trans (by norm_num) hp.2.1.1
        have hu_norm : ‖unitProj p.2‖ = 1 := by
          dsimp [unitProj]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp2_pos, inv_mul_cancel₀ hp2_pos.ne']
        have hu_near : dist (unitProj p.2) (cfg_q0 cfg) ≤ 5 * cfg_ru cfg / 2 :=
          le_of_lt (lt_trans (Metric.mem_ball.mp hp.2.2.1) (by linarith [hcfg.ru_pos]))
        have htr := cfg_traj_near_and_trans (t := -τ_fb p) hcfg hG₀ hb_32 hu_norm hu_near
          ⟨by linarith [hτ_ioo.2, hτ_sep], by linarith [hτ_ioo.1, hτ_sep]⟩
        have hd_half : dist (p_sec p) (cfg_q0 cfg) < 1 / 2 :=
          lt_of_le_of_lt htr.2.2.1 (by linarith [hcfg.ru_le])
        have hev_psec : ⟪cfg_ev cfg, p_sec p⟫ = 0 := by
          have hz : -⟪cfg_ev cfg, p_sec p⟫ = 0 := hτ_z
          linarith
        obtain ⟨heu_ioo, hsec_eq⟩ := gcSection_of_near_q0 hf htr.1 hev_psec hd_half
        have hw_ioo : w_fb p ∈ Ioo (-1 : ℝ) 1 := (contDiffOn_smoothArcsin.2 _ heu_ioo).1
        have hflow_inv : unitProj p.2 = flowboxMap cfg hcfg F₀ (p.1, (w_fb p, τ_fb p)) := by
          dsimp [flowboxMap]
          change unitProj p.2 = shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg (w_fb p), τ_fb p)
          dsimp [cfg_sec]
          rw [← hsec_eq]
          rw [shellFlow_add hcfg.r_pos hcfg.ball_sub_U F₀, neg_add_cancel,
            shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F₀]
        exact ⟨heu_ioo, hw_ioo, hflow_inv⟩
      have hw_fb_cd : ContDiffOn ℝ ∞ w_fb V_fb :=
        contDiffOn_smoothArcsin.1.comp (contDiff_const.contDiffOn.inner ℝ hp_sec_cd)
          fun p hp => (hV_fb_props p hp).1
      
      have hflowbox_in_V_fb : ∀ (b : Parameters n) (r_n w t : ℝ),
          b ∈ ball (cfg_a cfg) (11 * cfg_r cfg / 8) →
          r_n ∈ Ioo (3 / 4 : ℝ) (5 / 4) →
          w ∈ Ioo (-3 * cfg_ru cfg / 2) (3 * cfg_ru cfg / 2) →
          t ∈ Ioo (-τ_sep) τ_sep →
          let z := r_n • flowboxMap cfg hcfg F₀ (b, (w, t))
          (b, z) ∈ V_fb ∧ ‖z‖ = r_n ∧ τ_fb (b, z) = t ∧ w_fb (b, z) = w := by
        intro b r_n w t hb hrn hw ht z
        have hrn_pos : 0 < r_n := lt_trans (by norm_num) hrn.1
        have hΨ_norm : ‖flowboxMap cfg hcfg F₀ (b, (w, t))‖ = 1 :=
          flowboxMap_norm_one cfg hcfg F₀ (b, (w, t))
        have hz_norm : ‖z‖ = r_n := by
          dsimp [z]
          rw [norm_smul, hΨ_norm, mul_one, Real.norm_eq_abs, abs_of_pos hrn_pos]
        have hu_z : unitProj z = flowboxMap cfg hcfg F₀ (b, (w, t)) := by
          dsimp [unitProj, z]
          rw [hz_norm, inv_smul_smul₀ hrn_pos.ne']
        have hb_32 : b ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2) :=
          Metric.mem_closedBall.mpr
            (le_of_lt (lt_trans (Metric.mem_ball.mp hb) (by linarith [hcfg.r_pos])))
        have hw_dist : dist (cfg_sec cfg w) (cfg_q0 cfg) < 3 * cfg_ru cfg / 2 := by
          have hd := gcSection_dist_le hf w 0
          rw [gcSection_zero, sub_zero] at hd
          exact lt_of_le_of_lt hd (abs_lt.mpr ⟨by linarith [hw.1], hw.2⟩)
        have htr_t := cfg_traj_near_and_trans (t := t) hcfg hG₀ hb_32 (gcSection_props hf w).1
          (le_of_lt (lt_trans hw_dist (by linarith [hcfg.ru_pos])))
          ⟨by linarith [ht.1, hτ_sep], by linarith [ht.2, hτ_sep]⟩
        have hM_t : cfg_M cfg * |t| < cfg_ru cfg / 8 := by
          have habs : |t| < τ_sep := abs_lt.mpr ht
          have hMp := hcfg.M_pos
          calc cfg_M cfg * |t|
            _ < cfg_M cfg * τ_sep := mul_lt_mul_of_pos_left habs hMp
            _ = cfg_M cfg * (cfg_ru cfg / (8 * cfg_M cfg)) := rfl
            _ = cfg_ru cfg / 8 := by field_simp [hMp.ne']
        have hu_ball : unitProj z ∈ ball (cfg_q0 cfg) (2 * cfg_ru cfg) := by
          rw [hu_z, Metric.mem_ball]
          calc dist (flowboxMap cfg hcfg F₀ (b, (w, t))) (cfg_q0 cfg)
            _ ≤ dist (flowboxMap cfg hcfg F₀ (b, (w, t))) (cfg_sec cfg w) +
                dist (cfg_sec cfg w) (cfg_q0 cfg) := dist_triangle _ _ _
            _ < cfg_ru cfg / 8 + 3 * cfg_ru cfg / 2 := add_lt_add (lt_of_le_of_lt htr_t.2.1 hM_t) hw_dist
            _ < 2 * cfg_ru cfg := by linarith [hcfg.ru_pos]
        have hH_eq : ∀ s : ℝ, H_fb ((b, z), s) =
            -⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg w, t - s)⟫ := by
          intro s
          dsimp [H_fb]
          rw [hu_z]
          dsimp [flowboxMap]
          rw [shellFlow_add hcfg.r_pos hcfg.ball_sub_U F₀, ← sub_eq_add_neg]
        have hw_2 : w ∈ Icc (-2 * cfg_ru cfg) (2 * cfg_ru cfg) :=
          ⟨by linarith [hw.1, hcfg.ru_pos], by linarith [hw.2, hcfg.ru_pos]⟩
        have hH_neg : H_fb ((b, z), -2 * τ_sep) < 0 := by
          rw [hH_eq]
          have hpos_ev := (cfg_ev_sign_of_sec (t := t - (-2 * τ_sep)) hcfg hG₀ hb_32 hw_2
            ⟨by linarith [ht.1, hτ_sep], by linarith [ht.2, hτ_sep]⟩).2.1 (by linarith [ht.1, hτ_sep])
          linarith
        have hH_pos : 0 < H_fb ((b, z), 2 * τ_sep) := by
          rw [hH_eq]
          have hneg_ev := (cfg_ev_sign_of_sec (t := t - 2 * τ_sep) hcfg hG₀ hb_32 hw_2
            ⟨by linarith [ht.1, hτ_sep], by linarith [ht.2, hτ_sep]⟩).1 (by linarith [ht.2, hτ_sep])
          linarith
        have hbz_V : (b, z) ∈ V_fb := ⟨hb, by rwa [hz_norm], hu_ball, hH_neg, hH_pos⟩
        have hH_at_t : H_fb ((b, z), t) = 0 := by
          rw [hH_eq, sub_self, shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F₀]
          exact neg_eq_zero.mpr (gcSection_props hf w).2.2.1
        have hτ_eq : τ_fb (b, z) = t :=
          ((hτ_fb_spec (b, z) hbz_V).2.2 t ⟨by linarith [ht.1, hτ_sep], by linarith [ht.2, hτ_sep]⟩ hH_at_t).symm
        have hp_sec_eq : p_sec (b, z) = cfg_sec cfg w := by
          dsimp [p_sec]
          rw [hu_z, hτ_eq]
          dsimp [flowboxMap]
          rw [shellFlow_add hcfg.r_pos hcfg.ball_sub_U F₀, add_neg_cancel,
            shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F₀]
        have hw_eq : w_fb (b, z) = w := by
          dsimp [w_fb]
          rw [hp_sec_eq]
          dsimp [cfg_sec]
          rw [(gcSection_props hf w).2.2.2.2.2.2]
          have hsin_ioo : Real.sin w ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
            have hd := gcSection_dist_le hf w 0
            rw [gcSection_zero, sub_zero] at hd
            have hw_abs : |w| < 3 * cfg_ru cfg / 2 := abs_lt.mpr ⟨by linarith [hw.1], hw.2⟩
            have hsin_abs : |Real.sin w| < 1 / 2 := by
              rw [← (gcSection_props hf w).2.2.2.2.2.2]
              have hq_eu : ⟪cfg_eu cfg, cfg_q0 cfg⟫ = 0 := by rw [real_inner_comm]; exact hf.orth₀₂
              have hsub : ⟪cfg_eu cfg, gcSection (cfg_q0 cfg) (cfg_eu cfg) w⟫ =
                  ⟪cfg_eu cfg, gcSection (cfg_q0 cfg) (cfg_eu cfg) w - cfg_q0 cfg⟫ := by
                simp [inner_sub_right, hq_eu]
              rw [hsub, ← Real.norm_eq_abs]
              calc ‖⟪cfg_eu cfg, gcSection (cfg_q0 cfg) (cfg_eu cfg) w - cfg_q0 cfg⟫‖
                _ ≤ ‖cfg_eu cfg‖ * dist (gcSection (cfg_q0 cfg) (cfg_eu cfg) w) (cfg_q0 cfg) := by
                  rw [dist_eq_norm]; exact norm_inner_le_norm _ _
                _ ≤ |w| := by rw [hf.norm₂, one_mul]; exact hd
                _ < 3 * cfg_ru cfg / 2 := hw_abs
                _ < 1 / 2 := by linarith [hcfg.ru_le]
            obtain ⟨h1, h2⟩ := abs_lt.mp hsin_abs
            exact ⟨by linarith, h2⟩
          rw [(contDiffOn_smoothArcsin.2 _ hsin_ioo).2.2]
          have hpi : 3 < Real.pi := Real.pi_gt_three
          exact Real.arcsin_sin (by linarith [hw.1, hcfg.ru_le]) (by linarith [hw.2, hcfg.ru_le])
        exact ⟨hbz_V, hz_norm, hτ_eq, hw_eq⟩
      
      let β_b : ContDiffBump (cfg_a cfg) :=
        ⟨cfg_r cfg, 5 * cfg_r cfg / 4, hcfg.r_pos, by linarith [hcfg.r_pos]⟩
      let χ_rad : ContDiffBump (1 : ℝ) :=
        ⟨1 / 8, 3 / 16, by norm_num, by norm_num⟩
      let β_w : ContDiffBump (0 : ℝ) :=
        ⟨5 * cfg_ru cfg / 4, 11 * cfg_ru cfg / 8, by positivity [hcfg.ru_pos], by linarith [hcfg.ru_pos]⟩
      let Vec_fixed : Ambient n → Point := fun p =>
        (β_b p.1 * χ_rad ‖p.2‖ * β_w (w_fb p) * deriv (kickRamp τ_kick) (τ_fb p)) •
          dFlowbox_dw cfg hcfg F₀ (p.1, (w_fb p, τ_fb p))
      have hVec_fixed_cd : ContDiffOn ℝ ∞ Vec_fixed V_fb := by
        have hnorm_V : ContDiffOn ℝ ∞ (fun p : Ambient n => ‖p.2‖) V_fb := by
          intro p hp
          have hne : p.2 ≠ 0 := by
            intro h0; have hh := hp.2.1.1; rw [h0, norm_zero] at hh; norm_num at hh
          exact ((contDiffAt_norm ℝ hne).comp p contDiffAt_snd).contDiffWithinAt
        have hdk_cd : ContDiff ℝ ∞ (deriv (kickRamp τ_kick)) :=
          contDiff_infty.mpr fun k =>
            contDiffOn_univ.mp
              ((((contDiff_infty.mp (contDiff_kickRamp τ_kick) (k + 1)).contDiffOn).deriv_of_isOpen
                isOpen_univ (by norm_cast)))
        have hsc : ContDiffOn ℝ ∞
            (fun p : Ambient n => β_b p.1 * χ_rad ‖p.2‖ * β_w (w_fb p) * deriv (kickRamp τ_kick) (τ_fb p))
            V_fb :=
          ((((β_b.contDiff.comp contDiff_fst).contDiffOn.mul
              (χ_rad.contDiff.contDiffOn.comp hnorm_V (mapsTo_univ _ _))).mul
              (β_w.contDiff.contDiffOn.comp hw_fb_cd (mapsTo_univ _ _))).mul
              (hdk_cd.contDiffOn.comp hτ_fb_cd (mapsTo_univ _ _)))
        have hdΨ : ContDiffOn ℝ ∞
            (fun p : Ambient n => dFlowbox_dw cfg hcfg F₀ (p.1, (w_fb p, τ_fb p))) V_fb :=
          (contDiff_dFlowbox_dw cfg hcfg F₀).contDiffOn.comp
            (contDiff_fst.contDiffOn.prodMk (hw_fb_cd.prodMk hτ_fb_cd)) (mapsTo_univ _ _)
        exact hsc.smul hdΨ
      let K_param : Set (Parameters n × ℝ × ℝ × ℝ) :=
        closedBall (cfg_a cfg) (5 * cfg_r cfg / 4) ×ˢ
          (Icc (13 / 16 : ℝ) (19 / 16) ×ˢ
            (closedBall (0 : ℝ) (11 * cfg_ru cfg / 8) ×ˢ Icc (τ_kick / 4) (3 * τ_kick / 4)))
      have hK_param_comp : IsCompact K_param :=
        (isCompact_closedBall _ _).prod
          (isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_Icc))
      let Φ_rad : Parameters n × ℝ × ℝ × ℝ → Ambient n := fun q =>
        (q.1, q.2.1 • flowboxMap cfg hcfg F₀ (q.1, (q.2.2.1, q.2.2.2)))
      have hΦ_rad_cont : Continuous Φ_rad :=
        continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).smul
            ((contDiff_flowboxMap cfg hcfg F₀).continuous.comp
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
      let K_pert : Set (Ambient n) := Φ_rad '' K_param
      have hK_pert_comp : IsCompact K_pert := hK_param_comp.image hΦ_rad_cont
      have hK_pert_V_fb : K_pert ⊆ V_fb := by
        rintro _ ⟨⟨b, r_n, w, t⟩, ⟨hb, hrn, hw, ht⟩, rfl⟩
        refine (hflowbox_in_V_fb b r_n w t ?_ ?_ ?_ ?_).1
        · exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hb) (by linarith [hcfg.r_pos]))
        · exact ⟨by linarith [hrn.1], by linarith [hrn.2]⟩
        · have hw_abs : |w| ≤ 11 * cfg_ru cfg / 8 := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hw
          exact ⟨by linarith [(abs_le.mp hw_abs).1, hcfg.ru_pos],
            by linarith [(abs_le.mp hw_abs).2, hcfg.ru_pos]⟩
        · exact ⟨by linarith [ht.1, hτ_kick_pos, hτ_sep],
            by linarith [ht.2, hτ_kick_le_sep, hτ_kick_pos]⟩
      have hK_pert_U : K_pert ⊆ parameterRegion U := by
        rintro _ ⟨⟨b, _, _, _⟩, ⟨hb, _⟩, rfl⟩
        exact hcfg.ball_sub_U (closedBall_subset_closedBall (by linarith [hcfg.r_pos]) hb)
      have hVec_zero_out : ∀ p ∈ V_fb, p ∉ K_pert → Vec_fixed p = 0 := by
        intro p hp hnot_K
        by_contra hne0
        have hsc_ne : β_b p.1 * χ_rad ‖p.2‖ * β_w (w_fb p) * deriv (kickRamp τ_kick) (τ_fb p) ≠ 0 := by
          intro hz; apply hne0; simp [Vec_fixed, hz]
        have hβb_ne : β_b p.1 ≠ 0 := fun hz => hsc_ne (by simp [hz])
        have hχ_ne : χ_rad ‖p.2‖ ≠ 0 := fun hz => hsc_ne (by simp [hz])
        have hβw_ne : β_w (w_fb p) ≠ 0 := fun hz => hsc_ne (by simp [hz])
        have hdk_ne : deriv (kickRamp τ_kick) (τ_fb p) ≠ 0 := fun hz => hsc_ne (by simp [hz])
        have hb_cb : p.1 ∈ closedBall (cfg_a cfg) (5 * cfg_r cfg / 4) := by
          rw [Metric.mem_closedBall]
          by_contra hgt
          exact hβb_ne (β_b.zero_of_le_dist (le_of_lt (not_le.mp hgt)))
        have hr_icc : ‖p.2‖ ∈ Icc (13 / 16 : ℝ) (19 / 16) := by
          have hd_lt : dist ‖p.2‖ 1 < 3 / 16 := by
            by_contra hge
            exact hχ_ne (χ_rad.zero_of_le_dist (not_lt.mp hge))
          rw [Real.dist_eq] at hd_lt
          exact ⟨by linarith [(abs_lt.mp hd_lt).1], by linarith [(abs_lt.mp hd_lt).2]⟩
        have hw_cb : w_fb p ∈ closedBall (0 : ℝ) (11 * cfg_ru cfg / 8) := by
          rw [Metric.mem_closedBall]
          by_contra hgt
          exact hβw_ne (β_w.zero_of_le_dist (le_of_lt (not_le.mp hgt)))
        have hτ_icc : τ_fb p ∈ Icc (τ_kick / 4) (3 * τ_kick / 4) := by
          by_contra hnot_t
          have hor : τ_fb p < τ_kick / 4 ∨ 3 * τ_kick / 4 < τ_fb p := by
            by_cases h1 : τ_fb p < τ_kick / 4
            · exact Or.inl h1
            · refine Or.inr (lt_of_not_ge fun h2 => hnot_t ⟨not_lt.mp h1, h2⟩)
          exact hdk_ne (deriv_kickRamp_zero_outside hτ_kick_pos hor)
        have hp_eq : Φ_rad (p.1, (‖p.2‖, (w_fb p, τ_fb p))) = p := by
          refine Prod.ext rfl ?_
          dsimp [Φ_rad]
          rw [← (hV_fb_props p hp).2.2]
          dsimp [unitProj]
          have hp2_pos : 0 < ‖p.2‖ := lt_trans (by norm_num) hp.2.1.1
          exact smul_inv_smul₀ hp2_pos.ne' p.2
        exact hnot_K ⟨(p.1, (‖p.2‖, (w_fb p, τ_fb p))), ⟨hb_cb, hr_icc, hw_cb, hτ_icc⟩, hp_eq⟩
      
      obtain ⟨δ_α0, hδ_α0_pos, hkick_inv, hkick_jet⟩ := exists_kickInv_ball (n := n) hτ_kick_pos
      let scalarKick : KickSpace n → ℝ × ℝ → ℝ := fun α wt =>
        kickPoly α (kickInv τ_kick α wt)
      let Perturb : KickSpace n → Ambient n → Point := fun α p =>
        if α ∈ ball (0 : KickSpace n) δ_α0 ∧ p ∈ V_fb then
          scalarKick α (w_fb p, τ_fb p) • Vec_fixed p
        else 0
      
      have hPerturb_sphere_supp : ∀ (α : KickSpace n) (b : Parameters n) (z : Point),
          ‖z‖ = 1 → Perturb α (b, z) ≠ 0 →
          ∃ w ∈ Icc (-3 * cfg_ru cfg / 2) (3 * cfg_ru cfg / 2),
            ∃ τ ∈ Icc (τ_kick / 4) (3 * τ_kick / 4),
              z = shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg w, τ) ∧
              dist z (cfg_sec cfg w) ≤ cfg_dsep cfg / 2 ∧
              0 < ⟪cfg_ev cfg, z⟫ := by
        intro α b z hz1 hne
        have h_if : α ∈ ball (0 : KickSpace n) δ_α0 ∧ (b, z) ∈ V_fb := by
          by_contra hnot
          apply hne
          exact if_neg hnot
        have hbz_V : (b, z) ∈ V_fb := h_if.2
        have hbz_K : (b, z) ∈ K_pert := by
          by_contra hnotK
          apply hne
          dsimp [Perturb]
          rw [if_pos h_if, hVec_zero_out (b, z) hbz_V hnotK, smul_zero]
        rcases hbz_K with ⟨⟨b', r_n, w, τ⟩, ⟨hb', hrn_m, hw, hτ⟩, heq⟩
        have hb_eq : b' = b := congr_arg Prod.fst heq
        subst b'
        have hz_eq_r : r_n • flowboxMap cfg hcfg F₀ (b, (w, τ)) = z := congr_arg Prod.snd heq
        have hr_pos : 0 < r_n := by linarith [hrn_m.1]
        have hr_eq_1 : r_n = 1 := by
          have hn := congr_arg norm hz_eq_r
          rw [norm_smul, flowboxMap_norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hr_pos, hz1] at hn
          exact hn
        rw [hr_eq_1, one_smul] at hz_eq_r
        have hw_32 : w ∈ Icc (-3 * cfg_ru cfg / 2) (3 * cfg_ru cfg / 2) := by
          have hw_abs : |w| ≤ 11 * cfg_ru cfg / 8 := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hw
          exact ⟨by linarith [(abs_le.mp hw_abs).1, hcfg.ru_pos],
            by linarith [(abs_le.mp hw_abs).2, hcfg.ru_pos]⟩
        have hb_32 : b ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2) :=
          closedBall_subset_closedBall (by linarith [hcfg.r_pos]) hb'
        have htr := cfg_traj_near_and_trans (t := τ) hcfg hG₀ hb_32 (gcSection_props hf w).1
          (by
            have hd := gcSection_dist_le hf w 0
            rw [gcSection_zero, sub_zero] at hd
            exact le_trans hd (by linarith [abs_le.mpr ⟨by linarith [hw_32.1], hw_32.2⟩, hcfg.ru_pos]))
          ⟨by linarith [hτ.1, hτ_kick_pos, hτ_sep], by linarith [hτ.2, hτ_kick_le_sep, hτ_sep]⟩
        have hdist_dsep : dist z (cfg_sec cfg w) ≤ cfg_dsep cfg / 2 := by
          rw [← hz_eq_r]
          dsimp [flowboxMap]
          have habs_τ : |τ| ≤ τ_kick := abs_le.mpr ⟨by linarith [hτ.1, hτ_kick_pos], by linarith [hτ.2, hτ_kick_pos]⟩
          calc dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg w, τ)) (cfg_sec cfg w)
            _ ≤ cfg_M cfg * |τ| := htr.2.1
            _ ≤ cfg_M cfg * τ_kick := mul_le_mul_of_nonneg_left habs_τ hcfg.M_pos.le
            _ ≤ cfg_dsep cfg / 2 := hτ_kick_M_le
        have hev_pos : 0 < ⟪cfg_ev cfg, z⟫ := by
          rw [← hz_eq_r]
          exact (cfg_ev_sign_of_sec hcfg hG₀ hb_32
            ⟨by linarith [hw_32.1, hcfg.ru_pos], by linarith [hw_32.2, hcfg.ru_pos]⟩
            ⟨by linarith [hτ.1, hτ_kick_pos, hτ_sep], by linarith [hτ.2, hτ_kick_le_sep, hτ_sep]⟩).2.1
            (by linarith [hτ.1, hτ_kick_pos])
        exact ⟨w, hw_32, τ, hτ, hz_eq_r.symm, hdist_dsep, hev_pos⟩
      
      have hPerturb_cd_and_tan : ∀ α : KickSpace n,
          ContDiff ℝ ∞ (Perturb α) ∧
          ∀ a_p ∈ U, ∀ x : Point, ‖x‖ = 1 → ⟪x, Perturb α (a_p, x)⟫ = 0 := by
        intro α
        by_cases hα : α ∈ ball (0 : KickSpace n) δ_α0
        · refine ⟨?_, fun a_p _ x hx1 => ?_⟩
          · rw [contDiff_iff_contDiffAt]
            intro p
            by_cases hp : p ∈ V_fb
            · have hsc_cd : ContDiffOn ℝ ∞ (fun q : Ambient n => scalarKick α (w_fb q, τ_fb q)) V_fb := by
                have hinv_cd := (hkick_inv α hα).1
                have hwt_cd : ContDiffOn ℝ ∞ (fun q : Ambient n => (w_fb q, τ_fb q)) V_fb :=
                  hw_fb_cd.prodMk hτ_fb_cd
                have hcomp_inv : ContDiffOn ℝ ∞ (fun q : Ambient n => kickInv τ_kick α (w_fb q, τ_fb q)) V_fb :=
                  hinv_cd.comp hwt_cd fun q hq => by
                    have hw_ioo := (hV_fb_props q hq).2.1
                    exact ⟨⟨by linarith [hw_ioo.1], by linarith [hw_ioo.2]⟩, trivial⟩
                exact (((contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_id)).contDiffOn.comp
                  hcomp_inv (mapsTo_univ _ _))
              have hev : Perturb α =ᶠ[𝓝 p] fun q => scalarKick α (w_fb q, τ_fb q) • Vec_fixed q := by
                filter_upwards [hV_fb_open.mem_nhds hp] with q hq
                exact if_pos ⟨hα, hq⟩
              exact ((hsc_cd.smul hVec_fixed_cd).contDiffAt (hV_fb_open.mem_nhds hp)).congr_of_eventuallyEq hev
            · have hp_not_K : p ∉ K_pert := fun hpK => hp (hK_pert_V_fb hpK)
              have hev0 : Perturb α =ᶠ[𝓝 p] 0 := by
                filter_upwards [hK_pert_comp.isClosed.isOpen_compl.mem_nhds hp_not_K] with q hq_not_K
                dsimp [Perturb]
                split_ifs with h_if
                · rw [hVec_zero_out q h_if.2 hq_not_K, smul_zero]
                · rfl
              exact contDiffAt_const.congr_of_eventuallyEq hev0
          · dsimp [Perturb]
            split_ifs with h_if
            · have hu_eq := (hV_fb_props (a_p, x) h_if.2).2.2
              have hux : unitProj x = x := by simp [unitProj, hx1]
              rw [hux] at hu_eq
              have hor := inner_flowboxMap_dFlowbox_dw cfg hcfg F₀ ((a_p, x).1, (w_fb (a_p,x), τ_fb (a_p,x)))
              rw [← hu_eq] at hor
              rw [inner_smul_right, inner_smul_right, hor]
              ring
            · simp
        · refine ⟨?_, fun _ _ _ _ => ?_⟩
          · have heq0 : Perturb α = 0 := by funext p; exact if_neg (fun h => hα h.1)
            rw [heq0]; exact contDiff_const
          · simp only [Perturb, hα, false_and, if_false, inner_zero_right]
      let Gfam : KickSpace n → Family n U := fun α =>
        { field := fun z => F₀.field z + Perturb α z
          smooth := F₀.smooth.add (hPerturb_cd_and_tan α).1.contDiffOn
          tangent := fun a_p ha x hx1 => by
            rw [inner_add_right, F₀.tangent a_p ha x hx1, (hPerturb_cd_and_tan α).2 a_p ha x hx1, add_zero] }
      
      have hpoly_jet_u : ∀ (m : ℕ) (K_u : Set ℝ), IsCompact K_u →
          TendstoJet (𝓝 (0 : KickSpace n)) m K_u (fun α u => kickPoly α u) (fun _ => 0) := by
        intro m K_u hKu
        have hle_m_top : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
        have hsum : ∀ s : Finset ℕ,
            TendstoJet (𝓝 (0 : KickSpace n)) m K_u
              (fun α u => ∑ k ∈ s, coeffOf α k * u ^ k)
              (fun u => ∑ _k ∈ s, (0 : ℝ) * u ^ _k) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using tendstoJet_const (𝓝 (0 : KickSpace n)) m K_u (fun _ : ℝ => (0 : ℝ))
          | insert k₀ s hk₀ ih =>
            have hcoeff_0 : TendstoJet (𝓝 (0 : KickSpace n)) m K_u
                (fun α (_ : ℝ) => coeffOf α k₀) (fun _ => (0 : ℝ)) := by
              intro j _
              rw [Metric.tendstoUniformlyOn_iff]
              intro ε hε
              rcases j with _ | j
              · have hcont : ContinuousAt (fun α : KickSpace n => coeffOf α k₀) 0 :=
                  (contDiff_coeffOf n k₀).continuous.continuousAt
                have hz0 : coeffOf (0 : KickSpace n) k₀ = 0 := by
                  rcases k₀ with _ | _ | j₀
                  · rfl
                  · rfl
                  · by_cases hj₀ : j₀ < n <;> simp [coeffOf, hj₀]
                filter_upwards [(hcont.tendsto.eventually (Metric.ball_mem_nhds _ hε))] with α hα u _
                rw [hz0] at hα
                have hsub : iteratedFDeriv ℝ 0 (fun _ : ℝ => (0 : ℝ)) u -
                    iteratedFDeriv ℝ 0 (fun _ : ℝ => coeffOf α k₀) u =
                    (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm (0 - coeffOf α k₀) := by
                  ext; simp [iteratedFDeriv_zero_eq_comp]
                rw [dist_eq_norm, hsub, LinearIsometryEquiv.norm_map]
                simpa [Real.dist_eq] using hα
              · refine Eventually.of_forall fun α u _ => ?_
                have hc1 : iteratedFDeriv ℝ (j + 1) (fun _ : ℝ => (0 : ℝ)) u = 0 :=
                  iteratedFDeriv_zero_map (j + 1) u
                have hc2 : iteratedFDeriv ℝ (j + 1) (fun _ : ℝ => coeffOf α k₀) u = 0 := by
                  rw [iteratedFDeriv_succ_eq_comp_right]; simp
                simp [hc1, hc2, hε]
            have hterm := tendstoJet_bilin isBoundedBilinearMap_mul hKu isOpen_univ (subset_univ _)
              (Eventually.of_forall fun α => (contDiff_const (c := coeffOf α k₀)).contDiffOn)
              (Eventually.of_forall fun _ => ((contDiff_id.pow k₀).of_le hle_m_top).contDiffOn)
              (contDiff_const (c := (0 : ℝ))).contDiffOn
              (((contDiff_id.pow k₀).of_le hle_m_top).contDiffOn)
              hcoeff_0 (tendstoJet_const _ m K_u (fun u : ℝ => u ^ k₀))
            have hadd := tendstoJet_add isOpen_univ (subset_univ K_u)
              (f := fun α u => coeffOf α k₀ * u ^ k₀)
              (g := fun α u => ∑ k ∈ s, coeffOf α k * u ^ k)
              (f₀ := fun u => (0 : ℝ) * u ^ k₀)
              (g₀ := fun u => ∑ k ∈ s, (0 : ℝ) * u ^ k)
              (Eventually.of_forall fun α =>
                (((contDiff_const (c := coeffOf α k₀)).mul (contDiff_id.pow k₀)).of_le hle_m_top).contDiffOn)
              (Eventually.of_forall fun α =>
                ((ContDiff.sum fun k _ => (contDiff_const (c := coeffOf α k)).mul (contDiff_id.pow k)).of_le hle_m_top).contDiffOn)
              ((((contDiff_const (c := (0 : ℝ))).mul (contDiff_id.pow k₀)).of_le hle_m_top).contDiffOn)
              (((ContDiff.sum fun k _ => (contDiff_const (c := (0 : ℝ))).mul (contDiff_id.pow k)).of_le hle_m_top).contDiffOn)
              hterm ih
            exact tendstoJet_congr_eventually isOpen_univ (subset_univ K_u)
              (Eventually.of_forall fun _ _ _ => (Finset.sum_insert hk₀).symm)
              (fun _ _ => (Finset.sum_insert hk₀).symm) hadd
        simpa [kickPoly] using hsum (Finset.range (n + 2))
      
      obtain ⟨r_pert, hr_pert_pos, hK_pert_th_sub⟩ :=
        hK_pert_comp.exists_cthickening_subset_open hV_fb_open hK_pert_V_fb
      let U_pert : Set (Ambient n) := Metric.thickening r_pert K_pert
      let K_pert_th : Set (Ambient n) := Metric.cthickening r_pert K_pert
      have hU_pert_open : IsOpen U_pert := Metric.isOpen_thickening
      have hK_pert_th_comp : IsCompact K_pert_th := hK_pert_comp.cthickening
      have hK_pert_U_pert : K_pert ⊆ U_pert := Metric.self_subset_thickening hr_pert_pos K_pert
      have hU_pert_K_th : U_pert ⊆ K_pert_th := Metric.thickening_subset_cthickening r_pert K_pert
      have hPerturb_jet : ∀ m : ℕ,
          TendstoJet (𝓝 (0 : KickSpace n)) m univ Perturb (fun _ => 0) := by
        intro m
        have hle_m_top : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
        
        let K_wt : Set (ℝ × ℝ) := Icc (-5 / 4 : ℝ) (5 / 4) ×ˢ Icc (-3 * τ_sep) (3 * τ_sep)
        let U_wt : Set (ℝ × ℝ) := Ioo (-11 / 8 : ℝ) (11 / 8) ×ˢ univ
        have hK_wt_comp : IsCompact K_wt := isCompact_Icc.prod isCompact_Icc
        have hU_wt_open : IsOpen U_wt := isOpen_Ioo.prod isOpen_univ
        have hU_wt_32 : U_wt ⊆ Ioo (-3 / 2 : ℝ) (3 / 2) ×ˢ univ :=
          fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩
        let K_wt_big : Set (ℝ × ℝ) := Icc (-11 / 8 : ℝ) (11 / 8) ×ˢ Icc (-4 * τ_sep) (4 * τ_sep)
        have hinv_jet_Uwt : TendstoJet (𝓝 (0 : KickSpace n)) m
            (Ioo (-11 / 8 : ℝ) (11 / 8) ×ˢ Ioo (-4 * τ_sep) (4 * τ_sep))
            (fun α => kickInv τ_kick α) Prod.fst :=
          tendstoJet_mono_set (K₂ := K_wt_big)
            (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
              ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩)
            (hkick_jet m K_wt_big (isCompact_Icc.prod isCompact_Icc)
              fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩)
        have hsc_jet_Kwt : TendstoJet (𝓝 (0 : KickSpace n)) m K_wt scalarKick (fun _ => 0) :=
          tendstoJet_comp_proper
            (f := fun α => kickInv τ_kick α) (f₀ := Prod.fst)
            (g := fun α u => kickPoly α u) (g₀ := fun _ => 0)
            hK_wt_comp (isOpen_Ioo.prod isOpen_Ioo)
            (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
              ⟨by linarith [hq.2.1, hτ_sep], by linarith [hq.2.2, hτ_sep]⟩⟩)
            (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) isOpen_univ (subset_univ _)
            (by filter_upwards [Metric.ball_mem_nhds (0 : KickSpace n) hδ_α0_pos] with α hα
                exact ((hkick_inv α hα).1.mono fun q hq =>
                  ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩).of_le hle_m_top)
            contDiff_fst.contDiffOn
            (Eventually.of_forall fun α =>
              (((contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_id)).of_le hle_m_top).contDiffOn)
            (contDiff_const (c := (0 : ℝ))).contDiffOn
            (by
              rw [interior_Icc]
              rintro _ ⟨q, hq, rfl⟩
              exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
            hinv_jet_Uwt (hpoly_jet_u m (Icc (-2 : ℝ) 2) isCompact_Icc)
        
        have hcomp_sc_jet : TendstoJet (𝓝 (0 : KickSpace n)) m K_pert_th
            (fun α p => scalarKick α (w_fb p, τ_fb p)) (fun _ => 0) :=
          tendstoJet_comp_proper
            (f := fun _ p => (w_fb p, τ_fb p)) (f₀ := fun p => (w_fb p, τ_fb p))
            (g := scalarKick) (g₀ := fun _ => 0)
            hK_pert_th_comp hV_fb_open hK_pert_th_sub
            hK_wt_comp hU_wt_open
            (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩)
            (Eventually.of_forall fun _ => (hw_fb_cd.prodMk hτ_fb_cd).of_le hle_m_top)
            ((hw_fb_cd.prodMk hτ_fb_cd).of_le hle_m_top)
            (by filter_upwards [Metric.ball_mem_nhds (0 : KickSpace n) hδ_α0_pos] with α hα
                exact (((((contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_id)).contDiffOn.comp
                  ((hkick_inv α hα).1.mono hU_wt_32) (mapsTo_univ _ _))).of_le hle_m_top))
            (contDiff_const (c := (0 : ℝ))).contDiffOn
            (by
              rw [interior_prod_eq, interior_Icc, interior_Icc]
              rintro _ ⟨p, hp, rfl⟩
              have hpV := hK_pert_th_sub hp
              have hw_ioo := (hV_fb_props p hpV).2.1
              have hτ_ioo := (hτ_fb_spec p hpV).1
              exact ⟨⟨by linarith [hw_ioo.1], by linarith [hw_ioo.2]⟩,
                ⟨by linarith [hτ_ioo.1, hτ_sep], by linarith [hτ_ioo.2, hτ_sep]⟩⟩)
            (tendstoJet_const _ m V_fb _) hsc_jet_Kwt
        have hexpr_jet := tendstoJet_bilin isBoundedBilinearMap_smul
          hK_pert_th_comp hV_fb_open hK_pert_th_sub
          (by filter_upwards [Metric.ball_mem_nhds (0 : KickSpace n) hδ_α0_pos] with α hα
              have hwt_cd := hw_fb_cd.prodMk hτ_fb_cd
              have hcomp_inv : ContDiffOn ℝ ∞ (fun q : Ambient n => kickInv τ_kick α (w_fb q, τ_fb q)) V_fb :=
                (hkick_inv α hα).1.comp hwt_cd fun q hq => by
                  have hw_ioo := (hV_fb_props q hq).2.1
                  exact ⟨⟨by linarith [hw_ioo.1], by linarith [hw_ioo.2]⟩, trivial⟩
              exact ((((contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_id)).contDiffOn.comp
                hcomp_inv (mapsTo_univ _ _)).of_le hle_m_top))
          (Eventually.of_forall fun _ => hVec_fixed_cd.of_le hle_m_top)
          (contDiff_const (c := (0 : ℝ))).contDiffOn
          (hVec_fixed_cd.of_le hle_m_top)
          hcomp_sc_jet (tendstoJet_const _ m K_pert_th Vec_fixed)
        intro j hj
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [Metric.ball_mem_nhds (0 : KickSpace n) hδ_α0_pos,
          Metric.tendstoUniformlyOn_iff.mp (hexpr_jet j hj) ε hε] with α hα hα_jet p _
        by_cases hp_in : p ∈ U_pert
        · have hp_th : p ∈ K_pert_th := hU_pert_K_th hp_in
          have hev_p : Perturb α =ᶠ[𝓝 p] fun q => scalarKick α (w_fb q, τ_fb q) • Vec_fixed q := by
            filter_upwards [hV_fb_open.mem_nhds (hK_pert_th_sub hp_th)] with q hq
            exact if_pos ⟨hα, hq⟩
          have hev_0 : (fun _ : Ambient n => (0 : Point)) =ᶠ[𝓝 p]
              fun q => (0 : ℝ) • Vec_fixed q := by
            exact Eventually.of_forall fun _ => by simp
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev_0 j).eq_of_nhds,
              (Filter.EventuallyEq.iteratedFDeriv ℝ hev_p j).eq_of_nhds]
          exact hα_jet p hp_th
        · have hp_not_K : p ∉ K_pert := fun hpK => hp_in (hK_pert_U_pert hpK)
          have hev0 : Perturb α =ᶠ[𝓝 p] 0 := by
            filter_upwards [hK_pert_comp.isClosed.isOpen_compl.mem_nhds hp_not_K] with q hq_not_K
            dsimp [Perturb]
            split_ifs with h_if
            · rw [hVec_zero_out q h_if.2 hq_not_K, smul_zero]
            · rfl
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev0 j).eq_of_nhds]
          simp [iteratedFDeriv_zero_map, hε]
      have hGfam_tendsto : Tendsto Gfam (𝓝 (0 : KickSpace n)) (𝓝 F₀) := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro N hN
        obtain ⟨W_op, hW_sub_N, hW_op_open, hF₀_in_W⟩ := mem_nhds_iff.mp hN
        obtain ⟨K_N, m_N, δ_N, _, hKN_U, hδ_N_pos, hball_sub_W⟩ :=
          nhds_basis_smoothTopology hU hW_op_open F₀ hF₀_in_W
        have hP_m := hPerturb_jet m_N
        have hev_j : ∀ j ≤ m_N, ∀ᶠ α in 𝓝 (0 : KickSpace n),
            ∀ z ∈ (univ : Set (Ambient n)),
              dist (iteratedFDeriv ℝ j (fun _ : Ambient n => (0 : Point)) z)
                (iteratedFDeriv ℝ j (Perturb α) z) < δ_N :=
          fun j hj => Metric.tendstoUniformlyOn_iff.mp (hP_m j hj) δ_N hδ_N_pos
        have hev_all : ∀ᶠ α in 𝓝 (0 : KickSpace n), ∀ j ≤ m_N, ∀ z ∈ K_N,
            ‖iteratedFDeriv ℝ j F₀.field z - iteratedFDeriv ℝ j (Gfam α).field z‖ < δ_N := by
          have hfin : ∀ S : Finset ℕ, (∀ j ∈ S, j ≤ m_N) →
              ∀ᶠ α in 𝓝 (0 : KickSpace n), ∀ j ∈ S, ∀ z : Ambient n,
                dist (iteratedFDeriv ℝ j (fun _ : Ambient n => (0 : Point)) z)
                  (iteratedFDeriv ℝ j (Perturb α) z) < δ_N := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _; exact Eventually.of_forall fun _ _ hj => False.elim (Finset.notMem_empty _ hj)
            | insert j₀ s _ ih =>
              intro hle_S
              filter_upwards [hev_j j₀ (hle_S j₀ (Finset.mem_insert_self j₀ s)),
                ih (fun j hj => hle_S j (Finset.mem_insert_of_mem hj))] with α hj₀ hs j hj z
              rcases Finset.mem_insert.mp hj with rfl | hjs
              · exact hj₀ z trivial
              · exact hs j hjs z
          filter_upwards [hfin (Finset.range (m_N + 1))
            (fun j hj => Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] with α hα j hj z hz
          have hz_U : z ∈ parameterRegion U := hKN_U hz
          have hle_j : ((j : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
          have hF_cd_at : ContDiffAt ℝ j F₀.field z :=
            (F₀.smooth.contDiffAt ((isOpen_parameterRegion hU).mem_nhds hz_U)).of_le hle_j
          have hP_cd_at : ContDiffAt ℝ j (Perturb α) z :=
            ((hPerturb_cd_and_tan α).1.contDiffAt).of_le hle_j
          have hadd_ifd : iteratedFDeriv ℝ j (F₀.field + Perturb α) z =
              iteratedFDeriv ℝ j F₀.field z + iteratedFDeriv ℝ j (Perturb α) z :=
            iteratedFDeriv_add_apply hF_cd_at hP_cd_at
          change ‖iteratedFDeriv ℝ j F₀.field z - iteratedFDeriv ℝ j (F₀.field + Perturb α) z‖ < δ_N
          rw [hadd_ifd, sub_add_cancel_left, norm_neg]
          have hd := hα j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) z
          change dist (iteratedFDeriv ℝ j (0 : Ambient n → Point) z) _ < _ at hd
          rwa [iteratedFDeriv_zero_map, dist_zero_left] at hd
        exact hev_all.mono fun α hα => hW_sub_N (hball_sub_W (Gfam α) hα)
      
      have hpoly0_unif := tendstoJet_zero_iff.mp (hpoly_jet_u 0 (Icc (-2 : ℝ) 2) isCompact_Icc)
      obtain ⟨δ_α1, hδ_α1_pos, hα1_ball⟩ := @Metric.eventually_nhds_iff_ball (KickSpace n) _ (0 : KickSpace n)
        (fun α => α ∈ ball (0 : KickSpace n) δ_α0 ∧ Gfam α ∈ W_nhds ∧ ∀ u ∈ Icc (-2 : ℝ) 2, dist ((fun _ : ℝ => (0 : ℝ)) u) (kickPoly α u) < cfg_ru cfg / 8) |>.mp
        ((show ∀ᶠ α in 𝓝 (0 : KickSpace n), α ∈ ball 0 δ_α0 from Metric.ball_mem_nhds _ hδ_α0_pos).and
         ((hGfam_tendsto.eventually (hW_open.mem_nhds hF₀_W)).and
          (Metric.tendstoUniformlyOn_iff.mp hpoly0_unif (cfg_ru cfg / 8)
            (div_pos hcfg.ru_pos (by norm_num)))))
      
      
      have hflow_match_sep : ∀ α ∈ ball (0 : KickSpace n) δ_α1,
          ∀ b ∈ closedBall (cfg_a cfg) (cfg_r cfg),
          ∀ w ∈ Icc (-9 * cfg_ru cfg / 8) (9 * cfg_ru cfg / 8),
            shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg w, τ_sep) =
            shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg (w + kickPoly α w), τ_sep) := by
        intro α hα1 b hb w hw
        obtain ⟨hα0, _, hpoly_lt⟩ := hα1_ball α hα1
        have hb_32 : b ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2) :=
          closedBall_subset_closedBall (by linarith [hcfg.r_pos]) hb
        have hw_2 : w ∈ Icc (-2 : ℝ) 2 :=
          ⟨by linarith [hw.1, hcfg.ru_le], by linarith [hw.2, hcfg.ru_le]⟩
        have hpw_lt : |kickPoly α w| < cfg_ru cfg / 8 := by
          have h := hpoly_lt w hw_2
          rwa [Real.dist_eq, zero_sub, abs_neg] at h
        let w' : ℝ := w + kickPoly α w
        have hw'_abs : |w'| ≤ 5 * cfg_ru cfg / 4 := by
          have hw_abs : |w| ≤ 9 * cfg_ru cfg / 8 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
          linarith [abs_add_le w (kickPoly α w)]
        
        let w_fn : ℝ → ℝ := fun s => w + kickRamp τ_kick s * kickPoly α w
        let γ₁ : ℝ → Ambient n := fun s => (b, flowboxMap cfg hcfg F₀ (b, (w_fn s, s)))
        have hnice_G : IsNiceVF (augShellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α)) :=
          (isNiceVF_augShellField hcfg.r_pos hcfg.ball_sub_U (Gfam α)).1
        have hγ₁_sol : ∀ s ∈ Icc 0 τ_kick,
            HasDerivAt γ₁ (augShellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (γ₁ s)) s := by
          intro s hs
          have hθ := kickRamp_bounds τ_kick s
          have hws_abs : |w_fn s| ≤ 5 * cfg_ru cfg / 4 := by
            dsimp [w_fn]
            have hw_abs : |w| ≤ 9 * cfg_ru cfg / 8 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
            have hmul : |kickRamp τ_kick s * kickPoly α w| ≤ cfg_ru cfg / 8 := by
              rw [abs_mul, abs_of_nonneg hθ.1]
              exact le_trans (mul_le_mul hθ.2 hpw_lt.le (abs_nonneg _) zero_le_one) (by linarith)
            linarith [abs_add_le w (kickRamp τ_kick s * kickPoly α w)]
          have hws_32 : w_fn s ∈ Ioo (-3 * cfg_ru cfg / 2) (3 * cfg_ru cfg / 2) :=
            ⟨by linarith [(abs_le.mp hws_abs).1, hcfg.ru_pos],
             by linarith [(abs_le.mp hws_abs).2, hcfg.ru_pos]⟩
          have hs_ioo : s ∈ Ioo (-τ_sep) τ_sep :=
            ⟨by linarith [hs.1, hτ_sep], by linarith [hs.2, hτ_kick_le_sep, hτ_sep]⟩
          have hb_118 : b ∈ ball (cfg_a cfg) (11 * cfg_r cfg / 8) :=
            Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hb) (by linarith [hcfg.r_pos]))
          have hfb := hflowbox_in_V_fb b 1 (w_fn s) s hb_118 (by norm_num) hws_32 hs_ioo
          simp only [one_smul] at hfb
          obtain ⟨hbz_V, hz_norm1, hτ_eq, hw_eq⟩ := hfb
          have hinv_eq : kickInv τ_kick α (w_fn s, s) = w :=
            (hkick_inv α hα0).2.2 w ⟨by linarith [hw.1, hcfg.ru_le], by linarith [hw.2, hcfg.ru_le]⟩ s
              ⟨by linarith [(abs_le.mp hws_abs).1, hcfg.ru_le],
               by linarith [(abs_le.mp hws_abs).2, hcfg.ru_le]⟩
          have hβb_1 : β_b b = 1 := β_b.one_of_mem_closedBall hb
          have hχ_1 : χ_rad ‖(γ₁ s).2‖ = 1 := by
            change χ_rad ‖flowboxMap cfg hcfg F₀ (b, (w_fn s, s))‖ = 1
            rw [hz_norm1]
            exact χ_rad.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
          have hβw_1 : β_w (w_fn s) = 1 :=
            β_w.one_of_mem_closedBall (by simpa [Real.dist_eq] using hws_abs)
          have hPert_eq : Perturb α (γ₁ s) =
              (deriv (kickRamp τ_kick) s * kickPoly α w) •
                dFlowbox_dw cfg hcfg F₀ (b, (w_fn s, s)) := by
            change Perturb α (b, flowboxMap cfg hcfg F₀ (b, (w_fn s, s))) = _
            dsimp [Perturb]
            rw [if_pos ⟨hα0, hbz_V⟩]
            dsimp [scalarKick, Vec_fixed]
            rw [hw_eq, hτ_eq, hinv_eq, hβb_1, show ‖flowboxMap cfg hcfg F₀ (b, (w_fn s, s))‖ = 1 from hz_norm1,
              χ_rad.one_of_mem_closedBall (mem_closedBall_self (by norm_num)), hβw_1]
            simp [smul_smul, mul_comm]
          have hd_curve := hasDerivAt_flowboxMap_curve cfg hcfg F₀ hb_32 τ_kick w α s
          have hsh_G : shellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (γ₁ s) =
              (Gfam α).field (γ₁ s) :=
            shellField_eq_on_sphere hcfg.r_pos hcfg.ball_sub_U (Gfam α) hb_32 hz_norm1
          have hG_eq : (Gfam α).field (γ₁ s) =
              F₀.field (b, flowboxMap cfg hcfg F₀ (b, (w_fn s, s))) +
                (deriv (kickRamp τ_kick) s * kickPoly α w) •
                  dFlowbox_dw cfg hcfg F₀ (b, (w_fn s, s)) := by
            change F₀.field (γ₁ s) + Perturb α (γ₁ s) = _
            rw [hPert_eq]
          rw [augShellField, hsh_G, hG_eq]
          exact (hasDerivAt_const s b).prodMk hd_curve
        have hγ₁_0 : γ₁ 0 = (b, cfg_sec cfg w) := by
          dsimp [γ₁, w_fn, flowboxMap]
          rw [kickRamp_zero_of_le hτ_kick_pos (by positivity), zero_mul, add_zero,
            shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F₀]
        have hγ₁_end : γ₁ τ_kick = (b, flowboxMap cfg hcfg F₀ (b, (w', τ_kick))) := by
          dsimp [γ₁, w_fn, w']
          rw [kickRamp_one_of_ge hτ_kick_pos (by linarith [hτ_kick_pos]), one_mul]
        have heq_kick_aug := globalFlow_eq_on_closed_interval hnice_G hτ_kick_pos.le hγ₁_sol τ_kick
          ⟨hτ_kick_pos.le, le_rfl⟩
        rw [hγ₁_0, hγ₁_end, sub_zero] at heq_kick_aug
        have heq_kick : shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg w, τ_kick) =
            shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg w', τ_kick) :=
          (congr_arg Prod.snd heq_kick_aug).symm
        
        let γ₂ : ℝ → Ambient n := fun s =>
          (b, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg w', s))
        have hγ₂_sol : ∀ s ∈ Icc τ_kick τ_sep,
            HasDerivAt γ₂ (augShellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (γ₂ s)) s := by
          intro s hs
          have hn1 : ‖(γ₂ s).2‖ = 1 :=
            (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U F₀ b (cfg_sec cfg w') s).trans
              (gcSection_props hf w').1
          have hP0 : Perturb α (γ₂ s) = 0 := by
            by_contra hne
            obtain ⟨w₂, hw₂_32, τ₂, hτ₂, hz_eq, _, _⟩ := hPerturb_sphere_supp α b (γ₂ s).2 hn1 hne
            have hinj := cfg_flowbox_inj hcfg hG₀ hb_32
              ⟨by linarith [(abs_le.mp hw'_abs).1, hcfg.ru_pos],
               by linarith [(abs_le.mp hw'_abs).2, hcfg.ru_pos]⟩
              ⟨by linarith [hw₂_32.1, hcfg.ru_pos], by linarith [hw₂_32.2, hcfg.ru_pos]⟩
              ⟨by linarith [hs.1, hτ_kick_pos, hτ_sep], by linarith [hs.2, hτ_sep]⟩
              ⟨by linarith [hτ₂.1, hτ_kick_pos, hτ_sep], by linarith [hτ₂.2, hτ_kick_le_sep, hτ_sep]⟩
              hz_eq
            linarith [hinj.2, hτ₂.2, hs.1, hτ_kick_pos]
          have hd_F₀ := hasDerivAt_shellFlow_time hcfg.r_pos hcfg.ball_sub_U F₀ b (cfg_sec cfg w') s
          rw [shellField_eq_on_sphere hcfg.r_pos hcfg.ball_sub_U F₀ hb_32 hn1] at hd_F₀
          have hsh_G : shellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (γ₂ s) =
              F₀.field (γ₂ s) := by
            rw [shellField_eq_on_sphere hcfg.r_pos hcfg.ball_sub_U (Gfam α) hb_32 hn1]
            change F₀.field (γ₂ s) + Perturb α (γ₂ s) = F₀.field (γ₂ s)
            rw [hP0, add_zero]
          rw [augShellField, hsh_G]
          exact (hasDerivAt_const s b).prodMk hd_F₀
        have hle_ks : τ_kick ≤ τ_sep := by linarith [hτ_kick_le_sep, hτ_sep]
        have heq_sep_aug := globalFlow_eq_on_closed_interval hnice_G hle_ks hγ₂_sol τ_sep ⟨hle_ks, le_rfl⟩
        have hγ₂_start : γ₂ τ_kick =
            globalFlow (augShellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α))
              ((b, cfg_sec cfg w), τ_kick) :=
          Prod.ext (augShellField_fst_flow hcfg.r_pos hcfg.ball_sub_U (Gfam α) b (cfg_sec cfg w) τ_kick).symm
            heq_kick.symm
        rw [hγ₂_start, globalFlow_add hnice_G] at heq_sep_aug
        have htime_sum : τ_kick + (τ_sep - τ_kick) = τ_sep := by ring
        rw [htime_sum] at heq_sep_aug
        exact (congr_arg Prod.snd heq_sep_aug).symm
      
      have hbad_implies_back : ∀ α ∈ ball (0 : KickSpace n) δ_α1,
          ∀ b u T, (b, u, T) ∈ BadSet cfg hcfg (Gfam α) →
          ∃ (τ_loc u_loc : ℝ → ℝ),
            ContDiffAt ℝ (n + 1 : ℕ) u_loc u ∧
            ContinuousAt τ_loc u ∧
            τ_loc u = T ∧
            u_loc u = u ∧
            (∀ m ≤ n + 1, iteratedDeriv m (fun w => u_loc w - w) u = 0) ∧
            shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg u, -T) =
              cfg_sec cfg (u + kickPoly α u) ∧
            (∀ᶠ w in 𝓝 u,
              shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg (u_loc w), -τ_loc w) =
                cfg_sec cfg (w + kickPoly α w)) := by
        intro α hα1 b u T hbad
        obtain ⟨hb, hu, hT, hB1, hB2, τ_loc, u_loc, hu_loc_cd, hτ_loc_cont, hτ_loc_u, hev_loc, hjet_zero⟩ := hbad
        have hb_32 : b ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2) :=
          closedBall_subset_closedBall (by linarith [hcfg.r_pos]) hb
        have hu_loc_u : u_loc u = u :=
          sub_eq_zero.mp (by simpa using hjet_zero 0 (Nat.zero_le _))
        have hu_loc_cont : ContinuousAt u_loc u :=
          (hu_loc_cd.of_le (by norm_cast)).continuousAt
        have hT_gt : 4 * τ_sep < T := lt_of_lt_of_le hcfg.Tlo_gt hT.1
        
        let clamp_s : ℝ → ℝ := fun s => max τ_sep (min s (T - τ_sep))
        have hclamp_cont : Continuous clamp_s :=
          continuous_const.max (continuous_id.min continuous_const)
        let U_close : Set (ℝ × ℝ) :=
          { ws : ℝ × ℝ |
            dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg ws.1, ws.2))
              (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg u, clamp_s ws.2)) <
              cfg_dsep cfg / 4 }
        have hU_close_open : IsOpen U_close := by
          have hc1 : Continuous (fun ws : ℝ × ℝ =>
              shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg ws.1, ws.2)) :=
            (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U (Gfam α)).continuous.comp
              (continuous_const.prodMk (((contDiff_gcSection _ _).continuous.comp continuous_fst).prodMk
                continuous_snd))
          have hc2 : Continuous (fun ws : ℝ × ℝ =>
              shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg u, clamp_s ws.2)) :=
            (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U (Gfam α)).continuous.comp
              (continuous_const.prodMk (continuous_const.prodMk (hclamp_cont.comp continuous_snd)))
          exact isOpen_lt (hc1.dist hc2) continuous_const
        have hK_u_comp : IsCompact (({u} : Set ℝ) ×ˢ Icc τ_sep (T - τ_sep)) :=
          isCompact_singleton.prod isCompact_Icc
        obtain ⟨r_w, hr_w_pos, hr_w_sub⟩ := hK_u_comp.exists_thickening_subset_open hU_close_open
          (by
            rintro ⟨w_x, s_x⟩ ⟨hw_eq, hs_x⟩
            have hw' : w_x = u := mem_singleton_iff.mp hw_eq
            subst w_x
            have hcl_eq : clamp_s s_x = s_x := by
              dsimp [clamp_s]
              rw [min_eq_left hs_x.2, max_eq_right hs_x.1]
            change dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg u, s_x))
              (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg u, clamp_s s_x)) < _
            rw [hcl_eq, dist_self]
            positivity [hcfg.dsep_pos])
        
        have hev_w_near : ∀ᶠ w in 𝓝 u,
            |w - u| < min (r_w / 2) (cfg_ru cfg / 8) ∧
            |τ_loc w - T| < min (r_w / 2) τ_sep ∧
            |u_loc w - u| < cfg_ru cfg / 2 ∧
            shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg w, τ_loc w) =
              cfg_sec cfg (u_loc w) := by
          have h1 : ∀ᶠ w in 𝓝 u, |w - u| < min (r_w / 2) (cfg_ru cfg / 8) :=
            Metric.ball_mem_nhds u (lt_min (half_pos hr_w_pos) (div_pos hcfg.ru_pos (by norm_num)))
          have h2 : ∀ᶠ w in 𝓝 u, |τ_loc w - T| < min (r_w / 2) τ_sep := by
            have := hτ_loc_cont.eventually
              (Metric.ball_mem_nhds (τ_loc u) (lt_min (half_pos hr_w_pos) hτ_sep))
            rwa [hτ_loc_u] at this
          have h3 : ∀ᶠ w in 𝓝 u, |u_loc w - u| < cfg_ru cfg / 2 := by
            have := hu_loc_cont.eventually (Metric.ball_mem_nhds (u_loc u) (half_pos hcfg.ru_pos))
            rwa [hu_loc_u] at this
          filter_upwards [h1, h2, h3, hev_loc] with w hw1 hw2 hw3 hw4
          exact ⟨by simpa [Real.dist_eq] using hw1, by simpa [Real.dist_eq] using hw2,
            by simpa [Real.dist_eq] using hw3, hw4⟩
        have heq_back_w : ∀ w : ℝ,
            |w - u| < min (r_w / 2) (cfg_ru cfg / 8) ∧
            |τ_loc w - T| < min (r_w / 2) τ_sep ∧
            |u_loc w - u| < cfg_ru cfg / 2 ∧
            shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg w, τ_loc w) =
              cfg_sec cfg (u_loc w) →
            shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg (u_loc w), -τ_loc w) =
              cfg_sec cfg (w + kickPoly α w) := by
          rintro w ⟨hw_d, hτ_d, hul_d, hret_w⟩
          have hw_98 : w ∈ Icc (-9 * cfg_ru cfg / 8) (9 * cfg_ru cfg / 8) := by
            have hw_lt : |w - u| < cfg_ru cfg / 8 := lt_of_lt_of_le hw_d (min_le_right _ _)
            exact ⟨by linarith [(abs_lt.mp hw_lt).1, hu.1], by linarith [(abs_lt.mp hw_lt).2, hu.2]⟩
          have hτw_gt : 3 * τ_sep < τ_loc w := by
            have hτ_lt : |τ_loc w - T| < τ_sep := lt_of_lt_of_le hτ_d (min_le_right _ _)
            linarith [(abs_lt.mp hτ_lt).1, hT_gt]
          
          have hP0_mid : ∀ s ∈ Icc τ_sep (τ_loc w - τ_sep),
              Perturb α (b, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg w, s)) = 0 := by
            intro s hs
            by_contra hne
            have hn1 : ‖shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg w, s)‖ = 1 :=
              (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U (Gfam α) b (cfg_sec cfg w) s).trans
                (gcSection_props hf w).1
            obtain ⟨w_s, hw_s, _, _, _, hd_le, _⟩ := hPerturb_sphere_supp α b _ hn1 hne
            let s_cl := clamp_s s
            have hs_cl_mem : s_cl ∈ Icc τ_sep (T - τ_sep) := by
              dsimp [s_cl, clamp_s]
              exact ⟨le_max_left _ _, max_le (by linarith [hT_gt]) (min_le_right _ _)⟩
            have hs_diff : |s - s_cl| < r_w / 2 := by
              have hτ_rw : |τ_loc w - T| < r_w / 2 := lt_of_lt_of_le hτ_d (min_le_left _ _)
              dsimp [s_cl, clamp_s]
              by_cases hs_le : s ≤ T - τ_sep
              · rw [min_eq_left hs_le, max_eq_right hs.1, sub_self, abs_zero]
                exact half_pos hr_w_pos
              · rw [min_eq_right (le_of_not_ge hs_le), max_eq_right (by linarith [hT_gt])]
                rw [abs_of_nonneg (by linarith [not_le.mp hs_le])]
                linarith [(abs_lt.mp hτ_rw).2, hs.2]
            have hws_th : (w, s) ∈ Metric.thickening r_w (({u} : Set ℝ) ×ˢ Icc τ_sep (T - τ_sep)) := by
              refine Metric.mem_thickening_iff.mpr ⟨(u, s_cl), ⟨rfl, hs_cl_mem⟩, ?_⟩
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
              have hw_rw : |w - u| < r_w / 2 := lt_of_lt_of_le hw_d (min_le_left _ _)
              exact lt_trans (max_lt hw_rw hs_diff) (half_lt_self hr_w_pos)
            have hclose : dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg w, s))
                (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg u, s_cl)) <
                cfg_dsep cfg / 4 := by
              have hr := hr_w_sub hws_th
              exact hr
            have hfar := hB2 s_cl hs_cl_mem w_s hw_s
            have htri := dist_triangle
              (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg u, s_cl))
              (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg w, s))
              (cfg_sec cfg w_s)
            rw [dist_comm] at hclose
            dsimp only [Prod.fst, Prod.snd] at hfar
            linarith [hcfg.dsep_pos]
          
          have hul_2 : u_loc w ∈ Icc (-2 * cfg_ru cfg) (2 * cfg_ru cfg) :=
            ⟨by linarith [(abs_lt.mp hul_d).1, hu.1, hcfg.ru_pos],
             by linarith [(abs_lt.mp hul_d).2, hu.2, hcfg.ru_pos]⟩
          have hnice_G : IsNiceVF (augShellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α)) :=
            (isNiceVF_augShellField hcfg.r_pos hcfg.ball_sub_U (Gfam α)).1
          let γ₃ : ℝ → Ambient n := fun s =>
            (b, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg (u_loc w), s - τ_loc w))
          have hP0_γ₃ : ∀ s ∈ Icc (τ_loc w - τ_sep) (τ_loc w), Perturb α (γ₃ s) = 0 := by
            intro s hs
            by_contra hne
            have hn1 : ‖(γ₃ s).2‖ = 1 :=
              (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U F₀ b (cfg_sec cfg (u_loc w)) (s - τ_loc w)).trans
                (gcSection_props hf (u_loc w)).1
            obtain ⟨_, _, _, _, _, _, hev_pos⟩ := hPerturb_sphere_supp α b (γ₃ s).2 hn1 hne
            rcases eq_or_lt_of_le hs.2 with rfl | hlt_s
            · dsimp [γ₃] at hev_pos
              rw [sub_self, shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F₀, cfg_sec,
                (gcSection_props hf (u_loc w)).2.2.1] at hev_pos
              exact lt_irrefl 0 hev_pos
            · have hneg_ev := (cfg_ev_sign_of_sec hcfg hG₀ hb_32 hul_2
                ⟨by linarith [hs.1, hτ_sep], by linarith [hs.2, hτ_sep]⟩).1 (sub_neg.mpr hlt_s)
              dsimp [γ₃] at hev_pos
              linarith
          have hγ₃_sol : ∀ s ∈ Icc (τ_loc w - τ_sep) (τ_loc w),
              HasDerivAt γ₃ (augShellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (γ₃ s)) s := by
            intro s hs
            have hn1 : ‖(γ₃ s).2‖ = 1 :=
              (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U F₀ b (cfg_sec cfg (u_loc w)) (s - τ_loc w)).trans
                (gcSection_props hf (u_loc w)).1
            have hd_F₀ := ((hasDerivAt_shellFlow_time hcfg.r_pos hcfg.ball_sub_U F₀ b
              (cfg_sec cfg (u_loc w)) (s - τ_loc w)).scomp s ((hasDerivAt_id s).sub_const (τ_loc w))).congr_deriv
              (one_smul ℝ _)
            rw [shellField_eq_on_sphere hcfg.r_pos hcfg.ball_sub_U F₀ hb_32 hn1] at hd_F₀
            have hsh_G : shellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (γ₃ s) = F₀.field (γ₃ s) := by
              rw [shellField_eq_on_sphere hcfg.r_pos hcfg.ball_sub_U (Gfam α) hb_32 hn1]
              change F₀.field (γ₃ s) + Perturb α (γ₃ s) = F₀.field (γ₃ s)
              rw [hP0_γ₃ s hs, add_zero]
            rw [augShellField, hsh_G]
            exact (hasDerivAt_const s b).prodMk hd_F₀
          have heq_end_aug := globalFlow_eq_of_sol_Icc_left hnice_G
            (fun t ht => (hγ₃_sol t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hγ₃_sol t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
          have hγ₃_top : γ₃ (τ_loc w) =
              globalFlow (augShellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α))
                ((b, cfg_sec cfg w), τ_loc w) := by
            refine Prod.ext
              (augShellField_fst_flow hcfg.r_pos hcfg.ball_sub_U (Gfam α) b (cfg_sec cfg w) (τ_loc w)).symm ?_
            dsimp [γ₃]
            rw [sub_self, shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F₀]
            exact hret_w.symm
          have hP0_end : ∀ s ∈ Icc (τ_loc w - τ_sep) (τ_loc w),
              Perturb α (b, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg w, s)) = 0 := by
            intro s hs
            have heq_s := heq_end_aug s hs
            rw [hγ₃_top, globalFlow_add hnice_G, show τ_loc w + (s - τ_loc w) = s by ring] at heq_s
            have heq_snd : (γ₃ s).2 =
                shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg w, s) :=
              congr_arg Prod.snd heq_s
            rw [← heq_snd]
            exact hP0_γ₃ s hs
          
          have hnice_F₀ : IsNiceVF (augShellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀) :=
            (isNiceVF_augShellField hcfg.r_pos hcfg.ball_sub_U F₀).1
          let γ_full : ℝ → Ambient n := fun s =>
            (b, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos (Gfam α) (b, cfg_sec cfg w, s))
          have hγ_full_sol : ∀ s ∈ Icc τ_sep (τ_loc w),
              HasDerivAt γ_full (augShellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (γ_full s)) s := by
            intro s hs
            have hn1 : ‖(γ_full s).2‖ = 1 :=
              (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U (Gfam α) b (cfg_sec cfg w) s).trans
                (gcSection_props hf w).1
            have hP0_s : Perturb α (γ_full s) = 0 := by
              by_cases hle : s ≤ τ_loc w - τ_sep
              · exact hP0_mid s ⟨hs.1, hle⟩
              · exact hP0_end s ⟨le_of_not_ge hle, hs.2⟩
            have hd_G := hasDerivAt_shellFlow_time hcfg.r_pos hcfg.ball_sub_U (Gfam α) b (cfg_sec cfg w) s
            rw [shellField_eq_on_sphere hcfg.r_pos hcfg.ball_sub_U (Gfam α) hb_32 hn1] at hd_G
            have hG_eq : (Gfam α).field (γ_full s) =
                shellField (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (γ_full s) := by
              rw [shellField_eq_on_sphere hcfg.r_pos hcfg.ball_sub_U F₀ hb_32 hn1]
              change F₀.field (γ_full s) + Perturb α (γ_full s) = F₀.field (γ_full s)
              rw [hP0_s, add_zero]
            rw [hG_eq] at hd_G
            exact (hasDerivAt_const s b).prodMk hd_G
          have heq_full_aug := globalFlow_eq_on_closed_interval hnice_F₀ (by linarith [hτw_gt, hτ_sep])
            hγ_full_sol (τ_loc w) ⟨by linarith [hτw_gt, hτ_sep], le_rfl⟩
          have heq_full_snd := congr_arg Prod.snd heq_full_aug
          dsimp [γ_full] at heq_full_snd
          rw [hret_w, hflow_match_sep α hα1 b hb w hw_98] at heq_full_snd
          change cfg_sec cfg (u_loc w) =
            shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀
              (b, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀
                (b, cfg_sec cfg (w + kickPoly α w), τ_sep), τ_loc w - τ_sep) at heq_full_snd
          rw [shellFlow_add hcfg.r_pos hcfg.ball_sub_U F₀,
            show τ_sep + (τ_loc w - τ_sep) = τ_loc w by ring] at heq_full_snd
          have happ := congr_arg
            (fun z => shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, z, -τ_loc w)) heq_full_snd
          rw [shellFlow_add hcfg.r_pos hcfg.ball_sub_U F₀, add_neg_cancel,
            shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F₀] at happ
          exact happ
        have h_at_u : shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg u, -T) =
            cfg_sec cfg (u + kickPoly α u) := by
          have := heq_back_w u ⟨by simpa only [sub_self, abs_zero] using lt_min (half_pos hr_w_pos) (show 0 < cfg_ru cfg / 8 by positivity [hcfg.ru_pos]),
            by simp [hτ_loc_u, lt_min (half_pos hr_w_pos) hτ_sep],
            by simp [hu_loc_u, half_pos hcfg.ru_pos],
            by rw [hτ_loc_u, hu_loc_u]; exact hB1⟩
          rwa [hu_loc_u, hτ_loc_u] at this
        refine ⟨τ_loc, u_loc, hu_loc_cd, hτ_loc_cont, hτ_loc_u, hu_loc_u, hjet_zero, h_at_u, ?_⟩
        exact hev_w_near.mono heq_back_w
      
      let μ₁ : Measure (Parameters n × ℝ) := (volume : Measure (Parameters n)).prod (volume : Measure ℝ)
      have : μ₁.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
      let μ : Measure (KickSpace n) := μ₁.prod (volume : Measure ℝ)
      have : μ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
      let K_box : Set (Parameters n × ℝ × ℝ) :=
        closedBall (cfg_a cfg) (cfg_r cfg) ×ˢ
          (Icc (-cfg_ru cfg) (cfg_ru cfg) ×ˢ Icc (cfg_Tlo cfg) (cfg_Thi cfg))
      have hK_box_comp : IsCompact K_box :=
        (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
      let S_sec : Set Point := cfg_sec cfg '' Icc (-5 * cfg_ru cfg / 4) (5 * cfg_ru cfg / 4)
      have hS_sec_comp : IsCompact S_sec :=
        isCompact_Icc.image (contDiff_gcSection _ _).continuous
      have hback_chart : ∀ q : K_box,
          ∃ (W_q : Set (Parameters n × ℝ × ℝ)) (Bad_q : Set (KickSpace n)),
            IsOpen W_q ∧ (q : Parameters n × ℝ × ℝ) ∈ W_q ∧
            μ Bad_q = 0 ∧
            (∀ α ∈ ball (0 : KickSpace n) δ_α1,
              (∃ p ∈ W_q, p ∈ BadSet cfg hcfg (Gfam α)) → α ∈ Bad_q) := by
        rintro ⟨⟨b₀, u₀, T₀⟩, hb₀, hu₀, hT₀⟩
        let x₀ : Point := shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, -T₀)
        by_cases hx₀_in : x₀ ∈ S_sec
        · 
          rcases hx₀_in with ⟨w₀, hw₀, hw₀_eq⟩
          let H_back : (Parameters n × ℝ) × ℝ → ℝ := fun r =>
            -⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (r.1.1, cfg_sec cfg r.1.2, -r.2)⟫
          have hH_back_cd : ContDiffOn ℝ ∞ H_back univ := by
            refine (contDiff_const.inner ℝ ?_).neg.contDiffOn
            exact (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).comp
              ((contDiff_fst.comp contDiff_fst).prodMk
                (((contDiff_gcSection _ _).comp (contDiff_snd.comp contDiff_fst)).prodMk
                  contDiff_snd.neg))
          have hb₀_32 : b₀ ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2) :=
            closedBall_subset_closedBall (by linarith [hcfg.r_pos]) hb₀
          have hw₀_2 : w₀ ∈ Icc (-2 * cfg_ru cfg) (2 * cfg_ru cfg) :=
            ⟨by linarith [hw₀.1, hcfg.ru_pos], by linarith [hw₀.2, hcfg.ru_pos]⟩
          have hshift_back0 : ∀ s : ℝ,
              shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, -s) =
              shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg w₀, T₀ - s) := by
            intro s
            have hsp : -s = -T₀ + (T₀ - s) := by ring
            rw [hsp, ← shellFlow_add hcfg.r_pos hcfg.ball_sub_U F₀]
            congr 2
            exact Prod.ext hw₀_eq.symm rfl
          have hneg_0 : H_back ((b₀, u₀), T₀ - τ_sep) < 0 := by
            dsimp [H_back]
            rw [hshift_back0, show T₀ - (T₀ - τ_sep) = τ_sep by ring]
            have hpos := (cfg_ev_sign_of_sec hcfg hG₀ hb₀_32 hw₀_2 ⟨by linarith, by linarith⟩).2.1 hτ_sep
            linarith
          have hpos_0 : 0 < H_back ((b₀, u₀), T₀ + τ_sep) := by
            dsimp [H_back]
            rw [hshift_back0, show T₀ - (T₀ + τ_sep) = -τ_sep by ring]
            have hneg := (cfg_ev_sign_of_sec (t := -τ_sep) hcfg hG₀ hb₀_32 hw₀_2 ⟨by linarith, by linarith⟩).1 (by linarith)
            linarith
          have hdist_0 : ∀ s ∈ Icc (T₀ - τ_sep) (T₀ + τ_sep),
              dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg u₀, -s))
                (cfg_q0 cfg) < 2 * cfg_ru cfg := by
            intro s hs
            rw [hshift_back0]
            have htr := cfg_traj_near_and_trans (t := T₀ - s) hcfg hG₀ hb₀_32 (gcSection_props hf w₀).1
              (by
                have hd := gcSection_dist_le hf w₀ 0
                rw [gcSection_zero, sub_zero] at hd
                exact le_trans hd (by linarith [abs_le.mpr ⟨by linarith [hw₀.1], hw₀.2⟩, hcfg.ru_pos]))
              ⟨by linarith [hs.2, hτ_sep], by linarith [hs.1, hτ_sep]⟩
            have hM_s : cfg_M cfg * |T₀ - s| ≤ cfg_ru cfg / 8 := by
              have habs : |T₀ - s| ≤ τ_sep := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
              have hMp := hcfg.M_pos
              calc cfg_M cfg * |T₀ - s|
                _ ≤ cfg_M cfg * τ_sep := mul_le_mul_of_nonneg_left habs hMp.le
                _ = cfg_M cfg * (cfg_ru cfg / (8 * cfg_M cfg)) := rfl
                _ = cfg_ru cfg / 8 := by field_simp [hMp.ne']
            have hd_w0 : dist (cfg_sec cfg w₀) (cfg_q0 cfg) ≤ 5 * cfg_ru cfg / 4 := by
              have hd := gcSection_dist_le hf w₀ 0
              rw [gcSection_zero, sub_zero] at hd
              exact le_trans hd (abs_le.mpr ⟨by linarith [hw₀.1], hw₀.2⟩)
            calc dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀, cfg_sec cfg w₀, T₀ - s)) (cfg_q0 cfg)
              _ ≤ dist _ (cfg_sec cfg w₀) + dist (cfg_sec cfg w₀) (cfg_q0 cfg) := dist_triangle _ _ _
              _ ≤ cfg_ru cfg / 8 + 5 * cfg_ru cfg / 4 := add_le_add (le_trans htr.2.1 hM_s) hd_w0
              _ < 2 * cfg_ru cfg := by linarith [hcfg.ru_pos]
          
          have hfl_cont : Continuous (fun r : (Parameters n × ℝ) × ℝ =>
              shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (r.1.1, cfg_sec cfg r.1.2, -r.2)) :=
            (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).continuous.comp
              ((continuous_fst.comp continuous_fst).prodMk
                (((contDiff_gcSection _ _).continuous.comp (continuous_snd.comp continuous_fst)).prodMk
                  continuous_snd.neg))
          obtain ⟨r_tb, hr_tb_pos, htb_sub⟩ :=
            (isCompact_singleton.prod isCompact_Icc : IsCompact ({(b₀, u₀)} ×ˢ Icc (T₀ - τ_sep) (T₀ + τ_sep))).exists_thickening_subset_open
              (isOpen_lt (hfl_cont.dist continuous_const) continuous_const)
              (by
                rintro ⟨p_x, s_x⟩ ⟨hp_eq, hs_x⟩
                have hp' : p_x = (b₀, u₀) := mem_singleton_iff.mp hp_eq
                subst hp'
                exact hdist_0 s_x hs_x)
          have hHn_cont : Continuous (fun p : Parameters n × ℝ => H_back (p, T₀ - τ_sep)) :=
            hH_back_cd.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => trivial)
          have hHp_cont : Continuous (fun p : Parameters n × ℝ => H_back (p, T₀ + τ_sep)) :=
            hH_back_cd.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => trivial)
          obtain ⟨r_sg, hr_sg_pos, hrsg_sub⟩ := Metric.isOpen_iff.mp
            (((isOpen_ball (x := cfg_a cfg) (ε := 11 * cfg_r cfg / 8)).prod (isOpen_Ioo (a := -3 * cfg_ru cfg / 2) (b := 3 * cfg_ru cfg / 2))).inter
              ((isOpen_lt hHn_cont continuous_const).inter (isOpen_lt continuous_const hHp_cont)))
            (b₀, u₀)
            ⟨⟨Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hb₀) (by linarith [hcfg.r_pos])),
              ⟨by linarith [hu₀.1, hcfg.ru_pos], by linarith [hu₀.2, hcfg.ru_pos]⟩⟩, hneg_0, hpos_0⟩
          let r_bu : ℝ := min r_tb r_sg / 2
          have hr_bu_pos : 0 < r_bu := by positivity
          let V_bu : Set (Parameters n × ℝ) := ball (b₀, u₀) r_bu
          have hV_bu_open : IsOpen V_bu := isOpen_ball
          have hV_bu_near : ∀ p ∈ V_bu, ∀ s ∈ Icc (T₀ - τ_sep) (T₀ + τ_sep),
              dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, -s))
                (cfg_q0 cfg) < 2 * cfg_ru cfg := by
            intro p hp s hs
            have hmem : (p, s) ∈ Metric.thickening r_tb ({(b₀, u₀)} ×ˢ Icc (T₀ - τ_sep) (T₀ + τ_sep)) := by
              refine Metric.mem_thickening_iff.mpr ⟨((b₀, u₀), s), ⟨rfl, hs⟩, ?_⟩
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              exact lt_of_lt_of_le (Metric.mem_ball.mp hp) (by dsimp [r_bu]; linarith [min_le_left r_tb r_sg])
            have hres := htb_sub hmem
            dsimp at hres
            exact hres
          have hV_bu_sg : ∀ p ∈ V_bu,
              p ∈ ball (cfg_a cfg) (11 * cfg_r cfg / 8) ×ˢ Ioo (-3 * cfg_ru cfg / 2) (3 * cfg_ru cfg / 2) ∧
              H_back (p, T₀ - τ_sep) < 0 ∧
              0 < H_back (p, T₀ + τ_sep) :=
            fun p hp => hrsg_sub (ball_subset_ball (by dsimp [r_bu]; linarith [min_le_right r_tb r_sg]) hp)
          have hV_bu_deriv : ∀ p ∈ V_bu, ∀ s ∈ Icc (T₀ - τ_sep) (T₀ + τ_sep),
              0 < deriv (fun r => H_back (p, r)) s := by
            intro p hp s hs
            have hb_32 : p.1 ∈ closedBall (cfg_a cfg) (3 * cfg_r cfg / 2) :=
              Metric.mem_closedBall.mpr
                (le_of_lt (lt_trans (Metric.mem_ball.mp (hV_bu_sg p hp).1.1) (by linarith [hcfg.r_pos])))
            have hn1 : ‖shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, -s)‖ = 1 :=
              (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U F₀ p.1 (cfg_sec cfg p.2) (-s)).trans
                (gcSection_props hf p.2).1
            have hd_sh := ((hasDerivAt_shellFlow_time hcfg.r_pos hcfg.ball_sub_U F₀ p.1 (cfg_sec cfg p.2) (-s)).scomp
              s (hasDerivAt_neg s))
            rw [shellField_eq_on_sphere hcfg.r_pos hcfg.ball_sub_U F₀ hb_32 hn1] at hd_sh
            have hd_H : HasDerivAt (fun r => H_back (p, r))
                ⟪cfg_ev cfg, F₀.field (p.1, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, -s))⟫ s :=
              (((hasDerivAt_const s (cfg_ev cfg)).inner ℝ hd_sh).neg).congr_deriv (by simp)
            rw [hd_H.deriv]
            exact lt_of_lt_of_le hcfg.c_pos (hG₀.1 p.1 hb_32 _
              (Metric.mem_closedBall.mpr (le_of_lt (lt_trans (hV_bu_near p hp s hs) (by linarith [hcfg.ru_pos])))))
          let τ_back : Parameters n × ℝ → ℝ := root1D T₀ τ_sep H_back
          let u_back : Parameters n × ℝ → ℝ := fun p =>
            smoothArcsin ⟪cfg_eu cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀
              (p.1, cfg_sec cfg p.2, -τ_back p)⟫
          have hτ_back_cd : ContDiffOn ℝ ∞ τ_back V_bu :=
            (contDiffOn_root1D hV_bu_open hτ_sep isOpen_univ (subset_univ _) hH_back_cd
              (fun p hp => (hV_bu_sg p hp).2.1) (fun p hp => (hV_bu_sg p hp).2.2) hV_bu_deriv).1
          have hback_spec : ∀ p ∈ V_bu,
              τ_back p ∈ Ioo (T₀ - τ_sep) (T₀ + τ_sep) ∧
              |u_back p| < 1 ∧
              shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, -τ_back p) =
                cfg_sec cfg (u_back p) ∧
              (∀ s ∈ Icc (T₀ - τ_sep) (T₀ + τ_sep), H_back (p, s) = 0 → s = τ_back p) := by
            intro p hp
            have hcs : ContinuousOn (fun s => H_back (p, s)) (Icc (T₀ - τ_sep) (T₀ + τ_sep)) :=
              hH_back_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (mapsTo_univ _ _)
            obtain ⟨hτ_ioo, hτ_z, hτ_uniq⟩ := root1D_exists_unique hτ_sep hcs
              (hV_bu_sg p hp).2.1 (hV_bu_sg p hp).2.2
              (fun s hs => hV_bu_deriv p hp s ⟨hs.1.le, hs.2.le⟩)
            have hn1 : ‖shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, -τ_back p)‖ = 1 :=
              (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U F₀ p.1 (cfg_sec cfg p.2) (-τ_back p)).trans
                (gcSection_props hf p.2).1
            have hev_z : ⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, -τ_back p)⟫ = 0 := by
              have hz : -⟪cfg_ev cfg, _⟫ = 0 := hτ_z; linarith
            have hd_lt : dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, -τ_back p))
                (cfg_q0 cfg) < 1 / 2 :=
              lt_of_lt_of_le (hV_bu_near p hp _ ⟨hτ_ioo.1.le, hτ_ioo.2.le⟩) (by linarith [hcfg.ru_le])
            obtain ⟨heu_ioo, hsec_eq⟩ := gcSection_of_near_q0 hf hn1 hev_z hd_lt
            exact ⟨hτ_ioo, abs_lt.mpr (contDiffOn_smoothArcsin.2 _ heu_ioo).1, hsec_eq, hτ_uniq⟩
          have hu_back_cd : ContDiffOn ℝ ∞ u_back V_bu := by
            have hpt_cd : ContDiffOn ℝ ∞
                (fun p : Parameters n × ℝ =>
                  shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, -τ_back p)) V_bu :=
              (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).contDiffOn.comp
                (contDiff_fst.contDiffOn.prodMk
                  (((contDiff_gcSection _ _).comp contDiff_snd).contDiffOn.prodMk hτ_back_cd.neg))
                (mapsTo_univ _ _)
            refine contDiffOn_smoothArcsin.1.comp (contDiff_const.contDiffOn.inner ℝ hpt_cd) fun p hp => ?_
            have hτ_ioo := (hback_spec p hp).1
            have hn1 : ‖shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, -τ_back p)‖ = 1 :=
              (shellFlow_norm_eq hcfg.r_pos hcfg.ball_sub_U F₀ p.1 (cfg_sec cfg p.2) (-τ_back p)).trans
                (gcSection_props hf p.2).1
            have hd_lt : dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, -τ_back p))
                (cfg_q0 cfg) < 1 / 2 :=
              lt_of_lt_of_le (hV_bu_near p hp _ ⟨hτ_ioo.1.le, hτ_ioo.2.le⟩) (by linarith [hcfg.ru_le])
            have hev_z : ⟪cfg_ev cfg, shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2, -τ_back p)⟫ = 0 := by
              rw [(hback_spec p hp).2.2.1]; exact (gcSection_props hf (u_back p)).2.2.1
            exact (gcSection_of_near_q0 hf hn1 hev_z hd_lt).1
          
          let Δ_back : Parameters n × ℝ → ℝ := fun p => u_back p - p.2
          have hΔ_back_cd : ContDiffOn ℝ ∞ Δ_back V_bu := hu_back_cd.sub contDiff_snd.contDiffOn
          let d_fn : Parameters n × ℝ → ℕ → ℝ := fun p m =>
            iteratedFDeriv ℝ m Δ_back p (fun _ => ((0 : Parameters n), (1 : ℝ)))
          have hd_fn_cd : ∀ m : ℕ, ContDiffOn ℝ ∞ (fun p => d_fn p m) V_bu := by
            intro m
            let ev_m : ((Parameters n × ℝ) [×m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
              ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Parameters n × ℝ) ℝ
                (fun _ => ((0 : Parameters n), (1 : ℝ)))
            have hifd_cd : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ m Δ_back) V_bu := fun p hp =>
              ((hΔ_back_cd.contDiffAt (hV_bu_open.mem_nhds hp)).iteratedFDeriv_right
                (by exact_mod_cast (le_top : (⊤ : ℕ∞) + (m : ℕ∞) ≤ ⊤))).contDiffWithinAt
            exact ev_m.contDiff.comp_contDiffOn hifd_cd
          let c_fn : Parameters n × ℝ → ℕ → ℝ := fun p k =>
            ∑ m ∈ Finset.Ico k (n + 2),
              (d_fn p m / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) * (-p.2) ^ (m - k)
          have hc_fn_cd : ∀ k ≤ n + 1, ContDiffOn ℝ ∞ (fun p => c_fn p k) V_bu := by
            intro k _
            exact ContDiffOn.sum fun m _ =>
              (((hd_fn_cd m).div_const _).mul ((contDiff_snd.neg.pow (m - k)).contDiffOn))
          let Φ_q : Parameters n × ℝ → KickSpace n := fun p => packCoeff (n := n) (c_fn p)
          have hΦ_q_cd : ContDiffOn ℝ ∞ Φ_q V_bu := contDiffOn_packCoeff hc_fn_cd
          let W_q : Set (Parameters n × ℝ × ℝ) :=
            { p | (p.1, p.2.1) ∈ V_bu ∧ p.2.2 ∈ Ioo (T₀ - τ_sep) (T₀ + τ_sep) }
          have hW_q_open : IsOpen W_q := by
            have h1 : IsOpen { p : Parameters n × ℝ × ℝ | (p.1, p.2.1) ∈ V_bu } :=
              (isOpen_ball (x := (b₀, u₀)) (ε := r_bu)).preimage
                (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
            have h2 : IsOpen { p : Parameters n × ℝ × ℝ | p.2.2 ∈ Ioo (T₀ - τ_sep) (T₀ + τ_sep) } :=
              isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
            exact h1.inter h2
          refine ⟨W_q, Φ_q '' V_bu, hW_q_open,
            ⟨mem_ball_self hr_bu_pos, ⟨by linarith, by linarith⟩⟩,
            measure_zero_kickChart μ₁ hΦ_q_cd, ?_⟩
          intro α hα1 ⟨⟨b, u, T⟩, ⟨hbu_V, hT_ioo⟩, hbad⟩
          obtain ⟨τ_loc, u_loc, hu_loc_cd, hτ_loc_cont, hτ_loc_u, hu_loc_u, hjet_zero, _, hev_back⟩ :=
            hbad_implies_back α hα1 b u T hbad
          have hu_loc_cont : ContinuousAt u_loc u := (hu_loc_cd.of_le (by norm_cast)).continuousAt
          
          have hev_bul : ∀ᶠ w in 𝓝 u, (b, u_loc w) ∈ V_bu := by
            refine (continuousAt_const.prodMk hu_loc_cont).eventually ?_
            change V_bu ∈ 𝓝 (b, u_loc u)
            rw [hu_loc_u]
            exact hV_bu_open.mem_nhds hbu_V
          have hev_τl : ∀ᶠ w in 𝓝 u, τ_loc w ∈ Ioo (T₀ - τ_sep) (T₀ + τ_sep) := by
            refine hτ_loc_cont.eventually ?_
            rw [hτ_loc_u]
            exact isOpen_Ioo.mem_nhds hT_ioo
          have hev_w_small : ∀ᶠ w in 𝓝 u, |w| < 5 * cfg_ru cfg / 4 := by
            apply (continuous_abs.continuousAt (x := u)).eventually_lt continuousAt_const
            
            have hu_in : u ∈ Icc (-cfg_ru cfg) (cfg_ru cfg) := hbad.2.1
            exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hu_in.1], hu_in.2⟩) (by linarith [hcfg.ru_pos])
          obtain ⟨_, _, hpoly_lt⟩ := hα1_ball α hα1
          have heq_uback_comp : (fun w => u_back (b, u_loc w)) =ᶠ[𝓝 u]
              (fun w => w + kickPoly α w) := by
            filter_upwards [hev_back, hev_bul, hev_τl, hev_w_small] with w hbw_eq hbul hτl hw_sm
            have hsp_b := hback_spec (b, u_loc w) hbul
            have hHb0 : H_back ((b, u_loc w), τ_loc w) = 0 := by
              dsimp [H_back]
              rw [hbw_eq]
              exact neg_eq_zero.mpr (gcSection_props hf (w + kickPoly α w)).2.2.1
            have hτ_eq : τ_loc w = τ_back (b, u_loc w) :=
              hsp_b.2.2.2 (τ_loc w) ⟨hτl.1.le, hτl.2.le⟩ hHb0
            rw [hτ_eq, hsp_b.2.2.1] at hbw_eq
            have hpw_lt : |kickPoly α w| < cfg_ru cfg / 8 := by
              have h := hpoly_lt w ⟨by linarith [(abs_lt.mp hw_sm).1, hcfg.ru_le],
                by linarith [(abs_lt.mp hw_sm).2, hcfg.ru_le]⟩
              rwa [Real.dist_eq, zero_sub, abs_neg] at h
            have hwp_abs : |w + kickPoly α w| < 1 :=
              lt_of_le_of_lt (abs_add_le w (kickPoly α w)) (by linarith [hw_sm, hpw_lt, hcfg.ru_le])
            have hpi : 3 < Real.pi := Real.pi_gt_three
            exact gcSection_injOn hf
              ⟨by linarith [(abs_lt.mp hsp_b.2.1).1], by linarith [(abs_lt.mp hsp_b.2.1).2]⟩
              ⟨by linarith [(abs_lt.mp hwp_abs).1], by linarith [(abs_lt.mp hwp_abs).2]⟩ hbw_eq
          
          have hB_cd : ContDiffAt ℝ (n + 1 : ℕ) (fun y => u_back (b, y)) u :=
            ((hu_back_cd.contDiffAt (hV_bu_open.mem_nhds hbu_V)).comp u
              (contDiffAt_const.prodMk contDiffAt_id)).of_le
              (mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))
          have hjet_comp := iteratedDeriv_comp_eq_of_sub_id_eq_zero hB_cd hu_loc_cd hjet_zero
          have hd_eq : ∀ m ≤ n + 1, iteratedDeriv m (kickPoly α) u = d_fn (b, u) m := by
            intro m hm
            have hle_m_n1 : ((m : ℕ) : WithTop ℕ∞) ≤ (n + 1 : ℕ) := mod_cast hm
            have hle_n1_top : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤)
            have h1 : iteratedDeriv m (fun y => u_back (b, y)) u =
                iteratedDeriv m (fun w => w + kickPoly α w) u := by
              rw [← hjet_comp m hm]
              exact heq_uback_comp.iteratedDeriv_eq m
            have hP_cd_at : ContDiffAt ℝ m (kickPoly α) u :=
              (contDiff_infty.mp ((contDiff_kickPoly n).comp (contDiff_const.prodMk contDiff_id)) m).contDiffAt
            have hsub1 := iteratedDeriv_sub (x := u) (n := m)
              (f := fun y => u_back (b, y)) (g := id)
              (hB_cd.of_le hle_m_n1) (contDiffAt_id (n := m))
            have hsub2 := iteratedDeriv_sub (x := u) (n := m)
              (f := fun w => w + kickPoly α w) (g := id)
              ((contDiffAt_id (n := m)).add hP_cd_at) (contDiffAt_id (n := m))
            have hkp_eq : (fun w => w + kickPoly α w) - id = kickPoly α := by
              funext w; simp
            rw [hkp_eq] at hsub2
            have hp_eq := partial_iteratedDeriv_eq hV_bu_open (hΔ_back_cd.of_le hle_n1_top) hbu_V hm
            change iteratedDeriv m ((fun y => u_back (b, y)) - id) u = d_fn (b, u) m at hp_eq
            rw [← hp_eq, hsub1, h1, ← hsub2]
          have hc_eq : ∀ k ≤ n + 1, coeffOf α k = c_fn (b, u) k := by
            intro k hk
            rw [kickPoly_coeff_eq_of_iteratedDeriv α u k hk]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm_le : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
            dsimp only
            rw [hd_eq m hm_le]
          have hα_eq : Φ_q (b, u) = α := by
            have hp1 : packCoeff (n := n) (c_fn (b, u)) = packCoeff (n := n) (coeffOf α) := by
              dsimp [packCoeff]
              refine Prod.ext (Prod.ext ?_ (hc_eq 0 (by omega)).symm) (hc_eq 1 (by omega)).symm
              ext i
              exact (hc_eq (i.1 + 2) (by omega)).symm
            exact hp1.trans (packCoeff_coeffOf α)
          exact ⟨(b, u), hbu_V, hα_eq⟩
        · 
          have hfl_cont : Continuous (fun p : Parameters n × ℝ × ℝ =>
              shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2.1, -p.2.2)) :=
            (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F₀).continuous.comp
              (continuous_fst.prodMk
                (((contDiff_gcSection _ _).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
                  (continuous_snd.comp continuous_snd).neg))
          let W_q : Set (Parameters n × ℝ × ℝ) :=
            (fun p : Parameters n × ℝ × ℝ =>
              shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1, cfg_sec cfg p.2.1, -p.2.2)) ⁻¹' S_secᶜ
          refine ⟨W_q, ∅, hS_sec_comp.isClosed.isOpen_compl.preimage hfl_cont, hx₀_in, measure_empty, ?_⟩
          intro α hα1 ⟨⟨b, u, T⟩, hW_mem, hbad⟩
          obtain ⟨_, _, _, _, _, _, _, h_at_u, _⟩ := hbad_implies_back α hα1 b u T hbad
          obtain ⟨_, _, hpoly_lt⟩ := hα1_ball α hα1
          have hu_in : u ∈ Icc (-cfg_ru cfg) (cfg_ru cfg) := hbad.2.1
          have hpw_lt : |kickPoly α u| < cfg_ru cfg / 8 := by
            have h := hpoly_lt u ⟨by linarith [hu_in.1, hcfg.ru_le], by linarith [hu_in.2, hcfg.ru_le]⟩
            rwa [Real.dist_eq, zero_sub, abs_neg] at h
          have hmem_S : shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b, cfg_sec cfg u, -T) ∈ S_sec := by
            rw [h_at_u]
            exact ⟨u + kickPoly α u, ⟨by linarith [hu_in.1, (abs_lt.mp hpw_lt).1, hcfg.ru_pos],
              by linarith [hu_in.2, (abs_lt.mp hpw_lt).2, hcfg.ru_pos]⟩, rfl⟩
          exact False.elim (hW_mem hmem_S)
      choose W_q Bad_q hWq_open hWq_mem hBad_zero hBad_imp using hback_chart
      obtain ⟨J, hJ_cov⟩ := hK_box_comp.elim_finite_subcover W_q hWq_open
        fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hWq_mem ⟨q, hq⟩⟩
      let Bad_all : Set (KickSpace n) := ⋃ i ∈ J, Bad_q i
      have hBad_all_zero : μ Bad_all = 0 :=
        (measure_biUnion_null_iff J.countable_toSet).mpr fun i _ => hBad_zero i
      have hball_pos : 0 < μ (ball (0 : KickSpace n) δ_α1) :=
        Metric.measure_ball_pos μ (0 : KickSpace n) hδ_α1_pos
      have hdiff_ne : (ball (0 : KickSpace n) δ_α1 \ Bad_all).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty, diff_eq_empty] at hempty
        exact hball_pos.ne' (measure_mono_null hempty hBad_all_zero)
      obtain ⟨α_good, hα_in_ball, hα_not_bad⟩ := hdiff_ne
      refine ⟨Gfam α_good, (hα1_ball α_good hα_in_ball).2.1, Or.inr ?_⟩
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      have hp_box : p ∈ K_box := ⟨hp.1, hp.2.1, hp.2.2.1⟩
      obtain ⟨i, hiJ, hpW⟩ := mem_iUnion₂.mp (hJ_cov hp_box)
      exact hα_not_bad (mem_iUnion₂.mpr ⟨i, hiJ, hBad_imp i α_good hα_in_ball ⟨p, hpW, hp⟩⟩)
    · 
      exact ⟨F₀, hF₀_W, Or.inl hG₀⟩
  · exact ⟨F₀, hF₀_W, trivial⟩

lemma periodic_eq_range_through {n : ℕ} {U : Set (Parameters n)}
    {A : Parameters n} {r : ℝ} (hr : 0 < r) (hU : closedBall A (2*r) ⊆ U)
    (F : Family n U) {b : Parameters n} (hb : b ∈ closedBall A (3*r/2))
    {C : Set Point} (hC : IsPeriodicOrbit (fun x => F.field (b,x)) C)
    {x : Point} (hx : x ∈ C) :
    C = range (fun t : ℝ => shellFlow A r hr F (b,x,t)) := by
  obtain ⟨γ, _, _, _, _, rfl, hγ⟩ := hC
  obtain ⟨s,rfl⟩ := hx
  have shift (t : ℝ) : γ (s+t) = shellFlow A r hr F (b,γ s,t) := by
    let η := fun t : ℝ => γ (s+t)
    have hη : ∀ t, HasDerivAt η (F.field (b,η t)) t := fun t =>
      ((hγ (s+t)).2.scomp t ((hasDerivAt_id t).const_add s)).congr_deriv (one_smul ℝ _)
    simpa [η] using periodicOrbit_eq_shellFlow hr hU F hb (fun t => (hγ (s+t)).1) hη t
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t-s, by simpa only [add_sub_cancel] using (shift (t-s)).symm.trans (by congr 1 <;> ring)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨s+t, shift t⟩

lemma periodic_near_section_hit {n : ℕ} {U : Set (Parameters n)}
    {cfg : Config n} (hcfg : ValidConfig U cfg) (F : Family n U) (hG : Guard cfg F)
    {a : Parameters n} (ha : a ∈ ball (cfg_a cfg) (cfg_r cfg))
    {u : ℝ} (hu : u ∈ Ioo (-cfg_ru cfg) (cfg_ru cfg))
    {K : NonemptyCompacts Point} (hx : cfg_sec cfg u ∈ (K : Set Point))
    {J : Set ℝ} (hJ : J ∈ 𝓝 u) :
    ∀ᶠ p : Parameters n × NonemptyCompacts Point in 𝓝 (a,K),
      IsPeriodicOrbit (fun y => F.field (p.1,y)) (p.2 : Set Point) →
      ∃ v ∈ J, cfg_sec cfg v ∈ (p.2 : Set Point) := by
  let x := cfg_sec cfg u
  let S := fun p : (Parameters n × Point) × ℝ =>
    shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (p.1.1,p.1.2,p.2)
  have hc : Continuous S := (contDiff_shellFlow hcfg.r_pos hcfg.ball_sub_U F).continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  let vcoord := fun y : Point => Real.arcsin ⟪cfg_eu cfg, y⟫
  have hvc : Continuous vcoord := Real.continuous_arcsin.comp (continuous_const.inner continuous_id)
  have hx_v : vcoord x = u := by
    dsimp [vcoord, x, cfg_sec]
    rw [(gcSection_props hcfg.frame u).2.2.2.2.2.2, Real.arcsin_sin]
    all_goals linarith [hu.1, hu.2, hcfg.ru_le, Real.pi_gt_three]
  have hxnear : dist x (cfg_q0 cfg) < 1 / 2 := by
    have H := gcSection_dist_le hcfg.frame u 0
    rw [gcSection_zero, sub_zero] at H
    exact lt_of_le_of_lt H (by have := abs_lt.mpr hu; linarith [hcfg.ru_le])
  have hs0 : S ((a,x),0) = x := shellFlow_zero hcfg.r_pos hcfg.ball_sub_U F a x
  have hnb : {p : (Parameters n × Point) × ℝ |
      vcoord (S p) ∈ J ∧ dist (S p) (cfg_q0 cfg) < 1/2} ∈ 𝓝 ((a,x),0) := by
    apply Filter.inter_mem
    · exact (hvc.comp hc).continuousAt.preimage_mem_nhds (by simpa [hs0,hx_v] using hJ)
    · exact ((hc.dist continuous_const).continuousAt.eventually_lt continuousAt_const (by simpa [hs0] using hxnear))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnb
  let t := min (δ/2) (cfg_tau_sep cfg)
  have ht : 0 < t := lt_min (half_pos hδ) hcfg.tau_sep_pos
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hτ : t ≤ cfg_tau_sep cfg := min_le_right _ _
  have ha32 : a ∈ closedBall (cfg_a cfg) (3*cfg_r cfg/2) :=
    closedBall_subset_closedBall (by linarith [hcfg.r_pos]) (ball_subset_closedBall ha)
  have hsign (s : ℝ) (hs : s ∈ Icc (-4*cfg_tau_sep cfg) (4*cfg_tau_sep cfg)) :=
    cfg_ev_sign_of_sec hcfg hG ha32 (w := u)
      ⟨by linarith [hu.1, hcfg.ru_pos], by linarith [hu.2, hcfg.ru_pos]⟩ hs
  have hsgn (s : ℝ) : Continuous (fun q : Parameters n × Point => ⟪cfg_ev cfg,S (q,s)⟫) :=
    continuous_const.inner (hc.comp (continuous_id.prodMk continuous_const))
  have hleft := (hsgn (-t)).continuousAt (x := (a,x)) |>.eventually_lt continuousAt_const
    ((hsign (-t) ⟨by linarith [hcfg.tau_sep_pos], by linarith [hcfg.tau_sep_pos]⟩).1 (by linarith))
  have hright := continuousAt_const.eventually_lt ((hsgn t).continuousAt (x := (a,x)))
    ((hsign t ⟨by linarith [hcfg.tau_sep_pos], by linarith [hcfg.tau_sep_pos]⟩).2.1 ht)
  obtain ⟨ε,hε,hq⟩ := Metric.mem_nhds_iff.mp (hleft.and hright)
  have hb32 : ∀ᶠ p : Parameters n × NonemptyCompacts Point in 𝓝 (a,K),
      p.1 ∈ ball (cfg_a cfg) (cfg_r cfg) :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ha)
  filter_upwards [hb32, Metric.ball_mem_nhds (a,K) (lt_min hδ hε)] with p hp hnear hper
  have hprod := Metric.mem_ball.mp hnear
  rw [Prod.dist_eq] at hprod
  obtain ⟨y,hy,hyx⟩ := (nonemptyCompacts_dist_lt_imp (lt_of_le_of_lt (le_max_right _ _) hprod)).2 x hx
  have hparam := lt_of_le_of_lt (le_max_left _ _) hprod
  have hdq : dist (p.1,y) (a,x) < min δ ε := by rw [Prod.dist_eq]; exact max_lt hparam hyx
  obtain ⟨hl,hr⟩ := hq (Metric.mem_ball.mpr (lt_of_lt_of_le hdq (min_le_right _ _)))
  let f := fun s : ℝ => ⟪cfg_ev cfg,S ((p.1,y),s)⟫
  have hf : Continuous f := continuous_const.inner (hc.comp (continuous_const.prodMk continuous_id))
  obtain ⟨s,hs,hzero⟩ := intermediate_value_Icc (show -t ≤ t by linarith) hf.continuousOn ⟨le_of_lt hl,le_of_lt hr⟩
  have hballp : ((p.1,y),s) ∈ ball ((a,x),0) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (lt_of_lt_of_le hdq (min_le_left _ _)) (lt_of_le_of_lt (abs_le.mpr hs) htδ)
  obtain ⟨hv,hd⟩ := hball hballp
  have hp32 : p.1 ∈ closedBall (cfg_a cfg) (3*cfg_r cfg/2) :=
    closedBall_subset_closedBall (by linarith [hcfg.r_pos]) (ball_subset_closedBall hp)
  have heqC := periodic_eq_range_through hcfg.r_pos hcfg.ball_sub_U F hp32 hper hy
  have hmem : S ((p.1,y),s) ∈ (p.2 : Set Point) := heqC.symm ▸ mem_range_self s
  obtain ⟨γ,_,_,_,_,hC,hγ⟩ := hper
  have hnorm : ‖S ((p.1,y),s)‖ = 1 := by
    rw [hC] at hmem
    obtain ⟨q,hq⟩ := hmem
    rw [← hq]
    exact (hγ q).1
  obtain ⟨hw,heq⟩ := gcSection_of_near_q0 hcfg.frame hnorm hzero hd
  rw [(contDiffOn_smoothArcsin.2 _ hw).2.2] at heq
  exact ⟨_, hv, Set.mem_of_eq_of_mem heq.symm hmem⟩

lemma finite_order_on_return_chart {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U)
    {cfg : Config n} (hcfg : ValidConfig U cfg) {F₀ : Family n U} (hG₀ : Guard cfg F₀)
    (hopen : F₀ ∈ openSetOfConfig U cfg) {b₀ : Parameters n} {u₀ T₀ : ℝ}
    (hb₀ : b₀ ∈ closedBall (cfg_a cfg) (cfg_r cfg))
    (hu : u₀ ∈ Ioo (-cfg_ru cfg) (cfg_ru cfg)) (hT₀ : T₀ ∈ Icc (cfg_Tlo cfg) (cfg_Thi cfg))
    (hB1 : shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀,cfg_sec cfg u₀,T₀) = cfg_sec cfg u₀)
    (hB2 : ∀ t ∈ Icc (cfg_tau_sep cfg) (T₀-cfg_tau_sep cfg),
      ∀ w ∈ Icc (-3*cfg_ru cfg/2) (3*cfg_ru cfg/2),
        cfg_dsep cfg ≤ dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (b₀,cfg_sec cfg u₀,t))
          (cfg_sec cfg w)) :
    ∃ (r : ℝ) (m : ℕ) (P τ : Parameters n × ℝ → ℝ), 0 < r ∧ m ≤ n+1 ∧
      ∀ p ∈ ball (b₀,u₀) r,
        ContDiffAt ℝ m (fun w => P (p.1,w) - w) p.2 ∧
        iteratedDeriv m (fun w => P (p.1,w) - w) p.2 ≠ 0 ∧
        P p ∈ Ioo (-cfg_ru cfg) (cfg_ru cfg) ∧
        shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F₀ (p.1,cfg_sec cfg p.2,τ p) = cfg_sec cfg (P p) := by
  letI := smoothTopology n U
  have hu₀ := Ioo_subset_Icc_self hu
  have hnot_bad : (b₀,u₀,T₀) ∉ BadSet cfg hcfg F₀ := by
    have H : ¬ Guard cfg F₀ ∨ BadSet cfg hcfg F₀ = ∅ := by
      simpa [openSetOfConfig, hcfg] using hopen
    rw [H.resolve_left (not_not_intro hG₀)]
    exact notMem_empty _
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (lt_trans (by positivity [hcfg.tau_sep_pos]) hcfg.Tlo_gt) hT₀.1
  obtain ⟨r_bu, τ_ret, u_ret, hr_bu_pos, _, hτ_at_0, hu_at_0, ⟨hgood_F₀, _⟩, _⟩ :=
    exists_local_return_chart hU hcfg hG₀ hb₀ hu₀ hT₀_pos hB1
  have hnot_B3 : ¬ (∀ m ≤ n + 1, iteratedDeriv m (fun w => u_ret F₀ (b₀, w) - w) u₀ = 0) := by
    intro hall_zero
    apply hnot_bad
    refine ⟨hb₀, hu₀, hT₀, hB1, hB2, fun w => τ_ret F₀ (b₀, w), fun w => u_ret F₀ (b₀, w), ?_⟩
    have h0_mem : (b₀, u₀) ∈ ball (b₀, u₀) (2 * r_bu) := mem_ball_self (by positivity)
    have hu_cd_at : ContDiffAt ℝ ∞ (fun w => u_ret F₀ (b₀, w)) u₀ :=
      (hgood_F₀.2.1.contDiffAt (isOpen_ball.mem_nhds h0_mem)).comp u₀
        (contDiffAt_const.prodMk contDiffAt_id)
    have hτ_cont_at : ContinuousAt (fun w => τ_ret F₀ (b₀, w)) u₀ :=
      (hgood_F₀.1.continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem)).comp
        (continuousAt_const.prodMk continuousAt_id)
    have hev_w : ∀ᶠ w in 𝓝 u₀, (b₀, w) ∈ ball (b₀, u₀) (2 * r_bu) :=
      (continuousAt_const.prodMk continuousAt_id).eventually (isOpen_ball.mem_nhds h0_mem)
    refine ⟨hu_cd_at.of_le (mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤)),
      hτ_cont_at, hτ_at_0, ?_, hall_zero⟩
    filter_upwards [hev_w] with w hw
    exact (hgood_F₀.2.2 (b₀, w) hw).2.2.1
  push Not at hnot_B3
  obtain ⟨m_star, hm_le, hm_ne⟩ := hnot_B3
  let c_jet : ℝ := ‖iteratedDeriv m_star (fun w => u_ret F₀ (b₀, w) - w) u₀‖
  have hc_jet_pos : 0 < c_jet := norm_pos_iff.mpr hm_ne
  
  let ΔF₀ : Parameters n × ℝ → ℝ := fun p => u_ret F₀ p - p.2
  have hΔF₀_cd : ContDiffOn ℝ ∞ ΔF₀ (ball (b₀, u₀) (2 * r_bu)) :=
    hgood_F₀.2.1.sub contDiff_snd.contDiffOn
  let eval_v : ((Parameters n × ℝ) [×m_star]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m_star => Parameters n × ℝ) ℝ
      (fun _ => ((0 : Parameters n), (1 : ℝ)))
  have hpart_cont : ContinuousOn
      (fun p => eval_v (iteratedFDeriv ℝ m_star ΔF₀ p)) (ball (b₀, u₀) (2 * r_bu)) := by
    have hc_within : ContinuousOn
        (iteratedFDerivWithin ℝ m_star ΔF₀ (ball (b₀, u₀) (2 * r_bu)))
        (ball (b₀, u₀) (2 * r_bu)) :=
      hΔF₀_cd.continuousOn_iteratedFDerivWithin (mod_cast le_top) isOpen_ball.uniqueDiffOn
    have hc_ifd : ContinuousOn (iteratedFDeriv ℝ m_star ΔF₀) (ball (b₀, u₀) (2 * r_bu)) :=
      hc_within.congr fun z hz =>
        (iteratedFDerivWithin_of_isOpen m_star isOpen_ball hz).symm
    exact eval_v.continuous.comp_continuousOn hc_ifd
  have h0_mem_2 : (b₀, u₀) ∈ ball (b₀, u₀) (2 * r_bu) := mem_ball_self (by positivity)
  have hle_m_n1 : ((m_star : ℕ) : WithTop ℕ∞) ≤ (n + 1 : ℕ) := mod_cast hm_le
  have hle_n1_top : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤)
  have hval_0 : ‖eval_v (iteratedFDeriv ℝ m_star ΔF₀ (b₀, u₀))‖ = c_jet := by
    have hp_eq := partial_iteratedDeriv_eq isOpen_ball (hΔF₀_cd.of_le hle_n1_top) h0_mem_2 hm_le
    dsimp [eval_v, ΔF₀, c_jet]
    rw [← hp_eq]
  have hopen_jet : IsOpen { p ∈ ball (b₀, u₀) r_bu |
      2 * c_jet / 3 < ‖eval_v (iteratedFDeriv ℝ m_star ΔF₀ p)‖ } :=
    (hpart_cont.mono (ball_subset_ball (by linarith))).norm.isOpen_inter_preimage
      isOpen_ball isOpen_Ioi
  obtain ⟨r_in, hr_in_pos, hr_in_sub⟩ := Metric.isOpen_iff.mp hopen_jet (b₀, u₀)
    ⟨mem_ball_self hr_bu_pos, by rw [hval_0]; linarith⟩

  have hPnb : ∀ᶠ p in 𝓝 (b₀,u₀), u_ret F₀ p ∈ Ioo (-cfg_ru cfg) (cfg_ru cfg) :=
    (hgood_F₀.2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem_2)).eventually
      (isOpen_Ioo.mem_nhds (hu_at_0.symm ▸ hu))
  obtain ⟨r, hr, hrad⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.ball_mem_nhds (b₀,u₀) hr_in_pos) hPnb)
  refine ⟨r,m_star,u_ret F₀,τ_ret F₀,hr,hm_le,?_⟩
  intro p hp
  obtain ⟨hp0, hp_out⟩ := hrad hp
  obtain ⟨hp1, hjet⟩ := hr_in_sub hp0
  have hp2 := ball_subset_ball (show r_bu ≤ 2*r_bu by linarith) hp1
  have hc := (hΔF₀_cd.contDiffAt (isOpen_ball.mem_nhds hp2)).comp p.2
    (contDiffAt_const (c := p.1) |>.prodMk contDiffAt_id)
  refine ⟨hc.of_le (hle_m_n1.trans hle_n1_top), ?_, hp_out, (hgood_F₀.2.2 p hp2).2.2.1⟩
  have heq := partial_iteratedDeriv_eq isOpen_ball (hΔF₀_cd.of_le hle_n1_top) hp2 hm_le
  change iteratedDeriv m_star (fun w => ΔF₀ (p.1,w)) p.2 ≠ 0
  rw [heq]
  exact norm_pos_iff.mp (lt_trans (by positivity : 0 < 2*c_jet/3) hjet)

def direction (p : Point) : Point := ‖p‖⁻¹ • p

def normalDirection (q v : Point) : Point :=
  direction (v - ⟪direction q,v⟫ • direction q)

lemma rational_frames_approx {x v : Point} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (hxv : ⟪x,v⟫ = 0) {W : Set (Point × Point)} (hW : W ∈ 𝓝 (x,v)) :
    ∃ (q w : Fin 3 → ℚ), ratPoint q ≠ 0 ∧
      ratPoint w - ⟪direction (ratPoint q),ratPoint w⟫ • direction (ratPoint q) ≠ 0 ∧
      (direction (ratPoint q), normalDirection (ratPoint q) (ratPoint w)) ∈ W := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have hdir (y : Point) (hy : y ≠ 0) : ContinuousAt direction y :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hy)).smul continuousAt_id
  have hd_x : direction x = x := by simp [direction,hx]
  have hd_v : direction v = v := by simp [direction,hv]
  let R := fun p : Point × Point => p.2 - ⟪direction p.1,p.2⟫ • direction p.1
  have hRx : R (x,v) = v := by simp [R,hd_x,hxv]
  have hD : ContinuousAt (fun p : Point × Point => direction p.1) (x,v) := ContinuousAt.comp (g := direction) (f := Prod.fst) (hdir x hx0) (continuousAt_fst (p := (x,v)))
  have hR : ContinuousAt R (x,v) :=
    continuousAt_snd.sub ((hD.inner (𝕜 := ℝ) continuousAt_snd).smul hD)
  have he : ContinuousAt (fun p : Point × Point => (direction p.1, direction (R p))) (x,v) :=
    hD.prodMk ((hdir _ (hRx.trans_ne hv0)).comp hR)
  have hN := he.preimage_mem_nhds (by simpa [hRx,hd_x,hd_v] using hW)
  have hV : ∀ᶠ p : Point × Point in 𝓝 (x,v), R p ≠ 0 :=
    hR.eventually_ne (hRx.trans_ne hv0)
  have hnear := Filter.inter_mem hN (Filter.inter_mem ((continuous_fst.continuousAt (x := (x,v))).eventually_ne hx0) hV)
  obtain ⟨p,hp⟩ := (denseRange_ratPoint.prodMap denseRange_ratPoint).mem_nhds hnear
  exact ⟨p.1,p.2,hp.2.1,hp.2.2,hp.1⟩

lemma periodic_at_arbitrary_time {n : ℕ} {U : Set (Parameters n)}
    {A : Parameters n} {r : ℝ} (hr : 0 < r) (hU : closedBall A (2*r) ⊆ U)
    (F : Family n U) {a : Parameters n} (ha : a ∈ closedBall A (3*r/2))
    {γ : ℝ → Point} (hγ : ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (a,γ t)) t)
    (s t : ℝ) :
    shellFlow A r hr F (a,γ s,t) = γ (s+t) := by
  let η := fun t : ℝ => γ (s+t)
  have hη : ∀ t, HasDerivAt η (F.field (a,η t)) t := fun t =>
    ((hγ (s+t)).2.scomp t ((hasDerivAt_id t).const_add s)).congr_deriv (one_smul ℝ _)
  simpa [η] using (periodicOrbit_eq_shellFlow hr hU F ha (fun t => (hγ (s+t)).1) hη t).symm

lemma no_short_return {n : ℕ} {U : Set (Parameters n)}
    {A : Parameters n} {r : ℝ} (hr : 0 < r) (hU : closedBall A (2*r) ⊆ U)
    (F : Family n U) {a : Parameters n} (ha : a ∈ closedBall A (3*r/2))
    {γ : ℝ → Point} (hγ : ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (a,γ t)) t)
    {T : ℝ} (hinj : InjOn γ (Ico 0 T)) (s : ℝ) {t : ℝ} (ht : 0 < t) (htT : t < T) :
    γ (s+t) ≠ γ s := by
  intro h
  have E := congrArg (fun z => shellFlow A r hr F (a,z,-s)) h
  change shellFlow A r hr F (a,γ (s+t),-s) = shellFlow A r hr F (a,γ s,-s) at E
  rw [periodic_at_arbitrary_time hr hU F ha hγ, periodic_at_arbitrary_time hr hU F ha hγ,
    show (s+t)+ -s = t by ring, add_neg_cancel] at E
  exact ht.ne' (hinj ⟨ht.le,htT⟩ ⟨le_rfl,ht.trans htT⟩ E)

lemma rational_section_hits_curve {γ : ℝ → Point} {v V : Point} (hunit : ∀ t, ‖γ t‖ = 1)
    (hγ : Continuous γ) (hγ' : HasDerivAt γ V 0)
    (hv : ‖v‖ = 1) (hxv : ⟪γ 0,v⟫ = 0) (hder : 0 < ⟪v,V⟫)
    {W : Set (Point × Point)} (hW : W ∈ 𝓝 (γ 0,v)) {ru : ℝ} (hru : 0 < ru) :
    ∃ (q w : Fin 3 → ℚ) (s u : ℝ),
      let q₀ := direction (ratPoint q)
      let e := normalDirection (ratPoint q) (ratPoint w)
      ratPoint q ≠ 0 ∧ ratPoint w - ⟪q₀,ratPoint w⟫ • q₀ ≠ 0 ∧
        (q₀,e) ∈ W ∧ u ∈ Ioo (-ru) ru ∧ γ s = gcSection q₀ (cross3 q₀ e) u := by
  let f := fun t => ⟪v,γ t⟫
  have hf0 : f 0 = 0 := (real_inner_comm _ _).trans hxv
  have hf' : HasDerivAt f ⟪v,V⟫ 0 := by
    simpa using (hasDerivAt_const (𝕜 := ℝ) 0 v).inner ℝ hγ'
  have harc : ∀ᶠ t : ℝ in 𝓝 0, Real.arcsin t ∈ Ioo (-ru) ru :=
    Real.continuous_arcsin.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using And.intro (neg_lt_zero.mpr hru) hru))
  obtain ⟨d,hd,hda⟩ := Metric.mem_nhds_iff.mp harc
  let ρ := min (d/4) (1/8)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have htube : ∀ᶠ s in 𝓝 (0:ℝ), γ s ∈ ball (γ 0) ρ := hγ.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hρ)
  have hslope := hf'.tendsto_slope.eventually (Ioi_mem_nhds hder)
  rw [eventually_nhdsWithin_iff] at hslope
  obtain ⟨ε,hε,heps⟩ := Metric.mem_nhds_iff.mp (htube.and hslope)
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have hide (s : ℝ) (hs : s ∈ Icc (-t) t) : s ∈ ball (0:ℝ) ε := by
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt (abs_le.mpr hs) (half_lt_self hε)
  have hsign (s : ℝ) (hs : s ∈ Icc (-t) t) (hn : s ≠ 0) : 0 < f s / s := by
    simpa [slope_def_field,hf0] using (heps (hide s hs)).2 hn
  have hleft : f (-t) < 0 :=
    (div_pos_iff.mp (hsign (-t) ⟨le_rfl,by linarith⟩ (neg_ne_zero.mpr ht.ne'))).resolve_left (by rintro ⟨_,H⟩; linarith)
    |>.1
  have hright : 0 < f t :=
    ((div_pos_iff.mp (hsign t ⟨by linarith,le_rfl⟩ ht.ne')).resolve_right (by rintro ⟨_,H⟩; linarith)).1
  have hwin : ∀ᶠ p : Point × Point in 𝓝 (γ 0,v),
      p ∈ W ∧ p.1 ∈ ball (γ 0) ρ ∧ ⟪p.2,γ (-t)⟫ < 0 ∧ 0 < ⟪p.2,γ t⟫ := by
    filter_upwards [hW,continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hρ),
      (continuous_snd.inner (continuous_const (y := γ (-t)))).continuousAt.eventually_lt continuousAt_const hleft,
      continuousAt_const.eventually_lt ((continuous_snd.inner (continuous_const (y := γ t))).continuousAt) hright]
    with p hp hq hl hr
    exact ⟨hp,hq,hl,hr⟩
  obtain ⟨q,w,hq,hw,hW',hqnear,hl,hr⟩ := rational_frames_approx (hunit 0) hv hxv hwin
  let q₀ := direction (ratPoint q)
  let e := normalDirection (ratPoint q) (ratPoint w)
  have unit_dir (y : Point) (hy : y ≠ 0) : ‖direction y‖ = 1 := by
    simp [direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg y),abs_inv,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hq1 : ‖q₀‖ = 1 := unit_dir _ hq
  have he1 : ‖e‖ = 1 := unit_dir _ hw
  have horth : ⟪q₀,e⟫ = 0 := by
    change ⟪q₀, ‖ratPoint w - ⟪q₀,ratPoint w⟫ • q₀‖⁻¹ • (ratPoint w - ⟪q₀,ratPoint w⟫ • q₀)⟫ = 0
    simp [inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,hq1]
  have frame := isONFrame_cross3 hq1 he1 horth
  have hc : Continuous (fun s => ⟪e,γ s⟫) := continuous_const.inner hγ
  obtain ⟨s,hs,hzero⟩ := intermediate_value_Icc (show -t ≤ t by linarith) hc.continuousOn ⟨hl.le,hr.le⟩
  have hdist : dist (γ s) q₀ < 2*ρ :=
    (dist_triangle (γ s) (γ 0) q₀).trans_lt (by
      have A := (heps (hide s hs)).1
      have B := mem_ball.mp hqnear
      rw [dist_comm] at B
      change dist (γ s) (γ 0) < ρ at A
      linarith)
  have hsmall : dist (γ s) q₀ < 1/2 := by dsimp [ρ] at hdist; linarith [min_le_right (d/4) (1/8:ℝ)]
  obtain ⟨hu,heq⟩ := gcSection_of_near_q0 frame (hunit s) hzero hsmall
  rw [(contDiffOn_smoothArcsin.2 _ hu).2.2] at heq
  refine ⟨q,w,s,_,hq,hw,hW',hda ?_,heq⟩
  rw [mem_ball,Real.dist_eq,sub_zero]
  have h0 : ⟪cross3 q₀ e,q₀⟫ = 0 := (real_inner_comm _ _).trans frame.orth₀₂
  rw [show ⟪cross3 q₀ e,γ s⟫ = ⟪cross3 q₀ e,γ s-q₀⟫ by simp [inner_sub_right,h0],← Real.norm_eq_abs]
  calc
    _ ≤ ‖cross3 q₀ e‖ * ‖γ s-q₀‖ := norm_inner_le_norm _ _
    _ = dist (γ s) q₀ := by rw [frame.norm₂,one_mul,dist_eq_norm]
    _ < d := by dsimp [ρ] at hdist; linarith [min_le_left (d/4) (1/8:ℝ)]

lemma unique_local_crossing {γ : ℝ → Point} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hinj : InjOn γ (Ico 0 T)) (hsm : ContDiff ℝ ∞ γ)
    {v : Point} (htan : 0 < ⟪v,deriv γ 0⟫) :
    ∃ d > 0, ∀ e ∈ ball v d, ∀ y ∈ range γ, ∀ z ∈ range γ,
      dist y (γ 0) < d → dist z (γ 0) < d → ⟪e,y⟫ = 0 → ⟪e,z⟫ = 0 → y = z := by
  have hdγ : Continuous (deriv γ) := hsm.continuous_deriv (by simp)
  have hc : Continuous (fun p : Point × ℝ => ⟪p.1,deriv γ p.2⟫) := continuous_fst.inner (hdγ.comp continuous_snd)
  obtain ⟨ε,hε,H⟩ := Metric.mem_nhds_iff.mp
    ((hc.continuousAt (x := (v,0))).eventually (Ioi_mem_nhds htan))
  let δ := min (ε/2) (T/4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδT : δ ≤ T/4 := min_le_right _ _
  let S := (Icc (-(T/2)) (-δ)) ∪ (Icc δ (T/2))
  have hS : IsCompact S := isCompact_Icc.union isCompact_Icc
  have hSn : S.Nonempty := ⟨δ,Or.inr ⟨le_rfl,by linarith⟩⟩
  have hneq (t : ℝ) (ht : t ∈ S) : γ t ≠ γ 0 := by
    intro heq
    rcases ht with ht|ht
    · have h := hinj (x₁ := t+T) (x₂ := 0) ⟨by linarith [ht.1],by linarith [ht.2]⟩
        ⟨le_rfl,hT⟩ ((hper t).trans heq)
      linarith [ht.1]
    · have h := hinj (x₁ := t) (x₂ := 0) ⟨by linarith [ht.1],by linarith [ht.2]⟩
        ⟨le_rfl,hT⟩ heq
      linarith [ht.1]
  obtain ⟨t₀,ht₀,hmin⟩ := hS.exists_isMinOn hSn
    (hsm.continuous.dist (continuous_const (y := γ 0))).continuousOn
  have hdist : 0 < dist (γ t₀) (γ 0) := dist_pos.mpr (hneq t₀ ht₀)
  let d := min (ε/2) (dist (γ t₀) (γ 0))
  have hd : 0 < d := lt_min (half_pos hε) hdist
  have near (y : Point) (hy : y ∈ range γ) (hynear : dist y (γ 0) < d) :
      ∃ s ∈ Ioo (-δ) δ, γ s = y := by
    have himg := hper.image_Icc hT (-(T/2))
    rw [show -(T/2)+T = T/2 by ring] at himg
    obtain ⟨s,hs,rfl⟩ := himg.symm.subset hy
    refine ⟨s,?_,rfl⟩
    by_contra hn
    have hsS : s ∈ S := by
      by_cases h : s ≤ -δ
      · exact Or.inl ⟨hs.1,h⟩
      · exact Or.inr ⟨le_of_not_gt (fun k => hn ⟨lt_of_not_ge h,k⟩),hs.2⟩
    exact (not_lt_of_ge (hmin hsS)) (hynear.trans_le (min_le_right _ _))
  refine ⟨d,hd,?_⟩
  intro e he y hy z hz hdy hdz hey hez
  obtain ⟨s,hs,rfl⟩ := near y hy hdy
  obtain ⟨t,ht,rfl⟩ := near z hz hdz
  have mono : StrictMonoOn (fun t => ⟪e,γ t⟫) (Ioo (-δ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (continuous_const.inner hsm.continuous).continuousOn
    intro t ht
    have hti := interior_subset ht
    have hd' := (hasDerivAt_const (𝕜 := ℝ) t e).inner ℝ
      ((hsm.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    have hpos : (e,t) ∈ ball (v,0) ε := by
      rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
      exact max_lt ((mem_ball.mp he).trans_le ((min_le_left _ _).trans (half_le_self hε.le)))
        ((abs_lt.mpr hti).trans_le ((min_le_left _ _).trans (half_le_self hε.le)))
    simpa [hd'.deriv] using H hpos
  exact congrArg γ (mono.injOn hs ht (hey.trans hez.symm))

lemma guarding_config {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U) (F : Family n U)
    {a : Parameters n} (ha : a ∈ U) (K : NonemptyCompacts Point)
    (hper : IsPeriodicOrbit (fun x => F.field (a,x)) (K : Set Point)) :
    ∃ (cfg : Config n) (hcfg : ValidConfig U cfg) (γ : ℝ → Point) (T s u : ℝ),
      a ∈ ball (cfg_a cfg) (cfg_r cfg) ∧ u ∈ Ioo (-cfg_ru cfg) (cfg_ru cfg) ∧
      T ∈ Icc (cfg_Tlo cfg) (cfg_Thi cfg) ∧ Guard cfg F ∧ γ s = cfg_sec cfg u ∧
      (K : Set Point) = range γ ∧ Function.Periodic γ T ∧ InjOn γ (Ico 0 T) ∧
      (∀ w ∈ Icc (-3*cfg_ru cfg/2) (3*cfg_ru cfg/2), cfg_sec cfg w ∈ range γ → cfg_sec cfg w = γ s) ∧
      ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (a,γ t)) t := by
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU a ha
  let r₀ := R/4
  have hr₀ : 0 < r₀ := by positivity
  have hbU : closedBall a (2*r₀) ⊆ U := fun p hp =>
    hRU (mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (by dsimp [r₀]; linarith)))
  have ha32 : a ∈ closedBall a (3*r₀/2) := mem_closedBall_self (by positivity)
  obtain ⟨γ,T,hT,hperiod,hinj,hrange,hsm,_,hγ⟩ := exists_minimal_period hr₀ hbU F ha32 hper
  let x := γ 0
  let V := F.field (a,x)
  have hV : 0 < ‖V‖ := norm_pos_iff.mpr (periodicOrbit_field_ne_zero hr₀ hbU F ha32 hper x
    (hrange.symm.subset (mem_range_self 0)))
  let v := direction V
  have hv : ‖v‖ = 1 := by simp [v,direction,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg,hV.le,hV.ne']
  have hxv : ⟪x,v⟫ = 0 := by
    change ⟪x,‖V‖⁻¹ • V⟫ = 0
    rw [inner_smul_right,F.tangent a ha x (hγ 0).1,mul_zero]
  have hval : ⟪v,V⟫ = ‖V‖ := by
    change ⟪‖V‖⁻¹ • V,V⟫ = _
    rw [inner_smul_left, RCLike.conj_to_real,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hV.ne']
  obtain ⟨d₀,hd₀,hunique⟩ := unique_local_crossing hT hperiod hinj hsm (v := v)
    (by rw [(hγ 0).2.deriv,hval]; exact hV)
  obtain ⟨c,hc,hcv⟩ := exists_rat_btwn hV
  let C := (closedBall a (2*r₀)) ×ˢ (closedBall (0:Point) 2)
  have hFc : ContinuousOn F.field C :=
    F.smooth.continuousOn.mono (fun p hp => hbU hp.1)
  obtain ⟨bound,hbound⟩ := ((isCompact_closedBall a (2*r₀)).prod
    (isCompact_closedBall (0:Point) 2)).exists_bound_of_continuousOn hFc
  obtain ⟨M_nat,hM_nat⟩ := exists_nat_gt (max bound 1)
  let M : ℚ := M_nat
  have hM : (1:ℝ) ≤ (M:ℝ) := by change 1 ≤ (M_nat:ℝ); linarith [le_max_right bound 1]
  have hbM : bound ≤ (M:ℝ) := by change bound ≤ (M_nat:ℝ); linarith [le_max_left bound 1]
  have hca : ContinuousAt F.field (a,x) :=
    F.smooth.continuousOn.continuousAt ((isOpen_parameterRegion hU).mem_nhds ha)
  have hc' : ContinuousAt (fun p : Point × Ambient n => ⟪p.1,F.field p.2⟫) (v,(a,x)) :=
    continuousAt_fst.inner (ContinuousAt.comp (g := F.field) (f := Prod.snd) hca (continuousAt_snd (p := (v,(a,x)))))
  have hnb := hc'.eventually (Ioi_mem_nhds (show (c:ℝ) < ⟪v,F.field (a,x)⟫ from hval.symm ▸ hcv))
  obtain ⟨η,hη,hcontrol⟩ := Metric.mem_nhds_iff.mp hnb
  obtain ⟨r,hr,hr_max⟩ := exists_rat_btwn (lt_min (half_pos hr₀) (show 0 < η/8 by positivity))
  obtain ⟨A,hA⟩ := (denseRange_ratParam n).mem_nhds (ball_mem_nhds a (half_pos hr))
  obtain ⟨ru,hru,hru_max⟩ := exists_rat_btwn
    (show (0:ℝ) < min (1/16) (min (η/16) (min (T/16) (d₀/8))) from lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  let sep := (ru:ℝ)/(8*(M:ℝ))
  have hsep : 0 < sep := div_pos hru (by positivity)
  have hsepT : 4*sep < T := by
    have H : sep ≤ (ru:ℝ)/8 := by
      exact div_le_div_of_nonneg_left hru.le (by norm_num) (by linarith)
    linarith [(lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hru_max).2).2).1]
  obtain ⟨Tlo,hTlo,hloT⟩ := exists_rat_btwn hsepT
  obtain ⟨Thi,hThi,_⟩ := exists_rat_btwn (show T < T+1 by linarith)
  have hW : ∀ᶠ p : Point × Point in 𝓝 (x,v),
      p.1 ∈ ball x (min (η/4) (d₀/4)) ∧ p.2 ∈ ball v (min η d₀) :=
    Filter.inter_mem (continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _
      (lt_min (by positivity) (by positivity))))
      (continuous_snd.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (lt_min hη hd₀)))
  obtain ⟨q,w,s,u,hq,hw,⟨hqnear,henear⟩,hu,hpoint⟩ :=
    rational_section_hits_curve (fun t => (hγ t).1) hsm.continuous (hγ 0).2 hv hxv
      (hval.symm ▸ hV) hW hru
  let cfg : Config n := (A,r,q,w,ru,c,M,Tlo,Thi,1)
  have ha_in : a ∈ ball (cfg_a cfg) (cfg_r cfg) := by
    change dist a (ratParam A) < (r:ℝ)
    rw [dist_comm]; exact (mem_ball.mp hA).trans (half_lt_self hr)
  have hpnear (b : Parameters n) (hb : b ∈ closedBall (cfg_a cfg) (2*cfg_r cfg)) :
      dist b a ≤ 3*(r:ℝ) := by
    exact (dist_triangle b (ratParam A) a).trans (by have H := mem_closedBall.mp hb; change dist b (ratParam A) ≤ 2*(r:ℝ) at H; linarith [mem_ball.mp hA])
  have hpbig (b : Parameters n) (hb : b ∈ closedBall (cfg_a cfg) (2*cfg_r cfg)) :
      b ∈ closedBall a (2*r₀) := mem_closedBall.mpr ((hpnear b hb).trans (by linarith [(lt_min_iff.mp hr_max).1]))
  have hcfg : ValidConfig U cfg :=
    ⟨hr,fun b hb => hbU (hpbig b hb),hq,hw,hru,(lt_min_iff.mp hru_max).1.le,hc,hM,hTlo,
      hloT.le.trans hThi.le,by change (0:ℝ) < (1:ℚ); norm_num⟩
  have guard : Guard cfg F := by
    constructor
    · intro b hb z hz
      have hb' := closedBall_subset_closedBall (show 3*cfg_r cfg/2 ≤ 2*cfg_r cfg by linarith [hcfg.r_pos]) hb
      have H : (cfg_ev cfg,(b,z)) ∈ ball (v,(a,x)) η := by
        rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
        refine max_lt (lt_min_iff.mp (mem_ball.mp henear)).1 (max_lt ?_ ?_)
        · exact (hpnear b hb').trans_lt (by linarith [(lt_min_iff.mp hr_max).2])
        · apply (dist_triangle z (cfg_q0 cfg) x).trans_lt
          have hz' := mem_closedBall.mp hz
          change dist z (cfg_q0 cfg) ≤ 4*(ru:ℝ) at hz'
          have hq' : dist (cfg_q0 cfg) x < η/4 := (lt_min_iff.mp (mem_ball.mp hqnear)).1
          linarith [(lt_min_iff.mp (lt_min_iff.mp hru_max).2).1]
      exact (hcontrol H).le
    · intro b hb z hz
      have hb' := closedBall_subset_closedBall (show 3*cfg_r cfg/2 ≤ 2*cfg_r cfg by linarith [hcfg.r_pos]) hb
      exact (hbound (b,z) ⟨hpbig b hb',hz⟩).trans hbM
  have arcSmall (z : ℝ) (hz : z ∈ Icc (-3*cfg_ru cfg/2) (3*cfg_ru cfg/2)) :
      dist (cfg_sec cfg z) x < d₀ := by
    have H := gcSection_dist_le hcfg.frame z 0
    rw [gcSection_zero,sub_zero] at H
    change -3*(ru:ℝ)/2 ≤ z ∧ z ≤ 3*(ru:ℝ)/2 at hz
    have hh : |z| ≤ 3*(ru:ℝ)/2 := abs_le.mpr ⟨by linarith [hz.1],hz.2⟩
    apply (dist_triangle _ (cfg_q0 cfg) x).trans_lt
    have hq' : dist (cfg_q0 cfg) x < d₀/4 := (lt_min_iff.mp (mem_ball.mp hqnear)).2
    have hfirst : dist (cfg_sec cfg z) (cfg_q0 cfg) ≤ 3*(ru:ℝ)/2 := H.trans hh
    linarith [(lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hru_max).2).2).2]
  refine ⟨cfg,hcfg,γ,T,s,u,ha_in,hu,⟨hloT.le,hThi.le⟩,guard,hpoint,hrange,hperiod,hinj,?_,hγ⟩
  intro z hz hmem
  rw [hpoint]
  have huc : u ∈ Icc (-3*cfg_ru cfg/2) (3*cfg_ru cfg/2) := by
    change -3*(ru:ℝ)/2 ≤ u ∧ u ≤ 3*(ru:ℝ)/2
    constructor <;> linarith [hu.1,hu.2,hru]
  exact hunique (cfg_ev cfg) ((lt_min_iff.mp (mem_ball.mp henear)).2) _ hmem _ ⟨s,hpoint⟩
    (arcSmall z hz) (arcSmall u huc) (gcSection_props hcfg.frame z).2.2.1 (gcSection_props hcfg.frame u).2.2.1

def withSeparation {n : ℕ} (cfg : Config n) (d : ℚ) : Config n :=
  (cfg.1, cfg.2.1, cfg.2.2.1, cfg.2.2.2.1, cfg.2.2.2.2.1,
    cfg.2.2.2.2.2.1, cfg.2.2.2.2.2.2.1, cfg.2.2.2.2.2.2.2.1, cfg.2.2.2.2.2.2.2.2.1, d)

lemma separated_paths {X : Type*} [MetricSpace X] {l h a b : ℝ} (hl : l ≤ h) (ha : a ≤ b)
    (g f : ℝ → X) (hg : Continuous g) (hf : Continuous f)
    (hdis : ∀ t ∈ Icc l h, ∀ w ∈ Icc a b, g t ≠ f w) :
    ∃ d : ℚ, 0 < (d : ℝ) ∧ ∀ t ∈ Icc l h, ∀ w ∈ Icc a b, (d : ℝ) ≤ dist (g t) (f w) := by
  let S := (Icc l h) ×ˢ (Icc a b)
  let fdist : ℝ × ℝ → ℝ := fun p => dist (g p.1) (f p.2)
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hn : S.Nonempty := ⟨(l,a),⟨le_rfl,hl⟩,le_rfl,ha⟩
  have hcont : Continuous fdist := (hg.comp continuous_fst).dist (hf.comp continuous_snd)
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hn hcont.continuousOn
  have hp0 : 0 < fdist p := dist_pos.mpr (hdis p.1 hp.1 p.2 hp.2)
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn hp0
  exact ⟨d,hd,fun t ht w hw => hd'.le.trans (hmin (show (t,w) ∈ S from ⟨ht,hw⟩))⟩

lemma periodic_arc_gap {n : ℕ} {U : Set (Parameters n)} (F : Family n U)
    {a : Parameters n} (K : NonemptyCompacts Point)
    (hper : IsPeriodicOrbit (fun x => F.field (a,x)) (K : Set Point))
    (cfg : Config n) (hcfg : ValidConfig U cfg) (γ : ℝ → Point) (T s u : ℝ)
    (ha₀ : a ∈ ball (cfg_a cfg) (cfg_r cfg)) (hu : u ∈ Ioo (-cfg_ru cfg) (cfg_ru cfg))
    (hT : T ∈ Icc (cfg_Tlo cfg) (cfg_Thi cfg)) (hG : Guard cfg F) (hs : γ s = cfg_sec cfg u)
    (hrange : (K : Set Point) = range γ) (hperiod : Function.Periodic γ T) (hinj : InjOn γ (Ico 0 T))
    (hunique : ∀ w ∈ Icc (-3*cfg_ru cfg/2) (3*cfg_ru cfg/2), cfg_sec cfg w ∈ range γ → cfg_sec cfg w = γ s)
    (hγ : ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (a,γ t)) t) :
    ∃ d : ℚ, 0 < (d:ℝ) ∧ cfg_sec cfg u ∈ (K : Set Point) ∧
      shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (a,cfg_sec cfg u,T) = cfg_sec cfg u ∧
      ∀ t ∈ Icc (cfg_tau_sep cfg) (T-cfg_tau_sep cfg), ∀ w ∈ Icc (-3*cfg_ru cfg/2) (3*cfg_ru cfg/2),
        (d:ℝ) ≤ dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (a,cfg_sec cfg u,t)) (cfg_sec cfg w) := by
  have ha32 : a ∈ closedBall (cfg_a cfg) (3*cfg_r cfg/2) :=
    closedBall_subset_closedBall (by linarith [hcfg.r_pos]) (ball_subset_closedBall ha₀)
  have hflow (t : ℝ) : shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (a,cfg_sec cfg u,t) =
      γ (s+t) := by rw [← hs]; exact periodic_at_arbitrary_time hcfg.r_pos hcfg.ball_sub_U F ha32 hγ s t
  have hxin : cfg_sec cfg u ∈ (K : Set Point) := hrange.symm.subset ⟨s,hs⟩
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).2.continuousAt
  have hτ := hcfg.tau_sep_pos
  have hfar := hcfg.Tlo_gt.trans_le hT.1
  have hdis (t : ℝ) (ht : t ∈ Icc (cfg_tau_sep cfg) (T-cfg_tau_sep cfg))
      (w : ℝ) (hw : w ∈ Icc (-3*cfg_ru cfg/2) (3*cfg_ru cfg/2)) :
      γ (s+t) ≠ cfg_sec cfg w := by
    intro heq
    have hh := hunique w hw ⟨s+t,heq⟩
    exact no_short_return hcfg.r_pos hcfg.ball_sub_U F ha32 hγ hinj s (hτ.trans_le ht.1) (by linarith only [ht.2,hτ]) (heq.trans hh)
  obtain ⟨d,hd,hmin⟩ := separated_paths
    (l := cfg_tau_sep cfg) (h := T-cfg_tau_sep cfg) (by linarith only [hτ,hfar])
    (a := -3*cfg_ru cfg/2) (b := 3*cfg_ru cfg/2) (by linarith only [hcfg.ru_pos])
    (fun t => γ (s+t)) (cfg_sec cfg) (hγc.comp (continuous_const.add continuous_id))
    (contDiff_gcSection _ _).continuous hdis
  refine ⟨d,hd,hxin,(hflow T).trans ((hperiod s).trans hs),?_⟩
  intro t ht w hw
  rw [hflow t]
  exact hmin t ht w hw

set_option maxHeartbeats 1500000 in
lemma config_for_orbit {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U) (F : Family n U)
    {a : Parameters n} (ha : a ∈ U) (K : NonemptyCompacts Point)
    (hper : IsPeriodicOrbit (fun x => F.field (a,x)) (K : Set Point)) :
    ∃ (cfg : Config n) (hcfg : ValidConfig U cfg) (u T : ℝ),
      a ∈ ball (cfg_a cfg) (cfg_r cfg) ∧ u ∈ Ioo (-cfg_ru cfg) (cfg_ru cfg) ∧
      T ∈ Icc (cfg_Tlo cfg) (cfg_Thi cfg) ∧ Guard cfg F ∧ cfg_sec cfg u ∈ (K : Set Point) ∧
      shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (a,cfg_sec cfg u,T) = cfg_sec cfg u ∧
      ∀ t ∈ Icc (cfg_tau_sep cfg) (T-cfg_tau_sep cfg), ∀ w ∈ Icc (-3*cfg_ru cfg/2) (3*cfg_ru cfg/2),
        cfg_dsep cfg ≤ dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (a,cfg_sec cfg u,t))
          (cfg_sec cfg w) := by
  obtain ⟨cfg,hcfg,γ,T,s,u,ha₀,hu,hT,hG,hs,hrange,hperiod,hinj,hunique,hγ⟩ :=
    guarding_config hU F ha K hper
  obtain ⟨d,hd,hxin,hret,hgap⟩ := periodic_arc_gap F K hper cfg hcfg γ T s u ha₀ hu hT hG hs hrange hperiod hinj hunique hγ
  let cfg' := withSeparation cfg d
  have hc' : ValidConfig U cfg' := ⟨hcfg.r_pos,hcfg.ball_sub_U,hcfg.pt_ne,hcfg.vtan_ne,
    hcfg.ru_pos,hcfg.ru_le,hcfg.c_pos,hcfg.M_ge_one,hcfg.Tlo_gt,hcfg.Tlo_le_Thi,hd⟩
  exact ⟨cfg',hc',u,T,ha₀,hu,hT,hG,hxin,hret,hgap⟩

theorem transverse_return_data {n : ℕ} {U : Set (Parameters n)} (hU : IsOpen U)
    {cfg : Config n} (hcfg : ValidConfig U cfg) {F : Family n U} (hG : Guard cfg F)
    (hopen : F ∈ openSetOfConfig U cfg) {a : Parameters n} {u T : ℝ}
    (ha : a ∈ ball (cfg_a cfg) (cfg_r cfg))
    (hu : u ∈ Ioo (-cfg_ru cfg) (cfg_ru cfg)) (hT : T ∈ Icc (cfg_Tlo cfg) (cfg_Thi cfg))
    (hret : shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (a,cfg_sec cfg u,T) = cfg_sec cfg u)
    (hsep : ∀ t ∈ Icc (cfg_tau_sep cfg) (T-cfg_tau_sep cfg),
      ∀ w ∈ Icc (-3*cfg_ru cfg/2) (3*cfg_ru cfg/2),
        cfg_dsep cfg ≤ dist (shellFlow (cfg_a cfg) (cfg_r cfg) hcfg.r_pos F (a,cfg_sec cfg u,t))
          (cfg_sec cfg w))
    (K : NonemptyCompacts Point) (hK : cfg_sec cfg u ∈ (K : Set Point)) :
    ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (m : ℕ) (l h : ℝ),
      IsOpen V ∧ (a,K) ∈ V ∧ l < h ∧ m ≤ n + 1 ∧ ∀ b : Parameters n,
      ∃ (q v e : Point) (r : ℝ) (g : ℝ → ℝ),
        let sec := fun t : ℝ => Real.cos t • q + Real.sin t • e
        ‖q‖ = 1 ∧ ‖v‖ = 1 ∧ ‖e‖ = 1 ∧ ⟪q,v⟫ = 0 ∧ ⟪q,e⟫ = 0 ∧ ⟪v,e⟫ = 0 ∧
        0 < r ∧ r ≤ 1/4 ∧ ContDiffOn ℝ m g (Ioo l h) ∧
        (∀ t ∈ Ioo l h, iteratedDeriv m g t ≠ 0) ∧
        ∀ D : NonemptyCompacts Point, (b,D) ∈ V →
          IsPeriodicOrbit (fun x => F.field (b,x)) (D : Set Point) →
          (∀ t ∈ Icc (-2*r) (2*r), 0 < ⟪v,F.field (b,sec t)⟫) ∧
          ∃ t ∈ Ioo l h, t ∈ Icc (-r) r ∧ t+g t ∈ Icc (-r) r ∧
            sec t ∈ (D : Set Point) ∧ sec (t+g t) ∈ (D : Set Point) := by
  classical
  obtain ⟨r,m,P,τ,hr,hm,hP⟩ := finite_order_on_return_chart hU hcfg hG hopen
    (ball_subset_closedBall ha) hu hT hret hsep
  let d := min (r/2) (min ((cfg_ru cfg-u)/2) ((u+cfg_ru cfg)/2))
  have hd : 0 < d := lt_min (half_pos hr) (lt_min (by linarith [hu.2]) (by linarith [hu.1]))
  let J := Ioo (u-d) (u+d)
  have huJ : u ∈ J := ⟨by linarith, by linarith⟩
  have hJs (t : ℝ) (ht : t ∈ J) : t ∈ Icc (-cfg_ru cfg) (cfg_ru cfg) := by
    have H := min_le_right (r/2) (min ((cfg_ru cfg-u)/2) ((u+cfg_ru cfg)/2))
    have L := H.trans (min_le_right _ _)
    have R := H.trans (min_le_left _ _)
    change u-d < t ∧ t < u+d at ht
    change d ≤ _ at L R
    constructor <;> linarith [ht.1,ht.2,hu.1,hu.2]
  let W := ball a r ∩ ball (cfg_a cfg) (cfg_r cfg)
  have haW : a ∈ W := ⟨mem_ball_self hr,ha⟩
  have hrect (b : Parameters n) (hb : b ∈ W) (t : ℝ) (ht : t ∈ J) :
      (b,t) ∈ ball (a,u) r := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq]
    have hdr : d ≤ r/2 := min_le_left _ _
    exact max_lt hb.1 (abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hhit := periodic_near_section_hit hcfg F hG ha hu hK (isOpen_Ioo.mem_nhds huJ)
  have hW : ∀ᶠ p : Parameters n × NonemptyCompacts Point in 𝓝 (a,K), p.1 ∈ W :=
    continuous_fst.continuousAt.preimage_mem_nhds ((isOpen_ball.inter isOpen_ball).mem_nhds haW)
  obtain ⟨δ,hδ,hV⟩ := Metric.mem_nhds_iff.mp (hhit.and hW)
  refine ⟨ball (a,K) δ,m,u-d,u+d,isOpen_ball,mem_ball_self hδ,by linarith,hm,?_⟩
  intro b
  let b' := if b ∈ W then b else a
  have hb' : b' ∈ W := by by_cases H : b ∈ W <;> simp [b',H,haW]
  have hb32 {b : Parameters n} (hb : b ∈ W) : b ∈ closedBall (cfg_a cfg) (3*cfg_r cfg/2) :=
    closedBall_subset_closedBall (by linarith [hcfg.r_pos]) (ball_subset_closedBall hb.2)
  have frame := hcfg.frame
  refine ⟨cfg_q0 cfg,cfg_ev cfg,cfg_eu cfg,cfg_ru cfg,fun t => P (b',t)-t,
    frame.norm₀,frame.norm₁,frame.norm₂,frame.orth₀₁,frame.orth₀₂,frame.orth₁₂,hcfg.ru_pos,
    by linarith [hcfg.ru_le],fun t ht => (hP _ (hrect b' hb' t ht)).1.contDiffWithinAt,
    fun t ht => (hP _ (hrect b' hb' t ht)).2.1,?_⟩
  intro D hD hC
  obtain ⟨hh,hb⟩ := hV hD
  obtain ⟨t,ht,hmem⟩ := hh hC
  obtain ⟨_,_,himage,hflow⟩ := hP _ (hrect b hb _ ht)
  have heqC := periodic_eq_range_through hcfg.r_pos hcfg.ball_sub_U F (hb32 hb) hC hmem
  have hmem' : cfg_sec cfg (P (b,t)) ∈ (D : Set Point) :=
    Set.mem_of_eq_of_mem hflow.symm (heqC.symm.subset (mem_range_self (τ (b,t))))
  have htr (w : ℝ) (hw : w ∈ Icc (-2*cfg_ru cfg) (2*cfg_ru cfg)) :
      0 < ⟪cfg_ev cfg,F.field (b,cfg_sec cfg w)⟫ := by
    have hd' := gcSection_dist_le hcfg.frame w 0
    rw [gcSection_zero,sub_zero] at hd'
    have hball : cfg_sec cfg w ∈ closedBall (cfg_q0 cfg) (4*cfg_ru cfg) :=
      Metric.mem_closedBall.mpr (hd'.trans ((abs_le.mpr ⟨by linarith [hw.1],hw.2⟩ : |w| ≤ 2*cfg_ru cfg).trans (by linarith [hcfg.ru_pos])))
    exact hcfg.c_pos.trans_le (hG.1 b (hb32 hb) _ hball)
  refine ⟨htr,t,ht,hJs t ht,?_,hmem,?_⟩
  · simpa [b',hb] using Ioo_subset_Icc_self himage
  · simpa [b',hb,cfg_sec,gcSection] using hmem'

end
end WP_HA_R1_H1

open WP_HA_R1_H1 OMA.S_wp_hilbert_arnold_problem Set

theorem OMA.solution : OMA.R_wp_hilbert_arnold_problem_R1_H1_R1_H2_R1.H2 := by
  intro n U hU
  letI := smoothTopology n U
  obtain ⟨e,he⟩ := exists_surjective_nat (Config n)
  refine ⟨fun i => openSetOfConfig U (e i),fun i =>
    ⟨isOpen_openSetOfConfig hU _,dense_openSetOfConfig hU _⟩,?_⟩
  intro F hF a ha K hK
  obtain ⟨cfg,hcfg,u,T,ha₀,hu,hT,hguard,hmem,hret,hsep⟩ :=
    config_for_orbit hU F ha K hK
  obtain ⟨i,hi⟩ := he cfg
  exact transverse_return_data hU hcfg hguard (hi ▸ hF i) ha₀ hu hT hret hsep K hmem
