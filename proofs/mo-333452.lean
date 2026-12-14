import OMAStatements.S_mo_333452

open MeasureTheory Filter Topology OMA.S_mo_333452
open scoped NNReal ENNReal

/-! ### Section 1: General Seminorm & Simple-Function Helpers -/

private lemma eq_zero_of_forall_seminorm_eq_zero {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {p : SeminormFamily ℝ E ι} (hp : WithSeminorms p) [T2Space E]
    {v : E} (hv : ∀ i, p i v = 0) : v = 0 := by
  have hlim : Tendsto (fun _ : ℕ => v) atTop (nhds (0 : E)) := by
    rw [hp.tendsto_nhds]
    intro i ε hε
    filter_upwards with _
    simpa [hv i] using hε
  exact tendsto_nhds_unique tendsto_const_nhds hlim

private lemma cauchy_of_forall_seminorm_cauchy {E ι α : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] {p : SeminormFamily ℝ E ι} (hp : WithSeminorms p)
    [Preorder α] [IsDirected α (· ≤ ·)] [Nonempty α]
    {u : α → E}
    (hu : ∀ i ε, 0 < ε → ∃ a₀ : α, ∀ a ≥ a₀, ∀ b ≥ a₀, p i (u a - u b) < ε) :
    Cauchy (Filter.map u atTop) := by
  rw [cauchy_map_iff]
  refine ⟨Filter.atTop_neBot, ?_⟩
  rw [uniformity_eq_comap_nhds_zero]
  intro U hU
  rcases hU with ⟨V, hV, hVU⟩
  rcases hp.hasBasis_zero_ball.mem_iff.mp hV with ⟨⟨S, ε⟩, hε, hball⟩
  have hex_fin : ∀ T : Finset ι, ∃ a₀ : α, ∀ i ∈ T, ∀ a ≥ a₀, ∀ b ≥ a₀, p i (u a - u b) < ε := by
    intro T
    induction T using Finset.cons_induction with
    | empty =>
      exact ⟨Classical.arbitrary α, fun i hi => False.elim (Finset.notMem_empty i hi)⟩
    | cons j T' hj ih =>
      obtain ⟨a₁, ha₁⟩ := ih
      obtain ⟨a₂, ha₂⟩ := hu j ε hε
      obtain ⟨a₃, h₃₁, h₃₂⟩ := directed_of (· ≤ ·) a₁ a₂
      refine ⟨a₃, fun i hi a ha b hb => ?_⟩
      rcases Finset.mem_cons.mp hi with rfl | hi'
      · exact ha₂ a (le_trans h₃₂ ha) b (le_trans h₃₂ hb)
      · exact ha₁ i hi' a (le_trans h₃₁ ha) b (le_trans h₃₁ hb)
  obtain ⟨a₀, ha₀⟩ := hex_fin S
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (Filter.prod_mem_prod (Filter.mem_atTop a₀) (Filter.mem_atTop a₀)) ?_
  intro x hx
  apply hVU
  apply hball
  rw [Seminorm.mem_ball_zero]
  have hsup_lt : ∀ (T : Finset ι), (∀ i ∈ T, p i (u x.2 - u x.1) < ε) →
      (T.sup p) (u x.2 - u x.1) < ε := by
    intro T hT
    induction T using Finset.cons_induction with
    | empty => simpa using hε
    | cons j T' hj ih =>
      rw [Finset.sup_cons, Seminorm.sup_apply]
      exact max_lt (hT j (Finset.mem_cons_self j T'))
        (ih fun i hi => hT i (Finset.mem_cons_of_mem hi))
  exact hsup_lt S fun i hi => ha₀ i hi x.2 hx.2 x.1 hx.1

private lemma measurable_seminorm_comp_simpleFunc {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] [Module ℝ E] (q : Seminorm ℝ E) (s : SimpleFunc X E) :
    Measurable (fun x => q (s x)) :=
  (s.map q).measurable

private lemma integrable_sub_of_isIntegrableSimple {X E ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [AddCommGroup E] [Module ℝ E] {p : SeminormFamily ℝ E ι}
    {s₁ s₂ : SimpleFunc X E} (h₁ : IsIntegrableSimple μ p s₁) (h₂ : IsIntegrableSimple μ p s₂)
    (i : ι) : Integrable (fun x => p i (s₁ x - s₂ x)) μ := by
  have hmeas : Measurable (fun x => p i ((s₁ - s₂) x)) :=
    measurable_seminorm_comp_simpleFunc (p i) (s₁ - s₂)
  refine ((h₁ i).add (h₂ i)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (apply_nonneg (p i) _)]
  exact map_sub_le_add (p i) (s₁ x) (s₂ x)

private lemma lintegral_ofReal_eq_ofReal_l1Seminorm {X E : Type*} [MeasurableSpace X]
    {μ : Measure X} [AddCommGroup E] [Module ℝ E] {q : Seminorm ℝ E} {f : X → E}
    (hf : Integrable (fun x => q (f x)) μ) :
    ∫⁻ x, ENNReal.ofReal (q (f x)) ∂μ = ENNReal.ofReal (l1Seminorm μ q f) := by
  rw [l1Seminorm, ← ofReal_integral_eq_lintegral_ofReal hf
    (ae_of_all _ fun x => apply_nonneg q (f x))]

private lemma l1Seminorm_nonneg {X E : Type*} [MeasurableSpace X]
    {μ : Measure X} [AddCommGroup E] [Module ℝ E] (q : Seminorm ℝ E) (f : X → E) :
    0 ≤ l1Seminorm μ q f :=
  integral_nonneg fun x => apply_nonneg q (f x)

private lemma l1Seminorm_eq_toReal_lintegral {X E : Type*} [MeasurableSpace X]
    {μ : Measure X} [AddCommGroup E] [Module ℝ E] {q : Seminorm ℝ E} {f : X → E}
    (hf : Integrable (fun x => q (f x)) μ) :
    l1Seminorm μ q f = (∫⁻ x, ENNReal.ofReal (q (f x)) ∂μ).toReal := by
  rw [lintegral_ofReal_eq_ofReal_l1Seminorm hf, ENNReal.toReal_ofReal (l1Seminorm_nonneg q f)]

private lemma summable_of_tsum_ofReal_ne_top {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    (hfin : (∑' k, ENNReal.ofReal (g k)) ≠ ⊤) : Summable g := by
  refine summable_of_sum_le hg (c := (∑' k, ENNReal.ofReal (g k)).toReal) fun F => ?_
  have hle : ENNReal.ofReal (∑ k ∈ F, g k) ≤ ∑' k, ENNReal.ofReal (g k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hg k]
    exact ENNReal.sum_le_tsum F
  calc ∑ k ∈ F, g k = (ENNReal.ofReal (∑ k ∈ F, g k)).toReal :=
        (ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hg k)).symm
    _ ≤ (∑' k, ENNReal.ofReal (g k)).toReal := ENNReal.toReal_mono hfin hle

private lemma integrable_of_lintegral_ofReal_lt_top {X E : Type*} [MeasurableSpace X]
    {μ : Measure X} [AddCommGroup E] [Module ℝ E] {q : Seminorm ℝ E} {f : X → E}
    (hm : AEStronglyMeasurable (fun x => q (f x)) μ)
    (hfin : ∫⁻ x, ENNReal.ofReal (q (f x)) ∂μ < ⊤) :
    Integrable (fun x => q (f x)) μ := by
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x => ‖q (f x)‖ₑ) = fun x => ENNReal.ofReal (q (f x)) := by
    funext x
    rw [Real.enorm_eq_ofReal (apply_nonneg q (f x))]
  rw [heq]
  exact hfin

/-! ### Section 2: Part 1 — Fréchet Spaces (Countable Seminorm Family) -/

private lemma exists_fast_subseq {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [AddCommGroup E] [Module ℝ E] {p : SeminormFamily ℝ E ℕ}
    {s : ℕ → SimpleFunc X E} (hs : IsL1CauchySeq μ p s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k n : ℕ, n ≤ k → ∀ m ≥ φ k,
        l1Seminorm μ (p n) (fun x => s m x - s (φ k) x) < (1 / 2 : ℝ) ^ k := by
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≤ k, ∀ m₁ ≥ N, ∀ m₂ ≥ N,
      l1Seminorm μ (p n) (fun x => s m₁ x - s m₂ x) < (1 / 2 : ℝ) ^ k := by
    intro k
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hfin : ∀ n ∈ Finset.range (k + 1), ∃ N : ℕ, ∀ m₁ ≥ N, ∀ m₂ ≥ N,
        l1Seminorm μ (p n) (fun x => s m₁ x - s m₂ x) < (1 / 2 : ℝ) ^ k :=
      fun n _ => hs.2 n ((1 / 2 : ℝ) ^ k) hpos
    choose N hN using hfin
    refine ⟨(Finset.range (k + 1)).sup (fun n => if h : n ∈ Finset.range (k + 1) then N n h else 0),
      fun n hnk m₁ hm₁ m₂ hm₂ => ?_⟩
    have hmem : n ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hnk)
    have hle : N n hmem ≤ (Finset.range (k + 1)).sup
        (fun i => if h : i ∈ Finset.range (k + 1) then N i h else 0) := by
      simpa [hmem] using Finset.le_sup (f := fun i => if h : i ∈ Finset.range (k + 1) then N i h else 0) hmem
    exact hN n hmem m₁ (le_trans hle hm₁) m₂ (le_trans hle hm₂)
  choose M hM using hstep
  let φ : ℕ → ℕ := Nat.rec (M 0) (fun k prev => max (prev + 1) (M (k + 1)))
  have hstrict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change φ k < max (φ k + 1) (M (k + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hge : ∀ k, M k ≤ φ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  refine ⟨φ, hstrict, fun k n hnk m hm => ?_⟩
  exact hM k n hnk m (le_trans (hge k) hm) (φ k) (hge k)

private lemma ae_summable_of_fast_subseq {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [AddCommGroup E] [Module ℝ E] {p : SeminormFamily ℝ E ℕ}
    {s : ℕ → SimpleFunc X E} (hs : IsL1CauchySeq μ p s)
    {φ : ℕ → ℕ} (hstrict : StrictMono φ)
    (hfast : ∀ k n : ℕ, n ≤ k → ∀ m ≥ φ k,
      l1Seminorm μ (p n) (fun x => s m x - s (φ k) x) < (1 / 2 : ℝ) ^ k) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, Summable (fun k : ℕ => p n (s (φ (k + 1)) x - s (φ k) x)) := by
  rw [ae_all_iff]
  intro n
  let g : ℕ → X → ℝ≥0∞ := fun k x => ENNReal.ofReal (p n (s (φ (k + n + 1)) x - s (φ (k + n)) x))
  have hg_meas : ∀ k, Measurable (g k) := fun k =>
    (measurable_seminorm_comp_simpleFunc (p n) (s (φ (k + n + 1)) - s (φ (k + n)))).ennreal_ofReal
  have htsum_lt : ∫⁻ x, (∑' k, g k x) ∂μ < ⊤ := by
    rw [lintegral_tsum (fun k => (hg_meas k).aemeasurable)]
    have hle : ∀ k : ℕ, ∫⁻ x, g k x ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      intro k
      have hint := integrable_sub_of_isIntegrableSimple (hs.1 (φ (k + n + 1))) (hs.1 (φ (k + n))) n
      change ∫⁻ x, ENNReal.ofReal (p n (s (φ (k + n + 1)) x - s (φ (k + n)) x)) ∂μ ≤ _
      rw [lintegral_ofReal_eq_ofReal_l1Seminorm hint]
      apply ENNReal.ofReal_le_ofReal
      have h1 : l1Seminorm μ (p n) (fun x => s (φ (k + n + 1)) x - s (φ (k + n)) x) <
          (1 / 2 : ℝ) ^ (k + n) :=
        hfast (k + n) n (Nat.le_add_left n k) (φ (k + n + 1))
          (le_of_lt (hstrict (Nat.lt_succ_self (k + n))))
      have h2 : (1 / 2 : ℝ) ^ (k + n) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k n)
      exact le_trans (le_of_lt h1) h2
    have hsum_le : (∑' k : ℕ, ∫⁻ x, g k x ∂μ) ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
      ENNReal.tsum_le_tsum hle
    have hgeom : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) < ⊤ := by
      have hsum_real : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hsum_le hgeom
  have htsum_meas : Measurable (fun x => ∑' k, g k x) := by
    have heq : (fun x => ∑' k, g k x) = fun x => ⨆ F : Finset ℕ, ∑ k ∈ F, g k x := by
      funext x; exact ENNReal.tsum_eq_iSup_sum
    rw [heq]
    exact Measurable.iSup fun F => Finset.measurable_sum F fun k _ => hg_meas k
  have hae_fin : ∀ᵐ x ∂μ, (∑' k, g k x) < ⊤ := ae_lt_top htsum_meas htsum_lt.ne
  filter_upwards [hae_fin] with x hx
  have hsum_shift : Summable (fun k : ℕ => p n (s (φ (k + n + 1)) x - s (φ (k + n)) x)) :=
    summable_of_tsum_ofReal_ne_top (fun k => apply_nonneg (p n) _) hx.ne
  exact (summable_nat_add_iff n).mp hsum_shift

private lemma part1_frechet {X : Type} [MeasurableSpace X] (μ : Measure X)
    {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
    (p : SeminormFamily ℝ E ℕ) (hp : WithSeminorms p)
    (s : ℕ → SimpleFunc X E) (hs : IsL1CauchySeq μ p s) :
    (∃ (f : X → E) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ᵐ x ∂μ, Tendsto (fun k => s (φ k) x) atTop (nhds (f x))) ∧
      RepresentsSeq μ p s f) ∧
    (T2Space E → ∀ f₁ f₂ : X → E,
      RepresentsSeq μ p s f₁ → RepresentsSeq μ p s f₂ → f₁ =ᵐ[μ] f₂) := by
  classical
  constructor
  · obtain ⟨φ, hstrict, hfast⟩ := exists_fast_subseq hs
    have hae_sum := ae_summable_of_fast_subseq hs hstrict hfast
    have hae_conv : ∀ᵐ x ∂μ, ∃ y : E, Tendsto (fun k => s (φ k) x) atTop (nhds y) := by
      filter_upwards [hae_sum] with x hx
      have hcauchy : Cauchy (Filter.map (fun k => s (φ k) x) atTop) := by
        refine cauchy_of_forall_seminorm_cauchy hp fun n ε hε => ?_
        have htail := (hx n).tendsto_atTop_zero
        have hsum_tail : Tendsto (fun N : ℕ => ∑' k : ℕ, p n (s (φ (k + N + 1)) x - s (φ (k + N)) x))
            atTop (nhds 0) := by
          have := (hx n).hasSum.tendsto_sum_nat
          have hsub : ∀ N : ℕ,
              (∑' k : ℕ, p n (s (φ (k + N + 1)) x - s (φ (k + N)) x)) =
                (∑' k : ℕ, p n (s (φ (k + 1)) x - s (φ k) x)) -
                  ∑ k ∈ Finset.range N, p n (s (φ (k + 1)) x - s (φ k) x) := by
            intro N
            have h1 := (hx n).sum_add_tsum_nat_add N
            linarith
          simp_rw [hsub]
          simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, p n (s (φ (k + 1)) x - s (φ k) x))).sub this
        have hev := (tendsto_order.mp hsum_tail).2 ε hε
        rw [Filter.eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        refine ⟨N, fun a ha b hb => ?_⟩
        have htri : ∀ j l : ℕ, j ≤ l →
            p n (s (φ l) x - s (φ j) x) ≤
              ∑ k ∈ Finset.Ico j l, p n (s (φ (k + 1)) x - s (φ k) x) := by
          intro j l hjl
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjl
          induction d with
          | zero => simp
          | succ d ih =>
            have hstep : s (φ (j + (d + 1))) x - s (φ j) x =
                (s (φ (j + d + 1)) x - s (φ (j + d)) x) + (s (φ (j + d)) x - s (φ j) x) :=
              (sub_add_sub_cancel _ _ _).symm
            rw [hstep]
            calc p n ((s (φ (j + d + 1)) x - s (φ (j + d)) x) + (s (φ (j + d)) x - s (φ j) x))
                ≤ p n (s (φ (j + d + 1)) x - s (φ (j + d)) x) + p n (s (φ (j + d)) x - s (φ j) x) :=
                  map_add_le_add (p n) _ _
              _ ≤ p n (s (φ (j + d + 1)) x - s (φ (j + d)) x) +
                    ∑ k ∈ Finset.Ico j (j + d), p n (s (φ (k + 1)) x - s (φ k) x) :=
                  add_le_add le_rfl (ih (Nat.le_add_right j d))
              _ = ∑ k ∈ Finset.Ico j (j + (d + 1)), p n (s (φ (k + 1)) x - s (φ k) x) := by
                  rw [show j + (d + 1) = (j + d) + 1 by omega,
                    Finset.sum_Ico_succ_top (Nat.le_add_right j d), add_comm]
        have hbound_le : ∀ j l : ℕ, N ≤ j → j ≤ l → p n (s (φ l) x - s (φ j) x) < ε := by
          intro j l hNj hjl
          calc p n (s (φ l) x - s (φ j) x)
              ≤ ∑ k ∈ Finset.Ico j l, p n (s (φ (k + 1)) x - s (φ k) x) := htri j l hjl
            _ ≤ ∑ k ∈ Finset.Ico N l, p n (s (φ (k + 1)) x - s (φ k) x) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hNj)
                  (fun _ _ _ => apply_nonneg (p n) _)
            _ = ∑ k ∈ Finset.range (l - N), p n (s (φ (k + N + 1)) x - s (φ (k + N)) x) := by
                have hNle : N ≤ l := le_trans hNj hjl
                rw [Finset.sum_Ico_eq_sum_range]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [add_comm N k]
            _ ≤ ∑' k : ℕ, p n (s (φ (k + N + 1)) x - s (φ (k + N)) x) :=
                ((summable_nat_add_iff N).mpr (hx n)).sum_le_tsum _ (fun _ _ => apply_nonneg (p n) _)
            _ < ε := hN N le_rfl
        rcases le_total a b with hab | hba
        · rw [← map_neg_eq_map (p n), neg_sub]
          exact hbound_le a b ha hab
        · exact hbound_le b a hb hba
      exact CompleteSpace.complete hcauchy
    let f : X → E := fun x =>
      if h : ∃ y : E, Tendsto (fun k => s (φ k) x) atTop (nhds y) then Classical.choose h else 0
    have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun k => s (φ k) x) atTop (nhds (f x)) := by
      filter_upwards [hae_conv] with x hx
      simp only [f, dif_pos hx]
      exact Classical.choose_spec hx
    have hae_meas_sub : ∀ m n, AEStronglyMeasurable (fun x => p n (s m x - f x)) μ := by
      intro m n
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => (measurable_seminorm_comp_simpleFunc (p n) (s m - s (φ k))).aestronglyMeasurable) ?_
      filter_upwards [hae_lim] with x hx
      have hcont : Continuous (fun y : E => p n (s m x - y)) :=
        (hp.continuous_seminorm n).comp (continuous_const.sub continuous_id)
      exact (hcont.continuousAt.tendsto.comp hx)
    have hfatou : ∀ m n : ℕ,
        ∫⁻ x, ENNReal.ofReal (p n (s m x - f x)) ∂μ ≤
          liminf (fun k => ∫⁻ x, ENNReal.ofReal (p n (s m x - s (φ k) x)) ∂μ) atTop := by
      intro m n
      have hae_eq : (fun x => ENNReal.ofReal (p n (s m x - f x))) =ᵐ[μ]
          fun x => liminf (fun k => ENNReal.ofReal (p n (s m x - s (φ k) x))) atTop := by
        filter_upwards [hae_lim] with x hx
        have hcont : Continuous (fun y : E => ENNReal.ofReal (p n (s m x - y))) :=
          ENNReal.continuous_ofReal.comp ((hp.continuous_seminorm n).comp (continuous_const.sub continuous_id))
        exact (hcont.continuousAt.tendsto.comp hx).liminf_eq.symm
      rw [lintegral_congr_ae hae_eq]
      exact lintegral_liminf_le' fun k =>
        (measurable_seminorm_comp_simpleFunc (p n) (s m - s (φ k))).ennreal_ofReal.aemeasurable
    have hrep_sub_int : ∀ m n, Integrable (fun x => p n (s m x - f x)) μ := by
      intro m n
      obtain ⟨N, hN⟩ := hs.2 n 1 zero_lt_one
      have hN_fin : ∫⁻ x, ENNReal.ofReal (p n (s N x - f x)) ∂μ < ⊤ := by
        have hle_ev : ∀ᶠ k in atTop,
            ∫⁻ x, ENNReal.ofReal (p n (s N x - s (φ k) x)) ∂μ ≤ ENNReal.ofReal 1 := by
          rw [Filter.eventually_atTop]
          refine ⟨N, fun k hk => ?_⟩
          have hφk : N ≤ φ k := le_trans hk (hstrict.id_le k)
          rw [lintegral_ofReal_eq_ofReal_l1Seminorm
            (integrable_sub_of_isIntegrableSimple (hs.1 N) (hs.1 (φ k)) n)]
          exact ENNReal.ofReal_le_ofReal (le_of_lt (hN N le_rfl (φ k) hφk))
        have hlim_le : liminf (fun k => ∫⁻ x, ENNReal.ofReal (p n (s N x - s (φ k) x)) ∂μ) atTop ≤
            ENNReal.ofReal 1 := liminf_le_of_frequently_le' hle_ev.frequently
        exact lt_of_le_of_lt (le_trans (hfatou N n) hlim_le) ENNReal.ofReal_lt_top
      have hN_int : Integrable (fun x => p n (s N x - f x)) μ :=
        integrable_of_lintegral_ofReal_lt_top (hae_meas_sub N n) hN_fin
      have hdiff_int := integrable_sub_of_isIntegrableSimple (hs.1 m) (hs.1 N) n
      refine (hdiff_int.add hN_int).mono' (hae_meas_sub m n) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (apply_nonneg (p n) _)]
      have hsplit : s m x - f x = (s m x - s N x) + (s N x - f x) :=
        (sub_add_sub_cancel _ _ _).symm
      rw [hsplit]
      exact map_add_le_add (p n) _ _
    have hrep_f_int : ∀ n, Integrable (fun x => p n (f x)) μ := by
      intro n
      have hmeas_f : AEStronglyMeasurable (fun x => p n (f x)) μ := by
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (fun k => (measurable_seminorm_comp_simpleFunc (p n) (s (φ k))).aestronglyMeasurable) ?_
        filter_upwards [hae_lim] with x hx
        exact (hp.continuous_seminorm n).continuousAt.tendsto.comp hx
      refine ((hs.1 0 n).add (hrep_sub_int 0 n)).mono' hmeas_f ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (apply_nonneg (p n) _)]
      have hsplit : f x = s 0 x - (s 0 x - f x) := (sub_sub_cancel _ _).symm
      rw [hsplit]
      exact map_sub_le_add (p n) _ _
    have hrep_tendsto : ∀ n, Tendsto (fun m => l1Seminorm μ (p n) (fun x => s m x - f x))
        atTop (nhds 0) := by
      intro n
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hs.2 n (ε / 2) (by linarith)
      refine ⟨N, fun m hm => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (l1Seminorm_nonneg (p n) _)]
      have hle_ev : ∀ᶠ k in atTop,
          ∫⁻ x, ENNReal.ofReal (p n (s m x - s (φ k) x)) ∂μ ≤ ENNReal.ofReal (ε / 2) := by
        rw [Filter.eventually_atTop]
        refine ⟨N, fun k hk => ?_⟩
        have hφk : N ≤ φ k := le_trans hk (hstrict.id_le k)
        rw [lintegral_ofReal_eq_ofReal_l1Seminorm
          (integrable_sub_of_isIntegrableSimple (hs.1 m) (hs.1 (φ k)) n)]
        exact ENNReal.ofReal_le_ofReal (le_of_lt (hN m hm (φ k) hφk))
      have hlim_le : ∫⁻ x, ENNReal.ofReal (p n (s m x - f x)) ∂μ ≤ ENNReal.ofReal (ε / 2) :=
        le_trans (hfatou m n) (liminf_le_of_frequently_le' hle_ev.frequently)
      rw [l1Seminorm_eq_toReal_lintegral (hrep_sub_int m n)]
      have htoReal : (∫⁻ x, ENNReal.ofReal (p n (s m x - f x)) ∂μ).toReal ≤ ε / 2 := by
        calc (∫⁻ x, ENNReal.ofReal (p n (s m x - f x)) ∂μ).toReal
            ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim_le
          _ = ε / 2 := ENNReal.toReal_ofReal (by linarith)
      linarith
    exact ⟨f, φ, hstrict, hae_lim, hrep_f_int, hrep_sub_int, hrep_tendsto⟩
  · intro hT2 f₁ f₂ hf₁ hf₂
    have hae_zero : ∀ n : ℕ, ∀ᵐ x ∂μ, p n (f₁ x - f₂ x) = 0 := by
      intro n
      have hex : ∀ k : ℕ, ∃ m : ℕ,
          l1Seminorm μ (p n) (fun x => s m x - f₁ x) < (1 / 2 : ℝ) ^ k ∧
          l1Seminorm μ (p n) (fun x => s m x - f₂ x) < (1 / 2 : ℝ) ^ k := by
        intro k
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
        rcases (Metric.tendsto_atTop.mp (hf₁.2.2 n)) ((1 / 2 : ℝ) ^ k) hpos with ⟨N₁, hN₁⟩
        rcases (Metric.tendsto_atTop.mp (hf₂.2.2 n)) ((1 / 2 : ℝ) ^ k) hpos with ⟨N₂, hN₂⟩
        refine ⟨max N₁ N₂, ?_, ?_⟩
        · have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (l1Seminorm_nonneg (p n) _)] at h1
        · have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (l1Seminorm_nonneg (p n) _)] at h2
      choose ψ hψ using hex
      let g : ℕ → X → ℝ≥0∞ := fun k x =>
        ENNReal.ofReal (p n (s (ψ k) x - f₁ x)) + ENNReal.ofReal (p n (s (ψ k) x - f₂ x))
      have hg_meas : ∀ k, AEMeasurable (g k) μ := fun k =>
        ((hf₁.2.1 (ψ k) n).aemeasurable.ennreal_ofReal).add
          ((hf₂.2.1 (ψ k) n).aemeasurable.ennreal_ofReal)
      have htsum_lt : ∫⁻ x, (∑' k, g k x) ∂μ < ⊤ := by
        rw [lintegral_tsum hg_meas]
        have hle : ∀ k : ℕ, ∫⁻ x, g k x ∂μ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
          intro k
          rw [lintegral_add_left' ((hf₁.2.1 (ψ k) n).aemeasurable.ennreal_ofReal),
            lintegral_ofReal_eq_ofReal_l1Seminorm (hf₁.2.1 (ψ k) n),
            lintegral_ofReal_eq_ofReal_l1Seminorm (hf₂.2.1 (ψ k) n),
            ← ENNReal.ofReal_add (l1Seminorm_nonneg (p n) _) (l1Seminorm_nonneg (p n) _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [(hψ k).1, (hψ k).2])
        have hsum_real : Summable (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ k) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
        calc (∑' k : ℕ, ∫⁻ x, g k x ∂μ)
            ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := ENNReal.tsum_le_tsum hle
          _ = ENNReal.ofReal (∑' k : ℕ, 2 * (1 / 2 : ℝ) ^ k) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      have htsum_aemeas : AEMeasurable (fun x => ∑' k, g k x) μ := by
        have heq : (fun x => ∑' k, g k x) = fun x => ⨆ F : Finset ℕ, ∑ k ∈ F, g k x := by
          funext x; exact ENNReal.tsum_eq_iSup_sum
        rw [heq]
        exact AEMeasurable.iSup fun F => Finset.aemeasurable_fun_sum F fun k _ => hg_meas k
      have hae_fin : ∀ᵐ x ∂μ, (∑' k, g k x) < ⊤ := ae_lt_top' htsum_aemeas htsum_lt.ne
      filter_upwards [hae_fin] with x hx
      have hsum_x : Summable (fun k : ℕ => p n (s (ψ k) x - f₁ x) + p n (s (ψ k) x - f₂ x)) := by
        refine summable_of_tsum_ofReal_ne_top
          (fun k => add_nonneg (apply_nonneg (p n) _) (apply_nonneg (p n) _)) ?_
        have heq : (fun k : ℕ => ENNReal.ofReal (p n (s (ψ k) x - f₁ x) + p n (s (ψ k) x - f₂ x))) =
            fun k => g k x := by
          funext k
          exact ENNReal.ofReal_add (apply_nonneg (p n) _) (apply_nonneg (p n) _)
        rw [heq]
        exact hx.ne
      have hzero_lim : Tendsto (fun k : ℕ => p n (s (ψ k) x - f₁ x) + p n (s (ψ k) x - f₂ x))
          atTop (nhds 0) := hsum_x.tendsto_atTop_zero
      have hle_const : ∀ k : ℕ, p n (f₁ x - f₂ x) ≤
          p n (s (ψ k) x - f₁ x) + p n (s (ψ k) x - f₂ x) := by
        intro k
        have hsplit : f₁ x - f₂ x = -(s (ψ k) x - f₁ x) + (s (ψ k) x - f₂ x) := by
          rw [neg_sub, sub_add_sub_cancel]
        rw [hsplit]
        calc p n (-(s (ψ k) x - f₁ x) + (s (ψ k) x - f₂ x))
            ≤ p n (-(s (ψ k) x - f₁ x)) + p n (s (ψ k) x - f₂ x) := map_add_le_add (p n) _ _
          _ = p n (s (ψ k) x - f₁ x) + p n (s (ψ k) x - f₂ x) := by rw [map_neg_eq_map]
      have hle0 : p n (f₁ x - f₂ x) ≤ 0 := ge_of_tendsto hzero_lim (Eventually.of_forall hle_const)
      exact le_antisymm hle0 (apply_nonneg (p n) _)
    rw [← ae_all_iff] at hae_zero
    filter_upwards [hae_zero] with x hx
    exact sub_eq_zero.mp (eq_zero_of_forall_seminorm_eq_zero hp hx)

/-! ### Section 3: Part 2 — Purely Atomic / Counting Measure on `ℕ` for Arbitrary Complete LCS -/

private lemma le_l1Seminorm_count_single {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : Seminorm ℝ E) {f : ℕ → E} (hf : Integrable (fun n => q (f n)) Measure.count) (k : ℕ) :
    q (f k) ≤ l1Seminorm Measure.count q f := by
  have hle_lint : ENNReal.ofReal (q (f k)) ≤ ∫⁻ n, ENNReal.ofReal (q (f n)) ∂Measure.count := by
    rw [lintegral_count]
    exact ENNReal.le_tsum k
  rw [l1Seminorm_eq_toReal_lintegral hf]
  have hfin : (∫⁻ n, ENNReal.ofReal (q (f n)) ∂Measure.count) ≠ ⊤ := by
    rw [lintegral_ofReal_eq_ofReal_l1Seminorm hf]
    exact ENNReal.ofReal_ne_top
  calc q (f k) = (ENNReal.ofReal (q (f k))).toReal := (ENNReal.toReal_ofReal (apply_nonneg q _)).symm
    _ ≤ (∫⁻ n, ENNReal.ofReal (q (f n)) ∂Measure.count).toReal := ENNReal.toReal_mono hfin hle_lint

private lemma sum_le_l1Seminorm_count {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : Seminorm ℝ E) {f : ℕ → E} (hf : Integrable (fun n => q (f n)) Measure.count) (F : Finset ℕ) :
    ∑ n ∈ F, q (f n) ≤ l1Seminorm Measure.count q f := by
  have hle_lint : ∑ n ∈ F, ENNReal.ofReal (q (f n)) ≤
      ∫⁻ n, ENNReal.ofReal (q (f n)) ∂Measure.count := by
    rw [lintegral_count]
    exact ENNReal.sum_le_tsum F
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => apply_nonneg q (f n))] at hle_lint
  rw [l1Seminorm_eq_toReal_lintegral hf]
  have hfin : (∫⁻ n, ENNReal.ofReal (q (f n)) ∂Measure.count) ≠ ⊤ := by
    rw [lintegral_ofReal_eq_ofReal_l1Seminorm hf]
    exact ENNReal.ofReal_ne_top
  calc ∑ n ∈ F, q (f n)
      = (ENNReal.ofReal (∑ n ∈ F, q (f n))).toReal :=
        (ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ => apply_nonneg q (f n))).symm
    _ ≤ (∫⁻ n, ENNReal.ofReal (q (f n)) ∂Measure.count).toReal := ENNReal.toReal_mono hfin hle_lint

private lemma part2_count {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E]
    {ι : Type} (p : SeminormFamily ℝ E ι) (hp : WithSeminorms p)
    {α : Type} [Preorder α] [IsDirected α (· ≤ ·)] [Nonempty α]
    (s : α → SimpleFunc ℕ E) (hs : IsL1CauchyNet Measure.count p s) :
    ∃ f : ℕ → E,
      (∀ k : ℕ, Tendsto (fun a => s a k) atTop (nhds (f k))) ∧
      RepresentsNet Measure.count p s f ∧
      (T2Space E → ∀ g : ℕ → E, RepresentsNet Measure.count p s g → g = f) := by
  have hpt_conv : ∀ k : ℕ, ∃ y : E, Tendsto (fun a => s a k) atTop (nhds y) := by
    intro k
    refine CompleteSpace.complete (cauchy_of_forall_seminorm_cauchy hp fun i ε hε => ?_)
    obtain ⟨a₀, ha₀⟩ := hs.2 i ε hε
    refine ⟨a₀, fun a ha b hb => ?_⟩
    exact lt_of_le_of_lt
      (le_l1Seminorm_count_single (p i) (integrable_sub_of_isIntegrableSimple (hs.1 a) (hs.1 b) i) k)
      (ha₀ a ha b hb)
  choose f hf using hpt_conv
  have htail_lint : ∀ i : ι, ∀ ε > 0, ∃ a₀ : α, ∀ a ≥ a₀,
      ∫⁻ n, ENNReal.ofReal (p i (s a n - f n)) ∂Measure.count ≤ ENNReal.ofReal ε := by
    intro i ε hε
    obtain ⟨a₀, ha₀⟩ := hs.2 i ε hε
    refine ⟨a₀, fun a ha => ?_⟩
    rw [lintegral_count, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => apply_nonneg (p i) _)]
    apply ENNReal.ofReal_le_ofReal
    have hlim_sum : Tendsto (fun b => ∑ n ∈ F, p i (s a n - s b n)) atTop
        (nhds (∑ n ∈ F, p i (s a n - f n))) := by
      refine tendsto_finsetSum F fun n _ => ?_
      have hcont : Continuous (fun y : E => p i (s a n - y)) :=
        (hp.continuous_seminorm i).comp (continuous_const.sub continuous_id)
      exact hcont.continuousAt.tendsto.comp (hf n)
    have hev_le : ∀ᶠ b in atTop, ∑ n ∈ F, p i (s a n - s b n) ≤ ε := by
      rw [Filter.eventually_atTop]
      refine ⟨a₀, fun b hb => le_of_lt (lt_of_le_of_lt
        (sum_le_l1Seminorm_count (p i) (integrable_sub_of_isIntegrableSimple (hs.1 a) (hs.1 b) i) F)
        (ha₀ a ha b hb))⟩
    exact le_of_tendsto hlim_sum hev_le
  have hrep_sub_int : ∀ a i, Integrable (fun n => p i (s a n - f n)) Measure.count := by
    intro a i
    obtain ⟨a₀, ha₀⟩ := htail_lint i 1 zero_lt_one
    have ha₀_int : Integrable (fun n => p i (s a₀ n - f n)) Measure.count :=
      integrable_of_lintegral_ofReal_lt_top (measurable_of_countable _).aestronglyMeasurable
        (lt_of_le_of_lt (ha₀ a₀ le_rfl) ENNReal.ofReal_lt_top)
    have hdiff_int := integrable_sub_of_isIntegrableSimple (hs.1 a) (hs.1 a₀) i
    refine (hdiff_int.add ha₀_int).mono' (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (apply_nonneg (p i) _)]
    have hsplit : s a n - f n = (s a n - s a₀ n) + (s a₀ n - f n) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [hsplit]
    exact map_add_le_add (p i) _ _
  have hrep_f_int : ∀ i, Integrable (fun n => p i (f n)) Measure.count := by
    intro i
    let a₀ : α := Classical.arbitrary α
    refine ((hs.1 a₀ i).add (hrep_sub_int a₀ i)).mono'
      (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards with n
    rw [Real.norm_of_nonneg (apply_nonneg (p i) _)]
    have hsplit : f n = s a₀ n - (s a₀ n - f n) := (sub_sub_cancel _ _).symm
    rw [hsplit]
    exact map_sub_le_add (p i) _ _
  have hrep_tendsto : ∀ i, Tendsto (fun a => l1Seminorm Measure.count (p i) (fun n => s a n - f n))
      atTop (nhds 0) := by
    intro i
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atTop]
    obtain ⟨a₀, ha₀⟩ := htail_lint i (ε / 2) (by linarith)
    refine ⟨a₀, fun a ha => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (l1Seminorm_nonneg (p i) _),
      l1Seminorm_eq_toReal_lintegral (hrep_sub_int a i)]
    have htoReal : (∫⁻ n, ENNReal.ofReal (p i (s a n - f n)) ∂Measure.count).toReal ≤ ε / 2 := by
      calc (∫⁻ n, ENNReal.ofReal (p i (s a n - f n)) ∂Measure.count).toReal
          ≤ (ENNReal.ofReal (ε / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (ha₀ a ha)
        _ = ε / 2 := ENNReal.toReal_ofReal (by linarith)
    linarith
  refine ⟨f, hf, ⟨hrep_f_int, hrep_sub_int, hrep_tendsto⟩, ?_⟩
  intro hT2 g hg
  funext k
  apply sub_eq_zero.mp
  refine eq_zero_of_forall_seminorm_eq_zero hp fun i => ?_
  have hlim_sum : Tendsto (fun a => l1Seminorm Measure.count (p i) (fun n => s a n - g n) +
      l1Seminorm Measure.count (p i) (fun n => s a n - f n)) atTop (nhds 0) := by
    simpa [add_zero] using (hg.2.2 i).add (hrep_tendsto i)
  have hle : ∀ a : α, p i (g k - f k) ≤
      l1Seminorm Measure.count (p i) (fun n => s a n - g n) +
        l1Seminorm Measure.count (p i) (fun n => s a n - f n) := by
    intro a
    have hsplit : g k - f k = -(s a k - g k) + (s a k - f k) := by
      rw [neg_sub, sub_add_sub_cancel]
    rw [hsplit]
    calc p i (-(s a k - g k) + (s a k - f k))
        ≤ p i (-(s a k - g k)) + p i (s a k - f k) := map_add_le_add (p i) _ _
      _ = p i (s a k - g k) + p i (s a k - f k) := by rw [map_neg_eq_map]
      _ ≤ l1Seminorm Measure.count (p i) (fun n => s a n - g n) +
            l1Seminorm Measure.count (p i) (fun n => s a n - f n) :=
          add_le_add (le_l1Seminorm_count_single (p i) (hg.2.1 a i) k)
            (le_l1Seminorm_count_single (p i) (hrep_sub_int a i) k)
  exact le_antisymm (ge_of_tendsto hlim_sum (Eventually.of_forall hle)) (apply_nonneg (p i) _)

/-! ### Section 4: Part 3 — Fréchet-Step Factorization (Strict LF-Spaces) -/

private lemma part3_frechet_step {X : Type} [MeasurableSpace X] (μ : Measure X)
    {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
    {ι : Type} (p : SeminormFamily ℝ E ι) (hp : WithSeminorms p)
    (F : Submodule ℝ E) [CompleteSpace F]
    (q : SeminormFamily ℝ F ℕ) (hq : WithSeminorms q)
    (sF : ℕ → SimpleFunc X F) (hsF : IsL1CauchySeq μ q sF) :
    ∃ f : X → E, (∀ x, f x ∈ F) ∧
      RepresentsSeq μ p (fun m => (sF m).map (Subtype.val : F → E)) f := by
  have : IsUniformAddGroup F := inferInstanceAs (IsUniformAddGroup F.toAddSubgroup)
  obtain ⟨⟨fF, φ, _, hae_lim, hfF_rep⟩, _⟩ := part1_frechet μ q hq sF hsF
  let f : X → E := fun x => (fF x : E)
  have hbound : ∀ i : ι, ∃ (S : Finset ℕ) (C : ℝ≥0), ∀ v : F,
      p i (v : E) ≤ (C : ℝ) * ∑ n ∈ S, q n v := by
    intro i
    have hcont : Continuous ((p i).comp F.subtype) :=
      (hp.continuous_seminorm i).comp continuous_subtype_val
    obtain ⟨S, C, _, hSC⟩ := Seminorm.bound_of_continuous hq ((p i).comp F.subtype) hcont
    refine ⟨S, C, fun v => ?_⟩
    calc p i (v : E) = ((p i).comp F.subtype) v := rfl
      _ ≤ (C • S.sup q) v := hSC v
      _ = (C : ℝ) * (S.sup q) v := rfl
      _ ≤ (C : ℝ) * ∑ n ∈ S, q n v := by
          refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
          have hsup_le : ∀ T : Finset ℕ, (T.sup q) v ≤ ∑ n ∈ T, q n v := by
            intro T
            induction T using Finset.cons_induction with
            | empty => simp
            | cons j T' hj ih =>
              rw [Finset.sup_cons, Seminorm.sup_apply, Finset.sum_cons]
              exact max_le
                (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => apply_nonneg (q k) v))
                (le_trans ih (le_add_of_nonneg_left (apply_nonneg (q j) v)))
          exact hsup_le S
  have hrep_f_int : ∀ i : ι, Integrable (fun x => p i (f x)) μ := by
    intro i
    obtain ⟨S, C, hSC⟩ := hbound i
    have hmeas : AEStronglyMeasurable (fun x => p i (f x)) μ := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => (measurable_seminorm_comp_simpleFunc (p i)
          ((sF (φ k)).map (Subtype.val : F → E))).aestronglyMeasurable) ?_
      filter_upwards [hae_lim] with x hx
      have hcont : Continuous (fun v : F => p i (v : E)) :=
        (hp.continuous_seminorm i).comp continuous_subtype_val
      exact hcont.continuousAt.tendsto.comp hx
    have hdom : Integrable (fun x => (C : ℝ) * ∑ n ∈ S, q n (fF x)) μ :=
      (integrable_finsetSum S fun n _ => hfF_rep.1 n).const_mul (C : ℝ)
    refine hdom.mono' hmeas ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (apply_nonneg (p i) _)]
    exact hSC (fF x)
  have hrep_sub_int : ∀ m i,
      Integrable (fun x => p i (((sF m).map (Subtype.val : F → E)) x - f x)) μ := by
    intro m i
    obtain ⟨S, C, hSC⟩ := hbound i
    have hmeas : AEStronglyMeasurable
        (fun x => p i (((sF m).map (Subtype.val : F → E)) x - f x)) μ := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => (measurable_seminorm_comp_simpleFunc (p i)
          (((sF m).map (Subtype.val : F → E)) -
            ((sF (φ k)).map (Subtype.val : F → E)))).aestronglyMeasurable) ?_
      filter_upwards [hae_lim] with x hx
      have hcont : Continuous (fun v : F => p i ((sF m x : E) - (v : E))) :=
        (hp.continuous_seminorm i).comp (continuous_const.sub continuous_subtype_val)
      exact hcont.continuousAt.tendsto.comp hx
    have hdom : Integrable (fun x => (C : ℝ) * ∑ n ∈ S, q n (sF m x - fF x)) μ :=
      (integrable_finsetSum S fun n _ => hfF_rep.2.1 m n).const_mul (C : ℝ)
    refine hdom.mono' hmeas ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (apply_nonneg (p i) _)]
    exact hSC (sF m x - fF x)
  have hrep_tendsto : ∀ i : ι,
      Tendsto (fun m => l1Seminorm μ (p i) (fun x => ((sF m).map (Subtype.val : F → E)) x - f x))
        atTop (nhds 0) := by
    intro i
    obtain ⟨S, C, hSC⟩ := hbound i
    have hupper : Tendsto (fun m => (C : ℝ) * ∑ n ∈ S, l1Seminorm μ (q n) (fun x => sF m x - fF x))
        atTop (nhds 0) := by
      have hsum : Tendsto (fun m => ∑ n ∈ S, l1Seminorm μ (q n) (fun x => sF m x - fF x))
          atTop (nhds (∑ _n ∈ S, (0 : ℝ))) :=
        tendsto_finsetSum S fun n _ => hfF_rep.2.2 n
      simpa [Finset.sum_const_zero, mul_zero] using hsum.const_mul (C : ℝ)
    refine squeeze_zero (fun m => integral_nonneg fun x => apply_nonneg (p i) _) (fun m => ?_) hupper
    calc l1Seminorm μ (p i) (fun x => ((sF m).map (Subtype.val : F → E)) x - f x)
        = ∫ x, p i ((sF m x - fF x : F) : E) ∂μ := rfl
      _ ≤ ∫ x, (C : ℝ) * ∑ n ∈ S, q n (sF m x - fF x) ∂μ :=
          integral_mono (hrep_sub_int m i)
            ((integrable_finsetSum S fun n _ => hfF_rep.2.1 m n).const_mul (C : ℝ))
            (fun x => hSC (sF m x - fF x))
      _ = (C : ℝ) * ∑ n ∈ S, l1Seminorm μ (q n) (fun x => sF m x - fF x) := by
          rw [integral_const_mul, integral_finsetSum S fun n _ => hfF_rep.2.1 m n]
          rfl
  exact ⟨f, fun x => (fF x).2, hrep_f_int, hrep_sub_int, hrep_tendsto⟩

/-! ### Section 5: Part 4 — Obstruction in `ℝ → ℝ` on `([0, 1], Lebesgue)` -/

private lemma withSeminorms_coordSeminorm : WithSeminorms coordSeminorm := by
  rw [SeminormFamily.withSeminorms_iff_topologicalSpace_eq_iInf]
  change (⨅ t : ℝ, TopologicalSpace.induced (fun v : ℝ → ℝ => v t) inferInstance) = _
  congr 1
  funext t
  let : TopologicalSpace (ℝ → ℝ) :=
    TopologicalSpace.induced (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) t) inferInstance
  have : IsTopologicalAddGroup (ℝ → ℝ) :=
    topologicalAddGroup_induced (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) t).toAddMonoidHom
  have ht := (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) t).withSeminorms_induced
    (norm_withSeminorms ℝ ℝ)
  rw [SeminormFamily.withSeminorms_iff_topologicalSpace_eq_iInf] at ht
  exact ht.trans (iInf_const (a := (coordSeminorm t).toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace))

private lemma stepNet_apply (F : Finset ℝ) (x t : ℝ) :
    stepNet F x t = if t ∈ F ∧ x ≤ t then 1 else 0 := by
  classical
  unfold stepNet
  have hsum : (∑ u ∈ F, SimpleFunc.piecewise (Set.Iic u) measurableSet_Iic
      (SimpleFunc.const ℝ (Pi.single u (1 : ℝ))) (SimpleFunc.const ℝ 0)) x t =
      ∑ u ∈ F, (if x ≤ u then Pi.single u (1 : ℝ) t else (0 : ℝ)) := by
    induction F using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, SimpleFunc.add_apply, Pi.add_apply, ih]
      congr 1
      by_cases hxa : x ≤ a
      · simp [SimpleFunc.piecewise_apply, Set.mem_Iic, hxa]
      · simp [SimpleFunc.piecewise_apply, Set.mem_Iic, hxa]
  rw [hsum]
  by_cases htF : t ∈ F
  · rw [Finset.sum_eq_single t]
    · by_cases hxt : x ≤ t
      · simp [htF, hxt]
      · simp [htF, hxt]
    · intro u _ hut
      by_cases hxu : x ≤ u
      · simp [hxu, Pi.single_eq_of_ne (Ne.symm hut)]
      · simp [hxu]
    · intro hnt; exact False.elim (hnt htF)
  · rw [if_neg (by intro h; exact htF h.1)]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hut : t ≠ u := fun h => htF (h ▸ hu)
    by_cases hxu : x ≤ u
    · simp [hxu, Pi.single_eq_of_ne hut]
    · simp [hxu]

private lemma isL1CauchyNet_stepNet : IsL1CauchyNet muUnit coordSeminorm stepNet := by
  constructor
  · intro F t
    have hfin : IsFiniteMeasure muUnit := by
      unfold muUnit
      exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hmeas : Measurable (fun x => coordSeminorm t (stepNet F x)) :=
      measurable_seminorm_comp_simpleFunc (coordSeminorm t) (stepNet F)
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (apply_nonneg (coordSeminorm t) _)]
    change |stepNet F x t| ≤ 1
    rw [stepNet_apply]
    split_ifs <;> norm_num
  · intro t ε hε
    refine ⟨{t}, fun F₁ hF₁ F₂ hF₂ => ?_⟩
    have ht1 : t ∈ F₁ := hF₁ (Finset.mem_singleton_self t)
    have ht2 : t ∈ F₂ := hF₂ (Finset.mem_singleton_self t)
    have hzero : (fun x => coordSeminorm t (stepNet F₁ x - stepNet F₂ x)) = fun _ => (0 : ℝ) := by
      funext x
      change |stepNet F₁ x t - stepNet F₂ x t| = 0
      simp [stepNet_apply, ht1, ht2]
    rw [l1Seminorm, hzero, integral_zero]
    exact hε

private lemma exists_two_sided_pos_measure_point {K : Set ℝ} (hK_sub : K ⊆ Set.Icc (0 : ℝ) 1)
    (_hK_meas : MeasurableSet K) (hK_pos : 0 < volume K) :
    ∃ t ∈ K, ∀ δ > 0,
      0 < volume (K ∩ Set.Ioo (t - δ) t) ∧ 0 < volume (K ∩ Set.Ioo t (t + δ)) := by
  let SL : Set ℝ := {t ∈ K | ∃ δ > 0, volume (K ∩ Set.Ioo (t - δ) t) = 0}
  let SR : Set ℝ := {t ∈ K | ∃ δ > 0, volume (K ∩ Set.Ioo t (t + δ)) = 0}
  have hSL_zero : volume SL = 0 := by
    let A : ℚ → Set ℝ := fun q => {t ∈ SL | (q : ℝ) < t ∧ volume (K ∩ Set.Ioo (q : ℝ) t) = 0}
    have hSL_sub : SL ⊆ ⋃ q : ℚ, A q := by
      intro t ht
      obtain ⟨δ, hδ, hvol⟩ := ht.2
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - δ < t by linarith)
      refine Set.mem_iUnion.mpr ⟨q, ht, hq2, ?_⟩
      exact measure_mono_null (Set.inter_subset_inter_right K (Set.Ioo_subset_Ioo_left (le_of_lt hq1))) hvol
    have hA_zero : ∀ q : ℚ, volume (A q) = 0 := by
      intro q
      by_cases hne : (A q).Nonempty
      · have hbdd : BddAbove (A q) := ⟨1, fun t ht => (hK_sub ht.1.1).2⟩
        let s : ℝ := sSup (A q)
        have hsub : A q ⊆ (K ∩ Set.Ioo (q : ℝ) s) ∪ {s} := by
          intro t ht
          have hle : t ≤ s := le_csSup hbdd ht
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact Or.inl ⟨ht.1.1, ht.2.1, hlt⟩
          · exact Or.inr rfl
        have hIoo_zero : volume (K ∩ Set.Ioo (q : ℝ) s) = 0 := by
          have hex : ∀ n : ℕ, ∃ t ∈ A q, s - 1 / ((n : ℝ) + 1) < t := fun n =>
            exists_lt_of_lt_csSup hne (by
              have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              dsimp [s]; linarith)
          choose u huA hu_lt using hex
          have hcov : K ∩ Set.Ioo (q : ℝ) s ⊆ ⋃ n : ℕ, (K ∩ Set.Ioo (q : ℝ) (u n)) := by
            intro x ⟨hxK, hqx, hxs⟩
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxs)
            refine Set.mem_iUnion.mpr ⟨n, hxK, hqx, ?_⟩
            linarith [hu_lt n]
          exact measure_mono_null hcov (measure_iUnion_null fun n => (huA n).2.2)
        exact measure_mono_null hsub (measure_union_null hIoo_zero (by simp))
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact measure_mono_null hSL_sub (measure_iUnion_null hA_zero)
  have hSR_zero : volume SR = 0 := by
    let B : ℚ → Set ℝ := fun q => {t ∈ SR | t < (q : ℝ) ∧ volume (K ∩ Set.Ioo t (q : ℝ)) = 0}
    have hSR_sub : SR ⊆ ⋃ q : ℚ, B q := by
      intro t ht
      obtain ⟨δ, hδ, hvol⟩ := ht.2
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + δ by linarith)
      refine Set.mem_iUnion.mpr ⟨q, ht, hq1, ?_⟩
      exact measure_mono_null (Set.inter_subset_inter_right K (Set.Ioo_subset_Ioo_right (le_of_lt hq2))) hvol
    have hB_zero : ∀ q : ℚ, volume (B q) = 0 := by
      intro q
      by_cases hne : (B q).Nonempty
      · have hbdd : BddBelow (B q) := ⟨0, fun t ht => (hK_sub ht.1.1).1⟩
        let s : ℝ := sInf (B q)
        have hsub : B q ⊆ (K ∩ Set.Ioo s (q : ℝ)) ∪ {s} := by
          intro t ht
          have hle : s ≤ t := csInf_le hbdd ht
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact Or.inl ⟨ht.1.1, hlt, ht.2.1⟩
          · exact Or.inr rfl
        have hIoo_zero : volume (K ∩ Set.Ioo s (q : ℝ)) = 0 := by
          have hex : ∀ n : ℕ, ∃ t ∈ B q, t < s + 1 / ((n : ℝ) + 1) := fun n =>
            exists_lt_of_csInf_lt hne (by
              have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              dsimp [s]; linarith)
          choose u huB hu_lt using hex
          have hcov : K ∩ Set.Ioo s (q : ℝ) ⊆ ⋃ n : ℕ, (K ∩ Set.Ioo (u n) (q : ℝ)) := by
            intro x ⟨hxK, hsx, hxq⟩
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hsx)
            refine Set.mem_iUnion.mpr ⟨n, hxK, ?_, hxq⟩
            linarith [hu_lt n]
          exact measure_mono_null hcov (measure_iUnion_null fun n => (huB n).2.2)
        exact measure_mono_null hsub (measure_union_null hIoo_zero (by simp))
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact measure_mono_null hSR_sub (measure_iUnion_null hB_zero)
  have hne : (K \ (SL ∪ SR)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact ne_of_gt hK_pos (measure_mono_null (Set.sdiff_eq_empty.mp hemp) (measure_union_null hSL_zero hSR_zero))
  obtain ⟨t, htK, ht_not⟩ := hne
  refine ⟨t, htK, fun δ hδ => ⟨?_, ?_⟩⟩
  · by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    exact ht_not (Or.inl ⟨htK, δ, hδ, h0⟩)
  · by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    exact ht_not (Or.inr ⟨htK, δ, hδ, h0⟩)

private lemma part4_counterexample :
    WithSeminorms coordSeminorm ∧
    (∃ f₁ f₂ : ℝ → (ℝ → ℝ),
      (∀ t : ℝ, Integrable (fun x => coordSeminorm t (f₁ x - f₂ x)) muUnit ∧
        l1Seminorm muUnit (coordSeminorm t) (fun x => f₁ x - f₂ x) = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, f₁ x ≠ f₂ x)) ∧
    (IsL1CauchyNet muUnit coordSeminorm stepNet ∧
      ∀ f : ℝ → (ℝ → ℝ), RepresentsNet muUnit coordSeminorm stepNet f →
        ∀ K : Set ℝ, K ⊆ Set.Icc (0 : ℝ) 1 → MeasurableSet K → 0 < muUnit K →
          ¬ ContinuousOn f K) := by
  refine ⟨withSeminorms_coordSeminorm, ?_, isL1CauchyNet_stepNet, ?_⟩
  · refine ⟨(0 : ℝ → (ℝ → ℝ)), (fun x t : ℝ => if x = t then (1 : ℝ) else 0), ?_, ?_⟩
    · intro t
      have hae : (fun x => coordSeminorm t ((0 : ℝ → (ℝ → ℝ)) x -
          (fun x t : ℝ => if x = t then (1 : ℝ) else 0) x)) =ᵐ[muUnit] (fun _ => (0 : ℝ)) := by
        have hne : ∀ᵐ x ∂muUnit, x ≠ t := by
          rw [ae_iff]
          have hsub : {x : ℝ | ¬ x ≠ t} ⊆ {t} := fun x hx => by simpa using hx
          refine measure_mono_null hsub ?_
          unfold muUnit
          exact le_antisymm (le_trans (Measure.restrict_apply_le _ _) (by simp)) bot_le
        filter_upwards [hne] with x hx
        change |(0 : ℝ) - (if x = t then (1 : ℝ) else 0)| = 0
        simp [hx]
      refine ⟨(integrable_zero _ _ _).congr hae.symm, ?_⟩
      rw [l1Seminorm, integral_congr_ae hae, integral_zero]
    · intro x _ hEq
      have h1 : (0 : ℝ) = 1 := by
        have := congrFun hEq x
        simp at this
      norm_num at h1
  · intro f hf K hK_sub hK_meas hK_pos hK_cont
    have hK_vol : 0 < volume K := by
      unfold muUnit at hK_pos
      rw [Measure.restrict_apply hK_meas, Set.inter_eq_left.mpr hK_sub] at hK_pos
      exact hK_pos
    obtain ⟨t, htK, ht_two⟩ := exists_two_sided_pos_measure_point hK_sub hK_meas hK_vol
    have hf_ae_t : ∀ᵐ x ∂muUnit, f x t = if x ≤ t then (1 : ℝ) else 0 := by
      have hlim := hf.2.2 t
      have hconst : ∀ᶠ F in (atTop : Filter (Finset ℝ)),
          l1Seminorm muUnit (coordSeminorm t) (fun x => stepNet F x - f x) =
            l1Seminorm muUnit (coordSeminorm t) (fun x => stepNet {t} x - f x) := by
        rw [Filter.eventually_atTop]
        refine ⟨{t}, fun F hF => ?_⟩
        have htF : t ∈ F := hF (Finset.mem_singleton_self t)
        have hfun : (fun x => coordSeminorm t (stepNet F x - f x)) =
            fun x => coordSeminorm t (stepNet {t} x - f x) := by
          funext x
          change |stepNet F x t - f x t| = |stepNet {t} x t - f x t|
          simp [stepNet_apply, htF]
        rw [l1Seminorm, l1Seminorm, hfun]
      have hzero : l1Seminorm muUnit (coordSeminorm t) (fun x => stepNet {t} x - f x) = 0 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) hlim
      have hint := hf.2.1 {t} t
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun x => apply_nonneg (coordSeminorm t) _) hint).mp hzero
      filter_upwards [hae0] with x hx
      change |stepNet {t} x t - f x t| = 0 at hx
      rw [stepNet_apply, abs_eq_zero, sub_eq_zero] at hx
      simpa using hx.symm
    have hnull : volume ({x ∈ Set.Icc (0 : ℝ) 1 | f x t ≠ if x ≤ t then (1 : ℝ) else 0}) = 0 := by
      unfold muUnit at hf_ae_t
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hf_ae_t
      have hsub : {x ∈ Set.Icc (0 : ℝ) 1 | f x t ≠ if x ≤ t then (1 : ℝ) else 0} ⊆
          {x | ¬ (x ∈ Set.Icc (0 : ℝ) 1 → f x t = if x ≤ t then (1 : ℝ) else 0)} := by
        intro x hx h
        exact hx.2 (h hx.1)
      exact measure_mono_null hsub hf_ae_t
    have hex_left : ∀ n : ℕ, ∃ a ∈ K, a ∈ Set.Ioo (t - 1 / ((n : ℝ) + 1)) t ∧ f a t = 1 := by
      intro n
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hpos := (ht_two (1 / ((n : ℝ) + 1)) hδ).1
      have hne : ((K ∩ Set.Ioo (t - 1 / ((n : ℝ) + 1)) t) \
          {x ∈ Set.Icc (0 : ℝ) 1 | f x t ≠ if x ≤ t then (1 : ℝ) else 0}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : K ∩ Set.Ioo (t - 1 / ((n : ℝ) + 1)) t ⊆
            {x ∈ Set.Icc (0 : ℝ) 1 | f x t ≠ if x ≤ t then (1 : ℝ) else 0} :=
          Set.sdiff_eq_empty.mp hemp
        exact ne_of_gt hpos (measure_mono_null hsub hnull)
      obtain ⟨a, ⟨haK, haIoo⟩, ha_good⟩ := hne
      refine ⟨a, haK, haIoo, ?_⟩
      by_contra hne1
      apply ha_good
      exact ⟨hK_sub haK, by simpa [le_of_lt haIoo.2] using hne1⟩
    have hex_right : ∀ n : ℕ, ∃ b ∈ K, b ∈ Set.Ioo t (t + 1 / ((n : ℝ) + 1)) ∧ f b t = 0 := by
      intro n
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hpos := (ht_two (1 / ((n : ℝ) + 1)) hδ).2
      have hne : ((K ∩ Set.Ioo t (t + 1 / ((n : ℝ) + 1))) \
          {x ∈ Set.Icc (0 : ℝ) 1 | f x t ≠ if x ≤ t then (1 : ℝ) else 0}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : K ∩ Set.Ioo t (t + 1 / ((n : ℝ) + 1)) ⊆
            {x ∈ Set.Icc (0 : ℝ) 1 | f x t ≠ if x ≤ t then (1 : ℝ) else 0} :=
          Set.sdiff_eq_empty.mp hemp
        exact ne_of_gt hpos (measure_mono_null hsub hnull)
      obtain ⟨b, ⟨hbK, hbIoo⟩, hb_good⟩ := hne
      refine ⟨b, hbK, hbIoo, ?_⟩
      by_contra hne0
      apply hb_good
      exact ⟨hK_sub hbK, by simpa [not_le.mpr hbIoo.1] using hne0⟩
    choose a haK haIoo ha_val using hex_left
    choose b hbK hbIoo hb_val using hex_right
    have ha_tendsto : Tendsto a atTop (nhdsWithin t K) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_sub_nhds_zero_iff.mp ?_, Eventually.of_forall haK⟩
      refine squeeze_zero_norm' (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards with n
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(haIoo n).1, (haIoo n).2]
    have hb_tendsto : Tendsto b atTop (nhdsWithin t K) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_sub_nhds_zero_iff.mp ?_, Eventually.of_forall hbK⟩
      refine squeeze_zero_norm' (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards with n
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hbIoo n).1, (hbIoo n).2]
    have hcont_t : ContinuousWithinAt (fun x => f x t) K t :=
      (continuous_apply t).continuousAt.comp_continuousWithinAt (hK_cont t htK)
    have h1 : Tendsto (fun n => f (a n) t) atTop (nhds (f t t)) :=
      hcont_t.tendsto.comp ha_tendsto
    have h0 : Tendsto (fun n => f (b n) t) atTop (nhds (f t t)) :=
      hcont_t.tendsto.comp hb_tendsto
    have hft1 : f t t = 1 := tendsto_nhds_unique h1 (by simp [ha_val])
    have hft0 : f t t = 0 := tendsto_nhds_unique h0 (by simp [hb_val])
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_333452.main :=
  ⟨@part1_frechet, @part2_count, @part3_frechet_step, part4_counterexample⟩
