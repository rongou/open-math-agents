import OMAStatements.S_mo_503422
import Mathlib
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

private lemma transport {X : Type*} [MeasurableSpace X] (μ : Measure X) (κ : Kernel X X) (h : κ ∘ₘ μ = μ) (s : Set X) (hs : NullMeasurableSet s μ) (hc : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, y ∉ s) : ∀ᵐ y ∂μ, y ∉ s := by
  obtain ⟨t, ht, heq⟩ := hs
  have heq' := heq
  rw [← h] at heq'
  have hk := Measure.ae_ae_of_ae_bind κ.aemeasurable heq'
  have ht0 : ∀ᵐ x ∂μ, κ x t = 0 := by
    filter_upwards [hk, hc] with x hx hy
    have ha : ∀ᵐ y ∂κ x, y ∉ t := by
      filter_upwards [hx, hy] with y he hn
      exact fun hy ↦ hn (Eq.mpr he hy)
    simpa using ae_iff.mp ha
  have h0 : μ t = 0 := by
    rw [← h, Measure.bind_apply ht κ.aemeasurable, lintegral_congr_ae ht0]
    simp
  filter_upwards [heq, (ae_iff.mpr (by simpa using h0) : ∀ᵐ x ∂μ, x ∉ t)] with x he hn
  exact fun hy ↦ hn (Eq.mp he hy)

private lemma hullSmall {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {s t : Set Y} (ht : MeasurableSet t) (h : s ⊆ t) : ∀ᵐ y ∂μ, y ∈ toMeasurable μ s → y ∈ t := by
  let u := toMeasurable μ s
  have h1 : μ s ≤ μ (u ∩ t) := measure_mono (subset_inter (subset_toMeasurable μ s) h)
  have he : u \ t = u \ (u ∩ t) := by ext x; simp
  have hd : μ (u \ t) = 0 := by
    rw [he, measure_sdiff inter_subset_left ((measurableSet_toMeasurable μ s).inter ht).nullMeasurableSet (measure_ne_top _ _)]
    exact tsub_eq_zero_of_le ((measure_toMeasurable (μ := μ) s).le.trans h1)
  rw [ae_iff]
  convert hd using 2
  ext x
  simp [u]

private lemma continuousRangeNM {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (f : (ℕ → ℕ) → Y) (hf : Continuous f) : NullMeasurableSet (range f) μ := by
  classical
  let C (n : ℕ) (p : ℕ →₀ ℕ) : Set (ℕ → ℕ) := {b | ∀ i < n, b i = p i}
  let S (n : ℕ) (p : ℕ →₀ ℕ) := f '' C n p
  let H (n : ℕ) (p : ℕ →₀ ℕ) := toMeasurable μ (S n p)
  have next (n : ℕ) (p : ℕ →₀ ℕ) : ∀ᵐ y ∂μ, y ∈ H n p → ∃ k, y ∈ H (n+1) (p.update n k) := by
    have h := hullSmall μ (s := S n p) (t := ⋃ k, H (n+1) (p.update n k)) (MeasurableSet.iUnion fun k => measurableSet_toMeasurable ..) (by
      rintro _ ⟨b, hb, rfl⟩
      apply mem_iUnion.mpr
      refine ⟨b n, subset_toMeasurable _ _ ⟨b, ?_, rfl⟩⟩
      intro i hi
      by_cases e : i = n
      · simp [e]
      · simpa [Finsupp.update, e, Ne.symm e] using hb i (by omega))
    simpa only [mem_iUnion] using h
  have closed (n : ℕ) (p : ℕ →₀ ℕ) := hullSmall μ (s := S n p) isClosed_closure.measurableSet subset_closure
  have hall := ae_all_iff.mpr fun n => ae_all_iff.mpr fun p => (next n p).and (closed n p)
  refine ⟨H 0 0, measurableSet_toMeasurable .., ?_⟩
  filter_upwards [hall] with y hy
  apply propext
  constructor
  · rintro ⟨b,rfl⟩
    exact subset_toMeasurable _ _ ⟨b, by simp [C], rfl⟩
  · intro hy0
    let step (n : ℕ) (p : {p // y ∈ H n p}) : {p // y ∈ H (n+1) p} := ⟨p.val.update n ((hy n p.val).1 p.property).choose, ((hy n p.val).1 p.property).choose_spec⟩
    let path (n : ℕ) : {p // y ∈ H n p} := Nat.rec ⟨0,hy0⟩ step n
    have stable (n i : ℕ) (hi : i < n) : (path (n+1)).val i = (path n).val i := by
      simp [path, step, Finsupp.update, Nat.ne_of_lt hi]
    let b (i : ℕ) := (path (i+1)).val i
    have matchb (n i : ℕ) (hi : i < n) : (path n).val i = b i := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases e : i = n
        · subst i; rfl
        · exact (stable n i (by omega)).trans (ih (by omega))
    have approx (n : ℕ) : ∃ a ∈ C n (path n).val, dist (f a) y < 1 / ((n:ℝ)+1) := by
      have h := Metric.mem_closure_iff.mp ((hy n (path n).val).2 (path n).property) (1 / ((n:ℝ)+1)) (by positivity)
      obtain ⟨_, ⟨a,ha,rfl⟩, hd⟩ := h
      exact ⟨a,ha, by simpa [dist_comm] using hd⟩
    choose a ha hd using approx
    have hab : Tendsto a atTop (𝓝 b) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_gt_atTop i] with n hn
      exact (ha n i hn).trans (matchb n i hn)
    refine ⟨b, tendsto_nhds_unique (hf.continuousAt.tendsto.comp hab) ?_⟩
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he))] with n hn
    exact (hd n).trans hn

private lemma projectionGood (s : Set ((ℕ → ℂ) × ℂ)) (hs : MeasurableSet s) (μ : Measure (ℕ → ℂ)) [IsFiniteMeasure μ] : NullMeasurableSet (Prod.fst '' s) μ := by
  have h := hs.analyticSet.image_of_continuous continuous_fst
  rw [AnalyticSet_def] at h
  rcases h with h | ⟨g,hg,he⟩
  · simp [h]
  · letI := TopologicalSpace.metrizableSpaceMetric (ℕ → ℂ)
    rw [← he]
    exact continuousRangeNM μ g hg

private noncomputable def avg (q : (ℕ → ℂ) × ℂ) (N : ℕ) := (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, q.1 n * q.2 ^ (n + 1)
private def bad : Set ((ℕ → ℂ) × ℂ) := {q | ‖q.2‖ = 1 ∧ ¬ ∃ l, Tendsto (avg q) atTop (𝓝 l)}
private lemma badMeas : MeasurableSet bad := by
  have hm (n : ℕ) : Measurable (fun q => avg q n) := by unfold avg; fun_prop
  apply MeasurableSet.inter (measurableSet_eq_fun (by fun_prop) measurable_const)
  apply MeasurableSet.compl
  exact measurableSet_exists_tendsto hm

theorem OMA.solution : type_of% @OMA.S_mo_503422.main := by
  intro X _ μ _ T f κ _ hT hf hdecomp herg hcomp
  let A (x : X) (n : ℕ) := f (T^[n+1] x)
  have hm : AEMeasurable A μ := by
    apply aemeasurable_pi_lambda
    intro n
    exact hf.aemeasurable.comp_quasiMeasurePreserving (hT.iterate (n+1)).quasiMeasurePreserving
  let B := hm.mk A
  have hB : Measurable B := hm.measurable_mk
  have hn := projectionGood bad badMeas (μ.map B)
  have hb : NullMeasurableSet (B ⁻¹' (Prod.fst '' bad)) μ := hn.preimage ⟨hB, Measure.AbsolutelyContinuous.rfl⟩
  have hh : NullMeasurableSet (A ⁻¹' (Prod.fst '' bad)) μ := by
    apply hb.congr
    filter_upwards [hm.ae_eq_mk] with x hx
    change (B x ∈ _) = (A x ∈ _)
    rw [hx]
  have he (x : X) : x ∉ A ⁻¹' (Prod.fst '' bad) ↔ OMA.S_mo_503422.ConvergesForEveryPhase T f x := by
    classical
    constructor
    · intro hx z hz
      by_contra hh
      exact hx ⟨(A x, z), ⟨hz, hh⟩, rfl⟩
    · intro hx h
      obtain ⟨⟨b,z⟩, ⟨hz,hn⟩, heq⟩ := h
      change b = A x at heq
      subst b
      exact hn (hx z hz)
  simpa only [he] using transport μ κ hdecomp _ hh (by simpa only [he] using hcomp)
