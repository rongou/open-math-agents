import OMAStatements.S_mo_211438
/- References:
shurtados, Uniform sub-linearity of sub-additive functions on groups, 2015, https://mathoverflow.net/questions/211438
Rick Durrett, Probability: Theory and Examples, fifth edition, 2019, https://doi.org/10.1017/9781108591034 (Borel–Cantelli lemma, strong law, central limit theorem).
Open Math Agents, proofs/mo-9551.lean (indep_curry, adapted as indep_rows).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open OMA.S_mo_211438

namespace OMA.Mo211438

/- A full-support index law gives almost-sure hits before deterministic horizons. -/
namespace AllLaws

noncomputable def indexLaw : PMF ℕ :=
  PMF.normalize (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ n)
    (by rw [ENNReal.tsum_geometric]; norm_num)
    (by rw [ENNReal.tsum_geometric]; norm_num)

lemma indexLaw_pos (k : ℕ) : 0 < indexLaw k := by
  unfold indexLaw
  rw [PMF.normalize_apply, ENNReal.tsum_geometric]
  norm_num
  exact pos_iff_ne_zero.2 (pow_ne_zero _ (by norm_num))

lemma hits : ∃ N : ℕ → ℕ, Monotone N ∧
    ∀ᵐ ω : (ℕ → ℕ) ∂Measure.infinitePi (fun _ : ℕ => indexLaw.toMeasure),
      ∀ᶠ k in atTop, ∃ i < N k, k ≤ ω i := by
  let P := Measure.infinitePi (fun _ : ℕ => indexLaw.toMeasure)
  let A (k n : ℕ) : Set (ℕ → ℕ) := {ω | ∀ i < n, ω i ≠ k}
  have hA (k n : ℕ) : P (A k n) = (1 - indexLaw k) ^ n := by
    have he : A k n = ⋂ i ∈ Finset.range n, (fun ω : ℕ → ℕ => ω i) ⁻¹' {k}ᶜ := by
      ext ω
      simp [A]
    have hind : iIndepFun (fun i (ω : ℕ → ℕ) => ω i) P :=
      iIndepFun_infinitePi (fun _ => measurable_id)
    have hc (i : ℕ) : P ((fun ω : ℕ → ℕ => ω i) ⁻¹' {k}ᶜ) = 1 - indexLaw k := by
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => indexLaw.toMeasure) i).measure_preimage
        (measurableSet_singleton k).compl.nullMeasurableSet, prob_compl_eq_one_sub (measurableSet_singleton k),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
    rw [he, hind.measure_inter_preimage_eq_mul (Finset.range n)
      (fun _ _ => (measurableSet_singleton k).compl)]
    simp only [hc, Finset.prod_const, Finset.card_range]
  have hN (k : ℕ) : ∃ n, ∀ m ≥ n, (1 - indexLaw k) ^ m < (1 / 2 : ℝ≥0∞) ^ k := by
    have hp : 1 - indexLaw k < 1 := ENNReal.sub_lt_self (by simp) (by simp) (ne_of_gt (indexLaw_pos k))
    have hpos : 0 < (1 / 2 : ℝ≥0∞) ^ k := pos_iff_ne_zero.2 (pow_ne_zero _ (by norm_num))
    exact eventually_atTop.1 ((tendsto_order.1
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)).2 _ hpos)
  choose M hM using hN
  let N (k : ℕ) := (Finset.range (k+1)).sup M
  have hMN (k : ℕ) : M k ≤ N k := Finset.le_sup (f := M) (by simp)
  have hmono : Monotone N := by
    intro i j hij
    exact Finset.sup_mono (Finset.range_subset.2 (fun x hx => Finset.mem_range.2 (hx.trans_le (Nat.succ_le_succ hij))))
  refine ⟨N, hmono, ?_⟩
  have hsum : (∑' k, P (A k (N k))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun k : ℕ => (1 / 2 : ℝ≥0∞) ^ k) fun k => ?_)
    · rw [ENNReal.tsum_geometric]
      norm_num
    · rw [hA]
      exact (hM k (N k) (hMN k)).le
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with k hk
  by_contra! h
  exact hk (fun i hi he => by have := h i hi; omega)

noncomputable def budget {G : Type} [Group G] (f : G → ℝ) (pick : ℝ → G)
    (N : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1 + |f 1|
  | k+1 => budget f pick N k +
      |f ((pick (((N k : ℝ) + 1) * (budget f pick N k + 1) + |f 1|))⁻¹)|

noncomputable def jump {G : Type} [Group G] (f : G → ℝ) (pick : ℝ → G)
    (N : ℕ → ℕ) (k : ℕ) : G :=
  pick (((N k : ℝ) + 1) * (budget f pick N k + 1) + |f 1|)

lemma budget_mono {G : Type} [Group G] (f : G → ℝ) (pick : ℝ → G) (N : ℕ → ℕ) :
    Monotone (budget f pick N) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [budget]
  exact le_add_of_nonneg_right (abs_nonneg _)

lemma budget_nonneg {G : Type} [Group G] (f : G → ℝ) (pick : ℝ → G) (N : ℕ → ℕ)
    (k : ℕ) : 0 ≤ budget f pick N k := by
  refine le_trans ?_ (budget_mono f pick N (Nat.zero_le k))
  simp [budget, add_nonneg]

lemma position_inv_bound {G : Type} [Group G] (f : G → ℝ)
    (hsub : ∀ g h : G, f (g*h) ≤ f g + f h) (pick : ℝ → G) (N : ℕ → ℕ)
    (ω : ℕ → ℕ) (k n : ℕ) (hω : ∀ i < n, ω i < k) :
    f ((position (fun i => jump f pick N (ω i)) n)⁻¹) ≤
      |f 1| + (n : ℝ) * budget f pick N k := by
  induction n with
  | zero => simpa [position] using le_abs_self (f 1)
  | succ n ih =>
    have hle := ih (fun i hi => hω i (by omega))
    have hj : f ((jump f pick N (ω n))⁻¹) ≤ budget f pick N k := by
      refine (le_abs_self _).trans ?_
      refine le_trans ?_ (budget_mono f pick N (hω n (by omega)))
      rw [budget]
      exact le_add_of_nonneg_left (budget_nonneg f pick N (ω n))
    rw [position, mul_inv_rev]
    push_cast
    linarith [hsub ((position (fun i => jump f pick N (ω i)) n)⁻¹)
      ((jump f pick N (ω n))⁻¹)]

lemma jump_at_hit {G : Type} [Group G] (f : G → ℝ)
    (hsub : ∀ g h : G, f (g*h) ≤ f g + f h)
    (pick : ℝ → G) (hpick : ∀ r, r < f (pick r)) (N : ℕ → ℕ) (hN : Monotone N)
    (ω : ℕ → ℕ) (k n : ℕ) (hn : n < N k) (hk : k ≤ ω n)
    (hω : ∀ i < n, ω i < k) :
    (n : ℝ) + 1 < f (position (fun i => jump f pick N (ω i)) (n+1)) := by
  let p := position (fun i => jump f pick N (ω i)) n
  let x := jump f pick N (ω n)
  have hx : (((N (ω n) : ℝ) + 1) * (budget f pick N (ω n) + 1) + |f 1|) < f x := hpick _
  have hp := position_inv_bound f hsub pick N ω (ω n) n
    (fun i hi => (hω i hi).trans_le hk)
  have hxp : f x ≤ f (x*p) + f (p⁻¹) := by simpa using hsub (x*p) (p⁻¹)
  have hn' : (n : ℝ) + 1 ≤ (N (ω n) : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (hn.le.trans (hN hk))
  have hm := mul_le_mul_of_nonneg_right hn' (show 0 ≤ budget f pick N (ω n) + 1 by
    linarith [budget_nonneg f pick N (ω n)])
  change (n : ℝ) + 1 < f (x*p)
  change f (p⁻¹) ≤ _ at hp
  nlinarith [budget_nonneg f pick N (ω n)]

lemma map_indices {G : Type} (g : ℕ → G) :
    letI : MeasurableSpace G := ⊤
    MeasurePreserving (fun ω : ℕ → ℕ => fun i => g (ω i))
      (Measure.infinitePi (fun _ : ℕ => indexLaw.toMeasure))
      (Measure.infinitePi (fun _ : ℕ => (indexLaw.map g).toMeasure)) := by
  letI : MeasurableSpace G := ⊤
  have hg : Measurable g := measurable_of_countable g
  have hi (i : ℕ) : Measurable (fun ω : ℕ → ℕ => g (ω i)) := hg.comp (measurable_pi_apply i)
  refine ⟨measurable_pi_lambda _ hi, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hi).1
    (iIndepFun_infinitePi (fun _ => hg))]
  congr 1
  funext i
  change Measure.map (g ∘ (fun ω : ℕ → ℕ => ω i)) _ = _
  rw [← Measure.map_map hg (measurable_pi_apply i),
    (measurePreserving_eval_infinitePi (fun _ : ℕ => indexLaw.toMeasure) i).map_eq,
    PMF.toMeasure_map _ _ hg]

lemma bounded_of_all_laws {G : Type} [Group G] (f : G → ℝ)
    (hsub : ∀ g h : G, f (g*h) ≤ f g + f h) (hzero : ∀ μ : PMF G, ZeroSpeed f μ) :
    ∃ C, ∀ g, f g ≤ C := by
  classical
  by_contra! h
  choose pick hpick using h
  obtain ⟨N, hN, hhit⟩ := hits
  let g := jump f pick N
  letI : MeasurableSpace G := ⊤
  have hz := (map_indices g).quasiMeasurePreserving.ae (hzero (indexLaw.map g))
  have hef : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => indexLaw.toMeasure), False := by
    filter_upwards [hhit, hz] with ω hω hlim
    have hl : Tendsto (fun n : ℕ => f (position (fun i => g (ω i)) n) / (n : ℝ))
        atTop (nhds 0) := hlim
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((tendsto_order.1 hl).2 1 zero_lt_one)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hω
    let k := max k₀ ((Finset.range m).sup ω + 1)
    obtain ⟨i, hi, hik⟩ := hk₀ k (le_max_left _ _)
    let j := Nat.find (show ∃ j, k ≤ ω j from ⟨i, hik⟩)
    have hjk : k ≤ ω j := Nat.find_spec (show ∃ j, k ≤ ω j from ⟨i, hik⟩)
    have hji : j ≤ i := Nat.find_min' (show ∃ j, k ≤ ω j from ⟨i, hik⟩) hik
    have hjold (t : ℕ) (ht : t < j) : ω t < k :=
      lt_of_not_ge (Nat.find_min (show ∃ j, k ≤ ω j from ⟨i, hik⟩) ht)
    have hjm : m ≤ j := by
      by_contra! hlt
      have hle : ω j ≤ (Finset.range m).sup ω := Finset.le_sup (f := ω) (by simpa)
      have := le_max_right k₀ ((Finset.range m).sup ω + 1)
      omega
    have hp := jump_at_hit f hsub pick hpick N hN ω k j (hji.trans_lt hi) hjk hjold
    have hb := hm (j+1) (by omega)
    rw [div_lt_iff₀ (by positivity)] at hb
    push_cast at hb
    linarith
  have hfalse := (ae_iff.1 hef)
  simpa using hfalse

lemma all_laws : Implication false := by
  intro G _ S _ f hsub hzero
  obtain ⟨C, hC⟩ := bounded_of_all_laws f hsub (fun μ => hzero μ (by simp))
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N, fun w hw _ => (hC _).trans ?_⟩
  exact le_of_lt ((div_lt_iff₀ hε).1 (hN.trans_le (by exact_mod_cast hw)))

end AllLaws

/- A bounded interval captures vanishing mass for sums of nonzero i.i.d. increments. -/
namespace Scalar

noncomputable def partialSum {Ω : Type} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, X j ω

lemma measurable_partialSum {Ω : Type} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (partialSum X n) := by
  unfold partialSum
  fun_prop

noncomputable def test (R x : ℝ) : ℝ := if |x| ≤ R then 1 else 0

lemma test_nonneg (R x : ℝ) : 0 ≤ test R x := by unfold test; split <;> norm_num
lemma test_le_one (R x : ℝ) : test R x ≤ 1 := by unfold test; split <;> norm_num
lemma test_neg (R x : ℝ) : test R (-x) = test R x := by simp [test]

lemma measurable_test (R : ℝ) : Measurable (test R) := by
  unfold test
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_const

noncomputable def nearProb {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (R : ℝ) (n : ℕ) : ℝ := ∫ ω, test R (partialSum X n ω) ∂P

lemma nearProb_eq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (R : ℝ) (n : ℕ) :
    nearProb P X R n = P.real {ω | |partialSum X n ω| ≤ R} := by
  unfold nearProb
  rw [← integral_indicator_one (measurableSet_le ((measurable_partialSum X hX n).abs) measurable_const)]
  congr with ω

lemma nearProb_nonneg {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (R : ℝ) (n : ℕ) : 0 ≤ nearProb P X R n :=
  integral_nonneg fun _ => test_nonneg _ _

lemma small_gaussian_ball (v : NNReal) (hv : v ≠ 0) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ gaussianReal 0 v (Metric.closedBall 0 d) < ε := by
  let r (n : ℕ) : ℝ := (1 + (n : ℝ))⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrLim : Tendsto r atTop (nhds 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [r, Function.comp_def, one_div, add_comm] using h
  have hrMono : Antitone r := by
    intro n m hnm
    apply inv_anti₀ (by positivity)
    have hm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    change 1+(n : ℝ) ≤ 1+(m : ℝ)
    linarith
  let B (n : ℕ) := Metric.closedBall (0 : ℝ) (r n)
  have hB : (⋂ n, B n) = {(0 : ℝ)} := by
    ext x
    simp only [Set.mem_iInter, B, Metric.mem_closedBall, Real.dist_eq, sub_zero, Set.mem_singleton_iff]
    constructor
    · intro h
      have hle : |x| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hrLim h
      exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg x))
    · rintro rfl n
      simpa using (hr n).le
  have hp0 : gaussianReal 0 v (⋂ n, B n) = 0 := by
    rw [hB]
    exact (gaussianReal_absolutelyContinuous 0 hv) (by simp)
  have ht := tendsto_measure_iInter_atTop (μ := gaussianReal 0 v) (s := B)
    (fun n => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
    (fun n m h => Metric.closedBall_subset_closedBall (hrMono h)) ⟨0, measure_ne_top _ _⟩
  rw [hp0] at ht
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 ε hε)
  exact ⟨r n, hr n, hn n le_rfl⟩

lemma nearProb_tendsto {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (hLp : MemLp (X 0) 2 P)
    (hnz : ¬ (∀ᵐ ω ∂P, X 0 ω = 0)) (R : ℝ) :
    Tendsto (nearProb P X R) atTop (nhds 0) := by
  let mean := ∫ ω, X 0 ω ∂P
  by_cases hm : mean = 0
  · have hvar : 0 < Var[X 0; P] := by
      by_contra! hh
      have hv := le_antisymm hh (variance_nonneg (X 0) P)
      rw [variance_eq_integral (hX 0).aemeasurable] at hv
      change (∫ ω, (X 0 ω - mean)^2 ∂P) = 0 at hv
      rw [hm] at hv
      simp only [sub_zero] at hv
      have he := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall (fun ω => sq_nonneg (X 0 ω))) hLp.integrable_sq).1 hv
      apply hnz
      filter_upwards [he] with ω hω
      simpa using hω
    let v := (Var[X 0; P]).toNNReal
    have hv : v ≠ 0 := by simpa [v] using not_le.mpr hvar
    let G := gaussianReal 0 v
    let Z (n : ℕ) (ω : Ω) : ℝ := (Real.sqrt (n : ℝ))⁻¹ * partialSum X n ω
    have hclt : TendstoInDistribution Z atTop id (fun _ => P) G := by
      have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P)
        (X := X) (P' := G) (Y := id) HasLaw.id hLp hi hd
      simpa [Z, partialSum, show (∫ ω, X 0 ω ∂P) = 0 from hm] using h
    have hzM (n : ℕ) : Measurable (Z n) := measurable_const.mul (measurable_partialSum X hX n)
    have ht : Tendsto (fun n => P {ω | |partialSum X n ω| ≤ R}) atTop (nhds 0) := by
      apply ENNReal.tendsto_nhds_zero.2
      intro ε hε
      obtain ⟨d, hd0, hG⟩ := small_gaussian_ball v hv ε hε
      have htWeak := hclt.tendsto
      have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto htWeak
        (F := Metric.closedBall 0 d) Metric.isClosed_closedBall
      have hG' : (Measure.map id G) (Metric.closedBall 0 d) < ε := by
        rw [Measure.map_id]
        exact hG
      have hl := eventually_lt_of_limsup_lt (hlim.trans_lt hG')
      have hsmall : ∀ᶠ n : ℕ in atTop, (Real.sqrt (n : ℝ))⁻¹ * R < d := by
        have hlim0 : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ * R) atTop (nhds 0) := by
          simpa using ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).mul_const R
        exact (tendsto_order.1 hlim0).2 d hd0
      filter_upwards [hl, hsmall] with n hn hn'
      refine le_of_lt (lt_of_le_of_lt (measure_mono (t := Z n ⁻¹' Metric.closedBall 0 d) ?_) ?_)
      · intro ω hω
        change |partialSum X n ω| ≤ R at hω
        rw [mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero]
        dsimp [Z]
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (n : ℝ))⁻¹)]
        exact (mul_le_mul_of_nonneg_left hω (by positivity)).trans hn'.le
      · rwa [← Measure.map_apply (hzM n) Metric.isClosed_closedBall.measurableSet]
    have heq : nearProb P X R = fun n => P.real {ω | |partialSum X n ω| ≤ R} :=
      funext (nearProb_eq P X hX R)
    rw [heq]
    simpa only [Measure.real_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  · have hS := strong_law_ae X (hLp.integrable (by norm_num)) (fun _ _ h => hi.indepFun h) hd
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => test R (partialSum X n ω)) atTop (nhds (0 : ℝ)) := by
      filter_upwards [hS] with ω hω
      have hquot : Tendsto (fun n : ℕ => |partialSum X n ω| / (n : ℝ)) atTop (nhds |mean|) := by
        simpa only [partialSum, mean, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast,
          div_eq_mul_inv, mul_comm] using hω.abs
      have hmeanpos : 0 < |mean| := abs_pos.2 hm
      have hbound : Tendsto (fun n : ℕ => R / (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv, one_div] using
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
      have he : (fun n => test R (partialSum X n ω)) =ᶠ[atTop] fun _ => (0 : ℝ) := by
        filter_upwards [(tendsto_order.1 hquot).1 (|mean|/2) (by linarith),
          (tendsto_order.1 hbound).2 (|mean|/2) (by linarith), eventually_gt_atTop 0]
          with n hn₁ hn₂ hn₀
        have hc : 0 < (n : ℝ) := by exact_mod_cast hn₀
        have hh : R < |partialSum X n ω| :=
          (div_lt_div_iff_of_pos_right hc).1 (hn₂.trans hn₁)
        simp [test, not_le.2 hh]
      exact tendsto_const_nhds.congr' he.symm
    change Tendsto (fun n => ∫ ω, test R (partialSum X n ω) ∂P) atTop (nhds 0)
    simpa only [integral_zero, Function.comp_def] using tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1 : ℝ))
      (fun n => ((measurable_test R).comp (measurable_partialSum X hX n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => by
        change |test R (partialSum X n ω)| ≤ 1
        rw [abs_of_nonneg (test_nonneg _ _)]
        exact test_le_one _ _) hlim

end Scalar

/- Pair counts in disjoint blocks bound occupation uniformly over strip centers. -/
namespace Scalar

noncomputable def pairs (R : ℝ) (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, test R (s j - s i)

noncomputable def visits (C : ℝ) (n : ℕ) (s : ℕ → ℝ) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, test C (s i-a)

lemma visits_sq_le_pairs (C : ℝ) (n : ℕ) (s : ℕ → ℝ) (a : ℝ) :
    (visits C n s a)^2 ≤ pairs (2*C) n s := by
  unfold visits pairs
  rw [pow_two, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold test
  split_ifs with hi hj hpair <;> try norm_num
  all_goals
    exfalso
    have h : |s j - s i| ≤ |s j - a| + |s i - a| := by
      simpa only [abs_sub_comm a (s i)] using abs_sub_le (s j) a (s i)
    apply hpair
    linarith

lemma visits_mono (C : ℝ) (s : ℕ → ℝ) (a : ℝ) {n m : ℕ} (h : n ≤ m) :
    visits C n s a ≤ visits C m s a :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi => Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le h))
    (fun _ _ _ => test_nonneg _ _)

lemma pairs_nonneg (R : ℝ) (n : ℕ) (s : ℕ → ℝ) : 0 ≤ pairs R n s :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => test_nonneg _ _

lemma pairs_le (R : ℝ) (n : ℕ) (s : ℕ → ℝ) : pairs R n s ≤ (n : ℝ)^2 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, (1:ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => test_le_one _ _
    _ = _ := by simp [pow_two]

lemma measurable_pairs {Ω : Type} [MeasurableSpace Ω] (s : ℕ → Ω → ℝ)
    (hs : ∀ j, Measurable (s j)) (n : ℕ) (R : ℝ) :
    Measurable (fun ω => pairs R n (fun j => s j ω)) := by
  unfold pairs
  apply Finset.measurable_sum _
  intro i _
  apply Finset.measurable_sum _
  intro j _
  exact (measurable_test R).comp ((hs j).sub (hs i))

noncomputable def localSum {m : ℕ} (x : Fin m → ℝ) (j : ℕ) : ℝ :=
  ∑ k : Fin m, if (k : ℕ) < j then x k else 0

lemma measurable_localSum (m j : ℕ) : Measurable (fun x : Fin m → ℝ => localSum x j) := by
  unfold localSum
  apply Finset.measurable_sum _
  intro i _
  split_ifs <;> fun_prop

lemma localSum_eq {m j : ℕ} (hj : j ≤ m) (f : ℕ → ℝ) :
    localSum (fun k : Fin m => f k) j = ∑ k ∈ Finset.range j, f k := by
  unfold localSum
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < j then f k else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

def slice {Ω : Type} (X : ℕ → Ω → ℝ) (a m : ℕ) (ω : Ω) (j : Fin m) : ℝ := X (a+j) ω

lemma measurable_slice {Ω : Type} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (a m : ℕ) : Measurable (slice X a m) :=
  measurable_pi_lambda _ fun i => hX (a+i)

lemma slice_map {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hd : ∀ j, IdentDistrib (X j) (X 0) P P) (a m : ℕ) :
    Measure.map (slice X a m) P = Measure.pi (fun _ : Fin m => Measure.map (X 0) P) := by
  have hinj : Function.Injective (fun j : Fin m => a+(j:ℕ)) := by
    intro u v h
    apply Fin.ext
    change a+(u:ℕ) = a+(v:ℕ) at h
    omega
  calc
    _ = Measure.pi (fun j : Fin m => Measure.map (X (a+j)) P) :=
      (iIndepFun_iff_map_fun_eq_pi_map (fun j : Fin m => (hX (a+j)).aemeasurable)).1 (hi.precomp hinj)
    _ = _ := by
      congr 1
      funext i
      exact (hd _).map_eq

lemma slice_ident {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hd : ∀ j, IdentDistrib (X j) (X 0) P P) (a b m : ℕ) :
    IdentDistrib (slice X a m) (slice X b m) P P :=
  ⟨(measurable_slice X hX a m).aemeasurable, (measurable_slice X hX b m).aemeasurable,
    (slice_map P X hX hi hd a m).trans (slice_map P X hX hi hd b m).symm⟩

lemma shifted_sum_ident {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (a m : ℕ) :
    IdentDistrib (fun ω => ∑ j ∈ Finset.range m, X (a+j) ω) (partialSum X m) P P := by
  have h := (slice_ident P X hX hi hd a 0 m).comp (measurable_localSum m m)
  have he (b : ℕ) : (fun x : Fin m → ℝ => localSum x m) ∘ slice X b m =
      fun ω => ∑ j ∈ Finset.range m, X (b+j) ω := by
    funext ω
    exact localSum_eq (m := m) (j := m) le_rfl (fun j => X (b+j) ω)
  rw [he, he] at h
  change IdentDistrib _ (fun ω => ∑ j ∈ Finset.range m, X j ω) P P
  simpa only [zero_add] using h

lemma indep_rows {Ω κ : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → κ → Ω → ℝ) (hW : ∀ i j, Measurable (W i j))
    (h : iIndepFun (fun (p : Sigma fun _ : ℕ => κ) => W p.1 p.2) P) :
    iIndepFun (fun i ω j => W i j ω) P := by
  have hrow (i : ℕ) : iIndepFun (W i) P :=
    h.precomp (g := Sigma.mk i) (fun _ _ e => by simpa using e)
  have hprob : ∀ i j, IsProbabilityMeasure (P.map (W i j)) :=
    fun i j => Measure.isProbabilityMeasure_map (hW i j).aemeasurable
  let e := MeasurableEquiv.piCurry (fun (_ : ℕ) (_ : κ) => ℝ)
  have he : (fun ω i j => W i j ω) = e ∘ (fun ω (p : Sigma fun _ : ℕ => κ) => W p.1 p.2 ω) := rfl
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).2
  have hjoint : P.map (fun ω (p : Sigma fun _ : ℕ => κ) => W p.1 p.2 ω) =
      Measure.infinitePi (fun (p : Sigma fun _ : ℕ => κ) => P.map (W p.1 p.2)) :=
    iIndepFun.map_fun_eq_infinitePi_map (X := fun (p : Sigma fun _ : ℕ => κ) => W p.1 p.2)
      (fun p => hW p.1 p.2) h
  rw [he, ← Measure.map_map e.measurable (by fun_prop), hjoint]
  change (Measure.infinitePi (fun (p : Sigma fun _ : ℕ => κ) => P.map (W p.1 p.2))).map e =
    Measure.infinitePi (fun i => P.map (fun ω j => W i j ω))
  rw [show (Measure.infinitePi (fun (p : Sigma fun _ : ℕ => κ) => P.map (W p.1 p.2))).map e =
      Measure.infinitePi (fun i => Measure.infinitePi (fun j => P.map (W i j))) from
    Measure.infinitePi_map_piCurry (fun i j => P.map (W i j))]
  congr 1
  funext i
  exact (iIndepFun.map_fun_eq_infinitePi_map (hW i) (hrow i)).symm

lemma block_indep {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (m : ℕ) :
    iIndepFun (fun i => slice X (i*m) m) P := by
  apply indep_rows P (fun i (j : Fin m) => X (i*m+j)) (fun i j => hX _)
  apply hi.precomp (g := fun p : Sigma fun _ : ℕ => Fin m => p.1*m+(p.2:ℕ))
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  change a*m+(i:ℕ) = b*m+(j:ℕ) at h
  have ha : a = b := by
    have h₁ (c : ℕ) (k : Fin m) : (c*m+(k:ℕ))/m = c := by
      rw [Nat.mul_comm c m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k.isLt, add_zero]
    have he := congrArg (fun z : ℕ => z/m) h
    simpa only [h₁] using he
  subst b
  have he : i = j := Fin.ext (by omega)
  subst j
  rfl

noncomputable def blockPairs {Ω : Type} (X : ℕ → Ω → ℝ) (R : ℝ) (m i : ℕ) (ω : Ω) : ℝ :=
  pairs R m (localSum (slice X (i*m) m ω))

lemma blockPairs_eq {Ω : Type} (X : ℕ → Ω → ℝ) (R : ℝ) (m i : ℕ) (ω : Ω) :
    blockPairs X R m i ω = pairs R m (fun j => partialSum X (i*m+j) ω) := by
  unfold blockPairs pairs
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have he (j : ℕ) (hj : j ∈ Finset.range m) :
      partialSum X (i*m+j) ω = partialSum X (i*m) ω + localSum (slice X (i*m) m ω) j := by
    unfold partialSum
    rw [Finset.sum_range_add]
    rw [show localSum (slice X (i*m) m ω) j = _ from
      localSum_eq (Finset.mem_range.1 hj).le (fun k => X (i*m+k) ω)]
  dsimp only
  rw [he a ha, he b hb]
  congr 1
  ring

lemma blockPairs_law {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (R : ℝ) (m : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, blockPairs X R m i ω) / n)
      atTop (nhds (∫ ω, pairs R m (fun j => partialSum X j ω) ∂P)) := by
  let F (x : Fin m → ℝ) := pairs R m (localSum x)
  have hF : Measurable F := measurable_pairs (fun j x => localSum x j) (measurable_localSum m) m R
  have hI : iIndepFun (blockPairs X R m) P := (block_indep P X hX hi m).comp (fun _ => F) (fun _ => hF)
  have hD (i : ℕ) : IdentDistrib (blockPairs X R m i) (blockPairs X R m 0) P P := by
    change IdentDistrib (F ∘ slice X (i*m) m) (F ∘ slice X (0*m) m) P P
    rw [zero_mul]
    exact (slice_ident P X hX hi hd (i*m) 0 m).comp hF
  have hbd : ∀ᵐ ω ∂P, ‖blockPairs X R m 0 ω‖ ≤ (m : ℝ)^2 :=
    Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, blockPairs, abs_of_nonneg (pairs_nonneg _ _ _)]
      exact pairs_le _ _ _
  have hmeas : Measurable (blockPairs X R m 0) := hF.comp (measurable_slice X hX _ _)
  have hint : Integrable (blockPairs X R m 0) P :=
    ((memLp_top_of_bound hmeas.aestronglyMeasurable _ hbd).mono_exponent (show (1 : ℝ≥0∞) ≤ ∞ from le_top)).integrable le_rfl
  have h := strong_law_ae (blockPairs X R m) hint (fun _ _ h => hI.indepFun h) hD
  have h0 : (blockPairs X R m 0) = fun ω => pairs R m (fun j => partialSum X j ω) := by
    funext ω
    simpa only [zero_mul, zero_add] using blockPairs_eq X R m 0 ω
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, h0] using h

end Scalar

namespace Scalar

lemma integral_test_shift {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (R : ℝ) (i j : ℕ) (hij : i ≤ j) :
    (∫ ω, test R (partialSum X j ω - partialSum X i ω) ∂P) = nearProb P X R (j-i) := by
  have h (ω : Ω) : partialSum X j ω - partialSum X i ω =
      ∑ k ∈ Finset.range (j-i), X (i+k) ω := by
    have he := Finset.sum_range_add (fun k => X k ω) i (j-i)
    rw [Nat.add_sub_of_le hij] at he
    unfold partialSum
    linarith
  simpa only [Function.comp_def, h, nearProb] using
    ((shifted_sum_ident P X hX hi hd i (j-i)).comp (measurable_test R)).integral_eq

lemma sum_gap_le (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (i n : ℕ) (hi : i < n) :
    (∑ j ∈ Finset.range n, p (max i j - min i j)) ≤ 2 * ∑ j ∈ Finset.range n, p j := by
  have hleft : (∑ j ∈ Finset.range i, p (max i j - min i j)) =
      ∑ j ∈ Finset.range i, p (j+1) := by
    rw [← Finset.sum_range_reflect (fun j => p (j+1)) i]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [max_eq_left hj'.le, min_eq_right hj'.le]
    congr 1
    omega
  have hright : (∑ j ∈ Finset.range (n-i), p (max i (i+j) - min i (i+j))) =
      ∑ j ∈ Finset.range (n-i), p j := by
    apply Finset.sum_congr rfl
    intro j _
    simp
  have hsplit := Finset.sum_range_add (fun j => p (max i j - min i j)) i (n-i)
  rw [Nat.add_sub_of_le hi.le, hleft, hright] at hsplit
  rw [hsplit]
  have h₁ : (∑ j ∈ Finset.range i, p (j+1)) ≤ ∑ j ∈ Finset.range n, p j := by
    calc
      _ ≤ (∑ j ∈ Finset.range i, p (j+1)) + p 0 := le_add_of_nonneg_right (hp 0)
      _ = ∑ j ∈ Finset.range (i+1), p j := (Finset.sum_range_succ' p i).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => Finset.mem_range.2 ((Finset.mem_range.1 hx).trans_le hi)) (fun j _ _ => hp j)
  have h₂ : (∑ j ∈ Finset.range (n-i), p j) ≤ ∑ j ∈ Finset.range n, p j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_range.2 ((Finset.mem_range.1 hx).trans_le (Nat.sub_le _ _)))
      (fun j _ _ => hp j)
  linarith

lemma mean_pairs_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (R : ℝ) (n : ℕ) :
    (∫ ω, pairs R n (fun j => partialSum X j ω) ∂P) ≤
      n * (2 * ∑ k ∈ Finset.range n, nearProb P X R k) := by
  let Y (i j : ℕ) (ω : Ω) := test R (partialSum X j ω - partialSum X i ω)
  have hint (i j : ℕ) : Integrable (Y i j) P := by
    have hM : Measurable (Y i j) :=
      (measurable_test R).comp ((measurable_partialSum X hX j).sub (measurable_partialSum X hX i))
    exact ((memLp_top_of_bound hM.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      change |test R _| ≤ 1
      rw [abs_of_nonneg (test_nonneg _ _)]
      exact test_le_one _ _)).mono_exponent (show (1 : ℝ≥0∞) ≤ ∞ from le_top)).integrable le_rfl
  have hY (i j : ℕ) : (∫ ω, Y i j ω ∂P) = nearProb P X R (max i j - min i j) := by
    rcases le_total i j with h|h
    · rw [max_eq_right h, min_eq_left h]
      exact integral_test_shift P X hX hi hd R i j h
    · rw [max_eq_left h, min_eq_right h]
      have hsym : Y i j = Y j i := by
        funext ω
        change test R (partialSum X j ω - partialSum X i ω) = test R (partialSum X i ω - partialSum X j ω)
        rw [← neg_sub, test_neg]
      rw [hsym]
      exact integral_test_shift P X hX hi hd R j i h
  change (∫ ω, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Y i j ω ∂P) ≤ _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  simp only [integral_finsetSum _ (fun j _ => hint _ j), hY]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (2 * ∑ k ∈ Finset.range n, nearProb P X R k) :=
      Finset.sum_le_sum fun i hi' => sum_gap_le _ (nearProb_nonneg _ _ _) _ _ (Finset.mem_range.1 hi')
    _ = _ := by simp

lemma mean_pairs_small {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (hLp : MemLp (X 0) 2 P)
    (hnz : ¬ (∀ᵐ ω ∂P, X 0 ω = 0)) (R : ℝ) :
    Tendsto (fun n => (∫ ω, pairs R n (fun j => partialSum X j ω) ∂P) / (n : ℝ)^2)
      atTop (nhds 0) := by
  have hc := ((nearProb_tendsto P X hX hi hd hLp hnz R).cesaro).const_mul (2 : ℝ)
  simp only [mul_zero] at hc
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    (integral_nonneg fun ω => pairs_nonneg _ _ _) (sq_nonneg _)) ?_ hc
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (sq_pos_of_pos hn')).2
  change (∫ ω, pairs R n (fun j => partialSum X j ω) ∂P) ≤
    (2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, nearProb P X R k)) * (n : ℝ)^2
  have he : (2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, nearProb P X R k)) * (n : ℝ)^2 =
      n * (2 * ∑ k ∈ Finset.range n, nearProb P X R k) := by
    field_simp
  rw [he]
  exact mean_pairs_le P X hX hi hd R n

lemma total_visits_bound {Ω : Type} (X : ℕ → Ω → ℝ) (ω : Ω) (C δ a : ℝ)
    (m : ℕ) (hδm : 0 < δ * (m : ℝ)) (q : ℕ) :
    visits C (q*m) (fun j => partialSum X j ω) a ≤
      (q : ℝ) * (δ * (m : ℝ)) +
        (∑ i ∈ Finset.range q, blockPairs X (2*C) m i ω) / (δ * (m : ℝ)) := by
  induction q with
  | zero => simp [visits]
  | succ q ih =>
    have hblock : visits C m (fun j => partialSum X (q*m+j) ω) a ≤
        (δ * (m : ℝ)) + blockPairs X (2*C) m q ω / (δ * (m : ℝ)) := by
      rw [blockPairs_eq]
      apply le_of_sub_nonpos
      rw [sub_add_eq_sub_sub]
      apply (sub_nonpos.2)
      apply (le_div_iff₀ hδm).2
      nlinarith [visits_sq_le_pairs C m (fun j => partialSum X (q*m+j) ω) a,
        sq_nonneg (visits C m (fun j => partialSum X (q*m+j) ω) a - δ * (m : ℝ))]
    have he : visits C ((q+1)*m) (fun j => partialSum X j ω) a =
        visits C (q*m) (fun j => partialSum X j ω) a + visits C m (fun j => partialSum X (q*m+j) ω) a := by
      simp only [Nat.add_mul, one_mul, visits, Finset.sum_range_add]
    rw [he, Finset.sum_range_succ, add_div]
    push_cast
    linarith

lemma occupation_small {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (hLp : MemLp (X 0) 2 P)
    (hnz : ¬ (∀ᵐ ω ∂P, X 0 ω = 0)) (C : ℝ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ a : ℝ,
      visits C n (fun j => partialSum X j ω) a ≤ ε * (n : ℝ) := by
  have hA := ae_all_iff.2 (fun m => blockPairs_law P X hX hi hd (2*C) m)
  filter_upwards [hA] with ω hω
  intro ε hε
  let δ := ε/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1
    (mean_pairs_small P X hX hi hd hLp hnz (2*C))).2 (δ^2) (by positivity))
  let m := M+1
  have hm : 0 < m := by omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hμ := (div_lt_iff₀ (sq_pos_of_pos hm')).1 (hM m (by omega))
  obtain ⟨I, hI⟩ := eventually_atTop.1 ((tendsto_order.1 (hω m)).2
    (2*δ^2*(m : ℝ)^2) (by nlinarith [mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hm')]))
  refine eventually_atTop.2 ⟨I*m + m, fun n hn a => ?_⟩
  let q := n/m+1
  have hn₁ : n ≤ q*m := by
    have hh := Nat.mod_add_div n m
    have hh' := Nat.mod_lt n hm
    dsimp [q]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (n/m) m]
    omega
  have hn₂ : q*m ≤ 2*n := by
    have hh := Nat.div_mul_le_self n m
    dsimp [q]
    rw [Nat.add_mul, one_mul]
    omega
  have hIq : I ≤ q := by
    have hh : I*m ≤ n := by omega
    have hdv := (Nat.le_div_iff_mul_le hm).2 hh
    omega
  have hq : 0 < (q : ℝ) := by dsimp [q]; positivity
  have hh := (div_lt_iff₀ hq).1 (hI q hIq)
  have hb := (visits_mono C (fun j => partialSum X j ω) a hn₁).trans
    (total_visits_bound X ω C δ a m (by positivity) q)
  have hb' : (∑ i ∈ Finset.range q, blockPairs X (2*C) m i ω) / (δ*(m : ℝ)) ≤
      2*δ*(q : ℝ)*(m : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    exact hh.le.trans_eq (by ring)
  have hqm : (q : ℝ) * (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hn₂
  have hfin := mul_le_mul_of_nonneg_left hqm (show 0 ≤ 3*δ by positivity)
  have hlast := mul_nonneg (show 0 ≤ ε by positivity) (show 0 ≤ (n : ℝ) by positivity)
  dsimp [δ] at hb hb' hfin
  linarith

end Scalar

/- The score counts lit lamps in the best translate of an irrational strip. -/
namespace Lamps

abbrev Lattice := ℤ × ℤ
abbrev Config := Lattice →₀ ℤ

noncomputable def shift (a : Lattice) : Config ≃+ Config := Finsupp.domCongr (Equiv.addLeft a)

lemma shift_apply (a : Lattice) (l : Config) (z : Lattice) : shift a l z = l (z - a) := by
  rw [shift, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.addLeft_symm]
  congr 1
  change -a + z = z - a
  abel

noncomputable def shiftAction : Multiplicative Lattice →* MulAut (Multiplicative Config) where
  toFun a := AddEquiv.toMultiplicative (shift a.toAdd)
  map_one' := by
    ext l z
    change shift 0 l.toAdd z = l.toAdd z
    simp [shift_apply]
  map_mul' a b := by
    ext l z
    change shift (a.toAdd + b.toAdd) l.toAdd z = shift a.toAdd (shift b.toAdd l.toAdd) z
    simp only [shift_apply]
    congr 1
    abel

abbrev LampGroup := SemidirectProduct (Multiplicative Config) (Multiplicative Lattice) shiftAction

noncomputable def lampPair (l : Config) (p : Lattice) : LampGroup :=
  ⟨Multiplicative.ofAdd l, Multiplicative.ofAdd p⟩

def lamps (g : LampGroup) : Config := g.left.toAdd

def loc (g : LampGroup) : Lattice := g.right.toAdd

@[simp] lemma lamps_pair (l : Config) (p : Lattice) : lamps (lampPair l p) = l := rfl
@[simp] lemma loc_pair (l : Config) (p : Lattice) : loc (lampPair l p) = p := rfl
@[simp] lemma lamps_one : lamps (1 : LampGroup) = 0 := rfl
@[simp] lemma loc_one : loc (1 : LampGroup) = 0 := rfl
@[simp] lemma loc_mul (g h : LampGroup) : loc (g*h) = loc g + loc h := rfl
@[simp] lemma loc_inv (g : LampGroup) : loc g⁻¹ = -loc g := rfl
lemma lamps_mul (g h : LampGroup) : lamps (g*h) = lamps g + shift (loc g) (lamps h) := rfl
lemma lamps_inv (g : LampGroup) : lamps g⁻¹ = shift (-loc g) (-lamps g) := rfl

lemma support_shift (a : Lattice) (l : Config) :
    (shift a l).support = l.support.image (fun z => a + z) := by
  ext z
  rw [Finsupp.mem_support_iff, shift_apply, Finset.mem_image]
  constructor
  · intro hz
    exact ⟨z-a, Finsupp.mem_support_iff.2 hz, by abel⟩
  · rintro ⟨y, hy, rfl⟩
    have he : a+y-a = y := by abel
    rwa [he, ← Finsupp.mem_support_iff]

noncomputable def phi (z : Lattice) : ℝ := (z.2 : ℝ) - Real.sqrt 2 * (z.1 : ℝ)

@[simp] lemma phi_zero : phi 0 = 0 := by simp [phi]
@[simp] lemma phi_add (a b : Lattice) : phi (a+b) = phi a + phi b := by
  simp only [phi, Prod.snd_add, Prod.fst_add, Int.cast_add]
  ring

lemma phi_eq_zero {z : Lattice} (h : phi z = 0) : z = 0 := by
  rcases z with ⟨x,y⟩
  change (y : ℝ) - Real.sqrt 2 * (x : ℝ) = 0 at h
  have hx : x = 0 := by
    by_contra hn
    have he : Real.sqrt 2 = ((y : ℚ) / (x : ℚ) : ℚ) := by
      push_cast
      apply (eq_div_iff (by exact_mod_cast hn)).2
      linarith
    exact irrational_sqrt_two.ne_rat _ he
  subst x
  have hy : y = 0 := by exact_mod_cast (show (y : ℝ) = 0 by simpa using h)
  subst y
  rfl

noncomputable def stripCount (s : Finset Lattice) (r : ℝ) : ℕ :=
  (s.filter fun z => |phi z - r| ≤ 1).card

noncomputable def size (s : Finset Lattice) : ℝ := ⨆ r : ℝ, (stripCount s r : ℝ)

lemma stripCount_le (s : Finset Lattice) (r : ℝ) : stripCount s r ≤ s.card :=
  Finset.card_filter_le _ _

lemma stripCount_le_size (s : Finset Lattice) (r : ℝ) : (stripCount s r : ℝ) ≤ size s :=
  le_ciSup (f := fun r : ℝ => (stripCount s r : ℝ))
    ⟨s.card, by
      rintro _ ⟨x,rfl⟩
      change (stripCount s x : ℝ) ≤ (s.card : ℝ)
      exact_mod_cast stripCount_le s x⟩ r

lemma size_le_card (s : Finset Lattice) : size s ≤ s.card :=
  ciSup_le fun r => by exact_mod_cast stripCount_le s r

lemma size_nonneg (s : Finset Lattice) : 0 ≤ size s :=
  (Nat.cast_nonneg _).trans (stripCount_le_size s 0)

lemma size_mono {s t : Finset Lattice} (hst : s ⊆ t) : size s ≤ size t := by
  refine ciSup_le fun r => le_trans ?_ (stripCount_le_size t r)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hst)

lemma size_union (s t : Finset Lattice) : size (s ∪ t) ≤ size s + size t := by
  refine ciSup_le fun r => le_trans ?_ (add_le_add (stripCount_le_size s r) (stripCount_le_size t r))
  unfold stripCount
  rw [Finset.filter_union]
  exact_mod_cast Finset.card_union_le _ _

lemma stripCount_translate (s : Finset Lattice) (a : Lattice) (r : ℝ) :
    stripCount (s.image (fun z => a+z)) r = stripCount s (r-phi a) := by
  have he : (s.image (fun z => a+z)).filter (fun z => |phi z-r| ≤ 1) =
      (s.filter (fun z => |phi z-(r-phi a)| ≤ 1)).image (fun z => a+z) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      convert hz using 2
      rw [phi_add]
      ring
    · rintro ⟨y, ⟨hy, hphi⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      convert hphi using 2
      rw [phi_add]
      ring
  unfold stripCount
  rw [he, Finset.card_image_of_injective _ (add_right_injective a)]

lemma size_translate (s : Finset Lattice) (a : Lattice) :
    size (s.image (fun z => a+z)) = size s := by
  apply le_antisymm
  · refine ciSup_le fun r => ?_
    rw [stripCount_translate]
    exact stripCount_le_size s _
  · refine ciSup_le fun r => ?_
    have h := stripCount_le_size (s.image (fun z => a+z)) (r+phi a)
    simpa only [stripCount_translate, add_sub_cancel_right] using h

noncomputable def score (g : LampGroup) : ℝ := size (lamps g).support

lemma score_sub (g h : LampGroup) : score (g*h) ≤ score g + score h := by
  unfold score
  rw [lamps_mul]
  refine (size_mono Finsupp.support_add).trans ?_
  rw [support_shift]
  simpa only [size_translate] using size_union (lamps g).support ((lamps h).support.image (fun z => loc g + z))

@[simp] lemma score_inv (g : LampGroup) : score g⁻¹ = score g := by
  simp only [score, lamps_inv, support_shift, Finsupp.support_neg, size_translate]

lemma group_ext {g h : LampGroup} (hl : lamps g = lamps h) (hp : loc g = loc h) : g = h :=
  SemidirectProduct.ext hl hp

noncomputable def shiftG (p : Lattice) : LampGroup := lampPair 0 p
noncomputable def configG (l : Config) : LampGroup := lampPair l 0

lemma shiftG_mul (p q : Lattice) : shiftG p * shiftG q = shiftG (p+q) := by
  apply group_ext <;> simp [shiftG, lamps_mul]

lemma configG_mul (l m : Config) : configG l * configG m = configG (l+m) := by
  apply group_ext
  · simp only [configG, lamps_mul, loc_pair, lamps_pair, add_right_inj]
    ext z
    simp [shift_apply]
  · simp [configG]

lemma move_config (p : Lattice) (l : Config) :
    shiftG p * configG l * (shiftG p)⁻¹ = configG (shift p l) := by
  apply group_ext
  · simp [shiftG, configG, lamps_mul, lamps_inv]
  · simp [shiftG, configG]

lemma shiftG_zpow (p : Lattice) (z : ℤ) : (shiftG p)^z = shiftG (z • p) :=
  ((SemidirectProduct.inr (φ := shiftAction)).map_zpow (Multiplicative.ofAdd p) z).symm

lemma configG_single_zpow (p : Lattice) (z : ℤ) :
    (configG (Finsupp.single p 1))^z = configG (Finsupp.single p z) := by
  let f : Multiplicative ℤ →* LampGroup :=
    (SemidirectProduct.inl (φ := shiftAction)).comp
      (AddMonoidHom.toMultiplicative (Finsupp.singleAddHom p))
  have h : (Multiplicative.ofAdd (1 : ℤ))^z = Multiplicative.ofAdd z := by
    change z • (1 : ℤ) = z
    simp
  exact (f.map_zpow _ _).symm.trans (congrArg f h)

noncomputable def toggle : LampGroup := configG (Finsupp.single 0 1)
noncomputable def east : LampGroup := shiftG (1,0)
noncomputable def north : LampGroup := shiftG (0,1)

noncomputable def generators : Finset LampGroup := by
  classical
  let s : Finset LampGroup := {toggle, east, north}
  exact s ∪ s.image Inv.inv

lemma mem_generators (g : LampGroup) :
    g ∈ generators ↔ g = toggle ∨ g = east ∨ g = north ∨
      g = toggle⁻¹ ∨ g = east⁻¹ ∨ g = north⁻¹ := by
  classical
  simp only [generators, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro (h|⟨x,hx,rfl⟩)
    · tauto
    · rcases hx with rfl|rfl|rfl <;> tauto
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr ⟨toggle, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨east, Or.inr (Or.inl rfl), rfl⟩
    · exact Or.inr ⟨north, Or.inr (Or.inr rfl), rfl⟩

lemma generates : Generates generators := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rw [mem_generators] at hg ⊢
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [inv_inv] <;> tauto
  · let C := Subgroup.closure (generators : Set LampGroup)
    have ht : toggle ∈ C := Subgroup.subset_closure ((mem_generators _).2 (by tauto))
    have he : east ∈ C := Subgroup.subset_closure ((mem_generators _).2 (by tauto))
    have hn : north ∈ C := Subgroup.subset_closure ((mem_generators _).2 (by tauto))
    have hshift (p : Lattice) : shiftG p ∈ C := by
      have h := C.mul_mem (C.zpow_mem he p.1) (C.zpow_mem hn p.2)
      rw [east, north, shiftG_zpow, shiftG_zpow, shiftG_mul] at h
      convert h using 2
      ext <;> simp
    have hsingle (p : Lattice) (z : ℤ) : configG (Finsupp.single p z) ∈ C := by
      have h := C.mul_mem (C.mul_mem (hshift p) (C.zpow_mem ht z)) (C.inv_mem (hshift p))
      rw [toggle, configG_single_zpow, move_config] at h
      convert h using 2
      ext q
      simp only [shift_apply, Finsupp.single_apply]
      have heq : (0 : Lattice) = q - p ↔ p = q :=
        ⟨fun h => (sub_eq_zero.1 h.symm).symm, fun h => by subst q; simp⟩
      simp only [heq]
    have hconfig (l : Config) : configG l ∈ C := by
      induction l using Finsupp.induction with
      | zero => exact C.one_mem
      | single_add p z l _ _ ih =>
        rw [← configG_mul]
        exact C.mul_mem (hsingle _ _) ih
    apply top_unique
    intro g _
    have h := C.mul_mem (hconfig (lamps g)) (hshift (loc g))
    convert h using 1
    apply group_ext <;> simp [configG, shiftG, lamps_mul]

noncomputable def point (n : ℕ) : Lattice := (n, ⌊Real.sqrt 2 * (n : ℝ)⌋)

lemma point_strip (n : ℕ) : |phi (point n)| ≤ 1 := by
  have h₁ := Int.floor_le (Real.sqrt 2 * (n : ℝ))
  have h₂ := Int.lt_floor_add_one (Real.sqrt 2 * (n : ℝ))
  apply abs_le.2
  simp only [phi, point, Int.cast_natCast]
  constructor <;> linarith

noncomputable def rise (n : ℕ) : ℕ := ((point (n+1)).2 - (point n).2).toNat

lemma point_succ (n : ℕ) : point (n+1) = point n + (1, (rise n : ℤ)) := by
  have h : (point n).2 ≤ (point (n+1)).2 := by
    apply Int.floor_mono
    gcongr
    omega
  ext
  · simp [point]
  · change (point (n+1)).2 = (point n).2 + (rise n : ℤ)
    rw [rise, Int.toNat_of_nonneg (sub_nonneg.2 h)]
    abel

lemma rise_le (n : ℕ) : rise n ≤ 2 := by
  have ha : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h := Int.floor_le (Real.sqrt 2 * ((n+1 : ℕ) : ℝ))
  have h' := Int.lt_floor_add_one (Real.sqrt 2 * (n : ℝ))
  have hz : (((point (n+1)).2 - (point n).2 : ℤ) : ℝ) < 3 := by
    push_cast
    change ((⌊Real.sqrt 2 * ((n+1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) -
      ((⌊Real.sqrt 2 * (n : ℝ)⌋ : ℤ) : ℝ) < 3
    push_cast at h ⊢
    linarith
  have hz' : (point (n+1)).2 - (point n).2 < 3 := by exact_mod_cast hz
  unfold rise
  omega

noncomputable def witnessWord : ℕ → List LampGroup
  | 0 => []
  | n+1 => witnessWord n ++ [toggle, east] ++ List.replicate (rise n) north

lemma witnessWord_mem (n : ℕ) : ∀ g ∈ witnessWord n, g ∈ generators := by
  induction n with
  | zero => simp [witnessWord]
  | succ n ih =>
    intro g hg
    simp only [witnessWord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hg
    rcases hg with (h|rfl|rfl)|⟨_,rfl⟩
    · exact ih g h
    all_goals exact (mem_generators _).2 (by tauto)

lemma witnessWord_len (n : ℕ) : n ≤ (witnessWord n).length ∧ (witnessWord n).length ≤ 4*n := by
  induction n with
  | zero => simp [witnessWord]
  | succ n ih =>
    simp only [witnessWord, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    have := rise_le n
    omega

lemma witnessWord_prod (n : ℕ) :
    let g := (witnessWord n).prod
    loc g = point n ∧ lamps g = ∑ i ∈ Finset.range n, Finsupp.single (point i) 1 := by
  induction n with
  | zero => simp [witnessWord, point]; rfl
  | succ n ih =>
    dsimp only at ih ⊢
    rw [witnessWord, List.prod_append, List.prod_append, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one, ← mul_assoc, List.prod_replicate]
    have hstep : east * north ^ rise n = shiftG (1, (rise n : ℤ)) := by
      rw [east, north, ← zpow_natCast, shiftG_zpow, shiftG_mul]
      congr 1
      ext <;> simp
    rw [mul_assoc ((witnessWord n).prod * toggle), hstep]
    refine ⟨?_, ?_⟩
    · simp only [loc_mul, ih.1, toggle, configG, shiftG, loc_pair, add_zero, ← point_succ]
    · simp only [lamps_mul, toggle, configG, shiftG, lamps_pair, map_zero, add_zero, ih.1, ih.2,
        Finset.sum_range_succ]
      congr 1
      ext z
      simp only [shift_apply, Finsupp.single_apply]
      have heq : (0 : Lattice) = z - point n ↔ point n = z :=
        ⟨fun h => (sub_eq_zero.1 h.symm).symm, fun h => by subst z; simp⟩
      simp only [heq]

lemma witnessWord_score (n : ℕ) : (n : ℝ) ≤ score (witnessWord n).prod := by
  classical
  let s := (Finset.range n).image point
  have hmem : s ⊆ ((lamps (witnessWord n).prod).support.filter fun z => |phi z - (0:ℝ)| ≤ 1) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    refine Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 ?_, by simpa using point_strip i⟩
    rw [(witnessWord_prod n).2, Finsupp.finsetSum_apply]
    have hpos : (1 : ℤ) ≤ ∑ j ∈ Finset.range n, Finsupp.single (point j) 1 (point i) := by
      simpa using (Finset.single_le_sum (f := fun j => Finsupp.single (point j) (1:ℤ) (point i))
        (fun j _ => by simp [Finsupp.single_apply]; split <;> norm_num) hi)
    omega
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    have he := congrArg Prod.fst h
    change (i : ℤ) = (j : ℤ) at he
    exact_mod_cast he
  have h := Finset.card_le_card hmem
  rw [hs] at h
  exact (show (n : ℝ) ≤ stripCount (lamps (witnessWord n).prod).support 0 by exact_mod_cast h).trans
    (stripCount_le_size _ _)

lemma not_uniform : ¬ UniformSublinear generators score := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 8) (by norm_num)
  let n := N+1
  have hlen := witnessWord_len n
  have hbad := hN (witnessWord n) (by omega) (witnessWord_mem n)
  have hgood := witnessWord_score n
  have hlen' : ((witnessWord n).length : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hlen.2
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  linarith

end Lamps

namespace Lamps

noncomputable def rightPosition (ω : ℕ → LampGroup) : ℕ → LampGroup
  | 0 => 1
  | n+1 => rightPosition ω n * ω n

lemma inv_position (ω : ℕ → LampGroup) (n : ℕ) :
    (position ω n)⁻¹ = rightPosition (fun i => (ω i)⁻¹) n := by
  induction n with
  | zero => simp [position, rightPosition]
  | succ n ih => rw [position, rightPosition, mul_inv_rev, ih]

lemma rightPosition_phi (ω : ℕ → LampGroup) (n : ℕ) :
    phi (loc (rightPosition ω n)) = ∑ i ∈ Finset.range n, phi (loc (ω i)) := by
  induction n with
  | zero => simp [rightPosition]
  | succ n ih => simp only [rightPosition, loc_mul, phi_add, ih, Finset.sum_range_succ]

lemma support_rightPosition (ω : ℕ → LampGroup) (A : Finset Lattice)
    (hA : ∀ i, (lamps (ω i)).support ⊆ A) (n : ℕ) (z : Lattice)
    (hz : z ∈ (lamps (rightPosition ω n)).support) :
    ∃ i < n, ∃ a ∈ A, z = loc (rightPosition ω i) + a := by
  induction n with
  | zero => simp [rightPosition] at hz
  | succ n ih =>
    rw [rightPosition, lamps_mul] at hz
    rcases Finset.mem_union.1 (Finsupp.support_add hz) with h|h
    · obtain ⟨i, hi, a, ha, he⟩ := ih h
      exact ⟨i, by omega, a, ha, he⟩
    · rw [support_shift] at h
      obtain ⟨a, ha, he⟩ := Finset.mem_image.1 h
      exact ⟨n, Nat.lt_succ_self n, a, hA n ha, he.symm⟩

lemma score_stationary (ω : ℕ → LampGroup) (A : Finset Lattice)
    (hA : ∀ i, (lamps (ω i)).support ⊆ A)
    (hzero : ∀ i, phi (loc (ω i)) = 0) (n : ℕ) : score (rightPosition ω n) ≤ A.card := by
  have hloc (i : ℕ) : loc (rightPosition ω i) = 0 := by
    apply phi_eq_zero
    simp only [rightPosition_phi, hzero, Finset.sum_const_zero]
  refine (size_le_card _).trans ?_
  apply Nat.cast_le.2 (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨i, _, a, ha, he⟩ := support_rightPosition ω A hA n z hz
  simpa only [he, hloc, zero_add] using ha

lemma stripCount_rightPosition (ω : ℕ → LampGroup) (A : Finset Lattice)
    (hA : ∀ i, (lamps (ω i)).support ⊆ A) (n : ℕ) (r : ℝ) :
    (stripCount (lamps (rightPosition ω n)).support r : ℝ) ≤
      ∑ a ∈ A, Scalar.visits 1 n (fun i => phi (loc (rightPosition ω i))) (r-phi a) := by
  classical
  let B (a : Lattice) : Finset ℕ := (Finset.range n).filter
    (fun i => |phi (loc (rightPosition ω i))-(r-phi a)| ≤ 1)
  let D (a : Lattice) := (B a).image (fun i => loc (rightPosition ω i)+a)
  have hsub : ((lamps (rightPosition ω n)).support.filter fun z => |phi z-r| ≤ 1) ⊆ A.biUnion D := by
    intro z hz
    obtain ⟨hs, hr⟩ := Finset.mem_filter.1 hz
    obtain ⟨i, hi, a, ha, he⟩ := support_rightPosition ω A hA n z hs
    refine Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩, he.symm⟩⟩
    have hh : phi (loc (rightPosition ω i)) - (r - phi a) = phi z - r := by
      rw [he, phi_add]
      ring
    rwa [hh]
  have hc (a : Lattice) : ((B a).card : ℝ) =
      Scalar.visits 1 n (fun i => phi (loc (rightPosition ω i))) (r-phi a) := by
    unfold B Scalar.visits Scalar.test
    rw [Finset.card_filter]
    push_cast
    rfl
  calc
    _ ≤ ((A.biUnion D).card : ℝ) := Nat.cast_le.2 (Finset.card_le_card hsub)
    _ ≤ ((∑ a ∈ A, (D a).card : ℕ) : ℝ) := Nat.cast_le.2 Finset.card_biUnion_le
    _ ≤ _ := by
      push_cast
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← hc]
      exact Nat.cast_le.2 Finset.card_image_le

lemma support_ae {G : Type} [MeasurableSpace G] [DiscreteMeasurableSpace G] (μ : PMF G) :
    ∀ᵐ g ∂μ.toMeasure, g ∈ μ.support := by
  classical
  rw [ae_iff, PMF.toMeasure_apply μ MeasurableSet.of_discrete]
  have he : {g | g ∉ μ.support}.indicator (⇑μ) = fun _ => 0 := by
    funext g
    by_cases h : g ∈ μ.support
    · simp [Set.indicator, h]
    · have hz : μ g = 0 := by simpa [PMF.mem_support_iff] using h
      simp [Set.indicator, hz]
  rw [he, tsum_zero]

lemma finite_zeroSpeed (μ : PMF LampGroup) (hμ : μ.support.Finite) : ZeroSpeed score μ := by
  classical
  letI : MeasurableSpace LampGroup := ⊤
  letI : DiscreteMeasurableSpace LampGroup := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let P := Measure.infinitePi (fun _ : ℕ => μ.toMeasure)
  change ∀ᵐ ω : (ℕ → LampGroup) ∂P, Tendsto (fun n : ℕ => score (position ω n) / (n : ℝ)) atTop (nhds 0)
  let A := hμ.toFinset.biUnion (fun g => (lamps g⁻¹).support)
  have hA (g : LampGroup) (hg : g ∈ μ.support) : (lamps g⁻¹).support ⊆ A := by
    intro z hz
    exact Finset.mem_biUnion.2 ⟨g, hμ.mem_toFinset.2 hg, hz⟩
  have heval (i : ℕ) : MeasurePreserving (fun ω : ℕ → LampGroup => ω i) P μ.toMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ.toMeasure) i
  have hae : ∀ᵐ ω : (ℕ → LampGroup) ∂P, ∀ i : ℕ, ω i ∈ μ.support :=
    ae_all_iff.2 fun i => (heval i).quasiMeasurePreserving.ae (support_ae μ)
  let step (g : LampGroup) := phi (loc g⁻¹)
  let X (i : ℕ) (ω : ℕ → LampGroup) := step (ω i)
  have hstep : Measurable step := Measurable.of_discrete
  have hX (i : ℕ) : Measurable (X i) := hstep.comp (heval i).measurable
  have hi : iIndepFun X P := iIndepFun_infinitePi (fun _ => hstep)
  have hd (i : ℕ) : IdentDistrib (X i) (X 0) P P := by
    refine ⟨(hX i).aemeasurable, (hX 0).aemeasurable, ?_⟩
    change P.map (step ∘ fun ω : ℕ → LampGroup => ω i) = P.map (step ∘ fun ω : ℕ → LampGroup => ω 0)
    rw [← Measure.map_map hstep (heval i).measurable, (heval i).map_eq,
      ← Measure.map_map hstep (heval 0).measurable, (heval 0).map_eq]
  have hP : ∀ᵐ ω : (ℕ → LampGroup) ∂P,
      Tendsto (fun n : ℕ => score (rightPosition (fun j => (ω j)⁻¹) n) / (n : ℝ)) atTop (nhds 0) := by
    by_cases h0 : ∀ᵐ ω ∂P, X 0 ω = 0
    · have hzero : ∀ᵐ ω ∂P, ∀ i, X i ω = 0 := by
        apply ae_all_iff.2
        intro i
        rw [ae_iff] at h0 ⊢
        change P (X i ⁻¹' {0}ᶜ) = 0
        exact ((hd i).measure_mem_eq (measurableSet_singleton (0:ℝ)).compl).trans h0
      filter_upwards [hae, hzero] with ω hω hz
      refine squeeze_zero (g := fun n : ℕ => (A.card : ℝ) / (n : ℝ)) (fun n => div_nonneg (size_nonneg _) (Nat.cast_nonneg n)) (fun n => ?_) ?_
      · exact div_le_div_of_nonneg_right (score_stationary _ A (fun i => hA (ω i) (hω i)) hz n) (Nat.cast_nonneg n)
      · simpa only [div_eq_mul_inv, one_div, one_mul, mul_zero] using
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (A.card : ℝ)
    · obtain ⟨C, hC⟩ := (hμ.image (fun g => |step g|)).bddAbove
      have hb : ∀ᵐ ω ∂P, ‖X 0 ω‖ ≤ C := by
        filter_upwards [hae] with ω hω
        exact hC ⟨ω 0, hω 0, rfl⟩
      have hLp : MemLp (X 0) 2 P := (memLp_top_of_bound (hX 0).aestronglyMeasurable C hb).mono_exponent le_top
      filter_upwards [hae, Scalar.occupation_small P X hX hi hd hLp h0 1] with ω hω hocc
      apply tendsto_order.2
      refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
        (div_nonneg (size_nonneg _) (Nat.cast_nonneg n)), ?_⟩
      intro ε hε
      let δ := ε / (2 * ((A.card : ℝ) + 1))
      have hδ : 0 < δ := by dsimp [δ]; positivity
      filter_upwards [hocc δ hδ, eventually_gt_atTop (0:ℕ)] with n hn hnpos
      have he (i : ℕ) : phi (loc (rightPosition (fun j => (ω j)⁻¹) i)) = Scalar.partialSum X i ω :=
        rightPosition_phi _ _
      have hle : score (rightPosition (fun j => (ω j)⁻¹) n) ≤ (A.card : ℝ) * (δ * n) := by
        refine ciSup_le fun r => ?_
        refine (stripCount_rightPosition _ A (fun i => hA (ω i) (hω i)) n r).trans ?_
        simp only [he]
        calc
          _ ≤ ∑ _a ∈ A, δ * (n : ℝ) := Finset.sum_le_sum fun a _ => hn (r-phi a)
          _ = _ := by simp
      have hε' : (A.card : ℝ) * δ < ε := by
        dsimp [δ]
        rw [← mul_div_assoc]
        apply (div_lt_iff₀ (by positivity)).2
        nlinarith [mul_nonneg (show 0 ≤ (A.card : ℝ) by positivity) hε.le]
      have hnr : 0 < (n : ℝ) := by exact_mod_cast hnpos
      apply (div_lt_iff₀ hnr).2
      exact hle.trans_lt (by nlinarith [mul_lt_mul_of_pos_right hε' hnr])
  filter_upwards [hP] with ω hω
  have he (n : ℕ) : score (position ω n) = score (rightPosition (fun j => (ω j)⁻¹) n) := by
    rw [← inv_position, score_inv]
  simpa only [he] using hω

lemma finite_laws_fail : ¬ Implication true := by
  intro h
  exact not_uniform (h LampGroup generators generates score score_sub (fun μ hμ => finite_zeroSpeed μ (hμ rfl)))

end Lamps

end OMA.Mo211438

theorem OMA.solution : type_of% @OMA.S_mo_211438.main := by
  exact ⟨OMA.Mo211438.AllLaws.all_laws, OMA.Mo211438.Lamps.finite_laws_fail⟩
