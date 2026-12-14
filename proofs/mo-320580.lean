import OMAStatements.S_mo_320580
import Mathlib

/-!
Uniform measure on Bool, filtration trivial before time 1 and full from time 1 on.
M jumps at time 1 from 0 to g = ±3 and stays there; its left limits L jump just after 1.
The only large jump has size 3 at time 1, so the large-variation process is the deterministic
step 3 * 1_{t ≥ 1}, which we take as the compensator A (predictable since
[1, ∞) × Ω = ⋂ (1 - 1/(n+1), ∞) × Ω). The final quantity is |±3| = 3 > 2.
-/

open MeasureTheory Filter in
open scoped NNReal ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_320580.main := by
  obtain ⟨g, hgt, hgf⟩ : ∃ g : Bool → ℝ, g true = 3 ∧ g false = -3 :=
    ⟨fun ω => if ω then 3 else -3, rfl, rfl⟩
  have hg : ∀ ω, |g ω| = 3 := by
    intro ω
    cases ω
    · rw [hgf]; norm_num
    · rw [hgt]; norm_num
  obtain ⟨μ, hμ, hint⟩ : ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ∫ ω, g ω ∂μ = 0 := by
    refine ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false), ⟨?_⟩, ?_⟩
    · rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, one_add_one_eq_two,
        smul_eq_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    · rw [integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_dirac, integral_dirac, hgt, hgf]
      norm_num
  obtain ⟨F, hF⟩ : ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool),
      ∀ t, F t = if 1 ≤ t then (inferInstance : MeasurableSpace Bool) else ⊥ := by
    refine ⟨⟨fun t => if 1 ≤ t then (inferInstance : MeasurableSpace Bool) else ⊥, ?_, ?_⟩,
      fun t => rfl⟩
    · intro i j hij
      show (if 1 ≤ i then (inferInstance : MeasurableSpace Bool) else ⊥) ≤
        (if 1 ≤ j then (inferInstance : MeasurableSpace Bool) else ⊥)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans hij) h2
      · exact bot_le
      · exact le_rfl
    · intro i
      show (if 1 ≤ i then (inferInstance : MeasurableSpace Bool) else ⊥) ≤ _
      split_ifs
      · exact le_rfl
      · exact bot_le
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0 → Bool → ℝ, ∀ t ω, M t ω = if 1 ≤ t then g ω else 0 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0 → Bool → ℝ, ∀ t ω, L t ω = if 1 < t then g ω else 0 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨A, hAp⟩ : ∃ A : ℝ≥0 → Bool → ℝ, ∀ t ω, A t ω = if 1 ≤ t then 3 else 0 :=
    ⟨fun t _ => if 1 ≤ t then 3 else 0, fun _ _ => rfl⟩
  have hD : ∀ s ω, |M s ω - L s ω| = if s = 1 then 3 else 0 := by
    intro s ω
    rw [hM, hL]
    rcases lt_trichotomy s 1 with h | h | h
    · rw [if_neg (not_le.mpr h), if_neg (not_lt.mpr h.le), if_neg h.ne, sub_self, abs_zero]
    · subst h
      rw [if_pos le_rfl, if_neg (lt_irrefl _), if_pos rfl, sub_zero, hg]
    · rw [if_pos h.le, if_pos h, if_neg h.ne', sub_self, abs_zero]
  have hV : ∀ t ω, OMA.S_mo_320580.largeVariation M L 1 t ω = A t ω := by
    intro t ω
    calc OMA.S_mo_320580.largeVariation M L 1 t ω
        = ∑' s : ℝ≥0, (if s = 1 then (if 1 ≤ t then (3 : ℝ) else 0) else 0) := by
          unfold OMA.S_mo_320580.largeVariation
          refine tsum_congr fun s => ?_
          rw [hD]
          by_cases hs : s = 1
          · subst hs
            by_cases ht : 1 ≤ t
            · rw [if_pos rfl, if_pos rfl, if_pos ht, if_pos ⟨ht, by norm_num⟩]
            · rw [if_pos rfl, if_pos rfl, if_neg ht, if_neg (fun h => ht h.1)]
          · rw [if_neg hs, if_neg hs, if_neg (fun h => absurd h.2 (by norm_num))]
      _ = A t ω := by rw [tsum_ite_eq, hAp]
  have hVA : OMA.S_mo_320580.largeVariation M L 1 - A = 0 := by
    funext t ω
    simp only [Pi.sub_apply, hV, sub_self, Pi.zero_apply]
  refine ⟨μ, hμ, F, M, L, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t => ?_, fun i j hij => ?_⟩
    · by_cases h : 1 ≤ t
      · rw [hF t, if_pos h]
        exact StronglyMeasurable.of_discrete
      · have : M t = fun _ => 0 := funext fun ω => by rw [hM, if_neg h]
        rw [this]
        exact stronglyMeasurable_const
    · by_cases hi : 1 ≤ i
      · have hj : 1 ≤ j := hi.trans hij
        have hMij : M j = M i := funext fun ω => by rw [hM, hM, if_pos hi, if_pos hj]
        have hce : μ[M i | F i] = M i := by
          rw [hF i, if_pos hi]
          exact condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete
            Integrable.of_finite
        rw [hMij]
        exact Filter.Eventually.of_forall fun ω => congrFun hce ω
      · have hMi : ∀ ω, M i ω = 0 := fun ω => by rw [hM, if_neg hi]
        have hint' : ∫ ω, M j ω ∂μ = 0 := by
          by_cases hj : 1 ≤ j
          · have : M j = g := funext fun ω => by rw [hM, if_pos hj]
            rw [this, hint]
          · have : M j = fun _ => 0 := funext fun ω => by rw [hM, if_neg hj]
            rw [this, integral_zero]
        rw [hF i, if_neg hi, condExp_bot']
        exact Filter.Eventually.of_forall fun ω => by rw [hint', smul_zero, hMi]
  · intro t ω
    apply tendsto_const_nhds.congr'
    by_cases ht : 1 ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hM, hM, if_pos ht, if_pos (ht.trans hs)]
    · rw [not_le] at ht
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs
      rw [hM, hM, if_neg (not_le.mpr ht), if_neg (not_le.mpr hs)]
  · intro t ω
    apply tendsto_const_nhds.congr'
    by_cases ht : 1 < t
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s hs
      rw [hL, hM, if_pos ht, if_pos (le_of_lt hs)]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hL, hM, if_neg ht, if_neg (fun h => ht (lt_of_le_of_lt h hs))]
  · have hset : MeasurableSet[F.predictable] (Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Bool)) := by
      have : Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Bool) =
          ⋂ n : ℕ, Set.Ioi (1 - 1 / ((n : ℝ≥0) + 1)) ×ˢ Set.univ := by
        ext ⟨t, ω⟩
        simp only [Set.mem_prod, Set.mem_Ici, Set.mem_univ, and_true, Set.mem_iInter,
          Set.mem_Ioi]
        constructor
        · intro h n
          exact lt_of_lt_of_le (tsub_lt_self one_pos (by positivity)) h
        · intro h
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hlt)
          have h1 := lt_add_of_tsub_lt_right (h n)
          rw [lt_tsub_iff_right, add_comm] at hn
          exact lt_asymm h1 hn
      rw [this]
      exact MeasurableSet.iInter fun n => measurableSet_predictable_Ioi_prod MeasurableSet.univ
    have hAeq : Function.uncurry A =
        (Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Bool)).indicator (fun _ => (3 : ℝ)) := by
      funext ⟨t, ω⟩
      rw [Function.uncurry_apply_pair, hAp]
      by_cases ht : 1 ≤ t
      · rw [if_pos ht, Set.indicator_of_mem (show (t, ω) ∈ Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Bool) from
        ⟨ht, Set.mem_univ ω⟩)]
      · rw [if_neg ht, Set.indicator_of_notMem (fun h => ht h.1)]
    show StronglyMeasurable[F.predictable] (Function.uncurry A)
    rw [hAeq]
    exact stronglyMeasurable_const.indicator hset
  · intro ω
    refine ⟨by rw [hAp]; norm_num, fun a b hab => ?_⟩
    show A a ω ≤ A b ω
    rw [hAp, hAp]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · norm_num
    · exact le_rfl
  · rw [hVA]
    exact martingale_zero ℝ F μ
  · refine Filter.Eventually.of_forall fun ω => ?_
    have e1 : M 1 ω = g ω := by rw [hM, if_pos le_rfl]
    have e2 : L 1 ω = 0 := by rw [hL, if_neg (lt_irrefl _)]
    rw [hV, hV, e1, e2]
    simp only [sub_self, sub_zero, hg]
    norm_num
