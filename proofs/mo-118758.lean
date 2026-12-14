import OMAStatements.S_mo_118758
import Mathlib

theorem w204_jensen {ι : Type*} (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∑ i ∈ s, Real.negMulLog (p i) ≤
      (∑ i ∈ s, p i) * Real.log s.card + Real.negMulLog (∑ i ∈ s, p i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hc : (0:ℝ) < s.card := by exact_mod_cast hne.card_pos
  have h := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => (1:ℝ) / s.card) (p := p)
    (fun i _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun i hi => Set.mem_Ici.mpr (hp i hi))
  simp only [smul_eq_mul] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  rw [show (1 / (s.card:ℝ)) * ∑ i ∈ s, p i = (∑ i ∈ s, p i) * (1 / (s.card:ℝ)) by ring,
    Real.negMulLog_mul] at h
  have e : Real.negMulLog (1 / (s.card:ℝ)) = (1 / (s.card:ℝ)) * Real.log s.card := by
    simp [Real.negMulLog, Real.log_inv]
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hc.le
  have e2 : (s.card:ℝ) * (1 / (s.card:ℝ)) = 1 := by field_simp
  have e3 : (s.card:ℝ) * (1 / (s.card:ℝ) * ∑ i ∈ s, Real.negMulLog (p i)) = ∑ i ∈ s, Real.negMulLog (p i) := by
    rw [← mul_assoc, e2, one_mul]
  have e4 : (s.card:ℝ) * (1 / (s.card:ℝ) * Real.negMulLog (∑ i ∈ s, p i) +
      (∑ i ∈ s, p i) * (1 / (s.card:ℝ) * Real.log s.card)) =
      Real.negMulLog (∑ i ∈ s, p i) + (∑ i ∈ s, p i) * Real.log s.card := by
    rw [mul_add, ← mul_assoc, e2, one_mul]
    congr 1
    rw [show (s.card:ℝ) * ((∑ i ∈ s, p i) * (1 / (s.card:ℝ) * Real.log s.card)) =
      (∑ i ∈ s, p i) * Real.log s.card * ((s.card:ℝ) * (1 / (s.card:ℝ))) by ring, e2, mul_one]
  rw [e3, e4] at h2
  linarith

theorem w204_subadd (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Real.negMulLog (q + r) ≤ Real.negMulLog q + Real.negMulLog r := by
  have h1 : q * Real.log q ≤ q * Real.log (q + r) := by
    rcases hq.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hq
  have h2 : r * Real.log r ≤ r * Real.log (q + r) := by
    rcases hr.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hr
  simp only [Real.negMulLog]
  have e : -(q + r) * Real.log (q + r) = -(q * Real.log (q + r)) - r * Real.log (q + r) := by ring
  rw [e]
  have e1 : -q * Real.log q = -(q * Real.log q) := by ring
  have e2 : -r * Real.log r = -(r * Real.log r) := by ring
  rw [e1, e2]
  linarith

theorem w204_nml_le_one (x : ℝ) (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 := by
  linarith [Real.negMulLog_le_one_sub_self hx]

theorem w204_logmono {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with h0 | ha
  · rw [h0]; simp [Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

open MeasureTheory in
theorem w204_bound {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (n k : ℕ) (φ : X → Fin n → Fin k) (hφ : Measurable φ) (A : Set X) (hA : MeasurableSet A)
    (S : Finset (Fin n → Fin k)) (hS : ∀ x ∈ A, φ x ∈ S) (K : ℕ) (hK : S.card ≤ K) :
    ∑ w, Real.negMulLog (ν (φ ⁻¹' {w})).toReal ≤
      Real.log K + 2 + (ν Aᶜ).toReal * (n * Real.log k) := by
  set q : (Fin n → Fin k) → ℝ := fun w => (ν (φ ⁻¹' {w} ∩ A)).toReal with hq
  set r : (Fin n → Fin k) → ℝ := fun w => (ν (φ ⁻¹' {w} ∩ Aᶜ)).toReal with hr
  have hpqr : ∀ w, (ν (φ ⁻¹' {w})).toReal = q w + r w := by
    intro w
    rw [hq, hr]
    dsimp only
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← Set.sdiff_eq,
      measure_inter_add_sdiff _ hA]
  have hsum : ∀ B, MeasurableSet B → ∑ w, (ν (φ ⁻¹' {w} ∩ B)).toReal = (ν B).toReal := by
    intro B hB
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    congr 1
    have := sum_measure_preimage_singleton (μ := ν.restrict B) (Finset.univ : Finset (Fin n → Fin k))
      (f := φ) (fun y _ => hφ (measurableSet_singleton y))
    simp only [Measure.restrict_apply (hφ (measurableSet_singleton _)), Finset.coe_univ,
      Set.preimage_univ, Measure.restrict_apply_univ] at this
    exact this
  have step1 : ∑ w, Real.negMulLog (ν (φ ⁻¹' {w})).toReal ≤
      ∑ w, Real.negMulLog (q w) + ∑ w, Real.negMulLog (r w) := by
    rw [← Finset.sum_add_distrib]
    gcongr with w
    rw [hpqr]
    exact w204_subadd _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have step2 : ∑ w, Real.negMulLog (q w) ≤ Real.log K + 1 := by
    have e : ∑ w, Real.negMulLog (q w) = ∑ w ∈ S, Real.negMulLog (q w) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      have : φ ⁻¹' {w} ∩ A = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hxA
        exact hw (hx ▸ hS x hxA)
      simp [q, this]
    rw [e]
    refine (w204_jensen S q (fun _ _ => ENNReal.toReal_nonneg)).trans ?_
    have hQ1 : ∑ w ∈ S, q w ≤ 1 := by
      calc ∑ w ∈ S, q w ≤ ∑ w, q w :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => ENNReal.toReal_nonneg)
        _ = (ν A).toReal := hsum A hA
        _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hQ0 : 0 ≤ ∑ w ∈ S, q w := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    have hL : Real.log S.card ≤ Real.log K := w204_logmono hK
    have hL0 : 0 ≤ Real.log S.card := Real.log_natCast_nonneg _
    have := w204_nml_le_one _ hQ0
    nlinarith
  have step3 : ∑ w, Real.negMulLog (r w) ≤ 1 + (ν Aᶜ).toReal * (n * Real.log k) := by
    refine (w204_jensen Finset.univ r (fun _ _ => ENNReal.toReal_nonneg)).trans ?_
    rw [hsum Aᶜ hA.compl]
    have hc : Real.log ((Finset.univ : Finset (Fin n → Fin k)).card : ℝ) = n * Real.log k := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [Real.log_pow]
    rw [hc]
    have := w204_nml_le_one _ (ENNReal.toReal_nonneg (a := ν Aᶜ))
    linarith
  linarith

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_118758.main := by
  intro X _ ν _ T hT k a ha hc _hi
  have hTm : Measurable T := hT.measurable
  have hae : Measurable a := measurable_to_countable' (fun c => ha c)
  have hitm : Measurable (fun x : X => fun j : ℕ => a (T^[j + 1] x)) :=
    measurable_pi_lambda _ (fun j => hae.comp (hTm.iterate (j + 1)))
  have hne : (Set.range (fun x : X => fun j : ℕ => a (T^[j + 1] x))).Nonempty := by
    have : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := ν)
      simp [Set.univ_eq_empty_iff.mpr h] at this
    exact Set.range_nonempty _
  obtain ⟨f, hf⟩ := hc.exists_eq_range hne
  let A : ℕ → Set X := fun m =>
    ⋃ i ∈ Finset.range m, (fun x : X => fun j : ℕ => a (T^[j + 1] x)) ⁻¹' {f i}
  have hAm : ∀ m, MeasurableSet (A m) := fun m =>
    Finset.measurableSet_biUnion _ (fun i _ => hitm (measurableSet_singleton _))
  have hAmono : Monotone A := by
    intro m m' hmm x hx
    simp only [A, Set.mem_iUnion, Finset.mem_range] at hx ⊢
    obtain ⟨i, hi, hx⟩ := hx
    exact ⟨i, by omega, hx⟩
  have hAU : ⋃ m, A m = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have : (fun j : ℕ => a (T^[j + 1] x)) ∈ Set.range f := hf ▸ Set.mem_range_self x
    obtain ⟨i, hi⟩ := this
    refine ⟨i + 1, ?_⟩
    simp only [A, Set.mem_iUnion, Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨i, by omega, hi.symm⟩
  have hlim : Tendsto (fun m => (ν (A m)ᶜ).toReal) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := ν) hAmono
    rw [hAU, measure_univ] at h1
    have h2 : Tendsto (fun m => (ν (A m)).toReal) atTop (𝓝 1) := by
      have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
      simpa [Function.comp_def] using this
    have h3 : ∀ m, (ν (A m)ᶜ).toReal = 1 - (ν (A m)).toReal := by
      intro m
      rw [prob_compl_eq_one_sub (hAm m), ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
      simp
    simp_rw [h3]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h2
  have hφm : ∀ n, Measurable (fun x : X => fun i : Fin n => a (T^[i.val] x)) := fun n =>
    measurable_pi_lambda _ (fun i => hae.comp (hTm.iterate _))
  have hcell : ∀ n (w : Fin n → Fin k), {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i} =
      (fun x : X => fun i : Fin n => a (T^[i.val] x)) ⁻¹' {w} := by
    intro n w
    ext x
    simp [funext_iff, eq_comm]
  have hbound : ∀ m n : ℕ, (∑ w : Fin n → Fin k,
      Real.negMulLog (ν {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i}).toReal) ≤
      Real.log ((k * m : ℕ) : ℝ) + 2 + (ν (A m)ᶜ).toReal * (n * Real.log k) := by
    intro m n
    simp_rw [hcell]
    let g : Fin k × ℕ → (Fin n → Fin k) := fun p => fun i : Fin n =>
      if i.val = 0 then p.1 else f p.2 (i.val - 1)
    apply w204_bound ν n k _ (hφm n) (A m) (hAm m)
      ((Finset.univ ×ˢ Finset.range m).image g)
    · intro x hx
      simp only [A, Set.mem_iUnion, Finset.mem_range, Set.mem_preimage,
        Set.mem_singleton_iff] at hx
      obtain ⟨i, hi, hx⟩ := hx
      refine Finset.mem_image.mpr ⟨(a x, i), by simp [hi], ?_⟩
      funext i'
      simp only [g]
      split_ifs with h0
      · rw [h0]; rfl
      · rw [← hx]
        simp only
        congr 2
        omega
    · refine (Finset.card_image_le).trans ?_
      simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlk : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  set δ := ε / (2 * (Real.log k + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  set C := Real.log ((k * m : ℕ) : ℝ) + 2 with hC
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb := hbound m n
  have hH0 : 0 ≤ ∑ w : Fin n → Fin k,
      Real.negMulLog (ν {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i}).toReal :=
    Finset.sum_nonneg (fun w _ => Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hH0 hnpos.le), div_lt_iff₀ hnpos]
  have h1 : δ * Real.log k ≤ ε / 2 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hnN : (N:ℝ) + 1 ≤ n := by exact_mod_cast hn
  have h2 : 2 * C < ε * n := by
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  have h3 : (ν (A m)ᶜ).toReal * (n * Real.log k) ≤ δ * (n * Real.log k) :=
    mul_le_mul_of_nonneg_right hm.le (by positivity)
  nlinarith
