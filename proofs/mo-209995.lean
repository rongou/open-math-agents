import OMAStatements.S_mo_209995

open MeasureTheory Finset OMA.S_mo_209995
open scoped ENNReal BigOperators

lemma OMA.card_bound_measure {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ I, MeasurableSet (E i))
    (S : Set Ω) (m : ℕ) (c : ℝ≥0∞)
    (hd : ∀ x ∈ S, ∃ J : Finset ι, J ⊆ I ∧ m ≤ J.card ∧ ∀ i ∈ J, x ∈ E i)
    (hc : ∀ i ∈ I, μ (E i) ≤ c) :
    (m : ℝ≥0∞) * μ S ≤ (I.card : ℝ≥0∞) * c := by
  let f (i : ι) := (E i).indicator (1 : Ω → ℝ≥0∞)
  have hf : ∀ i ∈ I, Measurable (f i) :=
    fun i hi => measurable_const.indicator (hE i hi)
  have hsub : S ⊆ {x | (m : ℝ≥0∞) ≤ ∑ i ∈ I, f i x} := by
    intro x hx
    obtain ⟨J, hJI, hm, hJ⟩ := hd x hx
    change (m : ℝ≥0∞) ≤ ∑ i ∈ I, f i x
    calc
      (m : ℝ≥0∞) ≤ (J.card : ℝ≥0∞) := by exact_mod_cast hm
      _ = ∑ i ∈ J, f i x := by
        rw [show (∑ i ∈ J, f i x) = ∑ _ ∈ J, (1 : ℝ≥0∞) from
          sum_congr rfl (fun i hi => Set.indicator_of_mem (hJ i hi) _)]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hJI (fun _ _ _ => zero_le)
  calc
    (m : ℝ≥0∞) * μ S ≤ (m : ℝ≥0∞) * μ {x | (m : ℝ≥0∞) ≤ ∑ i ∈ I, f i x} := by
      gcongr <;> first | exact measure_mono hsub | exact hsub
    _ ≤ ∫⁻ x, ∑ i ∈ I, f i x ∂μ := mul_meas_ge_le_lintegral (I.measurable_fun_sum hf) _
    _ = ∑ i ∈ I, μ (E i) := by
      rw [lintegral_finsetSum I hf]
      exact sum_congr rfl (fun i hi => lintegral_indicator_one (hE i hi))
    _ ≤ ∑ _ ∈ I, c := sum_le_sum hc
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_209995.main := by
  classical
  intro Ω inst μ prob n k A hA α ha hb
  dsimp only
  have hh (x : Ω) (i : Fin n) : i ∈ hits A x ↔ x ∈ A i := by simp [hits]
  constructor
  · simpa using OMA.card_bound_measure μ (univ : Finset (Fin n)) A (fun i _ => hA i)
      {x | k ≤ (hits A x).card} k α
      (fun x hx => ⟨hits A x, subset_univ _, hx, fun i hi => (hh x i).mp hi⟩)
      (fun i _ => ha i)
  · intro _
    let I := (univ : Finset (Fin n)).offDiag
    have hI : I.card = n * (n - 1) := by
      simp [I, offDiag_card, Nat.mul_sub_one]
    rw [← hI]
    apply OMA.card_bound_measure μ I (fun i => A i.1 ∩ A i.2)
      (fun i _ => (hA i.1).inter (hA i.2))
    · intro x hx
      refine ⟨(hits A x).offDiag, ?_, ?_, ?_⟩
      · intro i hi
        simp only [I, mem_offDiag, mem_univ, true_and]
        exact (mem_offDiag.mp hi).2.2
      · rw [offDiag_card, ← Nat.mul_sub_one]
        exact Nat.mul_le_mul hx (Nat.sub_le_sub_right hx 1)
      · intro i hi
        obtain ⟨h₁, h₂, _⟩ := mem_offDiag.mp hi
        exact ⟨(hh x _).mp h₁, (hh x _).mp h₂⟩
    · intro i hi
      exact hb i.1 i.2 (mem_offDiag.mp hi).2.2
