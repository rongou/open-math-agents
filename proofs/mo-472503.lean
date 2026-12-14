import OMAStatements.S_mo_472503
open OMA.S_mo_472503

theorem OMA.solution : type_of% @OMA.S_mo_472503.main := by
  intro ι _ _
  obtain ⟨a⟩ := ‹Nonempty ι›
  classical
  obtain ⟨c, hc, hs⟩ : ∃ c : ℝ, 0 < c ∧ ∑ _i : ι, c = 1 := ⟨(Fintype.card ι : ℝ)⁻¹, by positivity, by simp⟩
  refine ⟨fun _ => c, ⟨fun _ => hc.le, hs⟩, fun _ => hc, fun p hp => ?_, Pi.single a 1, ⟨?_, ?_⟩, ?_, fun f hf hfe => ?_⟩
  · have e i : p i * Real.log (p i / c) = p i * Real.log (p i) - p i * Real.log c := by
      rcases eq_or_ne (p i) 0 with h | h <;> simp [h, Real.log_div, hc.ne', mul_sub]
    have k i : p i - c ≤ p i * Real.log (p i / c) := by
      have := mul_nonneg hc.le (InformationTheory.klFun_nonneg (div_nonneg (hp.1 i) hc.le))
      simp only [InformationTheory.klFun_apply, mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ hc.ne', mul_one] at this
      linarith
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => k i
    simp only [D, H, e, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, hs] at this ⊢
    constructor <;> linarith
  · ext i; by_cases h : i = a <;> simp [h]
  · simp [← Pi.single_mul]
  · simp
  · have h1 i : f i = (Pi.single a (f a) : ι → ℂ) i := by rw [← congrFun hfe i]; by_cases h : i = a <;> simp [h]
    rcases eq_or_ne (f a) 0 with h | h
    · exact .inl (funext fun i => by rw [h1, h]; simp)
    · exact .inr (funext fun i => by rw [h1, (mul_eq_left₀ h).1 (congrFun hf.2 a)])
