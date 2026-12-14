import OMAReductions.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R1

/-! If the rational span meets the fundamental exponential period, exchange a
basis vector for that period. The replacement stays in the old joint field:
its logarithmic coordinate is a rational linear combination and its exponential is one. -/
namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R1_H2_R1
open IntermediateField


/-- One coordinate is the fixed period and has exponential exactly one. -/
def H1 : Prop := ∀ z : Fin 3 → ℂ, LinearIndependent ℚ z → (2 * Real.pi * Complex.I) ∈ Set.range z →
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- The rational span contains no fundamental period. -/
def H2 : Prop := ∀ z : Fin 3 → ℂ, LinearIndependent ℚ z → (2 * Real.pi * Complex.I) ∉ Submodule.span ℚ (Set.range z) →
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R1.H2 := by
  classical
  intro periodic aperiodic z hz
  let period : ℂ := 2 * Real.pi * Complex.I
  let joint := fun u : Fin 3 → ℂ => adjoin ℚ (Set.range u ∪ Set.range (Complex.exp ∘ u))
  by_cases h : period ∈ Submodule.span ℚ (Set.range z)
  · obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    have hn : period ≠ 0 := by unfold period; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! none
      have : c=0 := Finsupp.ext (fun i => by simpa using none i)
      simp [this] at hc
      exact hn hc.symm
    let w := Function.update z i period
    have hw : LinearIndependent ℚ w := hz.update i period
      ⟨1,one_mem _,c,mem_nonZeroDivisors_of_ne_zero hi,by simpa [Finsupp.linearCombination_apply] using hc.symm⟩
    have base (j) : z j ∈ joint z := subset_adjoin _ _ (Or.inl ⟨j,rfl⟩)
    have expbase (j) : Complex.exp (z j) ∈ joint z := subset_adjoin _ _ (Or.inr ⟨j,rfl⟩)
    have incl : Submodule.span ℚ (Set.range z) ≤ (joint z).toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact base j)
    have sub : joint w ≤ joint z := by
      apply adjoin_le_iff.mpr
      rintro x (⟨j,rfl⟩|⟨j,rfl⟩)
      · by_cases eq : j=i
        · simpa [w,eq] using incl h
        · simpa [w,eq] using base j
      · by_cases eq : j=i
        · simpa [w,eq,period,Function.comp_apply,Complex.exp_two_pi_mul_I] using (joint z).one_mem
        · simpa [w,eq,Function.comp_apply] using expbase j
    exact (periodic w hw ⟨i,by simp [w,period]⟩).trans (trdeg_le_of_injective (inclusion sub) (inclusion sub).injective)
  · exact aperiodic z hz h
end OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R1_H2_R1


