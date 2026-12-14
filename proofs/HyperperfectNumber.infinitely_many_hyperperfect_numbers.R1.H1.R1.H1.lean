import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1

-- Step HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R1.H1: hypothesis H1 of reduction HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R1
-- Credit: @absane

/-!
Take `p = 2 * r + 3`. With `S = ∑ i < e, p ^ i`, the geometric sum identity
`S * (p - 1) + 1 = p ^ e` gives `p ^ (e + 1) = p * (p - 1) * S + p`, hence
`p ^ (e + 1) - (p - 1) = p * (p - 1) * S + 1`. The bound `B ≤ p ∨ B ≤ e` is `B ≤ max p e`.
-/

theorem OMA.solution :
    OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1.H1 := by
  intro h B
  rcases h B with h | ⟨r, e, he, hB, hp, hq⟩
  · exact Or.inl h
  · refine Or.inr ⟨2 * r + 3, e, by omega, he, le_max_iff.mpr hB, hp, ?_⟩
    have hg := geom_sum_mul_add (2 * r + 2) e
    simp only [show 2 * r + 2 + 1 = 2 * r + 3 by ring] at hg
    have hpow : (2 * r + 3) ^ (e + 1) =
        (2 * r + 3) * (2 * r + 2) * (∑ i ∈ Finset.range e, (2 * r + 3) ^ i) + (2 * r + 3) := by
      rw [pow_succ, ← hg]; ring
    rw [hpow]
    generalize (2 * r + 3) * (2 * r + 2) * (∑ i ∈ Finset.range e, (2 * r + 3) ^ i) = X at hq ⊢
    convert hq using 2
    omega
