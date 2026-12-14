import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1

/-! Bound the repeated odd bases by iterating cutoffs. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators

-- Uniform bound on the number of repeated odd bases.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    R_odd.card ≤ K

-- Whenever a base exceeds a cutoff, some base lies in a bounded interval above it.
def H2 : Prop :=
  ∀ b : ℕ, ∃ u : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    (∃ q ∈ R_odd, b < q) → ∃ q ∈ R_odd, b < q ∧ q ≤ u

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro hcard hgap
  obtain ⟨K, hcard⟩ := hcard
  choose u hu using hgap
  let F (b : ℕ) := max b (u b)
  refine ⟨Finset.Iic (F^[K] 0), ?_⟩
  intro n hn S R c hs h3 h2 hd hv ha
  have step (k b : ℕ) (hk : (R.filter (b < ·)).card ≤ k) :
      ∀ q ∈ R, q ≤ F^[k] b := by
    induction k generalizing b with
    | zero =>
      intro q hq
      change q ≤ b
      by_contra! h
      have hm : 0 < (R.filter (b < ·)).card := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
      exact (Nat.not_lt_of_ge hk) hm
    | succ k ih =>
      by_cases hex : ∃ q ∈ R, b < q
      · obtain ⟨p, hp, hbp, hpu⟩ := hu b n hn hs h3 h2 hd hv ha hex
        have hbu : b ≤ F b := le_max_left _ _
        have hpf : p ≤ F b := hpu.trans (le_max_right _ _)
        have hsub : R.filter (F b < ·) ⊂ R.filter (b < ·) := by
          refine (Finset.ssubset_iff_of_subset ?_).mpr ?_
          · intro x hx
            obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hx, lt_of_le_of_lt hbu hlt⟩
          · exact ⟨p, Finset.mem_filter.mpr ⟨hp, hbp⟩, fun h => (not_lt_of_ge hpf) (Finset.mem_filter.mp h).2⟩
        have hlt := Finset.card_lt_card hsub
        exact ih (F b) (by omega)
      · intro q hq
        have hqb : q ≤ b := le_of_not_gt (fun h => hex ⟨q, hq, h⟩)
        exact hqb.trans (Function.id_le_iterate_of_id_le (fun x => le_max_left x (u x)) _ _)
  intro q hq
  exact Finset.mem_Iic.mpr (step K 0 ((Finset.card_filter_le _ _).trans
    (hcard n hn hs h3 h2 hd hv ha)) q hq)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1
