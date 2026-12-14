import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1.H2 := by
  classical
  intro S b hb
  let P := fun n : ℕ => S ∩ Finset.Icc 1 n
  have ident (m : ℕ) :
      (∑ x ∈ P m, (x : ℝ)⁻¹) = ((P m).card : ℝ) / (m + 1) +
        ∑ n ∈ Finset.range m, ((P (n+1)).card : ℝ) / ((n+1 : ℝ) * (n+2)) := by
    induction m with
    | zero => simp [P]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      push_cast
      by_cases hm : m+1 ∈ S
      · have he : P (m+1) = insert (m+1) (P m) := by
          ext x
          simp only [P, Finset.mem_insert, Finset.mem_inter, Finset.mem_Icc]
          grind
        have hn : m+1 ∉ P m := by simp [P]
        rw [he, Finset.sum_insert hn, Finset.card_insert_of_notMem hn, ih]
        push_cast
        field_simp
        <;> ring
      · have he : P (m+1) = P m := by
          ext x
          simp only [P, Finset.mem_inter, Finset.mem_Icc]
          grind
        rw [he, ih]
        field_simp
        <;> ring
  let N := S.sup id
  refine ⟨N, ?_⟩
  have he : (∑ x ∈ S, (x : ℝ)⁻¹) = ∑ x ∈ P N, (x : ℝ)⁻¹ := by
    symm
    apply Finset.sum_subset (show P N ⊆ S from Finset.inter_subset_left)
    intro x hx hxp
    have hle : x ≤ N := Finset.le_sup (f := id) hx
    have hz : x = 0 := by
      by_contra h
      exact hxp (Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, hle⟩⟩)
    simp [hz]
  rw [he, ident]
  apply add_le_add
  · apply (div_le_iff₀ (by positivity)).2
    have hc := Finset.card_le_card (show P N ⊆ Finset.Icc 1 N from Finset.inter_subset_right)
    simp at hc
    rw [one_mul]
    exact_mod_cast (by omega : (P N).card ≤ N + 1)
  · apply Finset.sum_le_sum
    intro n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast hb (n+1)) (by positivity)
