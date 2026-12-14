import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1.H1 := by
  rintro ⟨low,high⟩ xs ys _ ⟨slots,seq,len⟩ sorted
  cases ys with
  | nil => simp at len
  | cons z zs =>
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at seq
    by_cases small : z.1 < 1525
    · apply low xs (z::zs) (Or.inr (by simpa)) ⟨slots,seq,len⟩ sorted
    · exact high xs (z::zs) (Or.inl rfl) ⟨slots, ⟨by omega,seq.2⟩, len⟩ sorted
