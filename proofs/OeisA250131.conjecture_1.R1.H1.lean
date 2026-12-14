import OMAReductions.R_OeisA250131_conjecture_1_R1

/-! Bound both sieve indices by finite types and check the tabulated range. -/
open OeisA250131

private theorem sieveTable : ∀ i : Fin 80, 1 ≤ i.val → b i ≠ 1 →
    (∀ j : Fin i.val, 1 ≤ j.val → b j ≠ 1 → ¬ b j ∣ b i) → (b i).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R1.H1 := by
  rintro n hn ⟨pos, nonunit, prev⟩
  exact sieveTable ⟨n, by omega⟩ pos nonunit fun j hj hb => prev j ⟨hj, j.isLt, hb⟩
