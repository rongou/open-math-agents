import OMAStatements.S_mo_427333
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_427333.main := by
  intro H V I _ _ _ _ _ B α μ n h hd cart up down v dual wt hi bracket hv hn
  have root i : up i (down i v) = B μ (α i) • v := by simpa [hi, wt] using bracket i v
  have d := congrArg (B μ) (dual μ)
  simp [map_sum] at d
  have hc : ((∑ j, cart (h j) * cart (hd j)) + ∑ i, (up i * down i + down i * up i)) v = (B μ μ + ∑ i, B μ (α i)) • v := by
    simp [Module.End.mul_apply, wt, smul_smul, root, hi, ← Finset.sum_smul, add_smul, ← d, mul_comm]
  exact ⟨_, ⟨hc, by simp [map_sum]⟩, fun c h' => smul_left_injective ℂ hv (h'.1.symm.trans hc)⟩
