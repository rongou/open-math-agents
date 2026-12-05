import OMAStatements.S_mo_139639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac l u
  have hd : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hl : l * (a - c) = b₄ - b₁ := div_mul_cancel₀ _ hd
  have hu : u * (a - c) = b₃ - b₂ := div_mul_cancel₀ _ hd
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4⟩
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · rw [Int.add_one_le_iff, Int.floor_lt, min_lt_iff]
        rcases lt_or_gt_of_ne hd with hneg | hpos
        · right
          nlinarith
        · left
          nlinarith
      · rw [Int.le_sub_one_iff, Int.lt_ceil, lt_max_iff]
        rcases lt_or_gt_of_ne hd with hneg | hpos
        · left
          nlinarith
        · right
          nlinarith
    · have hy : ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 ≤ y := by
        rw [Int.add_one_le_iff, Int.floor_lt, max_lt_iff]
        exact ⟨h2, h4⟩
      have hy' : ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) ≤ y := by
        exact_mod_cast hy
      exact lt_of_le_of_lt hy' (lt_min h1 h3)
  · rintro ⟨x, _, hx⟩
    have hm := Int.lt_floor_add_one (max (a * x + b₂) (c * x + b₄))
    have hx' := lt_min_iff.1 hx
    have h2 := max_lt_iff.1 hm
    refine ⟨x, ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1, ?_, ?_, ?_, ?_⟩
    · exact hx'.1
    · push_cast
      exact h2.1
    · exact hx'.2
    · push_cast
      exact h2.2
