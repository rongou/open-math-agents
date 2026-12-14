import OMAStatements.S_arxiv_2311_04110

open OMA.S_arxiv_2311_04110

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04110.main := by
  intro ζ hζ
  dsimp
  have hz : ζ ≠ 0 := hζ.ne_zero (by decide)
  have hn : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (by decide))
  have hm :
      (ζ - 1) * (ζ ^ 3 * ((ζ + ζ⁻¹) ^ 3 + (ζ + ζ⁻¹) ^ 2 - 2 * (ζ + ζ⁻¹) - 1)) = 0 := by
    calc
      _ = ζ ^ 7 - 1 := by field_simp [hz] <;> ring
      _ = 0 := by rw [hζ.pow_eq_one, sub_self]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hn)).resolve_left (pow_ne_zero _ hz)
