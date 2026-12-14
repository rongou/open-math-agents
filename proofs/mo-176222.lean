import OMAStatements.S_mo_176222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_176222.main := by
  have h1 : ∀ n, OMA.S_mo_176222.rowCount n = 1 := by
    intro n
    unfold OMA.S_mo_176222.rowCount
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨id, strictMono_id⟩, fun f => Subtype.ext f.2.eq_id⟩
  refine ⟨h1, fun q hq => ?_⟩
  simp only [h1, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hq, one_div]
