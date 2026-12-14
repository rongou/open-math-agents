import OMAStatements.S_mo_196447
import Mathlib

namespace OMA.P196447

open scoped ContDiff

/-- The global translation by c as a bisection. -/
def tr (c : ℝ) : OMA.S_mo_196447.Bisection :=
  ⟨(Equiv.addRight c).toPartialEquiv, by
    refine ⟨by simp, by simp, ?_, ?_⟩ <;> exact (contDiff_id.add contDiff_const).contDiffOn⟩

end OMA.P196447

theorem OMA.solution : type_of% @OMA.S_mo_196447.main := by
  have : {p : ℝ × ℝ | ∃ g d : OMA.S_mo_196447.Bisection,
      Relation.TransGen OMA.S_mo_196447.Meets g d ∧
      p ∈ (fun x : ℝ => (x, g.1 x)) '' (d.1.source ∩ g.1.source)} = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨x, y⟩
    refine ⟨OMA.P196447.tr (y - x), OMA.P196447.tr (y - x), ?_, ?_⟩
    · exact Relation.TransGen.single ⟨0, by simp [OMA.P196447.tr], rfl⟩
    · refine ⟨x, by simp [OMA.P196447.tr], ?_⟩
      simp [OMA.P196447.tr]
  rw [this]
  exact isOpen_univ

