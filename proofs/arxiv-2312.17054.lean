-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2312_17054

namespace OMA.Work

private def parts : Fin 3 → List ℕ :=
  fun _ => List.replicate 17 1

private theorem parts_valid :
    ∀ i : Fin 3, (parts i).sum = 17 ∧
      (parts i).Pairwise (· ≥ ·) ∧
      ∀ r ∈ parts i, 0 < r ∧ r ≤ 4 := by
  decide +kernel

theorem counterexample : ¬ (type_of% @OMA.S_arxiv_2312_17054.main) := by
  intro h
  have hu := h 3 4 17 parts
    (by decide)
    (by exact ⟨1, rfl⟩)
    (by exact ⟨2, rfl⟩)
    (by decide)
    parts_valid
  rcases hu with ⟨t, hlo, hhi, _⟩
  change (0 : ℤ) ≤ t at hlo
  change t ≤ (-1 : ℤ) at hhi
  omega

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_17054.main) := by
  exact OMA.Work.counterexample
