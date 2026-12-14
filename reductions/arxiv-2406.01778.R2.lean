import OMAStatements.S_arxiv_2406_01778

-- Reduction arxiv-2406.01778.R2 of On a conjecture of a Pólya functional for triangles and rectangles
-- Credit: @LordDavidVT
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2406_01778_R2

open OMA.S_arxiv_2406_01778

def H1 : Prop :=
  (∀ Ω : Set Plane, IsConvexDomain Ω →
    Real.pi ^ 2 / 24 < polyaFunctional Ω ∧ polyaFunctional Ω < Real.pi ^ 2 / 12) ∧
  (∀ ε : ℝ, 0 < ε → ∃ A B : Set Plane, IsConvexDomain A ∧ IsConvexDomain B ∧
    polyaFunctional A < Real.pi ^ 2 / 24 + ε ∧ Real.pi ^ 2 / 12 - ε < polyaFunctional B)

def H2 : Prop :=
  ∀ n : ℕ, n + 1 ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2406_01778.main := by
  intro h1 _
  exact h1

end OMA.R_arxiv_2406_01778_R2
