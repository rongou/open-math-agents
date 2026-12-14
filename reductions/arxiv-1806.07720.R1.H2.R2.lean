import OMAReductions.R_arxiv_1806_07720_R1

/-! The off-diagonal quadrangle–triangle case has the same bound as the
diagonal quadrangle case. In a blue loose cycle without a blue loose triangle,
completing each pair of consecutive edges forces a red edge. Rotating the
unused private vertices yields a red cycle of the same length. This isolates
the published diagonal input, the transfer, and the other off-diagonal cases. -/
namespace OMA.R_arxiv_1806_07720_R1_H2_R2

open OMA.S_arxiv_1806_07720

/-- The diagonal quadrangle upper bound of Gyárfás and Raeisi, Theorem 9. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → RamseyProp k 4 4 ((k-1)*4+1)

/-- The one-vertex lower obstruction and the diagonal-to-triangle transfer. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → RamseyProp k 4 4 ((k-1)*4+1) →
    IsLeast {N | RamseyProp k 4 3 N} ((k-1)*4+1)

/-- The remaining off-diagonal cases. -/
def H3 : Prop := ∀ k n m : ℕ, 3 ≤ k → 3 ≤ m → m < n →
    (n ≠ 4 ∨ m ≠ 3) → IsLeast {N | RamseyProp k n m N} ((k-1)*n+(m-1)/2)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1806_07720_R1.H2 := by
  intro diagonal transfer remaining k n m hk hm hmn
  by_cases h : n = 4 ∧ m = 3
  · rcases h with ⟨rfl, rfl⟩
    exact transfer k hk (diagonal k hk)
  · exact remaining k n m hk hm hmn (not_and_or.mp h)

end OMA.R_arxiv_1806_07720_R1_H2_R2
