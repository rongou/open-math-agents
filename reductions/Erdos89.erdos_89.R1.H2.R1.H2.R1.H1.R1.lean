import OMAReductions.R_Erdos89_erdos_89_R1_H2_R1_H2_R1

namespace OMA.R_Erdos89_erdos_89_R1_H2_R1_H2_R1_H1_R1

open EuclideanGeometry

/-- A square-lattice comparison family with the classical distinct-distance upper
bound. Using grids of side `⌊√n⌋`, the size lies between `n / 4` and `n`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (ℤ × ℤ),
    S.card ≤ n ∧ n ≤ 4 * S.card ∧
    let q := fun z : ℤ × ℤ => (z.1 : ℝ)^2 + (z.2 : ℝ)^2
    ((S.offDiag.image fun pq => q (pq.1 - pq.2)).card : ℝ) ≤
      C * ((n : ℝ) / (Real.log n).sqrt)

/-- Only configurations that beat the comparison-family threshold require a
structural comparison. Its ambient coordinates remain real algebraic integers. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K : ℕ, 0 < K ∧ ∃ N₀ : ℕ,
    ∀ P : Finset {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)}, N₀ ≤ P.card →
      (distinctDistances P : ℝ) < C * ((P.card : ℝ) / (Real.log P.card).sqrt) →
      ∃ a b c : ℝ, 0 < a ∧ b^2 < 4*a*c ∧ ∃ S : Finset (ℤ × ℤ),
        S.card ≤ P.card ∧ P.card ≤ K * S.card ∧
        let q := fun z : ℤ × ℤ => a*z.1^2 + b*z.1*z.2 + c*z.2^2
        (S.offDiag.image fun xy => q (xy.1 - xy.2)).card ≤ distinctDistances P

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨C, hC, N, grids⟩ near
  obtain ⟨K, hK, M, hnear⟩ := near C hC
  refine ⟨max 4 K, by omega, max N M, fun P hP => ?_⟩
  by_cases h : (distinctDistances P : ℝ) < C * ((P.card : ℝ) / (Real.log P.card).sqrt)
  · obtain ⟨a, b, c, ha, habc, S, hS, hPS, hd⟩ := hnear P (by omega) h
    exact ⟨a,b,c,ha,habc,S,hS,hPS.trans (Nat.mul_le_mul_right _ (le_max_right _ _)),hd⟩
  · obtain ⟨S, hS, hPS, hd⟩ := grids P.card (by omega)
    refine ⟨1,0,1,by norm_num,by norm_num,S,hS,
      hPS.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),?_⟩
    simp only [one_mul, zero_mul, add_zero]
    exact_mod_cast hd.trans (le_of_not_gt h)

end OMA.R_Erdos89_erdos_89_R1_H2_R1_H2_R1_H1_R1
