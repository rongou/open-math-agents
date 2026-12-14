import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R3

/-! Point deletion reduces four-point line sparsity to a local degree estimate. -/
namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R3_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Erasing one point can destroy only the four-point lines through it. -/
def H1 : Prop :=
  ∀ (U : Finset ℝ²) (p : ℝ²), p ∈ U →
    (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((U.erase p : Finset ℝ²) : Set ℝ²)).ncard +
      {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}.ncard

/-- Every nonempty induced configuration has a point of small four-line degree
relative to the ambient number of points. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∃ k : ℕ, k ≤ 12 ∧ ∃ M : Finset (Finset ℝ²),
      B.card < 1248 * s * (C + 1) * M.card ∧
      (M : Set (Finset ℝ²)).PairwiseDisjoint id ∧
      ∀ A ∈ M, A ⊆ B ∧ A.card = k ∧
        ¬ AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ A} × Fin 2 => z.1.val.ofLp z.2) ∧
        ∀ A' : Finset ℝ², A' ⊂ A →
          AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ A'} × Fin 2 => z.1.val.ofLp z.2)) →
    ∀ U ⊆ T, U.Nonempty → ∃ p ∈ U,
      s * {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}.ncard < T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R3.H2 := by
  classical
  intro eraseBound low s C hs
  obtain ⟨N, hN⟩ := low s C hs
  refine ⟨max N 1, ?_⟩
  intro T B hlarge hcap hBT hsize hgen hpack
  have hlow := hN T B ((le_max_left _ _).trans hlarge) hcap hBT hsize hgen hpack
  let rec bound (U : Finset ℝ²) (hUT : U ⊆ T) (hne : U.Nonempty) :
      s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard < T.card * U.card := by
    obtain ⟨p, hp, hdeg⟩ := hlow U hUT hne
    have hdel := Nat.mul_le_mul_left s (eraseBound U p hp)
    rw [Nat.mul_add] at hdel
    have hcard := Finset.card_erase_add_one hp
    have hprev : s * (linesWithPointsFor 4 ((U.erase p : Finset ℝ²) : Set ℝ²)).ncard ≤
        T.card * (U.erase p).card := by
      rcases (U.erase p).eq_empty_or_nonempty with h | h
      · simp [h, linesWithPointsFor]
      · exact (bound _ ((erase_subset _ _).trans hUT) h).le
    rw [← hcard, Nat.mul_add, Nat.mul_one]
    omega
  termination_by U.card
  decreasing_by exact Finset.card_erase_lt_of_mem hp
  have hpos : 1 ≤ T.card := (le_max_right _ _).trans hlarge
  simpa [pow_two] using bound T (Subset.refl T) (Finset.card_pos.mp hpos)

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R3_H2_R1
