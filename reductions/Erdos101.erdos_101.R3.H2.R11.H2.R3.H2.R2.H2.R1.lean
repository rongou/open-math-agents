import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R2

/-! Separate disjoint anchor witnesses by a four-coloring. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- A random four-coloring retains at least a fixed fraction of the lines. -/
def H1 : Prop :=
  ∀ (T A Q : Finset ℝ²) (W : ℝ² → Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)),
    NonCollinearFor 5 (T : Set ℝ²) →
      (∀ p ∈ Q, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] ∧ W p = {a, b, c, d}) →
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        T.filter (fun p => p ∈ L) ⊆ Q) →
      (∀ L ∈ F, ∀ p ∈ T.filter (fun x => x ∈ L), ∀ q ∈ T.filter (fun x => x ∈ L),
        p ≠ q → Disjoint (W p) (W q)) →
      ∃ (col : ℝ² → Fin 4) (G : Finset (AffineSubspace ℝ ℝ²)), G ⊆ F ∧
      F.card ≤ 4 ^ 16 * G.card ∧ (∀ L ∈ G, ∃ f : Fin 4 → ℝ², Function.Injective f ∧
        ∀ i, f i ∈ T.filter (fun x => x ∈ L) ∧
        ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          f i ∈ line[ℝ, a, b] ∧ f i ∈ line[ℝ, c, d] ∧
          col a = i ∧ col b = i ∧ col c = i ∧ col d = i)

/-- Incidence bound for four separate anchor classes. -/
def H2 : Prop :=
  ∀ k C : ℕ, 0 < k → ∃ N : ℕ, ∀ (T A : Finset ℝ²)
    (col : ℝ² → Fin 4) (G : Finset (AffineSubspace ℝ ℝ²)),
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    A ⊆ T → A.card ^ 2 ≤ C * T.card →
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      Disjoint (T.filter (fun p => p ∈ L)) A) →
    (∀ L ∈ G, ∃ f : Fin 4 → ℝ², Function.Injective f ∧
        ∀ i, f i ∈ T.filter (fun x => x ∈ L) ∧
        ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          f i ∈ line[ℝ, a, b] ∧ f i ∈ line[ℝ, c, d] ∧
          col a = i ∧ col b = i ∧ col c = i ∧ col d = i) → k * G.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R2.H2 := by
  intro select sparse k C hk
  obtain ⟨N, bound⟩ := sparse (k * 4 ^ 16) C (by positivity)
  refine ⟨N, ?_⟩
  intro T A Q W F hn cap sub outside budget gen rich sep
  obtain ⟨col, G, incl, size, colored⟩ := select T A Q W F cap gen rich sep
  have small := bound T A col G hn cap sub budget (by
    intro L hL
    obtain ⟨lineMem, points⟩ := rich L (incl hL)
    exact ⟨lineMem, Finset.disjoint_left.mpr fun _ hp =>
      (Finset.mem_sdiff.mp (outside (points hp))).2⟩) colored
  calc
    k * F.card ≤ k * (4 ^ 16 * G.card) := Nat.mul_le_mul_left _ size
    _ = k * 4 ^ 16 * G.card := (Nat.mul_assoc _ _ _).symm
    _ < T.card ^ 2 := small

end OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R2_H2_R1
