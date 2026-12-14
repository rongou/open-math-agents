import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

-- Color disjoint witness sets independently. Each line prescribes at most 24 colors.
def H1 : Prop :=
  ∀ W B : Finset ℝ², Disjoint W B →
    NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      (∀ p ∈ W, f p ≠ g p) →
      (∀ p ∈ W, ∀ M ∈ ({f p, g p} : Finset (AffineSubspace ℝ ℝ²)),
        p ∈ M ∧ (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) ∧
        (W.filter (fun q => q ∈ M)).card ≤ 2) →
      ∃ c : ℝ² → Fin 4, ({L ∈ linesWithPointsFor 4 (W : Set ℝ²) |
        ∀ p ∈ W, p ∈ L → ∀ q ∈ W, q ∈ L → p ≠ q → ∀ b ∈ B,
          (b ∈ f p ∨ b ∈ g p) → b ∉ f q ∧ b ∉ g q}.ncard : ℝ) ≤
        (4 ^ 24 : ℝ) * ({L ∈ linesWithPointsFor 4 (W : Set ℝ²) |
        ∀ i : Fin 4, ∃ p ∈ W, p ∈ L ∧
          ∀ b ∈ B, (b ∈ f p ∨ b ∈ g p) → c b = i}.ncard : ℝ)

-- Transversal incidence bound for four monochromatic witness classes.
def H2 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ W B : Finset ℝ²,
    N ≤ W.card → Disjoint W B → NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * W.card →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      (∀ p ∈ W, f p ≠ g p) →
      (∀ p ∈ W, ∀ M ∈ ({f p, g p} : Finset (AffineSubspace ℝ ℝ²)),
        p ∈ M ∧ (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) ∧
        (W.filter (fun q => q ∈ M)).card ≤ 2) →
      ∀ c : ℝ² → Fin 4, ({L ∈ linesWithPointsFor 4 (W : Set ℝ²) |
        ∀ i : Fin 4, ∃ p ∈ W, p ∈ L ∧
          ∀ b ∈ B, (b ∈ f p ∨ b ∈ g p) → c b = i}.ncard : ℝ) < ε * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3.H2 := by
  intro extract bound K ε hε
  obtain ⟨N, hN⟩ := bound K (ε / (4 ^ 24)) (by positivity)
  refine ⟨N, ?_⟩
  intro W B hw hd hn hk f g hne hc
  obtain ⟨c, he⟩ := extract W B hd hn f g hne hc
  have hb := hN W B hw hd hn hk f g hne hc c
  exact he.trans_lt (calc
    _ < _ := mul_lt_mul_of_pos_left hb (by positivity : (0 : ℝ) < 4 ^ 24)
    _ = _ := by ring)

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3_H2_R1
