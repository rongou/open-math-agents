import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4_H2_R2

/-! Bound projected triangles via their common-base second moment. -/
namespace OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical Finset

-- Apply Cauchy-Schwarz to the multiplicities over the last two coordinates.
def H1 : Prop :=
  ∀ (U B D : Finset ℝ²) (T : Finset (ℝ² × (ℝ² × ℝ²))),
    B ⊆ U → D ⊆ U → (∀ t ∈ T, t.2 ∈ B ×ˢ D) →
    (T.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 *
      (((T ×ˢ T).filter (fun z => z.1.2 = z.2.2)).card : ℝ)

-- Sparsity of ordered pairs of supported triangles with a common base.
def H2 : Prop :=
  ∀ η ρ ε : ℝ, 0 < η → η ≤ 1 / 3 → 0 < ρ → 0 < ε → ∃ N : ℕ,
    ∀ (U A B D E : Finset ℝ²) (Q : Finset (Finset ℝ²)),
      let W := A ∪ B ∪ D ∪ E
      N ≤ W.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      Disjoint A B → Disjoint A D → Disjoint A E →
      Disjoint B D → Disjoint B E → Disjoint D E →
      ∀ (m : Fin 4 → ℝ) (C : Fin 4 → Finset ℝ), Function.Injective m →
        (∀ k, η * (U.card : ℝ) ≤ (C k).card ∧
          ∀ c ∈ C k, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + c)).card) →
        (∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
          (F ∩ A).card = 1 ∧ (F ∩ B).card = 1 ∧ (F ∩ D).card = 1 ∧ (F ∩ E).card = 1 ∧
          ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L)) →
        (∀ p ∈ W, ρ * (U.card : ℝ) ≤ (Q.filter (fun F => p ∈ F)).card) →
        let T := (A ×ˢ (B ×ˢ D)).filter (fun t =>
          (∃ F ∈ Q, t.1 ∈ F ∧ t.2.1 ∈ F) ∧
          (∃ F ∈ Q, t.2.1 ∈ F ∧ t.2.2 ∈ F) ∧
          (∃ F ∈ Q, t.2.2 ∈ F ∧ t.1 ∈ F))
        (((T ×ˢ T).filter (fun z => z.1.2 = z.2.2)).card : ℝ) < ε * (U.card : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R2.H2 := by
  intro moment sparse η ρ δ hη hηmax hρ hδ
  obtain ⟨N, bound⟩ := sparse η ρ (δ ^ 2) hη hηmax hρ (sq_pos_of_pos hδ)
  refine ⟨max N 1, ?_⟩
  intro U A B D E Q W hN sub h5 ab ad ae bd be de m C hm hc blocks deg
  have upper := bound U A B D E Q (le_trans (le_max_left ..) hN) sub h5 ab ad ae bd be de m C hm hc blocks deg
  dsimp only at upper
  let T := (A ×ˢ (B ×ˢ D)).filter (fun t =>
          (∃ F ∈ Q, t.1 ∈ F ∧ t.2.1 ∈ F) ∧
          (∃ F ∈ Q, t.2.1 ∈ F ∧ t.2.2 ∈ F) ∧
          (∃ F ∈ Q, t.2.2 ∈ F ∧ t.1 ∈ F))
  change (T.card : ℝ) < _
  have hb : B ⊆ U := fun x hx => sub (by simp [W, hx])
  have hd : D ⊆ U := fun x hx => sub (by simp [W, hx])
  have lower := moment U B D T hb hd (fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2)
  have hw : 1 ≤ W.card := le_trans (le_max_right ..) hN
  have hu : 0 < U.card := lt_of_lt_of_le (by omega : 0 < W.card) (Finset.card_le_card sub)
  have hp : 0 < (U.card : ℝ) ^ 2 := by positivity
  have hh := lt_of_le_of_lt lower (mul_lt_mul_of_pos_left upper hp)
  by_contra! bad
  have hs := mul_self_le_mul_self (by positivity : 0 ≤ δ * (U.card : ℝ) ^ 3) bad
  nlinarith only [hh, hs]

end OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R2_H2_R1
