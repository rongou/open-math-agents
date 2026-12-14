import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/- In the shadow graph each four-point line supplies edge-disjoint triangles.
A linear minimum positive pencil size forces quadratically many such lines.
Triangle removal then supplies cubically many triangles, of which only
quadratically many can lie on a single supporting line. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ b M : ℕ, ∀ (T : Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²)), M ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) → F.Nonempty →
    (∀ p ∈ T, 0 < (F.filter (fun L => p ∈ L)).card →
      T.card ≤ k * (F.filter (fun L => p ∈ L)).card) →
    T.card ^ 3 ≤ b * ((T ×ˢ (T ×ˢ T)).filter (fun t =>
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
        ∃ A ∈ F, ∃ B ∈ F, ∃ D ∈ F,
          A ≠ B ∧ B ≠ D ∧ D ≠ A ∧
          t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B ∧
          t.2.2 ∈ D ∧ t.1 ∈ D)).card

/- Count noncollinear triangles with three anchored transversal sides. -/
def H2 : Prop :=
  ∀ b C : ℕ, ∃ N : ℕ, ∀ (T : Finset ℝ²) (W : Fin 4 → Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²)), N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ i, W i ⊆ T ∧ (W i).card ^ 2 ≤ C * T.card) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∃ q : Fin 4 → ℝ², Function.Injective q ∧ ∀ i, q i ∈ T ∧ q i ∈ L ∧
        (∀ j, q i ∉ W j) ∧
        ∃ a ∈ W i, ∃ b ∈ W i, ∃ c ∈ W i, ∃ d ∈ W i,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          q i ∈ line[ℝ, a, b] ∧ q i ∈ line[ℝ, c, d]) →
    b * ((T ×ˢ (T ×ˢ T)).filter (fun t =>
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
        ∃ A ∈ F, ∃ B ∈ F, ∃ D ∈ F,
          A ≠ B ∧ B ≠ D ∧ D ≠ A ∧
          t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B ∧
          t.2.2 ∈ D ∧ t.1 ∈ D)).card < T.card ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2.H2 := by
  intro lower upper k C hk
  obtain ⟨b, M, hM⟩ := lower k hk
  obtain ⟨N, hN⟩ := upper b C
  refine ⟨max M N, ?_⟩
  intro T W F hn hnc hw hd hf hne
  by_contra! h
  exact (Nat.not_lt_of_ge (hM T F ((le_max_left ..).trans hn) hnc
    (fun L hL => (hf L hL).1) hne h))
    (hN T W F ((le_max_right ..).trans hn) hnc hw hd hf)

end OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2_H2_R1
