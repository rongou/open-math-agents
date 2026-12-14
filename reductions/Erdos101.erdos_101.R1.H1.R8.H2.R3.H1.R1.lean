import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H1_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Partition one axis into rank intervals, keeping ties together. Each coordinate
fiber has at most four points. Charging a discarded line to two points in the
same interval bounds the loss uniformly over all input line families. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ m N : ℕ, ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (i : Fin 2), N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (f : ℝ → Fin m) (C : Finset (AffineSubspace ℝ ℝ²)), Monotone f ∧ C ⊆ A ∧
      (A.card : ℝ) ≤ C.card + η * (S.card : ℝ) ^ 2 ∧
      ∀ L ∈ C, Set.InjOn (fun p : ℝ² => f (p i)) ((S : Set ℝ²) ∩ L)

/-- Sort each line by its first coordinate. Collinearity and injectivity along
both axes make its second-coordinate sequence strictly monotone. Pigeonhole
the two block sequences and the rank of a chosen marked point. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (S T : Finset ℝ²) (C : Finset (AffineSubspace ℝ ℝ²))
    (f g : ℝ → Fin m), Monotone f → Monotone g →
    (∀ L ∈ C, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L) →
    T ⊆ S →
    (∀ L ∈ C, Set.InjOn (fun p : ℝ² => f (p 0)) ((S : Set ℝ²) ∩ L)) →
    (∀ L ∈ C, Set.InjOn (fun p : ℝ² => g (p 1)) ((S : Set ℝ²) ∩ L)) →
    ∃ (B : Fin 4 → Finset ℝ²) (k : Fin 4) (σ : ℝ) (D : Finset (AffineSubspace ℝ ℝ²)),
      (σ = 1 ∨ σ = -1) ∧ (∀ i, B i ⊆ S) ∧ B k ⊆ T ∧
      (∀ i j : Fin 4, i < j → ∀ p ∈ B i, ∀ q ∈ B j,
        p 0 < q 0 ∧ σ * p 1 < σ * q 1) ∧
      D ⊆ C ∧ c * C.card ≤ D.card ∧
      ∀ L ∈ D, ∀ i, ((B i).filter (fun p => p ∈ L)).card = 1

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3.H1 := by
  intro partition extract δ hδ
  obtain ⟨m, N, h⟩ := partition (δ / 4) (by positivity)
  obtain ⟨c, hc, boxes⟩ := extract m
  refine ⟨c * (δ / 2), by positivity, N, ?_⟩
  intro S T A hN hTS hFive hDense hA
  obtain ⟨f, C, hf, hCA, hx, hInjX⟩ :=
    h S A 0 hN hFive (fun L hL => (hA L hL).1)
  obtain ⟨g, E, hg, hEC, hy, hInjY⟩ :=
    h S C 1 hN hFive (fun L hL => (hA L (hCA hL)).1)
  obtain ⟨B, k, σ, D, hσ, hB, hk, hord, hDE, hD, hcount⟩ :=
    boxes S T E f g hf hg (fun L hL => hA L (hCA (hEC hL))) hTS
      (fun L hL => hInjX L (hEC hL)) hInjY
  refine ⟨B, k, σ, D, hσ, hB, hk, hord, fun L hL => hCA (hEC (hDE hL)), ?_, hcount⟩
  rw [mul_assoc]
  apply le_trans _ hD
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith only [hDense, hx, hy]

end OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H1_R1
