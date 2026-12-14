import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Count proper degree-d interpolation closures of random marked samples,
weighted by the number of marked points they contain. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ m : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Fin 4 → Finset ℝ²) (k : Fin 4) (σ : ℝ)
      (A : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (σ = 1 ∨ σ = -1) → (∀ i, B i ⊆ S) →
      (∀ i j : Fin 4, i < j → ∀ p ∈ B i, ∀ q ∈ B j,
        p 0 < q 0 ∧ σ * p 1 < σ * q 1) →
      ε * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ i, ((B i).filter (fun p => p ∈ L)).card = 1) →
      ρ * (S.card : ℝ) * ((B k).card : ℝ) ^ m ≤
        (∑ u : Fin m → ↥(B k),
          if (∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
            ∀ i, eval (fun j => (u i).val j) G = 0) then
            (((B k).filter (fun p => ∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
              (∀ i, eval (fun j => (u i).val j) F = 0) → eval (fun j => p j) F = 0)).card : ℝ)
          else 0)

/-- Averaging interpolation closures yields one polynomial with many zeros. -/
def H2 : Prop :=
  ∀ (P : Finset ℝ²) (d m : ℕ) (t : ℝ), P.Nonempty →
    t * (P.card : ℝ) ^ m ≤
        (∑ u : Fin m → ↥P,
          if (∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
            ∀ i, eval (fun j => (u i).val j) G = 0) then
            (((P).filter (fun p => ∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
              (∀ i, eval (fun j => (u i).val j) F = 0) → eval (fun j => p j) F = 0)).card : ℝ)
          else 0) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      t ≤ (P.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3.H2 := by
  intro count extract ε hε
  obtain ⟨d, m, ρ, hρ, N, h⟩ := count ε hε
  refine ⟨d, ρ, hρ, max N 1, ?_⟩
  intro S B k σ A hN hFive hσ hB hOrder hDense hA
  have hn : 0 < S.card := (le_max_right N 1).trans hN
  have ha : 0 < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hDense
  obtain ⟨L, hL⟩ := Finset.card_pos.mp (show 0 < A.card by exact_mod_cast ha)
  have hf := (hA L hL).2 k
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < _ by rw [hf]; decide)
  exact extract (B k) d m _ ⟨p, (Finset.mem_filter.mp hp).1⟩
    (h S B k σ A ((le_max_left N 1).trans hN) hFive hσ hB hOrder hDense hA)

end OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H2_R1
