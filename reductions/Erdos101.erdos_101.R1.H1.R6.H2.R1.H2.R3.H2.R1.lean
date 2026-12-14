import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

-- A random square evaluation matrix can first lose rank at any of its rows.
-- Conditional on an independent prefix, a rank loss puts the next point
-- on the zero set of a nonzero polynomial annihilating that prefix.
def H1 : Prop :=
  ∀ (e : ℕ) (q : ℝ), 0 < q → ∀ T : Finset ℝ², T.Nonempty →
    q * (T.card : ℝ) ^ ((e + 1) * (e + 2) / 2) ≤
      ((Finset.univ : Finset (Fin ((e + 1) * (e + 2) / 2) → T)).filter
          (fun x => ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
            ∀ i, eval (fun j => (x i).val j) F = 0)).card →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
      (q / ((e + 1) * (e + 2) : ℕ)) * T.card ≤
        (T.filter (fun p => eval (fun i => p i) F = 0)).card

-- Incidence bound for the frequency of singular evaluation samples.
def H2 : Prop :=
  ∀ τ δ : ℝ, 0 < τ → 0 < δ → ∃ e : ℕ, ∃ q : ℝ, 0 < q ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      τ * (S.card : ℝ) ≤ (T.card : ℝ) →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (S.card : ℝ) ≤ (A.card : ℝ) ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ B W : Finset ℝ², B ⊆ T → B.card = 6 → W ⊆ S → Disjoint B W →
        NonCollinearFor 4 (B : Set ℝ²) →
        (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 2 →
          (∀ a ∈ B, eval (fun i => a i) F = 0) → F = 0) →
        δ * (S.card : ℝ) ≤ (W.card : ℝ) →
        (∀ a ∈ B, ∀ w ∈ W, a ≠ w ∧ line[ℝ, a, w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ a ∈ B, Set.InjOn (fun w : ℝ² => line[ℝ, a, w]) (W : Set ℝ²)) →
        q * (T.card : ℝ) ^ ((e + 1) * (e + 2) / 2) ≤
          ((Finset.univ : Finset (Fin ((e + 1) * (e + 2) / 2) → T)).filter
          (fun x => ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
            ∀ i, eval (fun j => (x i).val j) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3.H2 := by
  intro extract count τ δ hτ hδ
  obtain ⟨e, q, hq, N, freq⟩ := count τ δ hτ hδ
  let r : ℝ := q / ((e + 1) * (e + 2) : ℕ)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨e, r * τ, mul_pos hr hτ, N, ?_⟩
  intro S T hN hTS hS hT stars B W hBT hB hWS hd hnc hc hW hl hi
  have hb : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨F, hn, he, hcap⟩ := extract e q hq T (hb.mono hBT)
    (freq S T hN hTS hS hT stars B W hBT hB hWS hd hnc hc hW hl hi)
  refine ⟨F, hn, he, ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hT hr.le).trans hcap

end OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3_H2_R1
