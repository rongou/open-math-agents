import OMAReductions.R_Erdos101_erdos_101_R10_H2_R2_H2_R1

/-! Removing line components reduces the four-point incidence bound to curves without lines. -/

namespace OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H2_R1

open scoped Classical
open MvPolynomial

/-- Remove all straight line components. Each contains at most four selected
points, and each removed point lies on at most m of the selected secants. -/
def H1 : Prop :=
  ∀ (d m : ℕ) (Q : Finset (Fin 2 → ℝ)) (L : Finset (Fin 3 → ℝ))
    (F : MvPolynomial (Fin 2) ℝ),
    let inc := fun (l : Fin 3 → ℝ) (p : Fin 2 → ℝ) =>
      l 0 * p 0 + l 1 * p 1 + l 2 = 0
    let canon := fun l : Fin 3 → ℝ =>
      l 0 ^ 2 + l 1 ^ 2 = 1 ∧ (0 < l 0 ∨ (l 0 = 0 ∧ 0 < l 1))
    Q.card ≤ m → F ≠ 0 → F.totalDegree ≤ d → (∀ p ∈ Q, eval p F = 0) →
    (∀ l ∈ L, canon l ∧ (Q.filter (inc l)).card = 4) →
    (∀ l, canon l → (Q.filter (inc l)).card ≤ 4) →
    ∃ (S : Finset (Fin 2 → ℝ)) (K : Finset (Fin 3 → ℝ)) (G : MvPolynomial (Fin 2) ℝ),
      S ⊆ Q ∧ K ⊆ L ∧ G ≠ 0 ∧ G.totalDegree ≤ d ∧ (∀ p ∈ S, eval p G = 0) ∧
      (∀ l, canon l → ∃ p, inc l p ∧ eval p G ≠ 0) ∧
      (∀ l ∈ K, canon l ∧ (S.filter (inc l)).card = 4) ∧
      L.card ≤ K.card + 4 * d * m

/-- On a bounded-degree curve with no straight line component, quadruple
secants have subquadratic count, by the Elekes–Szabó quadruple-line theorem. -/
def H2 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ (m : ℕ)
    (S : Finset (Fin 2 → ℝ)) (K : Finset (Fin 3 → ℝ)) (G : MvPolynomial (Fin 2) ℝ),
    let inc := fun (l : Fin 3 → ℝ) (p : Fin 2 → ℝ) =>
      l 0 * p 0 + l 1 * p 1 + l 2 = 0
    let canon := fun l : Fin 3 → ℝ =>
      l 0 ^ 2 + l 1 ^ 2 = 1 ∧ (0 < l 0 ∨ (l 0 = 0 ∧ 0 < l 1))
    N ≤ m → S.card ≤ m → G ≠ 0 → G.totalDegree ≤ d → (∀ p ∈ S, eval p G = 0) →
    (∀ l, canon l → ∃ p, inc l p ∧ eval p G ≠ 0) →
    (∀ l ∈ K, canon l ∧ (S.filter (inc l)).card = 4) →
    (K.card : ℝ) < ε * (m : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1.H2 := by
  intro strip bound d δ hδ
  obtain ⟨N, hN⟩ := bound d (δ / 2) (half_pos hδ)
  obtain ⟨T, hT⟩ := exists_nat_gt ((8 * (d : ℝ)) / δ)
  refine ⟨max N T, ?_⟩
  intro m Q L F inc canon hm hQ hF hd hz hL hDense
  by_contra! h
  obtain ⟨S, K, G, hS, _, hG, hdeg, hzero, hfree, hK, hloss⟩ :=
    strip d m Q L F hQ hF hd hz hL (fun l hl => by
      change (Q.filter (inc l)).card ≤ 4
      have := h l hl
      omega)
  have hsmall := hN m S K G ((le_max_left ..).trans hm)
    ((Finset.card_le_card hS).trans hQ) hG hdeg hzero hfree hK
  have hmT : (T : ℝ) ≤ m := by exact_mod_cast (le_max_right N T).trans hm
  have hcoef := (div_lt_iff₀ hδ).mp (hT.trans_le hmT)
  have herr := mul_le_mul_of_nonneg_right hcoef.le (Nat.cast_nonneg (α := ℝ) m)
  have hcount : (L.card : ℝ) ≤ K.card + 4 * (d : ℝ) * m := by exact_mod_cast hloss
  nlinarith

end OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H2_R1
