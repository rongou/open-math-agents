import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Factor the carrier and pigeonhole the ordered component labels of the marks. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 → G.totalDegree ≤ d →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), A.Nonempty →
    ∀ n : ℕ, ε * (n : ℝ)^2 ≤ A.card →
    ∀ p : Fin 3 → AffineSubspace ℝ ℝ² → ℝ²,
      (∀ i L, L ∈ A → eval (fun j => p i L j) G = 0) →
      ∃ F : Fin 3 → MvPolynomial (Fin 2) ℝ,
        (∀ i, Irreducible (F i) ∧ F i ∣ G ∧ (F i).totalDegree ≤ d) ∧
        ∃ D ⊆ A, δ * (n : ℝ)^2 ≤ D.card ∧
          ∀ i L, L ∈ D → eval (fun j => p i L j) (F i) = 0

/-- The three-curve triple-line theorem in the nonlinear case. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    ∀ F : Fin 3 → MvPolynomial (Fin 2) ℝ,
      (∀ i, Irreducible (F i) ∧ 2 ≤ (F i).totalDegree ∧ (F i).totalDegree ≤ d) →
    ∀ D : Finset (AffineSubspace ℝ ℝ²), δ * (T.card : ℝ)^2 ≤ D.card →
    ∀ p : Fin 3 → AffineSubspace ℝ ℝ² → ℝ²,
      (∀ L ∈ D, (∀ i, p i L ∈ T ∧ eval (fun j => p i L j) (F i) = 0) ∧
        p 0 L ≠ p 1 L ∧ p 0 L ≠ p 2 L ∧ p 1 L ≠ p 2 L ∧
        line[ℝ, p 0 L, p 1 L] = L ∧ p 2 L ∈ L) →
      (F 0).totalDegree = 3 ∧ ∀ i, F i ∣ F 0

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3.H1 := by
  classical
  intro select rigidity d ε hε
  obtain ⟨δ, hδ, hs⟩ := select d ε hε
  obtain ⟨N, hr⟩ := rigidity d δ hδ
  refine ⟨δ, hδ, max N 1, ?_⟩
  intro T hn hcap G hG hd hnl hzero A hA x y z marks
  have ht : 0 < T.card := by omega
  have ht' : (0 : ℝ) < T.card := by exact_mod_cast ht
  have ha : A.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (lt_of_lt_of_le (mul_pos hε (sq_pos_of_pos ht')) hA)
  let p : Fin 3 → AffineSubspace ℝ ℝ² → ℝ² := ![x, y, z]
  have mem (i : Fin 3) L (hL : L ∈ A) : p i L ∈ T := by
    obtain ⟨hx, hy, hz, _⟩ := marks L hL
    fin_cases i <;> assumption
  obtain ⟨F, hf, D, hDA, hD, zeros⟩ := hs G hG hd A ha T.card hA p
    (fun i L hL => hzero _ (mem i L hL))
  obtain ⟨hc, hdiv⟩ := hr T (by omega) hcap F
    (fun i => ⟨(hf i).1, hnl _ (hf i).1 (hf i).2.1, (hf i).2.2⟩) D hD p (by
      intro L hL
      exact ⟨fun i => ⟨mem i L (hDA hL), zeros i L hL⟩, (marks L (hDA hL)).2.2.2⟩)
  refine ⟨F 0, (hf 0).1, hc, D, hDA, hD, ?_⟩
  intro L hL
  have vanishes (i : Fin 3) : eval (fun j => p i L j) (F 0) = 0 := by
    obtain ⟨S, he⟩ := hdiv i
    rw [he, map_mul, zeros i L hL, zero_mul]
  exact ⟨vanishes 0, vanishes 1, vanishes 2⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R1
