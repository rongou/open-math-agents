import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R3

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Factor the supporting curve, choose three distinct marks per line,
and pigeonhole their ordered triple of irreducible factors. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ S : Finset ℝ², ∀ F : MvPolynomial (Fin 2) ℝ,
    F ≠ 0 → F.totalDegree ≤ d → (∀ p ∈ S, eval (fun i => p i) F = 0) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), A.Nonempty →
    (∀ L ∈ A, 3 ≤ (S.filter (fun p => p ∈ L)).card) →
    ∃ Q : Fin 3 → MvPolynomial (Fin 2) ℝ,
      (∀ i, Irreducible (Q i) ∧ (Q i).totalDegree ≤ d) ∧
      ∃ B ⊆ A, A.card ≤ (d + 1)^3 * B.card ∧
        ∀ L ∈ B, ∃ x : Fin 3 → ℝ², Function.Injective x ∧
          ∀ i, x i ∈ S ∧ x i ∈ L ∧ eval (fun j => x i j) (Q i) = 0

/-- Three-component incidence rigidity. Quadratically many transversal
triples force all three irreducible components to coincide in a cubic.
A linear component supplies at most four marks by the no-five condition. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ e : ℝ, 0 < e → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ Q : Fin 3 → MvPolynomial (Fin 2) ℝ,
    (∀ i, Irreducible (Q i) ∧ (Q i).totalDegree ≤ d) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), e * (S.card : ℝ)^2 ≤ B.card →
    (∀ L ∈ B, ∃ a b : ℝ², a ≠ b ∧ line[ℝ,a,b] = L) →
    (∀ L ∈ B, ∃ x : Fin 3 → ℝ², Function.Injective x ∧
      ∀ i, x i ∈ S ∧ x i ∈ L ∧ eval (fun j => x i j) (Q i) = 0) →
    (Q 0).totalDegree = 3 ∧ ∀ i, Q i ∣ Q 0

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3.H1 := by
  classical
  intro extract rigid d c hc
  let k : ℝ := ((d : ℝ) + 1)^3
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨N, hN⟩ := rigid d (c / k) (div_pos hc hk)
  refine ⟨c / k, div_pos hc hk, max 1 N, ?_⟩
  intro S hn hnc F hf hd hz A ha hline
  have hs : 0 < S.card := (le_max_left 1 N).trans hn
  have hapos : 0 < (A.card : ℝ) := lt_of_lt_of_le (by positivity) ha
  obtain ⟨Q, hQ, B, hBA, hcount, hx⟩ := extract d S F hf hd hz A
    (Finset.card_pos.mp (by exact_mod_cast hapos)) (fun L h => (hline L h).2)
  have hb : c / k * (S.card : ℝ)^2 ≤ B.card := by
    have h : (A.card : ℝ) ≤ k * B.card := by
      dsimp [k]
      exact_mod_cast hcount
    rw [div_mul_eq_mul_div, div_le_iff₀ hk, mul_comm (B.card : ℝ)]
    exact ha.trans h
  obtain ⟨hdeg, hdiv⟩ := hN S ((le_max_right ..).trans hn) hnc Q hQ B hb
    (fun L h => (hline L (hBA h)).1) hx
  refine ⟨Q 0, (hQ 0).1, hdeg, hb.trans ?_⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro L hL
  refine Finset.mem_filter.mpr ⟨hBA hL, ?_⟩
  obtain ⟨x, hinj, hmark⟩ := hx L hL
  have hsub : Finset.univ.image x ⊆ S.filter (fun p =>
      p ∈ L ∧ eval (fun j => p j) (Q 0) = 0) := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hs', hl, hv⟩ := hmark i
    obtain ⟨R, hr⟩ := hdiv i
    exact Finset.mem_filter.mpr ⟨hs', hl, by rw [hr, eval_mul, hv, zero_mul]⟩
  simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R3_H1_R1
