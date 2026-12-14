import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Assign each mark to an irreducible factor and retain a largest ordered factor class. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ T : Finset ℝ², 0 < T.card →
    ∀ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 → G.totalDegree ≤ d →
      (∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → Q ∣ G → 2 ≤ Q.totalDegree) →
      (∀ p ∈ T, eval (fun i => p i) G = 0) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), ε * (T.card : ℝ)^2 ≤ A.card →
    ∀ x y z : AffineSubspace ℝ ℝ² → ℝ²,
      (∀ L ∈ A, x L ∈ T ∧ y L ∈ T ∧ z L ∈ T ∧
        x L ≠ y L ∧ x L ≠ z L ∧ y L ≠ z L ∧ line[ℝ, x L, y L] = L ∧ z L ∈ L) →
      ∃ P Q R : MvPolynomial (Fin 2) ℝ,
        Irreducible P ∧ Irreducible Q ∧ Irreducible R ∧
        2 ≤ P.totalDegree ∧ 2 ≤ Q.totalDegree ∧ 2 ≤ R.totalDegree ∧
        P.totalDegree ≤ d ∧ Q.totalDegree ≤ d ∧ R.totalDegree ≤ d ∧
        ∃ D ⊆ A, δ * (T.card : ℝ)^2 ≤ D.card ∧
          ∀ L ∈ D, eval (fun i => x L i) P = 0 ∧
            eval (fun i => y L i) Q = 0 ∧ eval (fun i => z L i) R = 0

/-- Fixed-component triple-line rigidity for three nonlinear irreducible curves. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    ∀ P Q R : MvPolynomial (Fin 2) ℝ,
      Irreducible P → Irreducible Q → Irreducible R →
      2 ≤ P.totalDegree → 2 ≤ Q.totalDegree → 2 ≤ R.totalDegree →
      P.totalDegree ≤ d → Q.totalDegree ≤ d → R.totalDegree ≤ d →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (T.card : ℝ)^2 ≤ A.card →
    ∀ x y z : AffineSubspace ℝ ℝ² → ℝ²,
      (∀ L ∈ A, x L ∈ T ∧ y L ∈ T ∧ z L ∈ T ∧
        x L ≠ y L ∧ x L ≠ z L ∧ y L ≠ z L ∧ line[ℝ, x L, y L] = L ∧ z L ∈ L) →
      (∀ L ∈ A, eval (fun i => x L i) P = 0 ∧
        eval (fun i => y L i) Q = 0 ∧ eval (fun i => z L i) R = 0) →
      P.totalDegree = 3 ∧ Associated Q P ∧ Associated R P

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3.H1 := by
  intro select rigid d ε hε
  obtain ⟨δ, hδ, hs⟩ := select d ε hε
  obtain ⟨N, hN⟩ := rigid d δ hδ
  refine ⟨δ, hδ, max N 1, ?_⟩
  intro T hn hc G hg hd hf hzero A ha x y z hm
  obtain ⟨P, Q, R, hp, hq, hr, lp, lq, lr, up, uq, ur, D, hDA, hD, hz⟩ :=
    hs T (by omega) G hg hd hf hzero A ha x y z hm
  obtain ⟨deg, qp, rp⟩ := hN T (by omega) hc P Q R hp hq hr lp lq lr up uq ur
    D hD x y z (fun L hL => hm L (hDA hL)) hz
  refine ⟨P, hp, deg, D, hDA, hD, ?_⟩
  intro L hL
  obtain ⟨hx, hy, hzz⟩ := hz L hL
  obtain ⟨U, hu⟩ := qp.dvd
  obtain ⟨V, hv⟩ := rp.dvd
  exact ⟨hx, by rw [hu, map_mul, hy, zero_mul], by rw [hv, map_mul, hzz, zero_mul]⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2
