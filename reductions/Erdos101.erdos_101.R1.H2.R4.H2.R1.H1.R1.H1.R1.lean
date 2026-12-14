import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1_H1_R1

open EuclideanGeometry MvPolynomial

/-- Dense triple lines yield a cubic meeting each sample in arbitrarily many points. -/
def H1 : Prop :=
  ∀ d m : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
      ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
        Irreducible G0 → Irreducible G1 → Irreducible G2 →
        2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
        2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
        2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
        (∀ p ∈ U0, eval (fun i => p i) G0 = 0) →
        (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G2 = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
            p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
          η * (n : ℝ) ^ 2 ≤ (B.card : ℝ) →
          ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
            (∀ U ∈ [U0, U1, U2], ∃ S : Finset ℝ², S ⊆ U ∧ m < S.card ∧
              ∀ p ∈ S, eval (fun i => p i) P = 0)

/-- Affine Bézout bound for the common real zeros of two plane polynomials. -/
def H2 : Prop :=
  ∀ G P : MvPolynomial (Fin 2) ℝ, Irreducible G → P ≠ 0 → ¬ G ∣ P →
    ∀ S : Finset ℝ², (∀ p ∈ S, eval (fun i => p i) G = 0) →
      (∀ p ∈ S, eval (fun i => p i) P = 0) →
        S.card ≤ G.totalDegree * P.totalDegree

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1.H1 := by
  intro incidence bezout d η hη
  obtain ⟨N, hN⟩ := incidence d (d * 3) η hη
  refine ⟨N, ?_⟩
  intro n hn U0 U1 U2 hu0 hu1 hu2 G0 G1 G2 hi0 hi1 hi2 hl0 hd0 hl1 hd1 hl2 hd2
    hz0 hz1 hz2 B hB hdense
  obtain ⟨P, hp, hdeg, hits⟩ := hN n hn U0 U1 U2 hu0 hu1 hu2 G0 G1 G2 hi0 hi1 hi2
    hl0 hd0 hl1 hd1 hl2 hd2 hz0 hz1 hz2 B hB hdense
  have factor (G : MvPolynomial (Fin 2) ℝ) (U : Finset ℝ²) (hu : U ∈ [U0, U1, U2])
      (hi : Irreducible G) (hd : G.totalDegree ≤ d)
      (hz : ∀ p ∈ U, eval (fun i => p i) G = 0) : G ∣ P := by
    by_contra h
    obtain ⟨S, hsub, hcard, hzero⟩ := hits U hu
    exact (Nat.not_le_of_lt hcard) ((bezout G P hi hp h S
      (fun p hmem => hz p (hsub hmem)) hzero).trans (Nat.mul_le_mul hd hdeg))
  exact ⟨P, hp, hdeg, factor G0 U0 (by simp) hi0 hd0 hz0,
    factor G1 U1 (by simp) hi1 hd1 hz1, factor G2 U2 (by simp) hi2 hd2 hz2⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1_H1_R1
