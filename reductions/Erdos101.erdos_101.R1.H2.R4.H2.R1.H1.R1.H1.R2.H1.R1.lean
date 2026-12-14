import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1_H1_R2

/-! A quantitative triple-line bound and a pair count imply the cubic sampling claim. -/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1_H1_R2_H1_R1

open EuclideanGeometry MvPolynomial

/-- The proper collinear triple estimate, in its line-counting form. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ n : ℕ,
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
          (B.card : ℝ) ^ 6 ≤ C * (n : ℝ) ^ 11 ∨
          ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
            ∀ U ∈ [U0, U1, U2], ∀ p ∈ U, eval (fun i => p i) P = 0

/-- A point of any one sample and a point of another determine the line. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
            p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
          ∀ U ∈ [U0, U1, U2], B.card ≤ U.card * n

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1_H1_R2.H1 := by
  intro incidence pairs d m η hη
  obtain ⟨C, hC⟩ := incidence d
  obtain ⟨N, hN⟩ := exists_nat_gt (max (C / η ^ 6) ((m : ℝ) / η))
  refine ⟨N, ?_⟩
  intro n hn U0 U1 U2 hu0 hu1 hu2 G0 G1 G2 hi0 hi1 hi2 hl0 hd0 hl1 hd1 hl2 hd2
    hz0 hz1 hz2 B hB hdense
  have hmax := hN.trans_le (show (N : ℝ) ≤ n by exact_mod_cast hn)
  have hc := (div_lt_iff₀ (pow_pos hη 6)).mp ((le_max_left _ _).trans_lt hmax)
  have hm := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hmax)
  have hnpos : 0 < (n : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hη.le
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rcases hC n U0 U1 U2 hu0 hu1 hu2 G0 G1 G2 hi0 hi1 hi2 hl0 hd0 hl1 hd1 hl2 hd2
    hz0 hz1 hz2 B hB with hsmall | ⟨P, hp, hdeg, hz⟩
  · have hpow := pow_le_pow_left₀ (show 0 ≤ η * (n : ℝ) ^ 2 by positivity) hdense 6
    have hlt := mul_lt_mul_of_pos_right hc (pow_pos hnpos 11)
    exfalso
    nlinarith only [hpow, hsmall, hlt]
  · refine ⟨P, hp, hdeg, ?_⟩
    intro U hU
    refine ⟨U, Finset.Subset.rfl, ?_, hz U hU⟩
    have hpair : (B.card : ℝ) ≤ (U.card : ℝ) * n := by
      exact_mod_cast pairs n U0 U1 U2 hu0 hu1 hu2 B hB U hU
    have hle : η * (n : ℝ) ≤ U.card := by
      apply le_of_mul_le_mul_right _ hnpos
      nlinarith only [hdense, hpair]
    exact_mod_cast (show (m : ℝ) < U.card by linarith)

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1_H1_R2_H1_R1
