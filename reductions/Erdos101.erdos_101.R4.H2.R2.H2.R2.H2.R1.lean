import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R2

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial

/-- At most four points lie on a linear component. Each lies on at most
one secant for each possible second point. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²), NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (G : Fin 3 → MvPolynomial (Fin 2) ℝ), (∀ i, Irreducible (G i)) →
    (∃ i, (G i).totalDegree ≤ 1) → ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, ∃ x : Fin 3 ↪ ℝ², line[ℝ, x 0, x 1] = L ∧
          ∀ i, x i ∈ S ∧ x i ∈ L ∧ eval (fun t => x i t) (G i) = 0) → B.card ≤ 4 * S.card

/-- The nonlinear case of the Elekes–Szabó triple-line theorem in common
multiple form. Positive quadratic density supplies arbitrarily many points
on each component, so cubic containment gives divisibility by Bézout. -/
def H2 : Prop :=
  ∀ (d : ℕ) (b : ℝ), 0 < b → ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → ∀ G : Fin 3 → MvPolynomial (Fin 2) ℝ,
    (∀ i, Irreducible (G i) ∧ 2 ≤ (G i).totalDegree ∧ (G i).totalDegree ≤ d) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), b * (S.card : ℝ) ^ 2 ≤ B.card →
      (∀ L ∈ B, ∃ x : Fin 3 ↪ ℝ², line[ℝ, x 0, x 1] = L ∧
          ∀ i, x i ∈ S ∧ x i ∈ L ∧ eval (fun t => x i t) (G i) = 0) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ i, G i ∣ F

/-- Two nonassociate nonlinear irreducibles cannot both divide a cubic. -/
def H3 : Prop :=
  ∀ F P Q : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 3 →
    Irreducible P → Irreducible Q → 2 ≤ P.totalDegree → 2 ≤ Q.totalDegree →
    P ∣ F → Q ∣ F → P.totalDegree ≤ 3 ∧ P ∣ Q

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2.H2 := by
  intro linear cubic factors d b hb
  obtain ⟨N, hN⟩ := cubic d b hb
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / b)
  refine ⟨max N K, ?_⟩
  intro S hs hnc G hG B hB hw
  have hn : ∀ i, 2 ≤ (G i).totalDegree := by
    intro i
    by_contra! hi
    have hle := linear S hnc G (fun j => (hG j).1) ⟨i, by omega⟩ B hw
    have hsmall : (B.card : ℝ) ≤ 4 * (S.card : ℝ) := by exact_mod_cast hle
    have hk : (K : ℝ) ≤ S.card := by exact_mod_cast (show K ≤ S.card by omega)
    have hlarge := (div_lt_iff₀ hb).mp (hK.trans_le hk)
    have hp : 0 < (S.card : ℝ) := (div_pos (by norm_num) hb).trans (hK.trans_le hk)
    nlinarith [mul_lt_mul_of_pos_right hlarge hp]
  obtain ⟨F, hf, hd, hdiv⟩ := hN S (by omega) G
    (fun i => ⟨(hG i).1, hn i, (hG i).2⟩) B hB hw
  have h (i : Fin 3) := factors F (G 0) (G i) hf hd (hG 0).1 (hG i).1
    (hn 0) (hn i) (hdiv 0) (hdiv i)
  refine ⟨(h 0).1, ?_⟩
  intro i p he
  -- Divisibility in the reverse direction transports the vanishing.
  obtain ⟨C, hc⟩ := (factors F (G i) (G 0) hf hd (hG i).1 (hG 0).1
    (hn i) (hn 0) (hdiv i) (hdiv 0)).2
  rw [hc, map_mul, he, zero_mul]

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1
