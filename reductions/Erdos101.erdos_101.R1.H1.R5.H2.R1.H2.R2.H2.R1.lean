import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2_H2_R1

open scoped Classical

-- Count singular square evaluation matrices in the rectangular monomial basis.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ,
    ∀ X T : Finset ℝ, ∀ f : ℝ → ℝ, ∀ color : ℝ → Fin 3, N ≤ X.card → T ⊆ X →
      δ * (X.card : ℝ) ≤ (T.card : ℝ) →
      (∀ m b : ℝ, (X.filter (fun x => f x = m * x + b)).card ≤ 4) →
      (∀ x ∈ T, ∃ M : Finset (ℝ × ℝ), δ * (X.card : ℝ) ≤ (M.card : ℝ) ∧
        ∀ mb ∈ M, f x = mb.1 * x + mb.2 ∧
          ∀ i : Fin 3, ∃ u ∈ X, u ≠ x ∧ color u = i ∧ f u = mb.1 * u + mb.2) →
      let k := 3 * (d + 1)
      let bad := (Finset.univ : Finset (Fin k → ↥T)).filter (fun u =>
        ¬ LinearIndependent ℝ (fun i : Fin k => fun j : Fin (d + 1) × Fin 3 =>
          (u i : ℝ) ^ j.1.val * f (u i) ^ j.2.val))
      a * (T.card : ℝ) ^ k ≤ (bad.card : ℝ)

-- Expose the rows in order. At the first dependence the row lies in a
-- proper span, hence on the zero set of a nonzero coefficient vector.
def H2 : Prop :=
  ∀ d : ℕ, ∀ a : ℝ, 0 < a → ∀ T : Finset ℝ, ∀ f : ℝ → ℝ,
    (let k := 3 * (d + 1)
      let bad := (Finset.univ : Finset (Fin k → ↥T)).filter (fun u =>
        ¬ LinearIndependent ℝ (fun i : Fin k => fun j : Fin (d + 1) × Fin 3 =>
          (u i : ℝ) ^ j.1.val * f (u i) ^ j.2.val))
      a * (T.card : ℝ) ^ k ≤ (bad.card : ℝ)) →
    ∃ Q R P : Polynomial ℝ, (Q ≠ 0 ∨ R ≠ 0 ∨ P ≠ 0) ∧
      Q.natDegree ≤ d ∧ R.natDegree ≤ d ∧ P.natDegree ≤ d ∧
      (a / (3 * (d + 1) : ℕ)) * (T.card : ℝ) ≤
        (T.filter (fun x => Q.eval x * (f x) ^ 2 + R.eval x * f x + P.eval x = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2.H2 := by
  intro count extract δ hδ
  obtain ⟨d, a, ha, N, h⟩ := count δ hδ
  let k := 3 * (d + 1)
  have hk : 0 < (k : ℝ) := by dsimp [k]; positivity
  have hw : 0 < a / (k : ℝ) := div_pos ha hk
  refine ⟨d + 2, by omega, (a / (k : ℝ)) * δ, mul_pos hw hδ, N, ?_⟩
  intro X T f color hN hsub hT hlines hstars
  obtain ⟨Q, R, P, hn, hQ, hR, hP, hcap⟩ :=
    extract d a ha T f (h X T f color hN hsub hT hlines hstars)
  refine ⟨Q, R, P, hn, by omega, by omega, by omega, ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hT hw.le).trans hcap

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R2_H2_R1
