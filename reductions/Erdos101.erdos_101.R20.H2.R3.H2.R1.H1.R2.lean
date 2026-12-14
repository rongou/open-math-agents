import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H2_R1

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2

open EuclideanGeometry
open scoped Classical

/-- Real algebraic points are dense in each rational polynomial sign condition. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℚ)) (a : Fin n → ℝ)
    (ε : ℝ), 0 < ε → ∃ b : Fin n → ℝ,
      (∀ i, IsAlgebraic ℚ (b i)) ∧ (∀ i, |b i - a i| < ε) ∧
      ∀ p ∈ P, SignType.sign (MvPolynomial.aeval b p) =
        SignType.sign (MvPolynomial.aeval a p)

/-- Encode the labelled incidence type by polynomial signs, designating one
coordinate variable per point for the prescribed projection. -/
def H2 : Prop :=
  ∀ (T : Finset ℝ²) (x : ℝ² →ₗ[ℝ] ℝ), Set.InjOn x (T : Set ℝ²) →
    ∃ (n : ℕ) (a : Fin n → ℝ) (P : Finset (MvPolynomial (Fin n) ℚ))
      (j : T → Fin n) (k : T → Fin n),
      (∀ t, a (j t) = x t) ∧ ∀ b : Fin n → ℝ,
      (∀ p ∈ P, SignType.sign (MvPolynomial.aeval b p) =
        SignType.sign (MvPolynomial.aeval a p)) →
      ∃ f : ℝ² → ℝ², Function.Injective f ∧
        (∀ t : T, f t 0 = b (j t) ∧ f t 1 = b (k t)) ∧
        ∀ S ⊆ (T : Set ℝ²), Collinear ℝ (f '' S) ↔ Collinear ℝ S

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1.H1 := by
  intro transfer encode T x sep ε pos
  obtain ⟨n, a, P, j, k, hj, realize⟩ := encode T x sep
  obtain ⟨b, alg, near, signs⟩ := transfer n P a ε pos
  obtain ⟨f, inj, coords, incidence⟩ := realize b signs
  refine ⟨f, inj, ?_, ?_, incidence⟩
  · intro t ht
    let u : T := ⟨t, ht⟩
    calc
      |f t 0 - x t| = |b (j u) - a (j u)| := congrArg abs (congrArg₂ (· - ·) (coords u).1 (hj u).symm)
      _ < ε := near (j u)
  · intro t ht i
    let u : T := ⟨t, ht⟩
    fin_cases i
    · exact (coords u).1.symm ▸ alg (j u)
    · exact (coords u).2.symm ▸ alg (k u)

end OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2
