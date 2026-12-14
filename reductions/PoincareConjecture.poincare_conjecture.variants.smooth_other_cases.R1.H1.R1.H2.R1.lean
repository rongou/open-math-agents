import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1

-- Reduction PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H2.R1 of step PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Browder / Hill-Hopkins-Ravenel Dichotomy and Smooth-Pair Transfer for Exotic `(4k + 1)`-Spheres

Splits the Kervaire-invariant-vanishing exotic `(4k + 1)`-sphere step
`PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H2` into three parts:

* `H1` (arithmetic dichotomy and pair-to-exotic transfer): every dimension `n > 4` with
  `n % 4 = 1` and `n + 1 ∉ {6, 14, 30, 62, 126}` either lies in Browder's non-dyadic regime
  (`n = 4 * k + 1` with `k ≥ 2` and an odd prime dividing `k + 1`) or in the Hill-Hopkins-Ravenel
  dyadic regime (`n = 2 ^ j - 3` with `j ≥ 8`), and any pair of non-diffeomorphic smooth
  `n`-manifolds homeomorphic to `S^n` yields an exotic `n`-sphere by `Diffeomorph.trans`/`symm`.
* `H2` (Browder 1969 non-dyadic regime): for every `k ≥ 2` such that `k + 1` has an odd prime
  factor, `bP_{4k + 2} ≅ ℤ/2` yields two non-diffeomorphic smooth `(4k + 1)`-spheres.
* `H3` (Hill-Hopkins-Ravenel 2016 dyadic regime): for every `j ≥ 8`, vanishing of the Kervaire
  invariant in dimension `2^j - 2 ≥ 254` yields two non-diffeomorphic smooth `(2^j - 3)`-spheres.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1

open PoincareConjecture
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

/-- Exact arithmetic classification of non-exceptional dimensions `n = 4k + 1 > 4` into Browder's
non-dyadic regime and Hill-Hopkins-Ravenel's `j ≥ 8` dyadic regime, together with the
diffeomorphism-equivalence transfer from a non-diffeomorphic pair of homotopy spheres to an
exotic sphere. -/
def H1 : Prop :=
  (∀ n : ℕ, 4 < n → n % 4 = 1 →
    n + 1 ≠ 6 → n + 1 ≠ 14 → n + 1 ≠ 30 → n + 1 ≠ 62 → n + 1 ≠ 126 →
    (∃ k : ℕ, 2 ≤ k ∧ n = 4 * k + 1 ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ k + 1) ∨
    (∃ j : ℕ, 8 ≤ j ∧ n = 2 ^ j - 3)) ∧
  (∀ n : ℕ,
    (∃ (M₀ M₁ : Type) (_ : TopologicalSpace M₀) (_ : TopologicalSpace M₁)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁)
      (_ : IsManifold (𝓡 n) ∞ M₀) (_ : IsManifold (𝓡 n) ∞ M₁),
      Nonempty (M₀ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      Nonempty (M₁ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      IsEmpty (M₀ ≃ₘ⟮𝓡 n, 𝓡 n⟯ M₁)) →
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      IsEmpty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

/-- Browder (1969) non-dyadic regime: for `k ≥ 2` with an odd prime dividing `k + 1`, there exist
two non-diffeomorphic smooth manifolds homeomorphic to `S^{4k + 1}`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ k + 1) →
    ∃ (M₀ M₁ : Type) (_ : TopologicalSpace M₀) (_ : TopologicalSpace M₁)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (4 * k + 1))) M₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (4 * k + 1))) M₁)
      (_ : IsManifold (𝓡 (4 * k + 1)) ∞ M₀) (_ : IsManifold (𝓡 (4 * k + 1)) ∞ M₁),
      Nonempty (M₀ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * k + 1 + 1))) 1) ∧
      Nonempty (M₁ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * k + 1 + 1))) 1) ∧
      IsEmpty (M₀ ≃ₘ⟮𝓡 (4 * k + 1), 𝓡 (4 * k + 1)⟯ M₁)

/-- Hill-Hopkins-Ravenel (2016) dyadic regime: for every `j ≥ 8`, there exist two
non-diffeomorphic smooth manifolds homeomorphic to `S^{2^j - 3}`. -/
def H3 : Prop :=
  ∀ j : ℕ, 8 ≤ j →
    ∃ (M₀ M₁ : Type) (_ : TopologicalSpace M₀) (_ : TopologicalSpace M₁)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2 ^ j - 3))) M₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2 ^ j - 3))) M₁)
      (_ : IsManifold (𝓡 (2 ^ j - 3)) ∞ M₀) (_ : IsManifold (𝓡 (2 ^ j - 3)) ∞ M₁),
      Nonempty (M₀ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ j - 3 + 1))) 1) ∧
      Nonempty (M₁ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ j - 3 + 1))) 1) ∧
      IsEmpty (M₀ ≃ₘ⟮𝓡 (2 ^ j - 3), 𝓡 (2 ^ j - 3)⟯ M₁)

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1.H2 := by
  rintro ⟨hdich, hpair⟩ hbrowder hhhr n hn hmod h6 h14 h30 h62 h126
  rcases hdich n hn hmod h6 h14 h30 h62 h126 with
    ⟨k, hk2, rfl, p, hp, hp2, hpk⟩ | ⟨j, hj8, rfl⟩
  · exact hpair (4 * k + 1) (hbrowder k hk2 ⟨p, hp, hp2, hpk⟩)
  · exact hpair (2 ^ j - 3) (hhhr j hj8)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1
