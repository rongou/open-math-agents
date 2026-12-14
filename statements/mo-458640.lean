import Mathlib

/-! # Uniqueness of the solution to systems of first-order linear PDEs
Source: https://mathoverflow.net/questions/458640

One sufficient condition on a bounded domain: pointwise linear combinations
of the equations have a common scalar transport principal part and a strictly
positive definite zero-order part. No derivatives of the coefficients are needed.
-/
open Set
open scoped BigOperators
namespace OMA.S_mo_458640

def DirichletSolution {n m r : ℕ} (Ω : Set (Fin n → ℝ))
    (A : (Fin n → ℝ) → Fin r → Fin n → Fin m → ℝ)
    (B : (Fin n → ℝ) → Fin r → Fin m → ℝ)
    (f : (Fin n → ℝ) → Fin m → ℝ) : Prop :=
  ContinuousOn f (closure Ω) ∧ DifferentiableOn ℝ f Ω ∧
  (∀ x ∈ frontier Ω, f x = 0) ∧
  ∀ x ∈ Ω, ∀ i, (∑ j, ∑ k, A x i j k *
      (fderiv ℝ (fun y => f y k) x) (Pi.single j 1)) +
    (∑ k, B x i k * f x k) = 0

/-- A coefficient criterion guaranteeing uniqueness of the zero solution. -/
theorem main :
    ∀ {n m r : ℕ} (Ω : Set (Fin n → ℝ))
      (A : (Fin n → ℝ) → Fin r → Fin n → Fin m → ℝ)
      (B : (Fin n → ℝ) → Fin r → Fin m → ℝ),
      IsOpen Ω → IsCompact (closure Ω) → m ≤ r →
      (∀ x ∈ Ω, ∃ L : Fin m → Fin r → ℝ, ∃ a : Fin n → ℝ,
        (∀ l j k, (∑ i, L l i * A x i j k) = if l = k then a j else 0) ∧
        (∀ u : Fin m → ℝ, u ≠ 0 →
          0 < ∑ l, ∑ k, u l * (∑ i, L l i * B x i k) * u k)) →
      ∀ f, DirichletSolution Ω A B f → ∀ x ∈ closure Ω, f x = 0 := by
  sorry
end OMA.S_mo_458640
