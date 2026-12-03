import Mathlib
/-! # Theory of random walks / spectral analysis of non-symmetric Markov chains
https://mathoverflow.net/questions/292419 -/
namespace OMA.S_mo_292419
open Matrix
noncomputable def rev {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j => π j * P j i / π i
noncomputable def energy {n : ℕ} (π f g : Fin n → ℝ) := ∑ i, π i * f i * g i
/-- The Rayleigh bound of multiplicative reversibilization controls the discrepancy
on every event, hence total variation, from every starting state. -/
theorem main : ∀ (n : ℕ) (_ : 1 < n) (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ),
 (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) → (∀ i, P i i < 1) → (∀ i j, ∃ t : ℕ, 0 < (P^t) i j) → (∀ i, ∃ N : ℕ, ∀ t ≥ N, 0 < (P^t) i i) → (∀ i, 0 < π i) → (∑ i, π i) = 1 → (∀ j, ∑ i, π i * P i j = π j) →
 let Q := rev P π * P
 (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j, Q i j = 1) ∧ (∀ i j, π i * Q i j = π j * Q j i) ∧
 ∀ r : ℝ, 0 ≤ r → r < 1 → (∀ f, (∑ i, π i * f i) = 0 → energy π f (Q.mulVec f) ≤ r * energy π f f) →
 ∀ (s : Finset (Fin n)) (i : Fin n) (t : ℕ), π i * ((∑ j ∈ s, (P^t) i j) - ∑ j ∈ s, π j)^2 ≤ r^t := by sorry
end OMA.S_mo_292419
