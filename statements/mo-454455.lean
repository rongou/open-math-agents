import Mathlib
/-! # Comparison of model-theoretic and axiomatic approaches to NSA
https://mathoverflow.net/questions/454455

We isolate the real-set fragment of transfer and countable saturation. Besides the
standard-points example, a punctured standard accumulation point of an internal
set has an infinitely close, distinct witness in the set. On the axiomatic side
this last assertion is a single instance of countable idealisation.
-/
namespace OMA.S_mo_454455
structure Extension (H : Type) where
  std : ℝ ↪ H
  internal : Set H → Prop
  star : Set ℝ → Set H
  starInternal : ∀ s, internal (star s)
  transferMem : ∀ x s, std x ∈ star s ↔ x ∈ s
  interInternal : ∀ a b, internal a → internal b → internal (a ∩ b)
  saturation : ∀ f : ℕ → Set H, (∀ n, internal (f n)) →
    (∀ k, ∃ x, ∀ n ≤ k, x ∈ f n) → ∃ x, ∀ n, x ∈ f n

def punctured (p : ℝ) (n : ℕ) : Set ℝ := {x | x ≠ p ∧ dist x p < 1 / ((n : ℝ) + 1)}

theorem main : ∀ (H : Type) (E : Extension H) (A : Set H), E.internal A →
    (A ⊆ Set.range E.std → A.Finite) ∧
    (∀ p : ℝ, (∀ n, ∃ x ∈ punctured p n, E.std x ∈ A) →
      ∃ y ∈ A, y ≠ E.std p ∧ ∀ n, y ∈ E.star (punctured p n)) := by sorry
end OMA.S_mo_454455
