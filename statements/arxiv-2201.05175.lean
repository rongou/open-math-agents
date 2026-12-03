import Mathlib

/-!
# Parity sector invariance in the symmetric stack model

S. Goldstein, J. L. Lebowitz, and E. R. Speer,
*Stationary States of the One-Dimensional Discrete-Time Facilitated Symmetric
Exclusion Process*, Section 5, parity sector invariance before Section 5.1.
https://arxiv.org/abs/2201.05175

In the high-density state space, no two adjacent stacks are short. Each bond
transfers one particle, from tall to short when their sizes differ in class,
and in either direction between tall stacks. Every permitted update keeps the
configuration in the same parity sector.
-/

namespace OMA.S_arxiv_2201_05175

def Sector (σ : ℤ → ZMod 2) (n : ℤ → ℤ) : Prop :=
  ∀ i, 0 ≤ n i ∧ (2 ≤ n i ∨ 2 ≤ n (i + 1)) ∧ (n i : ZMod 2) = σ i

def Allowed (n j : ℤ → ℤ) : Prop :=
  ∀ i, (j i = 1 ∨ j i = -1) ∧
    (n i ≤ 1 → j i = -1) ∧ (n (i + 1) ≤ 1 → j i = 1)

def update (n j : ℤ → ℤ) (i : ℤ) : ℤ := n i + j (i - 1) - j i

theorem main : ∀ (σ : ℤ → ZMod 2) (n j : ℤ → ℤ),
    Sector σ n → Allowed n j → Sector σ (update n j) := by
  sorry

end OMA.S_arxiv_2201_05175
