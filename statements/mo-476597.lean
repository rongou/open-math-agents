import Mathlib.Topology.Constructions

/-!
# Continuous diagonalization functions on Baire space $\mathbb{N}^{\mathbb{N}}$

Source: https://mathoverflow.net/questions/476597 (question body, opening paragraph).
Credit: @yhay81

The question states as a well-known fact that there exists a (computable, hence continuous)
diagonalization function on Baire space $\mathbb{B} = \mathbb{N}^{\mathbb{N}}$, i.e., a
function $h : \mathbb{B}^{\mathbb{N}} \to \mathbb{B}$ such that for every sequence
$(r_i)_{i \in \mathbb{N}}$ in $\mathbb{B}$, $h((r_i)) \ne r_i$ for all $i \in \mathbb{N}$.
Here we equip `ℕ` with the discrete topology (the default `TopologicalSpace ℕ` in Mathlib)
and `ℕ → ℕ` and `ℕ → (ℕ → ℕ)` with the product topology, and state the existence of a
continuous diagonalization function `h : (ℕ → ℕ → ℕ) → (ℕ → ℕ)`.

Not stated here: computability of $h$, Kleene's $\mathcal{O}$, and the main question on
enumerating all computable elements of $\mathbb{B}$ along a path in $\mathcal{O}$.
-/

namespace OMA.S_mo_476597

theorem main :
    ∃ h : (ℕ → ℕ → ℕ) → (ℕ → ℕ),
      Continuous h ∧ ∀ (r : ℕ → ℕ → ℕ) (i : ℕ), h r ≠ r i := by
  sorry

end OMA.S_mo_476597
