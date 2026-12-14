import Mathlib
/-! # Behavior of eigenspaces of adjacency matrices of random graphs
https://mathoverflow.net/questions/142829

An example for the question about concentration: on a fixed four-cycle plus n disjoint pairs, toss one fair coin to include all pair edges or none. A is adjacency acting on real vertex functions; the four-cycle is K₂,₂. The two extreme eigenlines are deterministic, while deviation from the mean has operator norm at least 1/2 for every outcome. -/
namespace OMA.S_mo_142829
abbrev V (n : ℕ) := (Bool × Bool) ⊕ (Fin n × Bool)
def A (n : ℕ) (b : Bool) (x : V n → ℝ) : V n → ℝ
 | .inl (s, _) => x (.inl (!s, false)) + x (.inl (!s, true))
 | .inr (i, t) => if b then x (.inr (i, !t)) else 0
def u (n : ℕ) (sign : ℝ) : V n → ℝ
 | .inl (false, _) => 1
 | .inl (true, _) => sign
 | .inr _ => 0

theorem main : ∀ (n : ℕ) (_ : 0 < n) (b : Bool),
 (∀ s : ℝ, (s = 1 ∨ s = -1) → A n b (u n s) = (2*s) • u n s) ∧
 (∀ (r : ℝ) (x : V n → ℝ), 1 < |r| → x ≠ 0 → A n b x = r • x →
   ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ r = 2*s ∧ ∃ c : ℝ, x = c • u n s) ∧
 (∃ x : V n → ℝ, (∑ v, (x v)^2) = 1 ∧
  1/4 ≤ ∑ v, (A n b x v - (A n false x v + A n true x v)/2)^2) := by sorry
end OMA.S_mo_142829
