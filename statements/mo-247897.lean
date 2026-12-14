import Mathlib
/-! # Relationship between weight of spanning tree in a tree metric approximation and the original metric
https://mathoverflow.net/questions/247897 -/
namespace OMA.S_mo_247897
open Finset
/-- Cost in parent-before-child order; index zero is the root. -/
def cost {n : ℕ} (d : Fin n → Fin n → ℝ) (e : Equiv.Perm (Fin n)) (p : Fin n → Fin n) := ∑ i : Fin n, if i.val = 0 then 0 else d (e i) (e (p i))
abbrev tree4 (d : Fin 5 → Fin 5 → ℕ) (a b c x : Fin 5) (p : Fin 2) (q : Fin 3) := d a b + d c (![a,b] p) + d x (![a,b,c] q)
abbrev sum4 (d : Fin 5 → Fin 5 → ℕ) (a b c x : Fin 5) := d a b + d a c + d a x + d b c + d b x + d c x
abbrev distinct4 (a b c x : Fin 5) := a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x
abbrev mst4 (d : Fin 5 → Fin 5 → ℕ) (s : Finset (Fin 5)) (m : ℕ) := (∃ a b c x p q, distinct4 a b c x ∧ {a,b,c,x} = s ∧ tree4 d a b c x p q = m) ∧ ∀ a b c x p q, distinct4 a b c x → {a,b,c,x} = s → m ≤ tree4 d a b c x p q
abbrev greedy (d : Fin 5 → Fin 5 → ℕ) (a b c x : Fin 5) := (∀ i j, d i j ≤ d a b) ∧ (∀ i, i ≠ a → i ≠ b → d a i + d b i ≤ d a c + d b c) ∧ (∀ i, i ≠ a → i ≠ b → i ≠ c → d a i + d b i + d c i ≤ d a x + d b x + d c x)
theorem main : (∀ (n : ℕ) (d D : Fin n → Fin n → ℝ) (K δ m : ℝ), (∀ i j, 0 ≤ D i j) → (∀ i j, D i j = D j i) → (∀ i j, d i j ≤ K * D i j) → 0 ≤ K → (∀ i j, i ≠ j → δ ≤ d i j) → (∃ e p, (∀ i : Fin n, i.val ≠ 0 → p i < i) ∧ cost d e p = m) → (∀ e p, (∀ i : Fin n, i.val ≠ 0 → p i < i) → m ≤ cost d e p) → ((n-1 : ℕ) : ℝ) * δ ≤ m ∧ m ≤ K * (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), D i j)) ∧ (∃ d : Fin 5 → Fin 5 → ℕ, (∀ i j, (d i j = 0 ↔ i = j) ∧ d i j = d j i) ∧ (∀ i j k, d i k ≤ max (d i j) (d j k)) ∧ ∃ s t : Finset (Fin 5), ∃ m l : ℕ, mst4 d s m ∧ mst4 d t l ∧ l < m ∧ (∀ u h, mst4 d u h → h ≤ m) ∧ ∃ a b c x A B C X, distinct4 a b c x ∧ distinct4 A B C X ∧ {a,b,c,x} = s ∧ {A,B,C,X} = t ∧ greedy d A B C X ∧ sum4 d a b c x < sum4 d A B C X) := by sorry
end OMA.S_mo_247897
