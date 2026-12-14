import OMAStatements.S_mo_302507
import Mathlib

namespace OMA.R_mo_302507_R1

def H1 : Prop :=
  ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n

def H2 : Prop :=
  ∀ m : ℕ, (∀ p ∈ m.primeFactors, p % 3 ≠ 2) → ∃ t w : ℕ, m = 3 * t ^ 2 + w ^ 2

def H3 : Prop :=
  ∀ m : ℕ, Squarefree m → m % 8 = 7 → (∃ p ∈ m.primeFactors, p % 3 = 2) →
    ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)

lemma scale_rep {m : ℕ} (c : ℕ)
    (h : ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)) :
    ∃ x y z w : ℕ, c ^ 2 * m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  obtain ⟨x, y, z, w, hm, r, hr⟩ := h
  refine ⟨c * x, c * y, c * z, c * w, by rw [hm]; ring, c ^ 2 * r, ?_⟩
  have e : (c * x) ^ 4 + 1680 * (c * y) ^ 3 * (c * z) = c ^ 4 * (x ^ 4 + 1680 * y ^ 3 * z) := by
    ring
  rw [e, hr]
  ring

lemma diagonal_rep (t w : ℕ) :
    ∃ x y z v : ℕ, 3 * t ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + v ^ 2 ∧
      IsSquare (x ^ 4 + 1680 * y ^ 3 * z) :=
  ⟨t, t, t, w, by ring, 41 * t ^ 2, by ring⟩

lemma odd_sq_mod_eight {s : ℕ} (hs : s % 2 = 1) : s ^ 2 % 8 = 1 := by
  have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]

lemma squarefree_part_rep (h2 : H2) (h3 : H3) (b : ℕ) :
    ∃ x y z w : ℕ, 8 * b + 7 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  obtain ⟨q, s, hsq, hq⟩ := Nat.sq_mul_squarefree (8 * b + 7)
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k := ⟨s / 2, by omega⟩
    have e : (2 * k) ^ 2 * q = 2 * (2 * (k ^ 2 * q)) := by ring
    omega
  have hq8 : q % 8 = 7 := by
    have e : (s ^ 2 * q) % 8 = 7 := by rw [hsq]; omega
    rw [Nat.mul_mod, odd_sq_mod_eight hs, one_mul, Nat.mod_mod] at e
    exact e
  have hrep : ∃ x y z w : ℕ, q = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
    by_cases hp : ∃ p ∈ q.primeFactors, p % 3 = 2
    · exact h3 q hq hq8 hp
    · push Not at hp
      obtain ⟨t, w, htw⟩ := h2 q hp
      rw [htw]
      exact diagonal_rep t w
  rw [← hsq]
  exact scale_rep s hrep

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_302507.main := by
  intro h1 h2 h3 n
  by_cases hn : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)
  · obtain ⟨x, y, z, h⟩ := h1 n hn
    exact ⟨x, y, 0, z, by rw [← h]; ring, x ^ 2, by ring⟩
  · push Not at hn
    obtain ⟨a, b, rfl⟩ := hn
    have h4 : (4 : ℕ) ^ a = (2 ^ a) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4]
    exact scale_rep (2 ^ a) (squarefree_part_rep h2 h3 b)

end OMA.R_mo_302507_R1
