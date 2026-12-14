import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R2_H2_R1

open scoped Classical

-- Uniform bound on the number of reachable primes for admissible exact products.
def H1 : Prop :=
  ∃ k : ℕ, ∀ a : ℕ,
    let reach := fun p : ℕ => ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2 ^ a + 1 ∧
      Relation.ReflTransGen (fun q r : ℕ => r.Prime ∧ 3 < r ∧ r ∣ q + 1) t p
    let C := (Finset.Icc 5 (2 ^ a + 1)).filter reach
    ((a.Prime ∧ 269 ≤ a ∧ a ∉ ({271, 283, 293, 311, 331, 337, 367, 373, 397, 419, 421, 433, 439, 449, 461, 479, 499, 509, 541, 557, 569, 577, 587} : Finset ℕ)) ∨
     (a % 16 = 8 ∧ ((a / 8).Prime ∨ ∃ r : ℕ, r.Prime ∧ a / 8 = r ^ 2) ∧
      ∀ r ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 67, 89, 97, 101, 103, 107, 113, 131} : Finset ℕ), ¬ r ∣ a / 8)) →
    14 ≤ a → (∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ)) →
    (2 ^ a + 1) * 2 ^ 15 * (∏ p ∈ C, (p + 1)) = 2 ^ (a + 1) * 19683 * (∏ p ∈ C, p) → C.card ≤ k

-- Bounded-length products of odd-prime factors have only finitely many
-- hits on this sequence approaching a rational with even denominator.
def H2 : Prop :=
  ∀ k : ℕ, {a : ℕ | ∃ P : Finset ℕ, P.card ≤ k ∧
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
    (2 ^ a + 1) * 2 ^ 15 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 19683 * (∏ p ∈ P, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R2.H2 := by
  rintro ⟨k, hk⟩ hfinite
  apply (hfinite k).subset
  intro a ha
  obtain ⟨hs, ha14, hg, he⟩ := ha
  exact ⟨_, hk a hs ha14 hg he, fun p hp => ⟨(hg p hp).1, (hg p hp).2.1⟩, he⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R2_H2_R1
