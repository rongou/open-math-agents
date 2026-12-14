import OMAReductions.R_oeis_a351064_R1

/-!
Reduce the mixed-exponent tail to a bounded finite range and a fixed-exponent
mixed Waring problem. The cutoff follows the last missing value for the fixed
exponents in an exact search through one million; it is not a proof of H2.
Source: https://oeis.org/A351064
-/
namespace OMA.R_oeis_a351064_R1_H2_R1

open OMA.S_oeis_a351064

def H1 : Prop :=
  ∀ n : ℕ, 71 < n → n < 40335 → ∃ m : ℕ, m < 5 ∧ HasRepresentation n m

def H2 : Prop :=
  ∀ n : ℕ, 40335 ≤ n → ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5

theorem main : H1 → H2 → OMA.R_oeis_a351064_R1.H2 := by
  intro finite mixed n hn
  by_cases h : n < 40335
  · exact finite n hn h
  · obtain ⟨a, b, c, d, ha, hb, hc, hd, eq⟩ := mixed n (by omega)
    refine ⟨4, by decide, {2, 3, 4, 5},
      (fun e => if e = 2 then a else if e = 3 then b else if e = 4 then c else d), ?_, ?_, ?_⟩
    · decide
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp_all
    · simpa [Finset.sum_insert, Nat.add_assoc] using eq.symm

end OMA.R_oeis_a351064_R1_H2_R1
