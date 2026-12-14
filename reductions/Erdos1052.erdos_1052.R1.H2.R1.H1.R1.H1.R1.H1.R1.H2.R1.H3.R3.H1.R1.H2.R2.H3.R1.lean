import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2

/-!
# Reduction R1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2.R2.H3

Splits the case 11, 13 in P and 17 not in P by the primes 19 and 31.
H1 (19 not in P) is settled by a short finite search over the successor forest.
H2 (19 in P, 31 not in P) is also finite: an exact search outside Lean closes it with about 285000 nodes.
H3 (19 and 31 both in P) is the part that stays open.
The split was prompted by a partial answer from Gemini about this finite case tree.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H3_R1

open Finset

/-- The prime 19 is absent. -/
def H1 : Prop := ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) →
  (∃ q ∈ P, q < 2^258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
    ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2^(2^t)+1) →
  11 ∈ P → 13 ∈ P → 17 ∉ P → 19 ∉ P →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

/-- The prime 19 is present and 31 is absent. -/
def H2 : Prop := ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) →
  (∃ q ∈ P, q < 2^258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
    ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2^(2^t)+1) →
  11 ∈ P → 13 ∈ P → 17 ∉ P → 19 ∈ P → 31 ∉ P →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

/-- Both 19 and 31 are present. -/
def H3 : Prop := ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) →
  (∃ q ∈ P, q < 2^258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
    ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2^(2^t)+1) →
  11 ∈ P → 13 ∈ P → 17 ∉ P → 19 ∈ P → 31 ∈ P →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2.H3 := by
  intro first second third P hP base dvd seed h11 h13 h17 prem
  by_cases h19 : 19 ∈ P
  · by_cases h31 : 31 ∈ P
    · exact third P hP base dvd seed h11 h13 h17 h19 h31 prem
    · exact second P hP base dvd seed h11 h13 h17 h19 h31 prem
  · exact first P hP base dvd seed h11 h13 h17 h19 prem

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H3_R1
