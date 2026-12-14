import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1

/-! Partition the seven archived windows of the second hypothesis. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1
open scoped BigOperators

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(1531, {5,11,19,31,37,43,47,61,73,127,191,383,563,1531}), (6121, {5,11,19,31,37,43,47,61,73,127,281,383,761,1123,1531,1951,3061,6121}), (9343, {5,11,19,31,37,43,47,61,73,127,257,383,563,1531,3061,4111,6121,8191,8221,9007,9343})} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(6007, {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,6007})} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(127, {5,11,19,31,37,43,47,61,71,127})} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(751, {5,11,19,31,37,43,47,61,73,127,191,487,751}), (6091, {5,11,19,31,37,43,47,61,73,127,257,383,751,1523,1531,3061,4111,6091})} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H2 := by
  intro g1 g2 g3 g4 p prime high residue far T allowed balance W member fixed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2 p prime high residue far T allowed balance (6007, {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,6007}) (by decide +kernel) fixed
  · exact g3 p prime high residue far T allowed balance (127, {5,11,19,31,37,43,47,61,71,127}) (by decide +kernel) fixed
  · exact g4 p prime high residue far T allowed balance (751, {5,11,19,31,37,43,47,61,73,127,191,487,751}) (by decide +kernel) fixed
  · exact g4 p prime high residue far T allowed balance (6091, {5,11,19,31,37,43,47,61,73,127,257,383,751,1523,1531,3061,4111,6091}) (by decide +kernel) fixed
  · exact g1 p prime high residue far T allowed balance (9343, {5,11,19,31,37,43,47,61,73,127,257,383,563,1531,3061,4111,6121,8191,8221,9007,9343}) (by decide +kernel) fixed
  · exact g1 p prime high residue far T allowed balance (6121, {5,11,19,31,37,43,47,61,73,127,281,383,761,1123,1531,1951,3061,6121}) (by decide +kernel) fixed
  · exact g1 p prime high residue far T allowed balance (1531, {5,11,19,31,37,43,47,61,73,127,191,383,563,1531}) (by decide +kernel) fixed
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1
