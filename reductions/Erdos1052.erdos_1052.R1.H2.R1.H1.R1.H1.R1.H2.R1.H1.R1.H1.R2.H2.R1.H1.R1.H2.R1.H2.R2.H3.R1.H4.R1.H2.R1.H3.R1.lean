import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1

/-! Partition the twelve archived windows of the third hypothesis. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H3_R1
open scoped BigOperators

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(1951, {5,11,19,31,37,43,47,61,73,127,191,383,751,1523,1951}), (131071, {5,11,19,31,37,43,47,61,73,127,257,383,751,1523,1531,3061,4111,6007,6121,8191,12241,16381,32887,131071}), (4127, {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,4127})} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(1951, {5,11,19,31,37,43,47,61,73,127,191,383,751,1951})} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(6007, {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6007})} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(281, {5,11,19,31,37,43,47,61,73,127,191,281}), (1523, {5,11,19,31,37,43,47,61,73,127,191,383,1523}), (9343, {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,6143,8191,9343}), (1031, {5,11,19,31,37,43,47,61,73,127,191,383,1031}), (191, {5,11,19,31,37,43,53,61,73,127,191}), (283, {5,11,19,31,37,43,47,61,71,73,283}), (6007, {5,11,19,31,37,43,47,61,73,127,257,383,751,1531,1951,3061,6007})} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1.H3 := by
  intro g1 g2 g3 g4 p prime high residue far T allowed balance W member fixed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2 p prime high residue far T allowed balance (1951, {5,11,19,31,37,43,47,61,73,127,191,383,751,1951}) (by decide +kernel) fixed
  · exact g3 p prime high residue far T allowed balance (6007, {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6007}) (by decide +kernel) fixed
  · exact g4 p prime high residue far T allowed balance (281, {5,11,19,31,37,43,47,61,73,127,191,281}) (by decide +kernel) fixed
  · exact g4 p prime high residue far T allowed balance (1523, {5,11,19,31,37,43,47,61,73,127,191,383,1523}) (by decide +kernel) fixed
  · exact g4 p prime high residue far T allowed balance (9343, {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,6143,8191,9343}) (by decide +kernel) fixed
  · exact g4 p prime high residue far T allowed balance (1031, {5,11,19,31,37,43,47,61,73,127,191,383,1031}) (by decide +kernel) fixed
  · exact g4 p prime high residue far T allowed balance (191, {5,11,19,31,37,43,53,61,73,127,191}) (by decide +kernel) fixed
  · exact g4 p prime high residue far T allowed balance (283, {5,11,19,31,37,43,47,61,71,73,283}) (by decide +kernel) fixed
  · exact g4 p prime high residue far T allowed balance (6007, {5,11,19,31,37,43,47,61,73,127,257,383,751,1531,1951,3061,6007}) (by decide +kernel) fixed
  · exact g1 p prime high residue far T allowed balance (4127, {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,4127}) (by decide +kernel) fixed
  · exact g1 p prime high residue far T allowed balance (131071, {5,11,19,31,37,43,47,61,73,127,257,383,751,1523,1531,3061,4111,6007,6121,8191,12241,16381,32887,131071}) (by decide +kernel) fixed
  · exact g1 p prime high residue far T allowed balance (1951, {5,11,19,31,37,43,47,61,73,127,191,383,751,1523,1951}) (by decide +kernel) fixed
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H3_R1
