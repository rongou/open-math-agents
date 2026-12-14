import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1
import Mathlib

/-! Split the accepted H3 into blocks 20, 843 and the other six rows. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    T.filter (· ≤ 751) = {5,11,19,31,37,43,47,61,71,73,487,751} → False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    T.filter (· ≤ 6143) = {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143} → False

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    ∀ w ∈ ([
      (487,{5,11,19,31,37,43,47,61,73,127,281,383,487}),
      (1951,{5,11,19,31,37,43,47,61,73,127,257,383,563,1531,1951}),
      (5503,{5,11,19,31,37,43,47,61,73,127,191,383,751,1523,5503}),
      (2063,{5,11,19,31,37,43,47,61,73,127,191,383,751,1531,2063}),
      (6121,{5,11,19,31,37,43,47,61,73,127,191,383,761,1531,3061,6121}),
      (6091,{5,11,19,31,37,43,47,61,73,127,191,383,751,1523,6091})
    ] : List (ℕ × Finset ℕ)), T.filter (· ≤ w.1) ≠ w.2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H3 := by
  intro block heavy rest p prime high residue far T allowed balance w member
  let oldRows : List (ℕ × Finset ℕ) := [
      (6143,{5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143}),
      (487,{5,11,19,31,37,43,47,61,73,127,281,383,487}),
      (1951,{5,11,19,31,37,43,47,61,73,127,257,383,563,1531,1951}),
      (5503,{5,11,19,31,37,43,47,61,73,127,191,383,751,1523,5503}),
      (2063,{5,11,19,31,37,43,47,61,73,127,191,383,751,1531,2063}),
      (6121,{5,11,19,31,37,43,47,61,73,127,191,383,761,1531,3061,6121}),
      (6091,{5,11,19,31,37,43,47,61,73,127,191,383,751,1523,6091}),
      (751,{5,11,19,31,37,43,47,61,71,73,487,751})
    ]
  let first : ℕ × Finset ℕ := (751,{5,11,19,31,37,43,47,61,71,73,487,751})
  let second : ℕ × Finset ℕ := (6143,{5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143})
  let others : List (ℕ × Finset ℕ) := [
      (487,{5,11,19,31,37,43,47,61,73,127,281,383,487}),
      (1951,{5,11,19,31,37,43,47,61,73,127,257,383,563,1531,1951}),
      (5503,{5,11,19,31,37,43,47,61,73,127,191,383,751,1523,5503}),
      (2063,{5,11,19,31,37,43,47,61,73,127,191,383,751,1531,2063}),
      (6121,{5,11,19,31,37,43,47,61,73,127,191,383,761,1531,3061,6121}),
      (6091,{5,11,19,31,37,43,47,61,73,127,191,383,751,1523,6091})
    ]
  have partition :
      oldRows.toFinset = ([first,second] ++ others).toFinset ∧
      ([first,second] ++ others).Nodup := by
    dsimp only [oldRows, first, second, others]
    decide +kernel
  change w ∈ oldRows at member
  have listed := List.mem_toFinset.mpr member
  rw [partition.1] at listed
  have cases := List.mem_toFinset.mp listed
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at cases
  rcases cases with (firstRow | secondRow) | otherRow
  · subst w
    exact block p prime high residue far T allowed balance
  · subst w
    exact heavy p prime high residue far T allowed balance
  · exact rest p prime high residue far T allowed balance w otherRow

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1
