import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! The exact initial window of the dense branch with the seven required primes. -/
namespace DenseCoreSeed

open Finset

def core43 : Finset ℕ := {5,11,19,23,31,37,43}

private theorem classify_small :
    (List.range 44).all (fun r ↦ decide
      (r.Prime → 3 < r → r ∉ ({7,17,67,83,331,661} : Finset ℕ) →
        r ∈ core43 ∨ 7 ∣ r + 1 ∨ r = 29)) = true := by
  decide +kernel

theorem exact43 {p : ℕ} {T : Finset ℕ} (prime : p.Prime) (high : 400 < p)
    (residue : p % 3 = 2) (far : 2^128 < p)
    (allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (balance : (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r))
    (mem5 : 5 ∈ T) (mem11 : 11 ∈ T) (mem19 : 19 ∈ T) (mem23 : 23 ∈ T)
    (mem31 : 31 ∈ T) (mem37 : 37 ∈ T) (mem43 : 43 ∈ T) :
    T.filter (· ≤ 43) = core43 := by
  have low : (2:ℕ)^66 < p := lt_of_le_of_lt (by decide) far
  have data := TernaryStructure.extract prime high residue (by decide : 4 ≤ 4) low allowed balance
  obtain ⟨_, closed, unique⟩ := TernarySupport.Data.support data
  ext r
  constructor
  · intro member
    obtain ⟨seen, upper⟩ := mem_filter.mp member
    obtain ⟨rp, r3, good⟩ := allowed r seen
    have listed : r ∈ List.range 44 := List.mem_range.mpr (by omega)
    have cases := of_decide_eq_true (List.all_eq_true.mp classify_small r listed)
    rcases cases rp r3 good with inside | div7 | equal29
    · exact inside
    · have bad : 7 ∈ T :=
        (closed r seen 7 (by decide) (by decide) (by decide) div7).1
      exact ((allowed 7 bad).2.2 (by decide)).elim
    · subst r
      have impossible := unique 5 mem5 19 mem19 29 seen (by decide) (by decide)
      omega
  · intro member
    have small : r ≤ 43 := (by decide : ∀ r ∈ core43, r ≤ 43) r member
    refine mem_filter.mpr ⟨?_, small⟩
    simp only [core43, mem_insert, mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem5
    · exact mem11
    · exact mem19
    · exact mem23
    · exact mem31
    · exact mem37
    · exact mem43

end DenseCoreSeed

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p prime high residue far T allowed balance mem5 mem11 mem19 mem23 mem31 mem37 mem43
  exact DenseCoreSeed.exact43 prime high residue far allowed balance mem5 mem11 mem19 mem23 mem31 mem37 mem43
