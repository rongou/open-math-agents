import OMAStatements.S_oeis_a332088

-- Problem: OEIS A332088, the terms below 1000.
-- Proof: a finite check, split into blocks of 100; norm_num decides primality of p and T p.

namespace OMA.P_oeis_a332088

open OMA.S_oeis_a332088

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma r0 : ∀ p : ℕ, 0 ≤ p → p < 100 →
    (p.Prime ∧ (T p).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) := by
  intro p h1 h2
  interval_cases p <;> norm_num [T]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma r1 : ∀ p : ℕ, 100 ≤ p → p < 200 →
    (p.Prime ∧ (T p).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) := by
  intro p h1 h2
  interval_cases p <;> norm_num [T]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma r2 : ∀ p : ℕ, 200 ≤ p → p < 300 →
    (p.Prime ∧ (T p).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) := by
  intro p h1 h2
  interval_cases p <;> norm_num [T]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma r3 : ∀ p : ℕ, 300 ≤ p → p < 400 →
    (p.Prime ∧ (T p).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) := by
  intro p h1 h2
  interval_cases p <;> norm_num [T]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma r4 : ∀ p : ℕ, 400 ≤ p → p < 500 →
    (p.Prime ∧ (T p).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) := by
  intro p h1 h2
  interval_cases p <;> norm_num [T]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma r5 : ∀ p : ℕ, 500 ≤ p → p < 600 →
    (p.Prime ∧ (T p).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) := by
  intro p h1 h2
  interval_cases p <;> norm_num [T]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma r6 : ∀ p : ℕ, 600 ≤ p → p < 700 →
    (p.Prime ∧ (T p).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) := by
  intro p h1 h2
  interval_cases p <;> norm_num [T]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma r7 : ∀ p : ℕ, 700 ≤ p → p < 800 →
    (p.Prime ∧ (T p).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) := by
  intro p h1 h2
  interval_cases p <;> norm_num [T]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma r8 : ∀ p : ℕ, 800 ≤ p → p < 900 →
    (p.Prime ∧ (T p).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) := by
  intro p h1 h2
  interval_cases p <;> norm_num [T]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma r9 : ∀ p : ℕ, 900 ≤ p → p < 1000 →
    (p.Prime ∧ (T p).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) := by
  intro p h1 h2
  interval_cases p <;> norm_num [T]

end OMA.P_oeis_a332088

open OMA.P_oeis_a332088 in
theorem OMA.solution : type_of% @OMA.S_oeis_a332088.main := by
  intro p hp
  by_cases h0 : p < 100
  · exact r0 p (by omega) h0
  by_cases h1 : p < 200
  · exact r1 p (by omega) h1
  by_cases h2 : p < 300
  · exact r2 p (by omega) h2
  by_cases h3 : p < 400
  · exact r3 p (by omega) h3
  by_cases h4 : p < 500
  · exact r4 p (by omega) h4
  by_cases h5 : p < 600
  · exact r5 p (by omega) h5
  by_cases h6 : p < 700
  · exact r6 p (by omega) h6
  by_cases h7 : p < 800
  · exact r7 p (by omega) h7
  by_cases h8 : p < 900
  · exact r8 p (by omega) h8
  exact r9 p (by omega) hp
