import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1
import Mathlib

/-! Exclude block 23 of the accepted public H4.R1.H2 frontier. -/

namespace PublicH4Block23

open scoped BigOperators

open private TernarySound.Refuted from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch0 :
    TernarySound.Refuted 12 8 88 (51804228916492250543753669986222080, 32341524454474235220659317328513195, [131071, 16381, 9343, 257, 71, 61, 47], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch1 :
    TernarySound.Refuted 12 8 88 (42204763646077792984498534361333760, 26348505816100603944180359364700235, [106783, 16381, 9343, 257, 61], 106783, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch2 :
    TernarySound.Refuted 12 8 88 (52012938421344435169311461600133120, 32471830334090577295292338202921465, [131071, 16447, 9343, 8191, 71, 61, 47], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch3 :
    TernarySound.Refuted 12 8 88 (42374798708990815468748131679600640, 26454665475697859292468980554985945, [106783, 16447, 9343, 8191, 61], 106783, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch4 :
    TernarySound.Refuted 12 8 88 (24126169014229586694635520, 15063068942317646789285945, [9343, 8191, 257, 71, 61, 47], 9343, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(52012938421344435169311461600133120, 32471830334090577295292338202921465, [131071, 16447, 9343, 8191, 71, 61, 47], 131071, 6),
        (42374798708990815468748131679600640, 26454665475697859292468980554985945, [106783, 16447, 9343, 8191, 61], 106783, 6),
        (51804228916492250543753669986222080, 32341524454474235220659317328513195, [131071, 16381, 9343, 257, 71, 61, 47], 131071, 6),
        (42204763646077792984498534361333760, 26348505816100603944180359364700235, [106783, 16381, 9343, 257, 61], 106783, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact branch2
    · exact branch3
    · exact branch0
    · exact branch1
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch5 :
    TernarySound.Refuted 12 8 88 (2581995827721488302080, 1612230433727672780615, [8191, 257, 73, 71, 61, 47], 8191, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(24126169014229586694635520, 15063068942317646789285945, [9343, 8191, 257, 71, 61, 47], 9343, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch4
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch6 :
    TernarySound.Refuted 12 8 88 (315185037563658240, 196829499905710265, [257, 73, 71, 61, 47], 257, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(2581995827721488302080, 1612230433727672780615, [8191, 257, 73, 71, 61, 47], 8191, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch5
  · decide +kernel


theorem excluded :
    ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
      ∀ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
      T.filter (· ≤ 257) = ({5,11,19,31,37,43,47,61,71,73,257} : Finset ℕ) → False := by
  intro p prime high mod3 far T allowed balance window
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine branch6 T steps gap ?_
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (315185037563658240 : ℚ) / 196829499905710265 =
      ∏ r ∈ T.filter (· ≤ 257), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([257,73,71,61,47] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 257)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 257), ¬ t ∣ r+1)
    have tops :
        ([257,73,71,61,47] : List ℕ).toFinset =
          (T.filter (· ≤ 257)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 257), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · change 6 ≤ ∑ r ∈ T.filter (· ≤ 257), (r+1).factorization 3
    have spent : (∑ r ∈ T.filter (· ≤ 257), (r+1).factorization 3) = 6 := by
      rw [window]
      decide +kernel
    rw [spent]

end PublicH4Block23

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1.H1 := PublicH4Block23.excluded
