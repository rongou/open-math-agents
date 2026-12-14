import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1
import Mathlib

/-! Exclude block 1170 of the accepted public H4.R1.H4 frontier. -/

namespace PublicH4Block1170

open scoped BigOperators

open private TernarySound.Refuted from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch0 :
    TernarySound.Refuted 12 8 88 (2437638855090278079911117794799785021284006722499686087597269532261084037120, 1521806006763563326144408022838478796186777605104565603323193398654714071605, [4194271, 1048573, 1048447, 15583, 9007, 6277, 6091, 191], 4194271, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch1 :
    TernarySound.Refuted 12 8 88 (8892383149437399370236799948228884316846817280, 5551584191961336453866786518324087934490761515, [18013, 8191, 6277, 6091, 487, 191], 18013, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch2 :
    TernarySound.Refuted 12 8 88 (7692844398847142876971815831753021716095303680, 4802661214863349023516689852608908137632239865, [15583, 9007, 8191, 6277, 6091, 191], 15583, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(2437638855090278079911117794799785021284006722499686087597269532261084037120, 1521806006763563326144408022838478796186777605104565603323193398654714071605, [4194271, 1048573, 1048447, 15583, 9007, 6277, 6091, 191], 4194271, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch0
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch3 :
    TernarySound.Refuted 12 8 88 (27034513041618021952036440561737481780941386719292293120, 16877527884307970307800228413514633841890213144674928305, [131071, 18013, 15583, 9343, 8191, 6091, 191, 43], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch4 :
    TernarySound.Refuted 12 8 88 (206256965954727340332309269422435621497660726312960, 128766301350473943952516028820369371118631986821455, [18013, 15583, 9343, 8191, 6091, 191, 43], 18013, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(27034513041618021952036440561737481780941386719292293120, 16877527884307970307800228413514633841890213144674928305, [131071, 18013, 15583, 9343, 8191, 6091, 191, 43], 131071, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch3
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch5 :
    TernarySound.Refuted 12 8 88 (11449814919214352188981307284469613716979056640, 7148520587935043799062678555508209133327707035, [15583, 9343, 9007, 8191, 6091, 191, 43], 15583, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(206256965954727340332309269422435621497660726312960, 128766301350473943952516028820369371118631986821455, [18013, 15583, 9343, 8191, 6091, 191, 43], 18013, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch4
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch6 :
    TernarySound.Refuted 12 8 88 (1225365466525508581868718673423545988546560, 765120473930754982239396184898663077526245, [15583, 9007, 8191, 6091, 191, 73, 43], 15583, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch7 :
    TernarySound.Refuted 12 8 88 (8728875913384348109323188547092480, 5451281258919982114913825393134645, [8191, 6091, 563, 487, 191, 73, 43], 8191, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1225365466525508581868718673423545988546560, 765120473930754982239396184898663077526245, [15583, 9007, 8191, 6091, 191, 73, 43], 15583, 6),
        (11449814919214352188981307284469613716979056640, 7148520587935043799062678555508209133327707035, [15583, 9343, 9007, 8191, 6091, 191, 43], 15583, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch6
    · exact branch5
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch8 :
    TernarySound.Refuted 12 8 88 (1065536610520550306313865789440, 665520847139541217789503771595, [6091, 563, 487, 191, 73, 43], 6091, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(8728875913384348109323188547092480, 5451281258919982114913825393134645, [8191, 6091, 563, 487, 191, 73, 43], 8191, 6),
        (8892383149437399370236799948228884316846817280, 5551584191961336453866786518324087934490761515, [18013, 8191, 6277, 6091, 487, 191], 18013, 6),
        (7692844398847142876971815831753021716095303680, 4802661214863349023516689852608908137632239865, [15583, 9007, 8191, 6277, 6091, 191], 15583, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch7
    · exact branch1
    · exact branch2
  · decide +kernel


theorem excluded :
    ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
      ∀ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
      T.filter (· ≤ 6091) = ({5,11,19,31,37,43,47,61,73,127,191,487,563,1523,6091} : Finset ℕ) → False := by
  intro p prime high mod3 far T allowed balance window
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine branch8 T steps gap ?_
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (1065536610520550306313865789440 : ℚ) / 665520847139541217789503771595 =
      ∏ r ∈ T.filter (· ≤ 6091), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([6091,563,487,191,73,43] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 6091)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 6091), ¬ t ∣ r+1)
    have tops :
        ([6091,563,487,191,73,43] : List ℕ).toFinset =
          (T.filter (· ≤ 6091)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 6091), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · change 6 ≤ ∑ r ∈ T.filter (· ≤ 6091), (r+1).factorization 3
    have spent : (∑ r ∈ T.filter (· ≤ 6091), (r+1).factorization 3) = 6 := by
      rw [window]
      decide +kernel
    rw [spent]

end PublicH4Block1170

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H1 := PublicH4Block1170.excluded
