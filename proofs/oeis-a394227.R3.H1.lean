import OMAReductions.R_oeis_a394227_R3
import Mathlib

/-!
# Certified 66-Digit Word-Length Witness for `OMA.R_oeis_a394227_R3.H1` (`L₀ ≤ 65`)

Discharges `OMA.R_oeis_a394227_R3.H1` using the 66-digit spacious integer
`223332222263233222262232626322222222336226232236222262323326222336`
(`stem66.length = 49`, `cap66.length = 17`, `(stem66 ++ cap66).length = 66 > L₀`).
-/

private def stem66 : List ℕ :=
  [6, 3, 3, 2, 2, 2, 6, 2, 3, 3, 2, 3, 2, 6, 2, 2, 2, 2, 6, 3, 2, 2,
   3, 2, 6, 2, 2, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 6, 2, 6, 2, 3,
   2, 2, 6, 2, 2]

private def cap66 : List ℕ :=
  [2, 2, 3, 3, 2, 3, 6, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2]

private lemma hd2_66 : 2 ^ stem66.length ∣ Nat.ofDigits 10 stem66 := by
  decide +kernel

private lemma hd3_66 :
    3 ^ (cap66.length + stem66.count 6 + cap66.count 6) ∣
      (Nat.ofDigits 10 stem66 + 10 ^ stem66.length * Nat.ofDigits 10 cap66) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a394227_R3.H1 := by
  intro L₀ hle
  have hlen66 : (stem66 ++ cap66).length = 66 := by decide
  refine ⟨stem66, cap66, by omega, by decide, by decide, by decide, hd2_66, hd3_66⟩
