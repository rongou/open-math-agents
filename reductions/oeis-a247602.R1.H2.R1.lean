import OMAReductions.R_oeis_a247602_R1
import Mathlib

-- Reduction oeis-a247602.R1.H2.R1 of step oeis-a247602.R1.H2
-- Credit: @PetrouilFan

/-!
# Witness-existence form of the large-interval step

The target hypothesis H2 says: for n >= 12, if no witness lies in the small
logarithmic interval, then a witness lies in the large finite interval.  The
upstream-proved `witness_iff_in_intervals` (parent R1.lean:267) states that an
arbitrary positive witness exists iff a witness lies in the small interval or
in the large interval.  H1 states the witness-existence half as the separable
open core; H2 is the upstream bridge.  The glue converts the core witness into
the disjunction with the bridge, rules out the small-interval branch using the
target's premise, and concludes the large-interval branch.
-/

namespace OMA.R_oeis_a247602_R1_H2_R1

/-- Open core: for every index at least 12 there is a positive witness. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → ∃ m : ℕ, 0 < m ∧ (m * n).primeCounting = (m + n).totient

/-- Upstream-proved bridge (R1.lean:267 `witness_iff_in_intervals`): a positive
witness exists iff a witness lies in the small or in the large interval. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (0 < n → ∃ m : ℕ, 0 < m ∧ (m * n).primeCounting = (m + n).totient) ↔
    (∃ m ∈ Finset.Icc 1 (min (n - 1) (4 * (Nat.log 2 n + 1))),
        (m * n).primeCounting = (m + n).totient) ∨
    (∃ m ∈ Finset.Ico (max n (2 ^ ((n - 1) / 4))) (2 ^ (648 * n ^ 2 + 1)),
        (m * n).primeCounting = (m + n).totient)

theorem main : H1 → H2 → OMA.R_oeis_a247602_R1.H2 := by
  intro hCore hBridge n hn12 hSmall
  have hn : 0 < n := by omega
  have hwit : ∃ m : ℕ, 0 < m ∧ (m * n).primeCounting = (m + n).totient := hCore n hn12
  have hdisj := (hBridge n).mp (fun _ => hwit)
  rcases hdisj with hsmall | hlarge
  · exfalso
    rcases hsmall with ⟨m, hmem, hm⟩
    exact hSmall m hmem hm
  · exact hlarge

end OMA.R_oeis_a247602_R1_H2_R1
