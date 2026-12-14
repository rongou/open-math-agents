import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1

import Mathlib.Tactic

/-!
Reduction of the step `R1.H1.R2.H1.R1.H1` (`4 * sum_{n < 2^(m-2)} g n <= A(m)`):
the range `[1, 2^(m-2))` is cut at `2^(m-3)`; each part is asked to carry an
eighth of the cumulative 2-group count. `main` is the `Ico` split plus `omega`.

Numerics (OEIS A000001, n <= 2047): both eighth-bounds hold for m = 8..11 with
growing margin (m = 11: 8 * lower = 56096 <= A(11) = 49497920263, 8 * upper =
686336). Neither alone gives the step.
-/

open Filter
open scoped BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1_H1_R1

open Erdos1160

/-- Orders below `2^(m-3)` carry at most an eighth of the cumulative count. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    8 * (∑ n ∈ Finset.Ico 1 (2 ^ (m - 3)), g n) ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- Orders in `[2^(m-3), 2^(m-2))` carry at most an eighth of it. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    8 * (∑ n ∈ Finset.Ico (2 ^ (m - 3)) (2 ^ (m - 2)), g n)
      ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- The range `[1, 2^(m-2))` splits at `2^(m-3)`. -/
lemma range_split (m : ℕ) :
    (∑ n ∈ Finset.Ico 1 (2 ^ (m - 2)), g n)
      = (∑ n ∈ Finset.Ico 1 (2 ^ (m - 3)), g n)
        + (∑ n ∈ Finset.Ico (2 ^ (m - 3)) (2 ^ (m - 2)), g n) := by
  have h1 : 1 ≤ 2 ^ (m - 3) := Nat.one_le_two_pow
  have h2 : 2 ^ (m - 3) ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← Finset.sum_Ico_consecutive (fun n => g n) h1 h2]

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1.H1
  filter_upwards [h1, h2] with m hm1 hm2
  rw [range_split m]
  omega

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H1_R1_H1_R1
