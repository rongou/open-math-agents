import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1

import Mathlib.Tactic

/-!
First reduction of the three-order step `R1.H1.R2.H2.R1.H1`,
`4 * sum_{n in the three dominant orders} g n <= A(m)` eventually.

The three orders divisible by `2^(m-3)` inside the window are `3 * 2^(m-2)`,
`5 * 2^(m-3)`, `7 * 2^(m-3)`. They are split by divisibility by `2^(m-2)`:

* `H1`: the single dominant order `3 * 2^(m-2)` carries at most a twenty-fourth
  of the cumulative 2-group count;
* `H2`: the other two orders `5 * 2^(m-3)`, `7 * 2^(m-3)` carry at most a
  twenty-fourth of it.

With `24 * part <= A(m)` for both parts, the step follows from `4 * (a + b) <= A(m)`
by additivity (proved in main). Numerics with OEIS A000001 (n <= 2047): the
dominant order first holds at `m = 11`
(`24 * g(1536) = 9807385488 <= A(11) = 49497920263`), the other two first hold
at `m = 10` (`24 * (g(640) + g(896)) = 981360 <= A(10) = 10552974`), and both
hold at `m = 11` with a wide margin.
-/

open Filter
open scoped BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H1_R1

open Erdos1160

/-- The single dominant order `3 * 2^(m-2)` carries at most a twenty-fourth of the count. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    24 * (∑ n ∈ ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => 2 ^ (m - 3) ∣ n)).filter
        (fun n => 2 ^ (m - 2) ∣ n), g n)
      ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- The other two dominant orders `5 * 2^(m-3)`, `7 * 2^(m-3)` carry at most a twenty-fourth. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    24 * (∑ n ∈ ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => 2 ^ (m - 3) ∣ n)).filter
        (fun n => ¬ (2 ^ (m - 2) ∣ n)), g n)
      ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- The three-order sum splits into the dominant order and the other two. -/
lemma dominant_split (m : ℕ) :
    (∑ n ∈ (Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => 2 ^ (m - 3) ∣ n), g n)
      = (∑ n ∈ ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => 2 ^ (m - 3) ∣ n)).filter
          (fun n => 2 ^ (m - 2) ∣ n), g n)
        + (∑ n ∈ ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => 2 ^ (m - 3) ∣ n)).filter
            (fun n => ¬ (2 ^ (m - 2) ∣ n)), g n) := by
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m)).filter (fun n => 2 ^ (m - 3) ∣ n))
    (fun n => 2 ^ (m - 2) ∣ n) (fun n => g n)]

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1.H1
  filter_upwards [h1, h2] with m hm1 hm2
  rw [dominant_split m]
  omega

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2_H2_R1_H1_R1
