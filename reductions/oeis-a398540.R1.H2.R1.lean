import OMAReductions.R_oeis_a398540_R1
import Mathlib

/-!
# oeis-a398540.R1.H2.R1

Split of the coefficient theorem H2 for normalized quadratic recurrences.
The first hypothesis is the analytic core: the ratio v (n+1)/v n of any
normalized sequence converges to a positive limit r. The other two split
the remaining normalization `v n / r^(n+1) → 1` by the position of that
limit in the trichotomy r ≤ 1 versus 1 < r. The main theorem assembles
the three cases: it extracts the ratio limit from the first hypothesis,
then applies the subcritical (or critical) or supercritical case.
-/

namespace OMA.R_oeis_a398540_R1_H2_R1

open Filter

/-- The ratio of consecutive terms of a normalized sequence converges to a positive limit. -/
def H1 : Prop :=
  ∀ (v : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (c : ℝ), 0 < c → 0 < v 0 →
    (∀ i j, c ≤ K i j ∧ K i j ≤ 1 ∧ 1 - K i j ≤ 2/((i:ℝ)+1) + 2/((j:ℝ)+1)) →
    (∀ m : ℕ, ((m:ℝ)+1) * v (m+1) =
      ∑ i ∈ Finset.range (m+1), K i (m-i) * v i * v (m-i)) →
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => v (n+1) / v n) atTop (nhds r)

/-- Subcritical case: when the ratio limit is at most 1, the sequence is normalized by its powers. -/
def H2 : Prop :=
  ∀ (v : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (c : ℝ), 0 < c → 0 < v 0 →
    (∀ i j, c ≤ K i j ∧ K i j ≤ 1 ∧ 1 - K i j ≤ 2/((i:ℝ)+1) + 2/((j:ℝ)+1)) →
    (∀ m : ℕ, ((m:ℝ)+1) * v (m+1) =
      ∑ i ∈ Finset.range (m+1), K i (m-i) * v i * v (m-i)) →
    ∀ r : ℝ, 0 < r → Tendsto (fun n => v (n+1) / v n) atTop (nhds r) → r ≤ 1 →
      Tendsto (fun n => v n / r^(n+1)) atTop (nhds 1)

/-- Supercritical case: when the ratio limit is greater than 1, the sequence is normalized by its powers. -/
def H3 : Prop :=
  ∀ (v : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (c : ℝ), 0 < c → 0 < v 0 →
    (∀ i j, c ≤ K i j ∧ K i j ≤ 1 ∧ 1 - K i j ≤ 2/((i:ℝ)+1) + 2/((j:ℝ)+1)) →
    (∀ m : ℕ, ((m:ℝ)+1) * v (m+1) =
      ∑ i ∈ Finset.range (m+1), K i (m-i) * v i * v (m-i)) →
    ∀ r : ℝ, 0 < r → Tendsto (fun n => v (n+1) / v n) atTop (nhds r) → 1 < r →
      Tendsto (fun n => v n / r^(n+1)) atTop (nhds 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a398540_R1.H2 := by
  intro h1 h2 h3 v K c hc h0 hk hrec
  obtain ⟨r, hr, hrat⟩ := h1 v K c hc h0 hk hrec
  rcases lt_trichotomy r 1 with hlt | heq | hgt
  · exact ⟨r, hr, h2 v K c hc h0 hk hrec r hr hrat hlt.le⟩
  · subst heq
    exact ⟨1, zero_lt_one, h2 v K c hc h0 hk hrec 1 zero_lt_one hrat (le_refl 1)⟩
  · exact ⟨r, hr, h3 v K c hc h0 hk hrec r hr hrat hgt⟩

end OMA.R_oeis_a398540_R1_H2_R1