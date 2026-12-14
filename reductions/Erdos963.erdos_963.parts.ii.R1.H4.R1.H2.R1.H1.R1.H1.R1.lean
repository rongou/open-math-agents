-- Credit: @MBimrose
import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1

/-! Reduction of the step `Erdos963.erdos_963.parts.ii.R1.H4.R1.H2.R1.H1.R1.H1`.

The step bounds the integers congruent to `1` mod `4` without a dissociated `8`-subset by `64`.
Inside the `1 mod 4` class only the residues `1` and `5` mod `8` occur, so the set splits into at
most two classes.

* `H1` is the mixed case: both classes are occupied, and the bound stays at the step's `64`.
* `H2` is the single-class case at the sharp constant `40`: `40` is attained, by
  `{1 + 8k : 0 <= k <= 39}`, and `41` elements of one odd class mod `8` already carry a
  dissociated `8`-subset.  `H2` is strictly smaller than the step (one class, not two) and does
  not imply `H1`.
* `main` is the case analysis on which classes are occupied: `40 <= 64` finishes the single-class
  branches.
-/

open Finset

namespace OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-- The mixed case: inside the `1 mod 4` class both `mod 8` classes are occupied, and the bound is
the step's `64`, for a set that uses both classes. -/
def H1 : Prop :=
  ∀ W : Finset ℤ, (∀ w ∈ W, w % 4 = 1) →
    (W.filter (fun w => w % 8 = 1)).Nonempty → (W.filter (fun w => w % 8 = 5)).Nonempty →
    (∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) → W.card ≤ 64

/-- The single-class case, at the sharp constant: a set of integers all in one odd class mod `8`
without a dissociated `8`-subset has at most `40` elements.  `40` is attained
(`{1 + 8k : 0 ≤ k ≤ 39}`), and `41` forces a dissociated `8`-subset. -/
def H2 : Prop :=
  ∀ (a : ℤ) (W : Finset ℤ), Odd a → (∀ w ∈ W, w % 8 = a) →
    (∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) → W.card ≤ 40

/-- Inside the `1 mod 4` class only the residues `1` and `5` mod `8` occur. -/
theorem emod_eight_of_mod_four {w : ℤ} (h : w % 4 = 1) : w % 8 = 1 ∨ w % 8 = 5 := by
  have hmod : (w % 8) % 4 = 1 := by
    rw [Int.emod_emod_of_dvd w (by norm_num : (4 : ℤ) ∣ 8)]
    exact h
  have hn : 0 ≤ w % 8 := Int.emod_nonneg w (by norm_num)
  have hb : w % 8 < 8 := Int.emod_lt_of_pos w (by norm_num)
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 W h4 hno
  have hclass : ∀ w ∈ W, w % 8 = 1 ∨ w % 8 = 5 := fun w hw => emod_eight_of_mod_four (h4 w hw)
  have hmem : ∀ w ∈ W, w % 8 = 1 → w ∈ W.filter (fun w => w % 8 = 1) := by
    intro w hw h; exact mem_filter.mpr ⟨hw, h⟩
  have hmem5 : ∀ w ∈ W, w % 8 = 5 → w ∈ W.filter (fun w => w % 8 = 5) := by
    intro w hw h; exact mem_filter.mpr ⟨hw, h⟩
  by_cases hc1 : (W.filter (fun w => w % 8 = 1)).Nonempty
  · by_cases hc5 : (W.filter (fun w => w % 8 = 5)).Nonempty
    · exact h1 W h4 hc1 hc5 hno
    · have hempty : W.filter (fun w => w % 8 = 5) = ∅ := not_nonempty_iff_eq_empty.mp hc5
      have hsingle : ∀ w ∈ W, w % 8 = 1 := by
        intro w hw
        rcases hclass w hw with h | h
        · exact h
        · have hz := hmem5 w hw h
          rw [hempty] at hz
          exact absurd hz (by simp)
      exact le_trans (h2 1 W (by norm_num) hsingle hno) (by norm_num)
  · have hempty : W.filter (fun w => w % 8 = 1) = ∅ := not_nonempty_iff_eq_empty.mp hc1
    have hsingle : ∀ w ∈ W, w % 8 = 5 := by
      intro w hw
      rcases hclass w hw with h | h
      · have hz := hmem w hw h
        rw [hempty] at hz
        exact absurd hz (by simp)
      · exact h
    exact le_trans (h2 5 W (by norm_num) hsingle hno) (by norm_num)

end OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1_H1_R1
