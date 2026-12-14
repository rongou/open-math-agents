import OMAStatements.S_arxiv_2001_03242
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

open OMA.S_arxiv_2001_03242
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_03242.main := by
  classical
  intro ι _ e φ he hφ hz
  have hm (i : ι) : i ∈ nonzeroClasses φ ↔ φ i ≠ 0 := by
    simp [nonzeroClasses]
  have hex : ∃ i, φ i ≠ 0 := by
    by_contra! h
    apply hφ
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  have hc : 2 ≤ (nonzeroClasses φ).card := by
    by_contra! h
    have hs : (nonzeroClasses φ).card ≤ 1 := by omega
    have hzero (j : ι) (hj : j ≠ i) : φ j = 0 := by
      by_contra hnj
      exact hj (Finset.card_le_one.mp hs j ((hm j).mpr hnj) i ((hm i).mpr hi))
    have hsum : (∑ j, φ j / (e j : ℂ)) = φ i / (e i : ℂ) := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        simp [hzero j hj]
      · simp
    have hn : (e i : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (he i))
    exact (div_ne_zero hi hn) (hsum.symm.trans hz)
  apply max_le
  · exact_mod_cast hc
  · have hp : 0 < ‖φ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hφ) _
    apply (div_le_iff₀ hp).mpr
    have hsum : (∑ j ∈ nonzeroClasses φ, ‖φ j‖ ^ 2 / (e j : ℝ)) =
        ∑ j, ‖φ j‖ ^ 2 / (e j : ℝ) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hjz : φ j = 0 := by
        by_contra hne
        exact hj ((hm j).mpr hne)
      simp [hjz]
    rw [← hsum]
    calc
      _ ≤ ∑ j ∈ nonzeroClasses φ, ‖φ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have hj : (1 : ℝ) ≤ e j := by exact_mod_cast (he j)
        calc
          _ ≤ ‖φ j‖ ^ 2 := div_le_self (by positivity) hj
          _ ≤ ‖φ‖ ^ 2 := by
            gcongr
            exact norm_le_pi_norm φ j
      _ = _ := by simp [mul_comm]
