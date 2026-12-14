import OMAStatements.S_mo_454704
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_454704.main := by
  intro n A
  rintro ⟨p, hrows⟩
  refine ⟨p, fun z hz => ?_⟩
  let B : Matrix (Fin n) (Fin n) ℂ := fun i j => (A i (p j) : ℂ)
  change Module.End.HasEigenvalue (Matrix.toLin' B) z at hz
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hz
  have hsum : (∑ j ∈ Finset.univ.erase i, |A i (p j)|) =
      ∑ j ∈ Finset.univ.erase (p i), |A i j| := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),
      Finset.sum_erase_eq_sub (Finset.mem_univ (p i))]
    rw [Equiv.sum_comp p (fun j => |A i j|)]
  have hdist : ‖z - (A i (p i) : ℂ)‖ ≤ A i (p i) := by
    exact (by simpa [B, hsum, dist_eq_norm] using Metric.mem_closedBall.mp hi :
      ‖z - (A i (p i) : ℂ)‖ ≤ ∑ j ∈ Finset.univ.erase (p i), |A i j|).trans (hrows i)
  have hre : A i (p i) - z.re ≤ ‖z - (A i (p i) : ℂ)‖ := by
    calc
      A i (p i) - z.re = -(z - (A i (p i) : ℂ)).re := by
        simp
      _ ≤ |(z - (A i (p i) : ℂ)).re| := neg_le_abs _
      _ ≤ _ := Complex.abs_re_le_norm _
  linarith [hre.trans hdist]

