import OMAStatements.S_mo_479512
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_479512

theorem OMA.solution : type_of% @OMA.S_mo_479512.main := by
  intro ι _ _ bdy j hlo hhi
  dsimp only
  have hdiff : massNorm (bdy + Pi.single j 1) - massNorm (bdy - Pi.single j 1) = 2 * bdy j := by
    simp only [massNorm, ← Finset.sum_sub_distrib, Pi.add_apply, Pi.sub_apply]
    have hterm : ∀ i : ι,
        |bdy i + (Pi.single j (1 : ℝ) : ι → ℝ) i| - |bdy i - (Pi.single j (1 : ℝ) : ι → ℝ) i| =
          if i = j then 2 * bdy j else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, ite_true]
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        ring
      · simp only [Pi.single_eq_of_ne hij, add_zero, sub_zero, sub_self, hij, ite_false]
    simp_rw [hterm]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  rcases lt_trichotomy (bdy j) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg (by linarith), Real.sign_of_neg hneg]
  · rw [hzero, mul_zero, Real.sign_zero]
  · rw [Real.sign_of_pos (by linarith), Real.sign_of_pos hpos]
