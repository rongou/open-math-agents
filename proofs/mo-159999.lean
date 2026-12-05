import OMAStatements.S_mo_159999
import Mathlib

open MvPolynomial OMA.S_mo_159999

lemma OMA.aux159999 (F : Fin 2 → MvPolynomial (Fin 2) ℂ) (hF0 : F 0 = X 1) (hF1 : F 1 = X 0)
    (k : ℕ) : totalDegree (coordinates F k 0) = 1 := by
  have h : ∀ k, (coordinates F k 0 = X 0 ∧ coordinates F k 1 = X 1) ∨
      (coordinates F k 0 = X 1 ∧ coordinates F k 1 = X 0) := by
    intro k
    induction k with
    | zero => left; simp [coordinates]
    | succ k ih =>
      rcases ih with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · right; simp [coordinates, h0, h1, hF0, hF1]
      · left; simp [coordinates, h0, h1, hF0, hF1]
  rcases h k with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0] <;> exact totalDegree_X _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159999.main) := by
  intro h
  have hN : Nonreducible (![X 1, X 0] : Fin 2 → MvPolynomial (Fin 2) ℂ) := by
    intro i
    fin_cases i
    · exact ⟨![0, 0], ![0, 1], by simp, by simp⟩
    · exact ⟨![0, 0], ![1, 0], by simp, by simp⟩
  have ht := h _ hN
  have hc : (fun k => Real.log (totalDegree (coordinates ![X 1, X 0] k 0) : ℝ) /
          Real.log (totalDegree (coordinates ![X 1, X 0] k 1) : ℝ)) = fun _ => 0 := by
    funext k
    rw [OMA.aux159999 _ (by simp) (by simp) k]
    simp
  rw [hc] at ht
  have := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at this
