import OMAStatements.S_mo_475438
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_475438.main := by
  intro l hl h6
  refine ⟨by linarith, fun D hp => ?_⟩
  have B (f) : ∑ j, D.inLength f j ≤ D.interior f * (l * D.perimeter f) := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hp f j).le
  obtain ⟨f, he, hi⟩ : ∃ f, D.exterior f = 1 ∧ D.interior f ≤ 3 := by
    by_contra! hn
    have L (f) : 6 ≤ D.interior f + 2 * D.exterior f := by
      by_contra! hb
      have := hn f
      have := D.separated f
      have h0 : D.exterior f = 0 := by omega
      have hs := D.length_sum f
      have := D.positive f
      rw [Finset.sum_eq_zero fun (j : Fin (D.exterior f)) _ => absurd j.2 (by omega)] at hs
      have : (D.interior f : ℝ) ≤ 5 := by exact_mod_cast (by omega : D.interior f ≤ 5)
      nlinarith [B f, mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ l * D.perimeter f), mul_pos (by linarith : 0 < 1 - 5 * l) ‹0 < D.perimeter f›]
    have := D.sides ▸ Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) => L f
    have := D.euler
    have := D.valence
    simp at *
    omega
  obtain ⟨j, hj⟩ := (fun n (h : n = 1) (g : Fin n → ℝ) => by subst h; exact ⟨0, Fin.sum_univ_one g⟩ : ∀ n, n = 1 → ∀ g : Fin n → ℝ, ∃ j, ∑ k, g k = g j) _ he (D.outLength f)
  have hs := D.length_sum f
  have hP := D.positive f
  have : ∑ k, D.inLength f k < 3 * l * D.perimeter f := by
    rcases Nat.eq_zero_or_pos (D.interior f) with h0 | h0
    · have := B f
      simp [h0] at this
      nlinarith
    have hm := Finset.sum_lt_sum_of_nonempty ⟨⟨0, h0⟩, Finset.mem_univ _⟩ fun k _ => hp f k
    have : (D.interior f : ℝ) ≤ 3 := by exact_mod_cast hi
    simp at hm
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ l * D.perimeter f)]
  exact ⟨f, j, he, hi, by linarith, by linarith⟩
