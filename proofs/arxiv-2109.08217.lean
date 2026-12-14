import OMAStatements.S_arxiv_2109_08217
import Mathlib

open OMA.S_arxiv_2109_08217

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_08217.main := by
  intro F _ x hx hrec
  have step : ∀ n : ℤ, K (x (n + 1)) (x (n + 1 + 1)) = K (x n) (x (n + 1)) := by
    intro n
    have h0 := hx n
    have h1 := hx (n + 1)
    have h2 := hx (n + 1 + 1)
    have hr := hrec n
    rw [show n + 2 = n + 1 + 1 by ring] at hr
    simp only [K]
    field_simp
    linear_combination (x n * x (n + 1 + 1) - x n ^ 2 - x (n + 1 + 1) ^ 2 + x n * x (n + 1 + 1)) * 0 +
      (x (n + 1 + 1) - x n) * hr
  have hK : ∀ n : ℤ, K (x n) (x (n + 1)) = K (x 1) (x 2) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      rw [← step 0]; norm_num
    | succ m ih => rw [step]; exact ih
    | pred m ih =>
      rw [← ih, ← step (-(m : ℤ) - 1)]
      ring_nf
  refine ⟨hK, fun n => ?_⟩
  rw [← hK n]
  have h0 := hx n
  have h1 := hx (n + 1)
  have hr := hrec n
  simp only [K]
  field_simp
  linear_combination hr
