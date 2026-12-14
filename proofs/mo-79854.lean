import OMAStatements.S_mo_79854
import Mathlib

open MeasureTheory Filter OMA.S_mo_79854
open scoped Topology

private lemma entry {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) {D : ℝ} (hD : 0 ≤ D) (hd : ∀ a b : X, dist a b ≤ D) (n p : ℕ) (i j : Fin (n+1)) : |((scaled x (n+1))^(p+1)) i j| ≤ D^(p+1) / (n+1 : ℕ) := by
  have hn : (0:ℝ) < (n+1 : ℕ) := by positivity
  have base (a b : Fin (n+1)) : |scaled x (n+1) a b| ≤ D / (n+1 : ℕ) := by
    simp only [scaled, abs_div, abs_of_nonneg dist_nonneg, abs_of_pos hn]
    exact div_le_div_of_nonneg_right (hd _ _) hn.le
  induction p generalizing i j with
  | zero => simpa using base i j
  | succ p ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k : Fin (n+1), (D^(p+1) / (n+1 : ℕ)) * (D / (n+1 : ℕ)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        exact mul_le_mul (ih i k) (base k j) (abs_nonneg _) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_79854.main := by
  intro X inst Ω instΩ μ hμ sample D hD diam p hint
  have bound (n : ℕ) (ω : Ω) : |((scaled (sample ω) (n+1))^(p+1)).trace / (n+1 : ℕ)| ≤ D^(p+1) / (n+1 : ℕ) := by
    have hn : (0:ℝ) < (n+1 : ℕ) := by positivity
    rw [abs_div, abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    unfold Matrix.trace
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin (n+1), D^(p+1) / (n+1 : ℕ) := Finset.sum_le_sum fun i _ => entry _ hD diam n p i i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  apply squeeze_zero_norm' (a := fun n : ℕ => D^(p+1) / (n+1 : ℕ))
  · apply Eventually.of_forall
    intro n
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ _ : Ω, D^(p+1) / (n+1 : ℕ) ∂μ := integral_mono (hint n).norm (integrable_const _) (fun ω => bound n ω)
      _ = _ := by simp
  · exact (tendsto_const_div_atTop_nhds_zero_nat (D^(p+1))).comp (tendsto_add_atTop_nat 1)
