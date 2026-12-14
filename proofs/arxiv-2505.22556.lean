import OMAStatements.S_arxiv_2505_22556
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2505_22556

lemma Q_sub {p q : ℕ} (u v : (Fin p → ℝ) × (Fin q → ℝ)) :
    Q (u - v) = Q u - 2 * form u v + Q v := by
  unfold Q form
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  have h1 : ∑ i, (u.1 i - v.1 i) * (u.1 i - v.1 i)
      = ∑ i, u.1 i * u.1 i - 2 * ∑ i, u.1 i * v.1 i + ∑ i, v.1 i * v.1 i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  have h2 : ∑ i, (u.2 i - v.2 i) * (u.2 i - v.2 i)
      = ∑ i, u.2 i * u.2 i - 2 * ∑ i, u.2 i * v.2 i + ∑ i, v.2 i * v.2 i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  rw [h1, h2]; ring

lemma form_smul {p q : ℕ} (c d : ℝ) (u v : (Fin p → ℝ) × (Fin q → ℝ)) :
    form (c • u) (d • v) = c * d * form u v := by
  unfold form
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ i, (c * u.1 i) * (d * v.1 i) = c * d * ∑ i, u.1 i * v.1 i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  have h2 : ∑ i, (c * u.2 i) * (d * v.2 i) = c * d * ∑ i, u.2 i * v.2 i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [h1, h2]; ring

end OMA_Helpers

open OMA.S_arxiv_2505_22556 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_22556.main := by
  intro p q O hO x y hx hy
  have hQs : ∀ (c : ℝ) (u : (Fin p → ℝ) × (Fin q → ℝ)), Q (c • u) = c * c * Q u := by
    intro c u
    exact form_smul c c u u
  have hf : form (O x) (O y) = form x y := by
    have h1 := Q_sub (O x) (O y)
    have h2 := Q_sub x y
    rw [← map_sub, hO, hO, hO] at h1
    linarith
  have e1 : Q (inversion O x) = (Q x)⁻¹ := by
    unfold inversion
    rw [hQs, hO]; field_simp
  have e2 : Q (inversion O x - inversion O y) * (Q x * Q y) = Q (x - y) := by
    rw [Q_sub, Q_sub x y]
    unfold inversion
    rw [form_smul, hf, hQs, hQs, hO, hO]
    field_simp
    ring
  refine ⟨e1, ?_, ?_⟩
  · rw [← e2]; ring
  · intro h1 h2 h3
    have hne : Q (inversion O x - inversion O y) ≠ 0 := by
      intro h; rw [h] at e2; apply h3; rw [← e2]; ring
    have hpos : 0 < |Q (inversion O x - inversion O y)| := abs_pos.mpr hne
    rw [← e2, abs_mul, abs_mul]
    have : |Q x| * |Q y| < 1 := by
      have := abs_nonneg (Q x); have := abs_nonneg (Q y)
      nlinarith
    nlinarith
