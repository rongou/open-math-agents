import OMAStatements.S_mo_395618
import Mathlib

open OMA.S_mo_395618 Polynomial

private lemma le_err (p : ℝ[X]) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |1 - p.eval x| ≤ error p :=
  le_csSup (isCompact_Icc.bddAbove_image (continuous_abs.comp (continuous_const.sub p.continuous)).continuousOn) ⟨x, hx, rfl⟩

private lemma err_le (p : ℝ[X]) {M : ℝ} (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, |1 - p.eval x| ≤ M) : error p ≤ M :=
  csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

private lemma one_le_odd {q : ℝ[X]} (hq : OddPolynomial q) : 1 ≤ error q := by
  have h0 : q.eval 0 = 0 := by linarith [show q.eval 0 = -q.eval 0 by simpa using hq 0]
  simpa [h0] using le_err q ⟨le_rfl, zero_le_one⟩

theorem OMA.solution : type_of% @OMA.S_mo_395618.main := by
  intro d hd
  have hodd (c : ℝ) : OddPolynomial (C c * X ^ d) := fun x => by simp [hd.neg_pow]
  refine ⟨fun c => ⟨fun ⟨_, _, hm⟩ => ?_, fun ⟨hc0, hc2⟩ => ⟨natDegree_C_mul_X_pow_le c d, hodd c, fun q _ hq => ?_⟩⟩,
    fun x hx hxe => ?_⟩
  · have h1 : error (C c * X ^ d) ≤ 1 := (hm 0 (by simp) fun _ => by simp).trans (err_le 0 fun _ _ => by simp)
    have h2 := (le_err (C c * X ^ d) ⟨zero_le_one, le_rfl⟩).trans h1
    simp at h2
    exact ⟨by linarith [(abs_le.mp h2).1, (abs_le.mp h2).2], by linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]⟩
  · refine (err_le _ fun x hx => abs_le.mpr ?_).trans (one_le_odd hq)
    simp
    have hx0 := pow_nonneg hx.1 d; have hx1 := pow_le_one₀ (n := d) hx.1 hx.2
    exact ⟨by nlinarith, by nlinarith⟩
  · have h1 : 1 ≤ error ((X : ℝ[X]) ^ d) := by simpa using one_le_odd (hodd 1)
    rw [← hxe] at h1; simp at h1
    have hx0 := pow_nonneg hx.1 d; have hx1 := pow_le_one₀ (n := d) hx.1 hx.2
    rw [abs_of_nonneg (by linarith)] at h1
    exact (pow_eq_zero_iff hd.pos.ne').mp (by linarith)
