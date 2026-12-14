import OMAStatements.S_mo_422099
import Mathlib

open MeasureTheory Filter
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_422099.main := by
  intro ε δ hε hεδ Ω _ P _
  rintro ⟨X, hX, hcov⟩
  let p (n : ℕ) : Set.Ici (0 : ℝ) := ⟨(n : ℝ) * ε, mul_nonneg (Nat.cast_nonneg _) hε.le⟩
  have diag (s : Set.Ici (0 : ℝ)) : ∫ ω, X s ω * X s ω ∂P = Real.log (δ / ε) := by
    simpa [min_eq_left (hε.trans hεδ).le, max_eq_left hε.le] using hcov s s
  have prod_int (s t : Set.Ici (0 : ℝ)) : Integrable (fun ω => X s ω * X t ω) P :=
    (hX s).integrable_mul (hX t)
  have step (s t : Set.Ici (0 : ℝ)) (h : |(t : ℝ) - (s : ℝ)| ≤ ε) :
      X s =ᵐ[P] X t := by
    have hc : ∫ ω, X s ω * X t ω ∂P = Real.log (δ / ε) := by
      simpa [max_eq_left ((min_le_left _ _).trans h)] using hcov s t
    have hi := ((prod_int s s).sub ((prod_int s t).const_mul 2)).add (prod_int t t)
    have he : (fun ω => (X s ω - X t ω)^2) =
        (fun ω => X s ω * X s ω - 2 * (X s ω * X t ω) + X t ω * X t ω) := by
      funext ω; ring
    have hpoly : ∫ ω, X s ω * X s ω - 2 * (X s ω * X t ω) + X t ω * X t ω ∂P = 0 := by
      have hadd := integral_add ((prod_int s s).sub ((prod_int s t).const_mul 2)) (prod_int t t)
      simp only [Pi.sub_apply] at hadd
      rw [hadd, integral_sub (prod_int s s) ((prod_int s t).const_mul 2), integral_const_mul, diag, diag, hc]
      ring
    have hz : ∫ ω, (X s ω - X t ω)^2 ∂P = 0 := by
      rw [he]
      exact hpoly
    have ha : (fun ω => (X s ω - X t ω)^2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _) (he ▸ hi)).mp hz
    filter_upwards [ha] with ω hw
    change (X s ω - X t ω)^2 = 0 at hw
    nlinarith
  have chain (n : ℕ) : X (p 0) =ᵐ[P] X (p n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply ih.trans (step (p n) (p (n+1)) ?_)
      change |((n+1 : ℕ) : ℝ) * ε - (n : ℝ) * ε| ≤ ε
      rw [Nat.cast_add, Nat.cast_one, show ((n : ℝ) + 1) * ε - (n : ℝ) * ε = ε by ring, abs_of_pos hε]
  obtain ⟨n, hn⟩ := exists_nat_gt (δ / ε)
  have hn' : δ ≤ (n : ℝ) * ε := ((div_lt_iff₀ hε).mp hn).le
  have hd : |(p n : ℝ) - (p 0 : ℝ)| = (n : ℝ) * ε := by
    simp [p, abs_of_pos hε, hε.le]
  have hz := hcov (p 0) (p n)
  rw [hd, min_eq_right hn', max_eq_right hεδ.le, div_self (hε.trans hεδ).ne', Real.log_one] at hz
  have heq : (∫ ω, X (p 0) ω * X (p 0) ω ∂P) = ∫ ω, X (p 0) ω * X (p n) ω ∂P := by
    apply integral_congr_ae
    filter_upwards [chain n] with ω hw using congrArg (X (p 0) ω * ·) hw
  rw [diag, hz] at heq
  exact (Real.log_pos ((lt_div_iff₀ hε).2 (by simpa using hεδ))).ne' heq
