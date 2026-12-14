import OMAStatements.S_mo_408552

open OMA.S_mo_408552
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_408552.main := by
  intro γ T N κ r r' hγ hN hr hrec hcross
  dsimp only
  have hj (s t : ℝ) :
      cross (deriv (fun u => γ u + (t * r u) • N u) s)
        (deriv (fun v => γ s + (v * r s) • N s) t) = (1 - t) * r s := by
    have hs := ((hγ s).add (((hr s).const_mul t).smul (hN s))).deriv
    have ht := (((hasDerivAt_id t).mul_const (r s)).smul_const (N s)).const_add (γ s)
    change deriv (fun u => γ u + (t * r u) • N u) s =
      T s + ((t * r s) • ((-κ s) • T s) + (t * r' s) • N s) at hs
    have ht' : deriv (fun v => γ s + (v * r s) • N s) t = r s • N s := by
      simpa only [id_eq, one_mul] using ht.deriv
    rw [hs, ht', smul_smul]
    have hmul : (t * r s) * (-κ s) = -t := by
      rw [mul_assoc, mul_neg, hrec]
      ring
    rw [hmul]
    calc
      _ = (1 - t) * r s * cross (T s) (N s) := by
        unfold cross
        change
          ( (T s).1 + ((-t) * (T s).1 + (t * r' s) * (N s).1)) *
            (r s * (N s).2) -
          ( (T s).2 + ((-t) * (T s).2 + (t * r' s) * (N s).2)) *
            (r s * (N s).1) = _
        ring
      _ = _ := by rw [hcross, mul_one]
  refine ⟨hj, ?_⟩
  intro a b
  simp_rw [hj, intervalIntegral.integral_mul_const]
  have hi : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have ht : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc ht, intervalIntegral.integral_const, integral_id]
    norm_num
  rw [hi, intervalIntegral.integral_const_mul]
