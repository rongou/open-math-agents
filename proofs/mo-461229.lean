import OMAStatements.S_mo_461229
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_461229.main := by
  intro k hk
  constructor
  · intro t
    have hlin : HasDerivAt (fun r : ℝ => -(k ^ 2) * r) (-(k ^ 2)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(k ^ 2))
    have hcomp := (Real.hasDerivAt_exp (-(k ^ 2) * t)).comp t hlin
    have hder : Real.exp (-(k ^ 2) * t) * (-(k ^ 2)) =
        -(k ^ 2) * Real.exp (-(k ^ 2) * t) := by ring
    rw [hder] at hcomp
    simpa only [Function.comp_def] using hcomp
  · constructor
    · intro x
      constructor
      · have hlin : HasDerivAt (fun y : ℝ => k * y) k x := by
          simpa using (hasDerivAt_id x).const_mul k
        have hcomp := (Real.hasDerivAt_cos (k * x)).comp x hlin
        have hcos : HasDerivAt (fun y : ℝ => Real.cos (k * y))
            (-Real.sin (k * x) * k) x := by
          simpa [Function.comp_def] using hcomp
        have hder : -Real.sin (k * x) * k = -k * Real.sin (k * x) := by ring
        simpa [hder] using hcos
      · have hlin : HasDerivAt (fun y : ℝ => k * y) k x := by
          simpa using (hasDerivAt_id x).const_mul k
        have hcomp := (Real.hasDerivAt_sin (k * x)).comp x hlin
        have hsin : HasDerivAt (fun y : ℝ => Real.sin (k * y))
            (Real.cos (k * x) * k) x := by
          simpa [Function.comp_def] using hcomp
        have hmul := hsin.const_mul (-k)
        have hder : (-k) * (Real.cos (k * x) * k) =
            -(k ^ 2) * Real.cos (k * x) := by ring
        simpa [hder] using hmul
    · have hC : ∀ s t : ℝ, s ≤ t →
          (∫ r in Set.Iic s, Real.exp (-(k ^ 2) * (t - r)) *
            Real.exp (-(k ^ 2) * (s - r))) =
            Real.exp (-(k ^ 2) * (t - s)) / (2 * k ^ 2) := by
          intro s t _
          have h_exp : ∀ r : ℝ,
              Real.exp (-(k ^ 2) * (t - r)) * Real.exp (-(k ^ 2) * (s - r)) =
                Real.exp (-(k ^ 2) * (t + s)) * Real.exp ((2 * k ^ 2) * r) := by
            intro r
            calc
              Real.exp (-(k ^ 2) * (t - r)) * Real.exp (-(k ^ 2) * (s - r))
                  = Real.exp (-(k ^ 2) * (t - r) + -(k ^ 2) * (s - r)) := by
                    rw [← Real.exp_add]
              _ = Real.exp (-(k ^ 2) * (t + s) + (2 * k ^ 2) * r) := by
                    congr 1
                    ring
              _ = Real.exp (-(k ^ 2) * (t + s)) * Real.exp ((2 * k ^ 2) * r) := by
                    rw [Real.exp_add]
          simp_rw [h_exp]
          rw [integral_const_mul]
          have hk2pos : 0 < k ^ 2 := pow_pos hk 2
          have hcpos : 0 < 2 * k ^ 2 := by nlinarith
          rw [integral_exp_mul_Iic (a := 2 * k ^ 2) (c := s) hcpos]
          calc
            Real.exp (-(k ^ 2) * (t + s)) *
                (Real.exp ((2 * k ^ 2) * s) / (2 * k ^ 2))
                = (Real.exp (-(k ^ 2) * (t + s)) *
                    Real.exp ((2 * k ^ 2) * s)) / (2 * k ^ 2) := by
                  ring
            _ = Real.exp (-(k ^ 2) * (t - s)) / (2 * k ^ 2) := by
                  congr 1
                  rw [← Real.exp_add]
                  congr 1
                  ring
      constructor
      · exact hC
      · have hnonneg : 0 ≤ 1 / k ^ 2 :=
          div_nonneg zero_le_one (sq_nonneg k)
        have h0 := hC 0 (1 / k ^ 2) hnonneg
        rw [h0]
        have hk0 : k ≠ 0 := ne_of_gt hk
        have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0
        have hexp : -(k ^ 2) * (1 / k ^ 2 - 0) = -1 := by
          field_simp [hk2]
          ring
        rw [hexp]
