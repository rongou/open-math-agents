import OMAStatements.S_arxiv_2412_02666

open OMA.S_arxiv_2412_02666
open MeasureTheory Set intervalIntegral

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_02666.main := by
  intro x y hxy hgap
  dsimp only
  let d := y - x
  have hd : 0 < d := sub_pos.mpr hxy
  have hd1 : d < 1 := hgap
  let f : ℝ → ℝ := fun t => |Int.fract t - Int.fract (d + t)|
  have hp : Function.Periodic f 1 := by
    intro t
    dsimp [f]
    rw [Int.fract_add_one, ← add_assoc, Int.fract_add_one]
  have hi : (∫ u in (0 : ℝ)..1, |Int.fract (x - u) - Int.fract (y - u)|) =
      ∫ t in (0 : ℝ)..1, f t := by
    calc
      _ = ∫ u in (0 : ℝ)..1, f (x - u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp [f, d]
        congr 2 <;> ring
      _ = ∫ t in (x - 1)..x, f t := by
        simpa only [sub_zero] using
          (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) f x)
      _ = ∫ t in (0 : ℝ)..1, f t := by
        simpa only [sub_add_cancel, zero_add] using hp.intervalIntegral_add_eq (x - 1) 0
  have hj : (∫ u in (0 : ℝ)..1, |u - Int.fract (d + u)|) =
      ∫ t in (0 : ℝ)..1, f t := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    dsimp [f]
    rw [Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩]
  have ha : Set.EqOn f (fun _ => d) (Ioo 0 (1-d)) := by
    intro t ht
    dsimp [f]
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1-d := ht.2
    rw [Int.fract_eq_self.mpr ⟨ht0.le, by linarith⟩,
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [show t - (d+t) = -d by ring, abs_neg, abs_of_pos hd]
  have hb : Set.EqOn f (fun _ => 1-d) (Ioo (1-d) 1) := by
    intro t ht
    dsimp [f]
    have ht0 : 1-d < t := ht.1
    have ht1 : t < 1 := ht.2
    have hf : Int.fract (d+t) = d+t-1 := by
      rw [← Int.fract_sub_one (d+t)]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [Int.fract_eq_self.mpr ⟨by linarith, ht1⟩, hf]
    rw [show t - (d+t-1) = 1-d by ring, abs_of_pos (by linarith)]
  have hia : IntervalIntegrable f volume 0 (1-d) := by
    apply IntervalIntegrable.congr_uIoo (f := fun _ => d) intervalIntegrable_const
    rw [uIoo_of_le (by linarith)]
    exact ha.symm
  have hib : IntervalIntegrable f volume (1-d) 1 := by
    apply IntervalIntegrable.congr_uIoo (f := fun _ => 1-d) intervalIntegrable_const
    rw [uIoo_of_le (by linarith)]
    exact hb.symm
  have he : (∫ t in (0 : ℝ)..1, f t) = 2*d*(1-d) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hia hib,
      intervalIntegral.integral_congr_Ioo_of_le (by linarith) ha,
      intervalIntegral.integral_congr_Ioo_of_le (by linarith) hb]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  change (∫ u in (0 : ℝ)..1, |Int.fract (x-u) - Int.fract (y-u)|) =
    (∫ u in (0 : ℝ)..1, |u - Int.fract (d+u)|) ∧
    (∫ u in (0 : ℝ)..1, |u - Int.fract (d+u)|) = 2*d*(1-d) ∧
    (∫ u in (0 : ℝ)..1, |Int.fract (x-u) - Int.fract (y-u)|) ≤ 2*d
  rw [hi, hj, he]
  refine ⟨rfl, rfl, ?_⟩
  nlinarith [sq_nonneg d]
