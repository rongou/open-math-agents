import OMAStatements.S_mo_483269
import Mathlib
open OMA.S_mo_483269 MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_483269.main := by
  let a : C := (Real.sqrt 2 : ℝ)
  let T := fun x : C => a + x
  have e : DenseRange (fun n : ℤ => n • a) := AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)
  have f : Ergodic T volume := (ergodic_add_left_iff_denseRange_zsmul volume).mpr e
  refine ⟨a, f.toMeasurePreserving, ?_, ?_, ?_⟩
  · intro s p q r
    rcases eventuallyConst_set.mp (f.quasiErgodic.aeconst_set₀ p r) with h|h
    · exact ae_iff.mp h
    · exact (q (by simpa using ae_iff.mp h)).elim
  · intro s t u
    exact f.toMeasurePreserving.conservative.exists_gt_measure_inter_ne_zero t u 0
  · have g : a ≠ 0 := by
      intro h
      have v := AddCircle.ergodic_add_left.mp f
      simp [h] at v
    obtain ⟨u, v, j, k, l, i, m⟩ := t2_separation (Ne.symm g)
    refine ⟨v, k.measurableSet, k.measure_ne_zero volume ⟨a, i⟩, ?_⟩
    let w := u ∩ T ⁻¹' v
    have n : IsOpen w := j.inter (k.preimage (by dsimp [T]; fun_prop))
    have o : (0 : C) ∈ w := ⟨l, by simpa [T] using i⟩
    refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (n.measure_ne_zero volume ⟨0, o⟩)) (measure_mono fun x hx => ⟨hx.2, fun hz => Set.disjoint_left.mp m hx.1 hz⟩))
