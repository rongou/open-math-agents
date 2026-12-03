import OMAStatements.S_mo_87769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87769.main := by
  intro V H B D _ _ _ _ _ _ _ _ j r d L N C a green interior traces T u w u0 g hu hw
  dsimp only
  constructor <;> rintro ⟨hi, hd, h⟩ <;> refine ⟨hi, hd, ?_⟩
  · intro t ht v hv b
    obtain ⟨hp, hq, hn⟩ := h t ht
    rw [hp, hq, green _ _ hv, hn]
    ring
  · intro t ht
    specialize h t ht
    let f := C (r (u t)) + w t
    have hb (v) (hv : d v = 0) :
        inner ℝ (deriv (fun t => j (u t)) t) (j v) + a (u t) v = inner ℝ f (r v) := by
      simpa [f] using h v hv 0
    have hp : deriv (fun t => j (u t)) t = L (u t) := by
      apply sub_eq_zero.mp
      apply interior
      intro v hdv hrv
      have e := hb v hdv
      have e' := green (u t) v hdv
      rw [hrv, inner_zero_right] at e e'
      rw [inner_sub_left]
      linarith
    have hn : N (u t) = f := by
      apply sub_eq_zero.mp
      apply traces
      intro v hv
      have e := hb v hv
      have e' := green (u t) v hv
      rw [hp] at e
      rw [inner_sub_left]
      linarith
    refine ⟨hp, ?_, hn⟩
    rw [hn]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, sub_eq_zero]
    simpa only [map_zero, inner_zero_right, zero_add] using h 0 (map_zero d) (deriv w t - f)
