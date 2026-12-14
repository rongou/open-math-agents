import OMAStatements.S_mo_87769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87769.main := by
  intro V H B D _ _ _ _ _ _ _ _ j r d L N C a y i s T u w o g z x
  dsimp only
  constructor <;> rintro ⟨e, hd, h⟩ <;> refine ⟨e, hd, ?_⟩
  · intro t ht v hv b
    obtain ⟨p, q, n⟩ := h t ht
    rw [p, q, y _ _ hv, n]
    ring
  · intro t ht
    specialize h t ht
    let f := C (r (u t)) + w t
    have b (v) (k : d v = 0) :
        inner ℝ (deriv (fun t => j (u t)) t) (j v) + a (u t) v = inner ℝ f (r v) := by
      simpa [f] using h v k 0
    have p : deriv (fun t => j (u t)) t = L (u t) := by
      apply sub_eq_zero.mp
      apply i
      intro v k s
      have e := b v k
      have z := y (u t) v k
      rw [s, inner_zero_right] at e z
      rw [inner_sub_left]
      linarith
    have n : N (u t) = f := by
      apply sub_eq_zero.mp
      apply s
      intro v k
      have e := b v k
      have z := y (u t) v k
      rw [p] at e
      rw [inner_sub_left]
      linarith
    refine ⟨p, ?_, n⟩
    rw [n]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, sub_eq_zero]
    simpa using h 0 (map_zero d) (deriv w t - f)
