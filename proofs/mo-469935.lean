import OMAStatements.S_mo_469935
import Mathlib
open Real OMA.S_mo_469935 MeasureTheory Set
private theorem dcc (k : ℕ) (c : ℝ) (x : E) : density k (fun _ => c) x = c ^ 2 := by
  induction k generalizing c x with
  | zero => rfl
  | succ k ih =>
    have z (i j : Fin 3) : rot i j (fun _ => c) = fun _ => 0 := by
      funext y
      simp [rot]
    simp [density, z, ih]
private theorem acc (k : ℕ) (c : ℝ) : angularSq k (fun _ => c) = 4 * Real.pi * c ^ 2 := by
  simp [angularSq, dcc, intervalIntegral.integral_const]
  ring
private theorem rzz (c r : ℝ) : radial (fun _ => c) 0 r = fun _ => c := by
  funext x
  simp [radial]
private theorem wz (τ : ℝ) (k : ℕ) : weightedSq τ k (radial (fun _ => 0) 0) = fun _ => 0 := by
  funext r
  simp [weightedSq, rzz, acc]
private theorem const_not_mem {δ : ℝ} (hδ : δ < 0) (k : ℕ) : ¬ weightedMem δ k (radial (fun _ => 1) 0) := by
  intro h
  unfold weightedMem at h
  have j := h.mono_set Ioi_subset_Ici_self
  have e : weightedSq δ k (radial (fun _ => 1) 0) = fun r => (4 * Real.pi) * r ^ (-2 * δ - 1) := by
    funext r
    simp [weightedSq, rzz, acc, mul_comm]
  rw [e] at j
  have k := Integrable.const_mul j (4 * Real.pi)⁻¹
  have p : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have i : IntegrableOn (fun r : ℝ => r ^ (-2 * δ - 1)) (Ioi 1) := by
    unfold IntegrableOn at *
    simpa [← mul_assoc, inv_mul_cancel₀ p] using k
  have := (integrableOn_Ioi_rpow_iff (t := 1) (by norm_num)).mp i
  linarith
theorem OMA.solution : type_of% @OMA.S_mo_469935.main := by
  intro k hk δ hδ
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 1, contDiff_const, contDiff_const, contDiff_const, ?_, by simp, ?_, const_not_mem hδ.2 k, ?_⟩
  · intros; simp [lap]
  · rw [weightedMem, wz]; exact integrableOn_zero
  · intro C hC
    have hd : 0 < -δ := neg_pos.mpr hδ.2
    let r := (C + 1) ^ (-δ)⁻¹
    have s : 1 ≤ r := one_le_rpow (by linarith) (by positivity)
    have e : r ^ (-δ) = C + 1 := rpow_inv_rpow (by linarith) hd.ne'
    refine ⟨r, s, ?_⟩
    have g : radial (fun _ => 1) 1 r = fun _ => 0 := by funext x; simp [radial, iteratedDeriv_one]
    have p : 0 < sqrt 4 * sqrt Real.pi := by positivity
    simpa [weightedNorm, wz, rzz, acc, g, e] using
      (mul_lt_mul_of_pos_right (lt_add_one C) p)

