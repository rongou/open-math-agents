import OMAStatements.S_mo_481044
import Mathlib

open Finset OMA.S_mo_481044

theorem OMA.solution : type_of% @OMA.S_mo_481044.main := by
  intro d hd
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h => by simpa [i₀, i₁] using congrArg Fin.val h
  let u (t : ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
    if i = i₀ then Real.sin (2 * Real.pi * (x i₁ - t)) else if i = i₁ then 1 else 0
  let C (t : ℝ) (x : Fin d → ℝ) := 2 * Real.pi * Real.cos (2 * Real.pi * (x i₁ - t))
  have hut (t x i) : deriv (fun s => u s x i) t = if i = i₀ then -C t x else 0 := by
    by_cases hi : i = i₀
    · simp only [u, hi, ↓reduceIte, C]
      have ha : HasDerivAt (fun s => 2 * Real.pi * (x i₁ - s)) (-(2 * Real.pi)) t := by
        simpa using (((hasDerivAt_id t).const_sub (x i₁)).const_mul (2 * Real.pi))
      convert ha.sin.deriv using 1; ring
    · simp [u, hi]
  have hux (t x i j) : partialSpace u t x i j = if i = i₀ ∧ j = i₁ then C t x else 0 := by
    by_cases hi : i = i₀
    · by_cases hj : j = i₁
      · subst hj; simp only [partialSpace, u, hi, ↓reduceIte, and_self, Function.update_self, C]
        have ha : HasDerivAt (fun s => 2 * Real.pi * (s - t)) (2 * Real.pi) (x i₁) := by
          simpa using (((hasDerivAt_id (x i₁)).sub_const t).const_mul (2 * Real.pi))
        convert ha.sin.deriv using 1; ring
      · simp [partialSpace, u, hi, hj, Function.update_of_ne (Ne.symm hj)]
    · simp [partialSpace, u, hi]
  refine ⟨u, fun i => ?_, fun t x k => funext fun i => ?_, fun t x i => ?_, fun t x => sum_eq_zero fun i _ => ?_,
    ⟨0, 0, i₀, by rw [hut]; simp [C, Real.pi_pos.ne']⟩⟩
  · by_cases hi : i = i₀
    · simp only [u, hi, ↓reduceIte]; fun_prop
    · simp only [u, hi, ↓reduceIte]; exact contDiff_const
  · by_cases hi : i = i₀
    · simp only [u, hi, ↓reduceIte, show 2 * Real.pi * (x i₁ + k i₁ - t) = 2 * Real.pi * (x i₁ - t) + k i₁ * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
    · simp [u, hi]
  · rw [hut]; simp_rw [hux]
    by_cases hi : i = i₀ <;> simp [hi, mul_ite, u, h01.symm]
  · rw [hux, ite_eq_right_iff]; rintro ⟨rfl, h⟩; exact (h01 h).elim
