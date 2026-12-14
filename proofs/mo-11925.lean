import OMAStatements.S_mo_11925
import Mathlib
-- Credit: @pankajarm

namespace OMA.MO11925Aux
open Real OMA.S_mo_11925

lemma mode_deriv (ω t s : ℝ) :
    HasDerivAt (fun r => cos (ω * (r - t))) (-ω * sin (ω * (s - t))) s := by
  have h := ((hasDerivAt_id' s).sub_const t).const_mul ω |>.cos
  exact h.congr_deriv (by ring)

lemma mode_deriv2 (ω t s : ℝ) :
    HasDerivAt (fun r => -ω * sin (ω * (r - t))) (-ω ^ 2 * cos (ω * (s - t))) s := by
  have h := (((hasDerivAt_id' s).sub_const t).const_mul ω |>.sin).const_mul (-ω)
  exact h.congr_deriv (by ring)

end OMA.MO11925Aux

open Real OMA.MO11925Aux in
theorem OMA.solution : type_of% @OMA.S_mo_11925.main := by
  intro T ρ a b x y t W u hT hρ ha hb hx hy _ hR
  obtain ⟨q, v, hd, hs, hb0, hb1⟩ := hR
  set ω := Real.sqrt (2 * T / ρ) with hω
  have hω2 : ω ^ 2 = 2 * T / ρ := Real.sq_sqrt (by positivity)
  let m : ℝ → ℝ := fun r => cos (ω * (r - t))
  let m' : ℝ → ℝ := fun r => -ω * sin (ω * (r - t))
  let i0 : OMA.S_mo_11925.Index := (0, 0)
  refine ⟨fun x' y' s => u x' y' s + m s * OMA.S_mo_11925.phi i0 x' y', ?_, ?_⟩
  · refine ⟨fun i s => q i s + (if i = i0 then m s else 0),
      fun i s => v i s + (if i = i0 then m' s else 0), ?_, ?_, ?_, ?_⟩
    · intro i s
      obtain ⟨h1, h2⟩ := hd i s
      by_cases hi : i = i0
      · subst hi
        simp only [↓reduceIte]
        refine ⟨h1.add (mode_deriv ω t s), ?_⟩
        have h3 := h2.add (mode_deriv2 ω t s)
        have e : (fun r => v i0 r + m' r - 4 / (π ^ 2 * ρ) * OMA.S_mo_11925.phi i0 a b * W r) =
            (fun r => v i0 r - 4 / (π ^ 2 * ρ) * OMA.S_mo_11925.phi i0 a b * W r) +
              (fun r => -ω * sin (ω * (r - t))) := by
          funext r; simp only [m', Pi.add_apply]; ring
        rw [e]
        refine h3.congr_deriv ?_
        simp only [m, i0, OMA.S_mo_11925.eigen]
        rw [hω2]; push_cast; field_simp; ring
      · simp only [hi, if_false, add_zero]
        exact ⟨h1, h2⟩
    · intro x' hx' y' hy' s
      have h1 := hs x' hx' y' hy' s
      have h2 : HasSum (fun i => (if i = i0 then m s else 0) * OMA.S_mo_11925.phi i x' y')
          (m s * OMA.S_mo_11925.phi i0 x' y') := by
        have h := hasSum_single (f := fun i => (if i = i0 then m s else 0) *
          OMA.S_mo_11925.phi i x' y') i0 (fun j hj => by simp [hj])
        simpa using h
      beta_reduce
      have e2 : (fun i => (q i s + (if i = i0 then m s else 0)) * OMA.S_mo_11925.phi i x' y') =
          fun i => q i s * OMA.S_mo_11925.phi i x' y' +
            (if i = i0 then m s else 0) * OMA.S_mo_11925.phi i x' y' := by
        funext i; ring
      rw [e2]
      exact h1.add h2
    · intro y' s
      refine ⟨?_, ?_⟩
      · simp [(hb0 y' s).1, OMA.S_mo_11925.phi]
      · simp [(hb0 y' s).2, OMA.S_mo_11925.phi]
    · intro x' s
      refine ⟨?_, ?_⟩
      · simp [(hb1 x' s).1, OMA.S_mo_11925.phi]
      · simp [(hb1 x' s).2, OMA.S_mo_11925.phi]
  · have hsx : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hsy : 0 < sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    simp only [m, i0, OMA.S_mo_11925.phi, sub_self, mul_zero, cos_zero, one_mul]
    norm_num
    exact ⟨hsx.ne', hsy.ne'⟩
