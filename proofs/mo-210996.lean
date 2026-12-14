import OMAStatements.S_mo_210996
import Mathlib

namespace W261
open MvPolynomial

noncomputable def Hm : MvPolynomial (Fin 4) ℝ :=
  (X 0 ^ 2 + X 1 ^ 2) + X 3 * ((X 0 ^ 2 + X 1 ^ 2 - 1) ^ 2 + X 2 ^ 2 + X 3 ^ 2)

theorem vf (x : Fin 4 → ℝ) : OMA.S_mo_210996.hamiltonianVF Hm x =
    ![2 * x 1 * (1 + 2 * x 3 * (x 0 ^ 2 + x 1 ^ 2 - 1)),
      -(2 * x 0 * (1 + 2 * x 3 * (x 0 ^ 2 + x 1 ^ 2 - 1))),
      (x 0 ^ 2 + x 1 ^ 2 - 1) ^ 2 + x 2 ^ 2 + 3 * x 3 ^ 2,
      -(2 * x 2 * x 3)] := by
  ext i
  fin_cases i <;>
  simp [OMA.S_mo_210996.hamiltonianVF, Hm, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X] <;> ring

def Cc : Set (Fin 4 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0 ∧ x 3 = 0}

theorem range_eq (γ : ℝ → (Fin 4 → ℝ))
    (hd : ∀ t, HasDerivAt γ (OMA.S_mo_210996.hamiltonianVF Hm (γ t)) t)
    (T : ℝ) (hT : 0 < T) (hp : ∀ t, γ (t + T) = γ t) : Set.range γ = Cc := by
  have hc : ∀ t (i : Fin 4), HasDerivAt (fun s => γ s i)
      (OMA.S_mo_210996.hamiltonianVF Hm (γ t) i) t := fun t i => (hasDerivAt_pi.1 (hd t)) i
  have h2 : ∀ t, HasDerivAt (fun s => γ s 2)
      ((γ t 0 ^ 2 + γ t 1 ^ 2 - 1) ^ 2 + γ t 2 ^ 2 + 3 * γ t 3 ^ 2) t := by
    intro t
    have := hc t 2
    rw [vf] at this
    simpa using this
  have hmono : Monotone (fun s => γ s 2) := by
    apply monotone_of_deriv_nonneg (fun t => (h2 t).differentiableAt)
    intro t
    rw [(h2 t).deriv]
    positivity
  have hper : Function.Periodic (fun s => γ s 2) T := fun t => by simp [hp]
  have hle : ∀ s t, γ t 2 ≤ γ s 2 := by
    intro s t
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / T)
    have h1 : t ≤ s + n * T := by
      rw [div_lt_iff₀ hT] at hn
      linarith
    have := hmono h1
    have h3 := (hper.nat_mul n) s
    simp only at this h3
    linarith
  have hz : ∀ t, (γ t 0 ^ 2 + γ t 1 ^ 2 - 1) ^ 2 + γ t 2 ^ 2 + 3 * γ t 3 ^ 2 = 0 := by
    intro t
    have hcst : (fun s => γ s 2) = fun _ => γ t 2 :=
      funext fun s => le_antisymm (hle t s) (hle s t)
    have h0 : HasDerivAt (fun s => γ s 2) 0 t := by
      rw [hcst]; exact hasDerivAt_const _ _
    exact (h2 t).unique h0
  have hI : ∀ t, γ t 0 ^ 2 + γ t 1 ^ 2 = 1 := by
    intro t
    have := hz t
    nlinarith [sq_nonneg (γ t 0 ^ 2 + γ t 1 ^ 2 - 1), sq_nonneg (γ t 2), sq_nonneg (γ t 3)]
  have h2z : ∀ t, γ t 2 = 0 := by
    intro t
    have := hz t
    nlinarith [sq_nonneg (γ t 0 ^ 2 + γ t 1 ^ 2 - 1), sq_nonneg (γ t 2), sq_nonneg (γ t 3)]
  have h3z : ∀ t, γ t 3 = 0 := by
    intro t
    have := hz t
    nlinarith [sq_nonneg (γ t 0 ^ 2 + γ t 1 ^ 2 - 1), sq_nonneg (γ t 2), sq_nonneg (γ t 3)]
  have hd0 : ∀ t, HasDerivAt (fun s => γ s 0) (2 * γ t 1) t := by
    intro t
    have := hc t 0
    rw [vf] at this
    simpa [h3z t] using this
  have hd1 : ∀ t, HasDerivAt (fun s => γ s 1) (-(2 * γ t 0)) t := by
    intro t
    have := hc t 1
    rw [vf] at this
    simpa [h3z t] using this
  have hcos : ∀ t, HasDerivAt (fun s => Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t := by
    intro t
    simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).cos
  have hsin : ∀ t, HasDerivAt (fun s => Real.sin (2 * s)) (Real.cos (2 * t) * 2) t := by
    intro t
    simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).sin
  let w : ℝ → ℝ := fun s => γ s 0 * Real.cos (2 * s) - γ s 1 * Real.sin (2 * s)
  let v : ℝ → ℝ := fun s => γ s 0 * Real.sin (2 * s) + γ s 1 * Real.cos (2 * s)
  have hw : ∀ t, HasDerivAt w 0 t := by
    intro t
    have := ((hd0 t).mul (hcos t)).sub ((hd1 t).mul (hsin t))
    exact this.congr_deriv (by ring)
  have hv : ∀ t, HasDerivAt v 0 t := by
    intro t
    have := ((hd0 t).mul (hsin t)).add ((hd1 t).mul (hcos t))
    exact this.congr_deriv (by ring)
  have hwc := is_const_of_deriv_eq_zero (fun t => (hw t).differentiableAt)
    (fun t => (hw t).deriv)
  have hvc := is_const_of_deriv_eq_zero (fun t => (hv t).differentiableAt)
    (fun t => (hv t).deriv)
  set a0 := γ 0 0 with ha0
  set b0 := γ 0 1 with hb0
  have hw0 : ∀ t, w t = a0 := fun t => by rw [hwc t 0]; simp [w, ha0]
  have hv0 : ∀ t, v t = b0 := fun t => by rw [hvc t 0]; simp [v, hb0]
  have hab : a0 ^ 2 + b0 ^ 2 = 1 := hI 0
  have hx0 : ∀ t, γ t 0 = a0 * Real.cos (2 * t) + b0 * Real.sin (2 * t) := by
    intro t
    have e1 := hw0 t
    have e2 := hv0 t
    have hcs := Real.sin_sq_add_cos_sq (2 * t)
    simp only [w, v] at e1 e2
    linear_combination Real.cos (2 * t) * e1 + Real.sin (2 * t) * e2 - γ t 0 * hcs
  have hx1 : ∀ t, γ t 1 = b0 * Real.cos (2 * t) - a0 * Real.sin (2 * t) := by
    intro t
    have e1 := hw0 t
    have e2 := hv0 t
    have hcs := Real.sin_sq_add_cos_sq (2 * t)
    simp only [w, v] at e1 e2
    linear_combination (-Real.sin (2 * t)) * e1 + Real.cos (2 * t) * e2 - γ t 1 * hcs
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨hI t, h2z t, h3z t⟩
  · rintro ⟨hy, hy2, hy3⟩
    set p := y 0 * a0 + y 1 * b0
    set q := y 1 * a0 - y 0 * b0
    have hpq : p ^ 2 + q ^ 2 = 1 := by
      have : p ^ 2 + q ^ 2 = (y 0 ^ 2 + y 1 ^ 2) * (a0 ^ 2 + b0 ^ 2) := by ring
      rw [this, hy, hab]; ring
    let z : ℂ := ⟨p, q⟩
    have hzn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk]
      rw [show p * p + q * q = 1 by nlinarith [hpq]]
      simp
    have hz0 : z ≠ 0 := by
      intro h; rw [h] at hzn; simp at hzn
    have hc1 : Real.cos (Complex.arg z) = p := by
      rw [Complex.cos_arg hz0, hzn]; simp [z]
    have hs1 : Real.sin (Complex.arg z) = q := by
      rw [Complex.sin_arg, hzn]; simp [z]
    refine ⟨-(Complex.arg z) / 2, ?_⟩
    have e2 : 2 * (-(Complex.arg z) / 2) = -(Complex.arg z) := by ring
    funext i
    fin_cases i
    · show γ _ 0 = y 0
      rw [hx0, e2, Real.cos_neg, Real.sin_neg, hc1, hs1]
      simp only [p, q]
      linear_combination (y 0) * hab
    · show γ _ 1 = y 1
      rw [hx1, e2, Real.cos_neg, Real.sin_neg, hc1, hs1]
      simp only [p, q]
      linear_combination (y 1) * hab
    · show γ _ 2 = y 2
      rw [h2z, hy2]
    · show γ _ 3 = y 3
      rw [h3z, hy3]

end W261

theorem OMA.solution : type_of% @OMA.S_mo_210996.main := by
  refine ⟨W261.Hm, ?_, ?_⟩
  · apply (Set.finite_singleton W261.Cc).subset
    rintro O ⟨γ, hd, ⟨T, hT, hp⟩, _, rfl⟩
    exact W261.range_eq γ hd T hT hp
  · let γ : ℝ → (Fin 4 → ℝ) := fun t => ![Real.cos (2 * t), -Real.sin (2 * t), 0, 0]
    have hd : ∀ t, HasDerivAt γ (OMA.S_mo_210996.hamiltonianVF W261.Hm (γ t)) t := by
      intro t
      rw [W261.vf]
      apply hasDerivAt_pi.2
      intro i
      fin_cases i
      · have := ((hasDerivAt_id' t).const_mul (2 : ℝ)).cos
        refine this.congr_deriv ?_
        simp [γ]
        ring
      · have := (((hasDerivAt_id' t).const_mul (2 : ℝ)).sin).neg
        refine this.congr_deriv ?_
        simp [γ]
        ring
      · simpa [γ] using hasDerivAt_const t (0 : ℝ)
      · simpa [γ] using hasDerivAt_const t (0 : ℝ)
    have hp : ∀ t, γ (t + Real.pi) = γ t := by
      intro t
      have e : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
      simp only [γ, e, Real.cos_add_two_pi, Real.sin_add_two_pi]
    refine ⟨Set.range γ, γ, hd, ⟨Real.pi, Real.pi_pos, hp⟩, ⟨Real.pi / 2, ?_⟩, rfl⟩
    intro h
    have := congrFun h 0
    have e : 2 * (Real.pi / 2) = Real.pi := by ring
    simp [γ, e] at this
    norm_num at this

