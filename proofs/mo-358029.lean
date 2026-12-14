import OMAStatements.S_mo_358029
import Mathlib

open Complex in
theorem OMA.aux358029 (c : ℂ) (hper : Complex.exp (c * (2 * Real.pi)) = 1) (hc : c + I ≠ 0)
    (hper2 : Complex.exp ((c + I) * (2 * Real.pi)) = 1) :
    (∫ t in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..2 * Real.pi,
      (OMA.S_mo_358029.G t s : ℂ) * (Complex.exp (c * s) * Complex.exp (Complex.I * t))) = 0 := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, ∀ u, F u = (OMA.S_mo_358029.G u 0 : ℂ) * Complex.exp (-(c * u)) :=
    ⟨_, fun _ => rfl⟩
  have hG : ∀ t s : ℝ, OMA.S_mo_358029.G t s = OMA.S_mo_358029.G (t - s) 0 := by
    intro t s; simp [OMA.S_mo_358029.G]
  have hGp : ∀ u : ℝ, OMA.S_mo_358029.G (u + 2 * Real.pi) 0 = OMA.S_mo_358029.G u 0 := by
    intro u
    unfold OMA.S_mo_358029.G
    have : (u + 2 * Real.pi - 0) / 2 = (u - 0) / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, neg_sq]
  have hFp : Function.Periodic F (2 * Real.pi) := by
    intro u
    rw [hF, hF, hGp]
    congr 1
    have : -(c * ((u + 2 * Real.pi : ℝ) : ℂ)) = -(c * u) + -(c * (2 * Real.pi)) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_neg (c * (2 * Real.pi)), hper]
    simp
  have key : ∀ t : ℝ, (∫ s in (0 : ℝ)..2 * Real.pi,
      (OMA.S_mo_358029.G t s : ℂ) * (Complex.exp (c * s) * Complex.exp (Complex.I * t))) =
      (∫ u in (0 : ℝ)..2 * Real.pi, F u) * Complex.exp ((c + I) * t) := by
    intro t
    have e : ∀ s : ℝ, (OMA.S_mo_358029.G t s : ℂ) * (Complex.exp (c * s) * Complex.exp (Complex.I * t))
        = (fun u : ℝ => F u * Complex.exp ((c + I) * t)) (t - s) := by
      intro s
      simp only [hF]
      rw [hG t s, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => F u * Complex.exp ((c + I) * t)) t,
      intervalIntegral.integral_mul_const]
    congr 1
    have := hFp.intervalIntegral_add_eq (t - 2 * Real.pi) 0
    simpa using this
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
  rw [show ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi by push_cast; rfl, hper2]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_358029.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold OMA.S_mo_358029.G
    have hm : MeromorphicOn (fun s : ℝ => 4 * Real.sin ((t - s) / 2) ^ 2) (Set.uIcc 0 (2 * Real.pi)) := by
      intro x _
      apply AnalyticAt.meromorphicAt
      fun_prop
    have h1 := hm.intervalIntegrable_log
    exact (h1.sub intervalIntegrable_const).const_mul _
  · have := OMA.aux358029 Complex.I (by
      rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring]
      exact Complex.exp_two_pi_mul_I) (by
        intro h
        have := congrArg Complex.im h
        simp at this) (by
      rw [show (Complex.I + Complex.I) * (2 * (Real.pi : ℂ)) = ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I 2)
    exact this
  · have := OMA.aux358029 (2 * Complex.I) (by
      rw [show 2 * Complex.I * (2 * (Real.pi : ℂ)) = ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I 2) (by
        intro h
        have := congrArg Complex.im h
        simp at this
        norm_num at this) (by
      rw [show (2 * Complex.I + Complex.I) * (2 * (Real.pi : ℂ)) = ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I 3)
    exact this
