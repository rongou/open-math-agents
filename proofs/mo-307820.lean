import OMAStatements.S_mo_307820

open Polynomial

namespace OMA.S_mo_307820

lemma objective_eq (P : ℂ[X]) (z : ℂ) :
    objective P z = ((weightedPolynomial P).eval z).re := by
  unfold objective weightedPolynomial
  rw [eval_multisetSum, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro w _
  simp only [Function.comp_apply, eval_mul, eval_C, eval_comp, eval_X]
  ring

lemma crit_eval (Q : ℂ[X]) (z : ℂ) (hz : ‖z‖ = 1) :
    (criticalPolynomial Q).eval z =
      z ^ (X * Q.derivative).natDegree * ((X * Q.derivative).eval z
        - star ((X * Q.derivative).eval z)) := by
  unfold criticalPolynomial
  simp only
  set p := X * Q.derivative
  set d := p.natDegree
  rw [eval_sub, eval_mul, eval_pow, eval_X, eval_sum, mul_sub]
  congr 1
  rw [eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, star_sum, Finset.mul_sum]
  simp only [eval_monomial, star_mul', star_pow]
  apply Finset.sum_congr rfl
  intro k hk
  have hkd : k ≤ d := le_natDegree_of_mem_supp k hk
  have hzz : star z * z = 1 := by
    have := Complex.conj_mul' z
    rw [hz] at this
    simpa using this
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkd
  rw [hm, Nat.add_sub_cancel_left, pow_add]
  have : z ^ k * star z ^ k = 1 := by rw [← mul_pow, mul_comm, hzz, one_pow]
  linear_combination (-(star (p.coeff k) * z ^ m)) * this

lemma hasDerivAt_g (Q : ℂ[X]) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => (Q.eval (Complex.exp (t * Complex.I))).re)
      (-((X * Q.derivative).eval (Complex.exp (θ * Complex.I))).im) θ := by
  have h1 : HasDerivAt (fun t : ℂ => Complex.exp (t * Complex.I))
      (Complex.exp (θ * Complex.I) * Complex.I) (θ : ℂ) := by
    have := ((hasDerivAt_id (θ : ℂ)).mul_const Complex.I).cexp
    simpa using this
  have h2 := (Q.hasDerivAt (Complex.exp (θ * Complex.I))).comp (θ : ℂ) h1
  have h3 := h2.real_of_complex
  have e : ∀ a b : ℂ, -(a * b).im = (b * (a * Complex.I)).re := by
    intro a b; simp [Complex.mul_re, Complex.mul_im]; ring
  convert h3 using 1
  · rfl
  · rw [eval_mul, eval_X]
    exact e _ _

lemma star_eq_of_im {w : ℂ} (h : w.im = 0) : star w = w := by
  apply Complex.ext <;> simp [h]

theorem mainAux : ∀ P : ℂ[X], P ≠ 0 → (∀ z, P.IsRoot z → ‖z‖ ≤ 1) →
    ∃ z ∈ candidates (weightedPolynomial P),
      IsLeast (objective P '' {w | ‖w‖ = 1}) (objective P z) ∧
      ∀ w ∈ candidates (weightedPolynomial P), objective P z ≤ objective P w := by
  intro P _ _
  set Q := weightedPolynomial P with hQ
  have hobj : ∀ z, objective P z = (Q.eval z).re := fun z => objective_eq P z
  have hcand : ∀ w ∈ candidates Q, ‖w‖ = 1 := by
    intro w hw
    unfold candidates at hw
    split_ifs at hw
    · simp at hw; simp [hw]
    · exact (Finset.mem_filter.1 hw).2
  suffices H : ∃ z ∈ candidates Q, ∀ w, ‖w‖ = 1 → (Q.eval z).re ≤ (Q.eval w).re by
    obtain ⟨z, hz, hle⟩ := H
    refine ⟨z, hz, ⟨⟨z, hcand z hz, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [hobj, hobj]; exact hle w hw
    · intro w hw
      rw [hobj, hobj]; exact hle w (hcand w hw)
  set g : ℝ → ℝ := fun t : ℝ => (Q.eval (Complex.exp (t * Complex.I))).re with hg
  by_cases hc : criticalPolynomial Q = 0
  · refine ⟨1, by simp [candidates, hc], ?_⟩
    have hconst : ∀ x y, g x = g y := by
      apply is_const_of_deriv_eq_zero
      · intro t; exact (hasDerivAt_g Q t).differentiableAt
      · intro t
        rw [(hasDerivAt_g Q t).deriv]
        have h := crit_eval Q (Complex.exp (t * Complex.I)) (Complex.norm_exp_ofReal_mul_I t)
        rw [hc, eval_zero, eq_comm, mul_eq_zero] at h
        rcases h with h | h
        · exact absurd (pow_eq_zero_iff'.1 h).1 (Complex.exp_ne_zero _)
        · rw [sub_eq_zero] at h
          have := congrArg Complex.im h
          simp at this
          simp; linarith
    intro w hw
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff w).1 hw
    have := hconst 0 θ
    simp only [hg, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at this
    exact this.le
  · have hcont : Continuous fun z => (Q.eval z).re := Complex.continuous_re.comp Q.continuous
    obtain ⟨z0, hz0, hmin⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
    have hz0' : ‖z0‖ = 1 := by simpa using hz0
    have key : ∀ z, ‖z‖ = 1 → (Q.eval z0).re ≤ (Q.eval z).re :=
      fun z hz => hmin (by simpa using hz)
    refine ⟨z0, ?_, key⟩
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff z0).1 hz0'
    have hloc : IsLocalMin g θ := by
      apply Filter.Eventually.of_forall
      intro t
      simp only [hg, hθ]
      exact key _ (Complex.norm_exp_ofReal_mul_I t)
    have h0 := hloc.hasDerivAt_eq_zero (hasDerivAt_g Q θ)
    rw [hθ, neg_eq_zero] at h0
    unfold candidates
    rw [if_neg hc, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hc]
    refine ⟨?_, hz0'⟩
    rw [IsRoot, crit_eval Q z0 hz0', star_eq_of_im h0, sub_self, mul_zero]

end OMA.S_mo_307820

theorem OMA.solution : type_of% @OMA.S_mo_307820.main := OMA.S_mo_307820.mainAux
