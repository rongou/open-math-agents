import OMAStatements.S_mo_324153

namespace OMA.H324153

lemma key (p f m d n : ℕ) (hp : p.Prime) (hd : 0 < d) (a b : ℤ) (i : ℕ)
    (h : ((p:ℝ)^f)^((n:ℝ)/2) * (a:ℝ) = ((p:ℝ)^f)^((m:ℝ)/d) * ((p:ℝ)^f)^i * (b:ℝ)) :
    ((p:ℤ)^f)^(n*d) * a^(2*d) = ((p:ℤ)^f)^(2*m) * ((p:ℤ)^f)^(2*d*i) * b^(2*d) := by
  have hq : (0:ℝ) < (p:ℝ)^f := by have := hp.pos; positivity
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have := congrArg (·^(2*d)) h
  simp only [mul_pow] at this
  have e1 : (((p:ℝ)^f)^((n:ℝ)/2))^(2*d) = ((p:ℝ)^f)^(n*d) := by
    rw [← Real.rpow_natCast _ (2*d), ← Real.rpow_mul hq.le, ← Real.rpow_natCast ((p:ℝ)^f) (n*d)]
    congr 1; push_cast; ring
  have e2 : (((p:ℝ)^f)^((m:ℝ)/d))^(2*d) = ((p:ℝ)^f)^(2*m) := by
    rw [← Real.rpow_natCast _ (2*d), ← Real.rpow_mul hq.le, ← Real.rpow_natCast ((p:ℝ)^f) (2*m)]
    congr 1; push_cast; field_simp
  have e3 : (((p:ℝ)^f)^i)^(2*d) = ((p:ℝ)^f)^(2*d*i) := by
    rw [← pow_mul]; congr 1; ring
  rw [e1, e2, e3] at this
  exact_mod_cast this

lemma val (p f m d n : ℕ) (hp : p.Prime) (hf : 0 < f) (hd : 0 < d) (a b : ℤ) (i : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ((p:ℤ)^f)^(n*d) * a^(2*d) = ((p:ℤ)^f)^(2*m) * ((p:ℤ)^f)^(2*d*i) * b^(2*d)) :
    (n:ℚ)/2 - i + (padicValInt p a : ℚ)/f = (m:ℚ)/d + (padicValInt p b : ℚ)/f := by
  have hF := Fact.mk hp
  have hQ : ((p:ℚ)^f)^(n*d) * (a:ℚ)^(2*d) = ((p:ℚ)^f)^(2*m) * ((p:ℚ)^f)^(2*d*i) * (b:ℚ)^(2*d) := by
    exact_mod_cast h
  rw [← pow_mul, ← pow_mul, ← pow_mul] at hQ
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hv := congrArg (padicValRat p) hQ
  rw [padicValRat.mul (pow_ne_zero _ hp0) (pow_ne_zero _ ha'),
    padicValRat.mul (mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hp0)) (pow_ne_zero _ hb'),
    padicValRat.mul (pow_ne_zero _ hp0) (pow_ne_zero _ hp0),
    padicValRat.pow, padicValRat.pow, padicValRat.pow, padicValRat.pow,
    padicValRat.pow, padicValRat.self hp.one_lt, padicValRat.of_int, padicValRat.of_int] at hv
  have hv' := congrArg (fun z : ℤ => (z:ℚ)) hv
  have hfq : (f:ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast at hv'
  field_simp
  linear_combination hv'

end OMA.H324153

open OMA.H324153 in
theorem OMA.solution : type_of% @OMA.S_mo_324153.main := by
  intro p f m d hp hf hd P Q ⟨i0, hi0⟩ hE
  have K : ∀ i, ((p:ℤ)^f)^(P.natDegree*d) * (P.coeff i)^(2*d)
      = ((p:ℤ)^f)^(2*m) * ((p:ℤ)^f)^(2*d*i) * (Q.coeff i)^(2*d) :=
    fun i => key p f m d P.natDegree hp hd _ _ i (hE i)
  have nz : ∀ i, P.coeff i ≠ 0 → Q.coeff i ≠ 0 := by
    intro i h hq
    have := K i
    rw [hq] at this
    simp [hp.ne_zero, h, hd.ne'] at this
  have nz' : ∀ i, Q.coeff i ≠ 0 → P.coeff i ≠ 0 := by
    intro i h hq
    have := K i
    rw [hq] at this
    simp [hp.ne_zero, h, hd.ne'] at this
  have hQ0 : Q.coeff i0 ≠ 0 := by
    intro h; apply hi0; rw [h]; exact dvd_zero _
  constructor
  · refine ⟨i0, nz' i0 hQ0, ?_⟩
    rw [val p f m d _ hp hf hd _ _ i0 (nz' i0 hQ0) hQ0 (K i0)]
    have := Fact.mk hp
    rw [padicValInt.eq_zero_of_not_dvd hi0]; simp
  · rintro y ⟨i, hi, rfl⟩
    rw [val p f m d _ hp hf hd _ _ i hi (nz i hi) (K i)]
    have : (0:ℚ) ≤ (padicValInt p (Q.coeff i) : ℚ) / f := by positivity
    linarith
