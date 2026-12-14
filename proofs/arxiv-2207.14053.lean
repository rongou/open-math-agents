import OMAStatements.S_arxiv_2207_14053

open OMA.S_arxiv_2207_14053
open Polynomial Set Filter MeasureTheory
open scoped Topology Interval

private noncomputable def p : ℤ[X] :=
  C 6 * X ^ 0 + C 3 * X ^ 1 + C 3 * X ^ 2 + C 2 * X ^ 3

private lemma pc (i : ℕ) :
    p.coeff i = (if i = 0 then 6 else 0) + (if i = 1 then 3 else 0) +
      (if i = 2 then 3 else 0) + (if i = 3 then 2 else 0) := by
  simp only [p, coeff_add, coeff_C_mul_X_pow]

private lemma pd : p.natDegree = 3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold p
    repeat' apply natDegree_add_le_of_degree_le
    all_goals exact (natDegree_C_mul_X_pow_le _ _).trans (by decide)
  · norm_num [pc]

private lemma pirr : Irreducible p := by
  apply irreducible_of_eisenstein_criterion (P := Ideal.span { (3 : ℤ) })
  · apply (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).2
    exact Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
  · rw [leadingCoeff, pd, Ideal.mem_span_singleton]
    norm_num [pc]
  · intro i hi
    have hne : p ≠ 0 := by
      intro h
      have hh := pd
      simp [h] at hh
    rw [degree_eq_natDegree hne, pd] at hi
    have hi' : i < 3 := by exact_mod_cast hi
    rw [Ideal.mem_span_singleton]
    interval_cases i <;> norm_num [pc]
  · exact natDegree_pos_iff_degree_pos.mp (by rw [pd]; decide)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [pc]
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1 := hr 1
    have h3 := hr 3
    norm_num [pc] at h1 h3
    exact isUnit_of_dvd_one (by simpa using dvd_sub h1 h3)

private lemma bv (a b : ℤ) :
    binaryValue 3 p a b = 6*a^3 + 3*a^2*b + 3*a*b^2 + 2*b^3 := by
  simp [binaryValue, Finset.sum_range_succ, pc]

private lemma cnt (M : ℕ) (T : ℝ) : primeCount 3 p M T = 0 := by
  unfold primeCount
  have he : {x : ℕ × ℕ | 0 < x.1 ∧ 0 < x.2 ∧
    (binaryValue 3 p x.1 x.2).toNat.Prime ∧
    (binaryValue 3 p x.1 x.2).toNat < M ∧ (x.2 : ℝ) / x.1 < T} = ∅ := by
    ext ⟨a,b⟩
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    rintro ⟨ha,hb,hpr,_,_⟩
    let z := binaryValue 3 p a b
    have hapos : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hbpos : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have hz : 2 < z := by
      dsimp [z]
      rw [bv]
      have h1 : (1 : ℤ) ≤ (a : ℤ)^3 := one_le_pow₀ hapos
      have h2 : 0 ≤ 3 * (a : ℤ)^2 * b := by positivity
      have h3 : 0 ≤ 3 * (a : ℤ) * (b : ℤ)^2 := by positivity
      have h4 : 0 ≤ 2 * (b : ℤ)^3 := by positivity
      linarith
    have hd : (2 : ℤ) ∣ z := by
      change ((2 : ℕ) : ℤ) ∣ z
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp [z]
      rw [bv]
      push_cast
      have h : ∀ x y : ZMod 2, 6*x^3 + 3*x^2*y + 3*x*y^2 + 2*y^3 = 0 := by decide
      exact h _ _
    have hd' : 2 ∣ z.toNat := by
      apply Int.natCast_dvd_natCast.mp
      simpa [Int.toNat_of_nonneg (by linarith : 0 ≤ z)] using hd
    have hpr' : z.toNat.Prime := hpr
    have hh := (hpr'.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp hd'
    omega
  rw [he, ncard_empty]

private lemma ev (t : ℝ) :
    p.eval₂ (Int.castRingHom ℝ) t = 6 + 3*t + 3*t^2 + 2*t^3 := by
  norm_num [p, eval₂_add, eval₂_mul, eval₂_pow]

private lemma evpos (t : ℝ) (ht : 0 ≤ t) :
    0 < 6 + 3*t + 3*t^2 + 2*t^3 := by positivity

private lemma weight (t : ℝ) (ht : 0 ≤ t) :
    slopeWeight 3 p t = (6 + 3*t + 3*t^2 + 2*t^3) ^ (-(2 : ℝ) / 3) := by
  unfold slopeWeight
  rw [ev, if_pos (evpos t ht)]
  norm_num

private lemma mass (T : ℝ) (hT : 0 < T) : 0 < slopeMass 3 p T := by
  unfold slopeMass
  apply intervalIntegral.integral_pos hT
  · have hc : Continuous (fun t : ℝ => 6 + 3*t + 3*t^2 + 2*t^3) := by fun_prop
    apply (hc.continuousOn.rpow_const (p := -(2 : ℝ) / 3)
      (fun x hx => Or.inl (ne_of_gt (evpos x hx.1)))).congr
    exact fun x hx => weight x hx.1
  · intro x hx
    rw [weight x hx.1.le]
    exact (Real.rpow_pos_of_pos (evpos x hx.1.le) _).le
  · refine ⟨0, ⟨le_rfl, hT.le⟩, ?_⟩
    rw [weight 0 le_rfl]
    exact Real.rpow_pos_of_pos (evpos 0 le_rfl) _

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_14053.main) := by
  intro h
  have ht := h 3 p (by decide) (Or.inl ⟨pirr,pd⟩) 1 2 (by norm_num)
    (by norm_num) (mass 2 (by norm_num))
  have hz : Tendsto (fun M : ℕ => (primeCount 3 p M 1 : ℝ) / primeCount 3 p M 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa [cnt] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hh := tendsto_nhds_unique ht hz
  have hp := div_pos (mass 1 (by norm_num)) (mass 2 (by norm_num))
  linarith
