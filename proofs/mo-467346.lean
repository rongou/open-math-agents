import OMAStatements.S_mo_467346

private lemma mode_energy_conservation (ω a b t : ℝ) (hω : 0 < ω) :
    ω ^ 2 * (a * Real.cos (ω * t) + (b / ω) * Real.sin (ω * t)) ^ 2 +
    (-(a * ω) * Real.sin (ω * t) + b * Real.cos (ω * t)) ^ 2 =
    ω ^ 2 * a ^ 2 + b ^ 2 := by
  have hωne : ω ≠ 0 := ne_of_gt hω
  have hsc : Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * t)
  field_simp [hωne]
  nlinarith [hsc]

theorem OMA.solution : type_of% @OMA.S_mo_467346.main := by
  intro lam a b hlam hsum
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i t
    have hω : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (hlam i)
    have hωne : Real.sqrt (lam i) ≠ 0 := ne_of_gt hω
    have h1 : HasDerivAt (fun x => Real.sqrt (lam i) * x) (Real.sqrt (lam i)) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt (lam i))
    have hcos : HasDerivAt (fun x => a i * Real.cos (Real.sqrt (lam i) * x))
        (a i * (-Real.sin (Real.sqrt (lam i) * t) * Real.sqrt (lam i))) t :=
      ((Real.hasDerivAt_cos (Real.sqrt (lam i) * t)).comp t h1).const_mul (a i)
    have hsin : HasDerivAt (fun x => (b i / Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * x))
        ((b i / Real.sqrt (lam i)) * (Real.cos (Real.sqrt (lam i) * t) * Real.sqrt (lam i))) t :=
      ((Real.hasDerivAt_sin (Real.sqrt (lam i) * t)).comp t h1).const_mul (b i / Real.sqrt (lam i))
    have hadd : HasDerivAt (fun x => a i * Real.cos (Real.sqrt (lam i) * x) +
        (b i / Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * x))
        (a i * (-Real.sin (Real.sqrt (lam i) * t) * Real.sqrt (lam i)) +
        (b i / Real.sqrt (lam i)) * (Real.cos (Real.sqrt (lam i) * t) * Real.sqrt (lam i))) t :=
      hcos.add hsin
    refine hadd.congr_deriv ?_
    have hdiv : b i / Real.sqrt (lam i) * (Real.cos (Real.sqrt (lam i) * t) * Real.sqrt (lam i)) =
        b i * Real.cos (Real.sqrt (lam i) * t) := by
      rw [mul_comm (Real.cos _), ← mul_assoc, div_mul_cancel₀ _ hωne]
    rw [hdiv]
    ring
  · intro i t
    have hω : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (hlam i)
    have hωne : Real.sqrt (lam i) ≠ 0 := ne_of_gt hω
    have hsq : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt (le_of_lt (hlam i))
    have h1 : HasDerivAt (fun x => Real.sqrt (lam i) * x) (Real.sqrt (lam i)) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt (lam i))
    have hsin : HasDerivAt (fun x => -(a i * Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * x))
        (-(a i * Real.sqrt (lam i)) * (Real.cos (Real.sqrt (lam i) * t) * Real.sqrt (lam i))) t :=
      ((Real.hasDerivAt_sin (Real.sqrt (lam i) * t)).comp t h1).const_mul (-(a i * Real.sqrt (lam i)))
    have hcos : HasDerivAt (fun x => b i * Real.cos (Real.sqrt (lam i) * x))
        (b i * (-Real.sin (Real.sqrt (lam i) * t) * Real.sqrt (lam i))) t :=
      ((Real.hasDerivAt_cos (Real.sqrt (lam i) * t)).comp t h1).const_mul (b i)
    have hadd : HasDerivAt (fun x => -(a i * Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * x) +
        b i * Real.cos (Real.sqrt (lam i) * x))
        (-(a i * Real.sqrt (lam i)) * (Real.cos (Real.sqrt (lam i) * t) * Real.sqrt (lam i)) +
        b i * (-Real.sin (Real.sqrt (lam i) * t) * Real.sqrt (lam i))) t :=
      hsin.add hcos
    refine hadd.congr_deriv ?_
    have hdiv : lam i * (b i / Real.sqrt (lam i)) = b i * Real.sqrt (lam i) := by
      calc lam i * (b i / Real.sqrt (lam i))
          = (Real.sqrt (lam i) * Real.sqrt (lam i)) * (b i / Real.sqrt (lam i)) := by rw [← sq, hsq]
        _ = (b i * Real.sqrt (lam i)) * (Real.sqrt (lam i) / Real.sqrt (lam i)) := by ring
        _ = b i * Real.sqrt (lam i) := by rw [div_self hωne, mul_one]
    calc -(a i * Real.sqrt (lam i)) * (Real.cos (Real.sqrt (lam i) * t) * Real.sqrt (lam i)) +
          b i * (-Real.sin (Real.sqrt (lam i) * t) * Real.sqrt (lam i))
        = -(Real.sqrt (lam i) ^ 2 * a i * Real.cos (Real.sqrt (lam i) * t)) -
          (b i * Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * t) := by ring
      _ = -(lam i * a i * Real.cos (Real.sqrt (lam i) * t)) -
          (lam i * (b i / Real.sqrt (lam i))) * Real.sin (Real.sqrt (lam i) * t) := by rw [hsq, hdiv]
      _ = -lam i * (a i * Real.cos (Real.sqrt (lam i) * t) +
          b i / Real.sqrt (lam i) * Real.sin (Real.sqrt (lam i) * t)) := by ring
  · intro ε hε
    let E : ℕ → ℝ := fun i => lam i * (a i) ^ 2 + (b i) ^ 2
    have hE_nonneg : ∀ i, 0 ≤ E i := fun i => by
      dsimp only [E]
      nlinarith [hlam i, sq_nonneg (a i), sq_nonneg (b i)]
    have htend : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, E i) Filter.atTop (nhds (∑' i, E i)) :=
      hsum.hasSum.tendsto_sum_nat
    have htend' : Filter.Tendsto (fun n => (∑' i, E i) - ∑ i ∈ Finset.range n, E i) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := ∑' i, E i)).sub htend
    rw [Metric.tendsto_atTop] at htend'
    obtain ⟨N, hN⟩ := htend' ε hε
    refine ⟨N, fun n hn t => ?_⟩
    have hcons : ∀ i, lam i * (a i * Real.cos (Real.sqrt (lam i) * t) +
        (b i / Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * t)) ^ 2 +
        (-(a i * Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * t) +
        b i * Real.cos (Real.sqrt (lam i) * t)) ^ 2 = E i := by
      intro i
      have hω : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (hlam i)
      have hsq : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt (le_of_lt (hlam i))
      have hc := mode_energy_conservation (Real.sqrt (lam i)) (a i) (b i) t hω
      rw [hsq] at hc
      exact hc
    have htail_eq :
        (∑' i : ℕ, if i < n then (0 : ℝ) else lam i * (a i * Real.cos (Real.sqrt (lam i) * t) +
          (b i / Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * t)) ^ 2 +
          (-(a i * Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * t) +
          b i * Real.cos (Real.sqrt (lam i) * t)) ^ 2) =
        (∑' i, E i) - ∑ i ∈ Finset.range n, E i := by
      have h1 : (fun i : ℕ => if i < n then (0 : ℝ) else lam i * (a i * Real.cos (Real.sqrt (lam i) * t) +
          (b i / Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * t)) ^ 2 +
          (-(a i * Real.sqrt (lam i)) * Real.sin (Real.sqrt (lam i) * t) +
          b i * Real.cos (Real.sqrt (lam i) * t)) ^ 2) =
          (fun i : ℕ => if i < n then (0 : ℝ) else E i) := by
        funext i
        split_ifs
        · rfl
        · exact hcons i
      rw [h1]
      have hsplit : (∑ i ∈ Finset.range n, E i) + (∑' i : ℕ, if i < n then (0 : ℝ) else E i) = ∑' i, E i := by
        have hsum1 : Summable (fun i : ℕ => if i < n then E i else (0 : ℝ)) := by
          apply summable_of_ne_finset_zero (s := Finset.range n)
          intro i hi
          rw [Finset.mem_range, not_lt] at hi
          simp [not_lt.mpr hi]
        have hsum2 : Summable (fun i : ℕ => if i < n then (0 : ℝ) else E i) := by
          apply Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_refl 0; exact hE_nonneg i])
            (fun i => by split_ifs <;> [exact hE_nonneg i; exact le_refl (E i)]) hsum
        have htsum1 : (∑' i : ℕ, if i < n then E i else (0 : ℝ)) = ∑ i ∈ Finset.range n, E i := by
          rw [tsum_eq_sum (s := Finset.range n)]
          · apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mem_range] at hi
            simp [hi]
          · intro i hi
            rw [Finset.mem_range, not_lt] at hi
            simp [not_lt.mpr hi]
        rw [← htsum1, ← hsum1.tsum_add hsum2]
        congr 1
        funext i
        split_ifs <;> ring
      linarith
    rw [htail_eq]
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    exact lt_of_le_of_lt (le_abs_self _) hdist
