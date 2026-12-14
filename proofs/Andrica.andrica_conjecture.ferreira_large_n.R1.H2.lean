import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R1

/-!
Oppermann's two primes give an integer interval bound, following the
two-interval argument of ivillar (PR 5582). The lower endpoint need not
be prime. Specializing it to a prime gives the square-root gap.
-/

theorem prime_in_short_interval {p x : ℕ} (lower : x^2 ≤ p)
    (upper : p < (x+1)^2)
    (L : ∃ q ∈ Finset.Ioo ((x+1)*x) ((x+1)^2), q.Prime)
    (R : ∃ q ∈ Finset.Ioo ((x+1)^2) ((x+1)*(x+2)), q.Prime) :
    ∃ q, q.Prime ∧ p < q ∧ q ≤ p + 2*x := by
  simp only [Finset.mem_Ioo] at L R
  obtain ⟨a, ha, pa⟩ := L
  obtain ⟨b, hb, pb⟩ := R
  by_cases h : p ≤ (x+1)*x
  · exact ⟨a, pa, h.trans_lt ha.1, by nlinarith [ha.2]⟩
  · exact ⟨b, pb, upper.trans hb.1, by nlinarith [hb.2, lt_of_not_ge h]⟩

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1.H2 := by
  intro X iv n st
  let p := n.nth Nat.Prime
  let x := p.sqrt
  have hx : X ≤ x := Nat.le_sqrt'.mpr st
  obtain ⟨L, R⟩ := iv (x+1) (by omega)
  obtain ⟨q, hq, above, bound⟩ := prime_in_short_interval (Nat.sqrt_le' p)
    (Nat.lt_succ_sqrt' p) (by simpa using L) R
  have gap : ((n+1).nth Nat.Prime : ℝ) ≤ (p : ℝ) + 2*(x : ℝ) := by
    exact_mod_cast (le_of_not_gt fun h => above.not_ge (Nat.le_nth_of_lt_nth_succ h hq)).trans bound
  change Real.sqrt _ - Real.sqrt p < 1
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), (Real.nat_sqrt_le_real_sqrt (a := p))]
