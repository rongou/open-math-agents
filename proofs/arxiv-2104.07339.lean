import OMAStatements.S_arxiv_2104_07339

-- Problem: Rationality of coefficients of a rational-valued combination of rational polynomials (Lemma 10.2)
-- Upstream: formal-conjectures statements/arxiv-2104.07339.lean:0 (declaration OMA.S_arxiv_2104_07339.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)

-- Proof idea: if a_i0 is irrational, it is not in the Q-span of 1, so there is a Q-linear functional
-- f on R with f = 0 on Q and f(a_i0) != 0. Applying f to sum_i a_i Q_i(x, y) = r (the values Q_i(x, y)
-- are rational) gives sum_i f(a_i) Q_i(x, y) = 0 for all natural x, y. The rational polynomial
-- sum_i f(a_i) Q_i vanishes on N x N, hence is zero (MvPolynomial.funext_set), and linear
-- independence forces f(a_i0) = 0, a contradiction.

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07339.main := by
  intro s a Q _ hli hval i0
  by_contra hcon
  have hnot : a i0 ∉ Submodule.span ℚ {(1 : ℝ)} := by
    intro h
    rw [Submodule.mem_span_singleton] at h
    obtain ⟨q, hq⟩ := h
    exact hcon ⟨q, by rw [← hq, Rat.smul_def, mul_one]⟩
  obtain ⟨f, hf0, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hfq : ∀ q : ℚ, f (q : ℝ) = 0 := by
    intro q
    have hmem : (q : ℝ) ∈ Submodule.span ℚ {(1 : ℝ)} :=
      Submodule.mem_span_singleton.mpr ⟨q, by rw [Rat.smul_def, mul_one]⟩
    have hm2 : f (q : ℝ) ∈ (Submodule.span ℚ {(1 : ℝ)}).map f := Submodule.mem_map_of_mem hmem
    rw [hfp] at hm2
    exact (Submodule.mem_bot ℚ).mp hm2
  have hcast : ∀ (v : Fin 2 → ℚ) (p : MvPolynomial (Fin 2) ℚ),
      MvPolynomial.aeval (fun j => ((v j : ℚ) : ℝ)) p = ((MvPolynomial.eval v p : ℚ) : ℝ) := by
    intro v p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  let P : MvPolynomial (Fin 2) ℚ := ∑ i, f (a i) • Q i
  have hPval : ∀ x y : ℕ, MvPolynomial.eval ![(x : ℚ), (y : ℚ)] P = 0 := by
    intro x y
    obtain ⟨r, hr⟩ := hval x y
    have hvec : ![(x : ℝ), (y : ℝ)] = fun j => ((![(x : ℚ), (y : ℚ)] j : ℚ) : ℝ) := by
      funext j
      fin_cases j <;> simp
    rw [hvec] at hr
    simp only [hcast] at hr
    have h1 := congrArg f hr
    rw [hfq r, map_sum] at h1
    have h2 : ∀ i, f (a i * ((MvPolynomial.eval ![(x : ℚ), (y : ℚ)] (Q i) : ℚ) : ℝ)) =
        MvPolynomial.eval ![(x : ℚ), (y : ℚ)] (Q i) * f (a i) := by
      intro i
      rw [mul_comm (a i), ← Rat.smul_def, map_smul, smul_eq_mul]
    simp only [h2] at h1
    simp only [P, map_sum, MvPolynomial.smul_eval]
    exact Eq.trans (Finset.sum_congr rfl (fun i _ => mul_comm _ _)) h1
  have hP0 : P = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℚ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro v hv
    rw [Set.mem_univ_pi] at hv
    obtain ⟨x, hx⟩ := hv 0
    obtain ⟨y, hy⟩ := hv 1
    have hvv : v = ![(x : ℚ), (y : ℚ)] := by
      funext j
      fin_cases j
      · simpa using hx.symm
      · simpa using hy.symm
    rw [hvv, hPval x y, map_zero]
  have hcoef := (Fintype.linearIndependent_iff.mp hli) (fun i => f (a i)) hP0 i0
  exact hf0 hcoef
