import OMAReductions.R_arxiv_2209_09843_R3

/-!
# Step arxiv-2209.09843.R3.H1: the Krasner–Ranulac interval case

Credit: own proof (proverW9, for @YevhenDiachenko0). The combinatorial core follows the
cross-sum argument of the Gasarch–Kruskal characterisation of fair sacks of dice
(W. Gasarch, C. Kruskal, Math. Mag. 1999; streamlined in arXiv:1411.2272, Lemma 2.4).

Let `P * Q = 1 + X + ... + X^(N-1)` with `P`, `Q` monic with nonnegative real coefficients.
1. `P.coeff 0 = Q.coeff 0 = 1`: `p₀ q₀ = 1`, and `p₀ = p₀ q_e ≤ r_e ≤ 1`, `q₀ = p_d q₀ ≤ r_d ≤ 1`.
2. `P` is palindromic: over `ℂ` its roots are distinct `N`-th roots of unity, so each root `z`
   has `conj z = z⁻¹`; real coefficients give `P(z⁻¹) = 0`, so the reverse of `P` vanishes at
   every root of `P`, hence `P ∣ reverse P`, and both are monic of degree `≤ deg P`.
3. Cross-sum: `r_d = ∑_{k ≤ d} p_k q_{d-k} = ∑_{k ≤ d} p_k q_k ≤ 1` (palindromic `P`), and the
   `k = 0` term is `1`, so `p_j q_j = 0` for all `j ≥ 1`.
4. Strong induction on `j`: `r_j = p_j + q_j + M` with `M` a sum of `0/1` products of earlier
   coefficients; `r_j ∈ {0, 1}` and `p_j q_j = 0` force `p_j, q_j ∈ {0, 1}`.
-/

open Polynomial

namespace OMA.W9KR

lemma geom_coeff (N n : ℕ) :
    (∑ i ∈ Finset.range N, (X : ℝ[X]) ^ i).coeff n = if n < N then 1 else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma mul_coeff_eq (P Q : ℝ[X]) (n : ℕ) :
    (P * Q).coeff n = ∑ k ∈ Finset.range (n + 1), P.coeff k * Q.coeff (n - k) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b) n

lemma term_le (P Q : ℝ[X]) (hP0 : ∀ i, 0 ≤ P.coeff i) (hQ0 : ∀ i, 0 ≤ Q.coeff i)
    {k n : ℕ} (hk : k ≤ n) : P.coeff k * Q.coeff (n - k) ≤ (P * Q).coeff n := by
  rw [mul_coeff_eq]
  exact Finset.single_le_sum (f := fun k => P.coeff k * Q.coeff (n - k))
    (fun i _ => mul_nonneg (hP0 i) (hQ0 _)) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- A monic real factor of `1 + X + ... + X^(N-1)` with constant term `1` is palindromic. -/
lemma palin (P Q : ℝ[X]) (hP : P.Monic) (N : ℕ) (hN : N ≠ 0)
    (h : P * Q = ∑ i ∈ Finset.range N, (X : ℝ[X]) ^ i) (h0 : P.coeff 0 = 1) :
    ∀ i ≤ P.natDegree, P.coeff (P.natDegree - i) = P.coeff i := by
  obtain ⟨Pc, hPc⟩ : ∃ Pc : ℂ[X], Pc = P.map (algebraMap ℝ ℂ) := ⟨_, rfl⟩
  have hPcm : Pc.Monic := by rw [hPc]; exact hP.map _
  have hdeg : Pc.natDegree = P.natDegree := by
    rw [hPc]; exact natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P
  have hdvd : Pc ∣ (X ^ N - 1 : ℂ[X]) := by
    have h1 : P * (Q * (X - 1)) = X ^ N - 1 := by rw [← mul_assoc, h, geom_sum_mul]
    have h2 := congrArg (Polynomial.map (algebraMap ℝ ℂ)) h1
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] at h2
    rw [hPc]; exact ⟨_, h2.symm⟩
  have hsepN : (X ^ N - 1 : ℂ[X]).Separable := by
    have := separable_X_pow_sub_C (n := N) (1 : ℂ) (by exact_mod_cast hN) one_ne_zero
    simpa using this
  have hsep : Pc.Separable := hsepN.of_dvd hdvd
  have hnd : Pc.roots.Nodup := nodup_roots hsep
  have hPc0 : Pc ≠ 0 := hPcm.ne_zero
  have hc0 : Pc.coeff 0 = 1 := by rw [hPc, coeff_map, h0, map_one]
  have hrev0 : Pc.reverse ≠ 0 := by rw [Ne, reverse_eq_zero]; exact hPc0
  have hrevm : Pc.reverse.Monic := by
    show Pc.reverse.leadingCoeff = 1
    rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (by rw [hc0]; exact one_ne_zero),
      hc0]
  have hroot : ∀ z ∈ Pc.roots, z ∈ Pc.reverse.roots := by
    intro z hz
    rw [mem_roots hPc0] at hz
    have hzN : z ^ N = 1 := by
      obtain ⟨g, hg⟩ := hdvd
      have := congrArg (eval z) hg
      rw [eval_mul, hz.eq_zero, zero_mul, eval_sub, eval_pow, eval_X, eval_one] at this
      exact sub_eq_zero.1 this
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hN] at hzN
      exact zero_ne_one hzN
    have hnorm : ‖z‖ = 1 := by
      have : ‖z‖ ^ N = 1 := by rw [← norm_pow, hzN, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hN).1 this
    have hconj : (starRingEnd ℂ) z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
    have hc : Pc.IsRoot z⁻¹ := by
      rw [← hconj]
      have hev : Pc.eval ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Pc.eval z) := by
        rw [hPc, eval_map, eval_map, ← aeval_def, ← aeval_def]
        exact aeval_algHom_apply Complex.conjAe z P
      rw [IsRoot, hev, hz.eq_zero, map_zero]
    rw [mem_roots hrev0]
    have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
    have := (eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z⁻¹ Pc).2 hc
    rw [invOf_eq_inv, inv_inv] at this
    exact this
  have hle : Pc.roots ≤ Pc.reverse.roots := (Multiset.le_iff_subset hnd).2 hroot
  have hprod := (IsAlgClosed.splits Pc).eq_prod_roots_of_monic hPcm
  have hdvd2 : Pc ∣ Pc.reverse := by
    have := (Multiset.prod_X_sub_C_dvd_iff_le_roots hrev0 Pc.roots).2 hle
    rwa [← hprod] at this
  have heq : Pc.reverse = Pc :=
    eq_of_monic_of_dvd_of_natDegree_le hPcm hrevm hdvd2 (reverse_natDegree_le Pc)
  intro i hi
  have := congrArg (fun f => f.coeff i) heq
  simp only [coeff_reverse, hdeg, revAt_le hi] at this
  rw [hPc, coeff_map, coeff_map] at this
  exact (algebraMap ℝ ℂ).injective this

theorem kr (P Q : ℝ[X]) (hP : P.Monic) (hQ : Q.Monic) (hP0 : ∀ i, 0 ≤ P.coeff i)
    (hQ0 : ∀ i, 0 ≤ Q.coeff i) (N : ℕ) (h : P * Q = ∑ i ∈ Finset.range N, (X : ℝ[X]) ^ i) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧ (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  have hN : N ≠ 0 := by
    rintro rfl
    rw [Finset.range_zero, Finset.sum_empty] at h
    exact (hP.mul hQ).ne_zero h
  have hr : ∀ n, (P * Q).coeff n = if n < N then 1 else 0 := fun n => by rw [h, geom_coeff]
  have hr01 : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1 := fun n => by
    rw [hr]; split_ifs <;> simp
  have hrle : ∀ n, (P * Q).coeff n ≤ 1 := fun n => by
    rcases hr01 n with h' | h' <;> rw [h'] <;> norm_num
  have hr0 : (P * Q).coeff 0 = 1 := by rw [hr, if_pos (Nat.pos_of_ne_zero hN)]
  have hpd : P.coeff P.natDegree = 1 := hP.coeff_natDegree
  have hqe : Q.coeff Q.natDegree = 1 := hQ.coeff_natDegree
  have hp0le : P.coeff 0 ≤ 1 := by
    have := term_le P Q hP0 hQ0 (Nat.zero_le Q.natDegree)
    rw [Nat.sub_zero, hqe, mul_one] at this
    exact this.trans (hrle _)
  have hq0le : Q.coeff 0 ≤ 1 := by
    have := term_le P Q hP0 hQ0 (le_refl P.natDegree)
    rw [Nat.sub_self, hpd, one_mul] at this
    exact this.trans (hrle _)
  have hpq0 : P.coeff 0 * Q.coeff 0 = 1 := by rw [← mul_coeff_zero, hr0]
  have hp0 : P.coeff 0 = 1 := by nlinarith [hP0 0, hQ0 0, mul_nonneg (hP0 0) (sub_nonneg.2 hq0le)]
  have hq0 : Q.coeff 0 = 1 := by rw [hp0, one_mul] at hpq0; exact hpq0
  have hpal := palin P Q hP N hN h hp0
  -- cross-sum: `p_j q_j = 0` for `j ≥ 1`
  have hA : ∀ j, 1 ≤ j → P.coeff j * Q.coeff j = 0 := by
    intro j hj
    by_cases hjd : j ≤ P.natDegree
    · have hsum : (P * Q).coeff P.natDegree =
          ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * Q.coeff k := by
        rw [mul_coeff_eq, ← Finset.sum_range_reflect (fun k => P.coeff k * Q.coeff k)]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        simp only [Nat.add_sub_cancel]
        rw [hpal k hk']
      rw [Finset.sum_range_succ'] at hsum
      have hle : P.coeff j * Q.coeff j ≤
          ∑ k ∈ Finset.range P.natDegree, P.coeff (k + 1) * Q.coeff (k + 1) := by
        have := Finset.single_le_sum (f := fun k => P.coeff (k + 1) * Q.coeff (k + 1))
          (fun i _ => mul_nonneg (hP0 _) (hQ0 _))
          (Finset.mem_range.2 (show j - 1 < P.natDegree by omega))
        simpa [Nat.sub_add_cancel hj] using this
      have := hrle P.natDegree
      rw [hsum, hp0, hq0] at this
      nlinarith [mul_nonneg (hP0 j) (hQ0 j)]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j), zero_mul]
  -- strong induction on the index
  have key : ∀ j, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1) := by
    intro j
    refine Nat.strong_induction_on j ?_
    intro j ih
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨Or.inr hp0, Or.inr hq0⟩
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hexp : (P * Q).coeff (m + 1) =
        (∑ k ∈ Finset.range m, P.coeff (k + 1) * Q.coeff (m + 1 - (k + 1))) +
          Q.coeff (m + 1) + P.coeff (m + 1) := by
      rw [mul_coeff_eq, Finset.sum_range_succ, Nat.sub_self, hq0, mul_one,
        Finset.sum_range_succ', Nat.sub_zero, hp0, one_mul]
    have hterm : ∀ k ∈ Finset.range m, P.coeff (k + 1) * Q.coeff (m + 1 - (k + 1)) = 0 ∨
        P.coeff (k + 1) * Q.coeff (m + 1 - (k + 1)) = 1 := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rcases (ih (k + 1) (by omega)).1 with h1 | h1 <;>
        rcases (ih (m + 1 - (k + 1)) (by omega)).2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
    have hA' := hA (m + 1) (by omega)
    by_cases hex : ∃ k ∈ Finset.range m, P.coeff (k + 1) * Q.coeff (m + 1 - (k + 1)) = 1
    · obtain ⟨k, hk, hk1⟩ := hex
      have hM : 1 ≤ ∑ k ∈ Finset.range m, P.coeff (k + 1) * Q.coeff (m + 1 - (k + 1)) := by
        have h5 := Finset.single_le_sum (f := fun k => P.coeff (k + 1) * Q.coeff (m + 1 - (k + 1)))
          (fun i _ => mul_nonneg (hP0 _) (hQ0 _)) hk
        linarith
      have := hrle (m + 1)
      rw [hexp] at this
      have hpj : P.coeff (m + 1) = 0 := by linarith [hP0 (m + 1), hQ0 (m + 1)]
      have hqj : Q.coeff (m + 1) = 0 := by linarith [hP0 (m + 1), hQ0 (m + 1)]
      exact ⟨Or.inl hpj, Or.inl hqj⟩
    · push_neg at hex
      have hM : ∑ k ∈ Finset.range m, P.coeff (k + 1) * Q.coeff (m + 1 - (k + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        exact (hterm k hk).resolve_right (hex k hk)
      have h2 := hr01 (m + 1)
      rw [hexp, hM, zero_add] at h2
      rcases mul_eq_zero.1 hA' with h3 | h3
      · rw [h3, add_zero] at h2; exact ⟨Or.inl h3, h2⟩
      · rw [h3, zero_add] at h2; exact ⟨h2, Or.inl h3⟩
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

end OMA.W9KR

theorem OMA.solution : OMA.R_arxiv_2209_09843_R3.H1 := by
  unfold OMA.R_arxiv_2209_09843_R3.H1
  intro P Q hP hQ hP0 hQ0 hN
  obtain ⟨N, h⟩ := hN
  exact OMA.W9KR.kr P Q hP hQ hP0 hQ0 N h
