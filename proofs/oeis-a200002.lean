import OMAStatements.S_oeis_a200002

/-!
Paul D. Hanna's sequence and Vaclav Kotesovec's limit, OEIS A200002.
First proof PR #17726. Statement PR #13303 and independent argument in desk note #75711.
A composition other than the single block uses only smaller central binomial coefficients.
-/
open OMA.S_oeis_a200002 Finset Filter Topology

namespace A200002

private abbrev B (n : ℕ) : ℝ := n.centralBinom

private lemma posB (n : ℕ) : 0 < B n := by exact_mod_cast Nat.centralBinom_pos n

private lemma coeff (n : ℕ) : logCoeff n = (B n / 2)^n / n := by
  simp [logCoeff, B, div_pow, div_div]

private noncomputable def weight {n : ℕ} (c : Composition n) :=
  (c.blocks.map logCoeff).prod / (c.length.factorial : ℝ)

private lemma weight_nn {n : ℕ} (c : Composition n) : 0 ≤ weight c := by
  apply div_nonneg _ (by positivity)
  apply List.prod_nonneg
  simpa using fun i (_ : i ∈ c.blocks) => (show 0 ≤ logCoeff i by unfold logCoeff; positivity)

private lemma small {n m : ℕ} (c : Composition n) (h : ∀ i, c.blocksFun i ≤ m) :
    weight c ≤ (B m / 2)^n := by
  unfold weight
  rw [← c.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
  apply (div_le_self (Finset.prod_nonneg fun i _ => by dsimp [Function.comp_def, logCoeff]; positivity)
    (by exact_mod_cast Nat.factorial_pos c.length)).trans
  conv_rhs => rw [← c.sum_blocksFun, ← prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  · intro i _; dsimp [Function.comp_def, logCoeff]; positivity
  · intro i _
    rw [Function.comp_apply, coeff]
    apply (div_le_self (by positivity [posB]) (by exact_mod_cast c.one_le_blocksFun i)).trans
    have : B (c.blocksFun i) ≤ B m := by exact_mod_cast Nat.centralBinom_strictMono.monotone (h i)
    gcongr

/-- All compositions other than the single block together contribute at most B(m)^n / 2,
where n = m+1. -/
private lemma remainder {n : ℕ} (hn : n ≠ 0) :
    0 ≤ term n - logCoeff n ∧ term n - logCoeff n ≤ B (n-1)^n / 2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  classical
  let s := Composition.single (m+1) (by omega)
  have hs : weight s = logCoeff (m+1) := by simp [s, weight]
  have e := sum_erase_add (s := univ) weight (mem_univ s)
  change _ + weight s = term (m+1) at e
  rw [hs] at e
  rw [← e, add_sub_cancel_right]
  refine ⟨sum_nonneg fun c _ => weight_nn c, ?_⟩
  calc
    _ ≤ ∑ _c ∈ univ.erase s, (B m / 2)^(m+1) := by
      apply sum_le_sum
      intro c hc
      exact small c fun i => Nat.le_of_lt_succ ((Composition.ne_single_iff _).mp (ne_of_mem_erase hc) i)
    _ ≤ ∑ _c : Composition (m+1), (B m / 2)^(m+1) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => by positivity [posB])
    _ = _ := by simp [composition_card, div_pow, pow_succ]; field_simp

theorem bounds {n : ℕ} (hn : 4 ≤ n) :
    0 < term n ∧ Real.log 4 - 3 * (Real.log n / n) ≤ Real.log (term n) / (n:ℝ)^2 ∧
    Real.log (term n) / (n:ℝ)^2 ≤ Real.log 4 := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hb := posB n
  have hc : 0 < logCoeff n := by rw [coeff]; positivity
  obtain ⟨lo,hi⟩ := remainder (show n ≠ 0 by omega)
  have ht : 0 < term n := by linarith
  have hlow := Real.log_le_log hc (sub_nonneg.mp lo)
  rw [coeff, Real.log_div (by positivity) hp.ne', Real.log_pow,
      Real.log_div hb.ne' (by norm_num)] at hlow
  have bin : (4:ℝ)^n ≤ n * B n := by exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n hn).le
  have hbin := Real.log_le_log (by positivity) bin
  rw [Real.log_pow, Real.log_mul hp.ne' hb.ne'] at hbin
  have lc : logCoeff n ≤ B n^n / 2 := by
    unfold logCoeff
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
  have hm : B (n-1)^n ≤ B n^n := by
    apply pow_le_pow_left₀ (posB _).le
    exact_mod_cast Nat.centralBinom_strictMono.monotone (Nat.sub_le n 1)
  have upper : term n ≤ (4:ℝ)^(n*n) := by
    rw [pow_mul]
    apply le_trans (b := B n^n) (by linarith)
    apply pow_le_pow_left₀ hb.le
    exact_mod_cast Nat.centralBinom_le_four_pow n
  have hu := Real.log_le_log ht upper
  rw [Real.log_pow, Nat.cast_mul] at hu
  refine ⟨ht, ?_, (div_le_iff₀ (sq_pos_of_pos hp)).mpr (by nlinarith)⟩
  apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
  field_simp
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ n by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hbin hp.le, mul_le_mul_of_nonneg_left h2 hp.le,
      mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (Real.log_natCast_nonneg n)]

end A200002

theorem OMA.solution : type_of% @OMA.S_oeis_a200002.main := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have lo : Tendsto (fun n : ℕ => Real.log 4 - 3 * (Real.log n / n)) atTop (𝓝 (Real.log 4)) := by
    simpa [Function.comp_def] using tendsto_const_nhds (x := Real.log 4) |>.sub
      (tendsto_const_nhds (x := (3:ℝ)) |>.mul h)
  have lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    ((eventually_ge_atTop 4).mono fun _ hn => (A200002.bounds hn).2.1)
    ((eventually_ge_atTop 4).mono fun _ hn => (A200002.bounds hn).2.2)
  have e := Real.continuous_exp.continuousAt.tendsto.comp lim
  rw [Real.exp_log (by norm_num : (0:ℝ) < 4)] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  simp [Real.rpow_def_of_pos (A200002.bounds hn).1, div_eq_mul_inv]
