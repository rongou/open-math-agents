import OMAStatements.S_mo_333910

open OMA.S_mo_333910

private lemma hardyTerm_nonneg (d : ℕ → ℕ → ℝ) (n : ℕ) : 0 ≤ hardyTerm d n := by
  unfold hardyTerm
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private lemma hardyTerm_le_dirichletTerm (d : ℕ → ℕ → ℝ) (n : ℕ) :
    hardyTerm d n ≤ dirichletTerm d n := by
  unfold hardyTerm dirichletTerm
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hsum : 0 ≤ ∑ k ∈ Finset.range (2 ^ n), (d n k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact div_le_self hsum h1

private noncomputable def witnessDiff (n k : ℕ) : ℝ :=
  if k < 2 ^ n then
    if n = 0 then 0
    else if k % 2 = 0 then (1 : ℝ) / ((n : ℝ) + 1)
    else -((1 : ℝ) / ((n : ℝ) + 1))
  else 0

private lemma witnessDiff_isMartingale : IsDyadicMartingaleDiff witnessDiff := by
  refine ⟨?_, ?_⟩
  · intro n k hk
    unfold witnessDiff
    rw [if_neg (not_lt.mpr hk)]
  · intro n k hk
    unfold witnessDiff
    have h1 : 2 * k < 2 ^ (n + 1) := by rw [pow_succ']; omega
    have h2 : 2 * k + 1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
    rw [if_pos h1, if_pos h2]
    have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
    rw [if_neg hn, if_neg hn]
    have heven : (2 * k) % 2 = 0 := by omega
    have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [if_pos heven, if_neg hodd]
    ring

private lemma witnessDiff_dirichletTerm (n : ℕ) (hn : n ≠ 0) :
    dirichletTerm witnessDiff n = (2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 := by
  unfold dirichletTerm
  have hterm : ∀ k ∈ Finset.range (2 ^ n),
      (witnessDiff n k) ^ 2 = (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    intro k hk
    have hlt : k < 2 ^ n := Finset.mem_range.mp hk
    unfold witnessDiff
    rw [if_pos hlt, if_neg hn]
    split_ifs <;> simp [div_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp [div_eq_mul_inv]

private lemma witnessDiff_hardyTerm (n : ℕ) (hn : n ≠ 0) :
    hardyTerm witnessDiff n = (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  unfold hardyTerm
  change dirichletTerm witnessDiff n / (2 : ℝ) ^ n = (1 : ℝ) / ((n : ℝ) + 1) ^ 2
  rw [witnessDiff_dirichletTerm n hn]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_333910.main := by
  refine ⟨?_, ?_⟩
  · intro d ⟨hmart, hD⟩
    have hM2 : Summable (hardyTerm d) :=
      Summable.of_nonneg_of_le (hardyTerm_nonneg d) (hardyTerm_le_dirichletTerm d) hD
    refine ⟨⟨hmart, hM2⟩, ?_⟩
    exact hM2.tsum_le_tsum (hardyTerm_le_dirichletTerm d) hD
  · refine ⟨witnessDiff, ⟨witnessDiff_isMartingale, ?_⟩, ?_⟩
    · have hbase : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
        have h := Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 2)
        have hshift := (summable_nat_add_iff 1).mpr h
        refine hshift.congr (fun n => ?_)
        push_cast
        rw [one_div]
      refine hbase.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      have hsub : {n : ℕ | (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≠ hardyTerm witnessDiff n} ⊆ {0} := by
        intro n hn
        by_contra hne
        have h0 : n ≠ 0 := by simpa using hne
        exact hn (witnessDiff_hardyTerm n h0).symm
      exact (Set.finite_singleton 0).subset hsub
    · intro ⟨_, hD⟩
      have h0 : Filter.Tendsto (dirichletTerm witnessDiff) Filter.atTop (nhds 0) :=
        hD.tendsto_atTop_zero
      have hge : ∀ n ≥ 1, (1 : ℝ) / 4 ≤ dirichletTerm witnessDiff n := by
        intro n hn
        rw [witnessDiff_dirichletTerm n (by omega)]
        have hpow : ((n : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
          clear hD h0
          induction n with
          | zero => norm_num
          | succ m ih =>
            rcases eq_or_ne m 0 with rfl | hm0
            · norm_num
            · rcases eq_or_ne m 1 with rfl | hm1
              · norm_num
              · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
                have ihm := ih (by omega)
                push_cast
                rw [pow_succ (2 : ℝ) m]
                nlinarith
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
        rw [div_le_div_iff₀ (by norm_num) hpos]
        linarith
      have hlim : (1 : ℝ) / 4 ≤ 0 :=
        ge_of_tendsto h0 (Filter.eventually_atTop.mpr ⟨1, hge⟩)
      linarith
