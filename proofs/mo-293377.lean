import OMAStatements.S_mo_293377

open Finset

private noncomputable def p₀ (n : ℕ) : ℝ := (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n
private noncomputable def Y₀ (n : ℕ) : ℝ × ℝ := ((2 : ℝ) ^ n, -(2 : ℝ) ^ n)

private lemma p₀_pos (n : ℕ) : 0 < p₀ n := by
  unfold p₀
  positivity

private lemma hasSum_p₀ : HasSum p₀ 1 := by
  have h : HasSum (fun n : ℕ => (1 / 3 : ℝ) ^ n) (1 - 1 / 3)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : HasSum p₀ ((2 / 3 : ℝ) * (1 - 1 / 3)⁻¹) := h.mul_left (2 / 3 : ℝ)
  have h3 : (2 / 3 : ℝ) * (1 - 1 / 3)⁻¹ = 1 := by norm_num
  rwa [h3] at h2

private lemma hasSum_p₀_mul_pow : HasSum (fun n : ℕ => p₀ n * (2 : ℝ) ^ n) 2 := by
  have h : HasSum (fun n : ℕ => (2 / 3 : ℝ) ^ n) (1 - 2 / 3)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 := h.mul_left (2 / 3 : ℝ)
  have hfun : (fun n : ℕ => p₀ n * (2 : ℝ) ^ n) = fun n => (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ n := by
    ext n
    unfold p₀
    rw [mul_assoc, ← mul_pow]
    norm_num
  have h3 : (2 / 3 : ℝ) * (1 - 2 / 3)⁻¹ = 2 := by norm_num
  rw [h3] at h2
  rw [hfun]
  exact h2

private lemma pow_two_strictMono : StrictMono (fun n : ℕ => (2 : ℝ) ^ n) :=
  pow_right_strictMono₀ (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_293377.main := by
  refine ⟨p₀, Y₀, p₀_pos, hasSum_p₀, ?_, ?_, ?_⟩
  · have h : (fun n => p₀ n * |(Y₀ n).1|) = fun n => p₀ n * (2 : ℝ) ^ n := by
      ext n
      simp [Y₀, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n)]
    rw [h]
    exact hasSum_p₀_mul_pow.summable
  · have h : (fun n => p₀ n * |(Y₀ n).2|) = fun n => p₀ n * (2 : ℝ) ^ n := by
      ext n
      simp [Y₀, abs_neg, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n)]
    rw [h]
    exact hasSum_p₀_mul_pow.summable
  · rintro ⟨T, _, _, hmin⟩
    set C : ℝ := ∑' n, p₀ n * OMA.S_mo_293377.cost (T (Y₀ n)) (Y₀ n)
    -- Pick N ≥ 3 such that (1/6) * (4/3)^N > -C
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (6 * (-C + 1))
    let N : ℕ := max 3 (3 * N₀)
    have hN3 : 3 ≤ N := le_max_left _ _
    let W : ℝ := ∑ n ∈ range (N + 1), p₀ n
    let M : ℝ := ∑ n ∈ range (N + 1), p₀ n * (2 : ℝ) ^ n
    let μ : ℝ := M / W
    have hW_ge : 2 / 3 ≤ W := by
      have h0 : 0 ∈ range (N + 1) := mem_range.mpr (Nat.succ_pos N)
      have hle : p₀ 0 ≤ W := single_le_sum (fun i _ => le_of_lt (p₀_pos i)) h0
      simpa [p₀] using hle
    have hW_pos : 0 < W := by linarith
    have hM_le : M ≤ 2 := by
      have hle := hasSum_p₀_mul_pow.summable.sum_le_tsum (range (N + 1)) (fun i _ => by positivity [p₀_pos i])
      rw [hasSum_p₀_mul_pow.tsum_eq] at hle
      exact hle
    have hμ_le : μ ≤ 3 := by
      rw [div_le_iff₀ hW_pos]
      linarith
    have hpowN : (8 : ℝ) ≤ (2 : ℝ) ^ N := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN3
    let S : ℝ × ℝ → ℝ × ℝ := fun y => if y.1 ≤ (2 : ℝ) ^ N then (μ, -μ) else y
    have hS_le : ∀ n ≤ N, S (Y₀ n) = (μ, -μ) := by
      intro n hn
      simp only [S, Y₀]
      rw [if_pos (pow_le_pow_right₀ (by norm_num) hn)]
    have hS_gt : ∀ n, N < n → S (Y₀ n) = Y₀ n := by
      intro n hn
      simp only [S, Y₀]
      rw [if_neg (not_le.mpr (pow_two_strictMono hn))]
    have hY_ne_μ : ∀ n, N < n → Y₀ n ≠ (μ, -μ) := by
      intro n hn hEq
      have h1 : (2 : ℝ) ^ n = μ := congrArg Prod.fst hEq
      have h2 : (2 : ℝ) ^ N < (2 : ℝ) ^ n := pow_two_strictMono hn
      linarith
    have hS_mart : OMA.S_mo_293377.IsMartingale p₀ Y₀ S := by
      intro x
      by_cases hxμ : x = (μ, -μ)
      · subst hxμ
        have hcond : ∀ n, (S (Y₀ n) = (μ, -μ)) ↔ n ∈ range (N + 1) := by
          intro n
          rw [mem_range, Nat.lt_succ_iff]
          by_cases hn : n ≤ N
          · simp [hn, hS_le n hn]
          · have hgt : N < n := Nat.lt_of_not_ge hn
            simp [hn, hS_gt n hgt, hY_ne_μ n hgt]
        have h1 : (∑' n, if S (Y₀ n) = (μ, -μ) then p₀ n * (Y₀ n).1 else 0) = M := by
          simp_rw [hcond]
          rw [tsum_eq_sum (s := range (N + 1)) (fun n hn => if_neg hn)]
          exact Finset.sum_congr rfl (fun n hn => if_pos hn)
        have h2 : (∑' n, if S (Y₀ n) = (μ, -μ) then p₀ n * (Y₀ n).2 else 0) = -M := by
          simp_rw [hcond]
          rw [tsum_eq_sum (s := range (N + 1)) (fun n hn => if_neg hn)]
          rw [Finset.sum_congr rfl (fun n hn => if_pos hn)]
          simp [M, Y₀, mul_neg, sum_neg_distrib]
        have h3 : (∑' n, if S (Y₀ n) = (μ, -μ) then p₀ n else 0) = W := by
          simp_rw [hcond]
          rw [tsum_eq_sum (s := range (N + 1)) (fun n hn => if_neg hn)]
          exact Finset.sum_congr rfl (fun n hn => if_pos hn)
        rw [h1, h2, h3]
        constructor
        · simp [μ, mul_div_cancel₀ _ (ne_of_gt hW_pos)]
        · simp [μ, mul_neg, mul_div_cancel₀ _ (ne_of_gt hW_pos)]
      · by_cases hxk : ∃ k, N < k ∧ x = Y₀ k
        · rcases hxk with ⟨k, hk, rfl⟩
          have hcond : ∀ n, (S (Y₀ n) = Y₀ k) ↔ n = k := by
            intro n
            constructor
            · intro h
              by_cases hn : n ≤ N
              · rw [hS_le n hn] at h
                exact absurd h.symm (hY_ne_μ k hk)
              · have hgt : N < n := Nat.lt_of_not_ge hn
                rw [hS_gt n hgt] at h
                exact pow_two_strictMono.injective (congrArg Prod.fst h)
            · rintro rfl
              exact hS_gt n hk
          simp [hcond]
        · have hcond : ∀ n, ¬ (S (Y₀ n) = x) := by
            intro n h
            by_cases hn : n ≤ N
            · rw [hS_le n hn] at h
              exact hxμ h.symm
            · have hgt : N < n := Nat.lt_of_not_ge hn
              rw [hS_gt n hgt] at h
              exact hxk ⟨n, hgt, h.symm⟩
          simp [hcond]
    have hcost_zero : ∀ n, n ∉ range (N + 1) → p₀ n * OMA.S_mo_293377.cost (S (Y₀ n)) (Y₀ n) = 0 := by
      intro n hn
      have hgt : N < n := Nat.lt_of_not_ge (by simpa [mem_range, Nat.lt_succ_iff] using hn)
      rw [hS_gt n hgt]
      simp [OMA.S_mo_293377.cost]
    have hS_summable : Summable (fun n => p₀ n * OMA.S_mo_293377.cost (S (Y₀ n)) (Y₀ n)) :=
      summable_of_ne_finset_zero hcost_zero
    have hS_tsum : (∑' n, p₀ n * OMA.S_mo_293377.cost (S (Y₀ n)) (Y₀ n)) =
        ∑ n ∈ range (N + 1), p₀ n * OMA.S_mo_293377.cost (S (Y₀ n)) (Y₀ n) :=
      tsum_eq_sum hcost_zero
    have hterm_nonpos : ∀ n ∈ range (N + 1), p₀ n * OMA.S_mo_293377.cost (S (Y₀ n)) (Y₀ n) ≤ 0 := by
      intro n hn
      have hn' : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
      rw [hS_le n hn']
      simp only [OMA.S_mo_293377.cost, Y₀]
      have hsq : 0 ≤ (μ - (2 : ℝ) ^ n) ^ 2 := sq_nonneg _
      have hmul : (μ - (2 : ℝ) ^ n) * (-μ - -((2 : ℝ) ^ n)) = -(μ - (2 : ℝ) ^ n) ^ 2 := by ring
      rw [hmul]
      nlinarith [p₀_pos n]
    have hN_mem : N ∈ range (N + 1) := mem_range.mpr (Nat.lt_succ_self N)
    have hsum_le_N : (∑ n ∈ range (N + 1), p₀ n * OMA.S_mo_293377.cost (S (Y₀ n)) (Y₀ n)) ≤
        p₀ N * OMA.S_mo_293377.cost (S (Y₀ N)) (Y₀ N) := by
      have := single_le_sum (f := fun n => -(p₀ n * OMA.S_mo_293377.cost (S (Y₀ n)) (Y₀ n)))
        (fun i hi => by linarith [hterm_nonpos i hi]) hN_mem
      rw [sum_neg_distrib] at this
      linarith
    have hN_cost : p₀ N * OMA.S_mo_293377.cost (S (Y₀ N)) (Y₀ N) ≤ -(1 / 6 : ℝ) * (4 / 3 : ℝ) ^ N := by
      rw [hS_le N le_rfl]
      simp only [OMA.S_mo_293377.cost, Y₀, p₀]
      have hdiff : (1 / 2 : ℝ) * (2 : ℝ) ^ N ≤ (2 : ℝ) ^ N - μ := by linarith
      have hsq : ((1 / 2 : ℝ) * (2 : ℝ) ^ N) ^ 2 ≤ ((2 : ℝ) ^ N - μ) ^ 2 := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      have hprod : (μ - (2 : ℝ) ^ N) * (-μ - -((2 : ℝ) ^ N)) = -((2 : ℝ) ^ N - μ) ^ 2 := by ring
      rw [hprod]
      have h43 : (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ N * ((1 / 2 : ℝ) * (2 : ℝ) ^ N) ^ 2 = (1 / 6 : ℝ) * (4 / 3 : ℝ) ^ N := by
        have h2 : ((2 : ℝ) ^ N) ^ 2 = (4 : ℝ) ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [mul_pow, h2]
        have h3 : (1 / 3 : ℝ) ^ N * (4 : ℝ) ^ N = (4 / 3 : ℝ) ^ N := by rw [← mul_pow]; norm_num
        calc (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ N * ((1 / 2 : ℝ) ^ 2 * (4 : ℝ) ^ N)
            = (1 / 6 : ℝ) * ((1 / 3 : ℝ) ^ N * (4 : ℝ) ^ N) := by ring
          _ = (1 / 6 : ℝ) * (4 / 3 : ℝ) ^ N := by rw [h3]
      have hpos : 0 < (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ N := by positivity
      nlinarith
    have hbern : 1 + (N : ℝ) * (1 / 3 : ℝ) ≤ (4 / 3 : ℝ) ^ N := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) N
      have h4 : (1 + 1 / 3 : ℝ) = 4 / 3 := by norm_num
      rwa [h4] at h
    have hN_ge : (3 * N₀ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_max_right 3 (3 * N₀)
    have hlt : -(1 / 6 : ℝ) * (4 / 3 : ℝ) ^ N < C := by
      linarith
    have hle := hmin S hS_mart hS_summable
    linarith
