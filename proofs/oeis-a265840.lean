import OMAStatements.S_oeis_a265840
open Finset Nat Real

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Filter Topology
open scoped Finset

namespace A265840Proof

private lemma two_mul_sum_Icc_one (m : ℕ) :
    2 * (Finset.Icc 1 m).sum id = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    simp only [id_eq] at ih ⊢
    linarith

private lemma prod_Icc_one_cube (m : ℕ) :
    (Finset.Icc 1 m).prod (fun k => k ^ 3) = (m.factorial) ^ 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, factorial_succ]
    ring

private lemma factorial_cube_le_a {n : ℕ} (hn : 18 ≤ n) :
    ((Nat.sqrt (2 * n) - 2).factorial) ^ 3 ≤ OMA.S_oeis_a265840.a n := by
  set m := Nat.sqrt (2 * n) - 2
  have hsq_ge : 6 ≤ Nat.sqrt (2 * n) := by
    rw [Nat.le_sqrt]
    omega
  have hm_ge : 4 ≤ m := by omega
  have hm2 : m + 2 = Nat.sqrt (2 * n) := by omega
  have hsq_le : (m + 2) * (m + 2) ≤ 2 * n := by
    rw [hm2]
    exact sqrt_le (2 * n)
  have hsum_m : 2 * (Finset.Icc 1 m).sum id = m * (m + 1) := two_mul_sum_Icc_one m
  have hsum_le : (Finset.Icc 1 m).sum id ≤ n := by nlinarith
  have hsum_ge_m : m ≤ (Finset.Icc 1 m).sum id := by nlinarith
  set R := n - (Finset.Icc 1 m).sum id
  set s₀ : Finset ℕ := insert (m + R) (Finset.Icc 1 (m - 1))
  have hnotmem : m + R ∉ Finset.Icc 1 (m - 1) := by
    simp only [mem_Icc]
    omega
  have hsub : s₀ ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [s₀, mem_insert, mem_Icc] at hx ⊢
    rcases hx with rfl | ⟨h1, h2⟩
    · omega
    · omega
  have hsum_m_split : (Finset.Icc 1 m).sum id = (Finset.Icc 1 (m - 1)).sum id + m := by
    have h1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h1, sum_Icc_succ_top (by omega : 1 ≤ (m - 1) + 1)]
    simp only [id_eq, ← h1]
  have hsum_s0 : s₀.sum id = n := by
    rw [sum_insert hnotmem]
    change m + R + (Finset.Icc 1 (m - 1)).sum id = n
    omega
  have hs0_mem : s₀ ∈ (Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n) := by
    rw [mem_filter, mem_powerset]
    exact ⟨hsub, hsum_s0⟩
  have hle_a : s₀.prod (fun k => k ^ 3) ≤ OMA.S_oeis_a265840.a n := by
    unfold OMA.S_oeis_a265840.a
    exact single_le_sum (f := fun s => s.prod (fun k => k ^ 3))
      (fun _ _ => zero_le _) hs0_mem
  have hprod_ge : (m.factorial) ^ 3 ≤ s₀.prod (fun k => k ^ 3) := by
    rw [← prod_Icc_one_cube m]
    have h1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h1, prod_Icc_succ_top (by omega : 1 ≤ (m - 1) + 1)]
    rw [← h1, prod_insert hnotmem, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : m ≤ m + R) 3)
  exact le_trans hprod_ge hle_a

private lemma log_factorial_ge (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤ Real.log (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := cast_pos.mpr (factorial_pos m)
  have hexp_pos : (0 : ℝ) < exp (m : ℝ) := exp_pos _
  have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ exp (m : ℝ) :=
    pow_div_factorial_le_exp (m : ℝ) (le_of_lt hm_pos) m
  have h2 : (m : ℝ) ^ m / exp (m : ℝ) ≤ (m.factorial : ℝ) := by
    rw [div_le_iff₀ hexp_pos]
    rw [div_le_iff₀ hfac_pos] at h1
    linarith
  have h3 := log_le_log (div_pos (pow_pos hm_pos m) hexp_pos) h2
  rw [log_div (pow_ne_zero m (ne_of_gt hm_pos)) (ne_of_gt hexp_pos),
    Real.log_pow, Real.log_exp] at h3
  exact h3

private lemma sqrt_two_mul_eq (n : ℕ) :
    sqrt (2 * (n : ℝ)) = 2 * sqrt ((n : ℝ) / 2) := by
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, sq_sqrt (by positivity)]
  ring

private lemma log_a_lower {n : ℕ} (hn : 18 ≤ n) :
    3 * ((Real.sqrt (2 * (n : ℝ)) - 3) * ((Real.log (n : ℝ) - Real.log 2) / 2)
      - sqrt (2 * (n : ℝ))) ≤ log (OMA.S_oeis_a265840.a n : ℝ) := by
  set m := Nat.sqrt (2 * n) - 2
  have hsq_ge : 6 ≤ Nat.sqrt (2 * n) := by
    rw [Nat.le_sqrt]
    omega
  have hm_ge : 4 ≤ m := by omega
  have hm2 : m + 2 = Nat.sqrt (2 * n) := by omega
  have hfac_le : ((m.factorial) ^ 3 : ℝ) ≤ (OMA.S_oeis_a265840.a n : ℝ) := by
    exact_mod_cast factorial_cube_le_a hn
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := cast_pos.mpr (factorial_pos m)
  have hlog1 : 3 * log (m.factorial : ℝ) ≤ log (OMA.S_oeis_a265840.a n : ℝ) := by
    have := log_le_log (pow_pos hfac_pos 3) hfac_le
    rw [Real.log_pow] at this
    simpa using this
  have hlog2 : (m : ℝ) * log (m : ℝ) - (m : ℝ) ≤ log (m.factorial : ℝ) :=
    log_factorial_ge m (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_le_sq : (m : ℝ) ≤ sqrt (2 * (n : ℝ)) := by
    have hsq : ((m : ℝ) + 2) ^ 2 ≤ 2 * (n : ℝ) := by
      have : (m + 2) * (m + 2) ≤ 2 * n := by
        rw [hm2]; exact sqrt_le (2 * n)
      exact_mod_cast (by nlinarith : (m + 2) ^ 2 ≤ 2 * n)
    have hle := le_sqrt_of_sq_le hsq
    linarith
  have hsq_le_m3 : sqrt (2 * (n : ℝ)) - 3 ≤ (m : ℝ) := by
    have hlt : 2 * (n : ℝ) < ((m : ℝ) + 3) ^ 2 := by
      have : 2 * n < (m + 3) * (m + 3) := by
        have hlt' := lt_succ_sqrt (2 * n)
        rw [← hm2] at hlt'
        exact hlt'
      exact_mod_cast (by nlinarith : 2 * n < (m + 3) ^ 2)
    have hlt2 : sqrt (2 * (n : ℝ)) < (m : ℝ) + 3 := by
      rw [sqrt_lt' (by positivity)]
      exact hlt
    linarith
  have hsq_ge6 : (6 : ℝ) ≤ sqrt (2 * (n : ℝ)) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    have : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hs2_eq : sqrt (2 * (n : ℝ)) / 2 = sqrt ((n : ℝ) / 2) := by
    linarith [sqrt_two_mul_eq n]
  have hm_ge_half : sqrt ((n : ℝ) / 2) ≤ (m : ℝ) := by
    linarith [hsq_le_m3, hsq_ge6, hs2_eq]
  have hlogm_ge : (Real.log (n : ℝ) - Real.log 2) / 2 ≤ Real.log (m : ℝ) := by
    have h1 := log_le_log (sqrt_pos.mpr (by positivity)) hm_ge_half
    rw [log_sqrt (by positivity), log_div (ne_of_gt hn_pos) (by norm_num)] at h1
    exact h1
  have hlog_sub_nonneg : 0 ≤ (Real.log (n : ℝ) - Real.log 2) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have := log_le_log (by norm_num) this
    linarith
  have hmul_ge : (Real.sqrt (2 * (n : ℝ)) - 3) * ((Real.log (n : ℝ) - Real.log 2) / 2)
      ≤ (m : ℝ) * log (m : ℝ) := by
    exact mul_le_mul hsq_le_m3 hlogm_ge hlog_sub_nonneg (by positivity)
  linarith

private lemma card_mul_succ_le_two_sum (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    s.card * (s.card + 1) ≤ 2 * s.sum id := by
  induction s using induction_on_max with
  | empty => simp
  | insert a t hmax ih =>
    have ha_pos : 1 ≤ a := hs a (mem_insert_self a t)
    have ht_pos : ∀ x ∈ t, 1 ≤ x := fun x hx => hs x (mem_insert_of_mem hx)
    have ha_notmem : a ∉ t := fun h => lt_irrefl a (hmax a h)
    have ht_sub : t ⊆ Finset.Icc 1 (a - 1) := by
      intro x hx
      rw [mem_Icc]
      exact ⟨ht_pos x hx, le_sub_one_of_lt (hmax x hx)⟩
    have ht_card : t.card ≤ a - 1 := by
      calc t.card ≤ (Finset.Icc 1 (a - 1)).card := card_le_card ht_sub
        _ = a - 1 := by rw [card_Icc]; omega
    have ht_le : t.card + 1 ≤ a := by omega
    rw [card_insert_of_notMem ha_notmem, sum_insert ha_notmem]
    have hih := ih ht_pos
    simp only [id_eq] at hih ⊢
    nlinarith

private lemma mul_log_div_le {N x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hN : exp 1 * y ≤ N) :
    x * log (N / x) ≤ y * log (N / y) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hN_pos : 0 < N := lt_of_lt_of_le (mul_pos (exp_pos 1) hy) hN
  set u := x / y
  have hu_pos : 0 < u := div_pos hx hy
  have hu_le : u ≤ 1 := (div_le_one hy).mpr hxy
  have hlog_u : -log u ≤ 1 / u - 1 := by
    have := log_le_sub_one_of_pos (one_div_pos.mpr hu_pos)
    rw [one_div, log_inv] at this
    simpa [one_div] using this
  have h1 : -u * log u ≤ 1 - u := by
    have := mul_le_mul_of_nonneg_left hlog_u (le_of_lt hu_pos)
    have hmul : u * (1 / u - 1) = 1 - u := by field_simp
    linarith
  have hlog_Ny : 1 ≤ log (N / y) := by
    have hNy : exp 1 ≤ N / y := (le_div_iff₀ hy).mpr hN
    have := log_le_log (exp_pos 1) hNy
    rwa [log_exp] at this
  have h2 : -u * log u ≤ (1 - u) * log (N / y) := by nlinarith
  have h3 : u * (log (N / y) - log u) ≤ log (N / y) := by linarith
  have hdiv : log (N / y) - log u = log (N / x) := by
    rw [← log_div (ne_of_gt (div_pos hN_pos hy)) (ne_of_gt hu_pos)]
    congr 1
    simp only [u]
    field_simp
  rw [hdiv] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hy)
  have hyu : y * u = x := by simp only [u]; field_simp
  rwa [← mul_assoc, hyu] at h4

private lemma term_le_exp {n : ℕ} (hn : 20 ≤ n) {s : Finset ℕ}
    (hs : s ∈ (Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n)) :
    ((s.prod (fun k => k ^ 3) : ℕ) : ℝ) ≤
      exp (3 * sqrt ((n : ℝ) / 2) * log (n : ℝ)) := by
  rw [mem_filter, mem_powerset] at hs
  rcases hs with ⟨hsub, hsum⟩
  have hpos : ∀ x ∈ s, 1 ≤ x := fun x hx => (mem_Icc.mp (hsub hx)).1
  have hne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h] at hsum
    simp at hsum
    omega
  set k := s.card
  have hk_pos : (0 : ℝ) < (k : ℝ) := cast_pos.mpr (card_pos.mpr hne)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_sq : (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
    have h1 := card_mul_succ_le_two_sum s hpos
    rw [hsum] at h1
    have h2 : k * k ≤ 2 * n := by nlinarith
    exact_mod_cast (by nlinarith : k ^ 2 ≤ 2 * n)
  have hk_le_sq : (k : ℝ) ≤ sqrt (2 * (n : ℝ)) := le_sqrt_of_sq_le hk_sq
  set c := (n : ℝ) / (k : ℝ)
  have hc_pos : 0 < c := div_pos hn_pos hk_pos
  have hsum_log : ∑ x ∈ s, log (x : ℝ) ≤ (k : ℝ) * log c := by
    have hterm : ∀ x ∈ s, log (x : ℝ) - log c ≤ (x : ℝ) / c - 1 := by
      intro x hx
      have hx_pos : (0 : ℝ) < (x : ℝ) := cast_pos.mpr (by have := hpos x hx; omega)
      have := log_le_sub_one_of_pos (div_pos hx_pos hc_pos)
      rwa [log_div (ne_of_gt hx_pos) (ne_of_gt hc_pos)] at this
    have hsum_ineq := sum_le_sum hterm
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      sum_const, nsmul_eq_mul, mul_one, ← sum_div] at hsum_ineq
    have hsum_real : ∑ x ∈ s, (x : ℝ) = (n : ℝ) := by
      rw [← cast_sum]
      exact_mod_cast hsum
    rw [hsum_real] at hsum_ineq
    have hdiv_c : (n : ℝ) / c = (k : ℝ) := by
      simp only [c]
      field_simp
    rw [hdiv_c] at hsum_ineq
    linarith
  have hexp_cond : exp 1 * sqrt (2 * (n : ℝ)) ≤ (n : ℝ) := by
    have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : (exp 1 * sqrt (2 * (n : ℝ))) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity)]
      have he2 : (exp 1) ^ 2 < 9 := by nlinarith [exp_pos 1]
      nlinarith
    nlinarith [mul_nonneg (le_of_lt (exp_pos 1)) (sqrt_nonneg (2 * (n : ℝ)))]
  have hk_bound : (k : ℝ) * log c ≤
      sqrt (2 * (n : ℝ)) * log ((n : ℝ) / sqrt (2 * (n : ℝ))) :=
    mul_log_div_le hk_pos hk_le_sq hexp_cond
  have hdiv_sq : (n : ℝ) / sqrt (2 * (n : ℝ)) = sqrt ((n : ℝ) / 2) := by
    rw [div_eq_iff (ne_of_gt (sqrt_pos.mpr (by positivity)))]
    rw [← sqrt_mul (by positivity)]
    have : (n : ℝ) / 2 * (2 * (n : ℝ)) = (n : ℝ) ^ 2 := by ring
    rw [this, sqrt_sq (le_of_lt hn_pos)]
  have hs2_eq : sqrt (2 * (n : ℝ)) = 2 * sqrt ((n : ℝ) / 2) := sqrt_two_mul_eq n
  have hrhs_le : sqrt (2 * (n : ℝ)) * log ((n : ℝ) / sqrt (2 * (n : ℝ))) ≤
      sqrt ((n : ℝ) / 2) * log (n : ℝ) := by
    rw [hdiv_sq, log_sqrt (by positivity), hs2_eq]
    have hlog_le : log ((n : ℝ) / 2) ≤ log (n : ℝ) :=
      log_le_log (by positivity) (by linarith)
    have hring : 2 * sqrt ((n : ℝ) / 2) * (log ((n : ℝ) / 2) / 2) =
        sqrt ((n : ℝ) / 2) * log ((n : ℝ) / 2) := by ring
    rw [hring]
    exact mul_le_mul_of_nonneg_left hlog_le (sqrt_nonneg _)
  have hprod_pos : (0 : ℝ) < ((s.prod (fun k => k ^ 3) : ℕ) : ℝ) := by
    rw [cast_prod]
    exact prod_pos (fun x hx => by
      have : (0 : ℝ) < (x : ℝ) := cast_pos.mpr (by have := hpos x hx; omega)
      exact_mod_cast pow_pos this 3)
  rw [← exp_log hprod_pos]
  apply exp_le_exp.mpr
  rw [cast_prod]
  have hne0 : ∀ x ∈ s, ((x ^ 3 : ℕ) : ℝ) ≠ 0 := fun x hx => by
    have : 1 ≤ x := hpos x hx
    positivity
  rw [log_prod hne0]
  have hsum3 : ∑ x ∈ s, log ((x ^ 3 : ℕ) : ℝ) = 3 * ∑ x ∈ s, log (x : ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hsum3]
  linarith

private lemma geom_sum_Icc (r : ℝ) (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.Icc 1 n, r ^ k = r - r ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    ring

private lemma card_filter_le_exp {n : ℕ} (hn : 1 ≤ n) :
    (((Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n)).card : ℝ) ≤
      exp (2 * sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := cast_pos.mpr (by omega)
  set t := 1 / sqrt (n : ℝ)
  have ht_pos : 0 < t := one_div_pos.mpr (sqrt_pos.mpr hn_pos)
  set S := (Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n)
  have h1 : (S.card : ℝ) * exp (-(n : ℝ) * t) ≤
      ∏ k ∈ Finset.Icc 1 n, (1 + exp (-(k : ℝ) * t)) := by
    rw [prod_one_add]
    have hsub : S ⊆ (Finset.Icc 1 n).powerset := filter_subset _ _
    have h2 : ∑ s ∈ S, ∏ k ∈ s, exp (-(k : ℝ) * t) ≤
        ∑ s ∈ (Finset.Icc 1 n).powerset, ∏ k ∈ s, exp (-(k : ℝ) * t) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ =>
        prod_nonneg (fun k _ => le_of_lt (exp_pos _)))
    have h3 : ∑ s ∈ S, ∏ k ∈ s, exp (-(k : ℝ) * t) =
        (S.card : ℝ) * exp (-(n : ℝ) * t) := by
      have hterm : ∀ s ∈ S, ∏ k ∈ s, exp (-(k : ℝ) * t) = exp (-(n : ℝ) * t) := by
        intro s hs
        rw [← exp_sum]
        congr 1
        have hsum : s.sum id = n := (mem_filter.mp hs).2
        have hsum_r : ∑ k ∈ s, (k : ℝ) = (n : ℝ) := by
          rw [← cast_sum]
          exact_mod_cast hsum
        calc ∑ k ∈ s, -(k : ℝ) * t = -(∑ k ∈ s, (k : ℝ)) * t := by
              rw [← sum_mul, sum_neg_distrib]
          _ = -(n : ℝ) * t := by rw [hsum_r]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    linarith
  have hprod_le : ∏ k ∈ Finset.Icc 1 n, (1 + exp (-(k : ℝ) * t)) ≤
      exp (∑ k ∈ Finset.Icc 1 n, exp (-(k : ℝ) * t)) := by
    rw [exp_sum]
    apply Finset.prod_le_prod
    · intro k _
      positivity
    · intro k _
      linarith [add_one_le_exp (exp (-(k : ℝ) * t))]
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, exp (-(k : ℝ) * t) ≤ 1 / t := by
    set r := exp (-t)
    have hr_pos : 0 < r := exp_pos _
    have hr_lt1 : r < 1 := exp_lt_one_iff.mpr (by linarith)
    have hrew : ∑ k ∈ Finset.Icc 1 n, exp (-(k : ℝ) * t) =
        ∑ k ∈ Finset.Icc 1 n, r ^ k := by
      apply sum_congr rfl
      intro k _
      rw [← exp_nat_mul]
      congr 1
      ring
    rw [hrew]
    have hgeom := geom_sum_Icc r n
    have h1mr : 0 < 1 - r := by linarith
    have hle_div : ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ r / (1 - r) := by
      rw [le_div_iff₀ h1mr, mul_comm]
      have : 0 ≤ r ^ (n + 1) := pow_nonneg (le_of_lt hr_pos) _
      linarith
    have hr_div : r / (1 - r) = 1 / (exp t - 1) := by
      have hexp_ne : exp t ≠ 0 := ne_of_gt (exp_pos t)
      have hr_inv : r = (exp t)⁻¹ := exp_neg t
      have hsub_ne : exp t - 1 ≠ 0 := by
        linarith [add_one_le_exp t]
      rw [hr_inv]
      field_simp
    have hdiv_le : 1 / (exp t - 1) ≤ 1 / t := by
      apply one_div_le_one_div_of_le ht_pos
      linarith [add_one_le_exp t]
    linarith
  have hcomb : (S.card : ℝ) * exp (-(n : ℝ) * t) ≤ exp (1 / t) :=
    le_trans h1 (le_trans hprod_le (exp_le_exp.mpr hsum_le))
  have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt (exp_pos ((n : ℝ) * t)))
  rw [mul_assoc, ← exp_add, ← exp_add] at hmul
  have hzero : -(n : ℝ) * t + (n : ℝ) * t = 0 := by ring
  rw [hzero, exp_zero, mul_one] at hmul
  have hexp_eq : 1 / t + (n : ℝ) * t = 2 * sqrt (n : ℝ) := by
    simp only [t]
    have hsq_pos : 0 < sqrt (n : ℝ) := sqrt_pos.mpr hn_pos
    have hsq_sq : sqrt (n : ℝ) ^ 2 = (n : ℝ) := sq_sqrt (le_of_lt hn_pos)
    field_simp
    linarith
  rwa [hexp_eq] at hmul

private lemma log_a_upper {n : ℕ} (hn : 20 ≤ n) :
    log (OMA.S_oeis_a265840.a n : ℝ) ≤
      3 * sqrt ((n : ℝ) / 2) * log (n : ℝ) + 2 * sqrt (n : ℝ) := by
  have ha_pos : (0 : ℝ) < (OMA.S_oeis_a265840.a n : ℝ) := by
    have h1 := factorial_cube_le_a (by omega : 18 ≤ n)
    have h2 : 0 < ((Nat.sqrt (2 * n) - 2).factorial) ^ 3 :=
      pow_pos (factorial_pos _) 3
    exact_mod_cast lt_of_lt_of_le h2 h1
  set S := (Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n)
  have ha_le : (OMA.S_oeis_a265840.a n : ℝ) ≤
      exp (3 * sqrt ((n : ℝ) / 2) * log (n : ℝ) + 2 * sqrt (n : ℝ)) := by
    have hcast : (OMA.S_oeis_a265840.a n : ℝ) =
        ∑ s ∈ S, ((s.prod (fun k => k ^ 3) : ℕ) : ℝ) := by
      unfold OMA.S_oeis_a265840.a
      rw [cast_sum]
    rw [hcast]
    calc ∑ s ∈ S, ((s.prod (fun k => k ^ 3) : ℕ) : ℝ)
        ≤ ∑ _s ∈ S, exp (3 * sqrt ((n : ℝ) / 2) * log (n : ℝ)) :=
          sum_le_sum (fun s hs => term_le_exp hn hs)
      _ = (S.card : ℝ) * exp (3 * sqrt ((n : ℝ) / 2) * log (n : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ exp (2 * sqrt (n : ℝ)) *
            exp (3 * sqrt ((n : ℝ) / 2) * log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (card_filter_le_exp (by omega)) (le_of_lt (exp_pos _))
      _ = exp (3 * sqrt ((n : ℝ) / 2) * log (n : ℝ) + 2 * sqrt (n : ℝ)) := by
          rw [← exp_add, add_comm]
  have hlog := log_le_log ha_pos ha_le
  rwa [log_exp] at hlog

private lemma tendsto_log_nat :
    Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sqrt_two_nat :
    Tendsto (fun n : ℕ => sqrt (2 * (n : ℝ))) atTop atTop :=
  (Filter.tendsto_atTop_atTop.mpr fun b => by
    refine ⟨max 0 (b ^ 2), fun x hx => ?_⟩
    exact le_sqrt_of_sq_le (le_trans (le_max_right 0 (b ^ 2)) hx)).comp
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)

private lemma main_proof :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => log (OMA.S_oeis_a265840.a n : ℝ))
      (fun n : ℕ => 3 * sqrt ((n : ℝ) / 2) * (log (2 * (n : ℝ)) - 2)) := by
  set f : ℕ → ℝ := fun n => log (OMA.S_oeis_a265840.a n : ℝ)
  set h : ℕ → ℝ := fun n => 3 * sqrt ((n : ℝ) / 2) * log (n : ℝ)
  set g : ℕ → ℝ := fun n => 3 * sqrt ((n : ℝ) / 2) * (log (2 * (n : ℝ)) - 2)
  have hh_ne : ∀ᶠ n : ℕ in atTop, h n ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 20] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsq_pos : 0 < sqrt ((n : ℝ) / 2) := sqrt_pos.mpr (by positivity)
    dsimp only [h]
    exact ne_of_gt (by positivity)
  have hfh : Asymptotics.IsEquivalent atTop f h := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hh_ne]
    set lo : ℕ → ℝ := fun n =>
      (1 - 3 / Real.sqrt (2 * (n : ℝ))) * (1 - Real.log 2 / Real.log (n : ℝ)) -
        2 / log (n : ℝ)
    set hi : ℕ → ℝ := fun n => 1 + 2 * Real.sqrt 2 / (3 * Real.log (n : ℝ))
    have hlo_tend : Tendsto lo atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => 3 / sqrt (2 * (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_sqrt_two_nat
      have h2 : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_nat
      have h3 : Tendsto (fun n : ℕ => 2 / log (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_nat
      have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h2)).sub h3
      simpa [lo] using hlim
    have hhi_tend : Tendsto hi atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => 2 * Real.sqrt 2 / (3 * Real.log (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) tendsto_log_nat)
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add h1
      simpa [hi] using hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 20] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
      have hsq_pos : 0 < sqrt ((n : ℝ) / 2) := sqrt_pos.mpr (by positivity)
      have hh_pos : 0 < h n := by dsimp only [h]; positivity
      have hs2_eq : sqrt (2 * (n : ℝ)) = 2 * sqrt ((n : ℝ) / 2) := sqrt_two_mul_eq n
      have hlow := log_a_lower (by omega : 18 ≤ n)
      have hdiv := div_le_div_of_nonneg_right hlow (le_of_lt hh_pos)
      have heq : 3 * ((Real.sqrt (2 * (n : ℝ)) - 3) * ((Real.log (n : ℝ) - Real.log 2) / 2) -
          sqrt (2 * (n : ℝ))) / h n = lo n := by
        simp only [h, lo, hs2_eq]
        field_simp
        all_goals ring
      rw [heq] at hdiv
      exact hdiv
    · filter_upwards [Filter.eventually_ge_atTop 20] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
      have hsq_pos : 0 < sqrt ((n : ℝ) / 2) := sqrt_pos.mpr (by positivity)
      have hh_pos : 0 < h n := by dsimp only [h]; positivity
      have hup := log_a_upper hn
      have hdiv := div_le_div_of_nonneg_right hup (le_of_lt hh_pos)
      have hsq_rel : Real.sqrt (n : ℝ) = Real.sqrt 2 * Real.sqrt ((n : ℝ) / 2) := by
        rw [← Real.sqrt_mul (by norm_num)]
        congr 1
        ring
      have heq : (3 * sqrt ((n : ℝ) / 2) * log (n : ℝ) + 2 * sqrt (n : ℝ)) / h n =
          hi n := by
        simp only [h, hi, hsq_rel]
        field_simp
        all_goals ring
      rw [heq] at hdiv
      exact hdiv
  have hgh : Asymptotics.IsEquivalent atTop g h := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hh_ne]
    have h1 : Tendsto (fun n : ℕ => 1 + (Real.log 2 - 2) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (Real.log 2 - 2) / Real.log (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_nat
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 20] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsq_pos : 0 < sqrt ((n : ℝ) / 2) := sqrt_pos.mpr (by positivity)
    simp only [Pi.div_apply, g, h]
    rw [log_mul (by norm_num) (ne_of_gt hn_pos)]
    field_simp
    all_goals ring
  exact hfh.trans hgh.symm

end A265840Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a265840.main :=
  A265840Proof.main_proof
