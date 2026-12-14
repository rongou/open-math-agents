import FormalConjectures.OEIS.«206911»

open Filter Topology OeisA206911

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma h800 : (7.2624 : ℚ) < harmonic 800 ∧ harmonic 800 < (7.2625 : ℚ) := by decide +kernel

private lemma egamma :
    (16 : ℝ) / 9 < Real.exp Real.eulerMascheroniConstant ∧
      Real.exp Real.eulerMascheroniConstant < (41 : ℝ) / 23 := by
  have hl := Real.exp_lt_exp.2 (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 800)
  have hr := Real.exp_lt_exp.2 (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 800)
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', OfNat.ofNat_ne_zero, if_false, Real.exp_sub] at hl hr
  rw [Real.exp_log (by positivity)] at hl hr
  have hlo : (7.2624 : ℝ) < harmonic 800 := by rw [← show ((7.2624 : ℚ) : ℝ) = 7.2624 by norm_num]; exact Rat.cast_lt.2 h800.1
  have hhi : (harmonic 800 : ℝ) < 7.2625 := by rw [← show ((7.2625 : ℚ) : ℝ) = 7.2625 by norm_num]; exact Rat.cast_lt.2 h800.2
  have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  have elo : (1424 : ℝ) < Real.exp 7.2624 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (0.2624 : ℝ)) (by norm_num) 8
    rw [show (7.2624 : ℝ) = 7 + 0.2624 by norm_num, Real.exp_add, h7]
    calc (1424 : ℝ) < 2.7182818283 ^ 7 * ∑ k ∈ Finset.range 8, (0.2624 : ℝ) ^ k / k.factorial := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
      _ ≤ _ := by gcongr; exact Real.exp_one_gt_d9.le
  have ehi : Real.exp 7.2625 < (800 : ℝ) * (41 / 23) := by
    have hs := Real.exp_bound' (x := (0.2625 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by decide)
    rw [show (7.2625 : ℝ) = 7 + 0.2625 by norm_num, Real.exp_add, h7]
    calc _ ≤ (2.7182818286 : ℝ) ^ 7 *
          ((∑ k ∈ Finset.range 8, (0.2625 : ℝ) ^ k / k.factorial) + (0.2625 : ℝ) ^ 8 * (8 + 1) / ((8 : ℕ).factorial * 8)) := by
          gcongr; exacts [Real.exp_one_lt_d9.le, hs]
      _ < _ := by norm_num [Finset.sum_range_succ, Nat.factorial]
  refine ⟨lt_trans ((lt_div_iff₀ (by positivity)).2 (by
    rw [show (16 : ℝ) / 9 * (((800 : ℕ) : ℝ) + 1) = 1424 by norm_num]; exact elo.trans (Real.exp_lt_exp.2 hlo))) hl,
    hr.trans ((div_lt_iff₀ (by positivity)).2 (by rw [mul_comm]; push_cast; exact (Real.exp_lt_exp.2 hhi).trans ehi))⟩

private lemma gap (n : ℕ) (hn : 1 ≤ n) : diff n = 2 ∨ diff n = 3 := by
  by_cases hs : n < 5
  · interval_cases n <;> norm_num [diff, a_1, a_2, a_3, a_4, a_5]
  let E (k : ℕ) : ℝ := Real.exp (harmonic k : ℝ)
  have st (k : ℕ) : E (k + 1) = E k * Real.exp (((k : ℝ) + 1)⁻¹) := by simp [E, harmonic_succ, Real.exp_add]
  have eup (k : ℕ) (hk : 0 < k) : Real.exp (((k : ℝ) + 1)⁻¹) ≤ 1 + (k : ℝ)⁻¹ := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    calc _ ≤ 1 / (1 - ((k : ℝ) + 1)⁻¹) := Real.exp_bound_div_one_sub_of_interval (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
      _ = 1 + (k : ℝ)⁻¹ := by field_simp <;> simp [hk'.ne']
  have hEu (k : ℕ) (hk : 5 ≤ k) : E k ≤ 2 * (k : ℝ) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have hs5 : (harmonic 5 : ℝ) = 137 / 60 := by norm_num [harmonic, Finset.sum_range_succ]
      change Real.exp (harmonic 5 : ℝ) ≤ 2 * 5; rw [hs5]
      have hp : (Real.exp (137 / 60)) ^ 60 < (10 : ℝ) ^ 60 := by
        rw [← Real.exp_nat_mul, show ((60 : ℕ) : ℝ) * (137 / 60) = ((137 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_nonneg _) (by decide)).trans (by norm_num)
      linarith [lt_of_pow_lt_pow_left₀ 60 (by norm_num) hp]
    | succ k hk ih =>
      have hk' : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      calc E (k + 1) = E k * Real.exp (((k : ℝ) + 1)⁻¹) := st k
        _ ≤ (2 * (k : ℝ)) * (1 + (k : ℝ)⁻¹) := mul_le_mul ih (eup k (by omega)) (Real.exp_nonneg _) (by positivity)
        _ = 2 * (↑(k + 1) : ℝ) := by push_cast; field_simp
  have hEl (k : ℕ) : (k : ℝ) + 1 ≤ E k := by
    rw [← Real.exp_log (by positivity : 0 < (k : ℝ) + 1)]
    exact Real.exp_le_exp.2 (by simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic k)
  have hlo : E n + 1 ≤ E (n + 1) := by
    rw [st]
    have := mul_le_mul (hEl n) (show ((n : ℝ) + 1)⁻¹ ≤ Real.exp (((n : ℝ) + 1)⁻¹) - 1 by linarith [Real.add_one_le_exp (((n : ℝ) + 1)⁻¹)]) (by positivity) (Real.exp_nonneg _)
    have : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := by field_simp
    linarith
  have hhi : E (n + 1) ≤ E n + 2 := by
    rw [st]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have : E n * (n : ℝ)⁻¹ ≤ 2 := by rw [← div_eq_mul_inv]; exact (div_le_iff₀ hn').2 (hEu n (by omega))
    linarith [mul_le_mul_of_nonneg_left (eup n hn) (Real.exp_nonneg (harmonic n : ℝ))]
  have hfl : ⌊E n - 1⌋ + 1 ≤ ⌊E (n + 1) - 1⌋ := Int.le_floor.2 (by push_cast; linarith [Int.floor_le (E n - 1)])
  have hfu : ⌊E (n + 1) - 1⌋ ≤ ⌊E n - 1⌋ + 2 := Int.floor_le_iff.2 (by push_cast; linarith [Int.lt_floor_add_one (E n - 1)])
  have fn (k : ℕ) : 0 ≤ ⌊E k - 1⌋ := Int.floor_nonneg.2 (by linarith [hEl k, Nat.cast_nonneg (α := ℝ) k])
  unfold diff a; push_cast
  change (n : ℤ) + 1 + (↑⌊E (n + 1) - 1⌋.toNat : ℤ) - ((n : ℤ) + (↑⌊E n - 1⌋.toNat : ℤ)) = 2 ∨
    (n : ℤ) + 1 + (↑⌊E (n + 1) - 1⌋.toNat : ℤ) - ((n : ℤ) + (↑⌊E n - 1⌋.toNat : ℤ)) = 3
  rw [Int.toNat_of_nonneg (fn (n + 1)), Int.toNat_of_nonneg (fn n)]; omega

private lemma bal (N : ℕ) : (count3 N : ℤ) + count2 N = N ∧ (count3 N : ℤ) + 2 * N + a 1 = a (N + 1) := by
  induction N with
  | zero => simp [count2, count3]
  | succ N ih =>
    have h2 : count2 (N + 1) = count2 N + if diff (N + 1) = 2 then 1 else 0 := Finset.sum_range_succ ..
    have h3 : count3 (N + 1) = count3 N + if diff (N + 1) = 3 then 1 else 0 := Finset.sum_range_succ ..
    rw [h2, h3]
    rcases gap (N + 1) (by omega) with h | h <;>
      (have hd := h; change (a (N + 1 + 1) : ℤ) - a (N + 1) = _ at h; norm_num [hd] <;> constructor <;> push_cast <;> omega)

theorem OMA.solution : type_of% @OeisA206911.conjecture_2 := by
  let c := Real.exp Real.eulerMascheroniConstant
  let d (N : ℕ) : ℝ := (N : ℝ) + 1
  let Y (N : ℕ) : ℝ := Real.exp (harmonic (N + 1) : ℝ)
  have hd (N : ℕ) : 0 < d N := by dsimp [d]; positivity
  have hinv : Tendsto (fun N : ℕ => (d N)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, d] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1)
  have hsm (b : ℝ) : Tendsto (fun N : ℕ => b / d N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := b)).mul hinv
  have hY : Tendsto (fun N : ℕ => Y N / d N) atTop (𝓝 c) :=
    (((Real.continuous_exp.tendsto _).comp Real.tendsto_harmonic_sub_log).comp (tendsto_add_atTop_nat 1)).congr fun N => by
      change Real.exp ((harmonic (N + 1) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ)) = Y N / d N
      rw [Real.exp_sub, Real.exp_log (by positivity)]; simp only [Y, d, Nat.cast_add, Nat.cast_one]
  have herr : Tendsto (fun N : ℕ => ((⌊Y N - 1⌋ : ℝ) - Y N) / d N) atTop (𝓝 0) :=
    (hsm (-2)).squeeze (hsm (-1))
      (fun N => div_le_div_of_nonneg_right (by linarith [Int.lt_floor_add_one (Y N - 1)]) (hd N).le)
      (fun N => div_le_div_of_nonneg_right (by linarith [Int.floor_le (Y N - 1)]) (hd N).le)
  have hA : Tendsto (fun N : ℕ => (a (N + 1) : ℝ) / d N) atTop (𝓝 (1 + c)) := by
    simpa only [add_zero] using (((tendsto_const_nhds (x := (1 : ℝ))).add hY).add herr).congr fun N => by
      have hf : 0 ≤ ⌊Y N - 1⌋ := Int.floor_nonneg.2 (sub_nonneg.2 (Real.one_le_exp (Rat.cast_nonneg.2 (Finset.sum_nonneg fun _ _ => by positivity))))
      have hc : ((⌊Y N - 1⌋.toNat : ℕ) : ℝ) = ⌊Y N - 1⌋ := by exact_mod_cast Int.toNat_of_nonneg hf
      have ha : (a (N + 1) : ℝ) = d N + ⌊Y N - 1⌋ := by simp only [a, Nat.cast_add, Nat.cast_one, d]; rw [← hc]
      rw [ha]; field_simp [(hd N).ne']; ring
  have h3 : Tendsto (fun N : ℕ => (count3 N : ℝ) / d N) atTop (𝓝 (c - 1)) := by
    rw [show c - 1 = (1 + c) - 2 by ring]
    exact (hA.sub tendsto_const_nhds).congr fun N => by
      have heq : (count3 N : ℝ) + 2 * N + a 1 = a (N + 1) := by exact_mod_cast (bal N).2
      rw [a_1] at heq; field_simp [(hd N).ne']; dsimp [d]; push_cast at heq; linarith
  have h2 : Tendsto (fun N : ℕ => (count2 N : ℝ) / d N) atTop (𝓝 (2 - c)) := by
    rw [show 2 - c = 1 - 0 - (c - 1) by ring]
    exact ((tendsto_const_nhds.sub (hsm 1)).sub h3).congr fun N => by
      have heq : (count3 N : ℝ) + count2 N = N := by exact_mod_cast (bal N).1
      field_simp [(hd N).ne']; dsimp [d]; linarith
  have hc := egamma; have hp : 0 < 2 - c := by linarith [hc.2]
  refine ⟨(c - 1) / (2 - c), (lt_div_iff₀ hp).2 (by linarith [hc.1]), (div_lt_iff₀ hp).2 (by linarith [hc.2]),
    (h3.div h2 hp.ne').congr fun N => div_div_div_cancel_right₀ (hd N).ne' _ _⟩
