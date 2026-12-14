import OMAReductions.R_oeis_a109326_R1_H1_R1

-- Step oeis-a109326.R1.H1: hypothesis H1 of reduction oeis-a109326.R1
-- Credit: @sanluo561-code
-- H1 := ∀ n : ℕ, 2 < n → ((∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82) ∈ {m : ℕ | 0 < m ∧ numPal m = n}

namespace OMA.S_oeis_a109326

private def m (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82

private lemma sum_ge_100 {n : ℕ} (hn : 3 ≤ n) :
    100 ≤ ∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1) := by
  have h0 : 0 ∈ Finset.range (n - 2) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun k => 10 ^ (2 ^ k + 1)) (fun _ _ => Nat.zero_le _) h0
  simpa using hle

private lemma m_pos {n : ℕ} (hn : 3 ≤ n) : 0 < m n := by
  unfold m
  have h100 := sum_ge_100 hn
  omega

private lemma m_three : m 3 = 21 := by
  unfold m
  norm_num

private lemma m_four : m 4 = 1022 := by
  unfold m
  norm_num [Finset.sum_range_succ]

private lemma add_sub_82 {S T n : ℕ} (hS : 100 ≤ S) :
    S + T + (n + 1) - 82 = (S + n - 82) + T + 1 := by omega

private lemma add_sub_82_decomp {S T1 T2 n : ℕ} (hS : 100 ≤ S) :
    S + T1 + T2 + n - 82 = T2 + T1 + (S + n - 82) := by omega

private lemma m_succ {n : ℕ} (hn : 3 ≤ n) :
    m (n + 1) = m n + 10 ^ (2 ^ (n - 2) + 1) + 1 := by
  unfold m
  have h100 := sum_ge_100 hn
  have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
  rw [hsub, Finset.sum_range_succ]
  exact add_sub_82 h100

private lemma ofDigits_replicate_zero (k : ℕ) :
    Nat.ofDigits 10 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih]

private lemma ofDigits_append_pow (a b : List ℕ) :
    Nat.ofDigits 10 (a ++ b) = Nat.ofDigits 10 a + 10 ^ a.length * Nat.ofDigits 10 b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, List.length_cons, ih]
    ring

private lemma digits_pow_ten (k : ℕ) :
    Nat.digits 10 (10 ^ k) = List.replicate k 0 ++ [1] := by
  have hval : Nat.ofDigits 10 (List.replicate k 0 ++ [1]) = 10 ^ k := by
    rw [ofDigits_append_pow, ofDigits_replicate_zero, List.length_replicate]
    simp [Nat.ofDigits_cons]
  rw [← hval]
  refine Nat.digits_ofDigits 10 (by decide) _ ?_ ?_
  · intro d hd
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    rcases hd with ⟨_, rfl⟩ | rfl <;> decide
  · intro hne
    simp

private lemma digits_pow_ten_add_one {k : ℕ} (hk : 1 ≤ k) :
    Nat.digits 10 (10 ^ k + 1) = 1 :: List.replicate (k - 1) 0 ++ [1] := by
  have hval : Nat.ofDigits 10 (1 :: List.replicate (k - 1) 0 ++ [1]) = 10 ^ k + 1 := by
    change Nat.ofDigits 10 ([1] ++ List.replicate (k - 1) 0 ++ [1]) = 10 ^ k + 1
    rw [ofDigits_append_pow, ofDigits_append_pow, ofDigits_replicate_zero]
    rw [List.length_append, List.length_singleton, List.length_replicate]
    have hk' : 1 + (k - 1) = k := by omega
    rw [hk']
    simp only [pow_one, mul_zero, add_zero, Nat.ofDigits_cons, Nat.ofDigits_nil, mul_one]
    omega
  rw [← hval]
  refine Nat.digits_ofDigits 10 (by decide) _ ?_ ?_
  · intro d hd
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | ⟨_, rfl⟩ | rfl <;> decide
  · intro hne
    simp

private lemma isPal_pow_ten_add_one {k : ℕ} (hk : 1 ≤ k) : IsPal (10 ^ k + 1) := by
  unfold IsPal
  rw [digits_pow_ten_add_one hk]
  simp

private lemma digits_drop_pow_ten (q h : ℕ) (hq : 10 ^ h ≤ q) :
    (Nat.digits 10 q).drop h = Nat.digits 10 (q / 10 ^ h) := by
  induction h generalizing q with
  | zero => simp
  | succ h ih =>
    have hq0 : 0 < q := by
      have : 1 ≤ 10 ^ (h + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    rw [Nat.digits_def' (by decide) hq0, List.drop_succ_cons]
    have hq' : 10 ^ h ≤ q / 10 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      simpa [pow_succ, mul_comm] using hq
    rw [ih (q / 10) hq', Nat.div_div_eq_div_mul, pow_succ']

private lemma digits_len_of_bounds {q k : ℕ} (hlo : 10 ^ k ≤ q) (hhi : q < 10 ^ (k + 1)) :
    (Nat.digits 10 q).length = k + 1 := by
  have h1 : k + 1 ≤ (Nat.digits 10 q).length := by
    by_contra hlt
    rw [not_le] at hlt
    have hqlt : q < 10 ^ (Nat.digits 10 q).length :=
      Nat.lt_base_pow_length_digits (by decide)
    have hpow : 10 ^ (Nat.digits 10 q).length ≤ 10 ^ k :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2 : (Nat.digits 10 q).length ≤ k + 1 := by
    by_contra hgt
    rw [not_le] at hgt
    have hq0 : q ≠ 0 := by
      have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    have hle : 10 ^ (Nat.digits 10 q).length ≤ 10 * q :=
      Nat.base_pow_length_digits_le 10 q (by decide) hq0
    have hpow : 10 ^ (k + 2) ≤ 10 ^ (Nat.digits 10 q).length :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ'] at hpow
    omega
  omega

private lemma take_eq_reverse_drop {α : Type*} {d : List α} {h : ℕ}
    (hlen : d.length = 2 * h) (hpal : d = d.reverse) :
    d.take h = (d.drop h).reverse := by
  have h1 : d.take h = (d.reverse).take h := by rw [← hpal]
  rw [h1, List.take_reverse]
  have hsub : d.length - h = h := by omega
  rw [hsub]

private def r (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (n - 4), 10 ^ (2 ^ k + 1)) + n - 82

private lemma r_sum_ge_100 {n : ℕ} (hn : 5 ≤ n) :
    100 ≤ ∑ k ∈ Finset.range (n - 4), 10 ^ (2 ^ k + 1) := by
  have h0 : 0 ∈ Finset.range (n - 4) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun k => 10 ^ (2 ^ k + 1)) (fun _ _ => Nat.zero_le _) h0
  simpa using hle

private lemma r_lt_pow {n : ℕ} (hn : 5 ≤ n) : r n < 10 ^ (2 ^ (n - 4)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold r
    norm_num
  | succ n hn ih =>
    have hsub : n + 1 - 4 = (n - 4) + 1 := by omega
    have hge : 100 ≤ ∑ k ∈ Finset.range (n - 4), 10 ^ (2 ^ k + 1) := r_sum_ge_100 hn
    have hstep : r (n + 1) = r n + 10 ^ (2 ^ (n - 4) + 1) + 1 := by
      unfold r
      rw [hsub, Finset.sum_range_succ]
      set S := ∑ k ∈ Finset.range (n - 4), 10 ^ (2 ^ k + 1)
      have hS : 100 ≤ S := hge
      set T := 10 ^ (2 ^ (n - 4) + 1)
      omega
    set a := 2 ^ (n - 4) with ha
    have hstep' : r (n + 1) = r n + 10 ^ (a + 1) + 1 := by simpa [← ha] using hstep
    have ha2 : 2 ≤ a := by
      have : 2 ^ 1 ≤ 2 ^ (n - 4) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa [← ha] using this
    have hlt2 : 10 ^ a + 10 ^ (a + 1) < 10 ^ (a + 2) := by
      rw [pow_succ (10 : ℕ) (a + 1), pow_succ (10 : ℕ) a]
      have hp : 1 ≤ 10 ^ a := Nat.one_le_pow _ _ (by decide)
      omega
    have hpow : 10 ^ (a + 2) ≤ 10 ^ (2 * a) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hexp : 2 ^ (n + 1 - 4) = 2 * a := by
      rw [hsub, pow_succ', ← ha]
    rw [hexp]
    calc r (n + 1) = r n + 10 ^ (a + 1) + 1 := hstep'
      _ ≤ 10 ^ a + 10 ^ (a + 1) := by omega
      _ < 10 ^ (a + 2) := hlt2
      _ ≤ 10 ^ (2 * a) := hpow

private lemma m_decomp {n : ℕ} (hn : 5 ≤ n) :
    let h := 2 ^ (n - 4) + 1
    m n = 10 ^ (2 * h - 1) + 10 ^ h + r n := by
  intro h
  have hrge := r_sum_ge_100 hn
  have h1 : n - 2 = (n - 4) + 2 := by omega
  have h2 : 2 ^ (n - 3) + 1 = 2 * h - 1 := by
    have : n - 3 = (n - 4) + 1 := by omega
    rw [this, pow_succ']
    dsimp [h]
    omega
  unfold m r
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
  have hn4 : n - 4 + 1 = n - 3 := by omega
  rw [hn4, h2]
  have hpow : 2 ^ (n - 4) + 1 = h := rfl
  rw [hpow]
  exact add_sub_82_decomp hrge

private lemma two_mul_pow_ten_lt (k : ℕ) : 2 * 10 ^ k < 10 ^ (k + 1) := by
  rw [pow_succ]
  have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
  omega

private lemma lp_m_large {n : ℕ} (hn : 5 ≤ n) :
    lp (m n) = 10 ^ (2 ^ (n - 3) + 1) + 1 := by
  set h := 2 ^ (n - 4) + 1
  have hh3 : 3 ≤ h := by
    have : 2 ^ 1 ≤ 2 ^ (n - 4) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [h]
    omega
  have hexp : 2 ^ (n - 3) + 1 = 2 * h - 1 := by
    have : n - 3 = (n - 4) + 1 := by omega
    rw [this, pow_succ']
    dsimp [h]
    omega
  rw [hexp]
  set P := 10 ^ (2 * h - 1) + 1
  have hm := m_decomp hn
  dsimp only at hm
  change m n = 10 ^ (2 * h - 1) + 10 ^ h + r n at hm
  have hrlt : r n < 10 ^ (h - 1) := by
    simpa [h] using r_lt_pow hn
  have hP_le : P ≤ m n := by
    have h10 : 1 ≤ 10 ^ h := Nat.one_le_pow _ _ (by decide)
    dsimp [P]
    omega
  have hP_pal : IsPal P := isPal_pow_ten_add_one (by omega)
  unfold lp
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hP_le, fun _ => hP_pal, ?_⟩
  intro q hq_gt hq_le hq_pal
  have hr_le : r n < 10 ^ h := lt_of_lt_of_le hrlt (Nat.pow_le_pow_right (by decide) (by omega))
  have hm_lt : m n < 10 ^ (2 * h) := by
    have hpow : 2 * 10 ^ h < 10 ^ (2 * h - 1) := by
      have hp1 := two_mul_pow_ten_lt h
      have hp2 : 10 ^ (h + 1) ≤ 10 ^ (2 * h - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpow2 : 2 * 10 ^ (2 * h - 1) < 10 ^ (2 * h) := by
      have e : 2 * h = (2 * h - 1) + 1 := by omega
      calc 2 * 10 ^ (2 * h - 1) < 10 ^ ((2 * h - 1) + 1) := two_mul_pow_ten_lt (2 * h - 1)
        _ = 10 ^ (2 * h) := by rw [← e]
    omega
  have hq_lo : 10 ^ (2 * h - 1) ≤ q := by
    dsimp [P] at hq_gt
    omega
  have hq_hi : q < 10 ^ (2 * h) := lt_of_le_of_lt hq_le hm_lt
  have hlen : (Nat.digits 10 q).length = 2 * h := by
    have e : 2 * h = (2 * h - 1) + 1 := by omega
    have hq_hi' : q < 10 ^ ((2 * h - 1) + 1) := by rwa [← e]
    have hl := digits_len_of_bounds hq_lo hq_hi'
    omega
  have hq_ge_h : 10 ^ h ≤ q :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hq_lo
  have hdiv_lo : 10 ^ (h - 1) ≤ q / 10 ^ h := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
    have e : 10 ^ (h - 1) * 10 ^ h = 10 ^ (2 * h - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e]
    exact hq_lo
  have hdiv_hi : q / 10 ^ h ≤ 10 ^ (h - 1) + 1 := by
    have hm_div : m n = (10 ^ (h - 1) + 1) * 10 ^ h + r n := by
      have e : 10 ^ (h - 1) * 10 ^ h = 10 ^ (2 * h - 1) := by
        rw [← pow_add]
        congr 1
        omega
      linarith [e, hm]
    have hlt : q < (10 ^ (h - 1) + 2) * 10 ^ h := by
      linarith [hq_le, hm_div, hr_le]
    have hd : q / 10 ^ h < 10 ^ (h - 1) + 2 :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    omega
  have hdrop : (Nat.digits 10 q).drop h = Nat.digits 10 (q / 10 ^ h) :=
    digits_drop_pow_ten q h hq_ge_h
  have htake : (Nat.digits 10 q).take h = (Nat.digits 10 (q / 10 ^ h)).reverse := by
    rw [← hdrop]
    exact take_eq_reverse_drop hlen hq_pal
  have hq_recon : q = Nat.ofDigits 10 ((Nat.digits 10 q).take h ++ (Nat.digits 10 q).drop h) := by
    rw [List.take_append_drop, Nat.ofDigits_digits]
  rcases (show q / 10 ^ h = 10 ^ (h - 1) ∨ q / 10 ^ h = 10 ^ (h - 1) + 1 by omega) with hqdiv | hqdiv
  · rw [htake, hdrop, hqdiv, digits_pow_ten] at hq_recon
    have hrev : (List.replicate (h - 1) 0 ++ [1]).reverse = 1 :: List.replicate (h - 1) 0 := by simp
    rw [hrev, ofDigits_append_pow] at hq_recon
    have hlen1 : (1 :: List.replicate (h - 1) 0).length = h := by simp; omega
    have hval1 : Nat.ofDigits 10 (1 :: List.replicate (h - 1) 0) = 1 := by
      change Nat.ofDigits 10 ([1] ++ List.replicate (h - 1) 0) = 1
      rw [ofDigits_append_pow, ofDigits_replicate_zero]
      simp [Nat.ofDigits_cons]
    have hval2 : Nat.ofDigits 10 (List.replicate (h - 1) 0 ++ [1]) = 10 ^ (h - 1) := by
      rw [← digits_pow_ten, Nat.ofDigits_digits]
    rw [hlen1, hval1, hval2] at hq_recon
    have e : 10 ^ h * 10 ^ (h - 1) = 10 ^ (2 * h - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e] at hq_recon
    dsimp [P] at hq_gt
    omega
  · rw [htake, hdrop, hqdiv, digits_pow_ten_add_one (by omega)] at hq_recon
    have hrev : (1 :: List.replicate (h - 1 - 1) 0 ++ [1]).reverse =
        1 :: List.replicate (h - 1 - 1) 0 ++ [1] := by simp
    rw [hrev, ofDigits_append_pow] at hq_recon
    have hlen1 : (1 :: List.replicate (h - 1 - 1) 0 ++ [1]).length = h := by simp; omega
    have hval1 : Nat.ofDigits 10 (1 :: List.replicate (h - 1 - 1) 0 ++ [1]) = 10 ^ (h - 1) + 1 := by
      rw [← digits_pow_ten_add_one (by omega), Nat.ofDigits_digits]
    rw [hlen1, hval1] at hq_recon
    have e : 10 ^ h * (10 ^ (h - 1) + 1) = 10 ^ (2 * h - 1) + 10 ^ h := by
      rw [mul_add, mul_one, ← pow_add]
      congr 1
      congr 1
      omega
    rw [e] at hq_recon
    omega

private lemma step_m_succ {n : ℕ} (hn : 4 ≤ n) : step (m n) = m (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · unfold step
    rw [m_four, m_three]
    have hlp : lp 1022 = 1001 := by decide
    rw [hlp]
  · have hn5 : 5 ≤ n := by omega
    unfold step
    rw [lp_m_large hn5]
    have hrec := m_succ (n := n - 1) (by omega)
    have he : n - 1 + 1 = n := by omega
    have he2 : n - 1 - 2 = n - 3 := by omega
    rw [he, he2] at hrec
    omega

private lemma iter_step_m_three {n : ℕ} (hn : 3 ≤ n) :
    step^[n - 3] (m n) = 21 := by
  induction n, hn using Nat.le_induction with
  | base => simp [m_three]
  | succ n hn ih =>
    have hsub : n + 1 - 3 = (n - 3) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply, step_m_succ (by omega)]
    simpa using ih

private lemma iter_step_pos_21 (k : ℕ) (hk : k < 3) : step^[k] 21 ≠ 0 := by
  have h1 : lp 21 = 11 := by decide
  have h2 : lp 10 = 9 := by decide
  interval_cases k
  · decide
  · simp [step, h1]
  · simp [Function.iterate_succ_apply', step, h1, h2]

private lemma iter_step_three_21 : step^[3] 21 = 0 := by
  have h1 : lp 21 = 11 := by decide
  have h2 : lp 10 = 9 := by decide
  have h3 : lp 1 = 1 := by decide
  simp [Function.iterate_succ_apply', step, h1, h2, h3]

private lemma iter_step_m_ne_zero {n k : ℕ} (hn : 3 ≤ n) (hk : k < n) :
    step^[k] (m n) ≠ 0 := by
  by_cases hkn : k ≤ n - 3
  · have hpos : 0 < step^[k] (m n) := by
      clear hk
      induction k generalizing n with
      | zero => simpa using m_pos hn
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        have hn4 : 4 ≤ n := by omega
        rw [step_m_succ hn4]
        exact ih (by omega) (by omega)
    exact hpos.ne'
  · have hk' : n - 3 ≤ k := by omega
    obtain ⟨j, rfl⟩ : ∃ j, k = (n - 3) + j := ⟨k - (n - 3), by omega⟩
    rw [add_comm, Function.iterate_add_apply, iter_step_m_three hn]
    exact iter_step_pos_21 j (by omega)

end OMA.S_oeis_a109326

private theorem full : OMA.R_oeis_a109326_R1.H1 := by
  intro n hn
  refine ⟨OMA.S_oeis_a109326.m_pos hn, ?_⟩
  unfold OMA.S_oeis_a109326.numPal
  change sInf {k : ℕ | OMA.S_oeis_a109326.step^[k] (OMA.S_oeis_a109326.m n) = 0} = n
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · have hiter : OMA.S_oeis_a109326.step^[3 + (n - 3)] (OMA.S_oeis_a109326.m n) = 0 := by
      rw [Function.iterate_add_apply, OMA.S_oeis_a109326.iter_step_m_three hn,
        OMA.S_oeis_a109326.iter_step_three_21]
    rwa [show 3 + (n - 3) = n by omega] at hiter
  · intro k hk
    by_contra hlt
    rw [not_le] at hlt
    exact OMA.S_oeis_a109326.iter_step_m_ne_zero hn hlt hk

theorem OMA.solution : OMA.R_oeis_a109326_R1_H1_R1.H2 := by
  intro n hn
  exact (full n hn).2
