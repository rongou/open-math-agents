import OMAReductions.R_oeis_a246781_R1

/-!
Finite Firoozbakht inequalities through index 3000.
Reduction by @goldjoshua81-dev, open-math-agents, Apache-2.0.
Each block checks its ending prime count and certifies the gaps from its primes.
-/

namespace FiroozFinite3000

open OMA.S_oeis_a246781

private def counts : List ℕ :=
  [0, 31, 54, 76, 97, 115, 135, 154, 172, 190,
   207, 222, 242, 261, 278, 293, 309, 326, 342, 360,
   375, 390, 409, 424, 439, 452, 468, 482, 502, 518,
   532, 549, 564, 578, 594, 607, 623, 639, 651, 667,
   685, 697, 708, 727, 739, 757, 775, 785, 801, 816,
   834, 843, 857, 873, 889, 905, 916, 929, 941, 958,
   973, 987, 1002, 1013, 1028, 1044, 1057, 1068,
   1084, 1100, 1113, 1127, 1142, 1157, 1173, 1184,
   1199, 1215, 1229, 1242, 1254, 1271, 1283, 1295,
   1310, 1322, 1336, 1349, 1362, 1374, 1389, 1399,
   1409, 1426, 1440, 1455, 1469, 1482, 1498, 1514,
   1526, 1540, 1555, 1569, 1580, 1592, 1605, 1619,
   1633, 1648, 1659, 1671, 1681, 1696, 1709, 1722,
   1739, 1753, 1764, 1777, 1794, 1808, 1820, 1836,
   1848, 1862, 1877, 1889, 1900, 1912, 1924, 1938,
   1948, 1962, 1975, 1986, 2002, 2016, 2029, 2042,
   2053, 2068, 2082, 2097, 2110, 2125, 2133, 2146,
   2154, 2165, 2176, 2190, 2205, 2222, 2231, 2243,
   2257, 2271, 2286, 2298, 2312, 2323, 2334, 2346,
   2360, 2373, 2388, 2397, 2413, 2429, 2441, 2455,
   2466, 2482, 2493, 2507, 2517, 2531, 2546, 2557,
   2571, 2585, 2597, 2608, 2618, 2635, 2647, 2663,
   2676, 2692, 2701, 2714, 2725, 2735, 2745, 2757,
   2769, 2781, 2795, 2810, 2818, 2832, 2845, 2858,
   2870, 2883, 2896, 2909, 2918, 2936, 2948, 2961,
   2975, 2984, 2993, 3005]

private def ct (b : ℕ) : ℕ :=
  counts.getD b 0

private abbrev Cert (n p q : ℕ) : Prop :=
  3 * n * (q - p) < 2 * p.log2 * p ∨
    q ^ n < p ^ (n + 1)

-- Above 167, every composite in the scan has a prime factor dividing 167!.
private def primeTest (x : ℕ) : Bool :=
  if 167 < x ∧ x < 28224 then decide (x.Coprime (Nat.factorial 167)) else decide x.Prime

private theorem primeTest_spec (x : ℕ) : primeTest x = true ↔ x.Prime := by
  unfold primeTest
  split
  · rename_i h
    rw [decide_eq_true_eq, Nat.coprime_factorial_iff (by omega)]
    constructor
    · intro hfac
      by_contra hcomp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hcomp
      have hbound := Nat.pow_le_pow_left (by omega : 168 ≤ x.minFac) 2
      omega
    · intro hp
      simpa only [hp.minFac_eq] using h.1
  · simp

private def search : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if primeTest x then x else search k (x + 1)

private def gapTest (n p q : ℕ) : Bool :=
  primeTest q && decide (p < q) &&
    (decide (3 * n * (q - p) < 2 * p.log2 * p) ||
      (decide (n ≤ 4) && decide (q ^ n < p ^ (n + 1))))

private theorem gapTest_spec {n p q : ℕ} (h : gapTest n p q = true) :
    q.Prime ∧ p < q ∧ Cert n p q := by
  simp only [gapTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, primeTest_spec] at h
  exact ⟨h.1.1, h.1.2, h.2.imp_right And.right⟩

-- The input count is the number of primes strictly below the current candidate.
private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, n, last => decide (n = last)
  | k + 1, x, n, last =>
    if primeTest x then
      gapTest (n + 1) x (search 128 (x + 1)) && scan k (x + 1) (n + 1) last
    else scan k (x + 1) n last

private def Covered (x n : ℕ) : Prop :=
  Nat.count Nat.Prime x = n ∧ ∀ p < x, p.Prime →
    ∃ q, q.Prime ∧ p < q ∧ Cert (Nat.count Nat.Prime p + 1) p q

private theorem scan_sound (k x n last : ℕ) (h : scan k x n last = true)
    (prev : Covered x n) : Covered (x + k) last := by
  induction k generalizing x n with
  | zero =>
    simp only [scan, decide_eq_true_eq] at h
    simpa [← h] using prev
  | succ k ih =>
    rw [scan] at h
    split at h
    · rename_i hx
      obtain ⟨hg, ht⟩ := Bool.and_eq_true_iff.mp h
      have hp := (primeTest_spec x).mp hx
      have step : Covered (x + 1) (n + 1) := by
        refine ⟨?_, ?_⟩
        · rw [Nat.count_succ, if_pos hp, prev.1]
        · intro p hpx hprime
          rcases Nat.lt_or_eq_of_le (by omega : p ≤ x) with hlt | rfl
          · exact prev.2 p hlt hprime
          · rw [prev.1]
            exact ⟨_, gapTest_spec hg⟩
      simpa only [Nat.add_right_comm, Nat.add_succ, Nat.succ_add] using ih _ _ ht step
    · rename_i hx
      have hp : ¬ x.Prime := fun hp => hx ((primeTest_spec x).mpr hp)
      have step : Covered (x + 1) n := by
        refine ⟨?_, ?_⟩
        · rw [Nat.count_succ, if_neg hp, Nat.add_zero, prev.1]
        · intro p hpx hprime
          have hne : p ≠ x := fun he => hp (he ▸ hprime)
          exact prev.2 p (by omega) hprime
      simpa only [Nat.add_right_comm, Nat.add_succ, Nat.succ_add] using ih _ _ h step

private def blocks : ℕ → Bool
  | 0 => true
  | b + 1 => blocks b && scan 128 (128 * b) (ct b) (ct (b + 1))

private theorem blocks_sound (b : ℕ) (h : blocks b = true) : Covered (128 * b) (ct b) := by
  induction b with
  | zero => exact ⟨rfl, by simp⟩
  | succ b ih =>
    obtain ⟨hb, hs⟩ := Bool.and_eq_true_iff.mp h
    rw [Nat.mul_succ]
    exact scan_sound _ _ _ _ hs (ih hb)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem verified : blocks 215 = true := by decide +kernel

private theorem cert_sound
    (n p q : ℕ)
    (hn : 0 < n)
    (hp : 0 < p)
    (hpq : p < q)
    (hc : Cert n p q) :
    (q : ℝ) < (p : ℝ) ^ (1 + 1 / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by
    exact_mod_cast (lt_trans hp hpq)
  apply (Real.log_lt_log_iff hqR
    (Real.rpow_pos_of_pos hpR _)).mp
  rw [Real.log_rpow hpR]
  have finish :
      (n : ℝ) *
          (Real.log (q : ℝ) - Real.log (p : ℝ)) <
        Real.log (p : ℝ) →
      Real.log (q : ℝ) <
        (1 + 1 / (n : ℝ)) * Real.log (p : ℝ) := by
    intro h
    have h' :
        Real.log (q : ℝ) - Real.log (p : ℝ) <
          Real.log (p : ℝ) / (n : ℝ) := by
      apply (lt_div_iff₀ hnR).2
      simpa only [mul_comm] using h
    calc
      Real.log (q : ℝ) <
          Real.log (p : ℝ) +
            Real.log (p : ℝ) / (n : ℝ) := by
              linarith
      _ = (1 + 1 / (n : ℝ)) *
          Real.log (p : ℝ) := by ring
  apply finish
  rcases hc with hgap | hpow
  · have hp2 : (2 : ℝ) ^ p.log2 ≤ (p : ℝ) := by
      exact_mod_cast
        (Nat.log2_self_le (Nat.ne_of_gt hp))
    have hlogp :=
      Real.log_le_log
        (show (0 : ℝ) < (2 : ℝ) ^ p.log2 by positivity)
        hp2
    rw [Real.log_pow] at hlogp
    have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
      have h :=
        Real.le_log_one_add_of_nonneg
          (x := (1 : ℝ)) (by norm_num)
      norm_num at h
      exact h
    have hk : (0 : ℝ) ≤ (p.log2 : ℝ) := by
      positivity
    have hlow :
        (p.log2 : ℝ) * (2 / 3) ≤ Real.log (p : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog2 hk).trans hlogp
    have hgapR :
        (3 : ℝ) * (n : ℝ) * ((q - p : ℕ) : ℝ) <
          2 * (p.log2 : ℝ) * (p : ℝ) := by
      exact_mod_cast hgap
    rw [Nat.cast_sub hpq.le] at hgapR
    have hd :
        (n : ℝ) * ((q : ℝ) - (p : ℝ)) / (p : ℝ) <
          (p.log2 : ℝ) * (2 / 3) := by
      apply (div_lt_iff₀ hpR).2
      linarith only [hgapR]
    have heq :
        (n : ℝ) * ((q : ℝ) / (p : ℝ) - 1) =
          (n : ℝ) * ((q : ℝ) - (p : ℝ)) / (p : ℝ) := by
      field_simp [hpR.ne']
    rw [← heq] at hd
    have hlog :=
      Real.log_le_sub_one_of_pos (div_pos hqR hpR)
    rw [Real.log_div hqR.ne' hpR.ne'] at hlog
    exact
      (mul_le_mul_of_nonneg_left hlog hnR.le).trans_lt
        (hd.trans_le hlow)
  · have hpowR :
        (q : ℝ) ^ n < (p : ℝ) ^ (n + 1) := by
      exact_mod_cast hpow
    have hlog :=
      Real.log_lt_log
        (show (0 : ℝ) < (q : ℝ) ^ n by positivity)
        hpowR
    rw [Real.log_pow, Real.log_pow,
      Nat.cast_add, Nat.cast_one] at hlog
    linarith only [hlog]

private theorem finiteBound
    (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 3000) :
    ∃ q : ℕ, q.Prime ∧ pr n < q ∧
      (q : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ)) := by
  have hpr : pr n = Nat.nth Nat.Prime (n - 1) := rfl
  have hp : (pr n).Prime := by
    rw [hpr]
    exact Nat.prime_nth_prime _
  have hc : Nat.count Nat.Prime (pr n) = n - 1 := by
    rw [hpr]
    exact Nat.primeCounting'_nth_eq _
  have h := blocks_sound 215 verified
  have ht : ct 215 = 3005 := by decide
  have hcount : n - 1 < Nat.count Nat.Prime (128 * 215) := by
    rw [h.1, ht]
    omega
  have hbound : pr n < 128 * 215 := hpr ▸ Nat.nth_lt_of_lt_count hcount
  obtain ⟨q, hq, hpq, hcert⟩ := h.2 _ hbound hp
  rw [hc, show n - 1 + 1 = n by omega] at hcert
  exact ⟨q, hq, hpq, cert_sound n _ q hn hp.pos hpq hcert⟩

end FiroozFinite3000

theorem OMA.solution : OMA.R_oeis_a246781_R1.H1 :=
  FiroozFinite3000.finiteBound
