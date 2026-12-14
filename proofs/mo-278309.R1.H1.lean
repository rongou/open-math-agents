import OMAReductions.R_mo_278309_R1

/-!
# Proof of H1 for MathOverflow 278309 (super-linear box regime)

Credit: @bigdegenenergy

We prove `OMA.R_mo_278309_R1.H1`: for every `ε > 1` and all sufficiently large `n`, there exist
`a, b ∈ [n, n + n^ε]` with `a² + b²` prime.

Proof outline:
1. Establish Mertens' estimate `M(N) = ∑_{d ≤ N} Λ(d)/d = log N + O(1)` via the divisor identity
   `log(N!) = ∑_{d ≤ N} Λ(d) ⌊N/d⌋`, Stirling's lower bound, and `Chebyshev.psi_le_const_mul_self`.
2. Establish the twisted estimate `M_χ(N) = ∑_{d ≤ N} Λ(d) χ₄(d)/d = O(1)` by applying the same
   divisor identity to `∑_{n ≤ N} χ₄(n) (log n)/n` and using elementary alternating-series bounds
   for `∑_{q ≤ m} χ₄(q)/q` and `∑_{n ≤ N} χ₄(n) (log n)/n`.
3. Bound the non-prime power contribution `∑_{d ≤ N, ¬d.Prime} Λ(d)/d = O(1)` via Abel summation
   and `Chebyshev.psi_sub_theta_le_mul_sqrt`.
4. Combine (1)–(3) to obtain `∑_{p ≤ N, p ≡ 1 (mod 4)} (log p)/p = (1/2) log N + O(1)`, and
   difference at `X` and `⌊X/K⌋` for a large constant `K` to deduce `π(X; 4, 1) ≥ X / (K log X)`
   for all `X ≥ 2K`.
5. For `M = ⌊n^ε⌋₊`, represent each prime `p ≤ M²` with `p ≡ 1 (mod 4)` as `a² + b²` via
   `Nat.Prime.sq_add_sq`. At most `2 n (M + 1)` pairs in `[0, M]²` have `a < n` or `b < n`,
   whereas `π(M²; 4, 1) ≥ M² / (2 K log M) > 2 n (M + 1)` for large `n` when `ε > 1`.
-/

namespace Mo278309R1H1

open Finset BigOperators ArithmeticFunction

/-- The non-principal Dirichlet character modulo `4`. -/
private def chi4 (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have h : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  rw [h]
  have ha : a % 4 < 4 := Nat.mod_lt a (by omega)
  have hb : b % 4 < 4 := Nat.mod_lt b (by omega)
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

private lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private lemma chi4_two_mul_add_one (j : ℕ) : chi4 (2 * j + 1) = (-1 : ℝ) ^ j := by
  unfold chi4
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (2 * (k + k) + 1) % 4 = 1 := by omega
    rw [if_pos h1, ← two_mul, pow_mul]
    norm_num
  · have h1 : (2 * (2 * k + 1) + 1) % 4 = 3 := by omega
    simp [h1, pow_add, pow_mul]

private lemma chi4_two_mul_add_three (j : ℕ) : chi4 (2 * j + 3) = -((-1 : ℝ) ^ j) := by
  have h := chi4_two_mul_add_one (j + 1)
  have heq : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
  rw [heq] at h
  rw [h, pow_succ]
  ring

private lemma chi4_even {n : ℕ} (hn : n % 2 = 0) : chi4 n = 0 := by
  unfold chi4
  have h1 : n % 4 ≠ 1 := by omega
  have h3 : n % 4 ≠ 3 := by omega
  simp [h1, h3]

/-- Double-sum reindexing `∑_{1 ≤ n ≤ N} ∑_{d ∣ n} f d (n / d) = ∑_{1 ≤ d ≤ N} ∑_{1 ≤ q ≤ N/d} f d q`. -/
private lemma sum_Icc_divisors (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d (n / d) =
    ∑ d ∈ Icc 1 N, ∑ q ∈ Icc 1 (N / d), f d q := by
  rw [Finset.sum_sigma' (Icc 1 N) (fun n => n.divisors) (fun n d => f d (n / d)),
      Finset.sum_sigma' (Icc 1 N) (fun d => Icc 1 (N / d)) f]
  refine Finset.sum_nbij'
    (fun x : Σ _ : ℕ, ℕ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ))
    (fun y : Σ _ : ℕ, ℕ => (⟨y.1 * y.2, y.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨hn1, hnN⟩, ⟨hdn, hn0⟩⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) hdn
    refine ⟨⟨hd_pos, le_trans hd_le_n hnN⟩, ⟨?_, Nat.div_le_div_right hnN⟩⟩
    exact Nat.div_pos hd_le_n hd_pos
  · rintro ⟨d, q⟩ hy
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hy ⊢
    rcases hy with ⟨⟨hd1, _⟩, ⟨hq1, hqN⟩⟩
    have hdq_pos : 1 ≤ d * q := Nat.mul_pos hd1 hq1
    have hdq_le : d * q ≤ N := le_trans (Nat.mul_le_mul_left d hqN) (Nat.mul_div_le N d)
    exact ⟨⟨hdq_pos, hdq_le⟩, ⟨dvd_mul_right d q, by omega⟩⟩
  · rintro ⟨n, d⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hx
    ext <;> dsimp
    · exact Nat.mul_div_cancel' hx.2.1
    · rfl
  · rintro ⟨d, q⟩ hy
    simp only [mem_sigma, mem_Icc] at hy
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q (Nat.lt_of_succ_le hy.1.1)))
  · rintro ⟨n, d⟩ _
    rfl

/-- `∑_{n=1}^N log n = log (N!)`. -/
private lemma sum_Icc_log_eq_log_factorial (N : ℕ) :
    ∑ n ∈ Icc 1 N, Real.log (n : ℝ) = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : N + 1 ∉ Icc 1 N := by simp
    rw [hIcc, sum_insert hnot, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]

/-- `Chebyshev.psi N = ∑_{d=1}^N Λ d`. -/
private lemma psi_nat_eq_sum_Icc (N : ℕ) :
    Chebyshev.psi (N : ℝ) = ∑ d ∈ Icc 1 N, Λ d := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hIcc : Icc 0 N = insert 0 (Icc 1 N) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc, sum_insert (by simp)]
  simp

/-- Mertens' sum `M(N) = ∑_{d=1}^N Λ(d)/d`. -/
private noncomputable def mertensSum (N : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 N, Λ d / (d : ℝ)

private lemma mertensSum_bounds {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) - 1 ≤ mertensSum N ∧ mertensSum N ≤ Real.log (N : ℝ) + (Real.log 4 + 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hid : Real.log (N.factorial : ℝ) = ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * Λ d := by
    rw [← sum_Icc_log_eq_log_factorial]
    calc
      ∑ n ∈ Icc 1 N, Real.log (n : ℝ)
          = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, Λ d := by
              refine sum_congr rfl fun n _ => ?_
              exact (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
      _ = ∑ d ∈ Icc 1 N, ∑ _q ∈ Icc 1 (N / d), Λ d := sum_Icc_divisors N (fun d _ => Λ d)
      _ = ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * Λ d := by
              refine sum_congr rfl fun d _ => ?_
              simp [Nat.card_Icc]
  have h_upper_id : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * mertensSum N := by
    rw [hid, mertensSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      simp only [mem_Icc] at hd
      exact_mod_cast (by omega : 0 < d)
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
    calc
      ((N / d : ℕ) : ℝ) * Λ d ≤ ((N : ℝ) / (d : ℝ)) * Λ d :=
        mul_le_mul_of_nonneg_right hdiv ArithmeticFunction.vonMangoldt_nonneg
      _ = (N : ℝ) * (Λ d / (d : ℝ)) := by ring
  have h_lower_id : (N : ℝ) * mertensSum N - Chebyshev.psi (N : ℝ) ≤ Real.log (N.factorial : ℝ) := by
    rw [hid, mertensSum, psi_nat_eq_sum_Icc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    simp only [mem_Icc] at hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hlt : N < d * (N / d + 1) := Nat.lt_mul_div_succ N (by omega)
    have hltR : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
      have : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).2 (by linarith)
      linarith
    calc
      (N : ℝ) * (Λ d / (d : ℝ)) - Λ d = ((N : ℝ) / (d : ℝ) - 1) * Λ d := by ring
      _ ≤ ((N / d : ℕ) : ℝ) * Λ d :=
        mul_le_mul_of_nonneg_right hdiv ArithmeticFunction.vonMangoldt_nonneg
  have h_logfac_lo : (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ Real.log (N.factorial : ℝ) := by
    have hst := Stirling.le_log_factorial_stirling (n := N) (by omega)
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi
    linarith
  have h_logfac_hi : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    rw [← sum_Icc_log_eq_log_factorial]
    calc
      ∑ n ∈ Icc 1 N, Real.log (n : ℝ) ≤ ∑ _n ∈ Icc 1 N, Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        simp only [mem_Icc] at hn
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn.2)
      _ = (N : ℝ) * Real.log (N : ℝ) := by simp [Nat.card_Icc]
  have hpsi : Chebyshev.psi (N : ℝ) ≤ (Real.log 4 + 4) * (N : ℝ) :=
    Chebyshev.psi_le_const_mul_self (by positivity)
  constructor
  · have : (N : ℝ) * (Real.log (N : ℝ) - 1) ≤ (N : ℝ) * mertensSum N := by linarith
    exact le_of_mul_le_mul_left this hN_pos
  · have : (N : ℝ) * mertensSum N ≤ (N : ℝ) * (Real.log (N : ℝ) + (Real.log 4 + 4)) := by linarith
    exact le_of_mul_le_mul_left this hN_pos

/-- General alternating partial sum `∑_{j=0}^{m-1} (-1)^j c j`. -/
private def altSum (c : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, (-1 : ℝ) ^ j * c j

private lemma altSum_even_mono {c : ℕ → ℝ} (hc : Antitone c) :
    Monotone (fun k => altSum c (2 * k)) := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold altSum
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h1, sum_range_succ, sum_range_succ]
  have h2 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have h3 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, h2]; norm_num
  rw [h2, h3]
  have hle : c (2 * k + 1) ≤ c (2 * k) := hc (by omega)
  linarith

private lemma altSum_odd_anti {c : ℕ → ℝ} (hc : Antitone c) :
    Antitone (fun k => altSum c (2 * k + 1)) := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold altSum
  have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
  rw [h1, sum_range_succ, sum_range_succ]
  have h2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h3 : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
    have : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [this, pow_mul]; norm_num
  rw [h2, h3]
  have hle : c (2 * k + 2) ≤ c (2 * k + 1) := hc (by omega)
  linarith

private lemma altSum_even_le_odd {c : ℕ → ℝ} (hc : Antitone c) (hnn : ∀ k, 0 ≤ c k) (j k : ℕ) :
    altSum c (2 * j) ≤ altSum c (2 * k + 1) := by
  let m := max j k
  have h1 : altSum c (2 * j) ≤ altSum c (2 * m) := altSum_even_mono hc (le_max_left j k)
  have h2 : altSum c (2 * m) ≤ altSum c (2 * m + 1) := by
    unfold altSum
    rw [sum_range_succ]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hpow]
    linarith [hnn (2 * m)]
  have h3 : altSum c (2 * m + 1) ≤ altSum c (2 * k + 1) := altSum_odd_anti hc (le_max_right j k)
  linarith

private lemma altSum_bounds {c : ℕ → ℝ} (hc : Antitone c) (hnn : ∀ k, 0 ≤ c k) (m : ℕ) :
    0 ≤ altSum c m ∧ altSum c m ≤ c 0 := by
  have h0 : altSum c 0 = 0 := by simp [altSum]
  have h1 : altSum c 1 = c 0 := by simp [altSum]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have heq : k + k = 2 * k := by omega
    rw [heq]
    constructor
    · rw [← h0]; exact altSum_even_mono hc (Nat.zero_le k)
    · rw [← h1]; exact altSum_even_le_odd hc hnn k 0
  · constructor
    · rw [← h0]; exact altSum_even_le_odd hc hnn 0 k
    · rw [← h1]; exact altSum_odd_anti hc (Nat.zero_le k)

private lemma altSum_dist_iSup_le {c : ℕ → ℝ} (hc : Antitone c) (hnn : ∀ k, 0 ≤ c k) (m : ℕ) :
    |altSum c m - ⨆ k, altSum c (2 * k)| ≤ c m := by
  set L := ⨆ k, altSum c (2 * k)
  have hbdd : BddAbove (Set.range (fun k => altSum c (2 * k))) := by
    refine ⟨c 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (altSum_bounds hc hnn (2 * k)).2
  have h_even_le : ∀ k, altSum c (2 * k) ≤ L := fun k => le_ciSup hbdd k
  have h_le_odd : ∀ k, L ≤ altSum c (2 * k + 1) := fun k =>
    ciSup_le fun j => altSum_even_le_odd hc hnn j k
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have heq : k + k = 2 * k := by omega
    rw [heq]
    have hdiff : altSum c (2 * k + 1) - altSum c (2 * k) = c (2 * k) := by
      unfold altSum
      rw [sum_range_succ]
      have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [hpow]; ring
    rw [abs_le]
    constructor <;> linarith [h_even_le k, h_le_odd k]
  · have hdiff : altSum c (2 * k + 1) - altSum c (2 * (k + 1)) = c (2 * k + 1) := by
      unfold altSum
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, sum_range_succ _ (2 * k + 1)]
      have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hpow]; ring
    rw [abs_le]
    constructor <;> linarith [h_even_le (k + 1), h_le_odd k]

/-- Partial sum `L_4(m) = ∑_{q=1}^m χ₄(q) / q`. -/
private noncomputable def leibnizSum (m : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 m, chi4 q / (q : ℝ)

private noncomputable def invOdd (k : ℕ) : ℝ := 1 / (2 * k + 1 : ℝ)

private lemma invOdd_anti : Antitone invOdd := by
  intro a b hab
  unfold invOdd
  gcongr

private lemma invOdd_nonneg (k : ℕ) : 0 ≤ invOdd k := by
  unfold invOdd; positivity

private lemma leibnizSum_eq_altSum (m : ℕ) :
    leibnizSum m = altSum invOdd ((m + 1) / 2) := by
  induction m with
  | zero => simp [leibnizSum, altSum]
  | succ m ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    unfold leibnizSum at ih ⊢
    rw [hIcc, sum_insert (by simp), ih]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k + 1) / 2 = k := by omega
      have h2 : (k + k + 1 + 1) / 2 = k + 1 := by omega
      have h3 : k + k + 1 = 2 * k + 1 := by omega
      rw [h1, h2, h3, chi4_two_mul_add_one]
      unfold altSum
      rw [sum_range_succ]
      unfold invOdd
      push_cast
      ring
    · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2, chi4_even (by omega)]
      simp

private noncomputable def L4 : ℝ := ⨆ k, altSum invOdd (2 * k)

private lemma L4_ge_two_thirds : (2 : ℝ) / 3 ≤ L4 := by
  have hbdd : BddAbove (Set.range (fun k => altSum invOdd (2 * k))) := by
    refine ⟨invOdd 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (altSum_bounds invOdd_anti invOdd_nonneg (2 * k)).2
  have h1 : altSum invOdd (2 * 1) ≤ L4 := le_ciSup hbdd 1
  have h2 : altSum invOdd (2 * 1) = 2 / 3 := by
    simp [altSum, invOdd, sum_range_succ]
    norm_num
  linarith

private lemma abs_leibnizSum_sub_L4 {m : ℕ} (hm : 1 ≤ m) :
    |leibnizSum m - L4| ≤ 1 / (m : ℝ) := by
  rw [leibnizSum_eq_altSum]
  have h1 := altSum_dist_iSup_le invOdd_anti invOdd_nonneg ((m + 1) / 2)
  refine le_trans h1 ?_
  unfold invOdd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hle : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) + 1 := by
    have : m ≤ 2 * ((m + 1) / 2) + 1 := by omega
    exact_mod_cast this
  exact one_div_le_one_div_of_le hm_pos hle

/-- Antitone sequence `k ↦ log(2k+3)/(2k+3)`. -/
private noncomputable def logDivOdd (k : ℕ) : ℝ :=
  Real.log (2 * k + 3 : ℝ) / (2 * k + 3 : ℝ)

private lemma logDivOdd_nonneg (k : ℕ) : 0 ≤ logDivOdd k := by
  unfold logDivOdd
  have h1 : (1 : ℝ) ≤ (2 * k + 3 : ℝ) := by linarith
  exact div_nonneg (Real.log_nonneg h1) (by positivity)

private lemma logDivOdd_anti : Antitone logDivOdd := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold logDivOdd
  set x : ℝ := 2 * (k : ℝ) + 3
  have hx3 : 3 ≤ x := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hx_pos : 0 < x := by linarith
  have hx2_pos : 0 < x + 2 := by linarith
  have heq : 2 * ((k + 1 : ℕ) : ℝ) + 3 = x + 2 := by push_cast; ring
  rw [heq]
  have hlogx : 1 < Real.log x := by
    have hlt : Real.exp 1 < x := lt_of_lt_of_le Real.exp_one_lt_three hx3
    have := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at this
  have hstep : x * Real.log (x + 2) - x * Real.log x ≤ 2 := by
    have hdiv : Real.log (x + 2) - Real.log x = Real.log ((x + 2) / x) :=
      (Real.log_div hx2_pos.ne' hx_pos.ne').symm
    have hle : Real.log ((x + 2) / x) ≤ (x + 2) / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hx2_pos hx_pos)
    calc
      x * Real.log (x + 2) - x * Real.log x = x * Real.log ((x + 2) / x) := by rw [← hdiv]; ring
      _ ≤ x * ((x + 2) / x - 1) := mul_le_mul_of_nonneg_left hle hx_pos.le
      _ = 2 := by field_simp; ring
  have hcross : x * Real.log (x + 2) ≤ (x + 2) * Real.log x := by linarith
  rw [div_le_div_iff₀ hx2_pos hx_pos]
  linarith

/-- Twisted logarithmic sum `T(N) = ∑_{n=1}^N χ₄(n) (log n) / n`. -/
private noncomputable def twistedLogSum (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, chi4 n * Real.log (n : ℝ) / (n : ℝ)

private lemma twistedLogSum_eq_neg_altSum (N : ℕ) :
    twistedLogSum N = -altSum logDivOdd ((N - 1) / 2) := by
  induction N with
  | zero => simp [twistedLogSum, altSum]
  | succ N ih =>
    have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    unfold twistedLogSum at ih ⊢
    rw [hIcc, sum_insert (by simp), ih]
    cases N with
    | zero => simp [altSum]
    | succ m =>
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : (k + k + 1 - 1) / 2 = k := by omega
        have h2 : (k + k + 1 + 1 - 1) / 2 = k := by omega
        rw [h1, h2, chi4_even (by omega)]
        simp
      · have h1 : (2 * k + 1 + 1 - 1) / 2 = k := by omega
        have h2 : (2 * k + 1 + 1 + 1 - 1) / 2 = k + 1 := by omega
        have h3 : 2 * k + 1 + 1 + 1 = 2 * k + 3 := by omega
        rw [h1, h2, h3, chi4_two_mul_add_three]
        unfold altSum
        rw [sum_range_succ]
        unfold logDivOdd
        push_cast
        ring

private lemma abs_twistedLogSum_le_one (N : ℕ) : |twistedLogSum N| ≤ 1 := by
  rw [twistedLogSum_eq_neg_altSum, abs_neg]
  have hb := altSum_bounds logDivOdd_anti logDivOdd_nonneg ((N - 1) / 2)
  have h0 : logDivOdd 0 ≤ 1 := by
    unfold logDivOdd
    have hlog3 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have : (2 * (0 : ℕ) + 3 : ℝ) = 3 := by norm_num
    rw [this]
    linarith
  rw [abs_of_nonneg hb.1]
  linarith

/-- Twisted Mertens sum `M_χ(N) = ∑_{d=1}^N Λ(d) χ₄(d) / d`. -/
private noncomputable def twistedMertensSum (N : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 N, Λ d * chi4 d / (d : ℝ)

private lemma abs_twistedMertensSum_le {N : ℕ} (hN : 1 ≤ N) :
    |twistedMertensSum N| ≤ (3 / 2 : ℝ) * (1 + 2 * (Real.log 4 + 4)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hid : twistedLogSum N =
      ∑ d ∈ Icc 1 N, (Λ d * chi4 d / (d : ℝ)) * leibnizSum (N / d) := by
    unfold twistedLogSum leibnizSum
    calc
      ∑ n ∈ Icc 1 N, chi4 n * Real.log (n : ℝ) / (n : ℝ)
          = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (Λ d * chi4 d / (d : ℝ)) * (chi4 (n / d) / ((n / d : ℕ) : ℝ)) := by
              refine sum_congr rfl fun n hn => ?_
              simp only [mem_Icc] at hn
              have hlog : Real.log (n : ℝ) = ∑ d ∈ n.divisors, Λ d :=
                (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
              rw [hlog, Finset.mul_sum, Finset.sum_div]
              refine sum_congr rfl fun d hd => ?_
              rw [Nat.mem_divisors] at hd
              have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1
              have hmulR : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
              have hchi : chi4 n = chi4 d * chi4 (n / d) := by
                conv_lhs => rw [← hmul]
                exact chi4_mul d (n / d)
              rw [hchi, ← hmulR]
              ring
      _ = ∑ d ∈ Icc 1 N, ∑ q ∈ Icc 1 (N / d), (Λ d * chi4 d / (d : ℝ)) * (chi4 q / (q : ℝ)) :=
            sum_Icc_divisors N (fun d q => (Λ d * chi4 d / (d : ℝ)) * (chi4 q / (q : ℝ)))
      _ = ∑ d ∈ Icc 1 N, (Λ d * chi4 d / (d : ℝ)) * ∑ q ∈ Icc 1 (N / d), chi4 q / (q : ℝ) := by
            refine sum_congr rfl fun d _ => ?_
            rw [← Finset.mul_sum]
  have hdecomp : L4 * twistedMertensSum N =
      twistedLogSum N - ∑ d ∈ Icc 1 N, (Λ d * chi4 d / (d : ℝ)) * (leibnizSum (N / d) - L4) := by
    rw [hid, twistedMertensSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    ring
  have herr :
      |∑ d ∈ Icc 1 N, (Λ d * chi4 d / (d : ℝ)) * (leibnizSum (N / d) - L4)| ≤
        2 * (Real.log 4 + 4) := by
    calc
      |∑ d ∈ Icc 1 N, (Λ d * chi4 d / (d : ℝ)) * (leibnizSum (N / d) - L4)|
          ≤ ∑ d ∈ Icc 1 N, |(Λ d * chi4 d / (d : ℝ)) * (leibnizSum (N / d) - L4)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 N, (2 / (N : ℝ)) * Λ d := by
            refine Finset.sum_le_sum fun d hd => ?_
            simp only [mem_Icc] at hd
            have hd_pos_nat : 0 < d := by omega
            have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
            have hm_ge : 1 ≤ N / d := Nat.div_pos hd.2 hd_pos_nat
            have hL := abs_leibnizSum_sub_L4 hm_ge
            have hdiv : 1 / ((N / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (N : ℝ) := by
              have hlt : N < d * (N / d + 1) := Nat.lt_mul_div_succ N hd_pos_nat
              have hle2 : N ≤ d * (2 * (N / d)) :=
                le_trans (le_of_lt hlt) (Nat.mul_le_mul_left d (by omega))
              have hle2R : (N : ℝ) ≤ (d : ℝ) * (2 * ((N / d : ℕ) : ℝ)) := by exact_mod_cast hle2
              have hm_pos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by positivity
              rw [div_le_div_iff₀ hm_pos hN_pos]
              linarith
            have h1 : |Λ d * chi4 d / (d : ℝ)| ≤ Λ d / (d : ℝ) := by
              rw [abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
                abs_of_pos hd_pos]
              have hchi := abs_chi4_le_one d
              have : Λ d * |chi4 d| ≤ Λ d * 1 :=
                mul_le_mul_of_nonneg_left hchi ArithmeticFunction.vonMangoldt_nonneg
              rw [mul_one] at this
              exact div_le_div_of_nonneg_right this hd_pos.le
            rw [abs_mul]
            calc
              |Λ d * chi4 d / (d : ℝ)| * |leibnizSum (N / d) - L4|
                  ≤ (Λ d / (d : ℝ)) * (2 * (d : ℝ) / (N : ℝ)) :=
                    mul_le_mul h1 (le_trans hL hdiv) (abs_nonneg _) (by positivity)
              _ = (2 / (N : ℝ)) * Λ d := by field_simp
      _ = (2 / (N : ℝ)) * Chebyshev.psi (N : ℝ) := by
            rw [← Finset.mul_sum, psi_nat_eq_sum_Icc]
      _ ≤ (2 / (N : ℝ)) * ((Real.log 4 + 4) * (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (by positivity))
              (by positivity)
      _ = 2 * (Real.log 4 + 4) := by field_simp
  have hprod : |L4 * twistedMertensSum N| ≤ 1 + 2 * (Real.log 4 + 4) := by
    rw [hdecomp]
    calc
      |twistedLogSum N - ∑ d ∈ Icc 1 N, (Λ d * chi4 d / (d : ℝ)) * (leibnizSum (N / d) - L4)|
          ≤ |twistedLogSum N| + |∑ d ∈ Icc 1 N, (Λ d * chi4 d / (d : ℝ)) * (leibnizSum (N / d) - L4)| :=
            abs_sub _ _
      _ ≤ 1 + 2 * (Real.log 4 + 4) := add_le_add (abs_twistedLogSum_le_one N) herr
  have hL4_pos : 0 < L4 := by linarith [L4_ge_two_thirds]
  rw [abs_mul, abs_of_pos hL4_pos] at hprod
  have h23 : (2 / 3 : ℝ) * |twistedMertensSum N| ≤ L4 * |twistedMertensSum N| :=
    mul_le_mul_of_nonneg_right L4_ge_two_thirds (abs_nonneg _)
  linarith

/-- Abel summation identity on `Icc 1 N`. -/
private lemma abel_sum_div (a : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Icc 1 N, a d / (d : ℝ) =
      (∑ d ∈ Icc 1 N, a d) / (N : ℝ) +
      ∑ k ∈ Icc 1 (N - 1), (∑ d ∈ Icc 1 k, a d) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc1 : Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Icc 1 (m + 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hIcc2 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
    have hsub2 : m + 1 - 1 = m := by omega
    have hsum_k :
        ∑ k ∈ Icc 1 (m + 1), (∑ d ∈ Icc 1 k, a d) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
        (∑ d ∈ Icc 1 (m + 1), a d) * (1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 1 + 1 : ℕ) : ℝ)) +
        ∑ k ∈ Icc 1 m, (∑ d ∈ Icc 1 k, a d) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      conv_lhs => rw [hIcc2, sum_insert (by simp)]
    rw [hIcc1, sum_insert (by simp), sum_insert (by simp), ih (by omega), hsub1, hsub2, hsum_k]
    ring

/-- Telescoping bound `∑_{k=1}^{N-1} (2/√k - 2/√(k+1)) ≤ 2`. -/
private lemma sum_inv_sqrt_telescope (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 (N - 1), (2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) =
      2 - 2 / Real.sqrt (N : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
    have hsub2 : m + 1 - 1 = m := by omega
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsub1, hIcc, sum_insert (by simp)]
    have ih' := ih (by omega)
    rw [hsub2] at ih'
    rw [ih']
    ring

/-- Non-prime contribution `∑_{d ≤ N, ¬d.Prime} Λ(d) / d` is uniformly bounded. -/
private lemma nonprime_mertens_bdd :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤ C := by
  obtain ⟨C0, hC0⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set C1 := max C0 0
  have hC1_nn : 0 ≤ C1 := le_max_right _ _
  refine ⟨3 * C1, by linarith, fun N hN => ?_⟩
  let a : ℕ → ℝ := fun d => if d.Prime then 0 else Λ d
  have hA_eq : ∀ k : ℕ, ∑ d ∈ Icc 1 k, a d = Chebyshev.psi (k : ℝ) - Chebyshev.theta (k : ℝ) := by
    intro k
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    have hset : Ioc 0 k = Icc 1 k := by ext x; simp only [mem_Ioc, mem_Icc]; omega
    rw [hset, Finset.sum_filter]
    refine sum_congr rfl fun d _ => ?_
    simp [a]
  have hA_le : ∀ k : ℕ, ∑ d ∈ Icc 1 k, a d ≤ C1 * Real.sqrt (k : ℝ) := fun k => by
    rw [hA_eq k]
    exact le_trans (hC0 (k : ℝ))
      (mul_le_mul_of_nonneg_right (le_max_left C0 0) (Real.sqrt_nonneg _))
  have hlhs : ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) =
      ∑ d ∈ Icc 1 N, a d / (d : ℝ) := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases hp : d.Prime <;> simp [a, hp]
  rw [hlhs, abel_sum_div a N hN]
  have hterm1 : (∑ d ∈ Icc 1 N, a d) / (N : ℝ) ≤ C1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hsq : Real.sqrt (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hN_pos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg (N : ℝ)]
    calc
      (∑ d ∈ Icc 1 N, a d) / (N : ℝ) ≤ (C1 * Real.sqrt (N : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right (hA_le N) hN_pos.le
      _ ≤ (C1 * (N : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hC1_nn) hN_pos.le
      _ = C1 := by field_simp
  have hterm2 :
      ∑ k ∈ Icc 1 (N - 1), (∑ d ∈ Icc 1 k, a d) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
        2 * C1 := by
    calc
      ∑ k ∈ Icc 1 (N - 1), (∑ d ∈ Icc 1 k, a d) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
          ≤ ∑ k ∈ Icc 1 (N - 1),
              C1 * (2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [mem_Icc] at hk
            have hk_pos_nat : 0 < k := by omega
            have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
            have hsk1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
            have hdiff_nn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
              have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
              linarith [one_div_le_one_div_of_le hk_pos this]
            have hstep1 := mul_le_mul_of_nonneg_right (hA_le k) hdiff_nn
            have hsqrt_ineq :
                Real.sqrt (k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
                  2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
              have hsqk : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
                Real.mul_self_sqrt hk_pos.le
              have hsqk1 : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) =
                  ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hk1_pos.le
              have hdiff_sq :
                  Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) -
                  Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = 1 := by
                rw [hsqk1, hsqk]; push_cast; ring
              have hle_sum : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
              have hnum : 1 ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by nlinarith
              have hrew1 : Real.sqrt (k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
                  1 / (Real.sqrt (k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
                field_simp
                push_cast
                nlinarith [hsqk]
              have hrew2 : 2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) =
                  (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
                    (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ))) /
                  (Real.sqrt (k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
                field_simp
                nlinarith [hsqk1]
              rw [hrew1, hrew2]
              exact div_le_div_of_nonneg_right hnum (by positivity)
            calc
              (∑ d ∈ Icc 1 k, a d) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
                  ≤ (C1 * Real.sqrt (k : ℝ)) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := hstep1
              _ = C1 * (Real.sqrt (k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) := by ring
              _ ≤ C1 * (2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hsqrt_ineq hC1_nn
      _ = C1 * (2 - 2 / Real.sqrt (N : ℝ)) := by
            rw [← Finset.mul_sum, sum_inv_sqrt_telescope N hN]
      _ ≤ 2 * C1 := by
            have : 0 ≤ 2 / Real.sqrt (N : ℝ) := by positivity
            nlinarith
  linarith

/-- Sum of `(log p) / p` over primes `p ≤ N` with `p ≡ 1 (mod 4)`. -/
private noncomputable def primeMod4Sum (N : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ) / (p : ℝ)

private lemma primeMod4Sum_bounds :
    ∃ Clo Chi : ℝ, 0 ≤ Clo ∧ 0 ≤ Chi ∧ ∀ N : ℕ, 1 ≤ N →
      (1 / 2 : ℝ) * Real.log (N : ℝ) - Clo ≤ primeMod4Sum N ∧
      primeMod4Sum N ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) + Chi := by
  obtain ⟨Cp, hCp_nn, hCp⟩ := nonprime_mertens_bdd
  set Cchi : ℝ := (3 / 2 : ℝ) * (1 + 2 * (Real.log 4 + 4))
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hCchi_nn : 0 ≤ Cchi := by positivity
  set Clo : ℝ := (1 + Cchi + 1 + 2 * Cp) / 2
  set Chi : ℝ := (Real.log 4 + 4 + Cchi) / 2
  refine ⟨Clo, Chi, by positivity, by positivity, fun N hN => ?_⟩
  have hM := mertensSum_bounds hN
  have hMchi := abs_twistedMertensSum_le hN
  rw [abs_le] at hMchi
  have hsum : mertensSum N + twistedMertensSum N =
      ∑ d ∈ Icc 1 N, Λ d * (1 + chi4 d) / (d : ℝ) := by
    unfold mertensSum twistedMertensSum
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    ring
  have hterm_nn : ∀ d, 0 ≤ Λ d * (1 + chi4 d) / (d : ℝ) := fun d => by
    have h1 : 0 ≤ 1 + chi4 d := by linarith [(abs_le.1 (abs_chi4_le_one d)).1]
    exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg h1) (Nat.cast_nonneg d)
  have htwo_S :
      2 * primeMod4Sum N =
        ∑ d ∈ (Icc 1 N).filter (fun d => d.Prime ∧ d % 4 = 1), Λ d * (1 + chi4 d) / (d : ℝ) := by
    unfold primeMod4Sum
    rw [Finset.mul_sum]
    refine sum_congr rfl fun p hp => ?_
    simp only [mem_filter] at hp
    have hchi : chi4 p = 1 := by simp [chi4, hp.2.2]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2.1, hchi]
    ring
  have h_ge : 2 * primeMod4Sum N ≤ mertensSum N + twistedMertensSum N := by
    rw [htwo_S, hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun d _ _ => hterm_nn d)
  have h_le : mertensSum N + twistedMertensSum N ≤ 2 * primeMod4Sum N + 1 + 2 * Cp := by
    rw [htwo_S, hsum]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Icc 1 N)
      (fun d => d.Prime ∧ d % 4 = 1) (fun d => Λ d * (1 + chi4 d) / (d : ℝ))).symm
    rw [hsplit]
    have hrest :
        ∑ d ∈ (Icc 1 N).filter (fun d => ¬(d.Prime ∧ d % 4 = 1)),
          Λ d * (1 + chi4 d) / (d : ℝ) ≤ 1 + 2 * Cp := by
      have hsplit2 := (Finset.sum_filter_add_sum_filter_not
        ((Icc 1 N).filter (fun d => ¬(d.Prime ∧ d % 4 = 1)))
        (fun d => d.Prime) (fun d => Λ d * (1 + chi4 d) / (d : ℝ))).symm
      rw [hsplit2]
      have hprimes_other :
          ∑ d ∈ ((Icc 1 N).filter (fun d => ¬(d.Prime ∧ d % 4 = 1))).filter (fun d => d.Prime),
            Λ d * (1 + chi4 d) / (d : ℝ) ≤ 1 := by
        have hsub : ∀ d ∈ ((Icc 1 N).filter (fun d => ¬(d.Prime ∧ d % 4 = 1))).filter (fun d => d.Prime),
            Λ d * (1 + chi4 d) / (d : ℝ) ≤ if d = 2 then 1 else 0 := by
          intro d hd
          simp only [mem_filter] at hd
          have hp : d.Prime := hd.2
          have hne1 : d % 4 ≠ 1 := fun h => hd.1.2 ⟨hp, h⟩
          by_cases hd2 : d = 2
          · subst hd2
            simp only [↓reduceIte]
            rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
            have hchi2 : chi4 2 = 0 := chi4_even (by omega)
            rw [hchi2]
            have hlog2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
            norm_num at hlog2 ⊢
            linarith
          · simp only [hd2, ↓reduceIte]
            have hodd : d % 2 = 1 := by
              rcases hp.eq_two_or_odd with rfl | hodd
              · exact absurd rfl hd2
              · exact hodd
            have hmod3 : d % 4 = 3 := by omega
            have hchi3 : chi4 d = -1 := by simp [chi4, hmod3]
            rw [hchi3]; ring_nf; rfl
        calc
          ∑ d ∈ ((Icc 1 N).filter (fun d => ¬(d.Prime ∧ d % 4 = 1))).filter (fun d => d.Prime),
              Λ d * (1 + chi4 d) / (d : ℝ)
              ≤ ∑ d ∈ ((Icc 1 N).filter (fun d => ¬(d.Prime ∧ d % 4 = 1))).filter (fun d => d.Prime),
                  (if d = 2 then (1 : ℝ) else 0) := Finset.sum_le_sum hsub
          _ ≤ 1 := by
              rw [Finset.sum_ite_eq']
              split_ifs <;> norm_num
      have hnonprimes :
          ∑ d ∈ ((Icc 1 N).filter (fun d => ¬(d.Prime ∧ d % 4 = 1))).filter (fun d => ¬d.Prime),
            Λ d * (1 + chi4 d) / (d : ℝ) ≤ 2 * Cp := by
        have hfeq : ((Icc 1 N).filter (fun d => ¬(d.Prime ∧ d % 4 = 1))).filter (fun d => ¬d.Prime) =
            (Icc 1 N).filter (fun d => ¬d.Prime) := by
          ext d; simp only [mem_filter]; tauto
        rw [hfeq]
        calc
          ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d * (1 + chi4 d) / (d : ℝ)
              ≤ ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), 2 * (Λ d / (d : ℝ)) := by
                refine Finset.sum_le_sum fun d _ => ?_
                have hchi : 1 + chi4 d ≤ 2 := by linarith [(abs_le.1 (abs_chi4_le_one d)).2]
                have h1 : Λ d * (1 + chi4 d) ≤ Λ d * 2 :=
                  mul_le_mul_of_nonneg_left hchi ArithmeticFunction.vonMangoldt_nonneg
                have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg d)
                calc
                  Λ d * (1 + chi4 d) / (d : ℝ) ≤ Λ d * 2 / (d : ℝ) := h2
                  _ = 2 * (Λ d / (d : ℝ)) := by ring
          _ = 2 * ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) := by
                rw [← Finset.mul_sum]
          _ ≤ 2 * Cp := mul_le_mul_of_nonneg_left (hCp N hN) (by norm_num)
      linarith
    linarith
  dsimp only [Clo, Chi, Cchi]
  constructor <;> linarith [hM.1, hM.2, hMchi.1, hMchi.2]

/-- Elementary Chebyshev-Mertens lower bound on primes `p ≤ X` with `p ≡ 1 (mod 4)`. -/
private lemma prime_mod4_count_lower_bound :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ X : ℕ, 2 * K ≤ X →
      (X : ℝ) / ((K : ℝ) * Real.log (X : ℝ)) ≤
        (((Icc 1 X).filter (fun p => p.Prime ∧ p % 4 = 1)).card : ℝ) := by
  obtain ⟨Clo, Chi, hClo_nn, hChi_nn, hS⟩ := primeMod4Sum_bounds
  let K : ℕ := ⌈Real.exp (2 * (Clo + Chi + 2))⌉₊ + 2
  have hK2 : 2 ≤ K := by omega
  have hK_gt_exp : Real.exp (2 * (Clo + Chi + 2)) ≤ (K : ℝ) := by
    have h1 : Real.exp (2 * (Clo + Chi + 2)) ≤ (⌈Real.exp (2 * (Clo + Chi + 2))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈Real.exp (2 * (Clo + Chi + 2))⌉₊ : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.le_add_right _ 2
    linarith
  have hlogK : 2 * (Clo + Chi + 2) ≤ Real.log (K : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hK_gt_exp
    rwa [Real.log_exp] at this
  refine ⟨K, hK2, fun X hX => ?_⟩
  set Y : ℕ := X / K
  have hX4 : 4 ≤ X := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hY_ge1 : 1 ≤ Y := Nat.div_pos (by omega) (by omega)
  have hY_leX : Y ≤ X := Nat.div_le_self X K
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hSX := (hS X (by omega)).1
  have hSY := (hS Y hY_ge1).2
  have hlogY : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) - Real.log (K : ℝ) := by
    have hdiv : (Y : ℝ) ≤ (X : ℝ) / (K : ℝ) := Nat.cast_div_le
    calc
      Real.log (Y : ℝ) ≤ Real.log ((X : ℝ) / (K : ℝ)) := Real.log_le_log hY_pos hdiv
      _ = Real.log (X : ℝ) - Real.log (K : ℝ) := Real.log_div hX_pos.ne' hK_pos.ne'
  have hdiff_ge : 1 ≤ primeMod4Sum X - primeMod4Sum Y := by linarith
  have hdiff_eq : primeMod4Sum X - primeMod4Sum Y =
      ∑ p ∈ (Ioc Y X).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ) / (p : ℝ) := by
    unfold primeMod4Sum
    have hdisj : Disjoint
        ((Icc 1 Y).filter (fun p => p.Prime ∧ p % 4 = 1))
        ((Ioc Y X).filter (fun p => p.Prime ∧ p % 4 = 1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_filter, mem_Icc, mem_Ioc] at hp1 hp2
      omega
    have hunion :
        (Icc 1 X).filter (fun p => p.Prime ∧ p % 4 = 1) =
        (Icc 1 Y).filter (fun p => p.Prime ∧ p % 4 = 1) ∪
        (Ioc Y X).filter (fun p => p.Prime ∧ p % 4 = 1) := by
      ext p
      simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
      by_cases hp : p.Prime ∧ p % 4 = 1
      · simp only [hp, and_true]; omega
      · simp [hp]
    rw [hunion, Finset.sum_union hdisj]
    ring
  have hdiff_le : primeMod4Sum X - primeMod4Sum Y ≤
      (((Icc 1 X).filter (fun p => p.Prime ∧ p % 4 = 1)).card : ℝ) *
        ((K : ℝ) * Real.log (X : ℝ) / (X : ℝ)) := by
    rw [hdiff_eq]
    have hterm : ∀ p ∈ (Ioc Y X).filter (fun p => p.Prime ∧ p % 4 = 1),
        Real.log (p : ℝ) / (p : ℝ) ≤ (K : ℝ) * Real.log (X : ℝ) / (X : ℝ) := by
      intro p hp
      simp only [mem_filter, mem_Ioc] at hp
      have hp_pos_nat : 0 < p := by omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hlt : X < K * (Y + 1) := Nat.lt_mul_div_succ X (by omega)
      have hle : X ≤ K * p := by
        have : Y + 1 ≤ p := hp.1.1
        exact le_trans (le_of_lt hlt) (Nat.mul_le_mul_left K this)
      have hleR : (X : ℝ) ≤ (K : ℝ) * (p : ℝ) := by exact_mod_cast hle
      have hinv : 1 / (p : ℝ) ≤ (K : ℝ) / (X : ℝ) := by
        rw [div_le_div_iff₀ hp_pos hX_pos]; linarith
      have hlogp : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hp_pos (by exact_mod_cast hp.1.2)
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      calc
        Real.log (p : ℝ) / (p : ℝ) = Real.log (p : ℝ) * (1 / (p : ℝ)) := by ring
        _ ≤ Real.log (X : ℝ) * ((K : ℝ) / (X : ℝ)) :=
          mul_le_mul hlogp hinv (by positivity) hlogX_pos.le
        _ = (K : ℝ) * Real.log (X : ℝ) / (X : ℝ) := by ring
    have hcard_le :
        (((Ioc Y X).filter (fun p => p.Prime ∧ p % 4 = 1)).card : ℝ) ≤
        (((Icc 1 X).filter (fun p => p.Prime ∧ p % 4 = 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun p hp => by
        simp only [mem_filter, mem_Ioc, mem_Icc] at hp ⊢
        exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    calc
      ∑ p ∈ (Ioc Y X).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ (Ioc Y X).filter (fun p => p.Prime ∧ p % 4 = 1),
              ((K : ℝ) * Real.log (X : ℝ) / (X : ℝ)) := Finset.sum_le_sum hterm
      _ = (((Ioc Y X).filter (fun p => p.Prime ∧ p % 4 = 1)).card : ℝ) *
            ((K : ℝ) * Real.log (X : ℝ) / (X : ℝ)) := by simp
      _ ≤ (((Icc 1 X).filter (fun p => p.Prime ∧ p % 4 = 1)).card : ℝ) *
            ((K : ℝ) * Real.log (X : ℝ) / (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hcomb : 1 ≤ (((Icc 1 X).filter (fun p => p.Prime ∧ p % 4 = 1)).card : ℝ) *
      ((K : ℝ) * Real.log (X : ℝ) / (X : ℝ)) := le_trans hdiff_ge hdiff_le
  rw [div_le_iff₀ (mul_pos hK_pos hlogX_pos)]
  have := mul_le_mul_of_nonneg_right hcomb hX_pos.le
  have hsimp : (((Icc 1 X).filter (fun p => p.Prime ∧ p % 4 = 1)).card : ℝ) *
      ((K : ℝ) * Real.log (X : ℝ) / (X : ℝ)) * (X : ℝ) =
      (((Icc 1 X).filter (fun p => p.Prime ∧ p % 4 = 1)).card : ℝ) *
      ((K : ℝ) * Real.log (X : ℝ)) := by field_simp
  linarith

/-- Pigeonhole step: if `π(M²; 4, 1) > 2 n (M + 1)`, there is `(a, b) ∈ [n, M]²` with `a² + b²` prime. -/
private lemma exists_sq_add_sq_prime_in_box {n M : ℕ}
    (hcard : 2 * n * (M + 1) < ((Icc 1 (M ^ 2)).filter (fun p => p.Prime ∧ p % 4 = 1)).card) :
    ∃ a b : ℕ, n ≤ a ∧ a ≤ M ∧ n ≤ b ∧ b ≤ M ∧ (a ^ 2 + b ^ 2).Prime := by
  set P := (Icc 1 (M ^ 2)).filter (fun p => p.Prime ∧ p % 4 = 1)
  have hex : ∀ p ∈ P, ∃ a b : ℕ, a ^ 2 + b ^ 2 = p ∧ a ≤ M ∧ b ≤ M := by
    intro p hp
    simp only [P, mem_filter, mem_Icc] at hp
    have : Fact p.Prime := ⟨hp.2.1⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have ha : a ≤ M := by
      have : a ^ 2 ≤ M ^ 2 := by nlinarith
      nlinarith
    have hb : b ≤ M := by
      have : b ^ 2 ≤ M ^ 2 := by nlinarith
      nlinarith
    exact ⟨a, b, hab, ha, hb⟩
  by_contra hno
  push Not at hno
  classical
  let f : ℕ → ℕ × ℕ := fun p =>
    if hp : p ∈ P then
      (Classical.choose (hex p hp), Classical.choose (Classical.choose_spec (hex p hp)))
    else (0, 0)
  have hf_spec : ∀ p ∈ P, (f p).1 ^ 2 + (f p).2 ^ 2 = p ∧ (f p).1 ≤ M ∧ (f p).2 ≤ M := by
    intro p hp
    simp only [f, dif_pos hp]
    exact Classical.choose_spec (Classical.choose_spec (hex p hp))
  let B : Finset (ℕ × ℕ) := (range n ×ˢ Icc 0 M) ∪ (Icc 0 M ×ˢ range n)
  have hmaps : ∀ p ∈ P, f p ∈ B := by
    intro p hp
    have hsp := hf_spec p hp
    have hp_prime : p.Prime := by
      simp only [P, mem_filter] at hp; exact hp.2.1
    have hnotboth : ¬(n ≤ (f p).1 ∧ n ≤ (f p).2) := by
      rintro ⟨ha, hb⟩
      have hnp := hno (f p).1 (f p).2 ha hsp.2.1 hb hsp.2.2
      rw [hsp.1] at hnp
      exact hnp hp_prime
    simp only [B, mem_union, mem_product, mem_range, mem_Icc]
    by_cases ha : (f p).1 < n
    · left; exact ⟨ha, Nat.zero_le _, hsp.2.2⟩
    · right
      have hb : (f p).2 < n := by omega
      exact ⟨⟨Nat.zero_le _, hsp.2.1⟩, hb⟩
  have hinj : Set.InjOn f P := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (hf_spec p1 hp1).1
    have h2 := (hf_spec p2 hp2).1
    rw [heq] at h1
    omega
  have hP_le_B : P.card ≤ B.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hB_le : B.card ≤ 2 * n * (M + 1) := by
    calc
      B.card ≤ (range n ×ˢ Icc 0 M).card + (Icc 0 M ×ˢ range n).card := Finset.card_union_le _ _
      _ = n * (M + 1) + (M + 1) * n := by simp [Finset.card_product, Nat.card_Icc]
      _ = 2 * n * (M + 1) := by ring
  omega

end Mo278309R1H1

theorem OMA.solution : OMA.R_mo_278309_R1.H1 := by
  intro ε hε
  obtain ⟨K, hK2, hcount⟩ := Mo278309R1H1.prime_mod4_count_lower_bound
  set δ : ℝ := ε - 1
  have hδ : 0 < δ := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  set C : ℝ := 32 * (K : ℝ) * ε / δ + 1
  have hC_pos : 0 < C := by positivity
  let N₀ : ℕ := max (max (2 * K + 4) (⌈C ^ (2 / δ)⌉₊ + 2)) 4
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_ge4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge2K : 2 * K + 4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_gtC : C ^ (2 / δ) < (n : ℝ) := by
    have h1 : ⌈C ^ (2 / δ)⌉₊ + 2 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have h2 : C ^ (2 / δ) ≤ (⌈C ^ (2 / δ)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈C ^ (2 / δ)⌉₊ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set M : ℕ := ⌊(n : ℝ) ^ ε⌋₊
  have hn_rpow_ge : (n : ℝ) ≤ (n : ℝ) ^ ε := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hn_ge1 hε.le
  have hM_ge_n : n ≤ M := Nat.le_floor hn_rpow_ge
  have hM_ge2 : 2 ≤ M := by omega
  have hM_sq_ge : 2 * K ≤ M ^ 2 := by
    have : 2 * K ≤ M := by omega
    nlinarith
  have hM_le_rpow : (M : ℝ) ≤ (n : ℝ) ^ ε := Nat.floor_le (by positivity)
  have hM_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ ε ≤ (M : ℝ) := by
    have hlt : (n : ℝ) ^ ε < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlogM_pos : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogM_le : Real.log (M : ℝ) ≤ ε * Real.log (n : ℝ) := by
    calc
      Real.log (M : ℝ) ≤ Real.log ((n : ℝ) ^ ε) := Real.log_le_log hM_pos hM_le_rpow
      _ = ε * Real.log (n : ℝ) := Real.log_rpow hn_pos ε
  have hlogn_le : Real.log (n : ℝ) ≤ (2 / δ) * (n : ℝ) ^ (δ / 2) := by
    have h1 : Real.log ((n : ℝ) ^ (δ / 2)) ≤ (n : ℝ) ^ (δ / 2) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)
    rw [Real.log_rpow hn_pos] at h1
    have h2 : (δ / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by linarith
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / δ)
    have hsimp : (2 / δ) * ((δ / 2) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by field_simp
    linarith
  have hC_lt_rpow : C < (n : ℝ) ^ (δ / 2) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hn_gtC (by positivity : (0 : ℝ) < δ / 2)
    rw [← Real.rpow_mul hC_pos.le] at h1
    have hsimp : (2 / δ) * (δ / 2) = 1 := by field_simp
    rw [hsimp, Real.rpow_one] at h1
    exact h1
  have hkey : 16 * (K : ℝ) * ε * Real.log (n : ℝ) < (n : ℝ) ^ δ := by
    have h1 : 16 * (K : ℝ) * ε * Real.log (n : ℝ) ≤
        (32 * (K : ℝ) * ε / δ) * (n : ℝ) ^ (δ / 2) := by
      have := mul_le_mul_of_nonneg_left hlogn_le (by positivity : (0 : ℝ) ≤ 16 * (K : ℝ) * ε)
      have heq : 16 * (K : ℝ) * ε * ((2 / δ) * (n : ℝ) ^ (δ / 2)) =
          (32 * (K : ℝ) * ε / δ) * (n : ℝ) ^ (δ / 2) := by ring
      linarith
    have h2 : (32 * (K : ℝ) * ε / δ) * (n : ℝ) ^ (δ / 2) <
        (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) := by
      refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hn_pos _)
      linarith
    have h3 : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ δ := by
      rw [← Real.rpow_add hn_pos]
      ring_nf
    linarith
  have hM_gt : 8 * (K : ℝ) * (n : ℝ) * Real.log (M : ℝ) < (M : ℝ) := by
    have hmul : (n : ℝ) * (n : ℝ) ^ δ = (n : ℝ) ^ ε := by
      calc
        (n : ℝ) * (n : ℝ) ^ δ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ δ := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + δ) := (Real.rpow_add hn_pos 1 δ).symm
        _ = (n : ℝ) ^ ε := by congr 1; ring
    have h1 : 8 * (K : ℝ) * (n : ℝ) * Real.log (M : ℝ) ≤
        8 * (K : ℝ) * (n : ℝ) * (ε * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogM_le (by positivity)
    have h2 : 8 * (K : ℝ) * (n : ℝ) * (ε * Real.log (n : ℝ)) <
        (1 / 2 : ℝ) * ((n : ℝ) * (n : ℝ) ^ δ) := by
      have := mul_lt_mul_of_pos_left hkey hn_pos
      linarith
    linarith
  have hcountM := hcount (M ^ 2) hM_sq_ge
  have hlogM2 : Real.log ((M ^ 2 : ℕ) : ℝ) = 2 * Real.log (M : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; ring
  have hcard_gt_R :
      ((2 * n * (M + 1) : ℕ) : ℝ) <
        (((Finset.Icc 1 (M ^ 2)).filter (fun p => p.Prime ∧ p % 4 = 1)).card : ℝ) := by
    have hM1_le : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
      linarith
    have h2nM1 : ((2 * n * (M + 1) : ℕ) : ℝ) ≤ 4 * (n : ℝ) * (M : ℝ) := by
      push_cast
      nlinarith
    have hfrac : 4 * (n : ℝ) * (M : ℝ) <
        ((M ^ 2 : ℕ) : ℝ) / ((K : ℝ) * Real.log ((M ^ 2 : ℕ) : ℝ)) := by
      rw [hlogM2, Nat.cast_pow]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) * (2 * Real.log (M : ℝ)))]
      have := mul_lt_mul_of_pos_right hM_gt hM_pos
      linarith
    linarith
  have hcard_gt : 2 * n * (M + 1) <
      ((Finset.Icc 1 (M ^ 2)).filter (fun p => p.Prime ∧ p % 4 = 1)).card := by
    exact_mod_cast hcard_gt_R
  obtain ⟨a, b, ha1, ha2, hb1, hb2, hp⟩ := Mo278309R1H1.exists_sq_add_sq_prime_in_box hcard_gt
  refine ⟨a, b, ha1, ?_, hb1, ?_, hp⟩
  · have haR : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast ha2
    linarith
  · have hbR : (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast hb2
    linarith
