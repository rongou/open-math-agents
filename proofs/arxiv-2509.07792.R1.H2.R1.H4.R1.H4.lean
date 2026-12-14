import OMAReductions.R_arxiv_2509_07792_R1_H2_R1_H4_R1
open Real
open Finset

-- Step arxiv-2509.07792.R1.H2.R1.H4.R1.H4: hypothesis H4 of reduction arxiv-2509.07792.R1.H2.R1.H4.R1
-- H4 := ∀ n : ℕ, (fun X : ℝ => ∑ N ∈ Finset.Icc 1 ⌊X⌋₊, ∑ d ∈ N.divisors, ArithmeticFunction.vonMangoldt d * Real.log d ^ n) ~[atTop] (fun X : ℝ => X * Real.log X ^ (n + 1) / (n + 1))

/-!
The asymptotic `sum_{N ≤ X} sum_{d | N} Lambda(d) log^n d ~ X log^(n+1) X / (n+1)`, proved with
finite sums only (no integrals).

* Double counting turns the left side into `sum_{d ≤ N} g(d) * floor(N / d)` with
  `g(d) = Lambda(d) log^n d`, which lies between `N * B - G` and `N * B`, where
  `B = sum g(d) / d` and `G = sum g(d) ≤ log^n N * psi(N) = O(N log^n N)` by Chebyshev.
* For `n = 0` the left side is `sum_{m ≤ N} log m`, which lies between `N log N - N` and `N log N`;
  this gives Mertens' estimate `sum_{d ≤ N} Lambda(d) / d = log N + O(1)`.
* Summation by parts against the increments `log (j + 1) - log j` transfers this to the weight
  `log^n`: the Riemann sum of `log^n` against these increments is `log^(n+1) N / (n+1)` up to
  `log^n N`, by the elementary bounds
  `(n+1) a^n (b - a) ≤ b^(n+1) - a^(n+1) ≤ (n+1) b^n (b - a)` for `0 ≤ a ≤ b`.
* Finally `floor X` is replaced by `X`, at a cost of `O(log^(n+1) X)`.
-/

open scoped Asymptotics

theorem OMA.vm_divisors (M : ℕ) (hM : 0 < M) :
    M.divisors = (Finset.Icc 1 M).filter (fun d => d ∣ M) := by
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨h, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h hM, Nat.le_of_dvd hM h⟩, h⟩
  · rintro ⟨_, h⟩
    exact ⟨h, hM.ne'⟩

/-- Double counting: the sum over `m ≤ N` of the divisor sums of `f` counts `f d` once for every
multiple of `d` up to `N`. -/
theorem OMA.vm_swap (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, f d =
      ∑ d ∈ Finset.Icc 1 N, f d * ((N / d : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
    have h1 : ∀ d ∈ Finset.Icc 1 (N + 1), f d * (((N + 1) / d : ℕ) : ℝ) =
        f d * ((N / d : ℕ) : ℝ) + (if d ∣ N + 1 then f d else 0) := by
      intro d _
      rw [Nat.succ_div]
      by_cases h : d ∣ N + 1 <;> simp [h, mul_add]
    rw [sum_congr rfl h1, sum_add_distrib, ← sum_filter,
      ← OMA.vm_divisors (N + 1) (by omega), sum_Icc_succ_top (by omega : 1 ≤ N + 1),
      Nat.div_eq_of_lt (by omega : N < N + 1)]
    simp

theorem OMA.vm_div_lower (N d : ℕ) (hd : 0 < d) : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have h := Nat.lt_mul_div_succ N hd
  have h' : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := mod_cast h
  have hd' : (0 : ℝ) < d := mod_cast hd
  rw [sub_le_iff_le_add, div_le_iff₀ hd']
  linarith

theorem OMA.vm_sandwich (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (N : ℕ) :
    (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, f d / d) - ∑ d ∈ Finset.Icc 1 N, f d ≤
        ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, f d ∧
      ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, f d ≤ (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, f d / d := by
  rw [OMA.vm_swap, mul_sum, ← sum_sub_distrib]
  constructor
  · apply sum_le_sum
    intro d hd
    have hd1 : 0 < d := by
      have := (mem_Icc.mp hd).1
      omega
    have h := mul_le_mul_of_nonneg_left (OMA.vm_div_lower N d hd1) (hf d)
    calc (N : ℝ) * (f d / d) - f d = f d * ((N : ℝ) / d - 1) := by ring
      _ ≤ f d * ((N / d : ℕ) : ℝ) := h
  · apply sum_le_sum
    intro d _
    have h : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    calc f d * ((N / d : ℕ) : ℝ) ≤ f d * ((N : ℝ) / d) := mul_le_mul_of_nonneg_left h (hf d)
      _ = (N : ℝ) * (f d / d) := by ring

/-- Chebyshev's bound for the summatory von Mangoldt function. -/
theorem OMA.vm_psi (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d ≤ (log 4 + 4) * N := by
  have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
  have e : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext d
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [e]
  unfold Chebyshev.psi at h
  rw [Nat.floor_natCast] at h
  exact h

theorem OMA.vm_logsum_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, log (m : ℝ) ≤ N * log N := by
  calc ∑ m ∈ Finset.Icc 1 N, log (m : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N, log (N : ℝ) := by
        apply sum_le_sum
        intro m hm
        have hm' := mem_Icc.mp hm
        exact log_le_log (by exact_mod_cast hm'.1) (by exact_mod_cast hm'.2)
    _ = N * log N := by simp

theorem OMA.vm_logsum_ge (N : ℕ) :
    N * log N - N ≤ ∑ m ∈ Finset.Icc 1 N, log (m : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0
      simp
    · have hN : (0 : ℝ) < N := mod_cast hpos
      have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hlog : log ((N + 1 : ℕ) : ℝ) - log N ≤ 1 / N := by
        rw [← log_div hN1.ne' hN.ne']
        have h := log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
        have e : ((N + 1 : ℕ) : ℝ) / N - 1 = 1 / N := by
          push_cast
          field_simp
          ring
        linarith
      have h2 : (N : ℝ) * (log ((N + 1 : ℕ) : ℝ) - log N) ≤ 1 := by
        have h3 := mul_le_mul_of_nonneg_left hlog hN.le
        have e : (N : ℝ) * (1 / N) = 1 := by field_simp
        linarith
      have e1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [e1] at h2 ⊢
      nlinarith

/-- Mertens' first theorem at integers, with the Chebyshev constant. -/
theorem OMA.vm_mertens (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / d - log N| ≤
      log 4 + 4 := by
  have hN0 : (0 : ℝ) < N := mod_cast hN
  obtain ⟨hlo, hhi⟩ := OMA.vm_sandwich (ArithmeticFunction.vonMangoldt : ℕ → ℝ)
    (fun d => ArithmeticFunction.vonMangoldt_nonneg) N
  have hT : ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d =
      ∑ m ∈ Finset.Icc 1 N, log (m : ℝ) :=
    sum_congr rfl fun m _ => ArithmeticFunction.vonMangoldt_sum
  rw [hT] at hlo hhi
  have h1 := OMA.vm_logsum_le N
  have h2 := OMA.vm_logsum_ge N
  have h3 := OMA.vm_psi N
  have hc : (0 : ℝ) ≤ log 4 := log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · have h4 : (N : ℝ) * (log N - 1) ≤
        N * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / d := by linarith
    have h5 := le_of_mul_le_mul_left h4 hN0
    linarith
  · have h4 : (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / d ≤
        N * (log N + (log 4 + 4)) := by linarith
    have h5 := le_of_mul_le_mul_left h4 hN0
    linarith

theorem OMA.vm_pow_upper (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    b ^ (n + 1) - a ^ (n + 1) ≤ (n + 1) * b ^ n * (b - a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a ^ (n + 1) ≤ b ^ (n + 1) := pow_le_pow_left₀ ha hab _
    have hb : 0 ≤ b := ha.trans hab
    have h2 := mul_le_mul_of_nonneg_left ih hb
    have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)
    have e : b ^ (n + 1 + 1) - a ^ (n + 1 + 1) =
        b * (b ^ (n + 1) - a ^ (n + 1)) + a ^ (n + 1) * (b - a) := by ring
    have e2 : (((n + 1 : ℕ) : ℝ) + 1) * b ^ (n + 1) * (b - a) =
        b * (((n : ℝ) + 1) * b ^ n * (b - a)) + b ^ (n + 1) * (b - a) := by
      push_cast
      ring
    rw [e, e2]
    linarith

theorem OMA.vm_pow_lower (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (n + 1) * a ^ n * (b - a) ≤ b ^ (n + 1) - a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a ^ (n + 1) ≤ b ^ (n + 1) := pow_le_pow_left₀ ha hab _
    have h2 := mul_le_mul_of_nonneg_left ih ha
    have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)
    have e : b ^ (n + 1 + 1) - a ^ (n + 1 + 1) =
        a * (b ^ (n + 1) - a ^ (n + 1)) + b ^ (n + 1) * (b - a) := by ring
    have e2 : (((n + 1 : ℕ) : ℝ) + 1) * a ^ (n + 1) * (b - a) =
        a * (((n : ℝ) + 1) * a ^ n * (b - a)) + a ^ (n + 1) * (b - a) := by
      push_cast
      ring
    rw [e, e2]
    linarith

theorem OMA.vm_logstep (j : ℕ) :
    0 ≤ log (j : ℝ) ∧ log (j : ℝ) ≤ log ((j + 1 : ℕ) : ℝ) ∧
      log ((j + 1 : ℕ) : ℝ) - log (j : ℝ) ≤ 1 := by
  refine ⟨log_natCast_nonneg j, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simp
    · exact log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.le_succ j)
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simp
    · have hj : (0 : ℝ) < j := mod_cast hpos
      have hj1 : (1 : ℝ) ≤ j := mod_cast hpos
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ 2 * j := by
        push_cast
        linarith
      have h2 := log_le_log (by positivity) h1
      rw [log_mul (by norm_num) hj.ne'] at h2
      have h3 := log_two_lt_d9
      linarith

/-- The Riemann sum of `log ^ n` against the increments of `log` is `log ^ (n + 1) / (n + 1)` up to
`log ^ n`. -/
theorem OMA.vm_riemann (n N : ℕ) :
    log N ^ (n + 1) / (n + 1) ≤
        ∑ j ∈ range N, log ((j + 1 : ℕ) : ℝ) ^ n *
          (log ((j + 1 : ℕ) : ℝ) - log (j : ℝ)) ∧
      ∑ j ∈ range N, log ((j + 1 : ℕ) : ℝ) ^ n *
          (log ((j + 1 : ℕ) : ℝ) - log (j : ℝ)) ≤
        log N ^ (n + 1) / (n + 1) + log N ^ n := by
  have htel1 : ∑ j ∈ range N,
      (log ((j + 1 : ℕ) : ℝ) ^ (n + 1) - log (j : ℝ) ^ (n + 1)) =
        log N ^ (n + 1) := by
    have h : ∑ j ∈ range N,
        (log ((j + 1 : ℕ) : ℝ) ^ (n + 1) - log (j : ℝ) ^ (n + 1)) =
          log (N : ℝ) ^ (n + 1) - log ((0 : ℕ) : ℝ) ^ (n + 1) :=
      sum_range_sub (fun j : ℕ => log (j : ℝ) ^ (n + 1)) N
    rw [h]
    simp
  have htel2 : ∑ j ∈ range N,
      (log ((j + 1 : ℕ) : ℝ) ^ n - log (j : ℝ) ^ n) ≤ log N ^ n := by
    have h : ∑ j ∈ range N,
        (log ((j + 1 : ℕ) : ℝ) ^ n - log (j : ℝ) ^ n) =
          log (N : ℝ) ^ n - log ((0 : ℕ) : ℝ) ^ n :=
      sum_range_sub (fun j : ℕ => log (j : ℝ) ^ n) N
    rw [h]
    have h0 : 0 ≤ log ((0 : ℕ) : ℝ) ^ n := pow_nonneg (log_natCast_nonneg 0) n
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  constructor
  · rw [← htel1, sum_div]
    apply sum_le_sum
    intro j _
    obtain ⟨ha, hab, _⟩ := OMA.vm_logstep j
    rw [div_le_iff₀ hn1]
    have h := OMA.vm_pow_upper _ _ ha hab n
    linarith
  · calc ∑ j ∈ range N, log ((j + 1 : ℕ) : ℝ) ^ n *
          (log ((j + 1 : ℕ) : ℝ) - log (j : ℝ))
        ≤ ∑ j ∈ range N,
            ((log ((j + 1 : ℕ) : ℝ) ^ (n + 1) - log (j : ℝ) ^ (n + 1)) / (n + 1) +
              (log ((j + 1 : ℕ) : ℝ) ^ n - log (j : ℝ) ^ n)) := by
          apply sum_le_sum
          intro j _
          obtain ⟨ha, hab, h1⟩ := OMA.vm_logstep j
          have hlow := OMA.vm_pow_lower _ _ ha hab n
          have hpow : log (j : ℝ) ^ n ≤ log ((j + 1 : ℕ) : ℝ) ^ n :=
            pow_le_pow_left₀ ha hab n
          have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hpow)
          have h4 : log (j : ℝ) ^ n * (log ((j + 1 : ℕ) : ℝ) - log (j : ℝ)) ≤
              (log ((j + 1 : ℕ) : ℝ) ^ (n + 1) - log (j : ℝ) ^ (n + 1)) / (n + 1) := by
            rw [le_div_iff₀ hn1]
            linarith
          linarith
      _ = log N ^ (n + 1) / (n + 1) + ∑ j ∈ range N,
            (log ((j + 1 : ℕ) : ℝ) ^ n - log (j : ℝ) ^ n) := by
          rw [sum_add_distrib, ← sum_div, htel1]
      _ ≤ log N ^ (n + 1) / (n + 1) + log N ^ n := by linarith

theorem OMA.vm_Icc_range (F : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, F d = ∑ j ∈ range N, F (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Finset.sum_range_succ]

/-- Summation by parts. -/
theorem OMA.vm_abel (u v : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range N, u j * v j =
      u N * (∑ j ∈ range N, v j) -
        ∑ j ∈ range N, (u (j + 1) - u j) * (∑ i ∈ range (j + 1), v i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun j => u j * v j), ih,
      Finset.sum_range_succ (fun j => (u (j + 1) - u j) * ∑ i ∈ range (j + 1), v i),
      Finset.sum_range_succ v N]
    ring

/-- Abel's inequality for a nonnegative nondecreasing weight. -/
theorem OMA.vm_abel_bound (u v : ℕ → ℝ) (C : ℝ) (hu0 : 0 ≤ u 0) (hu : ∀ j, u j ≤ u (j + 1))
    (hv : ∀ m, |∑ j ∈ range m, v j| ≤ C) (N : ℕ) :
    |∑ j ∈ range (N + 1), u j * v j| ≤ 2 * C * u N := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hv 0)
  have huN : ∀ m, 0 ≤ u m := by
    intro m
    induction m with
    | zero => exact hu0
    | succ m ih => exact ih.trans (hu m)
  have key : ∑ j ∈ range (N + 1), u j * v j =
      u N * (∑ j ∈ range (N + 1), v j) -
        ∑ j ∈ range N, (u (j + 1) - u j) * (∑ i ∈ range (j + 1), v i) := by
    rw [Finset.sum_range_succ (fun j => u j * v j), OMA.vm_abel u v N, Finset.sum_range_succ v N]
    ring
  rw [key]
  have h1 : |u N * ∑ j ∈ range (N + 1), v j| ≤ u N * C := by
    rw [abs_mul, abs_of_nonneg (huN N)]
    exact mul_le_mul_of_nonneg_left (hv (N + 1)) (huN N)
  have h2 : |∑ j ∈ range N, (u (j + 1) - u j) * ∑ i ∈ range (j + 1), v i| ≤
      (u N - u 0) * C := by
    calc |∑ j ∈ range N, (u (j + 1) - u j) * ∑ i ∈ range (j + 1), v i|
        ≤ ∑ j ∈ range N, |(u (j + 1) - u j) * ∑ i ∈ range (j + 1), v i| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range N, (u (j + 1) - u j) * C := by
          apply sum_le_sum
          intro j _
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hu j))]
          exact mul_le_mul_of_nonneg_left (hv (j + 1)) (sub_nonneg.mpr (hu j))
      _ = (u N - u 0) * C := by rw [← sum_mul, sum_range_sub]
  have h3 := abs_sub (u N * ∑ j ∈ range (N + 1), v j)
    (∑ j ∈ range N, (u (j + 1) - u j) * ∑ i ∈ range (j + 1), v i)
  have h4 := mul_nonneg hu0 hC
  linarith

/-- Weighted Mertens: `∑ Λ(d) log^n d / d = log^(n+1) N / (n+1) + O(log^n N)`. -/
theorem OMA.vm_Bn (n N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * log (d : ℝ) ^ n / d -
        log N ^ (n + 1) / (n + 1)| ≤ (2 * (log 4 + 4) + 1) * log N ^ n := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  rw [OMA.vm_Icc_range (fun d => ArithmeticFunction.vonMangoldt d * log (d : ℝ) ^ n / d)]
  have hV : ∀ m, |∑ j ∈ range m,
      (ArithmeticFunction.vonMangoldt (j + 1) / ((j + 1 : ℕ) : ℝ) -
        (log ((j + 1 : ℕ) : ℝ) - log (j : ℝ)))| ≤ log 4 + 4 := by
    intro m
    have htel : ∑ j ∈ range m, (log ((j + 1 : ℕ) : ℝ) - log (j : ℝ)) =
        log (m : ℝ) - log ((0 : ℕ) : ℝ) :=
      sum_range_sub (fun j : ℕ => log (j : ℝ)) m
    have e : ∑ j ∈ range m,
        (ArithmeticFunction.vonMangoldt (j + 1) / ((j + 1 : ℕ) : ℝ) -
          (log ((j + 1 : ℕ) : ℝ) - log (j : ℝ))) =
        ∑ d ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt d / d - log m := by
      rw [OMA.vm_Icc_range (fun d => ArithmeticFunction.vonMangoldt d / d), sum_sub_distrib,
        htel]
      simp
    rw [e]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have hc : (0 : ℝ) ≤ log 4 := log_nonneg (by norm_num)
      simp
      linarith
    · exact OMA.vm_mertens m hpos
  have hu0 : (0 : ℝ) ≤ log (((0 : ℕ) + 1 : ℕ) : ℝ) ^ n :=
    pow_nonneg (log_natCast_nonneg _) n
  have hu : ∀ j : ℕ, log ((j + 1 : ℕ) : ℝ) ^ n ≤ log ((j + 1 + 1 : ℕ) : ℝ) ^ n := by
    intro j
    exact pow_le_pow_left₀ (log_natCast_nonneg _)
      (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (j + 1))) n
  have habel := OMA.vm_abel_bound (fun j : ℕ => log ((j + 1 : ℕ) : ℝ) ^ n)
    (fun j : ℕ => ArithmeticFunction.vonMangoldt (j + 1) / ((j + 1 : ℕ) : ℝ) -
      (log ((j + 1 : ℕ) : ℝ) - log (j : ℝ))) (log 4 + 4) hu0 hu hV K
  obtain ⟨hr1, hr2⟩ := OMA.vm_riemann n (K + 1)
  have hsplit : ∑ j ∈ range (K + 1),
      ArithmeticFunction.vonMangoldt (j + 1) * log ((j + 1 : ℕ) : ℝ) ^ n / ((j + 1 : ℕ) : ℝ) =
      ∑ j ∈ range (K + 1), log ((j + 1 : ℕ) : ℝ) ^ n *
        (ArithmeticFunction.vonMangoldt (j + 1) / ((j + 1 : ℕ) : ℝ) -
          (log ((j + 1 : ℕ) : ℝ) - log (j : ℝ))) +
      ∑ j ∈ range (K + 1), log ((j + 1 : ℕ) : ℝ) ^ n *
        (log ((j + 1 : ℕ) : ℝ) - log (j : ℝ)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [hsplit]
  rw [abs_le] at habel ⊢
  have hP : 0 ≤ log ((K + 1 : ℕ) : ℝ) ^ n := pow_nonneg (log_natCast_nonneg _) n
  constructor
  · linarith [habel.1]
  · linarith [habel.2]

/-- The asymptotic at integers with an explicit error term. -/
theorem OMA.vm_int (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
    |∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors,
        ArithmeticFunction.vonMangoldt d * log (d : ℝ) ^ n -
      N * (log N ^ (n + 1) / (n + 1))| ≤ K * (N * log N ^ n) := by
  have hc : (0 : ℝ) ≤ log 4 := log_nonneg (by norm_num)
  refine ⟨(2 * (log 4 + 4) + 1) + (log 4 + 4), by linarith, ?_⟩
  intro N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hP : 0 ≤ log (N : ℝ) ^ n := pow_nonneg (log_natCast_nonneg N) n
  have hNP : 0 ≤ (N : ℝ) * log (N : ℝ) ^ n := mul_nonneg hN0 hP
  obtain ⟨hlo, hhi⟩ := OMA.vm_sandwich
    (fun d : ℕ => ArithmeticFunction.vonMangoldt d * log (d : ℝ) ^ n)
    (fun d => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (pow_nonneg (log_natCast_nonneg d) n)) N
  have hB := OMA.vm_Bn n N hN
  have hG : ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * log (d : ℝ) ^ n ≤
      (log 4 + 4) * (N * log (N : ℝ) ^ n) := by
    calc ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * log (d : ℝ) ^ n
        ≤ ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * log (N : ℝ) ^ n := by
          apply sum_le_sum
          intro d hd
          have hd' := mem_Icc.mp hd
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (log_natCast_nonneg d)
              (log_le_log (by exact_mod_cast hd'.1) (by exact_mod_cast hd'.2)) n)
            ArithmeticFunction.vonMangoldt_nonneg
      _ = (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d) * log (N : ℝ) ^ n := by
          rw [sum_mul]
      _ ≤ ((log 4 + 4) * N) * log (N : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (OMA.vm_psi N) hP
      _ = (log 4 + 4) * (N * log (N : ℝ) ^ n) := by ring
  rw [abs_le] at hB ⊢
  have h5 := mul_le_mul_of_nonneg_left hB.2 hN0
  have h6 := mul_le_mul_of_nonneg_left hB.1 hN0
  constructor
  · nlinarith
  · nlinarith

theorem OMA.vm_main (n : ℕ) :
    (fun X : ℝ => ∑ N ∈ Finset.Icc 1 ⌊X⌋₊, ∑ d ∈ N.divisors,
      ArithmeticFunction.vonMangoldt d * log d ^ n) ~[Filter.atTop]
    (fun X : ℝ => X * log X ^ (n + 1) / (n + 1)) := by
  obtain ⟨K, hK0, hK⟩ := OMA.vm_int n
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlog := tendsto_log_atTop.eventually_ge_atTop ((K + 2) * (n + 1) / ε)
  filter_upwards [hlog, Filter.eventually_ge_atTop (3 : ℝ)] with X hX1 hX3
  have hX0 : 0 < X := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    rw [hNdef]
    exact Nat.floor_pos.mpr (by linarith)
  have hNX : (N : ℝ) ≤ X := by
    rw [hNdef]
    exact Nat.floor_le hX0.le
  have hXN : X < N + 1 := by
    rw [hNdef]
    exact Nat.lt_floor_add_one X
  have hNpos : (0 : ℝ) < N := mod_cast hN1
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = log (N : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = log X := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact log_natCast_nonneg N
  have hab : a ≤ b := by
    rw [ha, hb]
    exact log_le_log hNpos hNX
  have hb1 : 1 ≤ b := by
    rw [hb, le_log_iff_exp_le hX0]
    have := exp_one_lt_d9
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hbX : b ≤ X := by
    have := log_le_sub_one_of_pos hX0
    rw [hb]
    linarith
  have hNba : (N : ℝ) * (b - a) ≤ 1 := by
    have h := log_le_sub_one_of_pos (x := X / N) (by positivity)
    rw [log_div hX0.ne' hNpos.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hNpos.le
    have e : (N : ℝ) * (X / N - 1) = X - N := by field_simp
    rw [ha, hb]
    linarith
  have hup := OMA.vm_pow_upper a b ha0 hab n
  have hpow : a ^ (n + 1) ≤ b ^ (n + 1) := pow_le_pow_left₀ ha0 hab _
  have hpown : a ^ n ≤ b ^ n := pow_le_pow_left₀ ha0 hab _
  have hP : 0 ≤ b ^ n := pow_nonneg hb0 n
  have hQ : 0 ≤ b ^ (n + 1) := pow_nonneg hb0 _
  have han : 0 ≤ a ^ n := pow_nonneg ha0 n
  have hXP : 0 ≤ X * b ^ n := mul_nonneg hX0.le hP
  have hI := hK N hN1
  rw [← ha] at hI
  simp only [Pi.sub_apply, norm_eq_abs]
  rw [← hNdef, ← hb]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors,
      ArithmeticFunction.vonMangoldt d * log (d : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hS] at hI ⊢
  -- first part: the integer estimate
  have h_first : |S - N * (a ^ (n + 1) / (n + 1))| ≤ K * (X * b ^ n) := by
    refine hI.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul hNX hpown han hX0.le) hK0
  -- second part: replacing N by X
  have hD0 : 0 ≤ X * b ^ (n + 1) - N * a ^ (n + 1) := by
    have := mul_le_mul hNX hpow (pow_nonneg ha0 _) hX0.le
    linarith
  have hD1 : X * b ^ (n + 1) - N * a ^ (n + 1) ≤ b ^ (n + 1) + (n + 1) * b ^ n := by
    have e : X * b ^ (n + 1) - N * a ^ (n + 1) =
        (X - N) * b ^ (n + 1) + N * (b ^ (n + 1) - a ^ (n + 1)) := by ring
    have h1 : (X - N) * b ^ (n + 1) ≤ 1 * b ^ (n + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hQ
    have h2 : (N : ℝ) * (b ^ (n + 1) - a ^ (n + 1)) ≤ N * ((n + 1) * b ^ n * (b - a)) :=
      mul_le_mul_of_nonneg_left hup hNpos.le
    have h3 : (N : ℝ) * ((n + 1) * b ^ n * (b - a)) = (n + 1) * b ^ n * (N * (b - a)) := by ring
    have h4 : ((n : ℝ) + 1) * b ^ n * (N * (b - a)) ≤ (n + 1) * b ^ n * 1 :=
      mul_le_mul_of_nonneg_left hNba (mul_nonneg hn1.le hP)
    rw [e]
    linarith
  have h_second : |N * (a ^ (n + 1) / (n + 1)) - X * b ^ (n + 1) / (n + 1)| ≤ 2 * (X * b ^ n) := by
    have e : (N : ℝ) * (a ^ (n + 1) / (n + 1)) - X * b ^ (n + 1) / (n + 1) =
        -((X * b ^ (n + 1) - N * a ^ (n + 1)) / (n + 1)) := by ring
    rw [e, abs_neg, abs_of_nonneg (div_nonneg hD0 hn1.le)]
    have h1 : (X * b ^ (n + 1) - N * a ^ (n + 1)) / (n + 1) ≤
        (b ^ (n + 1) + (n + 1) * b ^ n) / (n + 1) :=
      div_le_div_of_nonneg_right hD1 hn1.le
    have h2 : (b ^ (n + 1) + (n + 1) * b ^ n) / (n + 1) = b ^ (n + 1) / (n + 1) + b ^ n := by
      field_simp
    have h3 : b ^ (n + 1) / (n + 1) ≤ b ^ (n + 1) := div_le_self hQ (by linarith)
    have h4 : b ^ (n + 1) ≤ X * b ^ n := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right hbX hP
    have h5 : b ^ n ≤ X * b ^ n := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ X) hP
      linarith
    linarith
  have h_total : |S - X * b ^ (n + 1) / (n + 1)| ≤ (K + 2) * (X * b ^ n) := by
    have := abs_sub_le S (N * (a ^ (n + 1) / (n + 1))) (X * b ^ (n + 1) / (n + 1))
    linarith
  refine h_total.trans ?_
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hX0.le hQ) hn1.le)]
  have hεb : (K + 2) * (n + 1) ≤ ε * b := by
    have h := (div_le_iff₀ hε).mp hX1
    rw [← hb] at h
    linarith
  have e1 : (K + 2) * (X * b ^ n) = ((K + 2) * (n + 1)) * (X * b ^ n) / (n + 1) := by
    field_simp
  have e2 : ε * (X * b ^ (n + 1) / (n + 1)) = (ε * b) * (X * b ^ n) / (n + 1) := by
    rw [pow_succ]
    ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hεb hXP) hn1.le

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.H4 := by
  intro n
  exact OMA.vm_main n
