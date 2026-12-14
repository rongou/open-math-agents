import OMAReductions.R_Erdos685_erdos_685_parts_i_R3

-- Reduction Erdos685.erdos_685.parts.i.R3.H2.R1 of step Erdos685.erdos_685.parts.i.R3.H2
-- Credit: @Eloitor

/-
For each prime power exactly dividing the binomial coefficient, its logarithm
is at most log n. The unused part of this allowance at a simple prime p
is log n - log p. We can therefore recover the log p part of the predicted
count from the size of the binomial coefficient and a first Mertens estimate.
Only the complementary weight needs a short interval estimate. Its
vanishing at the top and the Mertens estimate at the bottom allow
fixed power margins at both ends.

The hit criterion comes from the observation about multiples in the Erdős
685 discussion (T. Tao, September 2025). The square-hit correction below
allows us to use the logarithm even when k is below the square root of n.

The unconditional square estimate splits the primes into bands
k*t³ < p ≤ k*(2t)³. For nearby hits the prime gap and cofactor gap
determine the pair uniquely, and for isolated hits we count disjoint
blocks of t⁴ integers. This leaves only the range k⁴ < n in H2.
-/

namespace OMA.R_Erdos685_erdos_685_parts_i_R3_H2_R1

open Filter Finset Real
open ArithmeticFunction hiding log

/-- A one-sided discrepancy estimate only in the interior
k*n^η < p ≤ n^(1-η). The cutoff may depend on the error tolerance. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ τ > (0 : ℝ), ∃ η ∈ Set.Ioc 0 τ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      -τ * k * log n ≤
        ∑ p ∈ (((Ioo k n).filter Nat.Prime).filter (fun p : ℕ => log p ≤ (1 - η) * log n)).filter
            (fun p : ℕ => log k + η * log n < log p),
          ((if n % p < k then (1 : ℝ) else 0) - (k : ℝ) / p) * (log n - log p)

/-- Sparsity of square hits only in the short range k⁴ < n.
The complementary range is proved below using pairs of cofactors. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ τ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → k ^ 4 < n →
      ((((Ioo k n).filter Nat.Prime).filter (fun p => n % (p ^ 2) < k)).card : ℝ)
        ≤ τ * k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.lean#L150-L196 (via LTS Wiki)
lemma sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Real.log k = ∑ d ∈ Finset.Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∀ k ∈ Finset.Icc 1 N, Real.log k = ∑ d ∈ k.divisors, Λ d := fun k _ =>
    (vonMangoldt_sum (n := k)).symm
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, Λ d =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ k then Λ d else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hk0 : k ≠ 0 := by omega
    constructor
    · rintro ⟨hd, _⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdle : d ≤ k := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨hdpos, hdle.trans hkN⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, hk0⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hcard : ((Finset.Icc 1 N).filter (fun k => d ∣ k)).card = N / d := by
    have heq : (Finset.Icc 1 N).filter (fun k => d ∣ k) =
        (Finset.Icc 1 (N / d)).image (fun m => d * m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hk1, hkN⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩
        · by_contra hm
          have : m = 0 := by omega
          subst this; simp at hk1
        · exact (Nat.le_div_iff_mul_le hdpos).mpr (by linarith)
      · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ⟨m, rfl⟩⟩
        · exact Nat.mul_pos hdpos hm1
        · have := (Nat.le_div_iff_mul_le hdpos).mp hmN
          linarith
    rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hdpos.ne'), Nat.card_Icc]
    exact Nat.add_sub_cancel (N / d) 1
  exact_mod_cast hcard

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.lean#L198-L215 (via LTS Wiki)
lemma sum_log_ge_mul_log_sub (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ ∑ k ∈ Finset.Icc 1 N, Real.log k := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog_step : (n : ℝ) * (Real.log (n + 1 : ℝ) - Real.log n) ≤ 1 := by
      have hdiv : Real.log ((n + 1 : ℝ) / n) ≤ (n + 1 : ℝ) / n - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hn_pos.ne'] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv hn_pos.le
      have hsimp : (n : ℝ) * ((n + 1 : ℝ) / n - 1) = 1 := by field_simp [hn_pos.ne']; ring
      linarith
    push_cast
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.lean#L217-L229 (via LTS Wiki)
lemma sum_log_le_mul_log (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ (N : ℝ) * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · calc ∑ k ∈ Finset.Icc 1 N, Real.log k
        ≤ ∑ _k ∈ Finset.Icc 1 N, Real.log N := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
          exact Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkN)
      _ = (N : ℝ) * Real.log N := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.lean#L231-L275 (via LTS Wiki)
lemma mertens_first_bound (N : ℕ) (hN : 1 ≤ N) :
    |(∑ m ∈ Finset.Icc 1 N, Λ m / (m : ℝ)) - Real.log N| ≤ Real.log 4 + 4 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNM : (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, Λ m / (m : ℝ)) = ∑ d ∈ Finset.Icc 1 N, Λ d * ((N : ℝ) / d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hlow : ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, Λ m / (m : ℝ)) := by
    rw [sum_log_eq_sum_vonMangoldt_mul_div, hNM]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
    exact Nat.cast_div_le
  have hup : (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, Λ m / (m : ℝ)) - ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ Chebyshev.psi N := by
    rw [sum_log_eq_sum_vonMangoldt_mul_div, hNM, ← Finset.sum_sub_distrib]
    have hpsi : Chebyshev.psi N = ∑ d ∈ Finset.Icc 1 N, Λ d := by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hpsi]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    rw [← mul_sub]
    have hdiff : (N : ℝ) / d - ((N / d : ℕ) : ℝ) ≤ 1 := by
      have hlt : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
        rw [← Nat.floor_div_eq_div (K := ℝ)]
        exact Nat.lt_floor_add_one _
      linarith
    calc Λ d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))
        ≤ Λ d * 1 := mul_le_mul_of_nonneg_left hdiff vonMangoldt_nonneg
      _ = Λ d := mul_one _
  have hpsi_le : Chebyshev.psi N ≤ (Real.log 4 + 4) * N :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have hlog_ge := sum_log_ge_mul_log_sub N hN
  have hlog_le := sum_log_le_mul_log N
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · have h1 : (N : ℝ) * (Real.log N - 1) ≤ (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, Λ m / (m : ℝ)) := by linarith
    have h2 : Real.log N - 1 ≤ (∑ m ∈ Finset.Icc 1 N, Λ m / (m : ℝ)) := le_of_mul_le_mul_left h1 hN_pos
    linarith
  · have h1 : (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, Λ m / (m : ℝ)) ≤ (N : ℝ) * (Real.log N + (Real.log 4 + 4)) := by linarith
    have h2 : (∑ m ∈ Finset.Icc 1 N, Λ m / (m : ℝ)) ≤ Real.log N + (Real.log 4 + 4) := le_of_mul_le_mul_left h1 hN_pos
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/erdos-684.lean#L12-L17 (via LTS Wiki)
lemma dvd_choose_of_mod_lt {n k p : ℕ} (hp : p.Prime) (h : n % p < k % p) :
    p ∣ n.choose k := by
  have : Fact p.Prime := Fact.mk hp
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at h1
  exact (Nat.modEq_zero_iff_dvd).1 h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a003016.R1.lean#L257-L289 (via LTS Wiki)
theorem choose_mod_primePower_lt {p r k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkr : k ≤ r) :
    r % (p ^ (r.choose k).factorization p) < k := by
  let e := (r.choose k).factorization p
  change r % p ^ e < k
  by_cases he : e = 0
  · simpa [he, Nat.mod_one] using hk
  let S := {j ∈ Ico 1 (Nat.log p r + 1) | p ^ j ≤ k % p ^ j + (r - k) % p ^ j}
  have hcard : S.card = e := (Nat.factorization_choose hp hkr (Nat.lt_add_one _)).symm
  obtain ⟨j, hj, hej⟩ : ∃ j ∈ S, e ≤ j := by
    by_contra! h
    have hsub : S ⊆ Ico 1 e := by
      intro a ha
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp ha).1).1, h a ha⟩
    have hcount := card_le_card hsub
    rw [hcard, Nat.card_Ico] at hcount
    omega
  let Q := p ^ j
  have hcarry : Q ≤ k % Q + (r - k) % Q := (mem_filter.mp hj).2
  have hQpos : 0 < Q := pow_pos hp.pos _
  have hklt := Nat.mod_lt k hQpos
  have hdifflt := Nat.mod_lt (r - k) hQpos
  have hmod : r % Q < k := by
    have hadd : k + (r - k) = r := by omega
    have hrem : r % Q = k % Q + (r - k) % Q - Q := calc
      r % Q = (k + (r - k)) % Q := congrArg (fun x : ℕ => x % Q) hadd.symm
      _ = (k % Q + (r - k) % Q) % Q := Nat.add_mod _ _ _
      _ = k % Q + (r - k) % Q - Q := by
        rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt (by omega)]
    have hkbound := Nat.mod_le k Q
    omega
  have hdiv : p ^ e ∣ Q := pow_dvd_pow _ hej
  rw [← Nat.mod_mod_of_dvd r hdiv]
  exact (Nat.mod_le _ _).trans_lt hmod

lemma hit_simple {n k p : ℕ} (hkn : k ≤ n) (hp : p.Prime) (hk : k < p)
    (h : n % p < k) (h2 : k ≤ n % (p ^ 2)) : (n.choose k).factorization p = 1 := by
  have hd := dvd_choose_of_mod_lt hp (show n % p < k % p by rwa [Nat.mod_eq_of_lt hk])
  have he := hp.factorization_pos_of_dvd (Nat.choose_ne_zero hkn) hd
  have hm := choose_mod_primePower_lt hp (Nat.zero_le _ |>.trans_lt h) hkn
  by_contra hne
  have hv : p ^ 2 ∣ p ^ (n.choose k).factorization p := pow_dvd_pow _ (by omega)
  rw [← Nat.mod_mod_of_dvd n hv] at h2
  exact (not_lt_of_ge (h2.trans (Nat.mod_le _ _))) hm

/-- A version for any subset of primes in (k,n]. -/
lemma log_interval_subset (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ k < p ∧ p ≤ n) :
    ∑ p ∈ S, log p / p ≤ log n - log k + 32 := by
  have hn := mertens_first_bound n (hk.trans_le hkn)
  have hl := mertens_first_bound k hk
  have hs : Icc 1 k ⊆ Icc 1 n := Icc_subset_Icc le_rfl hkn
  calc
    _ = ∑ p ∈ S, Λ p / (p : ℝ) := by
      refine sum_congr rfl fun p hp => ?_
      rw [vonMangoldt_apply_prime (hS p hp).1]
    _ ≤ ∑ p ∈ Icc 1 n \ Icc 1 k, Λ p / (p : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨_, hlp, hpn⟩ := hS p hp
        exact Finset.mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, hpn⟩,
          fun h => hlp.not_ge (mem_Icc.mp h).2⟩
      · exact fun _ _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [sum_sdiff_eq_sub hs]
      linarith [(abs_le.mp hn).2, (abs_le.mp hl).1, log_le_self (by norm_num : (0 : ℝ) ≤ 4)]

lemma log_interval (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ∑ p ∈ (Ioo k n).filter Nat.Prime, log p / p ≤ log n - log k + 32 := by
  refine log_interval_subset n k hk hkn _ fun p hp => ?_
  obtain ⟨h, hpr⟩ := mem_filter.mp hp
  exact ⟨hpr, (mem_Ioo.mp h).1, (mem_Ioo.mp h).2.le⟩

/-- A whole strip above k can be discarded unconditionally. Only its
expected contribution matters, since the actual contribution is nonnegative. -/
lemma lower_strip (n k : ℕ) (e η : ℝ) (he : 0 < e) (hη : 0 < η) (hn : 1 < (n : ℝ))
    (hk : 0 < k) (hl : (n : ℝ) ^ e < k)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ k < p ∧ p < n ∧ log p ≤ log k + η * log n) :
    -((k : ℝ) / e) * (η * log n + 32) ≤
      ∑ p ∈ S, ((if n % p < k then (1 : ℝ) else 0) - (k : ℝ) / p) * (log n - log p) := by
  have hk0 : 0 < (k : ℝ) := by positivity
  have hn0 := zero_lt_one.trans hn
  have hlk := log_le_log (by positivity) hl.le
  rw [log_rpow hn0] at hlk
  have hmass : ∑ p ∈ S, log p / p ≤ η * log n + 32 := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]
      have := log_pos hn
      positivity
    let m := S.max' h
    obtain ⟨_, hm, _, hm'⟩ := hS m (S.max'_mem h)
    have hu := log_interval_subset m k hk hm.le S
      (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, le_max' S p hp⟩)
    linarith
  calc
    _ ≤ -((k : ℝ) / e) * ∑ p ∈ S, log p / p :=
      mul_le_mul_of_nonpos_left hmass (neg_nonpos.mpr (by positivity))
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hpr, hkp, hpn, _⟩ := hS p hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp1 := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hpr.one_lt.le)
      have hp2 := hlk.trans (log_le_log hk0 (show (k : ℝ) ≤ p by exact_mod_cast hkp.le))
      have hp3 := log_le_log hp0 (show (p : ℝ) ≤ n by exact_mod_cast hpn.le)
      have hbudget : (k : ℝ) / p * log n ≤ (k : ℝ) / e * (log p / p) := by
        field_simp
        rwa [mul_comm] at hp2
      have hnn := mul_nonneg (show 0 ≤ (k : ℝ) / p by positivity) hp1
      split_ifs <;> linarith only [hbudget, hnn, hp3]

/-- We need the estimate only along a sequence of positive cutoffs
tending to zero. The two endpoints can use the same cutoff. -/
lemma restore_strip (h : H1) (e a τ : ℝ) (he : 0 < e) (he1 : e < 1)
    (ha : 0 < a) (ht : 0 < τ) :
    ∃ η ∈ Set.Ioc 0 a, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      (n : ℝ) ^ e < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - e) →
        -τ * k * log n ≤
          ∑ p ∈ ((Ioo k n).filter Nat.Prime).filter (fun p : ℕ => log p ≤ (1 - η) * log n),
            ((if n % p < k then (1 : ℝ) else 0) - (k : ℝ) / p) * (log n - log p) := by
  let r := min a (τ * e / 4)
  have hr : 0 < r := lt_min ha (by positivity)
  have hr' : r ≤ τ * e / 4 := min_le_right _ _
  obtain ⟨η, ⟨hη, hηr⟩, hdisc⟩ := h e he r hr
  refine ⟨η, ⟨hη, hηr.trans (min_le_left _ _)⟩, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 32 / r ≤ log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (32 / r))
  filter_upwards [hdisc, hlog, eventually_ge_atTop 2] with n hd hl hn
  intro k hk hk'
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hln := log_pos hn1
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  let P := ((Ioo k n).filter Nat.Prime).filter (fun p : ℕ => log p ≤ (1 - η) * log n)
  let R := fun p : ℕ => log k + η * log n < log p
  let F := fun p : ℕ =>
    ((if n % p < k then (1 : ℝ) else 0) - (k : ℝ) / p) * (log n - log p)
  have hlow : -((k : ℝ) / e) * (η * log n + 32) ≤ ∑ p ∈ P.filter (fun p => ¬R p), F p := by
    refine lower_strip n k e η he hη hn1 (Nat.cast_pos.mp hk0) hk _ ?_
    intro p hp
    obtain ⟨hp', hlp⟩ := mem_filter.mp hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp (mem_filter.mp hp').1
    exact ⟨hpr, (mem_Ioo.mp hi).1, (mem_Ioo.mp hi).2, le_of_not_gt hlp⟩
  have hmid : -r * k * log n ≤ ∑ p ∈ P.filter R, F p := hd k hk hk'
  have herr : η * log n + 32 ≤ τ * e / 2 * log n := by
    linarith only [(div_le_iff₀ hr).mp hl, mul_le_mul_of_nonneg_right hr' hln.le,
      mul_le_mul_of_nonneg_right hηr hln.le]
  have h1 : (k : ℝ) / e * (η * log n + 32) ≤ τ / 2 * k * log n := by
    refine (mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ (k : ℝ) / e)).trans_eq ?_
    field_simp
  have h2 : r * k * log n ≤ τ / 2 * k * log n := by
    have hh : r ≤ τ / 2 := by nlinarith
    gcongr
  rw [← sum_filter_add_sum_filter_not P R F]
  linarith only [h1, h2, hlow, hmid]

lemma ratio_pow_le_choose (n k : ℕ) (hkn : k ≤ n) :
    ((n : ℝ) / k) ^ k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hnk : k ≤ n := by omega
      have hstep : (((n + 1 : ℕ) : ℝ) / (↑(k + 1 : ℕ) : ℝ)) ^ k ≤ n.choose k := by
        by_cases h : k = 0
        · simp [h]
        refine le_trans (pow_le_pow_left₀ (by positivity) ?_ k) (ih n hnk)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        linarith [show (k : ℝ) ≤ n by exact_mod_cast hnk]
      rw [pow_succ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      calc
        _ ≤ (n.choose k : ℝ) * ↑(n + 1) := by gcongr
        _ = _ := by rw [mul_comm]; exact_mod_cast Nat.add_one_mul_choose_eq n k

lemma log_choose_lower (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (k : ℝ) * (log n - log k) ≤ log (n.choose k) := by
  have hn := hk.trans_le hkn
  have h := log_le_log (by positivity) (ratio_pow_le_choose n k hkn)
  rwa [log_pow, log_div (by positivity) (by positivity)] at h

/-- For a fixed positive cofactor a, the values a*p² with p > k are
more than k apart. Hence a square hit determines p from the cofactor. -/
lemma square_cofactor_strict {n k p q : ℕ} (hkp : k < p) (hpq : p < q)
    (hp : n % (p ^ 2) < k) (hq : n % (q ^ 2) < k) (hkn : k ≤ n) :
    n / q ^ 2 < n / p ^ 2 := by
  have hd := Nat.div_add_mod n (q ^ 2)
  have ha : 1 ≤ n / q ^ 2 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h), mul_zero] at hd
    omega
  have hgap : p ^ 2 + k ≤ q ^ 2 := by
    nlinarith [Nat.pow_le_pow_left (show p + 1 ≤ q from hpq) 2]
  by_contra! h
  have hh : p ^ 2 * (n / p ^ 2) + k ≤ q ^ 2 * (n / q ^ 2) := calc
    _ ≤ p ^ 2 * (n / q ^ 2) + k * (n / q ^ 2) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.le_mul_of_pos_right _ ha)
    _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ hgap
  have hlt := Nat.add_lt_add_left hp (p ^ 2 * (n / p ^ 2))
  rw [Nat.div_add_mod] at hlt
  exact (not_lt_of_ge (hh.trans (Nat.mul_div_le _ _))) hlt

/-- For two square hits at p and p+d, let b be the drop in cofactor.
After subtracting the two division identities the error is less than k. -/
lemma gap_estimate {n p d k b : ℕ} (hkp : k < p) (hd : 0 < d) (hkn : k ≤ n)
    (hp : n % (p ^ 2) < k) (hq : n % ((p+d) ^ 2) < k)
    (hb : b = n / p ^ 2 - n / (p+d) ^ 2) :
    0 < b ∧ b * p ^ 2 < n / (p+d) ^ 2 * (2*p*d+d^2) + k ∧
      n / (p+d) ^ 2 * (2*p*d+d^2) < b * p ^ 2 + k := by
  have hs := square_cofactor_strict hkp (show p < p+d by omega) hp hq hkn
  have he : b + n / (p+d) ^ 2 = n / p ^ 2 := hb.symm ▸ Nat.sub_add_cancel hs.le
  have hh := Nat.div_add_mod n (p ^ 2)
  rw [← he] at hh
  have heq : b * p ^ 2 + n % (p ^ 2) =
      n / (p+d) ^ 2 * (2*p*d+d^2) + n % ((p+d) ^ 2) := by
    linarith only [hh, Nat.div_add_mod n ((p+d) ^ 2)]
  exact ⟨hb.symm ▸ Nat.sub_pos_of_lt hs,
    (Nat.le_add_right _ _).trans_lt (heq.trans_lt (Nat.add_lt_add_left hq _)),
    (Nat.le_add_right _ _).trans_lt (heq.symm.trans_lt (Nat.add_lt_add_left hp _))⟩

/-- An ordered pair of square hits above 2k is determined by the two
positive gaps d and b. Multiply the estimates by q and p respectively
and use that (2pd+d²)/p is decreasing. -/
lemma gaps_unique {n p q d k b : ℕ} (hkp : 2*k < p) (hpq : p < q)
    (hd : 0 < d) (hkn : k ≤ n)
    (hp : n % (p ^ 2) < k) (hp' : n % ((p+d) ^ 2) < k)
    (hq : n % (q ^ 2) < k) (hq' : n % ((q+d) ^ 2) < k)
    (hb : b = n / p ^ 2 - n / (p+d) ^ 2)
    (hc : b = n / q ^ 2 - n / (q+d) ^ 2) : False := by
  obtain ⟨hb0, _, h1⟩ := gap_estimate (by omega) hd hkn hp hp' hb
  obtain ⟨_, h2, _⟩ := gap_estimate (by omega) hd hkn hq hq' hc
  have h3 : n / (q+d) ^ 2 * (2*q*d+d^2) * p ≤ n / (p+d) ^ 2 * (2*p*d+d^2) * q := by
    rw [mul_assoc, mul_assoc (n / (p+d)^2)]
    apply Nat.mul_le_mul
    · exact (square_cofactor_strict (by omega) (by omega) hp' hq' hkn).le
    · nlinarith only [Nat.mul_le_mul_right (d^2) hpq.le]
  have h4 : k * p + k * q ≤ b * p * q * (q - p) := calc
    _ ≤ 2*k*q := by nlinarith only [Nat.mul_le_mul_left k hpq.le]
    _ ≤ p*q := Nat.mul_le_mul_right _ hkp.le
    _ ≤ b*p*q := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hb0
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hpq)
  rw [Nat.mul_sub, Nat.le_sub_iff_add_le (Nat.mul_le_mul_left _ hpq.le)] at h4
  linarith only [h3, h4, Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < q),
    Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < p)]

lemma gap_size {n p d k b : ℕ} (hkp : 2*k < p) (hd : 0 < d) (hkn : k ≤ n)
    (hp : n % (p ^ 2) < k) (hq : n % ((p+d) ^ 2) < k)
    (hb : b = n / p ^ 2 - n / (p+d) ^ 2) :
    b * p ^ 3 ≤ 6 * n * d := by
  obtain ⟨hb0, h1, _⟩ := gap_estimate (by omega) hd hkn hp hq hb
  have h2 : 2*k ≤ b * p ^ 2 := hkp.le.trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) p).trans (Nat.le_mul_of_pos_left _ hb0))
  have h3 : b * p ^ 2 ≤ 2 * (n / (p+d) ^ 2 * (2*p*d+d^2)) := by omega
  calc
    _ ≤ 2 * (n / (p+d) ^ 2 * (2*p*d+d^2)) * p := by
      rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ h3
    _ ≤ 6 * (n / (p+d) ^ 2 * (p+d)^2) * d := by
      generalize n / (p+d) ^ 2 = a
      ring_nf
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

lemma near_card (n k M D : ℕ) (A : Finset ℕ) (hkn : k ≤ n) (hM : 2*k ≤ M)
    (hA : ∀ p ∈ A, M < p ∧ n % (p^2) < k) :
    (A.filter (fun p => ∃ d ∈ Ioc 0 D, p+d ∈ A)).card * M ^ 3 ≤ 6*n*D^2 := by
  let T := A.filter (fun p => ∃ d ∈ Ioc 0 D, p+d ∈ A)
  have he : ∀ p ∈ T, ∃ d, (0 < d ∧ d ≤ D) ∧ p+d ∈ A := by
    intro p hp
    obtain ⟨d, hd, hx⟩ := (mem_filter.mp hp).2
    exact ⟨d, mem_Ioc.mp hd, hx⟩
  choose! d hd hx using he
  let b := fun p => n / p ^ 2 - n / (p + d p)^2
  have hh : ∀ p ∈ T, M < p ∧ n % (p^2) < k ∧ n % ((p+d p)^2) < k := by
    intro p hp
    obtain ⟨h, r⟩ := hA p (mem_filter.mp hp).1
    exact ⟨h, r, (hA _ (hx p hp)).2⟩
  have hun : ∀ p ∈ T, ∀ q ∈ T, d p = d q → b p = b q → ¬ p < q := by
    intro p hp q hq hde hbe hpq
    obtain ⟨h, r, r'⟩ := hh p hp
    obtain ⟨_, s, s'⟩ := hh q hq
    rw [← hde] at s'
    unfold b at hbe
    rw [← hde] at hbe
    exact gaps_unique (hM.trans_lt h) hpq (hd p hp).1 hkn r r' s s' rfl hbe
  by_cases hm : M = 0
  · simp [hm]
  have hc : T.card ≤ ((Ioc 0 D) ×ˢ (Ioc 0 (6*n*D / M^3))).card := by
    apply card_le_card_of_injOn (fun p => (d p, b p))
    · intro p hp
      obtain ⟨h, r, r'⟩ := hh p hp
      apply mem_product.mpr
      refine ⟨mem_Ioc.mpr (hd p hp), mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · exact Nat.sub_pos_of_lt (square_cofactor_strict (by omega) (by have := hd p hp; omega) r r' hkn)
      · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        exact (Nat.mul_le_mul_left (b p) (Nat.pow_le_pow_left h.le 3)).trans
          ((gap_size (hM.trans_lt h) (hd p hp).1 hkn r r' rfl).trans
            (Nat.mul_le_mul_left _ (hd p hp).2))
    · intro p hp q hq heq
      obtain ⟨h, h'⟩ := Prod.mk.inj heq
      exact le_antisymm (le_of_not_gt (hun q hq p hp h.symm h'.symm))
        (le_of_not_gt (hun p hp q hq h h'))
  simp only [card_product, Nat.card_Ioc, Nat.sub_zero] at hc
  calc
    _ ≤ D * (6*n*D / M^3) * M^3 := Nat.mul_le_mul_right _ hc
    _ ≤ D * (6*n*D) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by ring

/-- If there is no hit in the next D positions, assign this hit the D
positions ending at it. These blocks are disjoint. -/
lemma far_card (M D : ℕ) (A : Finset ℕ) (hD : D ≤ M)
    (hA : ∀ p ∈ A, M < p ∧ p ≤ 8*M) :
    (A.filter (fun p => ¬∃ d ∈ Ioc 0 D, p+d ∈ A)).card * D ≤ 8*M := by
  let T := A.filter (fun p => ¬∃ d ∈ Ioc 0 D, p+d ∈ A)
  have hsep : ∀ p ∈ T, ∀ q ∈ T, p < q → p + D < q := by
    intro p hp q hq hpq
    by_contra! h
    exact (mem_filter.mp hp).2 ⟨q-p, mem_Ioc.mpr ⟨by omega, by omega⟩,
      by rw [Nat.add_sub_of_le hpq.le]; exact (mem_filter.mp hq).1⟩
  have hc : (T ×ˢ range D).card ≤ (Ioc 0 (8*M)).card := by
    apply card_le_card_of_injOn (fun x => x.1 - x.2)
    · rintro ⟨p,i⟩ hx
      obtain ⟨hp, hi⟩ := mem_product.mp hx
      obtain ⟨h, h'⟩ := hA p (mem_filter.mp hp).1
      have := mem_range.mp hi
      exact mem_Ioc.mpr ⟨by dsimp at *; omega, by dsimp at *; omega⟩
    · rintro ⟨p,i⟩ hx ⟨q,j⟩ hy he
      simp only [mem_coe, mem_product, mem_range] at hx hy
      change p - i = q - j at he
      have h := (hA p (mem_filter.mp hx.1).1).1
      have h' := (hA q (mem_filter.mp hy.1).1).1
      have h1 := hsep p hx.1 q hy.1
      have h2 := hsep q hy.1 p hx.1
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  simpa only [card_product, card_range, Nat.card_Ioc, Nat.sub_zero] using hc

/-- On the band k*t³ < p ≤ k*(2t)³ use the gap threshold t⁴.
The two bounds give 6k/t and 8k/t, respectively. -/
lemma square_band (n k t : ℕ) (A : Finset ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (hn : n ≤ k ^ 4) (ht : 2 ≤ t)
    (hA : ∀ p ∈ A, k*t^3 < p ∧ p ≤ k*(2*t)^3 ∧ p < n ∧ n % (p^2) < k) :
    A.card * t ≤ 14*k := by
  let M := k*t^3
  let D := t^4
  have ht0 : 0 < t := by omega
  have hM : 2*k ≤ M := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left k (ht.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))
  have hh : ∀ p ∈ A, M < p ∧ p ≤ 8*M := by
    intro p hp
    obtain ⟨hl,hu,_⟩ := hA p hp
    exact ⟨hl, hu.trans_eq (by unfold M; ring)⟩
  rcases A.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [h]
  have htk : t ≤ k := by
    by_contra! h
    have hu := (hA p hp).2.2.1
    have hlt : k * t^3 < n := (hh p hp).1.trans hu
    exact hlt.not_ge (hn.trans (by rw [show k^4 = k*k^3 by ring]; gcongr))
  have hD : D ≤ M := by
    unfold D M
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ htk
  have h1 := near_card n k M D A hkn hM (fun x hx => ⟨(hh x hx).1, (hA x hx).2.2.2⟩)
  have h2 := far_card M D A hD hh
  let R := fun p : ℕ => ∃ d ∈ Ioc 0 D, p+d ∈ A
  have hnear : (A.filter R).card * t ≤ 6*k := by
    apply le_of_mul_le_mul_right _ (show 0 < k^3*t^8 by positivity)
    calc
      _ = (A.filter R).card * M^3 := by unfold M; ring
      _ ≤ 6*n*D^2 := h1
      _ ≤ 6*k^4*D^2 := by gcongr
      _ = _ := by unfold D; ring
  have hfar : (A.filter (fun p => ¬R p)).card * t ≤ 8*k := by
    apply le_of_mul_le_mul_right _ (show 0 < t^3 by positivity)
    calc
      _ = (A.filter (fun p => ¬R p)).card * D := by unfold D; ring
      _ ≤ 8*M := h2
      _ = _ := by unfold M; ring
  rw [← card_filter_add_card_filter_not (s := A) (p := R), add_mul]
  exact (Nat.add_le_add hnear hfar).trans_eq (by ring)

/-- Doubling t sums the geometric series of band estimates. -/
lemma square_tail (n k t : ℕ) (A : Finset ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (hn : n ≤ k ^ 4) (ht : 2 ≤ t)
    (hA : ∀ p ∈ A, k*t^3 < p ∧ p < n ∧ n % (p^2) < k) :
    A.card * t ≤ 28*k := by
  suffices ∀ r : ℕ, ∀ t : ℕ, 2 ≤ t → n ≤ t + r → ∀ S : Finset ℕ,
      (∀ p ∈ S, k*t^3 < p ∧ p < n ∧ n % (p^2) < k) →
        S.card * t ≤ 28*k from this n t ht (by omega) A hA
  intro r
  induction r with
  | zero =>
    intro u hu hnu S hS
    have hs : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hh := hS p hp
      have := (Nat.le_self_pow (by decide : 3 ≠ 0) u).trans
        (Nat.le_mul_of_pos_left _ hk)
      omega
    simp [hs]
  | succ r ih =>
    intro u hu hnu S hS
    let R := fun p : ℕ => p ≤ k*(2*u)^3
    have hl := square_band n k u (S.filter R) hk hkn hn hu (by
      intro p hp
      obtain ⟨h,hh⟩ := mem_filter.mp hp
      exact ⟨(hS p h).1,hh,(hS p h).2⟩)
    have hh := ih (2*u) (by omega) (by omega) (S.filter fun p => ¬R p) (by
      intro p hp
      obtain ⟨h,hh⟩ := mem_filter.mp hp
      exact ⟨lt_of_not_ge hh,(hS p h).2⟩)
    rw [← card_filter_add_card_filter_not (s := S) (p := R), add_mul]
    linarith only [hl, hh]

/-- Uniformly for k ≥ n^(1/4) the square hits cost o(k). The primes
below a fixed multiple of k are negligible by Chebyshev. -/
lemma square_count_large (ε τ : ℝ) (he : 0 < ε) (ht : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n : ℝ) ^ ε < (k : ℝ) → k ≤ n → n ≤ k ^ 4 →
      ((((Ioo k n).filter Nat.Prime).filter (fun p => n % (p ^ 2) < k)).card : ℝ)
        ≤ τ * k := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max (56 / τ) 2)
  have hc : (2 : ℝ) < C := (le_max_right _ _).trans_lt hC
  have hc' : 2 ≤ C := by exact_mod_cast hc.le
  have hc0 : (0 : ℝ) < C := by linarith
  filter_upwards [OMA.R_Erdos685_erdos_685_parts_i_R3.primeCounting_le_small ε (τ / 2 / C^3)
    he (by positivity)] with n hpi
  intro k hk hkn hn
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have hck : k ≤ k*C^3 := Nat.le_mul_of_pos_right _ (by positivity)
  have hu := hpi (k*C^3) (hk.le.trans (by exact_mod_cast hck))
  rw [Nat.cast_mul, Nat.cast_pow, mul_comm (k : ℝ), ← mul_assoc,
    div_mul_cancel₀ _ (by positivity)] at hu
  let B := ((Ioo k n).filter Nat.Prime).filter (fun p => n % (p ^ 2) < k)
  let R := fun p : ℕ => p ≤ k*C^3
  have hlo : (B.filter R).card ≤ Nat.primeCounting (k*C^3) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    obtain ⟨h, hl⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl, (mem_filter.mp (mem_filter.mp h).1).2⟩
  have hhi := square_tail n k C (B.filter fun p => ¬R p) (Nat.cast_pos.mp hk0) hkn hn hc' (by
    intro p hp
    obtain ⟨hb, hl⟩ := mem_filter.mp hp
    obtain ⟨h, hh⟩ := mem_filter.mp hb
    exact ⟨lt_of_not_ge hl, (mem_Ioo.mp (mem_filter.mp h).1).2, hh⟩)
  have htail : ((B.filter fun p => ¬R p).card : ℝ) ≤ τ / 2 * k := by
    apply le_of_mul_le_mul_right _ hc0
    have hh : ((B.filter fun p => ¬R p).card : ℝ) * C ≤ 28 * (k : ℝ) := by
      exact_mod_cast hhi
    have hx := (div_lt_iff₀ ht).mp ((le_max_left _ _).trans_lt hC)
    nlinarith only [hh, mul_le_mul_of_nonneg_right hx.le hk0.le]
  change (B.card : ℝ) ≤ _
  rw [← card_filter_add_card_filter_not (s := B) (p := R), Nat.cast_add]
  exact (add_le_add ((Nat.cast_le.mpr hlo).trans hu) htail).trans_eq (by ring)

lemma log_budget (n k : ℕ) (hn : 0 < n) (hkn : k ≤ n) (D : Finset ℕ)
    (hd : ∀ p ∈ D, p.Prime ∧ (n.choose k).factorization p = 1) :
    log (n.choose k) + ∑ p ∈ D, (log n - log p) ≤
      ((n.choose k).primeFactors.card : ℝ) * log n := by
  let m := n.choose k
  let f : ℕ → ℝ := fun p => (↑(p ^ m.factorization p : ℕ) : ℝ)
  have hm : m ≠ 0 := Nat.choose_ne_zero hkn
  have hf : ∀ p ∈ m.primeFactors, 0 < f p := by
    intro p hp
    have := (Nat.mem_primeFactors.mp hp).1.pos
    unfold f
    positivity
  have hprod : ∑ p ∈ m.primeFactors, log (f p) = log m := by
    rw [← log_prod (fun p hp => (hf p hp).ne')]
    unfold f
    rw [← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hm]
  have hsub : D ⊆ m.primeFactors := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact (hd p hp).2.trans_ne one_ne_zero
  have hsum : ∑ p ∈ D, (log n - log p) ≤
      ∑ p ∈ m.primeFactors, (log n - log (f p)) := by
    calc
      _ = ∑ p ∈ D, (log n - log (f p)) := by
        refine sum_congr rfl fun p hp => ?_
        simp [f, m, (hd p hp).2]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => sub_nonneg.mpr ?_
        apply log_le_log (hf p hp)
        exact Nat.cast_le.mpr (show p ^ m.factorization p ≤ n from Nat.pow_factorization_choose_le hn)
  conv_rhs at hsum => rw [sum_sub_distrib, hprod, sum_const, nsmul_eq_mul]
  exact (le_sub_iff_add_le'.mp hsum)

/-- For excluded primes, even a complete absence of hits costs at most η
times the predicted contribution. For retained primes the discrepancy
accounts exactly for the difference between the two weights. -/
lemma weight_bound (n k p : ℕ) (η : ℝ) (he : 0 < η) (hpn : p < n) (hp : p.Prime) :
    (1 - η) * k * (1 / (p : ℝ)) * log n +
      (if log p ≤ (1 - η) * log n then
        ((if n % p < k then (1 : ℝ) else 0) - (k : ℝ) / p) * (log n - log p)
       else 0) ≤
    (k : ℝ) * (log p / p) +
      (if n % p < k ∧ k ≤ n % (p ^ 2) then log n - log p else 0) +
      (if n % (p ^ 2) < k then log n else 0) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpl := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
  have hl := log_le_log hp0 (show (p : ℝ) ≤ n by exact_mod_cast hpn.le)
  have hn := hpl.trans hl
  have h0 : 0 ≤ η * ((k : ℝ) / p) * log n := by positivity
  simp only [div_eq_mul_inv] at h0 ⊢
  by_cases ht : log p ≤ (1 - η) * log n
  · rw [if_pos ht]
    split_ifs <;> first | omega | linarith only [h0, hn, hpl, hl]
  · have hb := mul_le_mul_of_nonneg_left (le_of_not_ge ht) (show 0 ≤ (k : ℝ) / p by positivity)
    simp only [div_eq_mul_inv] at hb
    rw [if_neg ht]
    split_ifs <;> linarith only [hb, hn, hl]

/-- Finite transfer. Each square hit is charged at most one unit, whatever
the multiplicity. There is no estimate on actual hits in the omitted tail. -/
lemma finite_transfer (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) (η : ℝ) (he : 0 < η) :
    (1 - η) * ((k : ℝ) * Erdos685.primeRecipSum k n) * log n +
        (∑ p ∈ ((Ioo k n).filter Nat.Prime).filter (fun p : ℕ => log p ≤ (1 - η) * log n),
          ((if n % p < k then (1 : ℝ) else 0) - (k : ℝ) / p) * (log n - log p)) ≤
      ((n.choose k).primeFactors.card : ℝ) * log n + 32 * k +
        ((((Ioo k n).filter Nat.Prime).filter (fun p => n % (p ^ 2) < k)).card : ℝ) * log n := by
  let P := (Ioo k n).filter Nat.Prime
  let D := P.filter (fun p => n % p < k ∧ k ≤ n % (p ^ 2))
  have hd : ∀ p ∈ D, p.Prime ∧ (n.choose k).factorization p = 1 := by
    intro p hp
    obtain ⟨hb, hh, hs⟩ := mem_filter.mp hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp hb
    exact ⟨hpr, hit_simple hkn hpr (mem_Ioo.mp hi).1 hh hs⟩
  have hb := log_budget n k (hk.trans_le hkn) hkn D hd
  have hmain : (k : ℝ) * (∑ p ∈ P, log p / p) + ∑ p ∈ D, (log n - log p) ≤
      ((n.choose k).primeFactors.card : ℝ) * log n + 32 * k := by
    have hu := mul_le_mul_of_nonneg_left (log_interval n k hk hkn) (Nat.cast_nonneg k (α := ℝ))
    unfold P
    linarith only [hu, hb, log_choose_lower n k hk hkn]
  have hw := sum_le_sum (s := P) (fun p hp =>
    weight_bound n k p η he (mem_Ioo.mp (mem_filter.mp hp).1).2 (mem_filter.mp hp).2)
  simp only [sum_add_distrib, ← sum_filter, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul] at hw
  rw [← mul_assoc (1 - η)]
  exact hw.trans (add_le_add hmain le_rfl)

open OMA.R_Erdos685_erdos_685_parts_i_R3 in
theorem main : H1 → H2 → OMA.R_Erdos685_erdos_685_parts_i_R3.H2 := by
  intro hdisc hsquare ε hε δ hδ
  let e := min ε (1 / 2)
  have he : 0 < e := lt_min hε (by norm_num)
  have he1 : e < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  let η := δ / 5
  let τ := η * (e / 8)
  have hη : 0 < η := by unfold η; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  have hlog : ∀ᶠ n : ℕ in atTop, 32 / τ ≤ log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (32 / τ))
  obtain ⟨u, ⟨hu, huη⟩, hmid⟩ := restore_strip hdisc e η τ he he1 hη hτ
  filter_upwards [hmid, hsquare e he τ hτ, square_count_large e τ he hτ,
    primeCounting_le_small e τ he hτ, primeRecipSum_ge e he he1, hlog,
    eventually_ge_atTop 2] with n hd hs hl hp hr hlogn hn
  intro k hk hk'
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hln := log_pos hn1
  have hlo : (n : ℝ) ^ e < k :=
    lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn1.le heε) hk
  have hhi : (k : ℝ) ≤ (n : ℝ) ^ (1 - e) :=
    hk'.trans (rpow_le_rpow_of_exponent_le hn1.le (by linarith))
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hlo
  have hk1 : 0 < k := Nat.cast_pos.mp hk0
  have hkn : k ≤ n := by
    exact_mod_cast hhi.trans (rpow_le_self_of_one_le hn1.le (by linarith))
  have hsq : ((((Ioo k n).filter Nat.Prime).filter (fun p => n % (p ^ 2) < k)).card : ℝ)
      ≤ τ * k := by
    rcases lt_or_ge (k ^ 4) n with h | h
    · exact hs k hlo h
    · exact hl k hlo hkn h
  have hsmall : (((n.choose k).primeFactors.filter (fun p => p ≤ k)).card : ℝ) ≤ τ * k :=
    (Nat.cast_le.mpr (small_card_le_primeCounting k n)).trans (hp k hlo.le)
  have hcost : τ * k ≤ η * ((k : ℝ) * Erdos685.primeRecipSum k n) := by
    unfold τ
    nlinarith only [mul_le_mul_of_nonneg_left (hr k hk1 hhi) (mul_pos hη hk0).le]
  have hconst : 32 * (k : ℝ) ≤ τ * k * log n := by
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hτ).mp hlogn) hk0.le]
  have hsplit := congrArg (Nat.cast : ℕ → ℝ) (card_split k n)
  rw [Nat.cast_add] at hsplit
  have hf := finite_transfer n k hk1 hkn u hu
  rw [← hsplit] at hf
  apply le_of_mul_le_mul_right _ hln
  have hc := mul_le_mul_of_nonneg_right hcost hln.le
  have hd' := hd k hlo hhi
  have hsq' := mul_le_mul_of_nonneg_right hsq hln.le
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hln.le
  have hr0 := (by positivity : 0 ≤ e / 8).trans (hr k hk1 hhi)
  have htail := mul_le_mul_of_nonneg_right huη (mul_nonneg (mul_nonneg hk0.le hr0) hln.le)
  unfold η at hc htail
  linarith only [hf, hd', hsq', hsmall', hc, hconst, htail]

end OMA.R_Erdos685_erdos_685_parts_i_R3_H2_R1
