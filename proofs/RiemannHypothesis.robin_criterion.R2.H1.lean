import OMAReductions.R_RiemannHypothesis_robin_criterion_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Proof of step H1 of reduction RiemannHypothesis.robin_criterion.R2
-- Credit: @bigdegenenergy

/-!
# Unconditional Robin inequality for odd integers > 5040

We prove `OMA.R_RiemannHypothesis_robin_criterion_R2.H1`, i.e., for every odd integer `n > 5040`,
$$\sigma_1(n) < e^{\gamma} n \log(\log n).$$

The proof proceeds completely elementarily without the Prime Number Theorem:
1. Euler product bound: $\sigma_1(n) \le n \prod_{p \mid n} \frac{p}{p - 1}$.
2. Splitting at any threshold $M \ge 2$:
   $$\prod_{p \mid n} \frac{p}{p - 1} \le \left(\prod_{\substack{3 \le p \le M \\ p \text{ prime}}} \frac{p}{p - 1}\right) \exp\!\left(\frac{\log n}{M \log(M + 1)}\right).$$
3. Lower bound $e^{\gamma} > \frac{7}{4}$ via `Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31`
   ($\gamma > H_{31} - 5 \log 2 > 0.5615$).
4. Five concrete split-at-$M$ intervals ($M \in \{15, 31, 63\}$) cover $8 \le \log n \le 128$.
5. For $\log n \ge 128$, Legendre's formula (`padicValNat_factorial`), Chebyshev's upper bound
   (`Chebyshev.theta_le_log4_mul_x`), and a discrete Abel summation induction starting at $K_0 = 63$
   yield $\prod_{3 \le p \le M} \frac{p}{p - 1} \cdot \exp\!\left(\frac{\log n}{M \log(M+1)}\right) < \frac{7}{4} \log(\log n)$
   for $M = \lfloor \log n \rfloor \ge 128$.
-/

namespace OMA.Proof_RiemannHypothesis_robin_criterion_R2_H1

open Real Finset
open scoped ArithmeticFunction.sigma Chebyshev

/- ### Section 1: Elementary real inequalities -/

private lemma exp_le_poly6 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 * 7 / 4320 := by
  have h := Real.exp_bound' h0 h1 (n := 6) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma log_two_pow (k : ℕ) : log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private lemma log_ge_div_four_mul_log_two {p s : ℕ} (hp : 0 < p) (h : 2 ^ s ≤ p ^ 4) :
    (s : ℝ) / 4 * log 2 ≤ log (p : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : ((2 : ℝ) ^ s) ≤ (p : ℝ) ^ 4 := by exact_mod_cast h
  have h2 : log ((2 : ℝ) ^ s) ≤ log ((p : ℝ) ^ 4) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  norm_num at h2
  linarith

private lemma harmonic_31_eq : harmonic 31 = 290774257297357 / 72201776446800 := by
  norm_num [harmonic, Finset.sum_range_succ]

private lemma exp_eulerMascheroni_gt : (7 : ℝ) / 4 < exp eulerMascheroniConstant := by
  have hseq : eulerMascheroniSeq 31 < eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31
  rw [Real.eulerMascheroniSeq] at hseq
  have hH : ((harmonic 31 : ℚ) : ℝ) = 290774257297357 / 72201776446800 := by
    rw [harmonic_31_eq]
    norm_num
  have hlog32 : log ((31 : ℝ) + 1) = 5 * log 2 := by
    have h32 : (31 : ℝ) + 1 = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    norm_num
  have hgamma : (5615 : ℝ) / 10000 < eulerMascheroniConstant := by
    have hlt := Real.log_two_lt_d9
    rw [hH] at hseq
    push_cast at hseq
    rw [hlog32] at hseq
    linarith
  have htaylor : ∑ i ∈ range 5, ((5615 : ℝ) / 10000) ^ i / (i.factorial : ℝ) ≤
      exp ((5615 : ℝ) / 10000) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have hval : (7 : ℝ) / 4 <
      ∑ i ∈ range 5, ((5615 : ℝ) / 10000) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  exact hval.trans_le (htaylor.trans (Real.exp_le_exp.mpr hgamma.le))

private lemma log_factorial_le (k : ℕ) (hk : 1 ≤ k) :
    log ((k.factorial : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * log (k : ℝ) - (k : ℝ) + 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hstep : log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hstep
    have hmul : ((m : ℝ) + 1) * (log (m : ℝ) - log ((m : ℝ) + 1)) ≤
        ((m : ℝ) + 1) * ((m : ℝ) / ((m : ℝ) + 1) - 1) :=
      mul_le_mul_of_nonneg_left hstep hm1_pos.le
    have hrhs : ((m : ℝ) + 1) * ((m : ℝ) / ((m : ℝ) + 1) - 1) = -1 := by
      field_simp
      ring
    rw [hrhs] at hmul
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    linarith

/- ### Section 2: Euler product bound and threshold splitting -/

private lemma prod_le_prod_of_subset_of_one_le_real {s t : Finset ℕ} {f : ℕ → ℝ}
    (h : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x :=
    Finset.one_le_prod (fun x hx => hf x (Finset.mem_sdiff.mp hx).1)
  have h2 : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg (fun x hx => by linarith [hf x (h hx)])
  nlinarith

private lemma sigma_one_le_mul_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (σ 1 n : ℝ) ≤ (n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  push_cast
  have hprod_eq : ((n : ℕ) : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h.symm
  rw [hprod_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hgeom : (∑ i ∈ range (n.factorization p + 1), (p : ℝ) ^ i) * ((p : ℝ) - 1) =
      (p : ℝ) ^ (n.factorization p + 1) - 1 := by
    have h := geom_sum_mul (p : ℝ) (n.factorization p + 1)
    simpa [mul_one] using h
  have hle : (∑ i ∈ range (n.factorization p + 1), (p : ℝ) ^ i) * ((p : ℝ) - 1) ≤
      (p : ℝ) ^ (n.factorization p) * (p : ℝ) := by
    rw [hgeom, pow_succ]
    linarith
  have hdiv := (le_div_iff₀ hp1_pos).mpr hle
  simpa [mul_div_assoc] using hdiv

private def oddPrimesLE (k : ℕ) : Finset ℕ := (Nat.primesLE k).erase 2

private lemma mem_oddPrimesLE {k p : ℕ} :
    p ∈ oddPrimesLE k ↔ p ≠ 2 ∧ p ≤ k ∧ p.Prime := by
  simp [oddPrimesLE, Nat.mem_primesLE]

private lemma oddPrimesLE_succ {k : ℕ} (hk : 2 ≤ k) :
    oddPrimesLE (k + 1) =
      if (k + 1).Prime then insert (k + 1) (oddPrimesLE k) else oddPrimesLE k := by
  ext p
  by_cases hpr : (k + 1).Prime
  · simp only [mem_oddPrimesLE, if_pos hpr, Finset.mem_insert]
    constructor
    · rintro ⟨hp2, hle, hp⟩
      by_cases heq : p = k + 1
      · exact Or.inl heq
      · exact Or.inr ⟨hp2, by omega, hp⟩
    · rintro (rfl | ⟨hp2, hle, hp⟩)
      · exact ⟨by omega, le_rfl, hpr⟩
      · exact ⟨hp2, by omega, hp⟩
  · simp only [mem_oddPrimesLE, if_neg hpr]
    constructor
    · rintro ⟨hp2, hle, hp⟩
      have hne : p ≠ k + 1 := fun h => hpr (h ▸ hp)
      exact ⟨hp2, by omega, hp⟩
    · rintro ⟨hp2, hle, hp⟩
      exact ⟨hp2, by omega, hp⟩

private lemma prod_primeFactors_split {n M : ℕ} (hn : n ≠ 0) (hodd : Odd n) (hM : 2 ≤ M) :
    ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
      (∏ p ∈ oddPrimesLE M, (p : ℝ) / ((p : ℝ) - 1)) *
        exp (log (n : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1))) := by
  have hsplit :=
    (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ M)
      (fun p => (p : ℝ) / ((p : ℝ) - 1))).symm
  rw [hsplit]
  have hsmall_sub : n.primeFactors.filter (fun p => p ≤ M) ⊆ oddPrimesLE M := by
    intro p hp
    simp only [Finset.mem_filter, mem_oddPrimesLE] at hp ⊢
    refine ⟨?_, hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    intro hp2
    subst hp2
    have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors hp.1
    rcases hodd with ⟨k, rfl⟩
    omega
  have hge1 : ∀ p ∈ oddPrimesLE M, (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hp_prime : p.Prime := (mem_oddPrimesLE.mp hp).2.2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    rw [one_le_div (by linarith)]
    linarith
  have hsmall :
      ∏ p ∈ n.primeFactors.filter (fun p => p ≤ M), (p : ℝ) / ((p : ℝ) - 1) ≤
        ∏ p ∈ oddPrimesLE M, (p : ℝ) / ((p : ℝ) - 1) :=
    prod_le_prod_of_subset_of_one_le_real hsmall_sub hge1
  have hbig_eq :
      ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), (p : ℝ) / ((p : ℝ) - 1) =
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), (1 + 1 / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hbig_exp :
      ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), (p : ℝ) / ((p : ℝ) - 1) ≤
        exp (∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), 1 / ((p : ℝ) - 1)) := by
    rw [hbig_eq]
    have := Real.prod_one_add_le_exp_sum (n.primeFactors.filter (fun p => ¬ p ≤ M))
      (f := fun p => if p ≥ 2 then 1 / ((p : ℝ) - 1) else 0) (fun p => by
        split_ifs with h
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast h
          exact div_nonneg zero_le_one (by linarith)
        · exact le_rfl)
    refine le_trans ?_ (le_trans this ?_)
    · refine le_of_eq (Finset.prod_congr rfl (fun p hp => ?_))
      have hp2 : p ≥ 2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      simp [hp2]
    · refine Real.exp_le_exp.mpr (le_of_eq (Finset.sum_congr rfl (fun p hp => ?_)))
      have hp2 : p ≥ 2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      simp [hp2]
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM1_gt1 : (1 : ℝ) < (M : ℝ) + 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hlogM1_pos : 0 < log ((M : ℝ) + 1) := Real.log_pos hM1_gt1
  have hsum_le :
      ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), 1 / ((p : ℝ) - 1) ≤
        (∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), log (p : ℝ)) /
          ((M : ℝ) * log ((M : ℝ) + 1)) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hgt : M < p := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
    have hM1_le_p : (M : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
    have hM_le_p1 : (M : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have h1 : 1 / ((p : ℝ) - 1) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le hM_pos hM_le_p1
    have h2 : log ((M : ℝ) + 1) ≤ log (p : ℝ) :=
      Real.log_le_log (by linarith) hM1_le_p
    have h3 : 1 / (M : ℝ) ≤ log (p : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1)) := by
      rw [div_le_div_iff₀ hM_pos (mul_pos hM_pos hlogM1_pos)]
      nlinarith
    exact h1.trans h3
  have hprod_le_n :
      (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), p) ≤ n := by
    have h1 : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), p ≤
        ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      have hsub : n.primeFactors.filter (fun p => ¬ p ≤ M) ⊆ n.primeFactors :=
        Finset.filter_subset _ _
      calc ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), p
          ≤ ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), p ^ (n.factorization p) := by
            refine Finset.prod_le_prod' (fun p hp => ?_)
            have hmem : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
            have hpos : 1 ≤ n.factorization p :=
              Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by simpa using hmem))
            exact Nat.le_self_pow (by omega) p
        _ ≤ ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
            Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ =>
              Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
    have h2 : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
      have h := Nat.prod_factorization_pow_eq_self hn
      rwa [Finsupp.prod, Nat.support_factorization] at h
    exact h1.trans_eq h2
  have hlog_sum_le :
      ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), log (p : ℝ) ≤ log (n : ℝ) := by
    have hprod_ne : ∀ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), (p : ℝ) ≠ 0 := by
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
    rw [← Real.log_prod hprod_ne]
    have hpos : (0 : ℝ) < ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), (p : ℝ) :=
      Finset.prod_pos (fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
    have hle : (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), (p : ℝ)) ≤ (n : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hprod_le_n
    exact Real.log_le_log hpos hle
  have hbig :
      ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ M), (p : ℝ) / ((p : ℝ) - 1) ≤
        exp (log (n : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1))) := by
    refine hbig_exp.trans (Real.exp_le_exp.mpr (hsum_le.trans ?_))
    exact div_le_div_of_nonneg_right hlog_sum_le (mul_pos hM_pos hlogM1_pos).le
  refine mul_le_mul hsmall hbig ?_ ?_
  · exact Finset.prod_nonneg (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      exact div_nonneg (by linarith) (by linarith))
  · exact Finset.prod_nonneg (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_oddPrimesLE.mp hp).2.2.two_le
      exact div_nonneg (by linarith) (by linarith))

/- ### Section 3: Mertens' first upper bound and discrete Abel summation -/

private noncomputable def S (k : ℕ) : ℝ :=
  ∑ p ∈ oddPrimesLE k, log (p : ℝ) / (p : ℝ)

private noncomputable def T64 (k : ℕ) : ℝ :=
  ∑ p ∈ (oddPrimesLE k).filter (fun p => 64 ≤ p), 1 / (p : ℝ)

private noncomputable def C64 : ℝ :=
  (3 : ℝ) / 2 * log 2 - 1 + (6 * log 2 + 1) / 64

private lemma sum_primesLE_div_le (k : ℕ) (hk : 2 ≤ k) :
    ∑ p ∈ Nat.primesLE k, log (p : ℝ) / (p : ℝ) ≤
      log (k : ℝ) + 2 * log 2 - 1 + (log (k : ℝ) + 1) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hfac_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hsub : Nat.primesLE k ⊆ k.factorial.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors]
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hle : p ≤ k := Nat.le_of_mem_primesLE hp
    exact ⟨hpr, hpr.dvd_factorial.mpr hle, hfac_ne⟩
  have hpadic : ∀ p ∈ Nat.primesLE k, k / p ≤ k.factorial.factorization p := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hle : p ≤ k := Nat.le_of_mem_primesLE hp
    have : Fact p.Prime := ⟨hpr⟩
    rw [Nat.factorization_def _ hpr]
    have hleg := padicValNat_factorial (p := p) (n := k) (b := Nat.log p k + 1) (Nat.lt_succ_self _)
    rw [hleg]
    have h1_mem : 1 ∈ Finset.Ico 1 (Nat.log p k + 1) := by
      rw [Finset.mem_Ico]
      refine ⟨le_rfl, Nat.lt_succ_of_le ?_⟩
      exact Nat.le_log_of_pow_le hpr.one_lt (by simpa using hle)
    have hsingle := Finset.single_le_sum (f := fun i => k / p ^ i) (fun _ _ => Nat.zero_le _) h1_mem
    simpa using hsingle
  have hprod_le : ∏ p ∈ Nat.primesLE k, p ^ (k / p) ≤ k.factorial := by
    calc ∏ p ∈ Nat.primesLE k, p ^ (k / p)
        ≤ ∏ p ∈ Nat.primesLE k, p ^ (k.factorial.factorization p) :=
          Finset.prod_le_prod' (fun p hp =>
            Nat.pow_le_pow_right (Nat.prime_of_mem_primesLE hp).pos (hpadic p hp))
      _ ≤ ∏ p ∈ k.factorial.primeFactors, p ^ (k.factorial.factorization p) :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ =>
            Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
      _ = k.factorial := by
          have h := Nat.prod_factorization_pow_eq_self hfac_ne
          rwa [Finsupp.prod, Nat.support_factorization] at h
  have hlog_le :
      ∑ p ∈ Nat.primesLE k, ((k / p : ℕ) : ℝ) * log (p : ℝ) ≤ log ((k.factorial : ℕ) : ℝ) := by
    have hcast : (∏ p ∈ Nat.primesLE k, ((p : ℝ) ^ (k / p))) ≤ ((k.factorial : ℕ) : ℝ) := by
      exact_mod_cast hprod_le
    have hpos : (0 : ℝ) < ∏ p ∈ Nat.primesLE k, ((p : ℝ) ^ (k / p)) :=
      Finset.prod_pos (fun p hp =>
        pow_pos (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos) _)
    have hlog := Real.log_le_log hpos hcast
    rw [Real.log_prod (fun p hp =>
      pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero))] at hlog
    simpa [Real.log_pow] using hlog
  have hfloor :
      ∑ p ∈ Nat.primesLE k, ((k : ℝ) / (p : ℝ) - 1) * log (p : ℝ) ≤
        ∑ p ∈ Nat.primesLE k, ((k / p : ℕ) : ℝ) * log (p : ℝ) := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hlog_nonneg : 0 ≤ log (p : ℝ) := (Nat.Prime.log_pos hpr).le
    have hdiv_lt : (k : ℝ) / (p : ℝ) - 1 ≤ ((k / p : ℕ) : ℝ) := by
      have hdm : k < p * (k / p) + p := by
        have := Nat.div_add_mod k p
        have := Nat.mod_lt k hpr.pos
        omega
      have hdmR : (k : ℝ) < (p : ℝ) * ((k / p : ℕ) : ℝ) + (p : ℝ) := by exact_mod_cast hdm
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    exact mul_le_mul_of_nonneg_right hdiv_lt hlog_nonneg
  have hexpand :
      ∑ p ∈ Nat.primesLE k, ((k : ℝ) / (p : ℝ) - 1) * log (p : ℝ) =
        (k : ℝ) * (∑ p ∈ Nat.primesLE k, log (p : ℝ) / (p : ℝ)) - θ (k : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log k, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring
  have htheta : θ (k : ℝ) ≤ 2 * log 2 * (k : ℝ) := by
    have h1 := Chebyshev.theta_le_log4_mul_x (x := (k : ℝ)) hk_pos.le
    have h4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rwa [h4] at h1
  have hfac := log_factorial_le k (by omega)
  have hcomb : (k : ℝ) * (∑ p ∈ Nat.primesLE k, log (p : ℝ) / (p : ℝ)) ≤
      ((k : ℝ) + 1) * log (k : ℝ) - (k : ℝ) + 1 + 2 * log 2 * (k : ℝ) := by
    linarith [hfloor.trans hlog_le]
  have hdiv := (le_div_iff₀' hk_pos).mpr hcomb
  have hrhs_eq :
      (((k : ℝ) + 1) * log (k : ℝ) - (k : ℝ) + 1 + 2 * log 2 * (k : ℝ)) / (k : ℝ) =
        log (k : ℝ) + 2 * log 2 - 1 + (log (k : ℝ) + 1) / (k : ℝ) := by
    field_simp
    ring
  rwa [hrhs_eq] at hdiv

private lemma S_le_log_add_C64 {k : ℕ} (hk : 64 ≤ k) :
    S k ≤ log (k : ℝ) + C64 := by
  have hk2 : 2 ≤ k := by omega
  have h2mem : 2 ∈ Nat.primesLE k := by
    rw [Nat.mem_primesLE]
    exact ⟨hk2, Nat.prime_two⟩
  have hS : S k = (∑ p ∈ Nat.primesLE k, log (p : ℝ) / (p : ℝ)) - log 2 / 2 := by
    unfold S oddPrimesLE
    rw [Finset.sum_erase_eq_sub h2mem]
    norm_num
  have hsum := sum_primesLE_div_le k hk2
  have hfrac : (log (k : ℝ) + 1) / (k : ℝ) ≤ (6 * log 2 + 1) / 64 := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk64 : (64 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog64 : log (64 : ℝ) = 6 * log 2 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog_le : log ((k : ℝ) / 64) ≤ (k : ℝ) / 64 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hk_pos.ne' (by norm_num), hlog64] at hlog_le
    have hnum : log (k : ℝ) + 1 ≤ 6 * log 2 + (k : ℝ) / 64 := by linarith
    have h1 : (log (k : ℝ) + 1) / (k : ℝ) ≤ (6 * log 2 + (k : ℝ) / 64) / (k : ℝ) :=
      div_le_div_of_nonneg_right hnum hk_pos.le
    have h2 : (6 * log 2 + (k : ℝ) / 64) / (k : ℝ) = 6 * log 2 / (k : ℝ) + 1 / 64 := by
      field_simp
    have h3 : 6 * log 2 / (k : ℝ) ≤ 6 * log 2 / 64 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hk64
    linarith
  unfold C64
  linarith

private lemma S_succ {k : ℕ} (hk : 2 ≤ k) :
    S (k + 1) - S k = if (k + 1).Prime then log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) else 0 := by
  unfold S
  rw [oddPrimesLE_succ hk]
  split_ifs with hpr
  · have hnot : k + 1 ∉ oddPrimesLE k := by
      intro h
      have := (mem_oddPrimesLE.mp h).2.1
      omega
    rw [Finset.sum_insert hnot]
    ring
  · ring

private lemma T64_succ {k : ℕ} (hk : 63 ≤ k) :
    T64 (k + 1) - T64 k = if (k + 1).Prime then 1 / ((k + 1 : ℕ) : ℝ) else 0 := by
  unfold T64
  rw [oddPrimesLE_succ (by omega)]
  split_ifs with hpr
  · have hge64 : 64 ≤ k + 1 := by omega
    have hnot : k + 1 ∉ (oddPrimesLE k).filter (fun p => 64 ≤ p) := by
      intro h
      have := (mem_oddPrimesLE.mp (Finset.mem_filter.mp h).1).2.1
      omega
    rw [Finset.filter_insert, if_pos hge64, Finset.sum_insert hnot]
    ring
  · ring

private lemma T64_64 : T64 64 = 0 := by
  unfold T64
  have hempty : (oddPrimesLE 64).filter (fun p => 64 ≤ p) = ∅ := by
    ext p
    simp only [Finset.mem_filter, mem_oddPrimesLE, Finset.notMem_empty, iff_false, not_and]
    intro h hge
    have hp64 : p = 64 := by omega
    subst hp64
    exact absurd h.2.2 (by decide)
  rw [hempty, Finset.sum_empty]

private lemma S_64_eq_S_63 : S 64 = S 63 := by
  have h := S_succ (k := 63) (by omega)
  have hnp : ¬ (64 : ℕ).Prime := by decide
  simp [hnp] at h
  linarith

private lemma T64_abel_aux (M : ℕ) (hM : 64 ≤ M) :
    T64 M - (S M - C64) / log (M : ℝ) ≤
      (C64 - S 63) / log (64 : ℝ) + log (log (M : ℝ)) - log (log (64 : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [T64_64, S_64_eq_S_63]
    ring_nf
    exact le_rfl
  | succ m hm ih =>
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by
      have : (64 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hm1_gt1 : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hlogm_pos : 0 < log (m : ℝ) := Real.log_pos hm_gt1
    have hlogm1_pos : 0 < log ((m + 1 : ℕ) : ℝ) := Real.log_pos hm1_gt1
    have hlog_le : log (m : ℝ) ≤ log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hdiff_T : T64 (m + 1) - T64 m = (S (m + 1) - S m) / log ((m + 1 : ℕ) : ℝ) := by
      rw [T64_succ (by omega), S_succ (by omega)]
      split_ifs with hpr
      · field_simp [hlogm1_pos.ne']
      · simp
    have hdelta_lhs :
        (T64 (m + 1) - (S (m + 1) - C64) / log ((m + 1 : ℕ) : ℝ)) -
          (T64 m - (S m - C64) / log (m : ℝ)) =
        (S m - C64) * (1 / log (m : ℝ) - 1 / log ((m + 1 : ℕ) : ℝ)) := by
      rw [show T64 (m + 1) - (S (m + 1) - C64) / log ((m + 1 : ℕ) : ℝ) -
          (T64 m - (S m - C64) / log (m : ℝ)) =
          (T64 (m + 1) - T64 m) - (S (m + 1) - C64) / log ((m + 1 : ℕ) : ℝ) +
          (S m - C64) / log (m : ℝ) by ring]
      rw [hdiff_T]
      ring
    have hinv_nonneg : 0 ≤ 1 / log (m : ℝ) - 1 / log ((m + 1 : ℕ) : ℝ) := by
      have := one_div_le_one_div_of_le hlogm_pos hlog_le
      linarith
    have hSm : S m - C64 ≤ log (m : ℝ) := by linarith [S_le_log_add_C64 hm]
    have hstep1 :
        (S m - C64) * (1 / log (m : ℝ) - 1 / log ((m + 1 : ℕ) : ℝ)) ≤
          1 - log (m : ℝ) / log ((m + 1 : ℕ) : ℝ) := by
      calc (S m - C64) * (1 / log (m : ℝ) - 1 / log ((m + 1 : ℕ) : ℝ))
          ≤ log (m : ℝ) * (1 / log (m : ℝ) - 1 / log ((m + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hSm hinv_nonneg
        _ = 1 - log (m : ℝ) / log ((m + 1 : ℕ) : ℝ) := by
            field_simp [hlogm_pos.ne', hlogm1_pos.ne']
    have hstep2 :
        1 - log (m : ℝ) / log ((m + 1 : ℕ) : ℝ) ≤
          log (log ((m + 1 : ℕ) : ℝ)) - log (log (m : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hlogm_pos hlogm1_pos)
      rw [Real.log_div hlogm_pos.ne' hlogm1_pos.ne'] at h
      linarith
    linarith [ih, hdelta_lhs, hstep1, hstep2]

private lemma T64_le {M : ℕ} (hM : 64 ≤ M) :
    T64 M ≤ 1 + (C64 - S 63) / (6 * log 2) + log (log (M : ℝ)) - log (6 * log 2) := by
  have h1 := T64_abel_aux M hM
  have hlog64 : log (64 : ℝ) = 6 * log 2 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlogM_pos : 0 < log (M : ℝ) := by
    apply Real.log_pos
    have : (64 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hSM : (S M - C64) / log (M : ℝ) ≤ 1 := by
    rw [div_le_one hlogM_pos]
    linarith [S_le_log_add_C64 hM]
  rw [hlog64] at h1
  linarith

private lemma sum_inv_sub_inv_le (M : ℕ) (hM : 64 ≤ M) :
    ∑ p ∈ (oddPrimesLE M).filter (fun p => 64 ≤ p), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤
      1 / 63 := by
  have htele :
      ∑ k ∈ Finset.Icc 64 M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / 63 - 1 / (M : ℝ) := by
    induction M, hM using Nat.le_induction with
    | base =>
      simp
      norm_num
    | succ m hm ih =>
      have hinsert : Finset.Icc 64 (m + 1) = insert (m + 1) (Finset.Icc 64 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 64 m := by simp
      rw [hinsert, Finset.sum_insert hnot, ih]
      push_cast
      ring
  have hsub : (oddPrimesLE M).filter (fun p => 64 ≤ p) ⊆ Finset.Icc 64 M := by
    intro p hp
    simp only [Finset.mem_filter, mem_oddPrimesLE, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2, hp.1.2.1⟩
  have h1 :
      ∑ p ∈ (oddPrimesLE M).filter (fun p => 64 ≤ p), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤
        ∑ k ∈ Finset.Icc 64 M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => ?_)
    have hk64 : (64 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hle : 1 / (k : ℝ) ≤ 1 / ((k : ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  linarith [h1, htele, (show (0 : ℝ) < 1 / (M : ℝ) by positivity)]

private lemma prod_oddPrimesLE_ge64_le {M : ℕ} (hM : 64 ≤ M) :
    ∏ p ∈ oddPrimesLE M, (p : ℝ) / ((p : ℝ) - 1) ≤
      ((∏ p ∈ oddPrimesLE 63, (p : ℝ) / ((p : ℝ) - 1)) / (6 * log 2)) *
        exp (1 + (C64 - S 63) / (6 * log 2) + 1 / 63) * log (M : ℝ) := by
  have hsplit :=
    (Finset.prod_filter_mul_prod_filter_not (oddPrimesLE M) (fun p => 64 ≤ p)
      (fun p => (p : ℝ) / ((p : ℝ) - 1))).symm
  have hle63 : (oddPrimesLE M).filter (fun p => ¬ 64 ≤ p) = oddPrimesLE 63 := by
    ext p
    simp only [Finset.mem_filter, mem_oddPrimesLE]
    exact ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ => ⟨h1, by omega, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨⟨h1, by omega, h3⟩, by omega⟩⟩
  rw [hsplit, hle63, mul_comm]
  have htail_eq :
      ∏ p ∈ (oddPrimesLE M).filter (fun p => 64 ≤ p), (p : ℝ) / ((p : ℝ) - 1) =
        ∏ p ∈ (oddPrimesLE M).filter (fun p => 64 ≤ p), (1 + 1 / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp64 : (64 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have htail_exp :
      ∏ p ∈ (oddPrimesLE M).filter (fun p => 64 ≤ p), (p : ℝ) / ((p : ℝ) - 1) ≤
        exp (∑ p ∈ (oddPrimesLE M).filter (fun p => 64 ≤ p), 1 / ((p : ℝ) - 1)) := by
    rw [htail_eq]
    have := Real.prod_one_add_le_exp_sum ((oddPrimesLE M).filter (fun p => 64 ≤ p))
      (f := fun p => if p ≥ 2 then 1 / ((p : ℝ) - 1) else 0) (fun p => by
        split_ifs with h
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast h
          exact div_nonneg zero_le_one (by linarith)
        · exact le_rfl)
    refine le_trans ?_ (le_trans this ?_)
    · refine le_of_eq (Finset.prod_congr rfl (fun p hp => ?_))
      have hp2 : p ≥ 2 := by have := (Finset.mem_filter.mp hp).2; omega
      simp [hp2]
    · refine Real.exp_le_exp.mpr (le_of_eq (Finset.sum_congr rfl (fun p hp => ?_)))
      have hp2 : p ≥ 2 := by have := (Finset.mem_filter.mp hp).2; omega
      simp [hp2]
  have hsum_split :
      ∑ p ∈ (oddPrimesLE M).filter (fun p => 64 ≤ p), 1 / ((p : ℝ) - 1) =
        T64 M +
          ∑ p ∈ (oddPrimesLE M).filter (fun p => 64 ≤ p), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    unfold T64
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => by ring)
  have hexp_bound :
      ∑ p ∈ (oddPrimesLE M).filter (fun p => 64 ≤ p), 1 / ((p : ℝ) - 1) ≤
        (1 + (C64 - S 63) / (6 * log 2) + 1 / 63) + (log (log (M : ℝ)) - log (6 * log 2)) := by
    linarith [hsum_split, T64_le hM, sum_inv_sub_inv_le M hM]
  have hlogM_pos : 0 < log (M : ℝ) := by
    apply Real.log_pos
    have : (64 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have h6log2_pos : 0 < 6 * log 2 := by positivity
  have hexp_rhs :
      exp ((1 + (C64 - S 63) / (6 * log 2) + 1 / 63) + (log (log (M : ℝ)) - log (6 * log 2))) =
        exp (1 + (C64 - S 63) / (6 * log 2) + 1 / 63) * (log (M : ℝ) / (6 * log 2)) := by
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hlogM_pos, Real.exp_log h6log2_pos]
  have htail_final :
      ∏ p ∈ (oddPrimesLE M).filter (fun p => 64 ≤ p), (p : ℝ) / ((p : ℝ) - 1) ≤
        exp (1 + (C64 - S 63) / (6 * log 2) + 1 / 63) * (log (M : ℝ) / (6 * log 2)) := by
    rw [← hexp_rhs]
    exact htail_exp.trans (Real.exp_le_exp.mpr hexp_bound)
  have hprod63_nonneg : 0 ≤ ∏ p ∈ oddPrimesLE 63, (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_oddPrimesLE.mp hp).2.2.two_le
      exact div_nonneg (by linarith) (by linarith))
  calc (∏ p ∈ oddPrimesLE 63, (p : ℝ) / ((p : ℝ) - 1)) *
          ∏ p ∈ (oddPrimesLE M).filter (fun p => 64 ≤ p), (p : ℝ) / ((p : ℝ) - 1)
      ≤ (∏ p ∈ oddPrimesLE 63, (p : ℝ) / ((p : ℝ) - 1)) *
          (exp (1 + (C64 - S 63) / (6 * log 2) + 1 / 63) * (log (M : ℝ) / (6 * log 2))) :=
        mul_le_mul_of_nonneg_left htail_final hprod63_nonneg
    _ = ((∏ p ∈ oddPrimesLE 63, (p : ℝ) / ((p : ℝ) - 1)) / (6 * log 2)) *
          exp (1 + (C64 - S 63) / (6 * log 2) + 1 / 63) * log (M : ℝ) := by
        ring

/- ### Section 4: Concrete computations for M = 15, 31, 63 -/

private lemma oddPrimesLE_15 :
    oddPrimesLE 15 = {3, 5, 7, 11, 13} := by
  decide

private lemma oddPrimesLE_31 :
    oddPrimesLE 31 = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31} := by
  decide

private lemma oddPrimesLE_63 :
    oddPrimesLE 63 = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} := by
  decide

private lemma prod_oddPrimesLE_15_le :
    ∏ p ∈ oddPrimesLE 15, (p : ℝ) / ((p : ℝ) - 1) ≤ (261 : ℝ) / 100 := by
  rw [oddPrimesLE_15]
  norm_num

private lemma prod_oddPrimesLE_31_le :
    ∏ p ∈ oddPrimesLE 31, (p : ℝ) / ((p : ℝ) - 1) ≤ (328 : ℝ) / 100 := by
  rw [oddPrimesLE_31]
  norm_num

private lemma prod_oddPrimesLE_63_le :
    ∏ p ∈ oddPrimesLE 63, (p : ℝ) / ((p : ℝ) - 1) ≤ (38 : ℝ) / 10 := by
  rw [oddPrimesLE_63]
  norm_num

private lemma S_63_ge : (2538 : ℝ) / 1000 ≤ S 63 := by
  unfold S
  rw [oddPrimesLE_63]
  have h3  : (6 : ℝ) / 4 * log 2 ≤ log (3 : ℝ)  := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h5  : (9 : ℝ) / 4 * log 2 ≤ log (5 : ℝ)  := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h7  : (11 : ℝ) / 4 * log 2 ≤ log (7 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h11 : (13 : ℝ) / 4 * log 2 ≤ log (11 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h13 : (14 : ℝ) / 4 * log 2 ≤ log (13 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h17 : (16 : ℝ) / 4 * log 2 ≤ log (17 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h19 : (16 : ℝ) / 4 * log 2 ≤ log (19 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h23 : (18 : ℝ) / 4 * log 2 ≤ log (23 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h29 : (19 : ℝ) / 4 * log 2 ≤ log (29 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h31 : (19 : ℝ) / 4 * log 2 ≤ log (31 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h37 : (20 : ℝ) / 4 * log 2 ≤ log (37 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h41 : (21 : ℝ) / 4 * log 2 ≤ log (41 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h43 : (21 : ℝ) / 4 * log 2 ≤ log (43 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h47 : (22 : ℝ) / 4 * log 2 ≤ log (47 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h53 : (22 : ℝ) / 4 * log 2 ≤ log (53 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h59 : (23 : ℝ) / 4 * log 2 ≤ log (59 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  have h61 : (23 : ℝ) / 4 * log 2 ≤ log (61 : ℝ) := log_ge_div_four_mul_log_two (by norm_num) (by norm_num)
  simp [Finset.sum_insert, Finset.sum_singleton]
  have hlog2 := Real.log_two_gt_d9
  linarith

/- ### Section 5: Interval and asymptotic bounds -/

private lemma prod_lt_of_interval {n M : ℕ} {L U q c_prod c_logL : ℝ}
    (hn : n ≠ 0) (hodd : Odd n) (hM : 2 ≤ M)
    (hL_pos : 0 < L) (hL_le : L ≤ log (n : ℝ)) (hU_ge : log (n : ℝ) ≤ U)
    (hprod : ∏ p ∈ oddPrimesLE M, (p : ℝ) / ((p : ℝ) - 1) ≤ c_prod)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (harg : U / ((M : ℝ) * log ((M : ℝ) + 1)) ≤ q)
    (hlogL : c_logL ≤ log L)
    (hnum : c_prod * (1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24 + q ^ 5 / 120 +
      q ^ 6 * 7 / 4320) < (7 : ℝ) / 4 * c_logL) :
    ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) < (7 : ℝ) / 4 * log (log (n : ℝ)) := by
  have hsplit := prod_primeFactors_split hn hodd hM
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlogM1_pos : 0 < log ((M : ℝ) + 1) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have htail_arg : log (n : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1)) ≤ q :=
    (div_le_div_of_nonneg_right hU_ge (mul_pos hM_pos hlogM1_pos).le).trans harg
  have hexp_le : exp (log (n : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1))) ≤
      1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24 + q ^ 5 / 120 + q ^ 6 * 7 / 4320 :=
    (Real.exp_le_exp.mpr htail_arg).trans (exp_le_poly6 hq0 hq1)
  have hprod_nonneg : 0 ≤ ∏ p ∈ oddPrimesLE M, (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_oddPrimesLE.mp hp).2.2.two_le
      exact div_nonneg (by linarith) (by linarith))
  have hc_prod_nonneg : 0 ≤ c_prod := hprod_nonneg.trans hprod
  have hlhs : ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
      c_prod * (1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24 + q ^ 5 / 120 + q ^ 6 * 7 / 4320) :=
    hsplit.trans (mul_le_mul hprod hexp_le (Real.exp_pos _).le hc_prod_nonneg)
  have hloglog : c_logL ≤ log (log (n : ℝ)) :=
    hlogL.trans (Real.log_le_log hL_pos hL_le)
  linarith

private lemma prod_lt_large {n : ℕ} (hn : n ≠ 0) (hodd : Odd n) (hlogn : (128 : ℝ) ≤ log (n : ℝ)) :
    ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) < (7 : ℝ) / 4 * log (log (n : ℝ)) := by
  set M : ℕ := Nat.floor (log (n : ℝ))
  have hM128 : 128 ≤ M := Nat.le_floor hlogn
  have hM64 : 64 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hM_le : (M : ℝ) ≤ log (n : ℝ) := Nat.floor_le (by linarith)
  have hlogn_lt : log (n : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one (log (n : ℝ))
  have hsplit := prod_primeFactors_split hn hodd hM2
  have hprodM := prod_oddPrimesLE_ge64_le hM64
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM_ge128 : (128 : ℝ) ≤ M := by exact_mod_cast hM128
  have hlogM_pos : 0 < log (M : ℝ) := Real.log_pos (by linarith)
  have hlogM1_ge : 7 * log 2 ≤ log ((M : ℝ) + 1) := by
    have h128 : log (128 : ℝ) = 7 * log 2 := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [← h128]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hlog2_lo := Real.log_two_gt_d9
  have hlog2_hi := Real.log_two_lt_d9
  have htail_le : log (n : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1)) ≤ 129 / (128 * (7 * log 2)) := by
    have h1 : log (n : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1)) ≤
        ((M : ℝ) + 1) / ((M : ℝ) * (7 * log 2)) := by
      refine (div_le_div_of_nonneg_right hlogn_lt.le (mul_pos hM_pos (by linarith)).le).trans ?_
      exact div_le_div_of_nonneg_left (by linarith) (mul_pos hM_pos (by positivity))
        (mul_le_mul_of_nonneg_left hlogM1_ge hM_pos.le)
    have h2 : ((M : ℝ) + 1) / (M : ℝ) ≤ 129 / 128 := by
      rw [div_le_div_iff₀ hM_pos (by norm_num)]
      linarith
    have h3 : ((M : ℝ) + 1) / ((M : ℝ) * (7 * log 2)) = (((M : ℝ) + 1) / (M : ℝ)) / (7 * log 2) := by
      ring
    have h4 : (129 : ℝ) / (128 * (7 * log 2)) = (129 / 128) / (7 * log 2) := by ring
    rw [h3] at h1
    rw [h4]
    exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
  have hC64_le : C64 ≤ (121 : ℝ) / 1000 := by
    unfold C64
    linarith
  have hS63_ge := S_63_ge
  have hdiff_neg : C64 - S 63 ≤ -(2417 : ℝ) / 1000 := by linarith
  have hdiv_le : (C64 - S 63) / (6 * log 2) ≤ (-(2417 : ℝ) / 1000) / (6 * 0.6931471808) := by
    have h1 : (C64 - S 63) / (6 * log 2) ≤ (-(2417 : ℝ) / 1000) / (6 * log 2) :=
      div_le_div_of_nonneg_right hdiff_neg (by positivity)
    have h2 : (-(2417 : ℝ) / 1000) / (6 * log 2) ≤ (-(2417 : ℝ) / 1000) / (6 * 0.6931471808) := by
      rw [show (-(2417 : ℝ) / 1000) / (6 * log 2) = -((2417 / 1000) / (6 * log 2)) by ring,
          show (-(2417 : ℝ) / 1000) / (6 * 0.6931471808) = -((2417 / 1000) / (6 * 0.6931471808)) by ring,
          neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact h1.trans h2
  have htail_num : (129 : ℝ) / (128 * (7 * log 2)) ≤ (129 : ℝ) / (128 * (7 * 0.6931471803)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have htot_exp :
      (1 + (C64 - S 63) / (6 * log 2) + 1 / 63) +
        log (n : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1)) ≤ (643 : ℝ) / 1000 := by
    have htail_comb := htail_le.trans htail_num
    linarith
  have hexp_le :
      exp (1 + (C64 - S 63) / (6 * log 2) + 1 / 63) *
        exp (log (n : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1))) ≤
      (1903 : ℝ) / 1000 := by
    rw [← Real.exp_add]
    have h1 := (Real.exp_le_exp.mpr htot_exp).trans (exp_le_poly6 (by norm_num) (by norm_num))
    linarith
  have hcoef :
      ((∏ p ∈ oddPrimesLE 63, (p : ℝ) / ((p : ℝ) - 1)) / (6 * log 2)) ≤
        (38 / 10) / (6 * 0.6931471803) := by
    have h1 := div_le_div_of_nonneg_right prod_oddPrimesLE_63_le (by positivity : (0 : ℝ) ≤ 6 * log 2)
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 38 / 10)
      (by norm_num : (0 : ℝ) < 6 * 0.6931471803) (by linarith : 6 * 0.6931471803 ≤ 6 * log 2)
    exact h1.trans h2
  have hcomb :
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
        ((38 / 10) / (6 * 0.6931471803)) * (1903 / 1000) * log (M : ℝ) := by
    calc ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
        ≤ (∏ p ∈ oddPrimesLE M, (p : ℝ) / ((p : ℝ) - 1)) *
            exp (log (n : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1))) := hsplit
      _ ≤ (((∏ p ∈ oddPrimesLE 63, (p : ℝ) / ((p : ℝ) - 1)) / (6 * log 2)) *
            exp (1 + (C64 - S 63) / (6 * log 2) + 1 / 63) * log (M : ℝ)) *
            exp (log (n : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hprodM (Real.exp_pos _).le
      _ = ((∏ p ∈ oddPrimesLE 63, (p : ℝ) / ((p : ℝ) - 1)) / (6 * log 2)) *
            (exp (1 + (C64 - S 63) / (6 * log 2) + 1 / 63) *
              exp (log (n : ℝ) / ((M : ℝ) * log ((M : ℝ) + 1)))) * log (M : ℝ) := by ring
      _ ≤ ((38 / 10) / (6 * 0.6931471803)) * (1903 / 1000) * log (M : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hlogM_pos.le
          exact mul_le_mul hcoef hexp_le
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by norm_num)
  have hlogM_le_loglogn : log (M : ℝ) ≤ log (log (n : ℝ)) :=
    Real.log_le_log hM_pos hM_le
  have hlt : ((38 / 10) / (6 * 0.6931471803)) * (1903 / 1000) < (7 : ℝ) / 4 := by norm_num
  have hloglogn_pos : 0 < log (log (n : ℝ)) := hlogM_pos.trans_le hlogM_le_loglogn
  nlinarith

private lemma robin_odd_prod_lt {n : ℕ} (hn : n > 5040) (hodd : Odd n) :
    ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) < (7 : ℝ) / 4 * log (log (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hlog2_lo := Real.log_two_gt_d9
  have hlogn_ge8 : (8 : ℝ) ≤ log (n : ℝ) := by
    have h1 : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4096 ≤ n by omega)
    have h2 : log (4096 : ℝ) ≤ log (n : ℝ) := Real.log_le_log (by norm_num) h1
    have h4096 : log (4096 : ℝ) = 12 * log 2 := by
      rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlog8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog12 : (7 : ℝ) / 2 * log 2 ≤ log (12 : ℝ) := by
    have h1 : (2 : ℝ) ^ (7 : ℕ) ≤ (12 : ℝ) ^ (2 : ℕ) := by norm_num
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    norm_num at h2
    linarith
  have hlog16 : log (16 : ℝ) = 4 * log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog32 : log (32 : ℝ) = 5 * log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog64 : log (64 : ℝ) = 6 * log 2 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
  by_cases h12 : log (n : ℝ) ≤ 12
  · refine prod_lt_of_interval hn0 hodd (M := 15) (L := 8) (U := 12) (q := 29 / 100)
      (c_prod := 261 / 100) (c_logL := 3 * 0.6931471803)
      (by norm_num) (by norm_num) hlogn_ge8 h12 prod_oddPrimesLE_15_le
      (by norm_num) (by norm_num) ?_ (by linarith) (by norm_num)
    push_cast
    have h16 : log ((15 : ℝ) + 1) = 4 * log 2 := by norm_num; exact hlog16
    rw [h16, div_le_iff₀ (by positivity)]
    linarith
  · have h12' : 12 < log (n : ℝ) := not_le.mp h12
    by_cases h16 : log (n : ℝ) ≤ 16
    · refine prod_lt_of_interval hn0 hodd (M := 31) (L := 12) (U := 16) (q := 15 / 100)
        (c_prod := 328 / 100) (c_logL := 7 / 2 * 0.6931471803)
        (by norm_num) (by norm_num) h12'.le h16 prod_oddPrimesLE_31_le
        (by norm_num) (by norm_num) ?_ (by linarith) (by norm_num)
      push_cast
      have h32 : log ((31 : ℝ) + 1) = 5 * log 2 := by norm_num; exact hlog32
      rw [h32, div_le_iff₀ (by positivity)]
      linarith
    · have h16' : 16 < log (n : ℝ) := not_le.mp h16
      by_cases h32 : log (n : ℝ) ≤ 32
      · refine prod_lt_of_interval hn0 hodd (M := 31) (L := 16) (U := 32) (q := 30 / 100)
          (c_prod := 328 / 100) (c_logL := 4 * 0.6931471803)
          (by norm_num) (by norm_num) h16'.le h32 prod_oddPrimesLE_31_le
          (by norm_num) (by norm_num) ?_ (by linarith) (by norm_num)
        push_cast
        have h32' : log ((31 : ℝ) + 1) = 5 * log 2 := by norm_num; exact hlog32
        rw [h32', div_le_iff₀ (by positivity)]
        linarith
      · have h32' : 32 < log (n : ℝ) := not_le.mp h32
        by_cases h64 : log (n : ℝ) ≤ 64
        · refine prod_lt_of_interval hn0 hodd (M := 63) (L := 32) (U := 64) (q := 25 / 100)
            (c_prod := 38 / 10) (c_logL := 5 * 0.6931471803)
            (by norm_num) (by norm_num) h32'.le h64 prod_oddPrimesLE_63_le
            (by norm_num) (by norm_num) ?_ (by linarith) (by norm_num)
          push_cast
          have h64' : log ((63 : ℝ) + 1) = 6 * log 2 := by norm_num; exact hlog64
          rw [h64', div_le_iff₀ (by positivity)]
          linarith
        · have h64' : 64 < log (n : ℝ) := not_le.mp h64
          by_cases h128 : log (n : ℝ) ≤ 128
          · refine prod_lt_of_interval hn0 hodd (M := 63) (L := 64) (U := 128) (q := 49 / 100)
              (c_prod := 38 / 10) (c_logL := 6 * 0.6931471803)
              (by norm_num) (by norm_num) h64'.le h128 prod_oddPrimesLE_63_le
              (by norm_num) (by norm_num) ?_ (by linarith) (by norm_num)
            push_cast
            have h64'' : log ((63 : ℝ) + 1) = 6 * log 2 := by norm_num; exact hlog64
            rw [h64'', div_le_iff₀ (by positivity)]
            linarith
          · exact prod_lt_large hn0 hodd (not_le.mp h128).le

end OMA.Proof_RiemannHypothesis_robin_criterion_R2_H1

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R2.H1 := by
  intro n hn hodd
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := by
    have := OMA.R_RiemannHypothesis_robin_criterion_R2.two_lt_log_log hn
    linarith
  have hsigma := OMA.Proof_RiemannHypothesis_robin_criterion_R2_H1.sigma_one_le_mul_prod_primeFactors hn0
  have hprod := OMA.Proof_RiemannHypothesis_robin_criterion_R2_H1.robin_odd_prod_lt hn hodd
  have hgamma := OMA.Proof_RiemannHypothesis_robin_criterion_R2_H1.exp_eulerMascheroni_gt
  have h1 : (n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) <
      (n : ℝ) * ((7 : ℝ) / 4 * Real.log (Real.log (n : ℝ))) :=
    mul_lt_mul_of_pos_left hprod hn_pos
  have h2 : (n : ℝ) * ((7 : ℝ) / 4 * Real.log (Real.log (n : ℝ))) <
      (Real.exp Real.eulerMascheroniConstant) * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    have hmul : (7 : ℝ) / 4 * ((n : ℝ) * Real.log (Real.log (n : ℝ))) <
        Real.exp Real.eulerMascheroniConstant * ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
      mul_lt_mul_of_pos_right hgamma (mul_pos hn_pos hloglog_pos)
    linarith
  exact hsigma.trans_lt (h1.trans h2)
