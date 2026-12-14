import FormalConjectures.ErdosProblems.«399»

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace OMA.E399

private noncomputable def chi (n : ℕ) : ℝ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)
private lemma chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by unfold chi; rw [Nat.cast_mul, map_mul, Int.cast_mul]
private lemma chi_eq (n : ℕ) : chi n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  unfold chi; rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> simp
private lemma chi_one : chi 1 = 1 := by simp [chi_eq]
private lemma chi_zero : chi 0 = 0 := by simp [chi_eq]

private noncomputable def X : ArithmeticFunction ℝ := ⟨chi, chi_zero⟩
private lemma X_apply (n : ℕ) : X n = chi n := rfl

private lemma pmul_X_mul (a b : ArithmeticFunction ℝ) : X.pmul (a * b) = X.pmul a * X.pmul b := by
  ext n; simp only [pmul_apply, mul_apply, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  change chi n * (a x.1 * b x.2) = chi x.1 * a x.1 * (chi x.2 * b x.2)
  rw [← (Nat.mem_divisorsAntidiagonal.1 hx).1, chi_mul]; ring

private noncomputable def f : ArithmeticFunction ℝ := X.pmul (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)

private lemma X_mul_f : X * f = (ζ : ArithmeticFunction ℝ) := by
  have h2 : X.pmul (1 : ArithmeticFunction ℝ) = 1 := by ext n; by_cases h : n = 1 <;> simp [h, X_apply, chi_one]
  unfold f; rw [← mul_assoc]; nth_rewrite 1 [(pmul_zeta X).symm]; rw [← pmul_X_mul, coe_zeta_mul_coe_moebius, h2, one_mul]

private lemma f_nonneg (n : ℕ) : 0 ≤ f n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have fm : f.IsMultiplicative := (IsMultiplicative.pmul ⟨chi_one, fun _ => chi_mul _ _⟩ isMultiplicative_moebius.intCast).mul isMultiplicative_zeta.natCast
  rw [fm.multiplicative_factorization f hn]
  refine prod_nonneg fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors (by simpa using hp)
  dsimp only; unfold f; rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
  rcases n.factorization p with _ | k
  · simp [X_apply, chi_one]
  · rw [sum_range_succ', sum_range_succ', sum_eq_zero fun i _ => by simp [pmul_apply, moebius_apply_prime_pow hpp]]
    simp [pmul_apply, X_apply, chi_one, moebius_apply_prime hpp]
    have : chi p ≤ 1 := by rw [chi_eq]; split_ifs <;> norm_num
    linarith

private noncomputable def F (N : ℕ) : ℝ := ∑ j ∈ Ioc 0 N, f j
private noncomputable def S (M : ℕ) : ℝ := ∑ e ∈ Ioc 0 M, X e

private lemma S_eq (M : ℕ) : S M = if M % 4 = 1 ∨ M % 4 = 2 then 1 else 0 := by
  induction M with
  | zero => simp [S]
  | succ M ih =>
    unfold S at *; rw [sum_Ioc_succ_top (Nat.zero_le _), ih]; change _ + chi (M + 1) = _
    rw [chi_eq]; split_ifs <;> first | omega | norm_num

private lemma F_le (N : ℕ) : F N ≤ 3 / 2 * N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [F]
    have h1 : (N : ℝ) = ∑ j ∈ Ioc 0 N, f j * S (N / j) := by
      have h := sum_Ioc_mul_eq_sum_sum f X N; rw [mul_comm, X_mul_f] at h
      have h3 : ∑ n ∈ Ioc 0 N, (ζ : ArithmeticFunction ℝ) n = (N : ℝ) := by simp only [natCoe_apply]; exact_mod_cast sum_Ioc_zeta N
      rw [← h3, h]; rfl
    have h3 : F N = F (N / 3) + ∑ j ∈ Ioc (N / 3) N, f j := by unfold F; rw [sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.div_le_self _ _)]
    have h4 : ∑ j ∈ Ioc (N / 3) N, f j ≤ ∑ j ∈ Ioc 0 N, f j * S (N / j) := by
      calc ∑ j ∈ Ioc (N / 3) N, f j = ∑ j ∈ Ioc (N / 3) N, f j * S (N / j) := sum_congr rfl fun j hj => by
            rw [mem_Ioc] at hj; have hj0 : 0 < j := by omega
            have ha := Nat.div_pos hj.2 hj0
            have hb : N / j < 3 := (Nat.div_lt_iff_lt_mul hj0).2 (by have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).1 hj.1; omega)
            rw [S_eq]; rcases (by omega : N / j = 1 ∨ N / j = 2) with h | h <;> simp [h]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le _)) fun j _ _ =>
            mul_nonneg (f_nonneg j) (by rw [S_eq]; split_ifs <;> norm_num)
    have hih := ih (N / 3) (Nat.div_lt_self hN (by norm_num))
    have hdiv : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := Nat.cast_div_le
    linarith

private noncomputable def hh : ArithmeticFunction ℝ := X.pmul Λ * (ζ : ArithmeticFunction ℝ)

private lemma pair_bound (n t : ℕ) (ht : 3 ≤ t) :
    Real.log ((t : ℝ) + 2) * F (n / (t + 2)) - Real.log t * F (n / t) ≤ 3 / 4 * n * (1 / ((t : ℝ) - 1) - 1 / ((t : ℝ) + 3)) := by
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hF1 : F (n / (t + 2)) ≤ F (n / t) := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.div_le_div_left (by omega) (by omega))) fun j _ _ => f_nonneg j
  have hF2 : F (n / (t + 2)) ≤ 3 / 2 * ((n : ℝ) / ((t : ℝ) + 2)) := by
    have : ((n / (t + 2) : ℕ) : ℝ) ≤ (n : ℝ) / ((t + 2 : ℕ) : ℝ) := Nat.cast_div_le
    push_cast at this; linarith [F_le (n / (t + 2))]
  have hlog : Real.log ((t : ℝ) + 2) - Real.log t ≤ 2 / t := by
    rw [← Real.log_div (by positivity) (by positivity)]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
  have hlog1 : 0 ≤ Real.log ((t : ℝ) + 2) - Real.log t := sub_nonneg.2 (Real.log_le_log (by positivity) (by linarith))
  have hΦ : 0 ≤ F (n / (t + 2)) := sum_nonneg fun j _ => f_nonneg j
  have key : 2 / (t : ℝ) * (3 / 2 * ((n : ℝ) / ((t : ℝ) + 2))) ≤ 3 / 4 * n * (1 / ((t : ℝ) - 1) - 1 / ((t : ℝ) + 3)) := by
    have : (t : ℝ) - 1 ≠ 0 := by linarith
    rw [show 2 / (t : ℝ) * (3 / 2 * ((n : ℝ) / ((t : ℝ) + 2))) = 3 * n / (t * (t + 2)) by field_simp,
      show 3 / 4 * (n : ℝ) * (1 / ((t : ℝ) - 1) - 1 / ((t : ℝ) + 3)) = 3 * n / ((t - 1) * (t + 3)) by field_simp; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by nlinarith)
  calc _ ≤ (Real.log ((t : ℝ) + 2) - Real.log t) * F (n / (t + 2)) := by nlinarith [Real.log_natCast_nonneg t]
    _ ≤ 2 / t * (3 / 2 * ((n : ℝ) / ((t : ℝ) + 2))) := by gcongr
    _ ≤ _ := key

private lemma sum_range_bound (n N : ℕ) :
    ∑ t ∈ range (4 * N + 2), chi t * Real.log t * F (n / t) ≤ 3 / 4 * n * (1 / 2 - 1 / (4 * (N : ℝ) + 2)) := by
  induction N with
  | zero => simp [sum_range_succ, chi_zero]
  | succ N ih =>
    rw [show 4 * (N + 1) + 2 = 4 * N + 2 + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    have c0 : chi (4 * N + 2) = 0 := by rw [chi_eq, if_pos (by omega)]
    have c1 : chi (4 * N + 2 + 1) = -1 := by rw [chi_eq, if_neg (by omega), if_neg (by omega)]
    have c2 : chi (4 * N + 2 + 1 + 1) = 0 := by rw [chi_eq, if_pos (by omega)]
    have c3 : chi (4 * N + 2 + 1 + 1 + 1) = 1 := by rw [chi_eq, if_neg (by omega), if_pos (by omega)]
    have hp := pair_bound n (4 * N + 3) (by omega)
    rw [c0, c1, c2, c3]
    rw [show (((4 * N + 3 : ℕ) : ℝ)) - 1 = 4 * (N : ℝ) + 2 by push_cast; ring,
      show (((4 * N + 3 : ℕ) : ℝ)) + 3 = 4 * ((N + 1 : ℕ) : ℝ) + 2 by push_cast; ring,
      show (((4 * N + 3 : ℕ) : ℝ)) + 2 = ((4 * N + 2 + 1 + 1 + 1 : ℕ) : ℝ) by push_cast; ring,
      show 4 * N + 3 + 2 = 4 * N + 2 + 1 + 1 + 1 by ring, show 4 * N + 3 = 4 * N + 2 + 1 by ring] at hp
    linarith [show 3 / 4 * (n : ℝ) * (1 / 2 - 1 / (4 * ((N + 1 : ℕ) : ℝ) + 2)) =
      3 / 4 * (n : ℝ) * (1 / 2 - 1 / (4 * (N : ℝ) + 2)) + 3 / 4 * n * (1 / (4 * (N : ℝ) + 2) - 1 / (4 * ((N + 1 : ℕ) : ℝ) + 2)) by ring]

private lemma sum_hh_le (n : ℕ) : ∑ m ∈ Ioc 0 n, hh m ≤ 3 / 8 * n := by
  have heq : hh = X.pmul ArithmeticFunction.log * f := by
    unfold hh; rw [← vonMangoldt_mul_zeta, pmul_X_mul, pmul_zeta, mul_assoc, X_mul_f]
  have hsum : ∑ m ∈ Ioc 0 n, hh m = ∑ t ∈ Ioc 0 n, chi t * Real.log t * F (n / t) := by rw [heq, sum_Ioc_mul_eq_sum_sum]; rfl
  rw [hsum, sum_subset (show Ioc 0 n ⊆ range (4 * n + 2) from fun t ht => by rw [mem_Ioc] at ht; rw [mem_range]; omega)]
  · exact (sum_range_bound n n).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n, show (0 : ℝ) ≤ 1 / (4 * (n : ℝ) + 2) by positivity])
  · intro t _ ht; rw [mem_Ioc] at ht; rcases Nat.eq_zero_or_pos t with rfl | h0
    · simp [chi_zero]
    · rw [Nat.div_eq_of_lt (by omega)]; simp [F]

private noncomputable def gt (m : ℕ) : ℝ := m.factorization.sum fun p k => (k : ℝ) * (chi p * Real.log p)

private lemma gt_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : gt (a * b) = gt a + gt b := by
  unfold gt; rw [Nat.factorization_mul ha hb, Finsupp.sum_add_index'] <;> intros <;> (push_cast; ring)

private lemma gt_prime_pow {p : ℕ} (k : ℕ) (hp : p.Prime) : gt (p ^ k) = k * (chi p * Real.log p) := by
  unfold gt; rw [hp.factorization_pow, Finsupp.sum_single_index]; simp

private lemma neg_log_le_gt (m : ℕ) (hm : m ≠ 0) : -Real.log m ≤ gt m := by
  induction m using Nat.recOnMul with
  | zero => exact absurd rfl hm
  | one => simp [gt]
  | prime p hp =>
    rw [show gt p = chi p * Real.log p by simpa using gt_prime_pow 1 hp]
    have : -1 ≤ chi p := by rw [chi_eq]; split_ifs <;> norm_num
    nlinarith [Real.log_natCast_nonneg p]
  | mul a b iha ihb =>
    have ha := left_ne_zero_of_mul hm; have hb := right_ne_zero_of_mul hm
    rw [gt_mul ha hb, Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]
    linarith [iha ha, ihb hb]

private lemma gt_eq_log (s : ℕ) (hs : s ≠ 0) (h : ∀ p : ℕ, p.Prime → p ∣ s → p % 4 = 1) : gt s = Real.log s := by
  induction s using Nat.recOnMul with
  | zero => exact absurd rfl hs
  | one => simp [gt]
  | prime p hp =>
    have h1 := h p hp dvd_rfl
    rw [show gt p = chi p * Real.log p by simpa using gt_prime_pow 1 hp, chi_eq, if_neg (by omega), if_pos h1, one_mul]
  | mul a b iha ihb =>
    have ha := left_ne_zero_of_mul hs; have hb := right_ne_zero_of_mul hs
    rw [gt_mul ha hb, Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb),
      iha ha fun p hp hd => h p hp (hd.mul_right b), ihb hb fun p hp hd => h p hp (hd.mul_left a)]

private lemma hh_apply (m : ℕ) : hh m = ∑ d ∈ m.divisors, chi d * Λ d := by unfold hh; rw [coe_mul_zeta_apply]; rfl

private lemma gt_le_hh (m : ℕ) (hm : m ≠ 0) : gt m ≤ hh m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [gt_prime_pow k hp, hh_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ']
    simp only [pow_zero, vonMangoldt_apply_one, mul_zero, add_zero]
    calc (k : ℝ) * (chi p * Real.log p) = ∑ _ ∈ range k, chi p * Real.log p := by simp
      _ ≤ _ := sum_le_sum fun i _ => by
          rw [vonMangoldt_apply_pow (Nat.succ_ne_zero i), vonMangoldt_apply_prime hp]
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p)
          have hpow : chi (p ^ (i + 1)) = chi p ^ (i + 1) := by
            clear * -; induction (i + 1) with | zero => simp [chi_one] | succ j ih => rw [pow_succ, chi_mul, ih, pow_succ]
          rw [hpow, chi_eq]; split_ifs
          · simp
          · simp
          · rcases neg_one_pow_eq_or ℝ (i + 1) with h | h <;> rw [h] <;> norm_num
  | zero => exact absurd rfl hm
  | one => simp [gt, hh_apply]
  | coprime a b ha hb hab iha ihb =>
    have hkey : ∀ u : ℕ, hh u = ∑ d ∈ u.divisors with IsPrimePow d, chi d * Real.log (Nat.minFac d) := fun u => by
      rw [hh_apply, sum_filter]; exact sum_congr rfl fun d _ => by rw [vonMangoldt_apply]; split_ifs <;> simp
    have hmul : hh (a * b) = hh a + hh b := by
      rw [hkey, hkey, hkey, Nat.mul_divisors_filter_prime_pow hab, filter_union,
        sum_union (Nat.disjoint_divisors_filter_isPrimePow hab)]
    rw [gt_mul (by omega) (by omega), hmul]
    linarith [iha (by omega), ihb (by omega)]

private lemma gt_factorial_le (n : ℕ) : gt n ! ≤ 3 / 8 * n := by
  have hfac : gt n ! = ∑ m ∈ Ioc 0 n, gt m := by
    induction n with
    | zero => simp [gt]
    | succ n ih => rw [Nat.factorial_succ, gt_mul (by omega) (Nat.factorial_ne_zero n), ih, sum_Ioc_succ_top (Nat.zero_le _)]; ring
  rw [hfac]; exact (sum_le_sum fun m hm => gt_le_hh m (by rw [mem_Ioc] at hm; omega)).trans (sum_hh_le n)

private lemma two_pow_dvd_factorial (n : ℕ) : 2 ^ (n / 2 + n / 4) ∣ n ! := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 4
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have h8 : 2 ^ 3 ∣ (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
        obtain ⟨q, hq⟩ : ∃ q, m = 4 * q ∨ m = 4 * q + 1 ∨ m = 4 * q + 2 ∨ m = 4 * q + 3 := ⟨m / 4, by omega⟩
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨(4 * q + 1) * (2 * q + 1) * (4 * q + 3) * (q + 1), by ring⟩
        · exact ⟨(2 * q + 1) * (4 * q + 3) * (q + 1) * (4 * q + 5), by ring⟩
        · exact ⟨(4 * q + 3) * (q + 1) * (4 * q + 5) * (2 * q + 3), by ring⟩
        · exact ⟨(q + 1) * (4 * q + 5) * (2 * q + 3) * (4 * q + 7), by ring⟩
      rw [show (m + 4) / 2 + (m + 4) / 4 = (m / 2 + m / 4) + 3 by omega, pow_add,
        show (m + 4)! = m ! * ((m + 1) * (m + 2) * (m + 3) * (m + 4)) by simp only [Nat.factorial_succ]; ring]
      exact Nat.mul_dvd_mul (ih m (by omega)) h8

private lemma prime_dvd_mod_four (k p : ℕ) (hp : p.Prime) (hd : p ∣ 2 * k ^ 2 + 2 * k + 1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((2 * k ^ 2 + 2 * k + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have h1 : ((2 * k + 1 : ℕ) : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left <| by
    rw [show ((2 * k + 1 : ℕ) : ZMod p) ^ 2 + 1 = 2 * ((2 * k ^ 2 + 2 * k + 1 : ℕ) : ZMod p) by push_cast; ring, h0, mul_zero]
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one h1
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · omega

end OMA.E399

open OMA.E399 in
theorem OMA.solution : type_of% @Erdos399.erdos_399.variants.pollack_shapiro := by
  intro n x
  by_cases hn : n < 16
  · rintro heq
    have hcert : ∀ m < 16, let y := [1,1,1,1,2,3,5,8,14,24,43,79,147,280,543,1069].getD m 0
        y ^ 4 < m ! + 1 ∧ m ! + 1 < (y + 1) ^ 4 := by decide
    obtain ⟨h1, h2⟩ := hcert n hn; rw [heq] at h1 h2
    have := lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h1; have := lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h2; omega
  intro heq; rw [not_lt] at hn
  have h2n : 2 ∣ n ! := Nat.dvd_factorial (by norm_num) (by omega)
  have hxodd : x % 2 = 1 := by
    by_contra hx; have : 2 ∣ x ^ 4 := dvd_pow (by omega : 2 ∣ x) (by norm_num); rw [← heq] at this; omega
  obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
  have hfac : n ! = (4 * (k * (k + 1))) * (2 * (2 * k ^ 2 + 2 * k + 1)) := by
    have : (2 * k + 1) ^ 4 = (4 * (k * (k + 1))) * (2 * (2 * k ^ 2 + 2 * k + 1)) + 1 := by ring
    omega
  have hs := prime_dvd_mod_four k
  have hsz : 8 * (k * (k + 1)) < 4 * (2 * k ^ 2 + 2 * k + 1) := by nlinarith
  generalize 2 * k ^ 2 + 2 * k + 1 = s at hfac hs hsz
  have hk : k ≠ 0 := by rintro rfl; simp at hfac; exact Nat.factorial_ne_zero n hfac
  have hs0 : s ≠ 0 := by rintro rfl; simp at hfac; exact Nat.factorial_ne_zero n hfac
  have hcop : Nat.Coprime (2 ^ (n / 2 + n / 4)) s :=
    Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.2 fun h => by have := hs 2 Nat.prime_two h; omega)
  have he := two_pow_dvd_factorial n
  have hE : 3 * n ≤ 4 * (n / 2 + n / 4) + 5 := by omega
  generalize n / 2 + n / 4 = e at hcop he hE
  obtain ⟨r, hr⟩ : 2 ^ e ∣ 8 * (k * (k + 1)) := hcop.dvd_of_dvd_mul_right (by rw [hfac] at he; convert he using 1; ring)
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hk hr
  have hg : gt n ! = gt r + Real.log s := by
    have c2 : chi 2 = 0 := by rw [chi_eq]; simp
    rw [show n ! = 2 ^ e * (r * s) by rw [hfac, ← mul_assoc (2 ^ e), ← hr]; ring,
      gt_mul (by positivity) (mul_ne_zero hr0 hs0), gt_mul hr0 hs0, gt_prime_pow e Nat.prime_two, gt_eq_log s hs0 hs, c2]; ring
  have h1 := neg_log_le_gt r hr0; have h2 := gt_factorial_le n
  have hlt : ((2 : ℝ) ^ e * r) < 4 * s := by rw [hr] at hsz; exact_mod_cast hsz
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_mul (by positivity) (by exact_mod_cast hr0), Real.log_pow, Real.log_mul (by norm_num) (by exact_mod_cast hs0),
    show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num] at hlog
  have hE' : 3 * (n : ℝ) ≤ 4 * e + 5 := by exact_mod_cast hE
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 : ((3 * (n : ℝ) - 13) / 4) * 0.6931 ≤ ((e : ℝ) - 2) * Real.log 2 :=
    mul_le_mul (by linarith) (by linarith [Real.log_two_gt_d9]) (by norm_num) (by linarith)
  linarith
