import OMAStatements.S_mo_294085

/-!
Upper bound: `m ↦ (v_{p_i}(m))_{i<k}` is injective on `S(k, n)` with values `≤ log₂ n`, so
`#S(k, n) ≤ (log₂ n + 1)^k`. Lower bound: with `q = p_{k-1}`, `L = ⌊log_q n⌋` and `E = ⌊L/k⌋`,
the products `∏ p_i^{e_i}` with all `e_i ≤ E` are distinct (unique factorization) and `≤ q^L ≤ n`,
so `#S(k, n) ≥ (E + 1)^k ≥ (log n / (k log q))^k`. For fixed `n` and `k > n` every prime `p ≤ n`
is `p_{π(p-1)}` with `π(p-1) ≤ p < k`, so `S(k, n) = [1, n]`.
-/

namespace OMA.P294085

open OMA.S_mo_294085 Filter

noncomputable abbrev P (i : ℕ) : ℕ := Nat.nth Nat.Prime i

lemma P_prime (i : ℕ) : (P i).Prime := Nat.prime_nth_prime i

lemma P_mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma fact_le (m n p : ℕ) (hm : m ∈ Finset.Icc 1 n) (hp : p.Prime) :
    m.factorization p ≤ Nat.log 2 n := by
  rw [Finset.mem_Icc] at hm
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp.two_le _
    _ ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
    _ ≤ n := hm.2

lemma card_le (k n : ℕ) : (S k n).card ≤ (Nat.log 2 n + 1) ^ k := by
  have h := Finset.card_le_card_of_injOn (s := S k n)
    (t := Fintype.piFinset (fun _ : Fin k => Finset.range (Nat.log 2 n + 1)))
    (fun m i => m.factorization (P i)) ?_ ?_
  · simpa [Fintype.card_piFinset] using h
  · intro m hm
    simp only [S, Finset.coe_filter, Set.mem_setOf_eq] at hm
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (fact_le m n _ hm.1 (P_prime i))
  · intro a ha b hb hab
    simp only [S, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc] at ha hb
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hp : p ∈ firstPrimes k
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      exact congrFun hab ⟨i, Finset.mem_range.1 hi⟩
    · have ha' : p ∉ a.primeFactors := fun h => hp (ha.2 p h)
      have hb' : p ∉ b.primeFactors := fun h => hp (hb.2 p h)
      rw [← Nat.support_factorization] at ha' hb'
      rw [Finsupp.notMem_support_iff.1 ha', Finsupp.notMem_support_iff.1 hb']

lemma card_ge (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (Nat.log (P (k - 1)) n / k + 1) ^ k ≤ (S k n).card := by
  set q := P (k - 1) with hqdef
  set E := Nat.log q n / k with hE
  have hq : 1 < q := (P_prime _).one_lt
  have key : ∀ e : Fin k → ℕ, (∀ i, e i ≤ E) → ∏ i : Fin k, P i ^ e i ≤ n := by
    intro e he
    calc ∏ i : Fin k, P i ^ e i ≤ ∏ i : Fin k, q ^ e i :=
          Finset.prod_le_prod' fun i _ =>
            Nat.pow_le_pow_left (P_mono.monotone (by have := i.2; omega : (i : ℕ) ≤ k - 1)) _
      _ = q ^ (∑ i, e i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ q ^ Nat.log q n := by
          apply Nat.pow_le_pow_right (by omega)
          calc ∑ i, e i ≤ ∑ _i : Fin k, E := Finset.sum_le_sum fun i _ => he i
            _ = k * E := by simp
            _ ≤ Nat.log q n := Nat.mul_div_le _ _
      _ ≤ n := Nat.pow_log_le_self _ (by omega)
  have hne : ∀ e : Fin k → ℕ, ∏ i : Fin k, P i ^ e i ≠ 0 :=
    fun e => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (P_prime i).ne_zero
  have hfac : ∀ e : Fin k → ℕ, ∀ j : Fin k, (∏ i : Fin k, P i ^ e i).factorization (P j) = e j := by
    intro e j
    rw [Nat.factorization_prod (S := Finset.univ) (g := fun i : Fin k => P i ^ e i)
      (fun i _ => pow_ne_zero _ (P_prime i).ne_zero)]
    simp only [Finsupp.coe_finset_sum, Finset.sum_apply, (P_prime _).factorization_pow,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext (P_mono.injective h))
    · simp
  have h := Finset.card_le_card_of_injOn (s := Fintype.piFinset (fun _ : Fin k => Finset.range (E + 1)))
    (t := S k n) (fun e => ∏ i : Fin k, P i ^ e i) ?_ ?_
  · simpa [Fintype.card_piFinset] using h
  · intro e he
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, Finset.coe_range, Set.mem_Iio,
      forall_const] at he
    simp only [S, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc]
    refine ⟨⟨Nat.pos_of_ne_zero (hne e), key e fun i => Nat.lt_succ_iff.1 (he i)⟩, ?_⟩
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).1 hdvd
    have := (Nat.prime_dvd_prime_iff_eq hpp (P_prime i)).1 (hpp.dvd_of_dvd_pow hi)
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 i.2, this.symm⟩
  · intro a _ b _ hab
    funext j
    have := congrArg (fun m => Nat.factorization m (P j)) hab
    simpa only [hfac] using this

lemma eventually_full (n : ℕ) : ∀ᶠ k : ℕ in atTop, (S k n).card = n := by
  filter_upwards [eventually_gt_atTop n] with k hk
  have : S k n = Finset.Icc 1 n := by
    apply Finset.filter_true_of_mem
    intro m hm p hp
    rw [Finset.mem_Icc] at hm
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    refine Finset.mem_image.2 ⟨Nat.count Nat.Prime p, Finset.mem_range.2 ?_, Nat.nth_count hpp⟩
    have := Nat.count_le (p := Nat.Prime) (n := p)
    omega
  rw [this, Nat.card_Icc]
  omega

end OMA.P294085

open OMA.P294085 OMA.S_mo_294085 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_294085.main := by
  refine ⟨fun k hk => ?_, eventually_full⟩
  set q := P (k - 1) with hqdef
  have hq : 1 < q := (P_prime _).one_lt
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨(1 / (k * Real.log q)) ^ k, (2 / Real.log 2) ^ k, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  constructor
  · -- lower bound
    set L := Nat.log q n
    set E := L / k
    have h1 : Real.log n < (L + 1 : ℕ) * Real.log q := by
      have := Nat.lt_pow_succ_log_self hq n
      have h' : (n : ℝ) < (q : ℝ) ^ (L + 1) := by exact_mod_cast this
      rw [← Real.log_pow]
      exact Real.log_lt_log hn0 h'
    have h2 : L + 1 ≤ k * (E + 1) := Nat.lt_mul_div_succ L (by omega)
    have h3 : Real.log n / (k * Real.log q) ≤ (E + 1 : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      have h2' : ((L + 1 : ℕ) : ℝ) ≤ (k : ℝ) * ((E + 1 : ℕ) : ℝ) := by exact_mod_cast h2
      nlinarith
    have h4 := card_ge k n hk (by omega)
    calc (1 / (k * Real.log q)) ^ k * Real.log n ^ k = (Real.log n / (k * Real.log q)) ^ k := by
          rw [← mul_pow]; ring_nf
      _ ≤ ((E + 1 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h3 k
      _ ≤ (S k n).card := by exact_mod_cast h4
  · -- upper bound
    have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
      have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have h' : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast this
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h'
    have h2 : Real.log 2 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h3 : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 / Real.log 2 * Real.log n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      push_cast
      nlinarith
    calc ((S k n).card : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast card_le k n
      _ ≤ (2 / Real.log 2 * Real.log n) ^ k := pow_le_pow_left₀ (by positivity) h3 k
      _ = (2 / Real.log 2) ^ k * Real.log n ^ k := mul_pow _ _ _
