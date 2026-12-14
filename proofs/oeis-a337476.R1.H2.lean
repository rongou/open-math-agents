import OMAReductions.R_oeis_a337476_R1


namespace OeisA337476

open scoped BigOperators Chebyshev
open Finset Real OMA.S_oeis_a337476

/-! ### Section 1: Prime indexing, primorial inflation, and iterated prime shift -/

/-- The `j`-th prime (0-indexed: `nthP 0 = 2`, `nthP 1 = 3`, ...). -/
private noncomputable def nthP (j : ℕ) : ℕ := Nat.nth Nat.Prime j

private lemma nthP_prime (j : ℕ) : (nthP j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j

private lemma nthP_strictMono : StrictMono nthP :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nthP_injective : Function.Injective nthP :=
  nthP_strictMono.injective

private lemma nthP_pos (j : ℕ) : 0 < nthP j := (nthP_prime j).pos

private lemma nthP_two_le (j : ℕ) : 2 ≤ nthP j := (nthP_prime j).two_le

private lemma nthP_zero : nthP 0 = 2 := Nat.nth_prime_zero_eq_two

private lemma nthP_one : nthP 1 = 3 := Nat.nth_prime_one_eq_three

private lemma nthP_two : nthP 2 = 5 := Nat.nth_prime_two_eq_five

private lemma nthP_odd {j : ℕ} (hj : 1 ≤ j) : Odd (nthP j) := by
  have hgt : 2 < nthP j := by
    rw [← nthP_zero]
    exact nthP_strictMono (by omega)
  exact (nthP_prime j).odd_of_ne_two (by omega)

private lemma nthP_add_ge {i : ℕ} (hi : 1 ≤ i) : ∀ j : ℕ, nthP i + 2 * j ≤ nthP (i + j)
  | 0 => by simp
  | j + 1 => by
    have ih := nthP_add_ge hi j
    have hlt : nthP (i + j) < nthP (i + j + 1) := nthP_strictMono (by omega)
    rcases nthP_odd (show 1 ≤ i + j by omega) with ⟨u, hu⟩
    rcases nthP_odd (show 1 ≤ i + j + 1 by omega) with ⟨v, hv⟩
    have : i + (j + 1) = i + j + 1 := by omega
    rw [this]
    omega

private lemma nthP_ge_two_mul_add_one {j : ℕ} (hj : 1 ≤ j) : 2 * j + 1 ≤ nthP j := by
  have h := nthP_add_ge (show 1 ≤ 1 from le_rfl) (j - 1)
  rw [show 1 + (j - 1) = j by omega, nthP_one] at h
  omega

private lemma nthP_three_le {j : ℕ} (hj : 1 ≤ j) : 3 ≤ nthP j := by
  have := nthP_ge_two_mul_add_one hj; omega

private lemma count_prime_nthP (j : ℕ) : Nat.count Nat.Prime (nthP j) = j :=
  Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j

private lemma nthP_count_prime {p : ℕ} (hp : p.Prime) : nthP (Nat.count Nat.Prime p) = p :=
  Nat.nth_count hp

private lemma primeCounting_nthP (j : ℕ) : Nat.primeCounting (nthP j) = j + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos (nthP_prime j),
    count_prime_nthP]

private lemma next_prime_nthP (j : ℕ) :
    Nat.nth Nat.Prime (Nat.primeCounting (nthP j)) = nthP (j + 1) := by
  rw [primeCounting_nthP]
  rfl

private lemma primorial_nthP (i : ℕ) : primorial (nthP i) = ∏ j ∈ range (i + 1), nthP j := by
  unfold primorial
  refine Finset.prod_bij (fun p hp => Nat.count Nat.Prime p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_filter, mem_range] at hp
    rw [mem_range, Nat.lt_succ_iff, ← count_prime_nthP i]
    exact Nat.count_monotone Nat.Prime (by omega)
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_filter] at hp₁ hp₂
    have h := congrArg nthP heq
    rwa [nthP_count_prime hp₁.2, nthP_count_prime hp₂.2] at h
  · intro j hj
    rw [mem_range] at hj
    refine ⟨nthP j, ?_, count_prime_nthP j⟩
    rw [mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (nthP_strictMono.monotone (by omega)), nthP_prime j⟩
  · intro p hp
    rw [mem_filter] at hp
    exact (nthP_count_prime hp.2).symm

/-- For `m ≥ 1`, `tailExp m j` is the sum of `m.factorization p` over primes `p ≥ nthP j`. -/
private noncomputable def tailExp (m j : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors with nthP j ≤ p, m.factorization p

private lemma tailExp_eq_zero_of_gt {m j : ℕ} (h : ∀ p ∈ m.primeFactors, p < nthP j) :
    tailExp m j = 0 := by
  unfold tailExp
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mem_filter] at hp
  exact absurd (h p hp.1) (by omega)

private lemma tailExp_pos_iff {m j : ℕ} :
    0 < tailExp m j ↔ ∃ p ∈ m.primeFactors, nthP j ≤ p := by
  unfold tailExp
  rw [Finset.sum_pos_iff]
  constructor
  · rintro ⟨p, hp, _⟩
    rw [mem_filter] at hp
    exact ⟨p, hp.1, hp.2⟩
  · rintro ⟨p, hpm, hle⟩
    refine ⟨p, mem_filter.mpr ⟨hpm, hle⟩, ?_⟩
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hpm))

private lemma infl_eq_prod_tailExp {m N : ℕ}
    (hN : ∀ p ∈ m.primeFactors, p < nthP N) :
    infl m = ∏ j ∈ range N, nthP j ^ tailExp m j := by
  unfold infl
  rw [Finsupp.prod, Nat.support_factorization]
  have hterm : ∀ p ∈ m.primeFactors,
      primorial p ^ m.factorization p =
        ∏ j ∈ range N, nthP j ^ (if nthP j ≤ p then m.factorization p else 0) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    set i := Nat.count Nat.Prime p
    have hpi : nthP i = p := nthP_count_prime hpp
    have hiN : i + 1 ≤ N := by
      have hlt : nthP i < nthP N := hpi ▸ hN p hp
      have : i < N := by
        by_contra hge
        exact absurd (nthP_strictMono.monotone (show N ≤ i by omega)) (by omega)
      omega
    rw [← hpi, primorial_nthP, ← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not
      (range N) (fun j => nthP j ≤ nthP i)]
    have hfilt : (range N).filter (fun j => nthP j ≤ nthP i) = range (i + 1) := by
      ext j
      simp only [mem_filter, mem_range, nthP_strictMono.le_iff_le]
      omega
    have hrest : ∏ j ∈ (range N).filter (fun j => ¬ nthP j ≤ nthP i),
        nthP j ^ (if nthP j ≤ nthP i then m.factorization (nthP i) else 0) = 1 :=
      Finset.prod_eq_one fun j hj => by
        rw [mem_filter] at hj
        simp [hj.2]
    rw [hrest, mul_one, hfilt]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [if_pos (nthP_strictMono.monotone (by omega))]
  calc ∏ p ∈ m.primeFactors, primorial p ^ m.factorization p
      = ∏ p ∈ m.primeFactors,
          ∏ j ∈ range N, nthP j ^ (if nthP j ≤ p then m.factorization p else 0) :=
        Finset.prod_congr rfl hterm
    _ = ∏ j ∈ range N,
          ∏ p ∈ m.primeFactors, nthP j ^ (if nthP j ≤ p then m.factorization p else 0) :=
        Finset.prod_comm
    _ = ∏ j ∈ range N, nthP j ^ tailExp m j := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Finset.prod_pow_eq_pow_sum, tailExp, Finset.sum_filter]

private lemma shift_prod_nthP (k N : ℕ) (e : ℕ → ℕ) :
    shift (∏ j ∈ range N, nthP (k + j) ^ e j) = ∏ j ∈ range N, nthP (k + 1 + j) ^ e j := by
  set x := ∏ j ∈ range N, nthP (k + j) ^ e j
  have hx0 : x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (nthP_pos _).ne'
  have hfact : ∀ p : ℕ, x.factorization p =
      ∑ j ∈ range N, if p = nthP (k + j) then e j else 0 := by
    intro p
    have hne : ∀ j ∈ range N, nthP (k + j) ^ e j ≠ 0 :=
      fun j _ => pow_ne_zero _ (nthP_pos _).ne'
    rw [Nat.factorization_prod hne]
    simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(nthP_prime (k + j)).factorization, Finsupp.single_apply]
    by_cases h : p = nthP (k + j)
    · simp [h]
    · have h' : nthP (k + j) ≠ p := Ne.symm h
      simp [h, h']
  have hsupp : x.factorization.support =
      ((range N).filter (fun j => e j ≠ 0)).image (fun j => nthP (k + j)) := by
    ext p
    simp only [Finsupp.mem_support_iff, hfact p, mem_image, mem_filter, mem_range]
    constructor
    · intro hne
      obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [mem_range] at hj
      split_ifs at hjne with hp
      · exact ⟨j, ⟨hj, hjne⟩, hp.symm⟩
      · exact absurd rfl hjne
    · rintro ⟨j, ⟨hj, hej⟩, rfl⟩
      have hsum : (∑ i ∈ range N, if nthP (k + j) = nthP (k + i) then e i else 0) = e j := by
        have : ∀ i ∈ range N,
            (if nthP (k + j) = nthP (k + i) then e i else 0) = if i = j then e i else 0 := by
          intro i _
          by_cases hij : i = j
          · subst hij; simp
          · have hne : nthP (k + j) ≠ nthP (k + i) :=
              fun h => hij (by have := nthP_injective h; omega)
            simp [hne, hij]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (range N) j, if_pos (mem_range.mpr hj)]
      rw [hsum]
      exact hej
  unfold shift
  rw [Finsupp.prod, hsupp, Finset.prod_image (by
    intro j₁ _ j₂ _ h
    have := nthP_injective h
    omega)]
  have heval : ∀ j ∈ (range N).filter (fun j => e j ≠ 0),
      Nat.nth Nat.Prime (Nat.primeCounting (nthP (k + j))) ^ x.factorization (nthP (k + j)) =
        nthP (k + 1 + j) ^ e j := by
    intro j hj
    rw [next_prime_nthP (k + j), show k + j + 1 = k + 1 + j by omega, hfact (nthP (k + j))]
    rw [mem_filter, mem_range] at hj
    have hsum : (∑ i ∈ range N, if nthP (k + j) = nthP (k + i) then e i else 0) = e j := by
      have : ∀ i ∈ range N,
          (if nthP (k + j) = nthP (k + i) then e i else 0) = if i = j then e i else 0 := by
        intro i _
        by_cases hij : i = j
        · subst hij; simp
        · have hne : nthP (k + j) ≠ nthP (k + i) :=
            fun h => hij (by have := nthP_injective h; omega)
          simp [hne, hij]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (range N) j, if_pos (mem_range.mpr hj.1)]
    rw [hsum]
  rw [Finset.prod_congr rfl heval, ← Finset.prod_filter_mul_prod_filter_not (range N)
    (fun j => e j ≠ 0)]
  have hone : ∏ j ∈ (range N).filter (fun j => ¬ e j ≠ 0), nthP (k + 1 + j) ^ e j = 1 :=
    Finset.prod_eq_one fun j hj => by
      rw [mem_filter, not_not] at hj
      simp [hj.2]
  rw [hone, mul_one]

private lemma shift_iter_infl {m N : ℕ}
    (hN : ∀ p ∈ m.primeFactors, p < nthP N) (k : ℕ) :
    shift^[k] (infl m) = ∏ j ∈ range N, nthP (k + j) ^ tailExp m j := by
  induction k with
  | zero =>
    simpa using infl_eq_prod_tailExp hN
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shift_prod_nthP]

private lemma tailExp_nthP (r j : ℕ) : tailExp (nthP r) j = if j ≤ r then 1 else 0 := by
  have hp := nthP_prime r
  unfold tailExp
  rw [hp.primeFactors, hp.factorization]
  by_cases hj : j ≤ r
  · have hle : nthP j ≤ nthP r := nthP_strictMono.monotone hj
    rw [Finset.filter_singleton, if_pos hle, if_pos hj, Finset.sum_singleton,
      Finsupp.single_eq_same]
  · have hlt : ¬ nthP j ≤ nthP r := by
      have := nthP_strictMono (show r < j by omega)
      omega
    rw [Finset.filter_singleton, if_neg hlt, if_neg hj, Finset.sum_empty]

private lemma shift_iter_infl_nthP (r k : ℕ) :
    shift^[k] (infl (nthP r)) = ∏ j ∈ range (r + 1), nthP (k + j) := by
  have hN : ∀ p ∈ (nthP r).primeFactors, p < nthP (r + 1) := by
    intro p hp
    rw [(nthP_prime r).primeFactors, mem_singleton] at hp
    subst hp
    exact nthP_strictMono (Nat.lt_succ_self r)
  rw [shift_iter_infl hN k]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [tailExp_nthP, if_pos (by omega), pow_one]

/-! ### Section 2: Abundancy index, A396829 characterization, and upper bound on `a n` -/

/-- Sum of divisors `σ(x)` and real abundancy index `σ(x) / x`. -/
private def sigmaNat (x : ℕ) : ℕ := ∑ d ∈ x.divisors, d

private noncomputable def abund (x : ℕ) : ℝ := (sigmaNat x : ℝ) / (x : ℝ)

private lemma isDeficient_iff_abund {x : ℕ} (hx : 0 < x) : IsDeficient x ↔ abund x < 2 := by
  unfold IsDeficient abund sigmaNat
  have hxr : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  rw [div_lt_iff₀ hxr]
  exact_mod_cast Iff.rfl

private lemma abundant_iff_abund {x : ℕ} (hx : 0 < x) :
    2 * x < ∑ d ∈ x.divisors, d ↔ 2 < abund x := by
  unfold abund sigmaNat
  have hxr : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  rw [lt_div_iff₀ hxr]
  exact_mod_cast Iff.rfl

private lemma sigmaNat_eq_apply (x : ℕ) : sigmaNat x = ArithmeticFunction.sigma 1 x := by
  simp [sigmaNat, ArithmeticFunction.sigma_apply]

private lemma sigmaNat_mul_coprime {x y : ℕ} (h : Nat.Coprime x y) :
    sigmaNat (x * y) = sigmaNat x * sigmaNat y := by
  simp only [sigmaNat_eq_apply]
  exact (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private lemma sigmaNat_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaNat (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  rw [sigmaNat, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigmaNat_prime {p : ℕ} (hp : p.Prime) : sigmaNat p = p + 1 := by
  have h := sigmaNat_prime_pow hp 1
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, zero_add] at h
  omega

private lemma sigmaNat_prod_primes {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hp : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f s) :
    sigmaNat (∏ i ∈ s, f i) = ∏ i ∈ s, (f i + 1) := by
  induction s using Finset.cons_induction with
  | empty => simp [sigmaNat]
  | cons a s has ih =>
    have hpa : (f a).Prime := hp a (mem_cons_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hp i (mem_cons_of_mem hi)
    have hinjs : Set.InjOn f s := hinj.mono (by intro x hx; exact mem_cons_of_mem hx)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      refine (Nat.coprime_primes hpa (hps i hi)).mpr fun heq => has ?_
      have : a = i := hinj (mem_cons_self a s) (mem_cons_of_mem hi) heq
      exact this ▸ hi
    rw [Finset.prod_cons, Finset.prod_cons, sigmaNat_mul_coprime hcop, sigmaNat_prime hpa,
      ih hps hinjs]

private lemma sigmaNat_prod_prime_pows {ι : Type*} (s : Finset ι) (f : ι → ℕ) (e : ι → ℕ)
    (hp : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f s) :
    sigmaNat (∏ i ∈ s, f i ^ e i) = ∏ i ∈ s, sigmaNat (f i ^ e i) := by
  induction s using Finset.cons_induction with
  | empty => simp [sigmaNat]
  | cons a s has ih =>
    have hpa : (f a).Prime := hp a (mem_cons_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hp i (mem_cons_of_mem hi)
    have hinjs : Set.InjOn f s := hinj.mono (by intro x hx; exact mem_cons_of_mem hx)
    have hcop : Nat.Coprime (f a ^ e a) (∏ i ∈ s, f i ^ e i) := by
      refine Nat.Coprime.prod_right fun i hi => Nat.Coprime.pow (e a) (e i) ?_
      refine (Nat.coprime_primes hpa (hps i hi)).mpr fun heq => has ?_
      have : a = i := hinj (mem_cons_self a s) (mem_cons_of_mem hi) heq
      exact this ▸ hi
    rw [Finset.prod_cons, Finset.prod_cons, sigmaNat_mul_coprime hcop, ih hps hinjs]

private lemma abund_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abund (p ^ e) = ∑ i ∈ range (e + 1), ((p : ℝ)⁻¹) ^ i := by
  have hpr : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  unfold abund
  rw [sigmaNat_prime_pow hp e, ← Finset.sum_range_reflect, Nat.cast_sum, Nat.cast_pow,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hsub : e + 1 - 1 - i = e - i := by omega
  have he : e = (e - i) + i := by omega
  rw [hsub, Nat.cast_pow, inv_pow]
  conv_lhs => rw [show (p : ℝ) ^ e = (p : ℝ) ^ (e - i) * (p : ℝ) ^ i by rw [← pow_add, ← he]]
  rw [← div_div, div_self (pow_ne_zero (e - i) hpr.ne'), one_div]

private lemma abund_prime {p : ℕ} (hp : p.Prime) : abund p = 1 + (p : ℝ)⁻¹ := by
  simpa [Finset.sum_range_succ] using abund_prime_pow hp 1

private lemma abund_prime_pow_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < abund (p ^ e) := by
  rw [abund_prime_pow hp e]
  refine Finset.sum_pos (fun i _ => pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hp.pos)) i) ?_
  exact Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero e)

private lemma abund_prime_pow_anti {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (e : ℕ) :
    abund (q ^ e) ≤ abund (p ^ e) := by
  rw [abund_prime_pow hp e, abund_prime_pow hq e]
  refine Finset.sum_le_sum fun i _ => ?_
  refine pow_le_pow_left₀ (by positivity) ?_ i
  exact inv_anti₀ (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hpq)

private lemma abund_prime_pow_lt_div {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abund (p ^ e) < (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpr : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hne : (p : ℝ)⁻¹ ≠ 1 := by
    intro h
    rw [inv_eq_one] at h
    linarith
  rw [abund_prime_pow hp e, geom_sum_eq hne]
  have hsub_ne : (p : ℝ)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hident : (((p : ℝ)⁻¹) ^ (e + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
      (1 - ((p : ℝ)⁻¹) ^ (e + 1)) * ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [div_eq_iff hsub_ne]
    have hmul : ((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ)⁻¹ - 1) = -1 := by
      have : (p : ℝ)⁻¹ - 1 = -(((p : ℝ) - 1) / (p : ℝ)) := by
        rw [inv_eq_one_div, div_sub_one hpr.ne']; ring
      rw [this, mul_neg, div_mul_div_cancel₀ hp1.ne', div_self hpr.ne']
    rw [mul_assoc, hmul]
    ring
  rw [hident]
  have hpow : 0 < ((p : ℝ)⁻¹) ^ (e + 1) := by positivity
  have hfrac : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos hpr hp1
  nlinarith

private lemma div_eq_one_add_inv_mul {p : ℕ} (hp : p.Prime) :
    (p : ℝ) / ((p : ℝ) - 1) = (1 + (p : ℝ)⁻¹) * ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpr : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp21 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma abund_prod_prime_pows {ι : Type*} (s : Finset ι) (f : ι → ℕ) (e : ι → ℕ)
    (hp : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f s) :
    abund (∏ i ∈ s, f i ^ e i) = ∏ i ∈ s, abund (f i ^ e i) := by
  unfold abund
  simp only [sigmaNat_prod_prime_pows s f e hp hinj, Nat.cast_prod, Finset.prod_div_distrib,
    Nat.cast_pow]

/-- Consecutive-prime abundancy product `F n0 k = ∏_{j < k} (1 + 1 / nthP (n0 + j))`. -/
private noncomputable def consProd (n0 k : ℕ) : ℝ :=
  ∏ j ∈ range k, (1 + (nthP (n0 + j) : ℝ)⁻¹)

private lemma consProd_pos (n0 k : ℕ) : 0 < consProd n0 k :=
  Finset.prod_pos fun j _ => by
    have : (0 : ℝ) < (nthP (n0 + j) : ℝ) := Nat.cast_pos.mpr (nthP_pos _)
    positivity

private lemma consProd_mono_right (n0 : ℕ) : Monotone (consProd n0) := by
  intro k₁ k₂ hle
  unfold consProd
  obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + d := ⟨k₂ - k₁, by omega⟩
  rw [Finset.prod_range_add]
  refine le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => by positivity) ?_
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ]
    have h1 : (1 : ℝ) ≤ 1 + (nthP (n0 + (k₁ + d)) : ℝ)⁻¹ :=
      le_add_of_nonneg_right (by positivity)
    nlinarith

private lemma consProd_anti_left (k : ℕ) : Antitone (fun n0 => consProd n0 k) := by
  intro a b hab
  unfold consProd
  refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
  have hle : nthP (a + j) ≤ nthP (b + j) := nthP_strictMono.monotone (by omega)
  have hinv : (nthP (b + j) : ℝ)⁻¹ ≤ (nthP (a + j) : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (nthP_pos _)) (Nat.cast_le.mpr hle)
  linarith

private lemma abund_prod_cons (n0 k : ℕ) :
    abund (∏ j ∈ range k, nthP (n0 + j)) = consProd n0 k := by
  have h1 : ∏ j ∈ range k, nthP (n0 + j) = ∏ j ∈ range k, nthP (n0 + j) ^ 1 := by simp
  rw [h1, abund_prod_prime_pows (range k) (fun j => nthP (n0 + j)) (fun _ => 1)
    (fun j _ => nthP_prime _) (fun a _ b _ h => by have := nthP_injective h; omega)]
  unfold consProd
  refine Finset.prod_congr rfl fun j _ => by rw [pow_one, abund_prime (nthP_prime _)]

private lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have hfa : 0 ≤ f a := hf a (mem_cons_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (mem_cons_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    rw [Finset.sum_cons, Finset.prod_cons]
    calc 1 + (f a + ∑ i ∈ s, f i)
        ≤ (1 + f a) * (1 + ∑ i ∈ s, f i) := by nlinarith
      _ ≤ (1 + f a) * ∏ i ∈ s, (1 + f i) :=
          mul_le_mul_of_nonneg_left (ih hfs) (by linarith)

private lemma exists_consProd_gt_two (n0 : ℕ) : ∃ k : ℕ, 2 < consProd n0 k := by
  by_contra hall
  push Not at hall
  have hsum_bdd : ∀ K : ℕ, ∑ j ∈ range K, (nthP j : ℝ)⁻¹ ≤
      (∑ j ∈ range n0, (nthP j : ℝ)⁻¹) + 1 := by
    intro K
    by_cases hK : K ≤ n0
    · have hsub : ∑ j ∈ range K, (nthP j : ℝ)⁻¹ ≤ ∑ j ∈ range n0, (nthP j : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun _ _ _ => by positivity
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, K = n0 + k := ⟨K - n0, by omega⟩
      rw [Finset.sum_range_add]
      have htail : 1 + ∑ j ∈ range k, (nthP (n0 + j) : ℝ)⁻¹ ≤ consProd n0 k :=
        one_add_sum_le_prod (range k) _ fun _ _ => by positivity
      have hk := hall k
      linarith
  have hsummable_nthP : Summable (fun j : ℕ => (nthP j : ℝ)⁻¹) :=
    summable_of_sum_range_le (fun _ => by positivity) hsum_bdd
  let hequiv : ℕ ≃ Nat.Primes :=
    Equiv.ofBijective (fun j => ⟨nthP j, nthP_prime j⟩) ⟨
      fun a b h => nthP_injective (congrArg Subtype.val h),
      fun ⟨p, hp⟩ => ⟨Nat.count Nat.Prime p, Subtype.ext (nthP_count_prime hp)⟩⟩
  have hsummable_primes : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℝ)) := by
    rw [← hequiv.summable_iff]
    exact hsummable_nthP.congr fun j => by change _ = (1 : ℝ) / (nthP j : ℝ); rw [one_div]
  exact Nat.Primes.not_summable_one_div hsummable_primes

/-- No odd squarefree product of consecutive primes has abundancy exactly `2`. -/
private lemma consProd_ne_two {n0 : ℕ} (hn0 : 1 ≤ n0) (k : ℕ) : consProd n0 k ≠ 2 := by
  intro heq
  set M := ∏ j ∈ range k, nthP (n0 + j)
  have hMpos : 0 < M := Finset.prod_pos fun j _ => nthP_pos _
  have hab : abund M = 2 := by rwa [abund_prod_cons]
  unfold abund at hab
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hsigR : (sigmaNat M : ℝ) = (2 * M : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (div_eq_iff hMr).mp hab
  have hsig : sigmaNat M = 2 * M := Nat.cast_injective hsigR
  rw [sigmaNat_prod_primes (range k) (fun j => nthP (n0 + j)) (fun j _ => nthP_prime _)
    (fun a _ b _ h => by have := nthP_injective h; omega)] at hsig
  rcases k with _ | _ | k'
  · simp [M] at hsig
  · have hM1 : M = nthP n0 := by simp [M]
    rw [hM1, Finset.prod_range_one, add_zero] at hsig
    have := nthP_two_le n0
    omega
  · have hodd_prod : ∀ (s : Finset ℕ), (∀ j ∈ s, Odd (nthP (n0 + j))) →
        Odd (∏ j ∈ s, nthP (n0 + j)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; exact odd_one
      | cons a s has ih =>
        intro hs
        rw [Finset.prod_cons]
        exact (hs a (mem_cons_self a s)).mul (ih fun j hj => hs j (mem_cons_of_mem hj))
    have hoddM : Odd M := hodd_prod (range (k' + 2)) fun j _ => nthP_odd (by omega)
    have h4 : 4 ∣ ∏ j ∈ range (k' + 2), (nthP (n0 + j) + 1) := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
      rcases nthP_odd (show 1 ≤ n0 + k' by omega) with ⟨u, hu⟩
      rcases nthP_odd (show 1 ≤ n0 + (k' + 1) by omega) with ⟨v, hv⟩
      have hdvd : 4 ∣ (nthP (n0 + k') + 1) * (nthP (n0 + (k' + 1)) + 1) :=
        ⟨(u + 1) * (v + 1), by rw [hu, hv]; ring⟩
      exact dvd_mul_of_dvd_right hdvd _
    rw [hsig] at h4
    rcases hoddM with ⟨w, hw⟩
    rcases h4 with ⟨z, hz⟩
    omega

private lemma witness_mem_A396829 {n k : ℕ} (hk : 1 ≤ k)
    (hgt : 2 < consProd (n - 1) k) :
    ∃ m : ℕ, Squarefree m ∧ m.minFac = nthP (n - 1) ∧
      m.primeFactors.card = k ∧ 2 * m < ∑ d ∈ m.divisors, d := by
  set n0 := n - 1
  set M := ∏ j ∈ range k, nthP (n0 + j)
  have hMpos : 0 < M := Finset.prod_pos fun j _ => nthP_pos _
  have hsq : Squarefree M := by
    have : ∀ (s : Finset ℕ), Squarefree (∏ j ∈ s, nthP (n0 + j)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => exact squarefree_one
      | cons a s has ih =>
        rw [Finset.prod_cons]
        refine (Nat.squarefree_mul ?_).mpr ⟨(nthP_prime _).squarefree, ih⟩
        refine Nat.Coprime.prod_right fun j hj => ?_
        refine (Nat.coprime_primes (nthP_prime _) (nthP_prime _)).mpr fun heq => has ?_
        have : a = j := by have := nthP_injective heq; omega
        exact this ▸ hj
    exact this (range k)
  have hpf : M.primeFactors = (range k).image (fun j => nthP (n0 + j)) := by
    have : ∀ (s : Finset ℕ),
        (∏ j ∈ s, nthP (n0 + j)).primeFactors = s.image (fun j => nthP (n0 + j)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.prod_cons, Finset.cons_eq_insert, Finset.image_insert,
          Nat.primeFactors_mul (nthP_pos _).ne'
            (Finset.prod_ne_zero_iff.mpr fun j _ => (nthP_pos _).ne'),
          (nthP_prime _).primeFactors, ih, Finset.singleton_union]
    exact this (range k)
  have hcard : M.primeFactors.card = k := by
    rw [hpf, Finset.card_image_of_injOn
      (fun a _ b _ h => by have := nthP_injective h; omega), Finset.card_range]
  have hmin : M.minFac = nthP n0 := by
    have hne1 : M ≠ 1 := by
      intro h1
      have : M.primeFactors.card = 0 := by simp [h1]
      omega
    have hmfp : M.minFac.Prime := Nat.minFac_prime hne1
    have hmem : M.minFac ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmfp, Nat.minFac_dvd M, hMpos.ne'⟩
    rw [hpf, mem_image] at hmem
    rcases hmem with ⟨j, _, hj⟩
    have hge : nthP n0 ≤ M.minFac := by
      rw [← hj]
      exact nthP_strictMono.monotone (by omega)
    have hdvd0 : nthP n0 ∣ M := by
      have h0 : 0 ∈ range k := mem_range.mpr hk
      simpa using Finset.dvd_prod_of_mem (fun j => nthP (n0 + j)) h0
    have hle : M.minFac ≤ nthP n0 := Nat.minFac_le_of_dvd (nthP_prime n0).two_le hdvd0
    omega
  have habund : 2 * M < ∑ d ∈ M.divisors, d := by
    rw [abundant_iff_abund hMpos, abund_prod_cons]
    exact hgt
  exact ⟨M, hsq, hmin, hcard, habund⟩

private lemma squarefree_abund_le_consProd {m n0 k : ℕ} (hsq : Squarefree m)
    (hmin : m.minFac = nthP n0) (hcard : m.primeFactors.card = k) :
    abund m ≤ consProd n0 k := by
  have hm0 : m ≠ 0 := hsq.ne_zero
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = k := by rw [Finset.length_sort, hcard]
  have hnodup : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) :=
    List.Pairwise.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne)
      (Finset.pairwise_sort m.primeFactors (· ≤ ·)) hnodup
  have hget_mem : ∀ j (hj : j < k), L[j]'(hlen ▸ hj) ∈ m.primeFactors := by
    intro j hj
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hget_ge : ∀ j (hj : j < k), nthP (n0 + j) ≤ L[j]'(hlen ▸ hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hmem := hget_mem 0 hj
      rw [add_zero, ← hmin]
      exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hmem).two_le
        (Nat.dvd_of_mem_primeFactors hmem)
    | succ j ih =>
      intro hj
      have hj0 : j < k := by omega
      have hlt : L[j]'(hlen ▸ hj0) < L[j + 1]'(hlen ▸ hj) :=
        List.pairwise_iff_getElem.mp hsorted j (j + 1) (hlen ▸ hj0) (hlen ▸ hj) (by omega)
      have hp1 : (L[j + 1]'(hlen ▸ hj)).Prime :=
        Nat.prime_of_mem_primeFactors (hget_mem (j + 1) hj)
      set c := Nat.count Nat.Prime (L[j + 1]'(hlen ▸ hj))
      have hc : nthP c = L[j + 1]'(hlen ▸ hj) := nthP_count_prime hp1
      have hgt : nthP (n0 + j) < nthP c := lt_of_le_of_lt (ih hj0) (hc.symm ▸ hlt)
      have hcj : n0 + j + 1 ≤ c := by
        by_contra hle
        exact absurd (nthP_strictMono.monotone (show c ≤ n0 + j by omega)) (by omega)
      rw [← hc]
      exact nthP_strictMono.monotone (by omega)
  have hm_eq : m = ∏ p ∈ m.primeFactors, p ^ 1 := by
    simpa using (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hab : abund m = ∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹) := by
    have h1 := abund_prod_prime_pows m.primeFactors (fun p => p) (fun _ => 1)
      (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun _ _ _ _ h => h)
    rw [← hm_eq] at h1
    rw [h1]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp [abund_prime (Nat.prime_of_mem_primeFactors hp)]
  have hbij : ∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹) =
      ∏ j : Fin k, (1 + (L[j.1]'(hlen ▸ j.2) : ℝ)⁻¹) := by
    symm
    refine Finset.prod_bij (fun (j : Fin k) _ => L[j.1]'(hlen ▸ j.2))
      (fun j _ => hget_mem j.1 j.2) ?_ ?_ (fun _ _ => rfl)
    · intro j₁ _ j₂ _ heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
    · intro p hp
      have hpL : p ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpL
      exact ⟨⟨j, hlen ▸ hj⟩, mem_univ _, rfl⟩
  rw [hab, hbij, consProd, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
  have hinv : (L[j.1]'(hlen ▸ j.2) : ℝ)⁻¹ ≤ (nthP (n0 + j.1) : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (nthP_pos _)) (Nat.cast_le.mpr (hget_ge j.1 j.2))
  linarith

private lemma A396829_spec {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ A396829 n ∧ 2 < consProd (n - 1) (A396829 n) ∧
      consProd (n - 1) (A396829 n - 1) < 2 := by
  set S : Set ℕ := {k | ∃ m : ℕ, Squarefree m ∧ m.minFac = nthP (n - 1) ∧
    m.primeFactors.card = k ∧ 2 * m < ∑ d ∈ m.divisors, d}
  have hne : S.Nonempty := by
    obtain ⟨k, hk⟩ := exists_consProd_gt_two (n - 1)
    have hk1 : 1 ≤ k := by
      rcases k with _ | k'
      · simp [consProd] at hk
      · omega
    exact ⟨k, witness_mem_A396829 hk1 hk⟩
  have hmem : A396829 n ∈ S := Nat.sInf_mem hne
  rcases hmem with ⟨m, hsq, hmin, hcard, hab⟩
  have hle : abund m ≤ consProd (n - 1) (A396829 n) :=
    squarefree_abund_le_consProd hsq hmin hcard
  have hgt2 : 2 < abund m := (abundant_iff_abund (Nat.pos_of_ne_zero hsq.ne_zero)).mp hab
  have hcp_gt : 2 < consProd (n - 1) (A396829 n) := lt_of_lt_of_le hgt2 hle
  have hR1 : 1 ≤ A396829 n := by
    by_contra h0
    have hz : A396829 n = 0 := by omega
    rw [hz] at hcp_gt
    simp [consProd] at hcp_gt
  have hprev_le : consProd (n - 1) (A396829 n - 1) ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hr1 : 1 ≤ A396829 n - 1 := by
      by_contra h0
      have hz : A396829 n - 1 = 0 := by omega
      rw [hz] at hgt
      simp [consProd] at hgt
    have hmem' : A396829 n - 1 ∈ S := witness_mem_A396829 hr1 hgt
    have hmin' : A396829 n ≤ A396829 n - 1 := Nat.sInf_le hmem'
    omega
  have hne2 : consProd (n - 1) (A396829 n - 1) ≠ 2 := consProd_ne_two (by omega) _
  exact ⟨hR1, hcp_gt, lt_of_le_of_ne hprev_le hne2⟩

private lemma A396829_le_of_gt {n k : ℕ} (hgt : 2 < consProd (n - 1) k) :
    A396829 n ≤ k := by
  have hk1 : 1 ≤ k := by
    rcases k with _ | k'
    · simp [consProd] at hgt
    · omega
  exact Nat.sInf_le (witness_mem_A396829 hk1 hgt)

private lemma lt_A396829_of_le {n k : ℕ} (hn : 2 ≤ n) (hle : consProd (n - 1) k ≤ 2) :
    k < A396829 n := by
  by_contra hge
  have hgt : 2 < consProd (n - 1) (A396829 n) := (A396829_spec hn).2.1
  have hmon : consProd (n - 1) (A396829 n) ≤ consProd (n - 1) k :=
    consProd_mono_right (n - 1) (by omega)
  linarith

private lemma A396829_eq_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    A396829 n = k ↔ consProd (n - 1) (k - 1) ≤ 2 ∧ 2 < consProd (n - 1) k := by
  constructor
  · rintro rfl
    exact ⟨(A396829_spec hn).2.2.le, (A396829_spec hn).2.1⟩
  · rintro ⟨hle, hgt⟩
    have h1 := lt_A396829_of_le hn hle
    have h2 := A396829_le_of_gt hgt
    omega

private lemma A396829_mono {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hle : n₁ ≤ n₂) :
    A396829 n₁ ≤ A396829 n₂ := by
  have hgt : 2 < consProd (n₂ - 1) (A396829 n₂) := (A396829_spec (by omega)).2.1
  have hant : consProd (n₂ - 1) (A396829 n₂) ≤ consProd (n₁ - 1) (A396829 n₂) :=
    consProd_anti_left _ (by omega)
  exact A396829_le_of_gt (lt_of_lt_of_le hgt hant)

private lemma consProd_sq_le {n0 : ℕ} (hn0 : 1 ≤ n0) (k : ℕ) :
    consProd n0 k ^ 2 ≤ ((nthP n0 : ℝ) - 1 + 2 * k) / ((nthP n0 : ℝ) - 1) := by
  have hp3 : (3 : ℝ) ≤ (nthP n0 : ℝ) := by exact_mod_cast nthP_three_le hn0
  have ha1 : (0 : ℝ) < (nthP n0 : ℝ) - 1 := by linarith
  induction k with
  | zero =>
    simp only [consProd, Finset.prod_range_zero, one_pow, Nat.cast_zero, mul_zero, add_zero,
      div_self ha1.ne', le_rfl]
  | succ k ih =>
    have hpge : (nthP n0 : ℝ) + 2 * k ≤ (nthP (n0 + k) : ℝ) := by
      exact_mod_cast nthP_add_ge hn0 k
    set u : ℝ := (nthP n0 : ℝ) + 2 * k
    have hu : 0 < u := by positivity
    have hu1 : 0 < u - 1 := by dsimp [u]; linarith
    have hinv : (nthP (n0 + k) : ℝ)⁻¹ ≤ u⁻¹ := inv_anti₀ hu hpge
    have hfactor : (1 + (nthP (n0 + k) : ℝ)⁻¹) ^ 2 ≤ (u + 1) / (u - 1) := by
      have h1 : (1 + (nthP (n0 + k) : ℝ)⁻¹) ^ 2 ≤ (1 + u⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : (1 + u⁻¹) ^ 2 ≤ (u + 1) / (u - 1) := by
        rw [le_div_iff₀ hu1]
        have heq : (1 + u⁻¹) ^ 2 * (u - 1) = u + 1 - u⁻¹ - (u ^ 2)⁻¹ := by
          field_simp
          ring
        rw [heq]
        have : 0 ≤ u⁻¹ + (u ^ 2)⁻¹ := by positivity
        linarith
      exact h1.trans h2
    rw [consProd, Finset.prod_range_succ, mul_pow]
    change consProd n0 k ^ 2 * (1 + (nthP (n0 + k) : ℝ)⁻¹) ^ 2 ≤ _
    calc consProd n0 k ^ 2 * (1 + (nthP (n0 + k) : ℝ)⁻¹) ^ 2
        ≤ ((u - 1) / ((nthP n0 : ℝ) - 1)) * ((u + 1) / (u - 1)) := by
          refine mul_le_mul ?_ hfactor (by positivity) (div_nonneg hu1.le ha1.le)
          simpa [u, sub_add_eq_add_sub] using ih
      _ = ((nthP n0 : ℝ) - 1 + 2 * (k + 1 : ℕ)) / ((nthP n0 : ℝ) - 1) := by
          rw [div_mul_div_cancel₀' hu1.ne']
          dsimp [u]
          push_cast
          ring

private lemma two_mul_A396829_ge {n : ℕ} (hn : 2 ≤ n) :
    3 * nthP (n - 1) - 1 ≤ 2 * A396829 n := by
  have hgt : 2 < consProd (n - 1) (A396829 n) := (A396829_spec hn).2.1
  have hpos : 0 < consProd (n - 1) (A396829 n) := consProd_pos _ _
  have hsq : (4 : ℝ) < consProd (n - 1) (A396829 n) ^ 2 := by nlinarith
  have hle := consProd_sq_le (show 1 ≤ n - 1 by omega) (A396829 n)
  have hp3 : (3 : ℝ) ≤ (nthP (n - 1) : ℝ) := by
    exact_mod_cast nthP_three_le (show 1 ≤ n - 1 by omega)
  have hlt : 4 * ((nthP (n - 1) : ℝ) - 1) < (nthP (n - 1) : ℝ) - 1 + 2 * (A396829 n : ℝ) :=
    (lt_div_iff₀ (by linarith)).mp (lt_of_lt_of_le hsq hle)
  have hnat : 3 * nthP (n - 1) < 2 * A396829 n + 3 := by
    have : 3 * (nthP (n - 1) : ℝ) < 2 * (A396829 n : ℝ) + 3 := by linarith
    exact_mod_cast this
  rcases nthP_odd (show 1 ≤ n - 1 by omega) with ⟨u, hu⟩
  omega

/-- Upper-bound step: `A337474 (nthP (A396829 n - 1)) = n` for every `n ≥ 2`. -/
private lemma abund_shift_iter_infl {m N : ℕ}
    (hN : ∀ p ∈ m.primeFactors, p < nthP N) (k : ℕ) :
    abund (shift^[k] (infl m)) = ∏ j ∈ range N, abund (nthP (k + j) ^ tailExp m j) := by
  rw [shift_iter_infl hN k]
  exact abund_prod_prime_pows (range N) (fun j => nthP (k + j)) (tailExp m)
    (fun j _ => nthP_prime _) (fun a _ b _ h => by have := nthP_injective h; omega)

private lemma shift_iter_infl_pos {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    0 < shift^[k] (infl m) := by
  have hN : ∃ N, ∀ p ∈ m.primeFactors, p < nthP N := by
    refine ⟨m + 1, fun p hp => ?_⟩
    have hle : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.dvd_of_mem_primeFactors hp)
    have hge : m + 1 ≤ nthP (m + 1) := nthP_strictMono.id_le (m + 1)
    omega
  rcases hN with ⟨N, hN⟩
  rw [shift_iter_infl hN k]
  exact Finset.prod_pos fun j _ => pow_pos (nthP_pos _) _

private lemma abund_shift_iter_anti {m : ℕ} (hm : m ≠ 0) :
    Antitone (fun k => abund (shift^[k] (infl m))) := by
  intro k₁ k₂ hle
  have hN : ∀ p ∈ m.primeFactors, p < nthP (m + 1) := fun p hp => by
    have hpm : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.dvd_of_mem_primeFactors hp)
    have hge : m + 1 ≤ nthP (m + 1) := nthP_strictMono.id_le (m + 1)
    omega
  dsimp only
  rw [abund_shift_iter_infl hN k₁, abund_shift_iter_infl hN k₂]
  refine Finset.prod_le_prod (fun j _ => (abund_prime_pow_pos (nthP_prime _) _).le) fun j _ => ?_
  exact abund_prime_pow_anti (nthP_prime _) (nthP_prime _)
    (nthP_strictMono.monotone (by omega)) _

private lemma A337474_nthP_A396829 {n : ℕ} (hn : 2 ≤ n) :
    A337474 (nthP (A396829 n - 1)) = n := by
  set n0 := n - 1
  set R := A396829 n
  obtain ⟨hR1, hgt, hlt⟩ := A396829_spec hn
  have hRsub : R - 1 + 1 = R := by omega
  have hab_k : ∀ k : ℕ, abund (shift^[k] (infl (nthP (R - 1)))) = consProd k R := by
    intro k
    rw [shift_iter_infl_nthP (R - 1) k, hRsub, abund_prod_cons]
  have hdef_n : IsDeficient (shift^[n] (infl (nthP (R - 1)))) := by
    rw [isDeficient_iff_abund (shift_iter_infl_pos (nthP_pos _).ne' n), hab_k n]
    have h2R : 3 * nthP n0 - 1 ≤ 2 * R := two_mul_A396829_ge hn
    set q := nthP (n0 + (R - 1))
    set q' := nthP (n0 + R)
    have hq_ge : 2 * nthP n0 + 1 ≤ q := by
      have h1 := nthP_add_ge (show 1 ≤ n0 by omega) (R - 1)
      have hp3 : 3 ≤ nthP n0 := nthP_three_le (show 1 ≤ n0 by omega)
      dsimp [q]
      omega
    have hqq' : q + 2 ≤ q' := by
      have hlt' : q < q' := nthP_strictMono (by omega)
      rcases nthP_odd (show 1 ≤ n0 + (R - 1) by omega) with ⟨u, hu⟩
      rcases nthP_odd (show 1 ≤ n0 + R by omega) with ⟨v, hv⟩
      change nthP (n0 + (R - 1)) + 2 ≤ nthP (n0 + R)
      omega
    have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (nthP_pos _)
    have hq'r : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr (nthP_pos _)
    have hpr : (0 : ℝ) < (nthP n0 : ℝ) := Nat.cast_pos.mpr (nthP_pos _)
    have hratio : (1 + (q : ℝ)⁻¹) * (1 + (q' : ℝ)⁻¹) ≤ 1 + (nthP n0 : ℝ)⁻¹ := by
      have hq'inv : (q' : ℝ)⁻¹ ≤ ((q : ℝ) + 2)⁻¹ :=
        inv_anti₀ (by linarith) (by exact_mod_cast hqq')
      have h1 : (1 + (q : ℝ)⁻¹) * (1 + (q' : ℝ)⁻¹) ≤
          (1 + (q : ℝ)⁻¹) * (1 + ((q : ℝ) + 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (1 + (q : ℝ)⁻¹) * (1 + ((q : ℝ) + 2)⁻¹) ≤ 1 + 2 / (q : ℝ) := by
        have hq2 : (0 : ℝ) < (q : ℝ) + 2 := by linarith
        have heq : (1 + (q : ℝ)⁻¹) * (1 + ((q : ℝ) + 2)⁻¹) =
            1 + 2 / (q : ℝ) - 1 / ((q : ℝ) * ((q : ℝ) + 2)) := by
          field_simp
          ring
        rw [heq]
        have : 0 ≤ 1 / ((q : ℝ) * ((q : ℝ) + 2)) := by positivity
        linarith
      have h3 : 2 / (q : ℝ) ≤ (nthP n0 : ℝ)⁻¹ := by
        rw [div_le_iff₀ hqr, ← div_eq_inv_mul, le_div_iff₀ hpr]
        have : 2 * (nthP n0 : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_ge
        linarith
      linarith
    have hident : consProd n R * (1 + (nthP n0 : ℝ)⁻¹) =
        consProd n0 (R - 1) * ((1 + (q : ℝ)⁻¹) * (1 + (q' : ℝ)⁻¹)) := by
      have hn_eq : n = n0 + 1 := by omega
      have hshift : (1 + (nthP n0 : ℝ)⁻¹) * consProd (n0 + 1) R = consProd n0 (R + 1) := by
        unfold consProd
        rw [Finset.prod_range_succ']
        simp only [add_zero]
        have : ∏ k ∈ range R, (1 + (nthP (n0 + (k + 1)) : ℝ)⁻¹) =
            ∏ k ∈ range R, (1 + (nthP (n0 + 1 + k) : ℝ)⁻¹) :=
          Finset.prod_congr rfl fun k _ => by rw [show n0 + (k + 1) = n0 + 1 + k by omega]
        rw [this, mul_comm]
      have hsplit : consProd n0 (R + 1) =
          consProd n0 (R - 1) * ((1 + (q : ℝ)⁻¹) * (1 + (q' : ℝ)⁻¹)) := by
        rw [show R + 1 = (R - 1) + 1 + 1 by omega]
        unfold consProd
        rw [Finset.prod_range_succ, Finset.prod_range_succ, show R - 1 + 1 = R by omega, mul_assoc]
      rw [hn_eq, mul_comm, hshift, hsplit]
    have hle : consProd n R * (1 + (nthP n0 : ℝ)⁻¹) ≤
        consProd n0 (R - 1) * (1 + (nthP n0 : ℝ)⁻¹) := by
      rw [hident]
      exact mul_le_mul_of_nonneg_left hratio (consProd_pos _ _).le
    have hcn_le : consProd n R ≤ consProd n0 (R - 1) :=
      le_of_mul_le_mul_right hle (by positivity)
    exact lt_of_le_of_lt hcn_le hlt
  have hnot_lt : ∀ k < n, ¬ IsDeficient (shift^[k] (infl (nthP (R - 1)))) := by
    intro k hk hdef
    rw [isDeficient_iff_abund (shift_iter_infl_pos (nthP_pos _).ne' k), hab_k k] at hdef
    have hge : consProd n0 R ≤ consProd k R := consProd_anti_left R (by omega)
    linarith
  have hle_n : A337474 (nthP (R - 1)) ≤ n := Nat.sInf_le hdef_n
  have hge_n : n ≤ A337474 (nthP (R - 1)) := by
    have hne : ({k | IsDeficient (shift^[k] (infl (nthP (R - 1))))} : Set ℕ).Nonempty :=
      ⟨n, hdef_n⟩
    have hmem : IsDeficient (shift^[A337474 (nthP (R - 1))] (infl (nthP (R - 1)))) :=
      Nat.sInf_mem hne
    by_contra hlt'
    exact hnot_lt _ (by omega) hmem
  omega

private lemma a_eq_nthP_of_below {n : ℕ} (hn : 2 ≤ n)
    (hbelow : ∀ m : ℕ, 1 ≤ m → m < nthP (A396829 n - 1) →
      abund (shift^[n - 1] (infl m)) < 2) :
    a n = nthP (A396829 n - 1) := by
  set M := nthP (A396829 n - 1)
  have hmem : M ∈ ({m | 1 ≤ m ∧ A337474 m = n} : Set ℕ) :=
    ⟨Nat.succ_le_of_lt (nthP_pos _), A337474_nthP_A396829 hn⟩
  have hle : a n ≤ M := Nat.sInf_le hmem
  have hgot : 1 ≤ a n ∧ A337474 (a n) = n := Nat.sInf_mem (s := {m | 1 ≤ m ∧ A337474 m = n})
    ⟨M, hmem⟩
  by_contra hne
  have hlt : a n < M := by omega
  have hdef : IsDeficient (shift^[n - 1] (infl (a n))) :=
    (isDeficient_iff_abund (shift_iter_infl_pos (by omega) (n - 1))).mpr
      (hbelow (a n) hgot.1 hlt)
  have hA_le : A337474 (a n) ≤ n - 1 := Nat.sInf_le hdef
  omega

/-! ### Section 3: Reduction of `m < nthP (R - 1)` to composite gap inequality -/

private lemma prod_sq_div_sq_sub_one_le {n0 : ℕ} (hn0 : 1 ≤ n0) (t : ℕ) :
    ∏ j ∈ range t, ((nthP (n0 + j) : ℝ) ^ 2 / ((nthP (n0 + j) : ℝ) ^ 2 - 1)) ≤
      Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) := by
  have hfac : ∀ j ∈ range t,
      (nthP (n0 + j) : ℝ) ^ 2 / ((nthP (n0 + j) : ℝ) ^ 2 - 1) ≤
        Real.exp ((1 / 2 : ℝ) *
          (1 / ((nthP n0 : ℝ) - 1 + 2 * j) - 1 / ((nthP n0 : ℝ) + 1 + 2 * j))) := by
    intro j _
    set q : ℝ := (nthP (n0 + j) : ℝ)
    set u : ℝ := (nthP n0 : ℝ) + 2 * j
    have hp3 : (3 : ℝ) ≤ (nthP n0 : ℝ) := by exact_mod_cast nthP_three_le hn0
    have hqu : u ≤ q := by dsimp [u, q]; exact_mod_cast nthP_add_ge hn0 j
    have hu1 : 0 < u - 1 := by dsimp [u]; linarith
    have hq21 : 0 < q ^ 2 - 1 := by nlinarith
    have hu21 : 0 < u ^ 2 - 1 := by nlinarith
    have h1 : q ^ 2 / (q ^ 2 - 1) = 1 + 1 / (q ^ 2 - 1) := by field_simp; ring
    have h2 : 1 / (q ^ 2 - 1) ≤ 1 / (u ^ 2 - 1) :=
      one_div_le_one_div_of_le hu21 (by nlinarith)
    have h3 : 1 / (u ^ 2 - 1) = (1 / 2 : ℝ) * (1 / (u - 1) - 1 / (u + 1)) := by
      have : u + 1 ≠ 0 := by linarith
      have : u - 1 ≠ 0 := hu1.ne'
      have : u ^ 2 - 1 ≠ 0 := hu21.ne'
      field_simp
      ring
    calc q ^ 2 / (q ^ 2 - 1)
        ≤ 1 + 1 / (u ^ 2 - 1) := by linarith
      _ ≤ Real.exp (1 / (u ^ 2 - 1)) := by linarith [Real.add_one_le_exp (1 / (u ^ 2 - 1))]
      _ = Real.exp ((1 / 2 : ℝ) *
            (1 / ((nthP n0 : ℝ) - 1 + 2 * j) - 1 / ((nthP n0 : ℝ) + 1 + 2 * j))) := by
          rw [h3]
          dsimp [u]
          ring_nf
  calc ∏ j ∈ range t, ((nthP (n0 + j) : ℝ) ^ 2 / ((nthP (n0 + j) : ℝ) ^ 2 - 1))
      ≤ ∏ j ∈ range t, Real.exp ((1 / 2 : ℝ) *
          (1 / ((nthP n0 : ℝ) - 1 + 2 * j) - 1 / ((nthP n0 : ℝ) + 1 + 2 * j))) :=
        Finset.prod_le_prod (fun j _ => by
          have : (2 : ℝ) ≤ (nthP (n0 + j) : ℝ) := by exact_mod_cast nthP_two_le _
          exact div_nonneg (by positivity) (by nlinarith)) hfac
    _ = Real.exp (∑ j ∈ range t, (1 / 2 : ℝ) *
          (1 / ((nthP n0 : ℝ) - 1 + 2 * j) - 1 / ((nthP n0 : ℝ) + 1 + 2 * j))) := by
        rw [Real.exp_sum]
    _ ≤ Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) := by
        refine Real.exp_le_exp.mpr ?_
        have htele : ∀ k : ℕ,
            ∑ j ∈ range k, (1 / 2 : ℝ) *
              (1 / ((nthP n0 : ℝ) - 1 + 2 * j) - 1 / ((nthP n0 : ℝ) + 1 + 2 * j)) =
            (1 / 2 : ℝ) * (1 / ((nthP n0 : ℝ) - 1) - 1 / ((nthP n0 : ℝ) - 1 + 2 * k)) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            have : (nthP n0 : ℝ) - 1 + 2 * (k + 1 : ℕ) = (nthP n0 : ℝ) + 1 + 2 * (k : ℝ) := by
              push_cast; ring
            rw [this]
            ring
        rw [htele t]
        have hp3 : (3 : ℝ) ≤ (nthP n0 : ℝ) := by exact_mod_cast nthP_three_le hn0
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        have hpos : 0 ≤ 1 / ((nthP n0 : ℝ) - 1 + 2 * (t : ℝ)) :=
          div_nonneg zero_le_one (by linarith)
        have heq : (1 / 2 : ℝ) * (1 / ((nthP n0 : ℝ) - 1)) =
            1 / (2 * ((nthP n0 : ℝ) - 1)) := by rw [one_div_mul_one_div]
        linarith

private lemma exp_half_inv_le {a : ℕ} (ha : 3 ≤ a) :
    Real.exp (1 / (2 * ((a : ℝ) - 1))) ≤ 1 + 1 / (2 * (a : ℝ) - 3) := by
  have har : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  set u : ℝ := 1 / (2 * ((a : ℝ) - 1))
  have ha1 : (0 : ℝ) < 2 * ((a : ℝ) - 1) := by linarith
  have hu1 : 0 < 1 - u := by
    have : 1 - u = (2 * (a : ℝ) - 3) / (2 * ((a : ℝ) - 1)) := by
      dsimp [u]; rw [one_sub_div ha1.ne']; ring
    rw [this]
    exact div_pos (by linarith) ha1
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp u * (1 - u) ≤ 1 := by
    calc Real.exp u * (1 - u)
        ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : Real.exp u ≤ 1 / (1 - u) := (le_div_iff₀ hu1).mpr h2
  have h4 : 1 / (1 - u) = 1 + 1 / (2 * (a : ℝ) - 3) := by
    have h1u : 1 - u = (2 * (a : ℝ) - 3) / (2 * ((a : ℝ) - 1)) := by
      dsimp [u]; rw [one_sub_div ha1.ne']; ring
    have h23 : (2 * (a : ℝ) - 3) ≠ 0 := by linarith
    rw [h1u, one_div_div, one_add_div h23]
    ring
  rwa [h4] at h3

private lemma abund_composite_bound {n m s : ℕ} (hn : 2 ≤ n)
    (hs_max : ∀ p ∈ m.primeFactors, p ≤ nthP s) (hsR : s + 1 ≤ A396829 n - 1) :
    abund (shift^[n - 1] (infl m)) ≤
      consProd (n - 1) (A396829 n - 1) *
        Real.exp (1 / (2 * ((nthP (n - 1) : ℝ) - 1))) /
        (1 + ((A396829 n - 2 - s : ℕ) : ℝ) / (nthP (n - 1 + (A396829 n - 2)) : ℝ)) := by
  set n0 := n - 1
  set R := A396829 n
  have hN : ∀ p ∈ m.primeFactors, p < nthP (s + 1) := fun p hp =>
    lt_of_le_of_lt (hs_max p hp) (nthP_strictMono (Nat.lt_succ_self s))
  rw [abund_shift_iter_infl hN n0]
  have hstep1 : ∏ j ∈ range (s + 1), abund (nthP (n0 + j) ^ tailExp m j) ≤
      consProd n0 (s + 1) *
        ∏ j ∈ range (s + 1),
          ((nthP (n0 + j) : ℝ) ^ 2 / ((nthP (n0 + j) : ℝ) ^ 2 - 1)) := by
    rw [consProd, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun j _ => (abund_prime_pow_pos (nthP_prime _) _).le) fun j _ => ?_
    rw [← div_eq_one_add_inv_mul (nthP_prime (n0 + j))]
    exact (abund_prime_pow_lt_div (nthP_prime (n0 + j)) _).le
  have hstep2 : consProd n0 (s + 1) *
      ∏ j ∈ range (s + 1), ((nthP (n0 + j) : ℝ) ^ 2 / ((nthP (n0 + j) : ℝ) ^ 2 - 1)) ≤
      consProd n0 (s + 1) * Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) :=
    mul_le_mul_of_nonneg_left (prod_sq_div_sq_sub_one_le (by omega) (s + 1)) (consProd_pos _ _).le
  set K := R - 1 - (s + 1)
  have hKeq : K = R - 2 - s := by omega
  have hsplit : consProd n0 (R - 1) =
      consProd n0 (s + 1) * ∏ t ∈ range K, (1 + (nthP (n0 + (s + 1 + t)) : ℝ)⁻¹) := by
    rw [show R - 1 = (s + 1) + K by omega]
    unfold consProd
    rw [Finset.prod_range_add]
  have htail : 1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ) ≤
      ∏ t ∈ range K, (1 + (nthP (n0 + (s + 1 + t)) : ℝ)⁻¹) := by
    calc 1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ)
        = 1 + ∑ _t ∈ range K, (nthP (n0 + (R - 2)) : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hKeq, div_eq_mul_inv]
      _ ≤ 1 + ∑ t ∈ range K, (nthP (n0 + (s + 1 + t)) : ℝ)⁻¹ := by
          refine add_le_add_right (Finset.sum_le_sum fun t ht => ?_) 1
          rw [mem_range] at ht
          exact inv_anti₀ (Nat.cast_pos.mpr (nthP_pos _))
            (Nat.cast_le.mpr (nthP_strictMono.monotone (by omega)))
      _ ≤ ∏ t ∈ range K, (1 + (nthP (n0 + (s + 1 + t)) : ℝ)⁻¹) :=
          one_add_sum_le_prod (range K) _ fun _ _ => by positivity
  have hden_pos : (0 : ℝ) < 1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ) := by positivity
  have hstep3 : consProd n0 (s + 1) ≤
      consProd n0 (R - 1) / (1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ)) := by
    rw [le_div_iff₀ hden_pos, hsplit]
    exact mul_le_mul_of_nonneg_left htail (consProd_pos _ _).le
  calc ∏ j ∈ range (s + 1), abund (nthP (n0 + j) ^ tailExp m j)
      ≤ consProd n0 (s + 1) * Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) := hstep1.trans hstep2
    _ ≤ (consProd n0 (R - 1) / (1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ))) *
          Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_right hstep3 (Real.exp_pos _).le
    _ = _ := by rw [div_mul_eq_mul_div]

/-- Master reduction for `n ≥ 4`: `a n = nthP (A396829 n - 1)` follows whenever the prime-gap
ratio `(R - 2 - s) / nthP (n - 1 + (R - 2))` beats `1 / (2 * nthP (n - 1) - 3)` for every `s`
with `2 * nthP s < nthP (R - 1)`. -/

private def gprod_lt_two (n : ℕ) : Prop :=
  (∏ j ∈ Finset.range (Nat.primeCounting (nthP (A396829 n - 1) / 2)),
    (nthP (n - 1 + j) : ℚ) / ((nthP (n - 1 + j) : ℚ) - 1)) < 2

private lemma prod_div_lt_two_of_gap_bound {n : ℕ} (hn : 2 ≤ n)
    (hgap : ∀ s : ℕ, 2 * nthP s < nthP (A396829 n - 1) →
      1 / (2 * (nthP (n - 1) : ℝ) - 3) ≤
        ((A396829 n - 2 - s : ℕ) : ℝ) / (nthP (n - 1 + (A396829 n - 2)) : ℝ)) :
    gprod_lt_two n := by
  unfold gprod_lt_two
  set n0 := n - 1
  set R := A396829 n
  set Q := nthP (R - 1)
  have hspec := A396829_spec hn
  have hprev : consProd n0 (R - 1) < 2 := hspec.2.2
  rcases hc : Nat.primeCounting (Q / 2) with _ | s
  · simp
  · have hR2 : 2 ≤ R := by
      by_contra hlt
      have hR1 : R = 1 := by omega
      have hcp : consProd n0 1 < 2 := by
        simp only [consProd, Finset.prod_range_one, add_zero]
        have hp3 : (3 : ℝ) ≤ (nthP n0 : ℝ) := by exact_mod_cast nthP_three_le (by omega)
        have hinv : (nthP n0 : ℝ)⁻¹ ≤ (1 / 3 : ℝ) := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          norm_num; exact nthP_three_le (by omega)
        linarith
      have hgt2 : 2 < consProd n0 1 := by
        simpa [n0, R, hR1] using hspec.2.1
      linarith
    have hQ_gt2 : 2 < Q := by
      have h := nthP_strictMono (show 0 < R - 1 by omega)
      rw [nthP_zero] at h
      exact h
    have hQ_odd : Odd Q := (nthP_prime (R - 1)).odd_of_ne_two (by omega)
    have hns_le : nthP s ≤ Q / 2 := by
      by_contra hgt
      have hle : Q / 2 + 1 ≤ nthP s := by omega
      have hcnt : Nat.count Nat.Prime (Q / 2 + 1) ≤ Nat.count Nat.Prime (nthP s) :=
        Nat.count_monotone Nat.Prime hle
      have hcs : Nat.count Nat.Prime (nthP s) = s := Nat.primeCounting'_nth_eq s
      change Nat.count Nat.Prime (Q / 2 + 1) = s + 1 at hc
      omega
    have h2s : 2 * nthP s < Q := by
      obtain ⟨k, hk⟩ := hQ_odd
      omega
    have hsR : s + 1 ≤ R - 1 := by
      have hlt : nthP s < nthP (R - 1) := by have := nthP_pos s; omega
      have : s < R - 1 := by
        by_contra hge
        exact absurd (nthP_strictMono.monotone (show R - 1 ≤ s by omega)) (by omega)
      omega
    suffices hreal : ((∏ j ∈ Finset.range (s + 1),
        (nthP (n0 + j) : ℚ) / ((nthP (n0 + j) : ℚ) - 1) : ℚ) : ℝ) < (2 : ℝ) by
      exact_mod_cast hreal
    push_cast
    have hstep1 : ∏ j ∈ range (s + 1), ((nthP (n0 + j) : ℝ) / ((nthP (n0 + j) : ℝ) - 1)) =
        consProd n0 (s + 1) *
          ∏ j ∈ range (s + 1), ((nthP (n0 + j) : ℝ) ^ 2 / ((nthP (n0 + j) : ℝ) ^ 2 - 1)) := by
      rw [consProd, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hp2 : (2 : ℝ) ≤ (nthP (n0 + j) : ℝ) := by exact_mod_cast (nthP_prime (n0 + j)).two_le
      have hp0 : (nthP (n0 + j) : ℝ) ≠ 0 := by linarith
      have hp1 : (nthP (n0 + j) : ℝ) - 1 ≠ 0 := by linarith
      have hp2ne : (nthP (n0 + j) : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [hp0, hp1, hp2ne]
      ring
    have hstep2 : consProd n0 (s + 1) *
        ∏ j ∈ range (s + 1), ((nthP (n0 + j) : ℝ) ^ 2 / ((nthP (n0 + j) : ℝ) ^ 2 - 1)) ≤
        consProd n0 (s + 1) * Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) :=
      mul_le_mul_of_nonneg_left (prod_sq_div_sq_sub_one_le (by omega) (s + 1)) (consProd_pos _ _).le
    set K := R - 1 - (s + 1)
    have hKeq : K = R - 2 - s := by omega
    have hsplit : consProd n0 (R - 1) =
        consProd n0 (s + 1) * ∏ t ∈ range K, (1 + (nthP (n0 + (s + 1 + t)) : ℝ)⁻¹) := by
      rw [show R - 1 = (s + 1) + K by omega]
      unfold consProd
      rw [Finset.prod_range_add]
    have htail : 1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ) ≤
        ∏ t ∈ range K, (1 + (nthP (n0 + (s + 1 + t)) : ℝ)⁻¹) := by
      calc 1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ)
          = 1 + ∑ _t ∈ range K, (nthP (n0 + (R - 2)) : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hKeq, div_eq_mul_inv]
        _ ≤ 1 + ∑ t ∈ range K, (nthP (n0 + (s + 1 + t)) : ℝ)⁻¹ := by
            refine add_le_add_right (Finset.sum_le_sum fun t ht => ?_) 1
            rw [mem_range] at ht
            exact inv_anti₀ (Nat.cast_pos.mpr (nthP_pos _))
              (Nat.cast_le.mpr (nthP_strictMono.monotone (by omega)))
        _ ≤ ∏ t ∈ range K, (1 + (nthP (n0 + (s + 1 + t)) : ℝ)⁻¹) :=
            one_add_sum_le_prod (range K) _ fun _ _ => by positivity
    have hden_pos : (0 : ℝ) < 1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ) := by
      positivity
    have hstep3 : consProd n0 (s + 1) ≤
        consProd n0 (R - 1) / (1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ)) := by
      rw [le_div_iff₀ hden_pos, hsplit]
      exact mul_le_mul_of_nonneg_left htail (consProd_pos _ _).le
    have hexp : Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) ≤
        1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ) := by
      have h1 := exp_half_inv_le (nthP_three_le (show 1 ≤ n0 by omega))
      have h2 := hgap s h2s
      linarith
    have hrat_le : Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) /
        (1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ)) ≤ 1 :=
      (div_le_one hden_pos).mpr hexp
    calc ∏ j ∈ range (s + 1), ((nthP (n0 + j) : ℝ) / ((nthP (n0 + j) : ℝ) - 1))
        ≤ consProd n0 (s + 1) * Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) := hstep1.le.trans hstep2
      _ ≤ (consProd n0 (R - 1) / (1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ))) *
            Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_right hstep3 (Real.exp_pos _).le
      _ = consProd n0 (R - 1) * (Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) /
            (1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ))) := by ring
      _ ≤ consProd n0 (R - 1) * 1 :=
          mul_le_mul_of_nonneg_left hrat_le (consProd_pos _ _).le
      _ < 2 := by linarith

private lemma a_eq_of_gap_bound {n : ℕ} (hn : 2 ≤ n)
    (hgap : ∀ s : ℕ, 2 * nthP s < nthP (A396829 n - 1) →
      1 / (2 * (nthP (n - 1) : ℝ) - 3) ≤
        ((A396829 n - 2 - s : ℕ) : ℝ) / (nthP (n - 1 + (A396829 n - 2)) : ℝ)) :
    a n = nthP (A396829 n - 1) := by
  set n0 := n - 1
  set R := A396829 n
  have hprev : consProd n0 (R - 1) < 2 := (A396829_spec hn).2.2
  refine a_eq_nthP_of_below hn fun m hm1 hmlt => ?_
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have hN : ∀ p ∈ (1 : ℕ).primeFactors, p < nthP 0 := by simp
    rw [abund_shift_iter_infl hN n0]
    norm_num
  · by_cases hmp : m.Prime
    · set s := Nat.count Nat.Prime m
      have hsm : nthP s = m := nthP_count_prime hmp
      have hs_lt : s < R - 1 := by
        by_contra hge
        have hle := nthP_strictMono.monotone (show R - 1 ≤ s by omega)
        rw [hsm] at hle
        change m < nthP (R - 1) at hmlt
        omega
      rw [← hsm, shift_iter_infl_nthP s n0, abund_prod_cons]
      exact lt_of_le_of_lt (consProd_mono_right n0 (by omega)) hprev
    · have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      set pmax := m.primeFactors.max' hne
      have hpmax_mem : pmax ∈ m.primeFactors := Finset.max'_mem _ hne
      have hpmax_p : pmax.Prime := Nat.prime_of_mem_primeFactors hpmax_mem
      have hpmax_dvd : pmax ∣ m := Nat.dvd_of_mem_primeFactors hpmax_mem
      rcases hpmax_dvd with ⟨q, hmq⟩
      have hq2 : 2 ≤ q := by
        rcases q with _ | _ | q'
        · omega
        · simp only [zero_add, mul_one] at hmq; exact absurd (hmq ▸ hpmax_p) hmp
        · omega
      set s := Nat.count Nat.Prime pmax
      have hsp : nthP s = pmax := nthP_count_prime hpmax_p
      have h2s : 2 * nthP s < nthP (R - 1) := by
        change m < nthP (R - 1) at hmlt
        rw [hsp]
        nlinarith
      have hsR : s + 1 ≤ R - 1 := by
        have hlt : nthP s < nthP (R - 1) := by have := nthP_pos s; omega
        have : s < R - 1 := by
          by_contra hge
          exact absurd (nthP_strictMono.monotone (show R - 1 ≤ s by omega)) (by omega)
        omega
      have hs_max : ∀ p ∈ m.primeFactors, p ≤ nthP s := fun p hp => by
        rw [hsp]
        exact Finset.le_max' _ p hp
      have hab := abund_composite_bound hn hs_max hsR
      have hexp : Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) ≤
          1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ) := by
        have h1 := exp_half_inv_le (nthP_three_le (show 1 ≤ n0 by omega))
        have h2 := hgap s h2s
        linarith
      have hden_pos : (0 : ℝ) < 1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ) := by
        positivity
      have hrat_le : Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) /
          (1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ)) ≤ 1 :=
        (div_le_one hden_pos).mpr hexp
      calc abund (shift^[n0] (infl m))
          ≤ consProd n0 (R - 1) * (Real.exp (1 / (2 * ((nthP n0 : ℝ) - 1))) /
              (1 + ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ))) := by
            simpa [mul_div_assoc] using hab
        _ ≤ consProd n0 (R - 1) * 1 :=
            mul_le_mul_of_nonneg_left hrat_le (consProd_pos _ _).le
        _ < 2 := by linarith

/-! ### Section 4: Self-contained Chebyshev (1852) bounds and zero-integral Mertens estimate -/

private lemma log_one_add_div_one_sub_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤
        2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + (u ^ 9 / 9) * (1 - u ^ 2)⁻¹) := by
  have hsub : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  set term : ℕ → ℝ := fun k => 2 * (1 / (2 * (k : ℝ) + 1) * u ^ (2 * k + 1))
  have hsum : HasSum term (Real.log (1 + u) - Real.log (1 - u)) := by
    simpa only [term, mul_assoc] using
      Real.hasSum_log_sub_log_of_abs_lt_one (by rw [abs_of_pos hu0]; exact hu1)
  have hnn : ∀ k, 0 ≤ term k := fun k => by dsimp [term]; positivity
  have hinit : ∑ k ∈ range 4, term k = 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, term]
    norm_num
    ring
  have hlo : 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) ≤ Real.log ((1 + u) / (1 - u)) := by
    rw [hsub, ← hinit]
    rw [← hsum.tsum_eq]; exact hsum.summable.sum_le_tsum (range 4) fun k _ => hnn k
  have hshift : HasSum (fun k : ℕ => term (k + 4))
      (Real.log (1 + u) - Real.log (1 - u) - ∑ k ∈ range 4, term k) :=
    (hasSum_nat_add_iff' 4).mpr hsum
  have hgeom : HasSum (fun k : ℕ => (2 * u ^ 9 / 9) * (u ^ 2) ^ k)
      ((2 * u ^ 9 / 9) * (1 - u ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  have hdom : ∀ k : ℕ, term (k + 4) ≤ (2 * u ^ 9 / 9) * (u ^ 2) ^ k := by
    intro k
    dsimp [term]
    have hpow : u ^ (2 * (k + 4) + 1) = u ^ 9 * (u ^ 2) ^ k := by ring
    rw [hpow]
    have hden : 1 / (2 * ((k + 4 : ℕ) : ℝ) + 1) ≤ 1 / (9 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith)
    have : 0 ≤ u ^ 9 * (u ^ 2) ^ k := by positivity
    nlinarith
  have htail : Real.log (1 + u) - Real.log (1 - u) - ∑ k ∈ range 4, term k ≤
      (2 * u ^ 9 / 9) * (1 - u ^ 2)⁻¹ :=
    hasSum_le hdom hshift hgeom
  refine ⟨hlo, ?_⟩
  rw [hsub]
  rw [hinit] at htail
  linarith

private lemma log_two_bounds : (0.69314718 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.69314719 : ℝ) :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma log_three_bounds : (1.098612 : ℝ) < Real.log 3 ∧ Real.log 3 < (1.098613 : ℝ) := by
  obtain ⟨h1, h2⟩ := log_one_add_div_one_sub_bounds (u := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
  have heq : ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) = (3 : ℝ) / 2 := by norm_num
  rw [heq, Real.log_div (by norm_num) (by norm_num)] at h1 h2
  norm_num at h1 h2
  obtain ⟨hl2, hu2⟩ := log_two_bounds
  constructor <;> linarith

private lemma log_five_bounds : (1.609437 : ℝ) < Real.log 5 ∧ Real.log 5 < (1.609438 : ℝ) := by
  obtain ⟨h1, h2⟩ := log_one_add_div_one_sub_bounds (u := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
  have heq : ((1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ))) = (5 : ℝ) / 4 := by norm_num
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [heq, Real.log_div (by norm_num) (by norm_num), hl4] at h1 h2
  norm_num at h1 h2
  obtain ⟨hl2, hu2⟩ := log_two_bounds
  constructor <;> linarith

private lemma log_four_bounds : (1.386294 : ℝ) < Real.log 4 ∧ Real.log 4 < (1.386296 : ℝ) := by
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  obtain ⟨h1, h2⟩ := log_two_bounds
  constructor <;> linarith

private lemma log_sub_le_inv {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log y - Real.log x ≤ (y - x) / x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [← Real.log_div hy.ne' hx.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have : y / x - 1 = (y - x) / x := by field_simp
  linarith

private lemma inv_le_log_sub {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / y ≤ Real.log y - Real.log x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h2 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h2
  have heq : 1 - x / y = (y - x) / y := by field_simp
  linarith

private def chebE : ℕ := 2 ^ 14 * 3 ^ 9 * 5 ^ 5

private lemma log_chebE_bounds :
    (27.6387 : ℝ) < Real.log (chebE : ℝ) ∧ Real.log (chebE : ℝ) < (27.6388 : ℝ) := by
  have heq : Real.log (chebE : ℝ) =
      14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5 := by
    have hE : (chebE : ℝ) = (2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5 := by norm_num [chebE]
    rw [hE, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  rw [heq]
  obtain ⟨a1, a2⟩ := log_two_bounds
  obtain ⟨b1, b2⟩ := log_three_bounds
  obtain ⟨c1, c2⟩ := log_five_bounds
  constructor <;> linarith

/-- Chebyshev's step inequality for `f(u) = ⌊30u⌋ + ⌊u⌋ - ⌊6u⌋ - ⌊10u⌋ - ⌊15u⌋`. -/
private lemma cheb_floor_bounds (m q : ℕ) (hq : 0 < q) :
    (6 * m) / q + (10 * m) / q + (15 * m) / q ≤ (30 * m) / q + m / q ∧
      (30 * m) / q + m / q ≤ (6 * m) / q + (10 * m) / q + (15 * m) / q + 1 ∧
      (5 * m < q → q ≤ 30 * m →
        (30 * m) / q + m / q = (6 * m) / q + (10 * m) / q + (15 * m) / q + 1) := by
  have hsplit : ∀ c : ℕ, (c * m) / q = c * (m / q) + (c * (m % q)) / q := by
    intro c
    conv_lhs => rw [← Nat.div_add_mod m q]
    rw [mul_add, ← mul_assoc, mul_comm c q, mul_assoc, add_comm, Nat.add_mul_div_left _ _ hq,
      add_comm]
  have hr : m % q < q := Nat.mod_lt m hq
  set r := m % q
  set k := (30 * r) / q
  have hk_lt : k < 30 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have hk_lo : q * k ≤ 30 * r := Nat.mul_div_le (30 * r) q
  have hk_hi : 30 * r < q * (k + 1) := Nat.lt_mul_div_succ (30 * r) hq
  have h6_lo : k / 5 ≤ (6 * r) / q :=
    (Nat.le_div_iff_mul_le hq).mpr (by have := Nat.div_mul_le_self k 5; nlinarith)
  have h6_hi : (6 * r) / q ≤ k / 5 := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr ?_)
    have : 5 * (k / 5 + 1) ≥ k + 1 := by omega
    nlinarith
  have h10_lo : k / 3 ≤ (10 * r) / q :=
    (Nat.le_div_iff_mul_le hq).mpr (by have := Nat.div_mul_le_self k 3; nlinarith)
  have h10_hi : (10 * r) / q ≤ k / 3 := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr ?_)
    have : 3 * (k / 3 + 1) ≥ k + 1 := by omega
    nlinarith
  have h15_lo : k / 2 ≤ (15 * r) / q :=
    (Nat.le_div_iff_mul_le hq).mpr (by have := Nat.div_mul_le_self k 2; nlinarith)
  have h15_hi : (15 * r) / q ≤ k / 2 := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr ?_)
    have : 2 * (k / 2 + 1) ≥ k + 1 := by omega
    nlinarith
  have h6 : (6 * r) / q = k / 5 := by omega
  have h10 : (10 * r) / q = k / 3 := by omega
  have h15 : (15 * r) / q = k / 2 := by omega
  have hstep1 : ∀ K : ℕ, K < 30 → K / 5 + K / 3 + K / 2 ≤ K ∧ K ≤ K / 5 + K / 3 + K / 2 + 1 :=
    fun K hK => by interval_cases K <;> omega
  have hstep2 : ∀ K : ℕ, 1 ≤ K → K ≤ 5 → K = K / 5 + K / 3 + K / 2 + 1 :=
    fun K h1 h2 => by interval_cases K <;> omega
  obtain ⟨hs1a, hs1b⟩ := hstep1 k hk_lt
  rw [hsplit 6, hsplit 10, hsplit 15, hsplit 30, h6, h10, h15]
  have hk_def : (30 * r) / q = k := rfl
  rw [hk_def]
  refine ⟨by omega, by omega, fun h5 h30 => ?_⟩
  have hmq0 : m / q = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
  have hrm : r = m := Nat.mod_eq_of_lt (by omega)
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hq).mpr (by rw [hrm]; omega)
  have hk5 : k ≤ 5 := by
    by_contra hgt
    have : q * 6 ≤ 30 * r := by nlinarith
    rw [hrm] at this
    omega
  have := hstep2 k hk1 hk5
  omega

private def chebNum (m : ℕ) : ℕ := (30 * m).factorial * m.factorial

private def chebDen (m : ℕ) : ℕ := (6 * m).factorial * (10 * m).factorial * (15 * m).factorial

private lemma chebDen_pos (m : ℕ) : 0 < chebDen m := by
  unfold chebDen
  positivity

private lemma chebNum_pos (m : ℕ) : 0 < chebNum m := by
  unfold chebNum
  positivity

private lemma padicValNat_cheb (m p : ℕ) (hp : p.Prime) :
    padicValNat p (chebDen m) ≤ padicValNat p (chebNum m) ∧
      padicValNat p (chebNum m) - padicValNat p (chebDen m) ≤ Nat.log p (30 * m) ∧
      Nat.log p (30 * m) - Nat.log p (5 * m) ≤
        padicValNat p (chebNum m) - padicValNat p (chebDen m) := by
  have : Fact p.Prime := ⟨hp⟩
  set b := Nat.log p (30 * m) + 1
  have hfac : ∀ c : ℕ, c ≤ 30 →
      padicValNat p (c * m).factorial = ∑ i ∈ Finset.Ico 1 b, (c * m) / p ^ i := by
    intro c hc
    refine padicValNat_factorial ?_
    exact Nat.lt_of_le_of_lt (Nat.log_mono_right (Nat.mul_le_mul_right m hc)) (Nat.lt_succ_self _)
  have hnum : padicValNat p (chebNum m) =
      ∑ i ∈ Finset.Ico 1 b, ((30 * m) / p ^ i + m / p ^ i) := by
    unfold chebNum
    rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      hfac 30 le_rfl, show m.factorial = (1 * m).factorial by rw [one_mul],
      hfac 1 (by omega), one_mul, ← Finset.sum_add_distrib]
  have hden : padicValNat p (chebDen m) =
      ∑ i ∈ Finset.Ico 1 b, ((6 * m) / p ^ i + (10 * m) / p ^ i + (15 * m) / p ^ i) := by
    unfold chebDen
    rw [padicValNat.mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      hfac 6 (by omega), hfac 10 (by omega), hfac 15 (by omega),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hnum, hden]
  have hle : ∑ i ∈ Finset.Ico 1 b, ((6 * m) / p ^ i + (10 * m) / p ^ i + (15 * m) / p ^ i) ≤
      ∑ i ∈ Finset.Ico 1 b, ((30 * m) / p ^ i + m / p ^ i) :=
    Finset.sum_le_sum fun i _ => (cheb_floor_bounds m (p ^ i) (pow_pos hp.pos i)).1
  have hdiff : ∑ i ∈ Finset.Ico 1 b, ((30 * m) / p ^ i + m / p ^ i) -
      ∑ i ∈ Finset.Ico 1 b, ((6 * m) / p ^ i + (10 * m) / p ^ i + (15 * m) / p ^ i) =
      ∑ i ∈ Finset.Ico 1 b, (((30 * m) / p ^ i + m / p ^ i) -
        ((6 * m) / p ^ i + (10 * m) / p ^ i + (15 * m) / p ^ i)) := by
    symm
    refine Nat.eq_sub_of_add_eq ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel ?_
    exact (cheb_floor_bounds m (p ^ i) (pow_pos hp.pos i)).1
  refine ⟨hle, ?_, ?_⟩
  · rw [hdiff]
    calc ∑ i ∈ Finset.Ico 1 b, (((30 * m) / p ^ i + m / p ^ i) -
          ((6 * m) / p ^ i + (10 * m) / p ^ i + (15 * m) / p ^ i))
        ≤ ∑ _i ∈ Finset.Ico 1 b, 1 := Finset.sum_le_sum fun i _ => by
          have := (cheb_floor_bounds m (p ^ i) (pow_pos hp.pos i)).2.1
          omega
      _ = Nat.log p (30 * m) := by simp [b]
  · rw [hdiff]
    set a := Nat.log p (5 * m) + 1
    have hab : a ≤ b := Nat.succ_le_succ (Nat.log_mono_right (by omega))
    have hsub : Finset.Ico a b ⊆ Finset.Ico 1 b :=
      Finset.Ico_subset_Ico (by omega) le_rfl
    calc Nat.log p (30 * m) - Nat.log p (5 * m)
        = ∑ _i ∈ Finset.Ico a b, 1 := by simp [a, b]
      _ ≤ ∑ i ∈ Finset.Ico a b, (((30 * m) / p ^ i + m / p ^ i) -
            ((6 * m) / p ^ i + (10 * m) / p ^ i + (15 * m) / p ^ i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          have h5 : 5 * m < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt (by omega)
          have h30 : p ^ i ≤ 30 * m := by
            have hm1 : 0 < 30 * m := by
              by_contra hz
              have hm0 : m = 0 := by omega
              have hab : a = b := by simp [a, b, hm0]
              omega
            exact Nat.pow_le_of_le_log hm1.ne' (by omega)
          have := (cheb_floor_bounds m (p ^ i) (pow_pos hp.pos i)).2.2 h5 h30
          omega
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private lemma chebDen_dvd_chebNum (m : ℕ) : chebDen m ∣ chebNum m := by
  rw [← Nat.factorization_le_iff_dvd (chebDen_pos m).ne' (chebNum_pos m).ne']
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    exact (padicValNat_cheb m p hp).1
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private def chebT (m : ℕ) : ℕ := chebNum m / chebDen m

private lemma chebT_mul_den (m : ℕ) : chebT m * chebDen m = chebNum m :=
  Nat.div_mul_cancel (chebDen_dvd_chebNum m)

private lemma chebT_pos (m : ℕ) : 0 < chebT m := by
  by_contra hz
  have h0 : chebT m = 0 := by omega
  have := chebT_mul_den m
  rw [h0, zero_mul] at this
  exact (chebNum_pos m).ne' this.symm

private lemma log_nat_eq_sum_primesLE {N M : ℕ} (hN : N ≠ 0)
    (hsupp : ∀ p ∈ N.primeFactors, p ≤ M) :
    Real.log (N : ℝ) = ∑ p ∈ Nat.primesLE M, (N.factorization p : ℝ) * Real.log (p : ℝ) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
  rw [Finsupp.prod, Nat.cast_prod, Real.log_prod (fun p _ => by
    exact_mod_cast pow_ne_zero _ (Nat.pos_of_mem_primeFactors ‹_›).ne')]
  simp only [Nat.support_factorization, Nat.cast_pow, Real.log_pow]
  refine Finset.sum_subset (fun p hp => ?_) (fun p _ hnp => ?_)
  · exact Nat.mem_primesLE.mpr ⟨hsupp p hp, Nat.prime_of_mem_primeFactors hp⟩
  · have : N.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hnp
    simp [this]

private lemma psi_chebT_bounds (m : ℕ) :
    ψ ((30 * m : ℕ) : ℝ) - ψ ((5 * m : ℕ) : ℝ) ≤ Real.log (chebT m : ℝ) ∧
      Real.log (chebT m : ℝ) ≤ ψ ((30 * m : ℕ) : ℝ) := by
  have hT0 : chebT m ≠ 0 := (chebT_pos m).ne'
  have hsupp : ∀ p ∈ (chebT m).primeFactors, p ≤ 30 * m := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ chebNum m := dvd_trans (Nat.dvd_of_mem_primeFactors hp)
      ⟨chebDen m, (chebT_mul_den m).symm⟩
    unfold chebNum at hdvd
    rcases hpp.dvd_mul.mp hdvd with h1 | h2
    · exact hpp.dvd_factorial.mp h1
    · exact le_trans (hpp.dvd_factorial.mp h2) (by omega)
  have hfact : ∀ p : ℕ, p.Prime →
      (chebT m).factorization p = padicValNat p (chebNum m) - padicValNat p (chebDen m) := by
    intro p hp
    have h := congrArg (fun x => x.factorization p) (chebT_mul_den m)
    rw [Nat.factorization_mul hT0 (chebDen_pos m).ne', Finsupp.add_apply] at h
    simp only [Nat.factorization_def _ hp] at h ⊢
    omega
  rw [log_nat_eq_sum_primesLE hT0 hsupp, Chebyshev.psi_eq_sum_mul_log_prime (30 * m),
    Chebyshev.psi_eq_sum_mul_log_prime (5 * m)]
  have h5sub : ∑ p ∈ Nat.primesLE (5 * m), (Nat.log p (5 * m) : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ Nat.primesLE (30 * m), (Nat.log p (5 * m) : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_subset (fun p hp => ?_) (fun p hp hnp => ?_)
    · rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · rw [Nat.mem_primesLE] at hp hnp
      have hgt : 5 * m < p := by
        by_contra hle
        exact hnp ⟨by omega, hp.2⟩
      rw [Nat.log_of_lt hgt, Nat.cast_zero, zero_mul]
  rw [h5sub, ← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_le_sum fun p hp => ?_
    have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hlp
    rw [hfact p hpp]
    have hbd := (padicValNat_cheb m p hpp).2.2
    have hle_log : Nat.log p (5 * m) ≤ Nat.log p (30 * m) := Nat.log_mono_right (by omega)
    have : ((Nat.log p (30 * m) - Nat.log p (5 * m) : ℕ) : ℝ) ≤
        (((padicValNat p (chebNum m) - padicValNat p (chebDen m) : ℕ) : ℝ)) := by
      exact_mod_cast hbd
    rwa [Nat.cast_sub hle_log] at this
  · refine Finset.sum_le_sum fun p hp => ?_
    have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    refine mul_le_mul_of_nonneg_right ?_ hlp
    rw [hfact p hpp]
    exact_mod_cast (padicValNat_cheb m p hpp).2.1

/-- Explicit 8-factor polynomial recurrence for `chebT (m + 1) / chebT m`. -/
private def chebStepNum (m : ℕ) : ℕ :=
  2 ^ 7 * 3 ^ 3 * 5 ^ 2 *
    ((30 * m + 1) * (30 * m + 7) * (30 * m + 11) * (30 * m + 13) *
     (30 * m + 17) * (30 * m + 19) * (30 * m + 23) * (30 * m + 29))

private def chebStepDen (m : ℕ) : ℕ :=
  (3 * m + 1) * (3 * m + 2) * (2 * m + 1) *
    ((5 * m + 1) * (5 * m + 2) * (5 * m + 3) * (5 * m + 4) * (5 * m + 5))

private lemma factorial_add_step (n : ℕ) : ∀ k : ℕ,
    (n + k).factorial = n.factorial * ∏ j ∈ range k, (n + j + 1)
  | 0 => by simp
  | k + 1 => by
    rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ, factorial_add_step n k,
      Finset.prod_range_succ]
    ring

private lemma chebT_step_eq (m : ℕ) :
    chebT (m + 1) * chebStepDen m = chebT m * chebStepNum m := by
  have hfac30 : (30 * (m + 1)).factorial =
      (30 * m).factorial * (∏ j ∈ range 30, (30 * m + j + 1)) := by
    simpa [mul_add] using factorial_add_step (30 * m) 30
  have hfac15 : (15 * (m + 1)).factorial =
      (15 * m).factorial * (∏ j ∈ range 15, (15 * m + j + 1)) := by
    simpa [mul_add] using factorial_add_step (15 * m) 15
  have hfac10 : (10 * (m + 1)).factorial =
      (10 * m).factorial * (∏ j ∈ range 10, (10 * m + j + 1)) := by
    simpa [mul_add] using factorial_add_step (10 * m) 10
  have hfac6 : (6 * (m + 1)).factorial =
      (6 * m).factorial * (∏ j ∈ range 6, (6 * m + j + 1)) := by
    simpa [mul_add] using factorial_add_step (6 * m) 6
  set P15 := ∏ j ∈ range 15, (15 * m + j + 1)
  set P10 := ∏ j ∈ range 10, (10 * m + j + 1)
  set P6 := ∏ j ∈ range 6, (6 * m + j + 1)
  set P30 := ∏ j ∈ range 30, (30 * m + j + 1)
  have hcancel : P30 * (m + 1) * chebStepDen m = P6 * P10 * P15 * chebStepNum m := by
    have hP30 : P30 = (2 ^ 15 * P15) *
        (3 ^ 5 * ((10 * m + 1) * (10 * m + 3) * (10 * m + 5) * (10 * m + 7) * (10 * m + 9))) *
        (5 ^ 2 * ((6 * m + 1) * (6 * m + 5))) *
        ((30 * m + 1) * (30 * m + 7) * (30 * m + 11) * (30 * m + 13) *
         (30 * m + 17) * (30 * m + 19) * (30 * m + 23) * (30 * m + 29)) := by
      dsimp only [P30, P15]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      ring
    have hP10 : P10 = (2 ^ 5 * ((5 * m + 1) * (5 * m + 2) * (5 * m + 3) * (5 * m + 4) *
        (5 * m + 5))) *
        ((10 * m + 1) * (10 * m + 3) * (10 * m + 5) * (10 * m + 7) * (10 * m + 9)) := by
      dsimp only [P10]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      ring
    have hP6 : P6 = (2 ^ 3 * 3 ^ 2) * ((6 * m + 1) * (6 * m + 5)) *
        ((3 * m + 1) * (3 * m + 2) * (2 * m + 1) * (m + 1)) := by
      dsimp only [P6]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      ring
    rw [hP30, hP10, hP6]
    unfold chebStepNum chebStepDen
    ring
  have hden_step : chebDen (m + 1) = chebDen m * (P6 * P10 * P15) := by
    unfold chebDen
    rw [hfac6, hfac10, hfac15]
    ring
  have hnum_step : chebNum (m + 1) = chebNum m * (P30 * (m + 1)) := by
    unfold chebNum
    rw [hfac30, Nat.factorial_succ]
    ring
  refine Nat.eq_of_mul_eq_mul_right (chebDen_pos (m + 1)) ?_
  calc chebT (m + 1) * chebStepDen m * chebDen (m + 1)
      = chebT (m + 1) * chebDen (m + 1) * chebStepDen m := by ring
    _ = chebNum m * (P30 * (m + 1) * chebStepDen m) := by
        rw [chebT_mul_den, hnum_step]; ring
    _ = chebT m * chebDen m * (P6 * P10 * P15 * chebStepNum m) := by
        rw [hcancel, ← chebT_mul_den]
    _ = chebT m * chebStepNum m * chebDen (m + 1) := by
        rw [hden_step]; ring

private lemma chebStep_ineq (m : ℕ) (hm : 1 ≤ m) :
    chebStepNum m ≤ chebE * chebStepDen m ∧
      chebE * chebStepDen m * m ≤ chebStepNum m * (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  constructor
  · have hdiff : 0 ≤ (chebE * chebStepDen (k + 1) : ℤ) - (chebStepNum (k + 1) : ℤ) := by
      unfold chebE chebStepDen chebStepNum
      push_cast
      ring_nf
      positivity
    exact_mod_cast sub_nonneg.mp hdiff
  · have hdiff : 0 ≤ (chebStepNum (k + 1) * (k + 2) : ℤ) -
        (chebE * chebStepDen (k + 1) * (k + 1) : ℤ) := by
      unfold chebE chebStepDen chebStepNum
      push_cast
      ring_nf
      positivity
    exact_mod_cast sub_nonneg.mp hdiff

private lemma chebT_one_eq : chebT 1 = 77636318760 := by
  have h0 : chebT 0 = 1 := by
    refine Nat.eq_of_mul_eq_mul_right (chebDen_pos 0) ?_
    rw [chebT_mul_den 0]
    norm_num [chebNum, chebDen]
  have h1 := chebT_step_eq 0
  rw [h0, one_mul] at h1
  norm_num [chebStepNum, chebStepDen] at h1
  omega

private lemma chebT_bounds {m : ℕ} (hm : 1 ≤ m) :
    chebE ^ m ≤ 13 * m * chebT m ∧ 12 * chebT m ≤ chebE ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k with
  | zero =>
    rw [chebT_one_eq]
    norm_num [chebE]
  | succ k ih =>
    set m := k + 1
    have hm1 : 1 ≤ m := by omega
    have hden_pos : 0 < chebStepDen m := by unfold chebStepDen; positivity
    obtain ⟨hhi, hlo⟩ := chebStep_ineq m hm1
    have hstep := chebT_step_eq m
    constructor
    · refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hden_pos (by omega : 0 < m))
      calc chebE ^ (m + 1) * (chebStepDen m * m)
          = chebE ^ m * (chebE * chebStepDen m * m) := by rw [pow_succ]; ring
        _ ≤ (13 * m * chebT m) * (chebStepNum m * (m + 1)) := Nat.mul_le_mul ih.left hlo
        _ = 13 * (m + 1) * (chebT m * chebStepNum m) * m := by ring
        _ = 13 * (m + 1) * chebT (m + 1) * (chebStepDen m * m) := by rw [← hstep]; ring
    · refine Nat.le_of_mul_le_mul_right ?_ hden_pos
      calc 12 * chebT (m + 1) * chebStepDen m
          = 12 * (chebT (m + 1) * chebStepDen m) := by ring
        _ = 12 * chebT m * chebStepNum m := by rw [hstep]; ring
        _ ≤ chebE ^ m * (chebE * chebStepDen m) := Nat.mul_le_mul ih.right hhi
        _ = chebE ^ (m + 1) * chebStepDen m := by rw [pow_succ]; ring

/-- Elementary global bound `ψ x ≤ x * log 4` for all `x ≥ 0` via central binomials. -/
private lemma psi_sub_le_log_choose (n k : ℕ) (hkn : k ≤ n) (_hm : n - k ≤ k) :
    ψ (n : ℝ) - ψ (k : ℝ) ≤ Real.log ((n.choose k : ℕ) : ℝ) := by
  have hcpos : 0 < n.choose k := Nat.choose_pos hkn
  have hsupp : ∀ p ∈ (n.choose k).primeFactors, p ≤ n := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n.factorial := dvd_trans (Nat.dvd_of_mem_primeFactors hp)
      ⟨k.factorial * (n - k).factorial, by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkn]⟩
    exact hpp.dvd_factorial.mp hdvd
  rw [log_nat_eq_sum_primesLE hcpos.ne' hsupp, Chebyshev.psi_eq_sum_mul_log_prime n,
    Chebyshev.psi_eq_sum_mul_log_prime k]
  have hksub : ∑ p ∈ Nat.primesLE k, (Nat.log p k : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ Nat.primesLE n, (Nat.log p k : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_subset (fun p hp => ?_) (fun p hp hnp => ?_)
    · rw [Nat.mem_primesLE] at hp ⊢; exact ⟨by omega, hp.2⟩
    · rw [Nat.mem_primesLE] at hp hnp
      have : k < p := by by_contra hle; exact hnp ⟨by omega, hp.2⟩
      rw [Nat.log_of_lt this, Nat.cast_zero, zero_mul]
  rw [hksub, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
  have : Fact p.Prime := ⟨hpp⟩
  rw [← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
  rw [Nat.factorization_def _ hpp]
  have hpad : Nat.log p n - Nat.log p k ≤ padicValNat p (n.choose k) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial hkn
    set b := Nat.log p n + 1
    have hf1 : padicValNat p n.factorial = ∑ i ∈ Finset.Ico 1 b, n / p ^ i :=
      padicValNat_factorial (Nat.lt_succ_self _)
    have hf2 : padicValNat p k.factorial = ∑ i ∈ Finset.Ico 1 b, k / p ^ i :=
      padicValNat_factorial (Nat.lt_of_le_of_lt (Nat.log_mono_right hkn) (Nat.lt_succ_self _))
    have hf3 : padicValNat p (n - k).factorial = ∑ i ∈ Finset.Ico 1 b, (n - k) / p ^ i :=
      padicValNat_factorial (Nat.lt_of_le_of_lt (Nat.log_mono_right (by omega))
        (Nat.lt_succ_self _))
    have heq := congrArg (padicValNat p) hmul
    rw [padicValNat.mul (mul_ne_zero hcpos.ne' (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      padicValNat.mul hcpos.ne' (Nat.factorial_ne_zero _), hf1, hf2, hf3, add_assoc,
      ← Finset.sum_add_distrib] at heq
    have hpt : ∀ i ∈ Finset.Ico 1 b, k / p ^ i + (n - k) / p ^ i ≤ n / p ^ i :=
      fun i _ => by have h :=
        @Nat.div_add_div_le_add_div k (n - k) (p ^ i); rwa [Nat.add_sub_cancel' hkn] at h
    have hval : padicValNat p (n.choose k) =
        ∑ i ∈ Finset.Ico 1 b, (n / p ^ i - (k / p ^ i + (n - k) / p ^ i)) := by
      have : padicValNat p (n.choose k) + ∑ i ∈ Finset.Ico 1 b, (k / p ^ i + (n - k) / p ^ i) =
          ∑ i ∈ Finset.Ico 1 b, (n / p ^ i - (k / p ^ i + (n - k) / p ^ i)) +
            ∑ i ∈ Finset.Ico 1 b, (k / p ^ i + (n - k) / p ^ i) := by
        rw [heq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi => (Nat.sub_add_cancel (hpt i hi)).symm
      exact Nat.add_right_cancel this
    rw [hval]
    set a := Nat.log p k + 1
    have hab : a ≤ b := Nat.succ_le_succ (Nat.log_mono_right hkn)
    calc Nat.log p n - Nat.log p k
        = ∑ _i ∈ Finset.Ico a b, 1 := by simp [a, b, Nat.succ_sub_succ_eq_sub]
      _ ≤ ∑ i ∈ Finset.Ico a b, (n / p ^ i - (k / p ^ i + (n - k) / p ^ i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          have hgt : k < p ^ i := Nat.lt_pow_of_log_lt hpp.one_lt (by omega)
          have hle_n : p ^ i ≤ n := by
            have hn0 : n ≠ 0 := by
              rintro rfl; have := (Nat.mem_primesLE.mp hp).1; have := hpp.pos; omega
            exact Nat.pow_le_of_le_log hn0 (by omega)
          have hk0 : k / p ^ i = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hgt)
          have hnk0 : (n - k) / p ^ i = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
          have hn1 : 1 ≤ n / p ^ i := (Nat.le_div_iff_mul_le (pow_pos hpp.pos i)).mpr (by omega)
          omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)
  have hcast : ((Nat.log p n - Nat.log p k : ℕ) : ℝ) ≤ (padicValNat p (n.choose k) : ℝ) := by
    exact_mod_cast hpad
  rwa [Nat.cast_sub (Nat.log_mono_right hkn)] at hcast

private lemma psi_nat_le_log4 (n : ℕ) : ψ (n : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n'
    · rw [Nat.cast_zero, Chebyshev.psi_zero, zero_mul]
    · rw [Nat.cast_one, Chebyshev.psi_one, one_mul]; exact Real.log_nonneg (by norm_num)
    · set m := n' + 2
      rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
      · have hk1 : 1 ≤ k := by omega
        have hstep := psi_sub_le_log_choose (2 * k) k (by omega) (by omega)
        have hch : (2 * k).choose k ≤ 4 ^ k := by
          calc (2 * k).choose k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow (2 * k) k
            _ = 4 ^ k := by rw [pow_mul]; norm_num
        have hlog : Real.log (((2 * k).choose k : ℕ) : ℝ) ≤ (k : ℝ) * Real.log 4 := by
          calc Real.log (((2 * k).choose k : ℕ) : ℝ)
              ≤ Real.log ((4 ^ k : ℕ) : ℝ) :=
                Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
                  (by exact_mod_cast hch)
            _ = (k : ℝ) * Real.log 4 := by push_cast; rw [Real.log_pow]
        have hih := ih k (by omega)
        change ψ (m : ℝ) ≤ (m : ℝ) * Real.log 4
        rw [hk]
        push_cast at hstep ⊢
        linarith
      · have hk1 : 1 ≤ k := by omega
        have hstep := psi_sub_le_log_choose (2 * k + 1) (k + 1) (by omega) (by omega)
        have hch : (2 * k + 1).choose (k + 1) ≤ 4 ^ k := by
          have hsum : ∑ i ∈ range (2 * k + 2), (2 * k + 1).choose i = 2 ^ (2 * k + 1) :=
            Nat.sum_range_choose (2 * k + 1)
          have hpair : ({k, k + 1} : Finset ℕ) ⊆ range (2 * k + 2) := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rw [mem_range]; omega
          have hle := Finset.sum_le_sum_of_subset hpair (f := (2 * k + 1).choose)
          rw [Finset.sum_pair (by omega), hsum] at hle
          have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
            have hs := Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)
            rwa [show 2 * k + 1 - (k + 1) = k by omega] at hs
          have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
            rw [pow_succ', pow_mul]; norm_num
          omega
        have hlog : Real.log (((2 * k + 1).choose (k + 1) : ℕ) : ℝ) ≤ (k : ℝ) * Real.log 4 := by
          calc Real.log (((2 * k + 1).choose (k + 1) : ℕ) : ℝ)
              ≤ Real.log ((4 ^ k : ℕ) : ℝ) :=
                Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
                  (by exact_mod_cast hch)
            _ = (k : ℝ) * Real.log 4 := by push_cast; rw [Real.log_pow]
        have hih := ih (k + 1) (by omega)
        change ψ (m : ℝ) ≤ (m : ℝ) * Real.log 4
        rw [hk]
        push_cast at hstep hih ⊢
        linarith

private lemma psi_le_log4_mul {x : ℝ} (hx : 0 ≤ x) : ψ x ≤ Real.log 4 * x := by
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  calc ψ (⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) * Real.log 4 := psi_nat_le_log4 ⌊x⌋₊
    _ ≤ x * Real.log 4 :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hx) (Real.log_nonneg (by norm_num))
    _ = Real.log 4 * x := mul_comm _ _

/-- Sharp Chebyshev upper bound `ψ x ≤ 1.10556 * x + 19.1 * log (x + 1)` for all `x ≥ 0`. -/
private lemma psi_nat_le_sharp (n : ℕ) :
    ψ (n : ℝ) ≤ (1.10556 : ℝ) * (n : ℝ) + (19.1 : ℝ) * Real.log ((n : ℝ) + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 240
    · by_cases hn0 : n = 0
      · subst hn0; simp
      · have h1 := psi_nat_le_log4 n
        have hl4 := log_four_bounds.2
        have hnr : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hle240 : (n : ℝ) ≤ 240 := by exact_mod_cast hn
        by_cases hn45 : n ≤ 45
        · have : (n : ℝ) ≤ 45 := by exact_mod_cast hn45
          have hlog : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n + 1 by omega))
          have := log_two_bounds.1
          nlinarith
        · have hlog : Real.log 45 ≤ Real.log ((n : ℝ) + 1) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast (show 45 ≤ n + 1 by omega))
          have hl45 : (3.806 : ℝ) < Real.log 45 := by
            have : Real.log (45 : ℝ) = 2 * Real.log 3 + Real.log 5 := by
              rw [show (45 : ℝ) = 3 ^ 2 * 5 by norm_num,
                Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
              ring
            linarith [log_three_bounds.1, log_five_bounds.1]
          nlinarith
    · set m := n / 30 + 1
      have hm1 : 1 ≤ m := by omega
      have h30_ge : n ≤ 30 * m := by omega
      have h30_le : 30 * m ≤ n + 30 := by omega
      have h5_lt : 5 * m < n := by omega
      have hmon : ψ (n : ℝ) ≤ ψ ((30 * m : ℕ) : ℝ) :=
        Chebyshev.psi_mono (by exact_mod_cast h30_ge)
      have hcheb := (psi_chebT_bounds m).1
      have hTub := (chebT_bounds hm1).2
      have hlogT : Real.log (chebT m : ℝ) ≤
          (m : ℝ) * Real.log (chebE : ℝ) - Real.log 12 := by
        have hmul : (12 : ℝ) * (chebT m : ℝ) ≤ (chebE : ℝ) ^ m := by exact_mod_cast hTub
        have h := Real.log_le_log (mul_pos (by norm_num) (Nat.cast_pos.mpr (chebT_pos m))) hmul
        rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (chebT_pos m).ne'),
          Real.log_pow] at h
        linarith
      have hl12 : (2.4849 : ℝ) < Real.log 12 := by
        have : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
          rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
          ring
        linarith [log_two_bounds.1, log_three_bounds.1]
      have hE := log_chebE_bounds.2
      have hih := ih (5 * m) h5_lt
      have hm_le : (m : ℝ) ≤ ((n : ℝ) + 30) / 30 := by
        have : (30 : ℝ) * (m : ℝ) ≤ (n : ℝ) + 30 := by exact_mod_cast h30_le
        linarith
      have h5m_le : ((5 * m : ℕ) : ℝ) ≤ ((n : ℝ) + 30) / 6 := by push_cast; linarith
      have hlog5m : Real.log (((5 * m : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log 5 := by
        have hle : ((5 * m : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + 1) / 5 := by
          have : (241 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 241 ≤ n by omega)
          linarith
        calc Real.log (((5 * m : ℕ) : ℝ) + 1)
            ≤ Real.log (((n : ℝ) + 1) / 5) := Real.log_le_log (by positivity) hle
          _ = Real.log ((n : ℝ) + 1) - Real.log 5 := Real.log_div (by positivity) (by norm_num)
      have hl5 := log_five_bounds.1
      have hmr : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith

private lemma theta_le_sharp {x : ℝ} (hx : 0 ≤ x) :
    θ x ≤ (1.10556 : ℝ) * x + (19.1 : ℝ) * Real.log (x + 1) := by
  calc θ x ≤ ψ x := Chebyshev.theta_le_psi x
    _ = ψ (⌊x⌋₊ : ℝ) := Chebyshev.psi_eq_psi_coe_floor x
    _ ≤ (1.10556 : ℝ) * (⌊x⌋₊ : ℝ) + (19.1 : ℝ) * Real.log ((⌊x⌋₊ : ℝ) + 1) :=
        psi_nat_le_sharp ⌊x⌋₊
    _ ≤ (1.10556 : ℝ) * x + (19.1 : ℝ) * Real.log (x + 1) := by
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
        have hlog : Real.log ((⌊x⌋₊ : ℝ) + 1) ≤ Real.log (x + 1) :=
          Real.log_le_log (by positivity) (by linarith)
        linarith

/-- Sharp Chebyshev lower bound on `θ x` for `x ≥ 53` and `x ≥ 2500`. -/
private lemma psi_ge_sharp {x : ℝ} (hx : 30 ≤ x) :
    (0.92129 : ℝ) * (x - 30) - Real.log x ≤ ψ x := by
  set m := ⌊x⌋₊ / 30
  have hfl30 : 30 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hm1 : 1 ≤ m := by omega
  have h30_le : (30 * m : ℕ) ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ 30
  have h30_gt : x - 30 ≤ ((30 * m : ℕ) : ℝ) := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hnat : ⌊x⌋₊ ≤ 30 * m + 29 := by omega
    have hcast : (⌊x⌋₊ : ℝ) ≤ ((30 * m : ℕ) : ℝ) + 29 := by exact_mod_cast hnat
    linarith
  have hm_ge : (x - 30) / 30 ≤ (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat] at h30_gt
    linarith
  have h13m_le : ((13 * m : ℕ) : ℝ) ≤ x := by
    have h1 : ((30 * m : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast h30_le)
      (Nat.floor_le (by linarith))
    push_cast at h1 ⊢
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hTlb := (chebT_bounds hm1).1
  have hlogT : (m : ℝ) * Real.log (chebE : ℝ) - Real.log x ≤ Real.log (chebT m : ℝ) := by
    have hmul : (chebE : ℝ) ^ m ≤ ((13 * m : ℕ) : ℝ) * (chebT m : ℝ) := by
      push_cast; exact_mod_cast hTlb
    have hposE : (0 : ℝ) < (chebE : ℝ) ^ m := by unfold chebE; positivity
    have h := Real.log_le_log hposE hmul
    rw [Real.log_pow, Real.log_mul (by exact_mod_cast (show 13 * m ≠ 0 by omega))
      (Nat.cast_ne_zero.mpr (chebT_pos m).ne')] at h
    have hl13 : Real.log ((13 * m : ℕ) : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (show 0 < 13 * m by omega)) h13m_le
    linarith
  have hcheb := (psi_chebT_bounds m).2
  have hmon : ψ ((30 * m : ℕ) : ℝ) ≤ ψ x :=
    Chebyshev.psi_mono (le_trans (by exact_mod_cast h30_le) (Nat.floor_le (by linarith)))
  have hE := log_chebE_bounds.1
  nlinarith

private lemma rpow_inv_le_mul_sqrt {x c : ℝ} {d : ℕ} (hx : 1 ≤ x) (hc : 0 < c) (hd : 2 < d)
    (hpow : 1 ≤ c ^ (2 * d) * x ^ (d - 2)) :
    x ^ (d : ℝ)⁻¹ ≤ c * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have h2d : 0 < 2 * d := by omega
  refine le_of_pow_le_pow_left₀ (by omega : 2 * d ≠ 0) (by positivity) ?_
  have hlhs : (x ^ (d : ℝ)⁻¹) ^ (2 * d) = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    have : (d : ℝ)⁻¹ * ((2 * d : ℕ) : ℝ) = (2 : ℕ) := by
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      push_cast; field_simp
    rw [this, Real.rpow_natCast]
  have hrhs : (c * Real.sqrt x) ^ (2 * d) = c ^ (2 * d) * x ^ d := by
    rw [mul_pow, show 2 * d = 2 * d from rfl, pow_mul (Real.sqrt x) 2 d, Real.sq_sqrt hx0]
  rw [hlhs, hrhs, show x ^ d = x ^ (d - 2) * x ^ 2 by rw [← pow_add, show d - 2 + 2 = d by omega],
    ← mul_assoc]
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith

private lemma psi_sub_theta_le_53 {x : ℝ} (hx : 53 ≤ x) :
    ψ x - θ x ≤ (2.55 : ℝ) * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h3 : x ^ (3 : ℝ)⁻¹ ≤ (0.52 : ℝ) * Real.sqrt x := by
    refine rpow_inv_le_mul_sqrt (d := 3) hx1 (by norm_num) (by omega) ?_
    have : (53 : ℝ) ≤ x ^ 1 := by simpa using hx
    nlinarith [show (1 : ℝ) ≤ (0.52 : ℝ) ^ 6 * 53 by norm_num]
  have h5 : x ^ (5 : ℝ)⁻¹ ≤ (0.31 : ℝ) * Real.sqrt x := by
    refine rpow_inv_le_mul_sqrt (d := 5) hx1 (by norm_num) (by omega) ?_
    have : (53 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    nlinarith [show (1 : ℝ) ≤ (0.31 : ℝ) ^ 10 * (53 : ℝ) ^ 3 by norm_num]
  have h2 : x ^ (2 : ℝ)⁻¹ = Real.sqrt x := by rw [Real.sqrt_eq_rpow]; norm_num
  have hsub := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hp2 := psi_le_log4_mul (show 0 ≤ x ^ (2 : ℝ)⁻¹ by positivity)
  have hp3 := psi_le_log4_mul (show 0 ≤ x ^ (3 : ℝ)⁻¹ by positivity)
  have hp5 := psi_le_log4_mul (show 0 ≤ x ^ (5 : ℝ)⁻¹ by positivity)
  rw [h2] at hp2 hsub
  have hl4 := log_four_bounds.2
  have hl4p := log_four_bounds.1
  have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.log 4 by linarith),
    mul_le_mul_of_nonneg_left h5 (show 0 ≤ Real.log 4 by linarith)]

private lemma psi_sub_theta_le_2500 {x : ℝ} (hx : 2500 ≤ x) :
    ψ x - θ x ≤ (1.90 : ℝ) * Real.sqrt x := by
  have hx1 : 1 ≤ x := by linarith
  have h3 : x ^ (3 : ℝ)⁻¹ ≤ (0.272 : ℝ) * Real.sqrt x := by
    refine rpow_inv_le_mul_sqrt (d := 3) hx1 (by norm_num) (by omega) ?_
    have : (2500 : ℝ) ≤ x ^ 1 := by simpa using hx
    nlinarith [show (1 : ℝ) ≤ (0.272 : ℝ) ^ 6 * 2500 by norm_num]
  have h5 : x ^ (5 : ℝ)⁻¹ ≤ (0.096 : ℝ) * Real.sqrt x := by
    refine rpow_inv_le_mul_sqrt (d := 5) hx1 (by norm_num) (by omega) ?_
    have : (2500 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    nlinarith [show (1 : ℝ) ≤ (0.096 : ℝ) ^ 10 * (2500 : ℝ) ^ 3 by norm_num]
  have h2 : x ^ (2 : ℝ)⁻¹ = Real.sqrt x := by rw [Real.sqrt_eq_rpow]; norm_num
  have hsub := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hp2 := psi_le_log4_mul (show 0 ≤ x ^ (2 : ℝ)⁻¹ by positivity)
  have hp3 := psi_le_log4_mul (show 0 ≤ x ^ (3 : ℝ)⁻¹ by positivity)
  have hp5 := psi_le_log4_mul (show 0 ≤ x ^ (5 : ℝ)⁻¹ by positivity)
  rw [h2] at hp2 hsub
  have hl4 := log_four_bounds.2
  have hl4p := log_four_bounds.1
  have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.log 4 by linarith),
    mul_le_mul_of_nonneg_left h5 (show 0 ≤ Real.log 4 by linarith)]

private lemma theta_ge_53 {x : ℝ} (hx : 53 ≤ x) :
    (0.92129 : ℝ) * (x - 30) - Real.log x - (2.55 : ℝ) * Real.sqrt x ≤ θ x := by
  linarith [psi_ge_sharp (by linarith : 30 ≤ x), psi_sub_theta_le_53 hx]

private lemma theta_ge_2500 {x : ℝ} (hx : 2500 ≤ x) :
    (0.92129 : ℝ) * (x - 30) - Real.log x - (1.90 : ℝ) * Real.sqrt x ≤ θ x := by
  linarith [psi_ge_sharp (by linarith : 30 ≤ x), psi_sub_theta_le_2500 hx]

/-! ### Zero-integral discrete Abel summation: `∑_{a ≤ p ≤ a^4} log (1 + 1/p) > log 2` -/

private lemma theta_succ_sub (m : ℕ) :
    θ ((m + 1 : ℕ) : ℝ) - θ (m : ℝ) = if (m + 1).Prime then Real.log ((m + 1 : ℕ) : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE_log (m + 1), Chebyshev.theta_eq_sum_primesLE_log m]
  by_cases hp : (m + 1).Prime
  · have : Nat.primesLE (m + 1) = insert (m + 1) (Nat.primesLE m) := by
      ext q
      simp only [Nat.mem_primesLE, mem_insert]
      constructor
      · rintro ⟨hle, hqp⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hqp⟩
      · rintro (rfl | ⟨hle, hqp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hqp⟩
    have hnot : m + 1 ∉ Nat.primesLE m := fun h => by
      have := (Nat.mem_primesLE.mp h).1; omega
    rw [this, Finset.sum_insert hnot, if_pos hp]
    ring
  · have : Nat.primesLE (m + 1) = Nat.primesLE m := by
      ext q
      simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hle, hqp⟩
        refine ⟨?_, hqp⟩
        by_contra hgt
        have : q = m + 1 := by omega
        exact hp (this ▸ hqp)
      · rintro ⟨hle, hqp⟩; exact ⟨by omega, hqp⟩
    rw [this, sub_self, if_neg hp]

private lemma abel_sum_Ico (a B : ℕ) (ha : a + 1 ≤ B) (T w : ℕ → ℝ) :
    ∑ m ∈ Finset.Ico a B, (T (m + 1) - T m) * w (m + 1) =
      T B * w B - T a * w (a + 1) +
        ∑ m ∈ Finset.Ico (a + 1) B, T m * (w m - w (m + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, B = a + 1 + k := ⟨B - (a + 1), by omega⟩
  clear ha
  induction k with
  | zero =>
    simp only [add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.Ico_self,
      Finset.sum_empty]
    ring
  | succ k ih =>
    set B' := a + 1 + k
    have h1 : a + 1 + (k + 1) = B' + 1 := by omega
    rw [h1, Finset.sum_Ico_succ_top (show a ≤ B' by omega),
      Finset.sum_Ico_succ_top (show a + 1 ≤ B' by omega), ih]
    ring

private lemma log_pow4_add_one_ge {a : ℕ} (ha : 53 ≤ a) :
    (39 / 10 : ℝ) * Real.log ((a : ℝ) + 1) ≤ Real.log (((a ^ 4 : ℕ) : ℝ) + 1) := by
  have har : (53 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hla : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have h1 : Real.log ((a : ℝ) + 1) ≤ Real.log (a : ℝ) + 1 / (a : ℝ) := by
    have h := log_sub_le_inv (by linarith : (0 : ℝ) < (a : ℝ))
      (by linarith : (a : ℝ) ≤ (a : ℝ) + 1)
    rw [add_sub_cancel_left] at h
    linarith
  have h2 : 1 / (a : ℝ) ≤ 1 / (53 : ℝ) := one_div_le_one_div_of_le (by norm_num) har
  have hl53 : (3.8 : ℝ) < Real.log (a : ℝ) := by
    have hle : Real.log 45 ≤ Real.log (a : ℝ) := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log (45 : ℝ) = 2 * Real.log 3 + Real.log 5 := by
      rw [show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; ring
    linarith [log_three_bounds.1, log_five_bounds.1]
  have h3 : 4 * Real.log (a : ℝ) ≤ Real.log (((a ^ 4 : ℕ) : ℝ) + 1) := by
    calc 4 * Real.log (a : ℝ) = Real.log ((a : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (((a ^ 4 : ℕ) : ℝ) + 1) :=
          Real.log_le_log (by positivity) (by push_cast; linarith)
  linarith

private lemma log_53_gt : (3.969 : ℝ) < Real.log 53 := by
  have hl53 : Real.log (53 : ℝ) = Real.log 2 + 2 * Real.log 5 + Real.log (53 / 50 : ℝ) := by
    rw [show (53 : ℝ) = (2 * 5 ^ 2) * (53 / 50) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  have h5350 : (6 / 103 : ℝ) ≤ Real.log (53 / 50 : ℝ) := by
    have h := (log_one_add_div_one_sub_bounds (u := (3 / 103 : ℝ))
      (by norm_num) (by norm_num)).1
    rw [show (1 + (3 / 103 : ℝ)) / (1 - (3 / 103 : ℝ)) = (53 / 50 : ℝ) by norm_num] at h
    have hnn : (0 : ℝ) ≤ (3 / 103 : ℝ) ^ 3 / 3 + (3 / 103 : ℝ) ^ 5 / 5 +
        (3 / 103 : ℝ) ^ 7 / 7 := by positivity
    linarith
  linarith [log_two_bounds.1, log_five_bounds.1]

private lemma log_39_10_gt : (1.3609 : ℝ) < Real.log (39 / 10 : ℝ) := by
  have hsplit : Real.log (39 / 10 : ℝ) =
      Real.log 2 + 2 * Real.log 3 - Real.log 5 + Real.log (13 / 12 : ℝ) := by
    rw [show (39 / 10 : ℝ) = (2 * 3 ^ 2 / 5) * (13 / 12) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  have hl13 : (2 / 25 : ℝ) ≤ Real.log (13 / 12 : ℝ) := by
    have h := (log_one_add_div_one_sub_bounds (u := (1 / 25 : ℝ))
      (by norm_num) (by norm_num)).1
    rw [show (1 + (1 / 25 : ℝ)) / (1 - (1 / 25 : ℝ)) = (13 / 12 : ℝ) by norm_num] at h
    have hnn : (0 : ℝ) ≤ (1 / 25 : ℝ) ^ 3 / 3 + (1 / 25 : ℝ) ^ 5 / 5 +
        (1 / 25 : ℝ) ^ 7 / 7 := by positivity
    linarith
  linarith [log_two_bounds.1, log_three_bounds.1, log_five_bounds.2]

private lemma abel_error_sum_lt {a B : ℕ} (ha : 53 ≤ a) (haB : a ≤ B) :
    let g : ℕ → ℝ := fun m =>
      (1 + 1 / Real.log ((m : ℝ) + 1)) /
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * Real.log ((m : ℝ) + 1))
    ∑ m ∈ Finset.Ico a B,
      ((29.5 : ℝ) + Real.log ((m : ℝ) + 1) + (2.55 : ℝ) * Real.sqrt ((m : ℝ) + 1)) * g m <
      (0.422 : ℝ) := by
  intro g
  -- Error telescoping bounds
  set la1 : ℝ := Real.log ((a : ℝ) + 1)
  have hla1_gt : (3.988 : ℝ) < la1 := by
    have h54 : (54 : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast (show 54 ≤ a + 1 by omega)
    have hle : Real.log 54 ≤ la1 := Real.log_le_log (by norm_num) h54
    have hl54 : Real.log (54 : ℝ) = Real.log 2 + 3 * Real.log 3 := by
      rw [show (54 : ℝ) = 2 * 3 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; ring
    linarith [log_two_bounds.1, log_three_bounds.1]
  have herr_inv : ∑ m ∈ Finset.Ico a B, 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤
      1 / ((a : ℝ) + 1) := by
    set H : ℕ → ℝ := fun m => -(1 / ((m : ℝ) + 1))
    have htel := Finset.sum_Ico_sub H (haB)
    have heq : ∀ m ∈ Finset.Ico a B,
        1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) = H (m + 1) - H m := fun m _ => by
      dsimp [H]; push_cast
      have : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [this]; field_simp; ring
    rw [Finset.sum_congr rfl heq, htel]
    dsimp [H]
    have : 0 ≤ 1 / ((B : ℝ) + 1) := by positivity
    linarith
  have herr_sqrt : ∑ m ∈ Finset.Ico a B,
      Real.sqrt ((m : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤
      2 / Real.sqrt (a : ℝ) := by
    set H : ℕ → ℝ := fun m => -(2 / Real.sqrt (m : ℝ))
    have htel := Finset.sum_Ico_sub H (haB)
    have hpt : ∀ m ∈ Finset.Ico a B,
        Real.sqrt ((m : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ H (m + 1) - H m := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      set s0 := Real.sqrt (m : ℝ)
      set s1 := Real.sqrt ((m : ℝ) + 1)
      have hs0 : 0 < s0 := Real.sqrt_pos.mpr (by linarith)
      have hs1 : 0 < s1 := Real.sqrt_pos.mpr (by linarith)
      have hs0_le : s0 ≤ s1 := Real.sqrt_le_sqrt (by linarith)
      have hs1_sq : s1 ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by linarith)
      have hH : H (m + 1) - H m = 2 / (s0 * s1 * (s0 + s1)) := by
        dsimp [H, s0, s1]; push_cast
        have hmul : (s1 - s0) * (s0 + s1) = 1 := by
          have : s0 ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
          nlinarith
        field_simp
        linarith
      have hlhs : s1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) = 1 / (s1 * ((m : ℝ) + 2)) := by
        rw [← hs1_sq]; field_simp
      rw [hH, hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : s0 * (s0 + s1) ≤ 2 * ((m : ℝ) + 1) := by nlinarith
      nlinarith
    calc ∑ m ∈ Finset.Ico a B, Real.sqrt ((m : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2))
        ≤ ∑ m ∈ Finset.Ico a B, (H (m + 1) - H m) := Finset.sum_le_sum hpt
      _ = H B - H a := htel
      _ ≤ 2 / Real.sqrt (a : ℝ) := by
          dsimp [H]
          have : 0 ≤ 2 / Real.sqrt (B : ℝ) := by positivity
          linarith
  set Fa : ℝ := (1 + 1 / la1) / la1
  have herr_total : ∑ m ∈ Finset.Ico a B,
      ((29.5 : ℝ) + Real.log ((m : ℝ) + 1) + (2.55 : ℝ) * Real.sqrt ((m : ℝ) + 1)) * g m ≤
      (29.5 : ℝ) * Fa * (1 / ((a : ℝ) + 1)) +
        (1 + 1 / la1) * (1 / ((a : ℝ) + 1)) +
        (2.55 : ℝ) * Fa * (2 / Real.sqrt (a : ℝ)) := by
    have hpt : ∀ m ∈ Finset.Ico a B,
        ((29.5 : ℝ) + Real.log ((m : ℝ) + 1) + (2.55 : ℝ) * Real.sqrt ((m : ℝ) + 1)) * g m ≤
        (29.5 : ℝ) * Fa * (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) +
          (1 + 1 / la1) * (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) +
          (2.55 : ℝ) * Fa * (Real.sqrt ((m : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hma : (a : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.1
      have hlm : la1 ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log (by positivity) (by linarith)
      have hlm_pos : 0 < Real.log ((m : ℝ) + 1) := lt_of_lt_of_le (by linarith) hlm
      have hinv1 : 1 / Real.log ((m : ℝ) + 1) ≤ 1 / la1 :=
        one_div_le_one_div_of_le (by linarith) hlm
      have hFm : (1 + 1 / Real.log ((m : ℝ) + 1)) / Real.log ((m : ℝ) + 1) ≤ Fa :=
        div_le_div₀ (by positivity) (by linarith) (by linarith) hlm
      set d : ℝ := ((m : ℝ) + 1) * ((m : ℝ) + 2)
      have hd : 0 < d := by positivity
      have h1 : (29.5 : ℝ) * g m ≤ (29.5 : ℝ) * Fa * (1 / d) := by
        have : g m = ((1 + 1 / Real.log ((m : ℝ) + 1)) / Real.log ((m : ℝ) + 1)) * (1 / d) := by
          dsimp [g, d]; rw [mul_one_div, div_div, mul_comm _ (Real.log ((m : ℝ) + 1))]
        rw [this, mul_assoc (29.5 : ℝ) Fa]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hFm (by positivity)) (by norm_num)
      have h2 : Real.log ((m : ℝ) + 1) * g m ≤ (1 + 1 / la1) * (1 / d) := by
        have : Real.log ((m : ℝ) + 1) * g m =
            (1 + 1 / Real.log ((m : ℝ) + 1)) * (1 / d) := by dsimp [g, d]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : (2.55 : ℝ) * Real.sqrt ((m : ℝ) + 1) * g m ≤
          (2.55 : ℝ) * Fa * (Real.sqrt ((m : ℝ) + 1) / d) := by
        have : (2.55 : ℝ) * Real.sqrt ((m : ℝ) + 1) * g m =
            (2.55 : ℝ) * ((1 + 1 / Real.log ((m : ℝ) + 1)) / Real.log ((m : ℝ) + 1)) *
              (Real.sqrt ((m : ℝ) + 1) / d) := by
          dsimp [g, d]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFm (by norm_num))
          (by positivity)
      linarith
    calc ∑ m ∈ Finset.Ico a B,
          ((29.5 : ℝ) + Real.log ((m : ℝ) + 1) + (2.55 : ℝ) * Real.sqrt ((m : ℝ) + 1)) * g m
        ≤ ∑ m ∈ Finset.Ico a B,
            ((29.5 : ℝ) * Fa * (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) +
              (1 + 1 / la1) * (1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) +
              (2.55 : ℝ) * Fa *
                (Real.sqrt ((m : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2)))) :=
          Finset.sum_le_sum hpt
      _ = (29.5 : ℝ) * Fa * (∑ m ∈ Finset.Ico a B, 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) +
            (1 + 1 / la1) * (∑ m ∈ Finset.Ico a B, 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))) +
            (2.55 : ℝ) * Fa * (∑ m ∈ Finset.Ico a B,
              Real.sqrt ((m : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by
          have hFa : 0 ≤ Fa := by dsimp [Fa]; positivity
          have h1la : 0 ≤ 1 + 1 / la1 := by positivity
          gcongr
  have herr_num : (29.5 : ℝ) * Fa * (1 / ((a : ℝ) + 1)) +
      (1 + 1 / la1) * (1 / ((a : ℝ) + 1)) +
      (2.55 : ℝ) * Fa * (2 / Real.sqrt (a : ℝ)) < (0.422 : ℝ) := by
    have hFa_ub : Fa < (0.314 : ℝ) := by
      dsimp [Fa]
      have h1 : 1 + 1 / la1 < (1.251 : ℝ) := by
        have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 3.988) hla1_gt
        linarith
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have h1la_ub : 1 + 1 / la1 < (1.251 : ℝ) := by
      have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 3.988) hla1_gt
      linarith
    have ha1_ub : 1 / ((a : ℝ) + 1) ≤ 1 / (54 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 54 ≤ a + 1 by omega))
    have hsq_ub : 2 / Real.sqrt (a : ℝ) ≤ 2 / (7.28 : ℝ) := by
      have hsq : (7.28 : ℝ) ≤ Real.sqrt (a : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7.28)]
        exact Real.sqrt_le_sqrt (by
          have : (53 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          nlinarith)
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
    have hFa0 : 0 ≤ Fa := by dsimp [Fa]; positivity
    have h1 : (29.5 : ℝ) * Fa * (1 / ((a : ℝ) + 1)) ≤ (29.5 : ℝ) * (0.314 : ℝ) * (1 / 54) :=
      mul_le_mul (by linarith) ha1_ub (by positivity) (by norm_num)
    have h2 : (1 + 1 / la1) * (1 / ((a : ℝ) + 1)) ≤ (1.251 : ℝ) * (1 / 54) :=
      mul_le_mul h1la_ub.le ha1_ub (by positivity) (by norm_num)
    have h3 : (2.55 : ℝ) * Fa * (2 / Real.sqrt (a : ℝ)) ≤
        (2.55 : ℝ) * (0.314 : ℝ) * (2 / 7.28) :=
      mul_le_mul (by linarith) hsq_ub (by positivity) (by norm_num)
    linarith
  exact lt_of_le_of_lt herr_total herr_num

private lemma sum_primes_log_one_add_gt_log_two {a : ℕ} (ha : 53 ≤ a) :
    Real.log 2 < ∑ p ∈ (Finset.Icc a (a ^ 4)).filter Nat.Prime, Real.log (1 + (p : ℝ)⁻¹) := by
  set B : ℕ := a ^ 4
  have haB : a + 1 ≤ B := by
    have h2 : a * 2 ≤ a ^ 2 := by rw [sq]; nlinarith
    have h4 : a ^ 2 ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set w : ℕ → ℝ := fun m => 1 / (((m : ℝ) + 1) * Real.log (m : ℝ))
  have hstep1 : ∑ m ∈ Finset.Ico (a - 1) B,
      (θ ((m + 1 : ℕ) : ℝ) - θ (m : ℝ)) * w (m + 1) ≤
      ∑ p ∈ (Finset.Icc a B).filter Nat.Prime, Real.log (1 + (p : ℝ)⁻¹) := by
    have hrewrite : ∑ p ∈ (Finset.Icc a B).filter Nat.Prime, Real.log (1 + (p : ℝ)⁻¹) =
        ∑ m ∈ Finset.Ico (a - 1) B,
          if (m + 1).Prime then Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_bij (fun p _ => p - 1)
        (fun p hp => by rw [Finset.mem_Icc] at hp; rw [Finset.mem_Ico]; omega)
        (fun p₁ hp₁ p₂ hp₂ h => by
          rw [Finset.mem_Icc] at hp₁ hp₂; omega)
        (fun m hm => by
          rw [Finset.mem_Ico] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
        (fun p hp => by
          rw [Finset.mem_Icc] at hp
          rw [show p - 1 + 1 = p by omega])
    rw [hrewrite]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [theta_succ_sub m]
    by_cases hp : (m + 1).Prime
    · simp only [if_pos hp, w]
      set q : ℝ := ((m + 1 : ℕ) : ℝ)
      have hq : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hp.two_le
      have hlq : 0 < Real.log q := Real.log_pos (by linarith)
      have heq : Real.log q * (1 / ((q + 1) * Real.log q)) = 1 / (q + 1) := by
        field_simp
      rw [heq]
      have hlog : 1 / (q + 1) ≤ Real.log (q + 1) - Real.log q := by
        simpa using inv_le_log_sub (by linarith : 0 < q) (by linarith : q ≤ q + 1)
      have : Real.log (1 + q⁻¹) = Real.log (q + 1) - Real.log q := by
        rw [show 1 + q⁻¹ = (q + 1) / q by field_simp,
          Real.log_div (by linarith) (by linarith)]
      linarith
    · simp [if_neg hp]
  have habel := abel_sum_Ico (a - 1) B (by omega) (fun m => θ (m : ℝ)) w
  rw [show a - 1 + 1 = a by omega] at habel
  have hw_diff : ∀ m ∈ Finset.Ico a B,
      1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * Real.log ((m : ℝ) + 1)) +
        1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * Real.log ((m : ℝ) + 1) ^ 2) ≤
      w m - w (m + 1) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    set u : ℝ := (m : ℝ)
    have hu : (53 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast (show 53 ≤ m by omega)
    have hlu : 0 < Real.log u := Real.log_pos (by linarith)
    have hlu1 : 0 < Real.log (u + 1) := Real.log_pos (by linarith)
    have hlu_le : Real.log u ≤ Real.log (u + 1) := Real.log_le_log (by linarith) (by linarith)
    have hdiff : w m - w (m + 1) =
        ((u + 2) * Real.log (u + 1) - (u + 1) * Real.log u) /
          ((u + 1) * (u + 2) * Real.log u * Real.log (u + 1)) := by
      have hw1 : w m = 1 / ((u + 1) * Real.log u) := rfl
      have hw2 : w (m + 1) = 1 / ((u + 2) * Real.log (u + 1)) := by
        dsimp [w, u]; push_cast; ring_nf
      rw [hw1, hw2, div_sub_div _ _ (by positivity) (by positivity)]
      ring
    have hnum : Real.log (u + 1) + 1 ≤ (u + 2) * Real.log (u + 1) - (u + 1) * Real.log u := by
      have hinv : 1 / (u + 1) ≤ Real.log (u + 1) - Real.log u := by
        simpa using inv_le_log_sub (by linarith : 0 < u) (by linarith : u ≤ u + 1)
      have hmul : 1 ≤ (u + 1) * (Real.log (u + 1) - Real.log u) := by
        have := mul_le_mul_of_nonneg_left hinv (by linarith : 0 ≤ u + 1)
        rwa [mul_one_div_cancel (by linarith : u + 1 ≠ 0)] at this
      linarith
    have hden : (u + 1) * (u + 2) * Real.log u * Real.log (u + 1) ≤
        (u + 1) * (u + 2) * Real.log (u + 1) ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlu_le (by positivity)) hlu1.le
    rw [hdiff]
    calc 1 / ((u + 1) * (u + 2) * Real.log (u + 1)) +
          1 / ((u + 1) * (u + 2) * Real.log (u + 1) ^ 2)
        = (Real.log (u + 1) + 1) / ((u + 1) * (u + 2) * Real.log (u + 1) ^ 2) := by
          field_simp
      _ ≤ (Real.log (u + 1) + 1) / ((u + 1) * (u + 2) * Real.log u * Real.log (u + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
  set g : ℕ → ℝ := fun m =>
    (1 + 1 / Real.log ((m : ℝ) + 1)) / (((m : ℝ) + 1) * ((m : ℝ) + 2) * Real.log ((m : ℝ) + 1))
  have hg_pos : ∀ m ∈ Finset.Ico a B, 0 ≤ g m := fun m hm => by
    rw [Finset.mem_Ico] at hm
    have : (53 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 53 ≤ m by omega)
    have : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
    dsimp [g]; positivity
  have hg_eq : ∀ m ∈ Finset.Ico a B, g m =
      1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * Real.log ((m : ℝ) + 1)) +
        1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * Real.log ((m : ℝ) + 1) ^ 2) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have : (53 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 53 ≤ m by omega)
    have : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
    dsimp [g]; field_simp
  have hsum_step : ∑ m ∈ Finset.Ico a B, θ (m : ℝ) * g m ≤
      ∑ m ∈ Finset.Ico a B, θ (m : ℝ) * (w m - w (m + 1)) :=
    Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
      (by rw [hg_eq m hm]; exact hw_diff m hm) (Chebyshev.theta_nonneg _)
  have hth_split : ∀ m ∈ Finset.Ico a B,
      (0.92129 : ℝ) * ((m : ℝ) + 2) -
        ((29.5 : ℝ) + Real.log ((m : ℝ) + 1) + (2.55 : ℝ) * Real.sqrt ((m : ℝ) + 1)) ≤
      θ (m : ℝ) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm53 : (53 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 53 ≤ m by omega)
    have h1 := theta_ge_53 hm53
    have h2 : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have h3 : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hmain_tele : Real.log (Real.log ((B : ℝ) + 1) / Real.log ((a : ℝ) + 1)) +
      (1 / Real.log ((a : ℝ) + 1) - 1 / Real.log ((B : ℝ) + 1)) ≤
      ∑ m ∈ Finset.Ico a B, ((m : ℝ) + 2) * g m := by
    set F : ℕ → ℝ := fun m => Real.log (Real.log ((m : ℝ) + 1)) - 1 / Real.log ((m : ℝ) + 1)
    have htel : ∑ m ∈ Finset.Ico a B, (F (m + 1) - F m) = F B - F a :=
      Finset.sum_Ico_sub F (by omega)
    have hFB : F B - F a = Real.log (Real.log ((B : ℝ) + 1) / Real.log ((a : ℝ) + 1)) +
        (1 / Real.log ((a : ℝ) + 1) - 1 / Real.log ((B : ℝ) + 1)) := by
      have hla : 0 < Real.log ((a : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (show 1 < a + 1 by omega))
      have hlB : 0 < Real.log ((B : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (show 1 < B + 1 by omega))
      dsimp [F]
      rw [Real.log_div hlB.ne' hla.ne']
      ring
    rw [← hFB, ← htel]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    have hu : (53 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 53 ≤ m by omega)
    have hl1 : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
    have hl2 : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
    have hl12 : Real.log ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hdlog : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      have h := log_sub_le_inv (by linarith : (0 : ℝ) < (m : ℝ) + 1)
        (by linarith : (m : ℝ) + 1 ≤ (m : ℝ) + 2)
      rwa [show (m : ℝ) + 2 - ((m : ℝ) + 1) = 1 by ring] at h
    have hp1 : Real.log (Real.log ((m : ℝ) + 2)) - Real.log (Real.log ((m : ℝ) + 1)) ≤
        1 / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)) := by
      calc Real.log (Real.log ((m : ℝ) + 2)) - Real.log (Real.log ((m : ℝ) + 1))
          ≤ (Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1)) / Real.log ((m : ℝ) + 1) :=
            log_sub_le_inv hl1 hl12
        _ ≤ (1 / ((m : ℝ) + 1)) / Real.log ((m : ℝ) + 1) :=
            div_le_div_of_nonneg_right hdlog hl1.le
        _ = 1 / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)) := by rw [div_div]
    have hp2 : 1 / Real.log ((m : ℝ) + 1) - 1 / Real.log ((m : ℝ) + 2) ≤
        1 / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) ^ 2) := by
      have heq : 1 / Real.log ((m : ℝ) + 1) - 1 / Real.log ((m : ℝ) + 2) =
          (Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1)) /
            (Real.log ((m : ℝ) + 1) * Real.log ((m : ℝ) + 2)) := by field_simp
      rw [heq]
      calc (Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1)) /
            (Real.log ((m : ℝ) + 1) * Real.log ((m : ℝ) + 2))
          ≤ (1 / ((m : ℝ) + 1)) / (Real.log ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)) :=
            div_le_div₀ (by positivity) hdlog (by positivity)
              (mul_le_mul_of_nonneg_left hl12 hl1.le)
        _ = 1 / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) ^ 2) := by rw [div_div, sq]
    have hmg : ((m : ℝ) + 2) * g m =
        1 / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)) +
          1 / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) ^ 2) := by
      rw [hg_eq m (Finset.mem_Ico.mpr hm)]; field_simp
    have hFm : F (m + 1) - F m =
        (Real.log (Real.log ((m : ℝ) + 2)) - Real.log (Real.log ((m : ℝ) + 1))) +
          (1 / Real.log ((m : ℝ) + 1) - 1 / Real.log ((m : ℝ) + 2)) := by
      dsimp [F]; push_cast
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]; ring
    rw [hFm, hmg]
    linarith
  set la1 : ℝ := Real.log ((a : ℝ) + 1)
  have hla1_gt : (3.988 : ℝ) < la1 := by
    have hle : Real.log 54 ≤ la1 :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 54 ≤ a + 1 by omega))
    have hl54 : Real.log (54 : ℝ) = Real.log 2 + 3 * Real.log 3 := by
      rw [show (54 : ℝ) = 2 * 3 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; ring
    linarith [log_two_bounds.1, log_three_bounds.1]
  have herr_all : ∑ m ∈ Finset.Ico a B,
      ((29.5 : ℝ) + Real.log ((m : ℝ) + 1) + (2.55 : ℝ) * Real.sqrt ((m : ℝ) + 1)) * g m <
      (0.422 : ℝ) := abel_error_sum_lt ha (by omega)
  -- Main ratio log(log(B+1)/la1) >= log(39/10)
  set lB1 : ℝ := Real.log ((B : ℝ) + 1)
  have hrat39 : (39 / 10 : ℝ) * la1 ≤ lB1 := log_pow4_add_one_ge ha
  have hmain_num : (1.253 : ℝ) < (0.92129 : ℝ) * Real.log (lB1 / la1) := by
    have hle : Real.log (39 / 10 : ℝ) ≤ Real.log (lB1 / la1) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ (by linarith)).mpr hrat39)
    have hl39 := log_39_10_gt
    nlinarith
  -- Boundary terms
  have hB_ge : (7890481 : ℝ) ≤ (B : ℝ) := by
    have ha53 : (53 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hp : (53 : ℝ) ^ 4 ≤ (a : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) ha53 4
    have hB : (B : ℝ) = (a : ℝ) ^ 4 := by dsimp [B]; push_cast; rfl
    rw [hB]; linarith [show (7890481 : ℝ) = (53 : ℝ) ^ 4 by norm_num]
  have hbdyB : (0.90 : ℝ) / lB1 ≤ θ (B : ℝ) * w B := by
    have hthB := theta_ge_2500 (by linarith : (2500 : ℝ) ≤ (B : ℝ))
    have hlB_sq : Real.log (B : ℝ) ≤ 2 * Real.sqrt (B : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (B : ℝ)))
      rw [Real.log_sqrt (by linarith)] at h
      have hsq : (2800 : ℝ) ≤ Real.sqrt (B : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2800)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hsqB : (2800 : ℝ) * Real.sqrt (B : ℝ) ≤ (B : ℝ) := by
      have hsq : (2800 : ℝ) ≤ Real.sqrt (B : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2800)]
        exact Real.sqrt_le_sqrt (by linarith)
      have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (B : ℝ))
      rwa [Real.mul_self_sqrt (by linarith)] at this
    have hthB' : (0.90 : ℝ) * ((B : ℝ) + 1) ≤ θ (B : ℝ) := by linarith
    have hlB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
    have hlB_le : Real.log (B : ℝ) ≤ lB1 := Real.log_le_log (by linarith) (by linarith)
    calc (0.90 : ℝ) / lB1 ≤ (0.90 : ℝ) / Real.log (B : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hlB_pos hlB_le
      _ = ((0.90 : ℝ) * ((B : ℝ) + 1)) * w B := by dsimp [w]; field_simp
      _ ≤ θ (B : ℝ) * w B := mul_le_mul_of_nonneg_right hthB' (by dsimp [w]; positivity)
  have hbdya : (0.92129 : ℝ) / la1 - θ ((a - 1 : ℕ) : ℝ) * w a ≥ -(0.120 : ℝ) := by
    have hla_pos : 0 < Real.log (a : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < a by omega))
    have hla_gt : (3.969 : ℝ) < Real.log (a : ℝ) :=
      lt_of_lt_of_le log_53_gt (Real.log_le_log (by norm_num) (by exact_mod_cast ha))
    have htha : θ ((a - 1 : ℕ) : ℝ) * w a ≤ Real.log 4 / Real.log (a : ℝ) := by
      have h1 := Chebyshev.theta_le_log4_mul_x (x := ((a - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
      have h2 : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) + 1 := by
        exact_mod_cast (show a - 1 ≤ a + 1 by omega)
      have h3 : θ ((a - 1 : ℕ) : ℝ) ≤ Real.log 4 * ((a : ℝ) + 1) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith [log_four_bounds.1]))
      calc θ ((a - 1 : ℕ) : ℝ) * w a
          ≤ (Real.log 4 * ((a : ℝ) + 1)) * w a :=
            mul_le_mul_of_nonneg_right h3 (by dsimp [w]; positivity)
        _ = Real.log 4 / Real.log (a : ℝ) := by dsimp [w]; field_simp
    have hla1_le : la1 ≤ (1.005 : ℝ) * Real.log (a : ℝ) := by
      have hd : la1 - Real.log (a : ℝ) ≤ 1 / (a : ℝ) := by
        simpa [la1] using log_sub_le_inv (by exact_mod_cast (show 0 < a by omega))
          (by linarith : (a : ℝ) ≤ (a : ℝ) + 1)
      have hinv : 1 / (a : ℝ) ≤ 1 / (53 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha)
      linarith
    have hlo1 : (0.92129 : ℝ) / ((1.005 : ℝ) * Real.log (a : ℝ)) ≤ (0.92129 : ℝ) / la1 :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hla1_le
    have hdiff : ((0.92129 : ℝ) / (1.005 : ℝ) - Real.log 4) / Real.log (a : ℝ) ≥ -(0.120 : ℝ) := by
      rw [ge_iff_le, le_div_iff₀ hla_pos]
      linarith [log_four_bounds.2]
    have : (0.92129 : ℝ) / ((1.005 : ℝ) * Real.log (a : ℝ)) - Real.log 4 / Real.log (a : ℝ) =
        ((0.92129 : ℝ) / (1.005 : ℝ) - Real.log 4) / Real.log (a : ℝ) := by
      rw [← div_div]; ring
    linarith
  have hbdyB_net : ((0.90 : ℝ) - (0.92129 : ℝ)) / lB1 ≥ -(0.002 : ℝ) := by
    have hlB1_gt : (15 : ℝ) < lB1 := by linarith
    rw [ge_iff_le, le_div_iff₀ (by linarith)]
    linarith
  -- Combine all pieces!
  have hsum_lb : (0.92129 : ℝ) * (Real.log (lB1 / la1) + (1 / la1 - 1 / lB1)) - (0.422 : ℝ) ≤
      ∑ m ∈ Finset.Ico a B, θ (m : ℝ) * g m := by
    have h1 : ∑ m ∈ Finset.Ico a B,
        ((0.92129 : ℝ) * ((m : ℝ) + 2) -
          ((29.5 : ℝ) + Real.log ((m : ℝ) + 1) + (2.55 : ℝ) * Real.sqrt ((m : ℝ) + 1))) * g m ≤
        ∑ m ∈ Finset.Ico a B, θ (m : ℝ) * g m :=
      Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hth_split m hm) (hg_pos m hm)
    have h2 : ∑ m ∈ Finset.Ico a B,
        ((0.92129 : ℝ) * ((m : ℝ) + 2) -
          ((29.5 : ℝ) + Real.log ((m : ℝ) + 1) + (2.55 : ℝ) * Real.sqrt ((m : ℝ) + 1))) * g m =
        (0.92129 : ℝ) * (∑ m ∈ Finset.Ico a B, ((m : ℝ) + 2) * g m) -
          ∑ m ∈ Finset.Ico a B,
            ((29.5 : ℝ) + Real.log ((m : ℝ) + 1) + (2.55 : ℝ) * Real.sqrt ((m : ℝ) + 1)) * g m := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    linarith [herr_all, hmain_tele]
  have hsum_eq : (0.92129 : ℝ) * (Real.log (lB1 / la1) + (1 / la1 - 1 / lB1)) =
      (0.92129 : ℝ) * Real.log (lB1 / la1) + (0.92129 : ℝ) / la1 - (0.92129 : ℝ) / lB1 :=
    by ring
  have hbdy_eq : ((0.90 : ℝ) - (0.92129 : ℝ)) / lB1 =
      (0.90 : ℝ) / lB1 - (0.92129 : ℝ) / lB1 := by ring
  linarith [log_two_bounds.2]

/-- Prime count in `[L + 1, U]` from `θ U - θ L`. -/
private lemma theta_diff_le_card_primes {L U : ℕ} (hLU : L ≤ U) :
    θ (U : ℝ) - θ (L : ℝ) ≤
      (((Finset.Ioc L U).filter Nat.Prime).card : ℝ) * Real.log (U : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log U, Chebyshev.theta_eq_sum_primesLE_log L]
  have hsub : Nat.primesLE L ⊆ Nat.primesLE U := fun p hp => by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨by omega, hp.2⟩
  rw [← Finset.sum_sdiff hsub]
  have hsdiff : Nat.primesLE U \ Nat.primesLE L = (Finset.Ioc L U).filter Nat.Prime := by
    ext p
    simp only [mem_sdiff, Nat.mem_primesLE, mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, hp⟩, h2⟩
      exact ⟨⟨by by_contra hle; exact h2 ⟨by omega, hp⟩, h1⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨h2, hp⟩, fun ⟨h3, _⟩ => by omega⟩
  rw [add_sub_cancel_right, hsdiff]
  calc ∑ p ∈ (Finset.Ioc L U).filter Nat.Prime, Real.log (p : ℝ)
      ≤ ∑ _p ∈ (Finset.Ioc L U).filter Nat.Prime, Real.log (U : ℝ) :=
        Finset.sum_le_sum fun p hp => by
          rw [mem_filter, Finset.mem_Ioc] at hp
          exact Real.log_le_log (Nat.cast_pos.mpr hp.2.pos) (by exact_mod_cast hp.1.2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma log_div_mono_ge {x₀ x : ℝ} (hx₀ : 3 ≤ x₀) (hx : x₀ ≤ x) :
    Real.log x / x ≤ Real.log x₀ / x₀ := by
  have hx0_pos : 0 < x₀ := by linarith
  have hx_pos : 0 < x := by linarith
  have hd : Real.log x - Real.log x₀ ≤ (x - x₀) / x₀ := log_sub_le_inv hx0_pos hx
  have hl0 : 1 ≤ Real.log x₀ := by
    have : Real.log 3 ≤ Real.log x₀ := Real.log_le_log (by norm_num) hx₀
    linarith [log_three_bounds.1]
  rw [div_le_div_iff₀ hx_pos hx0_pos]
  have : (Real.log x - Real.log x₀) * x₀ ≤ x - x₀ := (le_div_iff₀ hx0_pos).mp hd
  nlinarith

private lemma primes_in_half_gap {Q : ℕ} (hQ : 3580 ≤ Q) :
    (0.282 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) ≤
      (((Finset.Ioc (Q / 2) (Q - 1)).filter Nat.Prime).card : ℝ) := by
  have hQr : (3580 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ1 : (Q - 1 : ℕ) = (Q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlo := theta_ge_2500 (x := ((Q - 1 : ℕ) : ℝ)) (by rw [hQ1]; linarith)
  have hhi := theta_le_sharp (x := ((Q / 2 : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have hhalf : ((Q / 2 : ℕ) : ℝ) ≤ (Q : ℝ) / 2 := by
    have : 2 * (Q / 2) ≤ Q := Nat.mul_div_le Q 2
    have hcast : (2 : ℝ) * ((Q / 2 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast this
    linarith
  have hl1 : Real.log ((Q - 1 : ℕ) : ℝ) ≤ Real.log (Q : ℝ) :=
    Real.log_le_log (by rw [hQ1]; linarith) (by rw [hQ1]; linarith)
  have hl2 : Real.log (((Q / 2 : ℕ) : ℝ) + 1) ≤ Real.log (Q : ℝ) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsq : Real.sqrt ((Q - 1 : ℕ) : ℝ) ≤ Real.sqrt (Q : ℝ) :=
    Real.sqrt_le_sqrt (by rw [hQ1]; linarith)
  have hlogQ : Real.log (Q : ℝ) ≤ (Real.log 3580 / 3580) * (Q : ℝ) :=
    (div_le_iff₀ (by linarith)).mp (log_div_mono_ge (by norm_num) hQr)
  have hl3580 : Real.log (3580 : ℝ) < (8.19 : ℝ) := by
    have h1 : Real.log (3580 : ℝ) ≤ Real.log 3600 := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log (3600 : ℝ) = 4 * Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 := by
      rw [show (3600 : ℝ) = 2 ^ 4 * 3 ^ 2 * 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    linarith [log_two_bounds.2, log_three_bounds.2, log_five_bounds.2]
  have hsqQ : Real.sqrt (Q : ℝ) ≤ (Q : ℝ) / (59.8 : ℝ) := by
    have h59 : (59.8 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 59.8)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have := mul_le_mul_of_nonneg_right h59 (Real.sqrt_nonneg (Q : ℝ))
    rw [Real.mul_self_sqrt (by linarith)] at this
    rwa [le_div_iff₀' (by norm_num)]
  have hlogQ' : Real.log (Q : ℝ) ≤ (8.19 / 3580 : ℝ) * (Q : ℝ) :=
    hlogQ.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hlo' : (0.92129 : ℝ) * ((Q : ℝ) - 31) - Real.log (Q : ℝ) - (1.90 : ℝ) * Real.sqrt (Q : ℝ) ≤
      θ ((Q - 1 : ℕ) : ℝ) := by
    have : ((Q - 1 : ℕ) : ℝ) - 29 = (Q : ℝ) - 30 := by rw [hQ1]; ring
    linarith
  have hhi' : θ ((Q / 2 : ℕ) : ℝ) ≤ (1.10556 / 2 : ℝ) * (Q : ℝ) + (19.1 : ℝ) * Real.log (Q : ℝ) :=
    by linarith
  have h1 : (20.1 : ℝ) * Real.log (Q : ℝ) ≤ (0.0460 : ℝ) * (Q : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogQ' (by norm_num : (0 : ℝ) ≤ 20.1)
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
  have h2 : (1.90 : ℝ) * Real.sqrt (Q : ℝ) ≤ (0.0318 : ℝ) * (Q : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hsqQ (by norm_num : (0 : ℝ) ≤ 1.90)
    rw [show (1.90 : ℝ) * ((Q : ℝ) / (59.8 : ℝ)) = (1.90 / 59.8 : ℝ) * (Q : ℝ) by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
  have h3 : (0.92129 : ℝ) * 31 ≤ (0.0080 : ℝ) * (Q : ℝ) := by linarith
  have hdiff : (0.282 : ℝ) * (Q : ℝ) ≤ θ ((Q - 1 : ℕ) : ℝ) - θ ((Q / 2 : ℕ) : ℝ) := by linarith
  have hcard := theta_diff_le_card_primes (L := Q / 2) (U := Q - 1) (by omega)
  have hlQ1 : Real.log ((Q - 1 : ℕ) : ℝ) ≤ Real.log (Q : ℝ) := hl1
  have hlQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  rw [div_le_iff₀ hlQ_pos]
  have : (((Finset.Ioc (Q / 2) (Q - 1)).filter Nat.Prime).card : ℝ) * Real.log ((Q - 1 : ℕ) : ℝ) ≤
      (((Finset.Ioc (Q / 2) (Q - 1)).filter Nat.Prime).card : ℝ) * Real.log (Q : ℝ) :=
    mul_le_mul_of_nonneg_left hlQ1 (Nat.cast_nonneg _)
  linarith

private lemma primes_in_nine_fifths_gap {Q : ℕ} (hQ : 3580 ≤ Q) :
    (0.449 : ℝ) * (Q : ℝ) / Real.log (2 * (Q : ℝ)) ≤
      (((Finset.Ioc Q ((9 * Q) / 5)).filter Nat.Prime).card : ℝ) := by
  set M := (9 * Q) / 5
  have hQr : (3580 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hM_lo : (9 / 5 : ℝ) * (Q : ℝ) - 1 ≤ (M : ℝ) := by
    have : 9 * Q - 4 ≤ 5 * M := by omega
    have hcast : (9 : ℝ) * (Q : ℝ) - 4 ≤ 5 * (M : ℝ) := by
      have h1 : ((9 * Q - 4 : ℕ) : ℝ) ≤ ((5 * M : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h1
      push_cast at h1
      linarith
    linarith
  have hM_hi : (M : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast (show M ≤ 2 * Q by omega)
  have hlo := theta_ge_2500 (x := (M : ℝ)) (by linarith)
  have hhi := theta_le_sharp (x := (Q : ℝ)) (by linarith)
  have hlM : Real.log (M : ℝ) ≤ Real.log (2 * (Q : ℝ)) :=
    Real.log_le_log (by linarith) hM_hi
  have hlQ1 : Real.log ((Q : ℝ) + 1) ≤ Real.log (2 * (Q : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2Q : Real.log (2 * (Q : ℝ)) ≤ (Real.log 7160 / 3580) * (Q : ℝ) := by
    have h := log_div_mono_ge (x₀ := 7160) (x := 2 * (Q : ℝ)) (by norm_num) (by linarith)
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (Q : ℝ))).mp h
    linarith
  have hl7160 : Real.log (7160 : ℝ) < (8.89 : ℝ) := by
    have h1 : Real.log (7160 : ℝ) ≤ Real.log 7200 := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log (7200 : ℝ) = 5 * Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 := by
      rw [show (7200 : ℝ) = 2 ^ 5 * 3 ^ 2 * 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    linarith [log_two_bounds.2, log_three_bounds.2, log_five_bounds.2]
  have hsqM : Real.sqrt (M : ℝ) ≤ (Q : ℝ) / (42.3 : ℝ) := by
    have hsq : Real.sqrt (M : ℝ) ≤ Real.sqrt (2 * (Q : ℝ)) := Real.sqrt_le_sqrt hM_hi
    have h84 : (84.6 : ℝ) ≤ Real.sqrt (2 * (Q : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 84.6)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_right h84 (Real.sqrt_nonneg (2 * (Q : ℝ)))
    rw [Real.mul_self_sqrt (by linarith)] at hmul
    have : Real.sqrt (2 * (Q : ℝ)) ≤ (Q : ℝ) / (42.3 : ℝ) := by
      rw [le_div_iff₀' (by norm_num)]; linarith
    exact hsq.trans this
  have hlog2Q' : Real.log (2 * (Q : ℝ)) ≤ (8.89 / 3580 : ℝ) * (Q : ℝ) :=
    hlog2Q.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hlo' : (0.92129 : ℝ) * ((9 / 5 : ℝ) * (Q : ℝ) - 31) - Real.log (2 * (Q : ℝ)) -
      (1.90 : ℝ) * ((Q : ℝ) / (42.3 : ℝ)) ≤ θ (M : ℝ) := by linarith
  have hhi' : θ (Q : ℝ) ≤ (1.10556 : ℝ) * (Q : ℝ) + (19.1 : ℝ) * Real.log (2 * (Q : ℝ)) :=
    by linarith
  have h1 : (20.1 : ℝ) * Real.log (2 * (Q : ℝ)) ≤ (0.0500 : ℝ) * (Q : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog2Q' (by norm_num : (0 : ℝ) ≤ 20.1)
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
  have h2 : (1.90 : ℝ) * ((Q : ℝ) / (42.3 : ℝ)) ≤ (0.0450 : ℝ) * (Q : ℝ) := by
    rw [show (1.90 : ℝ) * ((Q : ℝ) / (42.3 : ℝ)) = (1.90 / 42.3 : ℝ) * (Q : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
  have h3 : (0.92129 : ℝ) * 31 ≤ (0.0080 : ℝ) * (Q : ℝ) := by linarith
  have hdiff : (0.449 : ℝ) * (Q : ℝ) ≤ θ (M : ℝ) - θ (Q : ℝ) := by linarith
  have hcard := theta_diff_le_card_primes (L := Q) (U := M) (by omega)
  have hl2Q_pos : 0 < Real.log (2 * (Q : ℝ)) := Real.log_pos (by linarith)
  rw [div_le_iff₀ hl2Q_pos]
  have : (((Finset.Ioc Q M).filter Nat.Prime).card : ℝ) * Real.log (M : ℝ) ≤
      (((Finset.Ioc Q M).filter Nat.Prime).card : ℝ) * Real.log (2 * (Q : ℝ)) :=
    mul_le_mul_of_nonneg_left hlM (Nat.cast_nonneg _)
  linarith

private lemma sum_log_two_mul_add_one (m : ℕ) :
    (m : ℝ) * (Real.log (2 * (m : ℝ) + 1) - 1) ≤
      ∑ i ∈ Finset.Icc 1 m, Real.log (2 * (i : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
    push_cast
    have hd : Real.log (2 * ((m : ℝ) + 1) + 1) - Real.log (2 * (m : ℝ) + 1) ≤
        2 / (2 * (m : ℝ) + 1) := by
      have h := log_sub_le_inv (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)
        (by linarith : 2 * (m : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) + 1)
      have : 2 * ((m : ℝ) + 1) + 1 - (2 * (m : ℝ) + 1) = 2 := by ring
      rwa [this] at h
    have hmul : (m : ℝ) * (Real.log (2 * ((m : ℝ) + 1) + 1) - Real.log (2 * (m : ℝ) + 1)) ≤ 1 := by
      have hmr : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      calc (m : ℝ) * (Real.log (2 * ((m : ℝ) + 1) + 1) - Real.log (2 * (m : ℝ) + 1))
          ≤ (m : ℝ) * (2 / (2 * (m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hd hmr
        _ ≤ 1 := by rw [← mul_div_assoc, div_le_one (by positivity)]; linarith
    linarith

private lemma div_log_two_mul_ge_half_R {R Q : ℝ} (hR : 501 ≤ R)
    (hQ : (R - 1) * (Real.log (2 * (R - 1) + 1) - 1) ≤ Real.log 4 * Q) :
    (0.50 : ℝ) * R ≤ Q / Real.log (2 * Q) := by
  set t : ℝ := (R - 1) * (Real.log (2 * R - 1) - 1) / Real.log 4
  have hl4_pos : 0 < Real.log 4 := by linarith [log_four_bounds.1]
  have hl4_ub := log_four_bounds.2
  have hl2R : (6.907 : ℝ) < Real.log (2 * R - 1) := by
    have h1 : Real.log 1000 ≤ Real.log (2 * R - 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h2 : Real.log (1000 : ℝ) = 3 * Real.log 2 + 3 * Real.log 5 := by
      rw [show (1000 : ℝ) = 2 ^ 3 * 5 ^ 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      ring
    linarith [log_two_bounds.1, log_five_bounds.1]
  have htQ : t ≤ Q := by
    dsimp [t]
    rw [div_le_iff₀ hl4_pos, show 2 * R - 1 = 2 * (R - 1) + 1 by ring]
    linarith
  have ht_gt : (2100 : ℝ) < t := by
    dsimp [t]
    rw [lt_div_iff₀ hl4_pos]
    nlinarith
  have hQ_pos : 0 < Q := by linarith
  have hmon : t / Real.log (2 * t) ≤ Q / Real.log (2 * Q) := by
    have h := log_div_mono_ge (x₀ := 2 * t) (x := 2 * Q) (by linarith) (by linarith)
    have hlt_pos : 0 < Real.log (2 * t) := Real.log_pos (by linarith)
    have hlQ_pos : 0 < Real.log (2 * Q) := Real.log_pos (by linarith)
    rw [div_le_div_iff₀ hlt_pos hlQ_pos]
    have := (div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * Q)
      (by linarith : (0 : ℝ) < 2 * t)).mp h
    nlinarith
  suffices h0 : (0.50 : ℝ) * R ≤ t / Real.log (2 * t) from h0.trans hmon
  rw [le_div_iff₀ (Real.log_pos (by linarith))]
  -- Need 0.50 * R * log(2 * t) <= (R - 1) * (log(2*R - 1) - 1) / log 4.
  -- Note 2 * t = (2 / log 4) * (R - 1) * (log(2*R - 1) - 1) <= (2*R - 1) * (log(2*R - 1) - 1),
  -- and log(u) <= 0.31 * u for all u >= 5.9 (since log(5.9) < 1.78 < 1.829 = 0.31 * 5.9)!
  set u : ℝ := Real.log (2 * R - 1) - 1
  have hu : (5.907 : ℝ) < u := by dsimp [u]; linarith

  have h2t_sharp : 2 * t ≤ (0.722 : ℝ) * (2 * R - 1) * u := by
    have hteq : 2 * t = (2 * (R - 1) * u) / Real.log 4 := by dsimp [t, u]; ring
    rw [hteq, div_le_iff₀ hl4_pos]
    have hl4_lo : (1.38629 : ℝ) < Real.log 4 := by linarith [log_four_bounds.1]
    have h1 : 2 * (R - 1) ≤ (0.722 : ℝ) * (2 * R - 1) * Real.log 4 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ u by linarith)
    linarith
  have hlu_sharp : Real.log u ≤ (0.80 : ℝ) + (0.17 : ℝ) * u := by
    have hl6 : Real.log (6 : ℝ) < (1.792 : ℝ) := by
      have : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [log_two_bounds.2, log_three_bounds.2]
    by_cases hu6 : u ≤ 6
    · have : Real.log u ≤ Real.log 6 := Real.log_le_log (by linarith) hu6
      linarith
    · have hd := log_sub_le_inv (by norm_num : (0 : ℝ) < 6) (by linarith : (6 : ℝ) ≤ u)
      linarith
  have hl0722 : Real.log (0.722 : ℝ) < -(0.32 : ℝ) := by
    have h1 : Real.log (0.722 : ℝ) ≤ Real.log (3 / 4 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]; ring
    have h3 : Real.log (0.722 : ℝ) ≤ Real.log (13 / 18 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log (13 / 18 : ℝ) = Real.log (13 / 12 : ℝ) + Real.log 2 - Real.log 3 := by
      rw [show (13 / 18 : ℝ) = (13 / 12) * 2 / 3 by norm_num,
        Real.log_div (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    have h5 : Real.log (13 / 12 : ℝ) ≤ (1 / 12 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 13 / 12)
      linarith
    linarith [log_two_bounds.2, log_three_bounds.1]
  have hl2t_sharp : Real.log (2 * t) ≤ (1.17 : ℝ) * u + (1.48 : ℝ) := by
    calc Real.log (2 * t) ≤ Real.log ((0.722 : ℝ) * (2 * R - 1) * u) :=
          Real.log_le_log (by linarith) h2t_sharp
      _ = Real.log (0.722 : ℝ) + (u + 1) + Real.log u := by
          rw [Real.log_mul (by linarith) (by linarith),
            Real.log_mul (by norm_num) (by linarith)]
          dsimp [u]; ring
      _ ≤ (1.17 : ℝ) * u + (1.48 : ℝ) := by linarith
  have ht_lb : (0.7213 : ℝ) * (R - 1) * u ≤ t := by
    have hteq : t = ((R - 1) * u) / Real.log 4 := rfl
    rw [hteq, le_div_iff₀ hl4_pos]
    have hprod : 0 ≤ (R - 1) * u := mul_nonneg (by linarith) (by linarith)
    nlinarith
  nlinarith

private lemma final_log_ineq {a : ℕ} (ha : 59 ≤ a) :
    1 / (2 * (a : ℝ) - 3) ≤ (0.282 : ℝ) / ((36 / 5 : ℝ) * Real.log (a : ℝ)) := by
  have har : (59 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hla_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hl59 : Real.log (59 : ℝ) < (4.095 : ℝ) := by
    have h1 : Real.log (59 : ℝ) ≤ Real.log 60 := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log (60 : ℝ) = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (60 : ℝ) = 2 ^ 2 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      ring
    linarith [log_two_bounds.2, log_three_bounds.2, log_five_bounds.2]
  have hla : Real.log (a : ℝ) ≤ (4.095 : ℝ) + ((a : ℝ) - 59) / 59 := by
    have := log_sub_le_inv (by norm_num : (0 : ℝ) < 59) har
    linarith
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

/-! ### Section 5: Certified prime table up to 3697 and finite products -/

private def gapOk (p q : ℕ) : Prop :=
  q.Prime ∧ p < q ∧ ∀ m : ℕ, p < m → m < q → ¬ m.Prime

private lemma nthP_step {j p q : ℕ} (hj : nthP j = p) (hg : gapOk p q) : nthP (j + 1) = q := by
  rcases hg with ⟨hq, hpq, hno⟩
  have hgt : p < nthP (j + 1) := hj ▸ nthP_strictMono (Nat.lt_succ_self j)
  have hge : q ≤ nthP (j + 1) := by
    by_contra hlt
    exact hno (nthP (j + 1)) hgt (by omega) (nthP_prime (j + 1))
  set c := Nat.count Nat.Prime q
  have hc : nthP c = q := nthP_count_prime hq
  have hcj : j < c := by
    by_contra hle
    have := nthP_strictMono.monotone (show c ≤ j by omega)
    omega
  have hle : nthP (j + 1) ≤ q := hc ▸ nthP_strictMono.monotone (show j + 1 ≤ c by omega)
  omega

private lemma not_prime_of_mod {d m : ℕ} (hd : 1 < d) (hdm : d < m) (hm : m % d = 0) :
    ¬ m.Prime := fun hp => by
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with rfl | rfl <;> omega

private def notCop30 (m : ℕ) : Prop :=
  let r := m % 30
  r ≠ 1 ∧ r ≠ 7 ∧ r ≠ 11 ∧ r ≠ 13 ∧ r ≠ 17 ∧ r ≠ 19 ∧ r ≠ 23 ∧ r ≠ 29

private lemma not_prime_of_notCop30 {m : ℕ} (hm : 5 < m) (h : notCop30 m) : ¬ m.Prime := by
  dsimp [notCop30] at h
  have hd : m % 2 = 0 ∨ m % 3 = 0 ∨ m % 5 = 0 := by
    have hr : m % 30 < 30 := Nat.mod_lt m (by omega)
    have h2 : m % 2 = (m % 30) % 2 := by omega
    have h3 : m % 3 = (m % 30) % 3 := by omega
    have h5 : m % 5 = (m % 30) % 5 := by omega
    rw [h2, h3, h5]
    generalize m % 30 = r at h hr ⊢
    interval_cases r <;> omega
  rcases hd with h0 | h0 | h0
  · exact not_prime_of_mod (by omega) (by omega) h0
  · exact not_prime_of_mod (by omega) (by omega) h0
  · exact not_prime_of_mod (by omega) (by omega) h0

private lemma gap_mod30 {p q : ℕ} (hp5 : 5 ≤ p) (hq : q.Prime) (hpq : p < q)
    (h : ∀ m : ℕ, p < m → m < q → notCop30 m) : gapOk p q :=
  ⟨hq, hpq, fun m h1 h2 => not_prime_of_notCop30 (by omega) (h m h1 h2)⟩

private lemma gap_wit {p q : ℕ} (ws : List (ℕ × ℕ)) (hp5 : 5 ≤ p) (hq : q.Prime) (hpq : p < q)
    (hw : ∀ x ∈ ws, 1 < x.2 ∧ x.2 < x.1 ∧ x.1 % x.2 = 0)
    (h : ∀ m : ℕ, p < m → m < q → notCop30 m ∨ m ∈ ws.map Prod.fst) : gapOk p q :=
  ⟨hq, hpq, fun m h1 h2 => by
    rcases h m h1 h2 with hm | hm
    · exact not_prime_of_notCop30 (by omega) hm
    · rw [List.mem_map] at hm
      rcases hm with ⟨⟨c, d⟩, hmem, rfl⟩
      obtain ⟨hd1, hdm, hmod⟩ := hw (c, d) hmem
      exact not_prime_of_mod hd1 hdm hmod⟩

private lemma chain_get {j p : ℕ} {L : List ℕ} (hj : nthP j = p) (hc : L.IsChain gapOk)
    (hhd : ∀ q, L.head? = some q → gapOk p q) :
    ∀ (i : ℕ) (hi : i < L.length), nthP (j + 1 + i) = L[i] := by
  induction L generalizing j p with
  | nil => intro i hi; simp at hi
  | cons q rest ih =>
    have hg : gapOk p q := hhd q rfl
    have hj1 : nthP (j + 1) = q := nthP_step hj hg
    intro i hi
    rcases i with _ | i'
    · simpa using hj1
    · have hrest : rest.IsChain gapOk := by
        cases rest with
        | nil => exact List.isChain_nil
        | cons r rs => exact (List.isChain_cons_cons.mp hc).2
      have hhd' : ∀ r, rest.head? = some r → gapOk q r := by
        cases rest with
        | nil => intro r hr; simp at hr
        | cons r rs =>
          intro r' hr
          simp only [List.head?_cons, Option.some.injEq] at hr
          subst hr
          exact (List.isChain_cons_cons.mp hc).1
      have h := ih hj1 hrest hhd' i' (by simpa using hi)
      rw [show j + 1 + (i' + 1) = j + 1 + 1 + i' by omega]
      simpa using h

private lemma chain_step {p q : ℕ} {rest : List ℕ} (hg : gapOk p q)
    (hrest : (q :: rest).IsChain gapOk) : (p :: q :: rest).IsChain gapOk :=
  List.isChain_cons_cons.mpr ⟨hg, hrest⟩

private lemma nthP_of_getD {a i val : ℕ} {L : List ℕ}
    (h : ∀ (k : ℕ) (hk : k < L.length), nthP (a + k) = L[k])
    (hi : i < L.length) (hv : L[i]? = some val) : nthP (a + i) = val := by
  have h1 := h i hi
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hv
  exact h1.trans hv

private def pBlk0 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private lemma pBlk0_chain : (5 :: pBlk0).IsChain gapOk := by
  unfold pBlk0
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(49, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(77, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(91, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk0 (i : ℕ) (hi : i < pBlk0.length) :
    nthP (3 + i) = pBlk0[i] := by
  have hc := pBlk0_chain
  have h1 : pBlk0.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk0.head? = some q → gapOk 5 q := by
    intro q hq; simp only [pBlk0, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 2) (p := 5) Nat.nth_prime_two_eq_five h1 h2 i hi

private def pBlk1 : List ℕ :=
  [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233]

private lemma pBlk1_chain : (101 :: pBlk1).IsChain gapOk := by
  unfold pBlk1
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(119, 7), (121, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(133, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(143, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(161, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(169, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(187, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(203, 7), (209, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(217, 7), (221, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk1 (i : ℕ) (hi : i < pBlk1.length) :
    nthP (26 + i) = pBlk1[i] := by
  have hc := pBlk1_chain
  have h1 : pBlk1.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk1.head? = some q → gapOk 101 q := by
    intro q hq; simp only [pBlk1, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 25) (p :=
    101) (show nthP 25 = 101 from nthP_of_getD (a := 3) (i := 22) nthP_blk0
    (show 22 < 23 by omega) rfl) h1 h2 i hi

private def pBlk2 : List ℕ :=
  [239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
   349, 353, 359, 367, 373, 379, 383]

private lemma pBlk2_chain : (233 :: pBlk2).IsChain gapOk := by
  unfold pBlk2
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(247, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(253, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(259, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(287, 7), (289, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(299, 13), (301, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(319, 11), (323, 17), (329, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(341, 11), (343, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(361, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(371, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(377, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk2 (i : ℕ) (hi : i < pBlk2.length) :
    nthP (51 + i) = pBlk2[i] := by
  have hc := pBlk2_chain
  have h1 : pBlk2.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk2.head? = some q → gapOk 233 q := by
    intro q hq; simp only [pBlk2, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 50) (p :=
    233) (show nthP 50 = 233 from nthP_of_getD (a := 26) (i := 24) nthP_blk1
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk3 : List ℕ :=
  [389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
   499, 503, 509, 521, 523, 541, 547]

private lemma pBlk3_chain : (383 :: pBlk3).IsChain gapOk := by
  unfold pBlk3
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(391, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(403, 13), (407, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(413, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(427, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(437, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(451, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(469, 7), (473, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(481, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(493, 17), (497, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(511, 7), (517, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(527, 17), (529, 23), (533, 13), (539, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk3 (i : ℕ) (hi : i < pBlk3.length) :
    nthP (76 + i) = pBlk3[i] := by
  have hc := pBlk3_chain
  have h1 : pBlk3.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk3.head? = some q → gapOk 383 q := by
    intro q hq; simp only [pBlk3, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 75) (p :=
    383) (show nthP 75 = 383 from nthP_of_getD (a := 51) (i := 24) nthP_blk2
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk4 : List ℕ :=
  [557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659, 661, 673, 677, 683, 691, 701]

private lemma pBlk4_chain : (547 :: pBlk4).IsChain gapOk := by
  unfold pBlk4
  refine chain_step (gap_wit [(551, 19), (553, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(559, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(581, 7), (583, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(589, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(611, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(623, 7), (629, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(637, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(649, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(667, 23), (671, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(679, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(689, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(697, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk4 (i : ℕ) (hi : i < pBlk4.length) :
    nthP (101 + i) = pBlk4[i] := by
  have hc := pBlk4_chain
  have h1 : pBlk4.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk4.head? = some q → gapOk 547 q := by
    intro q hq; simp only [pBlk4, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 100) (p :=
    547) (show nthP 100 = 547 from nthP_of_getD (a := 76) (i := 24) nthP_blk3
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk5 : List ℕ :=
  [709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
   829, 839, 853, 857, 859, 863, 877]

private lemma pBlk5_chain : (701 :: pBlk5).IsChain gapOk := by
  unfold pBlk5
  refine chain_step (gap_wit [(703, 19), (707, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(713, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(721, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(731, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(737, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(749, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(763, 7), (767, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(779, 19), (781, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(791, 7), (793, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(799, 17), (803, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(817, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(833, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(841, 29), (847, 7), (851, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(869, 11), (871, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk5 (i : ℕ) (hi : i < pBlk5.length) :
    nthP (126 + i) = pBlk5[i] := by
  have hc := pBlk5_chain
  have h1 : pBlk5.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk5.head? = some q → gapOk 701 q := by
    intro q hq; simp only [pBlk5, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 125) (p :=
    701) (show nthP 125 = 701 from nthP_of_getD (a := 101) (i := 24) nthP_blk4
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk6 : List ℕ :=
  [881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
   1013, 1019, 1021, 1031, 1033, 1039, 1049]

private lemma pBlk6_chain : (877 :: pBlk6).IsChain gapOk := by
  unfold pBlk6
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(889, 7), (893, 19), (899, 29), (901, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(913, 11), (917, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(923, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(931, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(943, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(949, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(959, 7), (961, 31)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(973, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(979, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(989, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1001, 7), (1003, 17), (1007, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1027, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1037, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1043, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk6 (i : ℕ) (hi : i < pBlk6.length) :
    nthP (151 + i) = pBlk6[i] := by
  have hc := pBlk6_chain
  have h1 : pBlk6.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk6.head? = some q → gapOk 877 q := by
    intro q hq; simp only [pBlk6, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 150) (p :=
    877) (show nthP 150 = 877 from nthP_of_getD (a := 126) (i := 24) nthP_blk5
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk7 : List ℕ :=
  [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
   1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229]

private lemma pBlk7_chain : (1049 :: pBlk7).IsChain gapOk := by
  unfold pBlk7
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1057, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1067, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1073, 29), (1079, 13), (1081, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1099, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1111, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1121, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1127, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1133, 11), (1139, 17), (1141, 7), (1147, 31)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1157, 13), (1159, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1169, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1177, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1183, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1189, 29)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1199, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1207, 17), (1211, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1219, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk7 (i : ℕ) (hi : i < pBlk7.length) :
    nthP (176 + i) = pBlk7[i] := by
  have hc := pBlk7_chain
  have h1 : pBlk7.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk7.head? = some q → gapOk 1049 q := by
    intro q hq; simp only [pBlk7, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 175) (p :=
    1049) (show nthP 175 = 1049 from nthP_of_getD (a := 151) (i := 24) nthP_blk6
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk8 : List ℕ :=
  [1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
   1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429]

private lemma pBlk8_chain : (1229 :: pBlk8).IsChain gapOk := by
  unfold pBlk8
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1241, 17), (1243, 11), (1247, 29)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1253, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1261, 13), (1267, 7), (1271, 31), (1273, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1309, 7), (1313, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1331, 11), (1333, 31), (1337, 7), (1339, 13), (1343, 17),
     (1349, 19), (1351, 7), (1357, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1363, 29)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1369, 37)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1379, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1387, 19), (1391, 13), (1393, 7), (1397, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1403, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1411, 17), (1417, 13), (1421, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk8 (i : ℕ) (hi : i < pBlk8.length) :
    nthP (201 + i) = pBlk8[i] := by
  have hc := pBlk8_chain
  have h1 : pBlk8.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk8.head? = some q → gapOk 1229 q := by
    intro q hq; simp only [pBlk8, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 200) (p :=
    1229) (show nthP 200 = 1229 from nthP_of_getD (a := 176) (i := 24) nthP_blk7
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk9 : List ℕ :=
  [1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
   1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597]

private lemma pBlk9_chain : (1429 :: pBlk9).IsChain gapOk := by
  unfold pBlk9
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1441, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1457, 31)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1463, 7), (1469, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1477, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1501, 19), (1507, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1513, 17), (1517, 37), (1519, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1529, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1537, 29), (1541, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1547, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1561, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1573, 11), (1577, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1589, 7), (1591, 37)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk9 (i : ℕ) (hi : i < pBlk9.length) :
    nthP (226 + i) = pBlk9[i] := by
  have hc := pBlk9_chain
  have h1 : pBlk9.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk9.head? = some q → gapOk 1429 q := by
    intro q hq; simp only [pBlk9, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 225) (p :=
    1429) (show nthP 225 = 1429 from nthP_of_getD (a := 201) (i := 24) nthP_blk8
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk10 : List ℕ :=
  [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699,
   1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783]

private lemma pBlk10_chain : (1597 :: pBlk10).IsChain gapOk := by
  unfold pBlk10
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1603, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1631, 7), (1633, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1639, 11), (1643, 31), (1649, 17), (1651, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1661, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1673, 7), (1679, 23), (1681, 41), (1687, 7), (1691, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1703, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1711, 29), (1717, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1727, 11), (1729, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1739, 37)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1751, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1757, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1763, 41), (1769, 29), (1771, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1781, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk10 (i : ℕ) (hi : i < pBlk10.length) :
    nthP (251 + i) = pBlk10[i] := by
  have hc := pBlk10_chain
  have h1 : pBlk10.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk10.head? = some q → gapOk 1597 q := by
    intro q hq; simp only [pBlk10, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 250) (p :=
    1597) (show nthP 250 = 1597 from nthP_of_getD (a := 226) (i := 24) nthP_blk9
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk11 : List ℕ :=
  [1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901,
   1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993]

private lemma pBlk11_chain : (1783 :: pBlk11).IsChain gapOk := by
  unfold pBlk11
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1793, 11), (1799, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1807, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1813, 7), (1817, 23), (1819, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1829, 31)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1837, 11), (1841, 7), (1843, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1849, 43), (1853, 17), (1859, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1883, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1891, 31), (1897, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1903, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1909, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1919, 19), (1921, 17), (1927, 41)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1937, 13), (1939, 7), (1943, 29)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1957, 19), (1961, 37), (1963, 13), (1967, 7), (1969, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1981, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(1991, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk11 (i : ℕ) (hi : i < pBlk11.length) :
    nthP (276 + i) = pBlk11[i] := by
  have hc := pBlk11_chain
  have h1 : pBlk11.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk11.head? = some q → gapOk 1783 q := by
    intro q hq; simp only [pBlk11, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 275) (p :=
    1783) (show nthP 275 = 1783 from nthP_of_getD (a := 251) (i := 24) nthP_blk10
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk12 : List ℕ :=
  [1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089,
   2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]

private lemma pBlk12_chain : (1993 :: pBlk12).IsChain gapOk := by
  unfold pBlk12
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2009, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2021, 43), (2023, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2033, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2041, 13), (2047, 23), (2051, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2057, 11), (2059, 29)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2071, 19), (2077, 31)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2093, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2101, 11), (2107, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2117, 29), (2119, 13), (2123, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2147, 19), (2149, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2159, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk12 (i : ℕ) (hi : i < pBlk12.length) :
    nthP (301 + i) = pBlk12[i] := by
  have hc := pBlk12_chain
  have h1 : pBlk12.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk12.head? = some q → gapOk 1993 q := by
    intro q hq; simp only [pBlk12, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 300) (p :=
    1993) (show nthP 300 = 1993 from nthP_of_getD (a := 276) (i := 24) nthP_blk11
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk13 : List ℕ :=
  [2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293,
   2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371]

private lemma pBlk13_chain : (2161 :: pBlk13).IsChain gapOk := by
  unfold pBlk13
  refine chain_step (gap_wit [(2167, 11), (2171, 13), (2173, 41), (2177, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2183, 37), (2189, 11), (2191, 7), (2197, 13), (2201, 31)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2209, 47)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2219, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2227, 17), (2231, 23), (2233, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2249, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2257, 37), (2261, 7), (2263, 31)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2279, 43)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2291, 29)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2299, 11), (2303, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2317, 7), (2321, 11), (2323, 23), (2327, 13), (2329, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2353, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2359, 7), (2363, 17), (2369, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk13 (i : ℕ) (hi : i < pBlk13.length) :
    nthP (326 + i) = pBlk13[i] := by
  have hc := pBlk13_chain
  have h1 : pBlk13.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk13.head? = some q → gapOk 2161 q := by
    intro q hq; simp only [pBlk13, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 325) (p :=
    2161) (show nthP 325 = 2161 from nthP_of_getD (a := 301) (i := 24) nthP_blk12
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk14 : List ℕ :=
  [2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473,
   2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579]

private lemma pBlk14_chain : (2371 :: pBlk14).IsChain gapOk := by
  unfold pBlk14
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2387, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2401, 7), (2407, 29)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2413, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2419, 41)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2429, 7), (2431, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2443, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2449, 31), (2453, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2461, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2471, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2479, 37), (2483, 13), (2489, 19), (2491, 47), (2497, 11),
     (2501, 41)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2507, 23), (2509, 13), (2513, 7), (2519, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2527, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2533, 17), (2537, 43)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2561, 13), (2563, 11), (2567, 17), (2569, 7), (2573, 31)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk14 (i : ℕ) (hi : i < pBlk14.length) :
    nthP (351 + i) = pBlk14[i] := by
  have hc := pBlk14_chain
  have h1 : pBlk14.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk14.head? = some q → gapOk 2371 q := by
    intro q hq; simp only [pBlk14, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 350) (p :=
    2371) (show nthP 350 = 2371 from nthP_of_getD (a := 326) (i := 24) nthP_blk13
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk15 : List ℕ :=
  [2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689,
   2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749]

private lemma pBlk15_chain : (2579 :: pBlk15).IsChain gapOk := by
  unfold pBlk15
  refine chain_step (gap_wit [(2581, 29), (2587, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2597, 7), (2599, 23), (2603, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2611, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2623, 43), (2627, 37), (2629, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2639, 7), (2641, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2651, 11), (2653, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2669, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2681, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2701, 37)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2717, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2723, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2737, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2743, 13), (2747, 41)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk15 (i : ℕ) (hi : i < pBlk15.length) :
    nthP (376 + i) = pBlk15[i] := by
  have hc := pBlk15_chain
  have h1 : pBlk15.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk15.head? = some q → gapOk 2579 q := by
    intro q hq; simp only [pBlk15, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 375) (p :=
    2579) (show nthP 375 = 2579 from nthP_of_getD (a := 351) (i := 24) nthP_blk14
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk16 : List ℕ :=
  [2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861,
   2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957]

private lemma pBlk16_chain : (2749 :: pBlk16).IsChain gapOk := by
  unfold pBlk16
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2759, 31), (2761, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2771, 17), (2773, 47)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2779, 7), (2783, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2807, 7), (2809, 53), (2813, 29)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2821, 7), (2827, 11), (2831, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2839, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2849, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2863, 7), (2867, 47), (2869, 19), (2873, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2881, 43)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2891, 7), (2893, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2899, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2911, 41)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2921, 23), (2923, 37)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2929, 29), (2933, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2941, 17), (2947, 7), (2951, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk16 (i : ℕ) (hi : i < pBlk16.length) :
    nthP (401 + i) = pBlk16[i] := by
  have hc := pBlk16_chain
  have h1 : pBlk16.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk16.head? = some q → gapOk 2749 q := by
    intro q hq; simp only [pBlk16, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 400) (p :=
    2749) (show nthP 400 = 2749 from nthP_of_getD (a := 376) (i := 24) nthP_blk15
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk17 : List ℕ :=
  [2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083,
   3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187]

private lemma pBlk17_chain : (2957 :: pBlk17).IsChain gapOk := by
  unfold pBlk17
  refine chain_step (gap_wit [(2959, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(2977, 13), (2981, 11), (2983, 19), (2987, 29), (2989, 7),
     (2993, 41)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3007, 31)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3013, 23), (3017, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3029, 13), (3031, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3043, 17), (3047, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3053, 43), (3059, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3071, 37), (3073, 7), (3077, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3091, 11), (3097, 19), (3101, 7), (3103, 29), (3107, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3113, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3127, 53), (3131, 31), (3133, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3139, 43), (3143, 7), (3149, 47), (3151, 23), (3157, 7),
     (3161, 29)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3173, 19), (3179, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk17 (i : ℕ) (hi : i < pBlk17.length) :
    nthP (426 + i) = pBlk17[i] := by
  have hc := pBlk17_chain
  have h1 : pBlk17.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk17.head? = some q → gapOk 2957 q := by
    intro q hq; simp only [pBlk17, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 425) (p :=
    2957) (show nthP 425 = 2957 from nthP_of_getD (a := 401) (i := 24) nthP_blk16
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk18 : List ℕ :=
  [3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313,
   3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373]

private lemma pBlk18_chain : (3187 :: pBlk18).IsChain gapOk := by
  unfold pBlk18
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3193, 31), (3197, 23), (3199, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3211, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3223, 11), (3227, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3233, 53), (3239, 41), (3241, 7), (3247, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3263, 13), (3269, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3277, 29), (3281, 17), (3283, 7), (3287, 19), (3289, 11),
     (3293, 37)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3311, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3317, 31)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3337, 47), (3341, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3349, 17), (3353, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3367, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk18 (i : ℕ) (hi : i < pBlk18.length) :
    nthP (451 + i) = pBlk18[i] := by
  have hc := pBlk18_chain
  have h1 : pBlk18.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk18.head? = some q → gapOk 3187 q := by
    intro q hq; simp only [pBlk18, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 450) (p :=
    3187) (show nthP 450 = 3187 from nthP_of_getD (a := 426) (i := 24) nthP_blk17
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk19 : List ℕ :=
  [3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517,
   3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581]

private lemma pBlk19_chain : (3373 :: pBlk19).IsChain gapOk := by
  unfold pBlk19
  refine chain_step (gap_wit [(3377, 11), (3379, 31), (3383, 17)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3397, 43), (3401, 19), (3403, 41)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3409, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3419, 13), (3421, 11), (3427, 23), (3431, 47)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3437, 7), (3439, 19), (3443, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3451, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3473, 23), (3479, 7), (3481, 59), (3487, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3493, 7), (3497, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3503, 31), (3509, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3521, 7), (3523, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3551, 53), (3553, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3563, 7), (3569, 43)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3577, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk19 (i : ℕ) (hi : i < pBlk19.length) :
    nthP (476 + i) = pBlk19[i] := by
  have hc := pBlk19_chain
  have h1 : pBlk19.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk19.head? = some q → gapOk 3373 q := by
    intro q hq; simp only [pBlk19, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 475) (p :=
    3373) (show nthP 475 = 3373 from nthP_of_getD (a := 451) (i := 24) nthP_blk18
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private def pBlk20 : List ℕ :=
  [3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697]

private lemma pBlk20_chain : (3581 :: pBlk20).IsChain gapOk := by
  unfold pBlk20
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3587, 17), (3589, 37)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3599, 59), (3601, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3611, 23)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3619, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3629, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3641, 11)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3647, 7), (3649, 41), (3653, 13)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3661, 7), (3667, 19)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  refine chain_step (gap_wit [(3679, 13), (3683, 29), (3689, 7)] (by omega)
    (by norm_num) (by omega) (by simp) (fun m _ _ => by simp [notCop30]; omega)) ?_
  refine chain_step (gap_mod30 (by omega) (by norm_num) (by omega)
    (fun m _ _ => by dsimp [notCop30]; omega)) ?_
  exact List.isChain_singleton _

private lemma nthP_blk20 (i : ℕ) (hi : i < pBlk20.length) :
    nthP (501 + i) = pBlk20[i] := by
  have hc := pBlk20_chain
  have h1 : pBlk20.IsChain gapOk := (List.isChain_cons_cons.mp hc).2
  have h2 : ∀ q, pBlk20.head? = some q → gapOk 3581 q := by
    intro q hq; simp only [pBlk20, List.head?_cons, Option.some.injEq] at hq
    subst hq; exact (List.isChain_cons_cons.mp hc).1
  simpa [Nat.add_assoc] using chain_get (j := 500) (p :=
    3581) (show nthP 500 = 3581 from nthP_of_getD (a := 476) (i := 24) nthP_blk19
    (show 24 < 25 by omega) rfl) h1 h2 i hi

private lemma consProd_add (n0 k₁ k₂ : ℕ) :
    consProd n0 (k₁ + k₂) = consProd n0 k₁ * consProd (n0 + k₁) k₂ := by
  unfold consProd
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ => by rw [Nat.add_assoc]

private lemma list_prod_eq_consProd : ∀ (a : ℕ) (L : List ℕ),
    (∀ (i : ℕ) (hi : i < L.length), nthP (a + i) = L[i]) →
    consProd a L.length = (L.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod
  | _, [], _ => by simp [consProd]
  | a, p :: ps, h => by
    have h0 : nthP a = p := by
      have h0' := h 0 (by simp); rw [Nat.add_zero] at h0'; exact h0'
    have hrest : ∀ (i : ℕ) (hi : i < ps.length), nthP (a + 1 + i) = ps[i] := fun i hi => by
      have h1 := h (i + 1) (by simp [hi])
      rw [show a + (i + 1) = a + 1 + i by omega] at h1
      exact h1
    rw [List.length_cons, show ps.length + 1 = 1 + ps.length by omega, consProd_add,
      list_prod_eq_consProd (a + 1) ps hrest]
    simp [consProd, h0]

private lemma cprod_blk0 :
    (21300061 / 10000000 : ℝ) ≤ consProd 3 23 ∧
      consProd 3 23 ≤ (21300062 / 10000000 : ℝ) := by
  have heq : consProd 3 23 =
      (pBlk0.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 3 pBlk0 nthP_blk0
  rw [heq]; unfold pBlk0; norm_num

private lemma cprod_blk1 :
    (11712480 / 10000000 : ℝ) ≤ consProd 26 25 ∧
      consProd 26 25 ≤ (11712481 / 10000000 : ℝ) := by
  have heq : consProd 26 25 =
      (pBlk1.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 26 pBlk1 nthP_blk1
  rw [heq]; unfold pBlk1; norm_num

private lemma cprod_blk2 :
    (10857022 / 10000000 : ℝ) ≤ consProd 51 25 ∧
      consProd 51 25 ≤ (10857023 / 10000000 : ℝ) := by
  have heq : consProd 51 25 =
      (pBlk2.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 51 pBlk2 nthP_blk2
  rw [heq]; unfold pBlk2; norm_num

private lemma cprod_blk3 :
    (10559316 / 10000000 : ℝ) ≤ consProd 76 25 ∧
      consProd 76 25 ≤ (10559317 / 10000000 : ℝ) := by
  have heq : consProd 76 25 =
      (pBlk3.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 76 pBlk3 nthP_blk3
  rw [heq]; unfold pBlk3; norm_num

private lemma cprod_blk4 :
    (10409435 / 10000000 : ℝ) ≤ consProd 101 25 ∧
      consProd 101 25 ≤ (10409436 / 10000000 : ℝ) := by
  have heq : consProd 101 25 =
      (pBlk4.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 101 pBlk4 nthP_blk4
  rw [heq]; unfold pBlk4; norm_num

private lemma cprod_blk5 :
    (10321231 / 10000000 : ℝ) ≤ consProd 126 25 ∧
      consProd 126 25 ≤ (10321232 / 10000000 : ℝ) := by
  have heq : consProd 126 25 =
      (pBlk5.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 126 pBlk5 nthP_blk5
  rw [heq]; unfold pBlk5; norm_num

private lemma cprod_blk6 :
    (10262293 / 10000000 : ℝ) ≤ consProd 151 25 ∧
      consProd 151 25 ≤ (10262294 / 10000000 : ℝ) := by
  have heq : consProd 151 25 =
      (pBlk6.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 151 pBlk6 nthP_blk6
  rw [heq]; unfold pBlk6; norm_num

private lemma cprod_blk7 :
    (10222343 / 10000000 : ℝ) ≤ consProd 176 25 ∧
      consProd 176 25 ≤ (10222344 / 10000000 : ℝ) := by
  have heq : consProd 176 25 =
      (pBlk7.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 176 pBlk7 nthP_blk7
  rw [heq]; unfold pBlk7; norm_num

private lemma cprod_blk8 :
    (10190703 / 10000000 : ℝ) ≤ consProd 201 25 ∧
      consProd 201 25 ≤ (10190704 / 10000000 : ℝ) := by
  have heq : consProd 201 25 =
      (pBlk8.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 201 pBlk8 nthP_blk8
  rw [heq]; unfold pBlk8; norm_num

private lemma cprod_blk9 :
    (10167059 / 10000000 : ℝ) ≤ consProd 226 25 ∧
      consProd 226 25 ≤ (10167060 / 10000000 : ℝ) := by
  have heq : consProd 226 25 =
      (pBlk9.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 226 pBlk9 nthP_blk9
  rw [heq]; unfold pBlk9; norm_num

private lemma cprod_blk10 :
    (10149601 / 10000000 : ℝ) ≤ consProd 251 25 ∧
      consProd 251 25 ≤ (10149602 / 10000000 : ℝ) := by
  have heq : consProd 251 25 =
      (pBlk10.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 251 pBlk10 nthP_blk10
  rw [heq]; unfold pBlk10; norm_num

private lemma cprod_blk11 :
    (10133335 / 10000000 : ℝ) ≤ consProd 276 25 ∧
      consProd 276 25 ≤ (10133336 / 10000000 : ℝ) := by
  have heq : consProd 276 25 =
      (pBlk11.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 276 pBlk11 nthP_blk11
  rw [heq]; unfold pBlk11; norm_num

private lemma cprod_blk12 :
    (10121045 / 10000000 : ℝ) ≤ consProd 301 25 ∧
      consProd 301 25 ≤ (10121046 / 10000000 : ℝ) := by
  have heq : consProd 301 25 =
      (pBlk12.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 301 pBlk12 nthP_blk12
  rw [heq]; unfold pBlk12; norm_num

private lemma cprod_blk13 :
    (10110252 / 10000000 : ℝ) ≤ consProd 326 25 ∧
      consProd 326 25 ≤ (10110253 / 10000000 : ℝ) := by
  have heq : consProd 326 25 =
      (pBlk13.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 326 pBlk13 nthP_blk13
  rw [heq]; unfold pBlk13; norm_num

private lemma cprod_blk14 :
    (10101947 / 10000000 : ℝ) ≤ consProd 351 25 ∧
      consProd 351 25 ≤ (10101948 / 10000000 : ℝ) := by
  have heq : consProd 351 25 =
      (pBlk14.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 351 pBlk14 nthP_blk14
  rw [heq]; unfold pBlk14; norm_num

private lemma cprod_blk15 :
    (10093885 / 10000000 : ℝ) ≤ consProd 376 25 ∧
      consProd 376 25 ≤ (10093886 / 10000000 : ℝ) := by
  have heq : consProd 376 25 =
      (pBlk15.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 376 pBlk15 nthP_blk15
  rw [heq]; unfold pBlk15; norm_num

private lemma cprod_blk16 :
    (10088007 / 10000000 : ℝ) ≤ consProd 401 25 ∧
      consProd 401 25 ≤ (10088008 / 10000000 : ℝ) := by
  have heq : consProd 401 25 =
      (pBlk16.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 401 pBlk16 nthP_blk16
  rw [heq]; unfold pBlk16; norm_num

private lemma cprod_blk17 :
    (10081723 / 10000000 : ℝ) ≤ consProd 426 25 ∧
      consProd 426 25 ≤ (10081724 / 10000000 : ℝ) := by
  have heq : consProd 426 25 =
      (pBlk17.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 426 pBlk17 nthP_blk17
  rw [heq]; unfold pBlk17; norm_num

private lemma cprod_blk18 :
    (10076300 / 10000000 : ℝ) ≤ consProd 451 25 ∧
      consProd 451 25 ≤ (10076301 / 10000000 : ℝ) := by
  have heq : consProd 451 25 =
      (pBlk18.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 451 pBlk18 nthP_blk18
  rw [heq]; unfold pBlk18; norm_num

private lemma cprod_blk19 :
    (10071856 / 10000000 : ℝ) ≤ consProd 476 25 ∧
      consProd 476 25 ≤ (10071857 / 10000000 : ℝ) := by
  have heq : consProd 476 25 =
      (pBlk19.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 476 pBlk19 nthP_blk19
  rw [heq]; unfold pBlk19; norm_num

private lemma cprod_blk20 :
    (10041280 / 10000000 : ℝ) ≤ consProd 501 15 ∧
      consProd 501 15 ≤ (10041281 / 10000000 : ℝ) := by
  have heq : consProd 501 15 =
      (pBlk20.map (fun p : ℕ => (1 : ℝ) + (p : ℝ)⁻¹)).prod :=
    list_prod_eq_consProd 501 pBlk20 nthP_blk20
  rw [heq]; unfold pBlk20; norm_num

private lemma cum26_0 : (1 : ℝ) ≤ consProd 26 0 ∧ consProd 26 0 ≤ (1 : ℝ) := by
  simp [consProd]

private lemma cum26_25 :
    (11712480 / 10000000 : ℝ) ≤ consProd 26 25 ∧
      consProd 26 25 ≤ (11712481 / 10000000 : ℝ) := by
  rw [show (25 : ℕ) = 0 + 25 by omega, consProd_add 26 0 25]
  obtain ⟨a1, a2⟩ := cum26_0
  obtain ⟨b1, b2⟩ := cprod_blk1
  have hp1 := (consProd_pos 26 0).le
  have hp2 := (consProd_pos 26 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_50 :
    (12716265 / 10000000 : ℝ) ≤ consProd 26 50 ∧
      consProd 26 50 ≤ (12716268 / 10000000 : ℝ) := by
  rw [show (50 : ℕ) = 25 + 25 by omega, consProd_add 26 25 25]
  obtain ⟨a1, a2⟩ := cum26_25
  obtain ⟨b1, b2⟩ := cprod_blk2
  have hp1 := (consProd_pos 26 25).le
  have hp2 := (consProd_pos 51 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_75 :
    (13427506 / 10000000 : ℝ) ≤ consProd 26 75 ∧
      consProd 26 75 ≤ (13427511 / 10000000 : ℝ) := by
  rw [show (75 : ℕ) = 50 + 25 by omega, consProd_add 26 50 25]
  obtain ⟨a1, a2⟩ := cum26_50
  obtain ⟨b1, b2⟩ := cprod_blk3
  have hp1 := (consProd_pos 26 50).le
  have hp2 := (consProd_pos 76 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_100 :
    (13977275 / 10000000 : ℝ) ≤ consProd 26 100 ∧
      consProd 26 100 ≤ (13977282 / 10000000 : ℝ) := by
  rw [show (100 : ℕ) = 75 + 25 by omega, consProd_add 26 75 25]
  obtain ⟨a1, a2⟩ := cum26_75
  obtain ⟨b1, b2⟩ := cprod_blk4
  have hp1 := (consProd_pos 26 75).le
  have hp2 := (consProd_pos 101 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_125 :
    (14426268 / 10000000 : ℝ) ≤ consProd 26 125 ∧
      consProd 26 125 ≤ (14426278 / 10000000 : ℝ) := by
  rw [show (125 : ℕ) = 100 + 25 by omega, consProd_add 26 100 25]
  obtain ⟨a1, a2⟩ := cum26_100
  obtain ⟨b1, b2⟩ := cprod_blk5
  have hp1 := (consProd_pos 26 100).le
  have hp2 := (consProd_pos 126 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_150 :
    (14804658 / 10000000 : ℝ) ≤ consProd 26 150 ∧
      consProd 26 150 ≤ (14804671 / 10000000 : ℝ) := by
  rw [show (150 : ℕ) = 125 + 25 by omega, consProd_add 26 125 25]
  obtain ⟨a1, a2⟩ := cum26_125
  obtain ⟨b1, b2⟩ := cprod_blk6
  have hp1 := (consProd_pos 26 125).le
  have hp2 := (consProd_pos 151 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_175 :
    (15133829 / 10000000 : ℝ) ≤ consProd 26 175 ∧
      consProd 26 175 ≤ (15133844 / 10000000 : ℝ) := by
  rw [show (175 : ℕ) = 150 + 25 by omega, consProd_add 26 150 25]
  obtain ⟨a1, a2⟩ := cum26_150
  obtain ⟨b1, b2⟩ := cprod_blk7
  have hp1 := (consProd_pos 26 150).le
  have hp2 := (consProd_pos 176 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_200 :
    (15422435 / 10000000 : ℝ) ≤ consProd 26 200 ∧
      consProd 26 200 ≤ (15422453 / 10000000 : ℝ) := by
  rw [show (200 : ℕ) = 175 + 25 by omega, consProd_add 26 175 25]
  obtain ⟨a1, a2⟩ := cum26_175
  obtain ⟨b1, b2⟩ := cprod_blk8
  have hp1 := (consProd_pos 26 175).le
  have hp2 := (consProd_pos 201 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_225 :
    (15680080 / 10000000 : ℝ) ≤ consProd 26 225 ∧
      consProd 26 225 ≤ (15680101 / 10000000 : ℝ) := by
  rw [show (225 : ℕ) = 200 + 25 by omega, consProd_add 26 200 25]
  obtain ⟨a1, a2⟩ := cum26_200
  obtain ⟨b1, b2⟩ := cprod_blk9
  have hp1 := (consProd_pos 26 200).le
  have hp2 := (consProd_pos 226 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_250 :
    (15914655 / 10000000 : ℝ) ≤ consProd 26 250 ∧
      consProd 26 250 ≤ (15914679 / 10000000 : ℝ) := by
  rw [show (250 : ℕ) = 225 + 25 by omega, consProd_add 26 225 25]
  obtain ⟨a1, a2⟩ := cum26_225
  obtain ⟨b1, b2⟩ := cprod_blk10
  have hp1 := (consProd_pos 26 225).le
  have hp2 := (consProd_pos 251 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_275 :
    (16126853 / 10000000 : ℝ) ≤ consProd 26 275 ∧
      consProd 26 275 ≤ (16126879 / 10000000 : ℝ) := by
  rw [show (275 : ℕ) = 250 + 25 by omega, consProd_add 26 250 25]
  obtain ⟨a1, a2⟩ := cum26_250
  obtain ⟨b1, b2⟩ := cprod_blk11
  have hp1 := (consProd_pos 26 250).le
  have hp2 := (consProd_pos 276 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_300 :
    (16322060 / 10000000 : ℝ) ≤ consProd 26 300 ∧
      consProd 26 300 ≤ (16322089 / 10000000 : ℝ) := by
  rw [show (300 : ℕ) = 275 + 25 by omega, consProd_add 26 275 25]
  obtain ⟨a1, a2⟩ := cum26_275
  obtain ⟨b1, b2⟩ := cprod_blk12
  have hp1 := (consProd_pos 26 275).le
  have hp2 := (consProd_pos 301 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_325 :
    (16502013 / 10000000 : ℝ) ≤ consProd 26 325 ∧
      consProd 26 325 ≤ (16502045 / 10000000 : ℝ) := by
  rw [show (325 : ℕ) = 300 + 25 by omega, consProd_add 26 300 25]
  obtain ⟨a1, a2⟩ := cum26_300
  obtain ⟨b1, b2⟩ := cprod_blk13
  have hp1 := (consProd_pos 26 300).le
  have hp2 := (consProd_pos 326 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_350 :
    (16670246 / 10000000 : ℝ) ≤ consProd 26 350 ∧
      consProd 26 350 ≤ (16670281 / 10000000 : ℝ) := by
  rw [show (350 : ℕ) = 325 + 25 by omega, consProd_add 26 325 25]
  obtain ⟨a1, a2⟩ := cum26_325
  obtain ⟨b1, b2⟩ := cprod_blk14
  have hp1 := (consProd_pos 26 325).le
  have hp2 := (consProd_pos 351 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_375 :
    (16826754 / 10000000 : ℝ) ≤ consProd 26 375 ∧
      consProd 26 375 ≤ (16826792 / 10000000 : ℝ) := by
  rw [show (375 : ℕ) = 350 + 25 by omega, consProd_add 26 350 25]
  obtain ⟨a1, a2⟩ := cum26_350
  obtain ⟨b1, b2⟩ := cprod_blk15
  have hp1 := (consProd_pos 26 350).le
  have hp2 := (consProd_pos 376 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_400 :
    (16974841 / 10000000 : ℝ) ≤ consProd 26 400 ∧
      consProd 26 400 ≤ (16974882 / 10000000 : ℝ) := by
  rw [show (400 : ℕ) = 375 + 25 by omega, consProd_add 26 375 25]
  obtain ⟨a1, a2⟩ := cum26_375
  obtain ⟨b1, b2⟩ := cprod_blk16
  have hp1 := (consProd_pos 26 375).le
  have hp2 := (consProd_pos 401 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_425 :
    (17113564 / 10000000 : ℝ) ≤ consProd 26 425 ∧
      consProd 26 425 ≤ (17113608 / 10000000 : ℝ) := by
  rw [show (425 : ℕ) = 400 + 25 by omega, consProd_add 26 400 25]
  obtain ⟨a1, a2⟩ := cum26_400
  obtain ⟨b1, b2⟩ := cprod_blk17
  have hp1 := (consProd_pos 26 400).le
  have hp2 := (consProd_pos 426 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_450 :
    (17244140 / 10000000 : ℝ) ≤ consProd 26 450 ∧
      consProd 26 450 ≤ (17244187 / 10000000 : ℝ) := by
  rw [show (450 : ℕ) = 425 + 25 by omega, consProd_add 26 425 25]
  obtain ⟨a1, a2⟩ := cum26_425
  obtain ⟨b1, b2⟩ := cprod_blk18
  have hp1 := (consProd_pos 26 425).le
  have hp2 := (consProd_pos 451 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_475 :
    (17368049 / 10000000 : ℝ) ≤ consProd 26 475 ∧
      consProd 26 475 ≤ (17368099 / 10000000 : ℝ) := by
  rw [show (475 : ℕ) = 450 + 25 by omega, consProd_add 26 450 25]
  obtain ⟨a1, a2⟩ := cum26_450
  obtain ⟨b1, b2⟩ := cprod_blk19
  have hp1 := (consProd_pos 26 450).le
  have hp2 := (consProd_pos 476 25).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma cum26_490 :
    (17439744 / 10000000 : ℝ) ≤ consProd 26 490 ∧
      consProd 26 490 ≤ (17439797 / 10000000 : ℝ) := by
  rw [show (490 : ℕ) = 475 + 15 by omega, consProd_add 26 475 15]
  obtain ⟨a1, a2⟩ := cum26_475
  obtain ⟨b1, b2⟩ := cprod_blk20
  have hp1 := (consProd_pos 26 475).le
  have hp2 := (consProd_pos 501 15).le
  exact ⟨le_trans (by norm_num) (mul_le_mul a1 b1 (by norm_num) hp1),
    le_trans (mul_le_mul a2 b2 hp2 (by norm_num)) (by norm_num)⟩

private lemma tail26_26 : (1 : ℝ) ≤ consProd 26 0 ∧ consProd 26 0 ≤ (1 : ℝ) := by
  simp [consProd]

private lemma tail26_25 :
    (10099009 / 10000000 : ℝ) ≤ consProd 25 1 ∧ consProd 25 1 ≤ (10099010 / 10000000 : ℝ) := by
  have hp : nthP 25 = 101 := by
    exact nthP_of_getD (a := 3) (i := 22) nthP_blk0
      (show 22 < 23 by omega) rfl
  have h1 : consProd 25 1 = (102 / 101 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (1 : ℕ) = 1 + 0 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_26
  exact ⟨by linarith, by linarith⟩

private lemma tail26_24 :
    (10203122 / 10000000 : ℝ) ≤ consProd 24 2 ∧ consProd 24 2 ≤ (10203124 / 10000000 : ℝ) := by
  have hp : nthP 24 = 97 := by
    exact nthP_of_getD (a := 3) (i := 21) nthP_blk0
      (show 21 < 23 by omega) rfl
  have h1 : consProd 24 1 = (98 / 97 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (2 : ℕ) = 1 + 1 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_25
  exact ⟨by linarith, by linarith⟩

private lemma tail26_23 :
    (10317763 / 10000000 : ℝ) ≤ consProd 23 3 ∧ consProd 23 3 ≤ (10317766 / 10000000 : ℝ) := by
  have hp : nthP 23 = 89 := by
    exact nthP_of_getD (a := 3) (i := 20) nthP_blk0
      (show 20 < 23 by omega) rfl
  have h1 : consProd 23 1 = (90 / 89 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (3 : ℕ) = 1 + 2 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_24
  exact ⟨by linarith, by linarith⟩

private lemma tail26_22 :
    (10442073 / 10000000 : ℝ) ≤ consProd 22 4 ∧ consProd 22 4 ≤ (10442077 / 10000000 : ℝ) := by
  have hp : nthP 22 = 83 := by
    exact nthP_of_getD (a := 3) (i := 19) nthP_blk0
      (show 19 < 23 by omega) rfl
  have h1 : consProd 22 1 = (84 / 83 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (4 : ℕ) = 1 + 3 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_23
  exact ⟨by linarith, by linarith⟩

private lemma tail26_21 :
    (10574251 / 10000000 : ℝ) ≤ consProd 21 5 ∧ consProd 21 5 ≤ (10574256 / 10000000 : ℝ) := by
  have hp : nthP 21 = 79 := by
    exact nthP_of_getD (a := 3) (i := 18) nthP_blk0
      (show 18 < 23 by omega) rfl
  have h1 : consProd 21 1 = (80 / 79 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (5 : ℕ) = 1 + 4 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_22
  exact ⟨by linarith, by linarith⟩

private lemma tail26_20 :
    (10719103 / 10000000 : ℝ) ≤ consProd 20 6 ∧ consProd 20 6 ≤ (10719109 / 10000000 : ℝ) := by
  have hp : nthP 20 = 73 := by
    exact nthP_of_getD (a := 3) (i := 17) nthP_blk0
      (show 17 < 23 by omega) rfl
  have h1 : consProd 20 1 = (74 / 73 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (6 : ℕ) = 1 + 5 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_21
  exact ⟨by linarith, by linarith⟩

private lemma tail26_19 :
    (10870076 / 10000000 : ℝ) ≤ consProd 19 7 ∧ consProd 19 7 ≤ (10870083 / 10000000 : ℝ) := by
  have hp : nthP 19 = 71 := by
    exact nthP_of_getD (a := 3) (i := 16) nthP_blk0
      (show 16 < 23 by omega) rfl
  have h1 : consProd 19 1 = (72 / 71 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (7 : ℕ) = 1 + 6 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_20
  exact ⟨by linarith, by linarith⟩

private lemma tail26_18 :
    (11032315 / 10000000 : ℝ) ≤ consProd 18 8 ∧ consProd 18 8 ≤ (11032324 / 10000000 : ℝ) := by
  have hp : nthP 18 = 67 := by
    exact nthP_of_getD (a := 3) (i := 15) nthP_blk0
      (show 15 < 23 by omega) rfl
  have h1 : consProd 18 1 = (68 / 67 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (8 : ℕ) = 1 + 7 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_19
  exact ⟨by linarith, by linarith⟩

private lemma tail26_17 :
    (11213172 / 10000000 : ℝ) ≤ consProd 17 9 ∧ consProd 17 9 ≤ (11213182 / 10000000 : ℝ) := by
  have hp : nthP 17 = 61 := by
    exact nthP_of_getD (a := 3) (i := 14) nthP_blk0
      (show 14 < 23 by omega) rfl
  have h1 : consProd 17 1 = (62 / 61 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (9 : ℕ) = 1 + 8 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_18
  exact ⟨by linarith, by linarith⟩

private lemma tail26_16 :
    (11403225 / 10000000 : ℝ) ≤ consProd 16 10 ∧ consProd 16 10 ≤ (11403236 / 10000000 : ℝ) := by
  have hp : nthP 16 = 59 := by
    exact nthP_of_getD (a := 3) (i := 13) nthP_blk0
      (show 13 < 23 by omega) rfl
  have h1 : consProd 16 1 = (60 / 59 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (10 : ℕ) = 1 + 9 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_17
  exact ⟨by linarith, by linarith⟩

private lemma tail26_15 :
    (11618380 / 10000000 : ℝ) ≤ consProd 15 11 ∧ consProd 15 11 ≤ (11618392 / 10000000 : ℝ) := by
  have hp : nthP 15 = 53 := by
    exact nthP_of_getD (a := 3) (i := 12) nthP_blk0
      (show 12 < 23 by omega) rfl
  have h1 : consProd 15 1 = (54 / 53 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (11 : ℕ) = 1 + 10 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_16
  exact ⟨by linarith, by linarith⟩

private lemma tail26_14 :
    (11865579 / 10000000 : ℝ) ≤ consProd 14 12 ∧ consProd 14 12 ≤ (11865592 / 10000000 : ℝ) := by
  have hp : nthP 14 = 47 := by
    exact nthP_of_getD (a := 3) (i := 11) nthP_blk0
      (show 11 < 23 by omega) rfl
  have h1 : consProd 14 1 = (48 / 47 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (12 : ℕ) = 1 + 11 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_15
  exact ⟨by linarith, by linarith⟩

private lemma tail26_13 :
    (12141522 / 10000000 : ℝ) ≤ consProd 13 13 ∧ consProd 13 13 ≤ (12141536 / 10000000 : ℝ) := by
  have hp : nthP 13 = 43 := by
    exact nthP_of_getD (a := 3) (i := 10) nthP_blk0
      (show 10 < 23 by omega) rfl
  have h1 : consProd 13 1 = (44 / 43 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (13 : ℕ) = 1 + 12 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_14
  exact ⟨by linarith, by linarith⟩

private lemma tail26_12 :
    (12437656 / 10000000 : ℝ) ≤ consProd 12 14 ∧ consProd 12 14 ≤ (12437672 / 10000000 : ℝ) := by
  have hp : nthP 12 = 41 := by
    exact nthP_of_getD (a := 3) (i := 9) nthP_blk0
      (show 9 < 23 by omega) rfl
  have h1 : consProd 12 1 = (42 / 41 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (14 : ℕ) = 1 + 13 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_13
  exact ⟨by linarith, by linarith⟩

private lemma tail26_11 :
    (12773808 / 10000000 : ℝ) ≤ consProd 11 15 ∧ consProd 11 15 ≤ (12773826 / 10000000 : ℝ) := by
  have hp : nthP 11 = 37 := by
    exact nthP_of_getD (a := 3) (i := 8) nthP_blk0
      (show 8 < 23 by omega) rfl
  have h1 : consProd 11 1 = (38 / 37 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (15 : ℕ) = 1 + 14 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_12
  exact ⟨by linarith, by linarith⟩

private lemma tail26_10 :
    (13185866 / 10000000 : ℝ) ≤ consProd 10 16 ∧ consProd 10 16 ≤ (13185885 / 10000000 : ℝ) := by
  have hp : nthP 10 = 31 := by
    exact nthP_of_getD (a := 3) (i := 7) nthP_blk0
      (show 7 < 23 by omega) rfl
  have h1 : consProd 10 1 = (32 / 31 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (16 : ℕ) = 1 + 15 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_11
  exact ⟨by linarith, by linarith⟩

private lemma tail26_9 :
    (13640551 / 10000000 : ℝ) ≤ consProd 9 17 ∧ consProd 9 17 ≤ (13640571 / 10000000 : ℝ) := by
  have hp : nthP 9 = 29 := by
    exact nthP_of_getD (a := 3) (i := 6) nthP_blk0
      (show 6 < 23 by omega) rfl
  have h1 : consProd 9 1 = (30 / 29 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (17 : ℕ) = 1 + 16 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_10
  exact ⟨by linarith, by linarith⟩

private lemma tail26_8 :
    (14233618 / 10000000 : ℝ) ≤ consProd 8 18 ∧ consProd 8 18 ≤ (14233640 / 10000000 : ℝ) := by
  have hp : nthP 8 = 23 := by
    exact nthP_of_getD (a := 3) (i := 5) nthP_blk0
      (show 5 < 23 by omega) rfl
  have h1 : consProd 8 1 = (24 / 23 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (18 : ℕ) = 1 + 17 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_9
  exact ⟨by linarith, by linarith⟩

private lemma tail26_7 :
    (14982755 / 10000000 : ℝ) ≤ consProd 7 19 ∧ consProd 7 19 ≤ (14982779 / 10000000 : ℝ) := by
  have hp : nthP 7 = 19 := by
    exact nthP_of_getD (a := 3) (i := 4) nthP_blk0
      (show 4 < 23 by omega) rfl
  have h1 : consProd 7 1 = (20 / 19 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (19 : ℕ) = 1 + 18 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_8
  exact ⟨by linarith, by linarith⟩

private lemma tail26_6 :
    (15864093 / 10000000 : ℝ) ≤ consProd 6 20 ∧ consProd 6 20 ≤ (15864119 / 10000000 : ℝ) := by
  have hp : nthP 6 = 17 := by
    exact nthP_of_getD (a := 3) (i := 3) nthP_blk0
      (show 3 < 23 by omega) rfl
  have h1 : consProd 6 1 = (18 / 17 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (20 : ℕ) = 1 + 19 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_7
  exact ⟨by linarith, by linarith⟩

private lemma tail26_5 :
    (17084407 / 10000000 : ℝ) ≤ consProd 5 21 ∧ consProd 5 21 ≤ (17084436 / 10000000 : ℝ) := by
  have hp : nthP 5 = 13 := by
    exact nthP_of_getD (a := 3) (i := 2) nthP_blk0
      (show 2 < 23 by omega) rfl
  have h1 : consProd 5 1 = (14 / 13 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (21 : ℕ) = 1 + 20 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_6
  exact ⟨by linarith, by linarith⟩

private lemma tail26_4 :
    (18637534 / 10000000 : ℝ) ≤ consProd 4 22 ∧ consProd 4 22 ≤ (18637567 / 10000000 : ℝ) := by
  have hp : nthP 4 = 11 := by
    exact nthP_of_getD (a := 3) (i := 1) nthP_blk0
      (show 1 < 23 by omega) rfl
  have h1 : consProd 4 1 = (12 / 11 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (22 : ℕ) = 1 + 21 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_5
  exact ⟨by linarith, by linarith⟩

private lemma tail26_3 :
    (21300038 / 10000000 : ℝ) ≤ consProd 3 23 ∧ consProd 3 23 ≤ (21300077 / 10000000 : ℝ) := by
  have hp : nthP 3 = 7 := by
    exact nthP_of_getD (a := 3) (i := 0) nthP_blk0
      (show 0 < 23 by omega) rfl
  have h1 : consProd 3 1 = (8 / 7 : ℝ) := by
    simp only [consProd, Finset.prod_range_one, Nat.add_zero, hp]; norm_num
  rw [show (23 : ℕ) = 1 + 22 by omega, consProd_add, h1]
  obtain ⟨a1, a2⟩ := tail26_4
  exact ⟨by linarith, by linarith⟩

private lemma cprod_n4 : consProd 3 17 ≤ 2 ∧ 2 < consProd 3 18 := by
  obtain ⟨a1, a2⟩ := tail26_3
  obtain ⟨b1, _⟩ := tail26_20
  obtain ⟨_, c2⟩ := tail26_21
  have h1 : consProd 3 23 = consProd 3 17 * consProd 20 6 := consProd_add 3 17 6
  have h2 : consProd 3 23 = consProd 3 18 * consProd 21 5 := consProd_add 3 18 5
  have p1 := (consProd_pos 3 17).le
  have p2 := (consProd_pos 3 18).le
  exact ⟨by nlinarith, by nlinarith⟩
private lemma cprod_n5 : consProd 4 30 ≤ 2 ∧ 2 < consProd 4 31 := by
  have q0 : nthP 26 = 103 := by
    exact nthP_of_getD (a := 26) (i := 0) nthP_blk1
      (show 0 < 25 by omega) rfl
  have q1 : nthP 27 = 107 := by
    exact nthP_of_getD (a := 26) (i := 1) nthP_blk1
      (show 1 < 25 by omega) rfl
  have q2 : nthP 28 = 109 := by
    exact nthP_of_getD (a := 26) (i := 2) nthP_blk1
      (show 2 < 25 by omega) rfl
  have q3 : nthP 29 = 113 := by
    exact nthP_of_getD (a := 26) (i := 3) nthP_blk1
      (show 3 < 25 by omega) rfl
  have q4 : nthP 30 = 127 := by
    exact nthP_of_getD (a := 26) (i := 4) nthP_blk1
      (show 4 < 25 by omega) rfl
  have q5 : nthP 31 = 131 := by
    exact nthP_of_getD (a := 26) (i := 5) nthP_blk1
      (show 5 < 25 by omega) rfl
  have q6 : nthP 32 = 137 := by
    exact nthP_of_getD (a := 26) (i := 6) nthP_blk1
      (show 6 < 25 by omega) rfl
  have q7 : nthP 33 = 139 := by
    exact nthP_of_getD (a := 26) (i := 7) nthP_blk1
      (show 7 < 25 by omega) rfl
  have q8 : nthP 34 = 149 := by
    exact nthP_of_getD (a := 26) (i := 8) nthP_blk1
      (show 8 < 25 by omega) rfl
  have hs1 : (10690778 / 10000000 : ℝ) ≤ consProd 26 8 ∧
      consProd 26 8 ≤ (10690779 / 10000000 : ℝ) := by
    simp only [consProd, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [q0, q1, q2, q3, q4, q5, q6, q7]
  have hs2 : (1603616700 / 1490000000 : ℝ) ≤ consProd 26 9 := by
    rw [show (9 : ℕ) = 8 + 1 by omega, consProd_add]
    have h1 : consProd 34 1 = (150 / 149 : ℝ) := by
      simp only [consProd, Finset.prod_range_one, Nat.add_zero, q8]; norm_num
    rw [h1]; linarith [hs1.1]
  obtain ⟨t1, t2⟩ := tail26_4
  obtain ⟨m1, m2⟩ := cum26_0
  have pm := (consProd_pos 26 0).le
  have ps := (consProd_pos 26 8).le
  have ps' := (consProd_pos 26 9).le
  have pt := (consProd_pos 4 22).le
  refine ⟨?_, ?_⟩
  · rw [show (30 : ℕ) = 22 + (0 + 8) by omega,
      consProd_add, consProd_add]
    have hms := mul_le_mul m2 hs1.2 ps (le_trans pm m2)
    exact le_trans (mul_le_mul t2 hms (mul_nonneg pm ps) (le_trans pt t2)) (by norm_num)
  · rw [show (31 : ℕ) = 22 + (0 + 9) by omega,
      consProd_add, consProd_add]
    have hms := mul_le_mul m1 hs2 (by norm_num) pm
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul t1 hms (by positivity) pt)
private lemma cprod_n6 : consProd 5 45 ≤ 2 ∧ 2 < consProd 5 46 := by
  have q24 : nthP 50 = 233 :=
    nthP_of_getD (a := 26) (i := 24) nthP_blk1 (show 24 < 25 by omega) rfl
  obtain ⟨t1, t2⟩ := tail26_5
  obtain ⟨m1, m2⟩ := cum26_25
  have pt := (consProd_pos 5 21).le
  refine ⟨?_, ?_⟩
  · have hsplit : consProd 5 46 = consProd 5 45 * (1 + (233 : ℝ)⁻¹) := by
      rw [show (46 : ℕ) = 45 + 1 by omega, consProd_add]
      simp [consProd, q24]
    have h46 : consProd 5 46 ≤ 2 * (1 + (233 : ℝ)⁻¹) := by
      rw [show (46 : ℕ) = 21 + 25 by omega, consProd_add]
      exact le_trans (mul_le_mul t2 m2 (consProd_pos _ _).le (le_trans pt t2)) (by norm_num)
    linarith
  · rw [show (46 : ℕ) = 21 + 25 by omega, consProd_add]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul t1 m1 (by norm_num) pt)

private lemma cprod_n7 : consProd 6 66 ≤ 2 ∧ 2 < consProd 6 67 := by
  have r0 : nthP 72 = 367 :=
    nthP_of_getD (a := 51) (i := 21) nthP_blk2 (show 21 < 25 by omega) rfl
  have r1 : nthP 73 = 373 :=
    nthP_of_getD (a := 51) (i := 22) nthP_blk2 (show 22 < 25 by omega) rfl
  have r2 : nthP 74 = 379 :=
    nthP_of_getD (a := 51) (i := 23) nthP_blk2 (show 23 < 25 by omega) rfl
  have r3 : nthP 75 = 383 :=
    nthP_of_getD (a := 51) (i := 24) nthP_blk2 (show 24 < 25 by omega) rfl
  have ht4 : consProd 72 4 = (20083261440 / 19870686887 : ℝ) := by
    simp only [consProd, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [r0, r1, r2, r3]
  have ht3 : consProd 73 3 = (54574080 / 54143561 : ℝ) := by
    simp only [consProd, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [r1, r2, r3]
  obtain ⟨t1, t2⟩ := tail26_6
  obtain ⟨m1, m2⟩ := cum26_50
  have pt := (consProd_pos 6 20).le
  have h70_ub : consProd 6 70 ≤ 2 * (20083261440 / 19870686887 : ℝ) := by
    rw [show (70 : ℕ) = 20 + 50 by omega, consProd_add]
    exact le_trans (mul_le_mul t2 m2 (consProd_pos _ _).le (le_trans pt t2)) (by norm_num)
  have h70_lb : 2 * (54574080 / 54143561 : ℝ) < consProd 6 70 := by
    rw [show (70 : ℕ) = 20 + 50 by omega, consProd_add]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul t1 m1 (by norm_num) pt)
  refine ⟨?_, ?_⟩
  · have : consProd 6 70 = consProd 6 66 * consProd 72 4 := consProd_add 6 66 4
    rw [this, ht4] at h70_ub; linarith
  · have : consProd 6 70 = consProd 6 67 * consProd 73 3 := consProd_add 6 67 3
    rw [this, ht3] at h70_lb; linarith

private lemma cprod_n8 : consProd 7 69 ≤ 2 ∧ 2 < consProd 7 94 := by
  obtain ⟨t1, t2⟩ := tail26_7
  refine ⟨?_, ?_⟩
  · rw [show (69 : ℕ) = 19 + 50 by omega, consProd_add]
    exact le_trans (mul_le_mul t2 (cum26_50).2
      (consProd_pos _ _).le (by norm_num)) (by norm_num)
  · rw [show (94 : ℕ) = 19 + 75 by omega, consProd_add]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul t1 (cum26_75).1 (by norm_num) (consProd_pos _ _).le)
private lemma cprod_n9 : consProd 8 118 ≤ 2 ∧ 2 < consProd 8 143 := by
  obtain ⟨t1, t2⟩ := tail26_8
  refine ⟨?_, ?_⟩
  · rw [show (118 : ℕ) = 18 + 100 by omega, consProd_add]
    exact le_trans (mul_le_mul t2 (cum26_100).2
      (consProd_pos _ _).le (by norm_num)) (by norm_num)
  · rw [show (143 : ℕ) = 18 + 125 by omega, consProd_add]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul t1 (cum26_125).1 (by norm_num) (consProd_pos _ _).le)
private lemma cprod_n10 : consProd 9 142 ≤ 2 ∧ 2 < consProd 9 167 := by
  obtain ⟨t1, t2⟩ := tail26_9
  refine ⟨?_, ?_⟩
  · rw [show (142 : ℕ) = 17 + 125 by omega, consProd_add]
    exact le_trans (mul_le_mul t2 (cum26_125).2
      (consProd_pos _ _).le (by norm_num)) (by norm_num)
  · rw [show (167 : ℕ) = 17 + 150 by omega, consProd_add]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul t1 (cum26_150).1 (by norm_num) (consProd_pos _ _).le)
private lemma cprod_n11 : consProd 10 191 ≤ 2 ∧ 2 < consProd 10 216 := by
  obtain ⟨t1, t2⟩ := tail26_10
  refine ⟨?_, ?_⟩
  · rw [show (191 : ℕ) = 16 + 175 by omega, consProd_add]
    exact le_trans (mul_le_mul t2 (cum26_175).2
      (consProd_pos _ _).le (by norm_num)) (by norm_num)
  · rw [show (216 : ℕ) = 16 + 200 by omega, consProd_add]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul t1 (cum26_200).1 (by norm_num) (consProd_pos _ _).le)
private lemma cprod_n12 : consProd 11 215 ≤ 2 ∧ 2 < consProd 11 240 := by
  obtain ⟨t1, t2⟩ := tail26_11
  refine ⟨?_, ?_⟩
  · rw [show (215 : ℕ) = 15 + 200 by omega, consProd_add]
    exact le_trans (mul_le_mul t2 (cum26_200).2
      (consProd_pos _ _).le (by norm_num)) (by norm_num)
  · rw [show (240 : ℕ) = 15 + 225 by omega, consProd_add]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul t1 (cum26_225).1 (by norm_num) (consProd_pos _ _).le)
private lemma cprod_n13 : consProd 12 264 ≤ 2 ∧ 2 < consProd 12 289 := by
  obtain ⟨t1, t2⟩ := tail26_12
  refine ⟨?_, ?_⟩
  · rw [show (264 : ℕ) = 14 + 250 by omega, consProd_add]
    exact le_trans (mul_le_mul t2 (cum26_250).2
      (consProd_pos _ _).le (by norm_num)) (by norm_num)
  · rw [show (289 : ℕ) = 14 + 275 by omega, consProd_add]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul t1 (cum26_275).1 (by norm_num) (consProd_pos _ _).le)
private lemma cprod_n14 : consProd 13 313 ≤ 2 ∧ 2 < consProd 13 338 := by
  obtain ⟨t1, t2⟩ := tail26_13
  refine ⟨?_, ?_⟩
  · rw [show (313 : ℕ) = 13 + 300 by omega, consProd_add]
    exact le_trans (mul_le_mul t2 (cum26_300).2
      (consProd_pos _ _).le (by norm_num)) (by norm_num)
  · rw [show (338 : ℕ) = 13 + 325 by omega, consProd_add]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul t1 (cum26_325).1 (by norm_num) (consProd_pos _ _).le)
private lemma cprod_n15 : consProd 14 387 ≤ 2 ∧ 2 < consProd 14 412 := by
  obtain ⟨t1, t2⟩ := tail26_14
  refine ⟨?_, ?_⟩
  · rw [show (387 : ℕ) = 12 + 375 by omega, consProd_add]
    exact le_trans (mul_le_mul t2 (cum26_375).2
      (consProd_pos _ _).le (by norm_num)) (by norm_num)
  · rw [show (412 : ℕ) = 12 + 400 by omega, consProd_add]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul t1 (cum26_400).1 (by norm_num) (consProd_pos _ _).le)
private lemma cprod_n16 : consProd 15 436 ≤ 2 ∧ 2 < consProd 15 461 := by
  obtain ⟨t1, t2⟩ := tail26_15
  refine ⟨?_, ?_⟩
  · rw [show (436 : ℕ) = 11 + 425 by omega, consProd_add]
    exact le_trans (mul_le_mul t2 (cum26_425).2
      (consProd_pos _ _).le (by norm_num)) (by norm_num)
  · rw [show (461 : ℕ) = 11 + 450 by omega, consProd_add]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul t1 (cum26_450).1 (by norm_num) (consProd_pos _ _).le)
private lemma cprod_n17 : consProd 16 500 ≤ 2 := by
  rw [show (500 : ℕ) = 10 + 490 by omega, consProd_add]
  exact le_trans (mul_le_mul tail26_16.2 cum26_490.2
    (consProd_pos _ _).le (by norm_num)) (by norm_num)

/-! ### Section 6: Final assembly for `n = 2`, `n = 3`, `4 ≤ n ≤ 16`, and `17 ≤ n` -/

private lemma nthP_eq_3 : nthP 3 = 7 :=
  (show nthP 3 = 7 from nthP_of_getD (a := 3) (i := 0) nthP_blk0
    (show 0 < 23 by omega) rfl)
private lemma nthP_eq_4 : nthP 4 = 11 :=
  (show nthP 4 = 11 from nthP_of_getD (a := 3) (i := 1) nthP_blk0
    (show 1 < 23 by omega) rfl)
private lemma nthP_eq_5 : nthP 5 = 13 :=
  (show nthP 5 = 13 from nthP_of_getD (a := 3) (i := 2) nthP_blk0
    (show 2 < 23 by omega) rfl)
private lemma nthP_eq_6 : nthP 6 = 17 :=
  (show nthP 6 = 17 from nthP_of_getD (a := 3) (i := 3) nthP_blk0
    (show 3 < 23 by omega) rfl)
private lemma nthP_eq_7 : nthP 7 = 19 :=
  (show nthP 7 = 19 from nthP_of_getD (a := 3) (i := 4) nthP_blk0
    (show 4 < 23 by omega) rfl)
private lemma nthP_eq_8 : nthP 8 = 23 :=
  (show nthP 8 = 23 from nthP_of_getD (a := 3) (i := 5) nthP_blk0
    (show 5 < 23 by omega) rfl)
private lemma nthP_eq_9 : nthP 9 = 29 :=
  (show nthP 9 = 29 from nthP_of_getD (a := 3) (i := 6) nthP_blk0
    (show 6 < 23 by omega) rfl)
private lemma nthP_eq_10 : nthP 10 = 31 :=
  (show nthP 10 = 31 from nthP_of_getD (a := 3) (i := 7) nthP_blk0
    (show 7 < 23 by omega) rfl)
private lemma nthP_eq_16 : nthP 16 = 59 :=
  (show nthP 16 = 59 from nthP_of_getD (a := 3) (i := 13) nthP_blk0
    (show 13 < 23 by omega) rfl)
private lemma nthP_eq_500 : nthP 500 = 3581 :=
  (show nthP 500 = 3581 from nthP_of_getD (a := 476) (i := 24) nthP_blk19
    (show 24 < 25 by omega) rfl)

private lemma a_of_bracket {n rLo rHi sHi aVal qHi pNext mHi : ℕ} (hn : 2 ≤ n)
    (hlo : consProd (n - 1) (rLo - 1) ≤ 2) (hhi : 2 < consProd (n - 1) rHi)
    (ha : nthP (n - 1) = aVal) (hq : nthP (rHi - 1) = qHi)
    (hs : nthP (sHi + 1) = pNext) (hm : nthP (n - 1 + (rHi - 2)) = mHi)
    (hqs : qHi ≤ 2 * pNext) (hr : sHi + 2 ≤ rLo)
    (hineq : mHi ≤ (rLo - 2 - sHi) * (2 * aVal - 3)) :
    gprod_lt_two n := by
  have hR_lo : rLo ≤ A396829 n := by
    have := lt_A396829_of_le hn hlo; omega
  have hR_hi : A396829 n ≤ rHi := A396829_le_of_gt hhi
  refine prod_div_lt_two_of_gap_bound hn fun s h2s => ?_
  have hQ_le : nthP (A396829 n - 1) ≤ qHi := hq ▸ nthP_strictMono.monotone (by omega)
  have hs_le : s ≤ sHi := by
    by_contra hgt
    have : pNext ≤ nthP s := hs ▸ nthP_strictMono.monotone (by omega)
    omega
  have hnum : rLo - 2 - sHi ≤ A396829 n - 2 - s := by omega
  have hden : nthP (n - 1 + (A396829 n - 2)) ≤ mHi := hm ▸ nthP_strictMono.monotone (by omega)
  have ha3 : 3 ≤ aVal := ha ▸ nthP_three_le (by omega)
  have hm_pos : (0 : ℝ) < (mHi : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (nthP_pos _) hden)
  have hden_pos : (0 : ℝ) < (nthP (n - 1 + (A396829 n - 2)) : ℝ) := Nat.cast_pos.mpr (nthP_pos _)
  have ha_pos : (0 : ℝ) < 2 * (aVal : ℝ) - 3 := by
    have : (3 : ℝ) ≤ (aVal : ℝ) := by exact_mod_cast ha3
    linarith
  rw [ha]
  calc 1 / (2 * (aVal : ℝ) - 3)
      ≤ ((rLo - 2 - sHi : ℕ) : ℝ) / (mHi : ℝ) := by
        rw [div_le_div_iff₀ ha_pos hm_pos, one_mul]
        have hcast : (mHi : ℝ) ≤ ((rLo - 2 - sHi : ℕ) : ℝ) * ((2 * aVal - 3 : ℕ) : ℝ) := by
          exact_mod_cast hineq
        rw [Nat.cast_sub (show 3 ≤ 2 * aVal by omega)] at hcast
        push_cast at hcast
        exact hcast
    _ ≤ ((A396829 n - 2 - s : ℕ) : ℝ) / (nthP (n - 1 + (A396829 n - 2)) : ℝ) :=
        div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hnum) hden_pos (Nat.cast_le.mpr hden)

private lemma a_eq_case_4 : gprod_lt_two 4 :=
  a_of_bracket (rLo := 18) (rHi := 18) (sHi := 9)
    (by omega) cprod_n4.1 cprod_n4.2
      (show nthP 3 = 7 from nthP_of_getD (a := 3) (i := 0) nthP_blk0
    (show 0 < 23 by omega) rfl)
      (show nthP 17 = 61 from nthP_of_getD (a := 3) (i := 14) nthP_blk0
    (show 14 < 23 by omega) rfl)
      (show nthP 10 = 31 from nthP_of_getD (a := 3) (i := 7) nthP_blk0
    (show 7 < 23 by omega) rfl)
      (show nthP 19 = 71 from nthP_of_getD (a := 3) (i := 16) nthP_blk0
    (show 16 < 23 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_5 : gprod_lt_two 5 :=
  a_of_bracket (rLo := 31) (rHi := 31) (sHi := 17)
    (by omega) cprod_n5.1 cprod_n5.2
      (show nthP 4 = 11 from nthP_of_getD (a := 3) (i := 1) nthP_blk0
    (show 1 < 23 by omega) rfl)
      (show nthP 30 = 127 from nthP_of_getD (a := 26) (i := 4) nthP_blk1
    (show 4 < 25 by omega) rfl)
      (show nthP 18 = 67 from nthP_of_getD (a := 3) (i := 15) nthP_blk0
    (show 15 < 23 by omega) rfl)
      (show nthP 33 = 139 from nthP_of_getD (a := 26) (i := 7) nthP_blk1
    (show 7 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_6 : gprod_lt_two 6 :=
  a_of_bracket (rLo := 46) (rHi := 46) (sHi := 24)
    (by omega) cprod_n6.1 cprod_n6.2
      (show nthP 5 = 13 from nthP_of_getD (a := 3) (i := 2) nthP_blk0
    (show 2 < 23 by omega) rfl)
      (show nthP 45 = 199 from nthP_of_getD (a := 26) (i := 19) nthP_blk1
    (show 19 < 25 by omega) rfl)
      (show nthP 25 = 101 from nthP_of_getD (a := 3) (i := 22) nthP_blk0
    (show 22 < 23 by omega) rfl)
      (show nthP 49 = 229 from nthP_of_getD (a := 26) (i := 23) nthP_blk1
    (show 23 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_7 : gprod_lt_two 7 :=
  a_of_bracket (rLo := 67) (rHi := 67) (sHi := 37)
    (by omega) cprod_n7.1 cprod_n7.2
      (show nthP 6 = 17 from nthP_of_getD (a := 3) (i := 3) nthP_blk0
    (show 3 < 23 by omega) rfl)
      (show nthP 66 = 331 from nthP_of_getD (a := 51) (i := 15) nthP_blk2
    (show 15 < 25 by omega) rfl)
      (show nthP 38 = 167 from nthP_of_getD (a := 26) (i := 12) nthP_blk1
    (show 12 < 25 by omega) rfl)
      (show nthP 71 = 359 from nthP_of_getD (a := 51) (i := 20) nthP_blk2
    (show 20 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_8 : gprod_lt_two 8 :=
  a_of_bracket (rLo := 70) (rHi := 94) (sHi := 52)
    (by omega) cprod_n8.1 cprod_n8.2
      (show nthP 7 = 19 from nthP_of_getD (a := 3) (i := 4) nthP_blk0
    (show 4 < 23 by omega) rfl)
      (show nthP 93 = 491 from nthP_of_getD (a := 76) (i := 17) nthP_blk3
    (show 17 < 25 by omega) rfl)
      (show nthP 53 = 251 from nthP_of_getD (a := 51) (i := 2) nthP_blk2
    (show 2 < 25 by omega) rfl)
      (show nthP 99 = 541 from nthP_of_getD (a := 76) (i := 23) nthP_blk3
    (show 23 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_9 : gprod_lt_two 9 :=
  a_of_bracket (rLo := 119) (rHi := 143) (sHi := 79)
    (by omega) cprod_n9.1 cprod_n9.2
      (show nthP 8 = 23 from nthP_of_getD (a := 3) (i := 5) nthP_blk0
    (show 5 < 23 by omega) rfl)
      (show nthP 142 = 823 from nthP_of_getD (a := 126) (i := 16) nthP_blk5
    (show 16 < 25 by omega) rfl)
      (show nthP 80 = 419 from nthP_of_getD (a := 76) (i := 4) nthP_blk3
    (show 4 < 25 by omega) rfl)
      (show nthP 149 = 863 from nthP_of_getD (a := 126) (i := 23) nthP_blk5
    (show 23 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_10 : gprod_lt_two 10 :=
  a_of_bracket (rLo := 143) (rHi := 167) (sHi := 93)
    (by omega) cprod_n10.1 cprod_n10.2
      (show nthP 9 = 29 from nthP_of_getD (a := 3) (i := 6) nthP_blk0
    (show 6 < 23 by omega) rfl)
      (show nthP 166 = 991 from nthP_of_getD (a := 151) (i := 15) nthP_blk6
    (show 15 < 25 by omega) rfl)
      (show nthP 94 = 499 from nthP_of_getD (a := 76) (i := 18) nthP_blk3
    (show 18 < 25 by omega) rfl)
      (show nthP 174 = 1039 from nthP_of_getD (a := 151) (i := 23) nthP_blk6
    (show 23 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_11 : gprod_lt_two 11 :=
  a_of_bracket (rLo := 192) (rHi := 216) (sHi := 119)
    (by omega) cprod_n11.1 cprod_n11.2
      (show nthP 10 = 31 from nthP_of_getD (a := 3) (i := 7) nthP_blk0
    (show 7 < 23 by omega) rfl)
      (show nthP 215 = 1321 from nthP_of_getD (a := 201) (i := 14) nthP_blk8
    (show 14 < 25 by omega) rfl)
      (show nthP 120 = 661 from nthP_of_getD (a := 101) (i := 19) nthP_blk4
    (show 19 < 25 by omega) rfl)
      (show nthP 224 = 1427 from nthP_of_getD (a := 201) (i := 23) nthP_blk8
    (show 23 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_12 : gprod_lt_two 12 :=
  a_of_bracket (rLo := 216) (rHi := 240) (sHi := 132)
    (by omega) cprod_n12.1 cprod_n12.2
      (show nthP 11 = 37 from nthP_of_getD (a := 3) (i := 8) nthP_blk0
    (show 8 < 23 by omega) rfl)
      (show nthP 239 = 1511 from nthP_of_getD (a := 226) (i := 13) nthP_blk9
    (show 13 < 25 by omega) rfl)
      (show nthP 133 = 757 from nthP_of_getD (a := 126) (i := 7) nthP_blk5
    (show 7 < 25 by omega) rfl)
      (show nthP 249 = 1583 from nthP_of_getD (a := 226) (i := 23) nthP_blk9
    (show 23 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_13 : gprod_lt_two 13 :=
  a_of_bracket (rLo := 265) (rHi := 289) (sHi := 158)
    (by omega) cprod_n13.1 cprod_n13.2
      (show nthP 12 = 41 from nthP_of_getD (a := 3) (i := 9) nthP_blk0
    (show 9 < 23 by omega) rfl)
      (show nthP 288 = 1879 from nthP_of_getD (a := 276) (i := 12) nthP_blk11
    (show 12 < 25 by omega) rfl)
      (show nthP 159 = 941 from nthP_of_getD (a := 151) (i := 8) nthP_blk6
    (show 8 < 25 by omega) rfl)
      (show nthP 299 = 1987 from nthP_of_getD (a := 276) (i := 23) nthP_blk11
    (show 23 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_14 : gprod_lt_two 14 :=
  a_of_bracket (rLo := 314) (rHi := 338) (sHi := 188)
    (by omega) cprod_n14.1 cprod_n14.2
      (show nthP 13 = 43 from nthP_of_getD (a := 3) (i := 10) nthP_blk0
    (show 10 < 23 by omega) rfl)
      (show nthP 337 = 2273 from nthP_of_getD (a := 326) (i := 11) nthP_blk13
    (show 11 < 25 by omega) rfl)
      (show nthP 189 = 1151 from nthP_of_getD (a := 176) (i := 13) nthP_blk7
    (show 13 < 25 by omega) rfl)
      (show nthP 349 = 2357 from nthP_of_getD (a := 326) (i := 23) nthP_blk13
    (show 23 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_15 : gprod_lt_two 15 :=
  a_of_bracket (rLo := 388) (rHi := 412) (sHi := 222)
    (by omega) cprod_n15.1 cprod_n15.2
      (show nthP 14 = 47 from nthP_of_getD (a := 3) (i := 11) nthP_blk0
    (show 11 < 23 by omega) rfl)
      (show nthP 411 = 2837 from nthP_of_getD (a := 401) (i := 10) nthP_blk16
    (show 10 < 25 by omega) rfl)
      (show nthP 223 = 1423 from nthP_of_getD (a := 201) (i := 22) nthP_blk8
    (show 22 < 25 by omega) rfl)
      (show nthP 424 = 2953 from nthP_of_getD (a := 401) (i := 23) nthP_blk16
    (show 23 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_eq_case_16 : gprod_lt_two 16 :=
  a_of_bracket (rLo := 437) (rHi := 461) (sHi := 257)
    (by omega) cprod_n16.1 cprod_n16.2
      (show nthP 15 = 53 from nthP_of_getD (a := 3) (i := 12) nthP_blk0
    (show 12 < 23 by omega) rfl)
      (show nthP 460 = 3259 from nthP_of_getD (a := 451) (i := 9) nthP_blk18
    (show 9 < 25 by omega) rfl)
      (show nthP 258 = 1637 from nthP_of_getD (a := 251) (i := 7) nthP_blk10
    (show 7 < 25 by omega) rfl)
      (show nthP 474 = 3371 from nthP_of_getD (a := 451) (i := 23) nthP_blk18
    (show 23 < 25 by omega) rfl)
      (by omega) (by omega) (by omega)

private lemma a_four_to_sixteen {n : ℕ} (hn4 : 4 ≤ n) (hn16 : n ≤ 16) :
    gprod_lt_two n := by
  interval_cases n
  · exact a_eq_case_4
  · exact a_eq_case_5
  · exact a_eq_case_6
  · exact a_eq_case_7
  · exact a_eq_case_8
  · exact a_eq_case_9
  · exact a_eq_case_10
  · exact a_eq_case_11
  · exact a_eq_case_12
  · exact a_eq_case_13
  · exact a_eq_case_14
  · exact a_eq_case_15
  · exact a_eq_case_16
private lemma abund_small_two_factors (k i₁ e₁ i₂ e₂ : ℕ) (hi : i₁ < i₂)
    (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) :
    abund (shift^[k] (infl (nthP i₁ ^ e₁ * nthP i₂ ^ e₂))) =
      (∏ j ∈ range (i₁ + 1), abund (nthP (k + j) ^ (e₁ + e₂))) *
        (∏ j ∈ Finset.Ico (i₁ + 1) (i₂ + 1), abund (nthP (k + j) ^ e₂)) := by
  set p₁ := nthP i₁
  set p₂ := nthP i₂
  set m := p₁ ^ e₁ * p₂ ^ e₂
  have hp₁ : p₁.Prime := nthP_prime i₁
  have hp₂ : p₂.Prime := nthP_prime i₂
  have hlt : p₁ < p₂ := nthP_strictMono hi
  have hpf : m.primeFactors = {p₁, p₂} := by
    dsimp [m]
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero),
      Nat.primeFactors_pow _ (by omega), Nat.primeFactors_pow _ (by omega),
      hp₁.primeFactors, hp₂.primeFactors, Finset.singleton_union]
  have hf1 : m.factorization p₁ = e₁ := by
    dsimp [m]
    rw [Nat.factorization_mul (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      hp₁.factorization, hp₂.factorization]
    simp [hlt.ne']
  have hf2 : m.factorization p₂ = e₂ := by
    dsimp [m]
    rw [Nat.factorization_mul (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      hp₁.factorization, hp₂.factorization]
    simp [hlt.ne]
  have hN : ∀ p ∈ m.primeFactors, p < nthP (i₂ + 1) := by
    intro p hp
    rw [hpf, mem_insert, mem_singleton] at hp
    have h2 : p₂ < nthP (i₂ + 1) := nthP_strictMono (Nat.lt_succ_self i₂)
    rcases hp with rfl | rfl <;> omega
  rw [abund_shift_iter_infl hN k,
    ← Finset.prod_range_mul_prod_Ico _ (show i₁ + 1 ≤ i₂ + 1 by omega)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hle1 : nthP j ≤ p₁ := nthP_strictMono.monotone (by omega)
    have hle2 : nthP j ≤ p₂ := by omega
    have hte : tailExp m j = e₁ + e₂ := by
      unfold tailExp
      have : m.primeFactors.filter (fun p => nthP j ≤ p) = {p₁, p₂} := by
        rw [hpf]; ext x; simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨fun h => h.1, by rintro (rfl | rfl) <;> simp [hle1, hle2]⟩
      rw [this, Finset.sum_pair hlt.ne, hf1, hf2]
    rw [hte]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hgt1 : ¬ nthP j ≤ p₁ := by
      have : p₁ < nthP j := nthP_strictMono (by omega); omega
    have hle2 : nthP j ≤ p₂ := nthP_strictMono.monotone (by omega)
    have hte : tailExp m j = e₂ := by
      unfold tailExp
      have : m.primeFactors.filter (fun p => nthP j ≤ p) = {p₂} := by
        rw [hpf]; ext x; simp only [mem_filter, mem_insert, mem_singleton]
        refine ⟨?_, by rintro rfl; exact ⟨Or.inr rfl, hle2⟩⟩
        rintro ⟨rfl | rfl, hx⟩
        · exact absurd hx hgt1
        · rfl
      rw [this, Finset.sum_singleton, hf2]
    rw [hte]

private lemma a_two : a 2 = nthP (A396829 2 - 1) := by
  have hR : A396829 2 = 5 := by
    rw [A396829_eq_iff (by omega) (by omega)]
    simp only [consProd, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [nthP_one, nthP_two, nthP_eq_3, nthP_eq_4, nthP_eq_5]
  refine a_eq_nthP_of_below (by omega) fun m hm1 hmlt => ?_
  rw [hR, show 5 - 1 = 4 by omega, nthP_eq_4] at hmlt
  change abund (shift^[1] (infl m)) < 2
  interval_cases m
  · rw [abund_shift_iter_infl (N := 0) (by simp) 1]; norm_num
  · rw [← nthP_zero, shift_iter_infl_nthP, abund_prod_cons]
    simp [consProd, nthP_one]; norm_num
  · rw [← nthP_one, shift_iter_infl_nthP, abund_prod_cons]
    simp only [consProd, Finset.prod_range_succ, Finset.prod_range_zero];
      norm_num [nthP_one, nthP_two]
  · have hN : ∀ p ∈ (4 : ℕ).primeFactors, p < nthP 1 := fun p hp => by
      have hp1 := Nat.prime_of_mem_primeFactors hp
      have hp2 := Nat.dvd_of_mem_primeFactors hp
      have hp3 := Nat.le_of_dvd (by omega) hp2
      rw [nthP_one]; interval_cases p <;> first | omega | norm_num at hp1
    rw [abund_shift_iter_infl hN 1, Finset.prod_range_one]
    exact lt_of_lt_of_le (abund_prime_pow_lt_div (nthP_prime 1) _) (by rw [nthP_one]; norm_num)
  · rw [← nthP_two, shift_iter_infl_nthP, abund_prod_cons]
    simp only [consProd, Finset.prod_range_succ, Finset.prod_range_zero];
      norm_num [nthP_one, nthP_two, nthP_eq_3]
  · have h6 : (6 : ℕ) = nthP 0 ^ 1 * nthP 1 ^ 1 := by simp [nthP_zero, nthP_one]
    rw [h6, abund_small_two_factors 1 0 1 1 1 (by omega) le_rfl le_rfl]
    rw [Finset.prod_range_one, Nat.Ico_succ_singleton, Finset.prod_singleton]
    simp only [abund_prime_pow (nthP_prime _), Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [nthP_one, nthP_two]
  · rw [← nthP_eq_3, shift_iter_infl_nthP, abund_prod_cons]
    simp only [consProd, Finset.prod_range_succ, Finset.prod_range_zero];
      norm_num [nthP_one, nthP_two, nthP_eq_3, nthP_eq_4]
  · have hN : ∀ p ∈ (8 : ℕ).primeFactors, p < nthP 1 := fun p hp => by
      have hp1 := Nat.prime_of_mem_primeFactors hp
      have hp2 := Nat.dvd_of_mem_primeFactors hp
      have hp3 := Nat.le_of_dvd (by omega) hp2
      rw [nthP_one]; interval_cases p <;> first | omega | norm_num at hp1
    rw [abund_shift_iter_infl hN 1, Finset.prod_range_one]
    exact lt_of_lt_of_le (abund_prime_pow_lt_div (nthP_prime 1) _) (by rw [nthP_one]; norm_num)
  · have hN : ∀ p ∈ (9 : ℕ).primeFactors, p < nthP 2 := fun p hp => by
      have hp1 := Nat.prime_of_mem_primeFactors hp
      have hp2 := Nat.dvd_of_mem_primeFactors hp
      have hp3 := Nat.le_of_dvd (by omega) hp2
      rw [nthP_two]; interval_cases p <;> first | omega | norm_num at hp1
    rw [abund_shift_iter_infl hN 1, Finset.prod_range_succ, Finset.prod_range_one]
    have b0 := abund_prime_pow_lt_div (nthP_prime 1) (tailExp 9 0)
    have b1 := abund_prime_pow_lt_div (nthP_prime 2) (tailExp 9 1)
    have p0 := (abund_prime_pow_pos (nthP_prime 1) (tailExp 9 0)).le
    have p1 := (abund_prime_pow_pos (nthP_prime 2) (tailExp 9 1)).le
    have b1' : abund (nthP (1 + 1) ^ tailExp 9 1) < 5 / 4 := by
      simpa [nthP_two] using (lt_of_lt_of_le b1 (by rw [nthP_two]; norm_num))
    have b0' : abund (nthP (1 + 0) ^ tailExp 9 0) < 3 / 2 := by
      simpa [nthP_one] using (lt_of_lt_of_le b0 (by rw [nthP_one]; norm_num))
    nlinarith
  · have h10 : (10 : ℕ) = nthP 0 ^ 1 * nthP 2 ^ 1 := by simp [nthP_zero, nthP_two]
    rw [h10, abund_small_two_factors 1 0 1 2 1 (by omega) le_rfl le_rfl]
    have hico : Finset.Ico 1 3 = {1, 2} := by ext x; simp; omega
    rw [Finset.prod_range_one, hico, Finset.prod_pair (by omega)]
    simp only [abund_prime_pow (nthP_prime _), Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [nthP_one, nthP_two, nthP_eq_3]

private lemma a_three : a 3 = nthP (A396829 3 - 1) := by
  have hR : A396829 3 = 9 := by
    rw [A396829_eq_iff (by omega) (by omega)]
    simp only [consProd, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [nthP_two, nthP_eq_3, nthP_eq_4, nthP_eq_5, nthP_eq_6, nthP_eq_7,
      nthP_eq_8, nthP_eq_9, nthP_eq_10]
  refine a_eq_nthP_of_below (by omega) fun m hm1 hmlt => ?_
  rw [hR, show 9 - 1 = 8 by omega, nthP_eq_8] at hmlt
  change abund (shift^[2] (infl m)) < 2
  by_cases hm_one : m = 1
  · subst hm_one; rw [abund_shift_iter_infl (N := 0) (by simp) 2]; norm_num
  · by_cases hmp : m.Prime
    · set s := Nat.count Nat.Prime m
      have hsm : nthP s = m := nthP_count_prime hmp
      have hs7 : s ≤ 7 := by
        by_contra hgt
        have := nthP_strictMono.monotone (show 8 ≤ s by omega)
        rw [nthP_eq_8] at this; omega
      rw [← hsm, shift_iter_infl_nthP s 2, abund_prod_cons]
      refine lt_of_le_of_lt (consProd_mono_right 2 (show s + 1 ≤ 8 by omega)) ?_
      have := (A396829_spec (n := 3) (by omega)).2.2
      simpa [hR] using this
    · by_cases hm22 : m = 22
      · subst hm22
        have h22 : (22 : ℕ) = nthP 0 ^ 1 * nthP 4 ^ 1 := by simp [nthP_zero, nthP_eq_4]
        rw [h22, abund_small_two_factors 2 0 1 4 1 (by omega) le_rfl le_rfl]
        have hico : Finset.Ico 1 5 = ({1, 2, 3, 4} : Finset ℕ) := by ext x; simp; omega
        rw [Finset.prod_range_one, hico]
        rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_pair (by omega)]
        simp only [abund_prime_pow (nthP_prime _), Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num [nthP_two, nthP_eq_3, nthP_eq_4, nthP_eq_5, nthP_eq_6]
      · have hN4 : ∀ p ∈ m.primeFactors, p < nthP 4 := by
          intro p hp
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          rcases Nat.dvd_of_mem_primeFactors hp with ⟨q, hmq⟩
          have hq2 : 2 ≤ q := by
            rcases q with _ | _ | _
            · omega
            · simp only [zero_add, mul_one] at hmq; exact absurd (hmq ▸ hpp) hmp
            · omega
          rw [nthP_eq_4]
          by_contra hge
          have hq_le : q ≤ 2 := by nlinarith
          have hq_eq : q = 2 := by omega
          subst hq_eq; omega
        rw [abund_shift_iter_infl hN4 2]
        calc ∏ j ∈ range 4, abund (nthP (2 + j) ^ tailExp m j)
            ≤ ∏ j ∈ range 4, ((nthP (2 + j) : ℝ) / ((nthP (2 + j) : ℝ) - 1)) :=
              Finset.prod_le_prod (fun j _ => (abund_prime_pow_pos (nthP_prime _) _).le)
                fun j _ => (abund_prime_pow_lt_div (nthP_prime _) _).le
          _ < 2 := by
              simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
              norm_num [nthP_two, nthP_eq_3, nthP_eq_4, nthP_eq_5]

/-- Analytic case `n ≥ 17`: combines the elementary Chebyshev and zero-integral Mertens bounds. -/
private lemma a_ge_seventeen {n : ℕ} (hn : 17 ≤ n) : gprod_lt_two n := by
  set n0 := n - 1
  set R := A396829 n
  set a0 := nthP n0
  set Q := nthP (R - 1)
  have ha59 : 59 ≤ a0 := nthP_eq_16 ▸ nthP_strictMono.monotone (show 16 ≤ n0 by omega)
  have hR501 : 501 ≤ R := by
    have h17 : 501 ≤ A396829 17 := by
      have := lt_A396829_of_le (n := 17) (by omega) cprod_n17; omega
    exact le_trans h17 (A396829_mono (by omega) hn)
  have hQ3580 : 3580 ≤ Q := by
    have hle : nthP 500 ≤ Q := nthP_strictMono.monotone (show 500 ≤ R - 1 by omega)
    rw [nthP_eq_500] at hle; omega
  have hQ_le_pow4 : Q ≤ a0 ^ 4 := by
    have hM_le : nthP (n0 + (R - 2)) ≤ a0 ^ 4 := by
      by_contra hgt
      push Not at hgt
      have hsub : (Finset.Icc a0 (a0 ^ 4)).filter Nat.Prime ⊆
          (range (R - 1)).image (fun j => nthP (n0 + j)) := by
        intro p hp
        rw [mem_filter, Finset.mem_Icc] at hp
        set c := Nat.count Nat.Prime p
        have hc : nthP c = p := nthP_count_prime hp.2
        have hc_lo : n0 ≤ c := by
          by_contra hlt
          have := nthP_strictMono (show c < n0 by omega)
          change nthP c < a0 at this; omega
        have hc_hi : c ≤ n0 + (R - 2) := by
          by_contra hlt
          have := nthP_strictMono (show n0 + (R - 2) < c by omega)
          omega
        exact mem_image.mpr ⟨c - n0, mem_range.mpr (by omega),
          by rw [show n0 + (c - n0) = c by omega, hc]⟩
      have hlog_sum : ∑ p ∈ (Finset.Icc a0 (a0 ^ 4)).filter Nat.Prime,
          Real.log (1 + (p : ℝ)⁻¹) ≤ Real.log (consProd n0 (R - 1)) := by
        have h1 : ∑ p ∈ (Finset.Icc a0 (a0 ^ 4)).filter Nat.Prime, Real.log (1 + (p : ℝ)⁻¹) ≤
            ∑ p ∈ (range (R - 1)).image (fun j => nthP (n0 + j)), Real.log (1 + (p : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
            Real.log_nonneg (le_add_of_nonneg_right (by positivity))
        have h2 : ∑ p ∈ (range (R - 1)).image (fun j => nthP (n0 + j)),
            Real.log (1 + (p : ℝ)⁻¹) = Real.log (consProd n0 (R - 1)) := by
          rw [Finset.sum_image (fun j₁ _ j₂ _ h => by have := nthP_injective h; omega),
            consProd, Real.log_prod fun j _ => by positivity]
        linarith
      have hprev : consProd n0 (R - 1) < 2 := (A396829_spec (by omega)).2.2
      have hlog_lt : Real.log (consProd n0 (R - 1)) < Real.log 2 :=
        Real.log_lt_log (consProd_pos _ _) hprev
      have hmert := sum_primes_log_one_add_gt_log_two (show 53 ≤ a0 by omega)
      linarith
    exact le_trans (nthP_strictMono.monotone (show R - 1 ≤ n0 + (R - 2) by omega)) hM_le
  have hshift_le : nthP (n0 + (R - 2)) ≤ (9 * Q) / 5 := by
    have hlogQ_lb : ((R : ℝ) - 1) * (Real.log (2 * ((R : ℝ) - 1) + 1) - 1) ≤
        Real.log 4 * (Q : ℝ) := by
      have hth_ub := Chebyshev.theta_le_log4_mul_x (x := (Q : ℝ)) (Nat.cast_nonneg Q)
      have hsum_le : ∑ i ∈ Finset.Icc 1 (R - 1), Real.log (2 * (i : ℝ) + 1) ≤ θ (Q : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log Q]
        have h1 : ∑ i ∈ Finset.Icc 1 (R - 1), Real.log (2 * (i : ℝ) + 1) ≤
            ∑ i ∈ Finset.Icc 1 (R - 1), Real.log (nthP i : ℝ) :=
          Finset.sum_le_sum fun i hi => Real.log_le_log (by positivity)
            (by exact_mod_cast nthP_ge_two_mul_add_one (Finset.mem_Icc.mp hi).1)
        have h2 : ∑ i ∈ Finset.Icc 1 (R - 1), Real.log (nthP i : ℝ) =
            ∑ p ∈ (Finset.Icc 1 (R - 1)).image nthP, Real.log (p : ℝ) :=
          (Finset.sum_image (f :=
            fun p : ℕ => Real.log (p : ℝ)) fun a _ b _ h => nthP_injective h).symm
        have h3 : (Finset.Icc 1 (R - 1)).image nthP ⊆ Nat.primesLE Q := fun p hp => by
          rcases mem_image.mp hp with ⟨i, hi, rfl⟩
          exact Nat.mem_primesLE.mpr
            ⟨nthP_strictMono.monotone (Finset.mem_Icc.mp hi).2, nthP_prime i⟩
        have h4 : ∑ p ∈ (Finset.Icc 1 (R - 1)).image nthP, Real.log (p : ℝ) ≤
            ∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg h3 fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
        linarith
      have hsum_lo := sum_log_two_mul_add_one (R - 1)
      rw [Nat.cast_sub (show 1 ≤ R by omega), Nat.cast_one] at hsum_lo
      linarith
    have hQdiv := div_log_two_mul_ge_half_R (R := (R : ℝ)) (Q := (Q : ℝ))
      (by exact_mod_cast hR501) hlogQ_lb
    have hn0_le : (n0 : ℝ) ≤ (0.449 : ℝ) * ((0.50 : ℝ) * (R : ℝ)) := by
      by_cases hn0_sm : n0 ≤ 112
      · have h1 : (n0 : ℝ) ≤ 112 := by exact_mod_cast hn0_sm
        have h2 : (501 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR501
        linarith
      · have h2R : 3 * a0 - 1 ≤ 2 * R := two_mul_A396829_ge (by omega)
        have h2Rr : 3 * (a0 : ℝ) - 1 ≤ 2 * (R : ℝ) := by
          have : ((3 * a0 - 1 : ℕ) : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by exact_mod_cast h2R
          rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
        have ha_lb : (n0 : ℝ) * (Real.log (2 * (n0 : ℝ) + 1) - 1) ≤ Real.log 4 * (a0 : ℝ) := by
          have hth_ub := Chebyshev.theta_le_log4_mul_x (x := (a0 : ℝ)) (Nat.cast_nonneg a0)
          have h1 : ∑ i ∈ Finset.Icc 1 n0, Real.log (2 * (i : ℝ) + 1) ≤
              ∑ p ∈ (Finset.Icc 1 n0).image nthP, Real.log (p : ℝ) := by
            rw [Finset.sum_image fun a _ b _ h => nthP_injective h]
            exact Finset.sum_le_sum fun i hi => Real.log_le_log (by positivity)
              (by exact_mod_cast nthP_ge_two_mul_add_one (Finset.mem_Icc.mp hi).1)
          have h2 : ∑ p ∈ (Finset.Icc 1 n0).image nthP, Real.log (p : ℝ) ≤ θ (a0 : ℝ) := by
            rw [Chebyshev.theta_eq_sum_primesLE_log a0]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
            rcases mem_image.mp hp with ⟨i, hi, rfl⟩
            exact Nat.mem_primesLE.mpr
              ⟨nthP_strictMono.monotone (Finset.mem_Icc.mp hi).2, nthP_prime i⟩
          linarith [sum_log_two_mul_add_one n0]
        have hl216 : (5.375 : ℝ) < Real.log (2 * (n0 : ℝ) + 1) := by
          have h1 : Real.log 216 ≤ Real.log (2 * (n0 : ℝ) + 1) :=
            Real.log_le_log (by norm_num) (by
              have : (113 : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast (show 113 ≤ n0 by omega)
              linarith)
          have h2 : Real.log (216 : ℝ) = 3 * Real.log 2 + 3 * Real.log 3 := by
            rw [show (216 : ℝ) = 2 ^ 3 * 3 ^ 3 by norm_num,
              Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
          linarith [log_two_bounds.1, log_three_bounds.1]
        have hl4 := log_four_bounds.2
        have hn0_ge : (113 : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast (show 113 ≤ n0 by omega)
        have ha0_nn : (0 : ℝ) ≤ (a0 : ℝ) := Nat.cast_nonneg a0
        nlinarith
    have hcard_r : (n0 : ℝ) ≤
        (((Finset.Ioc Q ((9 * Q) / 5)).filter Nat.Prime).card : ℝ) := by
      have hgap := primes_in_nine_fifths_gap hQ3580
      rw [mul_div_assoc] at hgap
      linarith
    have hcard : n0 ≤ ((Finset.Ioc Q ((9 * Q) / 5)).filter Nat.Prime).card := by
      exact_mod_cast hcard_r
    by_contra hgt
    push Not at hgt
    have hsub : (Finset.Ioc Q ((9 * Q) / 5)).filter Nat.Prime ⊆
        (Finset.Ico R (n0 + (R - 2))).image nthP := by
      intro p hp
      rw [mem_filter, Finset.mem_Ioc] at hp
      set c := Nat.count Nat.Prime p
      have hc : nthP c = p := nthP_count_prime hp.2
      have h1 : R ≤ c := by
        by_contra hlt
        have := nthP_strictMono.monotone (show c ≤ R - 1 by omega)
        change nthP c ≤ Q at this; omega
      have h2 : c < n0 + (R - 2) := by
        by_contra hge
        have := nthP_strictMono.monotone (show n0 + (R - 2) ≤ c by omega)
        omega
      exact mem_image.mpr ⟨c, Finset.mem_Ico.mpr ⟨h1, h2⟩, hc⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ nthP_injective, Nat.card_Ico] at hle
    omega
  refine prod_div_lt_two_of_gap_bound (by omega) fun s h2s => ?_
  have hsub_gap : (Finset.Ioc (Q / 2) (Q - 1)).filter Nat.Prime ⊆
      (Finset.Ico (s + 1) (R - 1)).image nthP := by
    intro p hp
    rw [mem_filter, Finset.mem_Ioc] at hp
    set c := Nat.count Nat.Prime p
    have hc : nthP c = p := nthP_count_prime hp.2
    have h1 : s + 1 ≤ c := by
      by_contra hlt
      have := nthP_strictMono.monotone (show c ≤ s by omega)
      change 2 * nthP s < Q at h2s; omega
    have h2 : c < R - 1 := by
      by_contra hge
      have := nthP_strictMono.monotone (show R - 1 ≤ c by omega)
      change Q ≤ nthP c at this; omega
    exact mem_image.mpr ⟨c, Finset.mem_Ico.mpr ⟨h1, h2⟩, hc⟩
  have hcard_gap : ((Finset.Ioc (Q / 2) (Q - 1)).filter Nat.Prime).card ≤ R - 2 - s := by
    have hle := Finset.card_le_card hsub_gap
    rw [Finset.card_image_of_injective _ nthP_injective, Nat.card_Ico] at hle
    omega
  have hnum_lb : (0.282 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ) ≤ ((R - 2 - s : ℕ) : ℝ) :=
    (primes_in_half_gap hQ3580).trans (Nat.cast_le.mpr hcard_gap)
  have hden_ub : (nthP (n0 + (R - 2)) : ℝ) ≤ (9 / 5 : ℝ) * (Q : ℝ) := by
    have h1 : (nthP (n0 + (R - 2)) : ℝ) ≤ (((9 * Q) / 5 : ℕ) : ℝ) := Nat.cast_le.mpr hshift_le
    have h2 : 5 * ((9 * Q) / 5) ≤ 9 * Q := Nat.mul_div_le (9 * Q) 5
    have h3 : (5 : ℝ) * (((9 * Q) / 5 : ℕ) : ℝ) ≤ 9 * (Q : ℝ) := by exact_mod_cast h2
    linarith
  have hlogQ_ub : Real.log (Q : ℝ) ≤ 4 * Real.log (a0 : ℝ) := by
    calc Real.log (Q : ℝ) ≤ Real.log (((a0 ^ 4 : ℕ) : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < Q by omega)) (Nat.cast_le.mpr hQ_le_pow4)
      _ = 4 * Real.log (a0 : ℝ) := by push_cast; rw [Real.log_pow]; norm_num
  have hQr_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hlQ_pos : 0 < Real.log (Q : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Q by omega))
  have hla_pos : 0 < Real.log (a0 : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < a0 by omega))
  have hden_pos : (0 : ℝ) < (nthP (n0 + (R - 2)) : ℝ) := Nat.cast_pos.mpr (nthP_pos _)
  calc 1 / (2 * (a0 : ℝ) - 3)
      ≤ (0.282 : ℝ) / ((36 / 5 : ℝ) * Real.log (a0 : ℝ)) := final_log_ineq ha59
    _ = (0.282 : ℝ) / ((9 / 5 : ℝ) * (4 * Real.log (a0 : ℝ))) := by ring
    _ ≤ (0.282 : ℝ) / ((9 / 5 : ℝ) * Real.log (Q : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hlogQ_ub (by norm_num))
    _ = ((0.282 : ℝ) * (Q : ℝ) / Real.log (Q : ℝ)) / ((9 / 5 : ℝ) * (Q : ℝ)) := by
        field_simp
    _ ≤ ((R - 2 - s : ℕ) : ℝ) / (nthP (n0 + (R - 2)) : ℝ) :=
        div_le_div₀ (Nat.cast_nonneg _) hnum_lb hden_pos hden_ub

private lemma gprod_three : gprod_lt_two 3 := by
  unfold gprod_lt_two
  have hR : A396829 3 = 9 := by
    rw [A396829_eq_iff (by omega) (by omega)]
    simp only [consProd, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num [nthP_two, nthP_eq_3, nthP_eq_4, nthP_eq_5, nthP_eq_6, nthP_eq_7,
      nthP_eq_8, nthP_eq_9, nthP_eq_10]
  rw [hR, show 9 - 1 = 8 by decide, nthP_eq_8, show 23 / 2 = 11 by decide,
      show Nat.primeCounting 11 = 5 by decide, show 3 - 1 = 2 by decide]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num [nthP_two, nthP_eq_3, nthP_eq_4, nthP_eq_5, nthP_eq_6]

theorem h2_proved : OMA.R_oeis_a337476_R1.H2 := by
  intro n hn
  change gprod_lt_two n
  by_cases hn3 : n = 3
  · exact hn3 ▸ gprod_three
  · by_cases hn16 : n ≤ 16
    · exact a_four_to_sixteen (by omega) hn16
    · exact a_ge_seventeen (by omega)

end OeisA337476

theorem OMA.solution : OMA.R_oeis_a337476_R1.H2 :=
  OeisA337476.h2_proved
