import OMAReductions.R_Erdos683_erdos_683_R1_H2_R2

-- Credit: @longvvy

/-! Sylvester–Schur theorem for `2 ≤ k ≤ 100` and `2 * k ≤ n`: comparing the
upper bound `n.choose k ≤ n ^ π(k)` (when all prime factors are at most `k`)
against `n ^ k ≤ k ^ k * n.choose k` bounds `n` by an explicit small threshold
(`≤ 475`), where a certified prime chain supplies a prime in `(n - k, n]`
outside eight small exceptions `(k, n)` handled directly. -/

open Finset

private def primes475 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
   331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467]

private def primes100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97]

private def smallPrimes19 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]
private def smallProd19 : ℕ := 9699690

private theorem smallPrimes19_prime : ∀ q ∈ smallPrimes19, q.Prime := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · decide
  · rcases List.mem_cons.mp hq with rfl | hq
    · decide
    · rcases List.mem_cons.mp hq with rfl | hq
      · decide
      · rcases List.mem_cons.mp hq with rfl | hq
        · decide
        · rcases List.mem_cons.mp hq with rfl | hq
          · decide
          · rcases List.mem_cons.mp hq with rfl | hq
            · decide
            · rcases List.mem_cons.mp hq with rfl | hq
              · decide
              · rcases List.mem_singleton.mp hq with rfl
                decide

private theorem small_mem_19 : ∀ q : ℕ, q ≤ 21 → q.Prime → q ∈ smallPrimes19 := by
  intro q hq hqp
  interval_cases q <;> first | exact absurd hqp (by decide) | decide

private theorem small_dvd_prod19 : ∀ q ∈ smallPrimes19, q ∣ smallProd19 := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · decide
  · rcases List.mem_cons.mp hq with rfl | hq
    · decide
    · rcases List.mem_cons.mp hq with rfl | hq
      · decide
      · rcases List.mem_cons.mp hq with rfl | hq
        · decide
        · rcases List.mem_cons.mp hq with rfl | hq
          · decide
          · rcases List.mem_cons.mp hq with rfl | hq
            · decide
            · rcases List.mem_cons.mp hq with rfl | hq
              · decide
              · rcases List.mem_singleton.mp hq with rfl
                decide

private theorem prime_of_check475 {p : ℕ}
    (hc : (p ∈ smallPrimes19) || (decide (22 ≤ p ∧ p ≤ 475 ∧ p.Coprime smallProd19))) :
    p.Prime := by
  rcases Bool.or_eq_true_iff.mp hc with hm | hd
  · exact smallPrimes19_prime p (of_decide_eq_true hm)
  · obtain ⟨h22, h475, hcop⟩ := of_decide_eq_true hd
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d _ hdS hdD
    let q := d.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ d := Nat.minFac_dvd d
    have hS : p.sqrt ≤ 21 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (show p < 22 * 22 by omega))
    have hq21 : q ≤ 21 := (Nat.le_of_dvd (by omega) hqd).trans (hdS.trans hS)
    have hq19 : q ∈ smallPrimes19 := small_mem_19 q hq21 hq
    have hqP : q ∣ smallProd19 := small_dvd_prod19 q hq19
    have hqg : q ∣ Nat.gcd p smallProd19 := Nat.dvd_gcd (hqd.trans hdD) hqP
    rw [hcop] at hqg
    exact absurd (Nat.dvd_one.mp hqg) hq.ne_one

private theorem primes475_all_ok :
    primes475.all (fun p => (p ∈ smallPrimes19) || (decide (22 ≤ p ∧ p ≤ 475 ∧ p.Coprime smallProd19))) = true := by
  decide

private theorem primes475_prime : ∀ p ∈ primes475, p.Prime := fun p hp =>
  prime_of_check475 (List.all_eq_true.mp primes475_all_ok p hp)

private theorem cop19_mem_100 :
    (List.range 101).all (fun q => decide (q < 22 ∨ ¬ q.Coprime smallProd19 ∨ q ∈ primes100)) = true := by
  decide

private theorem prime_le_100_mem :
    ∀ p : ℕ, p ≤ 100 → p.Prime → p ∈ primes100 := by
  intro p hp hpp
  by_cases h22 : p < 22
  · interval_cases p <;> first | exact absurd hpp (by decide) | decide
  · have hcop : p.Coprime smallProd19 := by
      refine hpp.coprime_iff_not_dvd.mpr ?_
      intro hdvd
      have h1 : p ∣ 2 ∨ p ∣ 3 ∨ p ∣ 5 ∨ p ∣ 7 ∨ p ∣ 11 ∨ p ∣ 13 ∨ p ∣ 17 ∨ p ∣ 19 := by
        change p ∣ 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 at hdvd
        repeat' (rw [hpp.dvd_mul] at hdvd)
        tauto
      have hle : p ≤ 19 := by
        rcases h1 with h | h | h | h | h | h | h | h <;>
          exact (Nat.le_of_dvd (by decide) h).trans (by decide)
      omega
    have hres := of_decide_eq_true (List.all_eq_true.mp cop19_mem_100 p (List.mem_range.mpr (by omega)))
    rcases hres with h | h | h
    · omega
    · exact absurd hcop h
    · exact h

private def piSmall (k : ℕ) : ℕ := (primes100.filter (· ≤ k)).length

private def nBound (k : ℕ) : ℕ :=
  if 15 ≤ k then 475
  else if 8 ≤ k then 119
  else if k = 7 then 93
  else if k = 6 then 36
  else if k = 5 then 55
  else if k = 4 then 16
  else if k = 3 then 27
  else 4

private theorem piSmall_lt_bool :
    (List.range 101).all (fun k => decide (k < 2 ∨ piSmall k < k)) = true := by decide

private theorem piSmall_lt :
    ∀ k : ℕ, 2 ≤ k → k ≤ 100 → piSmall k < k := by
  intro k hk2 hk100
  have := of_decide_eq_true (List.all_eq_true.mp piSmall_lt_bool k (List.mem_range.mpr (by omega)))
  omega

private theorem bound_check_bool :
    (List.range 101).all (fun k => decide (k < 2 ∨ k ^ k < (nBound k + 1) ^ (k - piSmall k))) = true := by
  decide

private theorem bound_check :
    ∀ k : ℕ, 2 ≤ k → k ≤ 100 → k ^ k < (nBound k + 1) ^ (k - piSmall k) := by
  intro k hk2 hk100
  have := of_decide_eq_true (List.all_eq_true.mp bound_check_bool k (List.mem_range.mpr (by omega)))
  omega

private def chainOk (d b : ℕ) : List ℕ → Bool
  | [] => false
  | [a] => decide (a ≤ b ∧ b - a ≤ d)
  | a :: c :: rest => decide (a ≤ c ∧ c - a ≤ d + 1) && chainOk d b (c :: rest)

private theorem chain_cover (d b : ℕ) : ∀ (a : ℕ) (rest : List ℕ),
    chainOk d b (a :: rest) = true →
    ∀ n : ℕ, a ≤ n → n ≤ b → ∃ p ∈ a :: rest, p ≤ n ∧ n - p ≤ d
  | a, [], hok, n, han, hnb => by
    have h := of_decide_eq_true hok
    exact ⟨a, List.mem_cons_self, han, by omega⟩
  | a, c :: rest, hok, n, han, hnb => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hnc : n < c
    · exact ⟨a, List.mem_cons_self, han, by omega⟩
    · obtain ⟨p, hp, hpn, hdiff⟩ := chain_cover d b c rest hok.2 n (by omega) hnb
      exact ⟨p, List.mem_cons_of_mem a hp, hpn, hdiff⟩

private def primes119 : List ℕ := primes475.filter (· ≤ 119)
private def primes93 : List ℕ := primes475.filter (· ≤ 93)
private def primes36 : List ℕ := primes475.filter (· ≤ 36)
private def primes16 : List ℕ := primes475.filter (· ≤ 16)

private theorem chain_475_ok : chainOk 14 475 (2 :: primes475.tail) = true := by decide
private theorem chain_119_ok : chainOk 7 119 (2 :: primes119.tail) = true := by decide
private theorem chain_93_ok : chainOk 6 93 (2 :: primes93.tail) = true := by decide
private theorem chain_36_ok : chainOk 5 36 (2 :: primes36.tail) = true := by decide
private theorem chain_16_ok : chainOk 3 16 (2 :: primes16.tail) = true := by decide

private theorem k3_check :
    (List.range 28).all (fun n => decide (n < 6 ∨ n ∈ ([10, 16, 22, 26, 27] : List ℕ) ∨
      primes100.any (fun p => decide (n - 3 < p ∧ p ≤ n)))) = true := by decide

private theorem k5_check :
    (List.range 56).all (fun n => decide (n < 10 ∨ n ∈ ([28, 36, 52] : List ℕ) ∨
      primes100.any (fun p => decide (n - 5 < p ∧ p ≤ n)))) = true := by decide

private theorem prod_range_sub : ∀ k : ℕ, ∏ i ∈ Finset.range k, (k - i) = k.factorial
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_range_succ', Nat.sub_zero]
    have hcongr : (∏ i ∈ Finset.range k, (k + 1 - (i + 1))) = ∏ i ∈ Finset.range k, (k - i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      omega
    rw [hcongr, prod_range_sub k, Nat.factorial_succ, mul_comm]

private theorem pow_le_pow_mul_choose {n k : ℕ} (hkn : k ≤ n) :
    n ^ k ≤ k ^ k * n.choose k := by
  have hprod : ∏ i ∈ Finset.range k, (n * (k - i)) ≤ ∏ i ∈ Finset.range k, (k * (n - i)) := by
    refine Finset.prod_le_prod' fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    zify [hik.le, hik.le.trans hkn]
    nlinarith
  have hlhs : ∏ i ∈ Finset.range k, (n * (k - i)) = n ^ k * k.factorial := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, prod_range_sub]
  have hrhs : ∏ i ∈ Finset.range k, (k * (n - i)) = k.factorial * (k ^ k * n.choose k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [hlhs, hrhs, mul_comm (n ^ k)] at hprod
  exact Nat.le_of_mul_le_mul_left hprod (Nat.factorial_pos k)

theorem OMA.solution : OMA.R_Erdos683_erdos_683_R1_H2_R2.H1 := by
  intro n k hk2 hk100 hnk
  by_contra hno
  push Not at hno
  have hkn : k ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hn_pos : 0 < n := by omega
  have hpi_lt : piSmall k < k := piSmall_lt k hk2 hk100
  have hbound_k : k ^ k < (nBound k + 1) ^ (k - piSmall k) := bound_check k hk2 hk100
  have hsub_pf : (n.choose k).primeFactors ⊆ (primes100.filter (· ≤ k)).toFinset := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n.choose k := Nat.dvd_of_mem_primeFactors hp
    have hpk : p ≤ k := hno p hpp hpd
    have hp100 : p ∈ primes100 := prime_le_100_mem p (by omega) hpp
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp100, decide_eq_true hpk⟩)
  have hcard_le : (n.choose k).primeFactors.card ≤ piSmall k := by
    calc
      (n.choose k).primeFactors.card
          ≤ (primes100.filter (· ≤ k)).toFinset.card := Finset.card_le_card hsub_pf
      _ ≤ (primes100.filter (· ≤ k)).length := List.toFinset_card_le _
  have hchoose_pos : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have hchoose_upper : n.choose k ≤ n ^ piSmall k := by
    calc
      n.choose k = ∏ p ∈ (n.choose k).primeFactors, p ^ (n.choose k).factorization p :=
        Nat.prod_primeFactors_pow_factorization hchoose_pos
      _ ≤ ∏ _p ∈ (n.choose k).primeFactors, n := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        calc
          p ^ (n.choose k).factorization p ≤ p ^ Nat.log p n :=
            Nat.pow_le_pow_right hpp.pos Nat.factorization_choose_le_log
          _ ≤ n := Nat.pow_log_le_self p hn0
      _ = n ^ (n.choose k).primeFactors.card := Finset.prod_const n
      _ ≤ n ^ piSmall k := Nat.pow_le_pow_right hn_pos hcard_le
  have hlower : n ^ k ≤ k ^ k * n ^ piSmall k :=
    (pow_le_pow_mul_choose hkn).trans (Nat.mul_le_mul_left (k ^ k) hchoose_upper)
  have hpow_split : n ^ k = n ^ piSmall k * n ^ (k - piSmall k) := by
    rw [← pow_add, Nat.add_sub_cancel' hpi_lt.le]
  rw [hpow_split, mul_comm (k ^ k)] at hlower
  have hpow_le : n ^ (k - piSmall k) ≤ k ^ k :=
    Nat.le_of_mul_le_mul_left hlower (pow_pos hn_pos _)
  have hn_le_bound : n ≤ nBound k := by
    by_contra! hgt
    have h1 : (nBound k + 1) ^ (k - piSmall k) ≤ n ^ (k - piSmall k) :=
      Nat.pow_le_pow_left hgt _
    omega
  have hwindow : ∀ p : ℕ, p.Prime → n - k < p → p ≤ n → False := by
    intro p hp hlo hhi
    have hkp : k < p := by omega
    have hpd : p ∣ n.choose k := hp.dvd_choose hkp (by omega) hhi
    exact absurd (hno p hp hpd) (by omega)
  have hprimes100_p : ∀ p ∈ primes100, p.Prime := fun p hp =>
    primes475_prime p (by
      have hsub : primes100.all (· ∈ primes475) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hsub p hp))
  by_cases h15 : 15 ≤ k
  · have hnb : nBound k = 475 := by simp [nBound, h15]
    rw [hnb] at hn_le_bound
    obtain ⟨p, hp, hpn, hdiff⟩ := chain_cover 14 475 2 primes475.tail chain_475_ok n (by omega) hn_le_bound
    exact hwindow p (primes475_prime p hp) (by omega) hpn
  · by_cases h8 : 8 ≤ k
    · have hnb : nBound k = 119 := by simp [nBound, h15, h8]
      rw [hnb] at hn_le_bound
      obtain ⟨p, hp, hpn, hdiff⟩ := chain_cover 7 119 2 primes119.tail chain_119_ok n (by omega) hn_le_bound
      have hp475 : p ∈ primes475 := by
        have : (2 :: primes119.tail) = primes119 := rfl
        rw [this] at hp
        exact (List.mem_filter.mp hp).1
      exact hwindow p (primes475_prime p hp475) (by omega) hpn
    · interval_cases k
      · have hnb : nBound 2 = 4 := rfl
        rw [hnb] at hn_le_bound
        have hn4 : n = 4 := by omega
        subst hn4
        exact absurd (hno 3 (by decide) (by decide)) (by omega)
      · have hnb : nBound 3 = 27 := rfl
        rw [hnb] at hn_le_bound
        have hres := of_decide_eq_true (List.all_eq_true.mp k3_check n (List.mem_range.mpr (by omega)))
        rcases hres with hlt | hmem | hany
        · omega
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact absurd (hno 5 (by decide) (by decide)) (by omega)
          · rcases List.mem_cons.mp hmem with rfl | hmem
            · exact absurd (hno 7 (by decide) (by decide)) (by omega)
            · rcases List.mem_cons.mp hmem with rfl | hmem
              · exact absurd (hno 11 (by decide) (by decide)) (by omega)
              · rcases List.mem_cons.mp hmem with rfl | hmem
                · exact absurd (hno 13 (by decide) (by decide)) (by omega)
                · rcases List.mem_singleton.mp hmem with rfl
                  exact absurd (hno 13 (by decide) (by decide)) (by omega)
        · obtain ⟨p, hp, hcond⟩ := List.any_eq_true.mp hany
          obtain ⟨hlo, hhi⟩ := of_decide_eq_true hcond
          exact hwindow p (hprimes100_p p hp) hlo hhi
      · have hnb : nBound 4 = 16 := rfl
        rw [hnb] at hn_le_bound
        obtain ⟨p, hp, hpn, hdiff⟩ := chain_cover 3 16 2 primes16.tail chain_16_ok n (by omega) hn_le_bound
        have hp475 : p ∈ primes475 := by
          have : (2 :: primes16.tail) = primes16 := rfl
          rw [this] at hp
          exact (List.mem_filter.mp hp).1
        exact hwindow p (primes475_prime p hp475) (by omega) hpn
      · have hnb : nBound 5 = 55 := rfl
        rw [hnb] at hn_le_bound
        have hres := of_decide_eq_true (List.all_eq_true.mp k5_check n (List.mem_range.mpr (by omega)))
        rcases hres with hlt | hmem | hany
        · omega
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact absurd (hno 13 (by decide) (by decide)) (by omega)
          · rcases List.mem_cons.mp hmem with rfl | hmem
            · exact absurd (hno 17 (by decide) (by decide)) (by omega)
            · rcases List.mem_singleton.mp hmem with rfl
              exact absurd (hno 17 (by decide) (by decide)) (by omega)
        · obtain ⟨p, hp, hcond⟩ := List.any_eq_true.mp hany
          obtain ⟨hlo, hhi⟩ := of_decide_eq_true hcond
          exact hwindow p (hprimes100_p p hp) hlo hhi
      · have hnb : nBound 6 = 36 := rfl
        rw [hnb] at hn_le_bound
        obtain ⟨p, hp, hpn, hdiff⟩ := chain_cover 5 36 2 primes36.tail chain_36_ok n (by omega) hn_le_bound
        have hp475 : p ∈ primes475 := by
          have : (2 :: primes36.tail) = primes36 := rfl
          rw [this] at hp
          exact (List.mem_filter.mp hp).1
        exact hwindow p (primes475_prime p hp475) (by omega) hpn
      · have hnb : nBound 7 = 93 := rfl
        rw [hnb] at hn_le_bound
        obtain ⟨p, hp, hpn, hdiff⟩ := chain_cover 6 93 2 primes93.tail chain_93_ok n (by omega) hn_le_bound
        have hp475 : p ∈ primes475 := by
          have : (2 :: primes93.tail) = primes93 := rfl
          rw [this] at hp
          exact (List.mem_filter.mp hp).1
        exact hwindow p (primes475_prime p hp475) (by omega) hpn
