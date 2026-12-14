import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2
-- adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R2.H3.lean by @perturbedmuffin

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R2
-- Credit: @perturbedmuffin
-- H3 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →     (∃ k ∈ ({229, 283, 379, 313} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k) →     padicValNat 2 n ≤ A

-- No such n exists. In the class of k, 2^(8k)+1 divides 2^a+1, hence n. Every odd prime other
-- than 3 occurs exactly once in n, so it divides exactly one factor 1+p^e of the product
-- sigma*(n) = 2n, exactly once. Two shifted factors 1+q, 1+r sharing an odd prime p != 3 force
-- p^2 | 2n, so p would be a repeated odd prime other than 3. Certificates (factors of
-- 2^(8k)+1 from factordb.com, checked here):
--   k = 229: 43969 and 175697857409 divide 2^1832+1, and 5 divides both shifts.
--   k = 283: 21163672769 divides 2^2264+1; its shift forces 1327 and 11311, 1328 = 16*83 forces 83,
--            and 7 divides both 83+1 and 11311+1.
--   k = 313: 26766067896961 divides 2^2504+1; its shift forces 541579 and 24711139, and 5 divides
--            both shifts.
--   k = 379: 257 and 28903012993 divide 2^3032+1; 258 forces 43, the second shift forces 197, and
--            11 divides both 43+1 and 197+1.

namespace OMAH3W1

theorem q2 {q : ℕ} (hq : q.Prime) :
    ∀ l : List ℕ, (∀ r ∈ l, r.Prime) → q ∣ l.prod → q ∈ l
  | [], _, h => by
    have h1 : q ∣ 1 := by simpa using h
    exact absurd (Nat.le_of_dvd one_pos h1) (by have := hq.two_le; omega)
  | r :: l, hl, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact List.mem_cons.mpr
        (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hl r (List.mem_cons_self ..))).mp h1))
    · exact List.mem_cons.mpr
        (Or.inr (q2 hq l (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h1))

theorem q3 (p : ℕ) (a : ZMod p) (l : List ℕ) (hl : ∀ r ∈ l, r.Prime)
    (hprod : p - 1 = l.prod) (h1 : a ^ (p - 1) = 1)
    (h2 : ∀ r ∈ l, a ^ ((p - 1) / r) ≠ 1) : p.Prime :=
  lucas_primality p a h1 (fun q hq hqd =>
    h2 q (q2 hq l hl (hprod ▸ hqd)))

theorem q4 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hqn : q ∣ n) : n.factorization q = 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h1 : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn0).mp hqn
  by_contra hne
  have h2 : 2 ≤ n.factorization q := by omega
  have hsq : q ^ 2 ∣ n := (hq.pow_dvd_iff_le_factorization hn0).mpr h2
  exact hq3 ((hS q).mp ⟨hq, hq2, hsq⟩)

theorem q5 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

theorem q6 {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hqr : q ≠ r) :
    (1 + q ^ n.factorization q) * (1 + r ^ n.factorization r) ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hq
    · exact hr
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rwa [Finset.prod_pair hqr] at h

theorem q7 {n p : ℕ} (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (h : p ^ 2 ∣ 2 * n) : False := by
  have hcop : Nat.Coprime (p ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  have h' : p ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h
  exact hp3 ((hS p).mp ⟨hp, hp2, h'⟩)

theorem q8 {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hqn : q ∣ n) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ∣ 1 + q) : r ∣ n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have e := q4 hn hS hq hq2 hq3 hqn
  have hd := q5 hn (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩)
  rw [e, pow_one] at hd
  exact Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
    (hrq.trans hd)

theorem q9 {n q r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hqn : q ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hrn : r ∣ n) (hqr : q ≠ r)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpq : p ∣ 1 + q) (hpr : p ∣ 1 + r) : False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have eq := q4 hn hS hq hq2 hq3 hqn
  have er := q4 hn hS hr hr2 hr3 hrn
  have hd := q6 hn (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩)
    (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hqr
  rw [eq, er, pow_one, pow_one] at hd
  apply q7 hS hp hp2 hp3
  have hpp : p ^ 2 ∣ (1 + q) * (1 + r) := by
    rw [pow_two]
    exact Nat.mul_dvd_mul hpq hpr
  exact hpp.trans hd

theorem q10 {n k q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % (16 * k) = 8 * k) (hk : 0 < k) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : q ∣ 2 ^ (8 * k) + 1) : q ∣ n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨d, hd⟩ : ∃ d, padicValNat 2 n = 8 * k * (2 * d + 1) := by
    refine ⟨padicValNat 2 n / (16 * k), ?_⟩
    have h := Nat.div_add_mod (padicValNat 2 n) (16 * k)
    rw [ha] at h
    calc padicValNat 2 n = 16 * k * (padicValNat 2 n / (16 * k)) + 8 * k := h.symm
      _ = 8 * k * (2 * (padicValNat 2 n / (16 * k)) + 1) := by ring
  have hodd : Odd (2 * d + 1) := ⟨d, rfl⟩
  have hdvd : 2 ^ (8 * k) + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h := hodd.nat_add_dvd_pow_add_pow (2 ^ (8 * k)) 1
    rw [one_pow, ← pow_mul, ← hd] at h
    exact h
  have hapos : 0 < padicValNat 2 n := by
    rw [hd]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hk) (by omega)
  have h2 : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by rw [hfa]; omega)
  have hs := q5 hn h2
  rw [hfa, add_comm] at hs
  exact Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
    (hqs.trans (hdvd.trans hs))

theorem q11 : Nat.Prime 175697857409 :=
  q3 175697857409 3 [2, 2, 2, 2, 2, 2, 2, 229, 1327, 4517]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem q12 : Nat.Prime 21163672769 :=
  q3 21163672769 3 [2, 2, 2, 2, 2, 2, 7, 79, 283, 2113]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem q13 : Nat.Prime 26766067896961 :=
  q3 26766067896961 17 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 181, 313, 35153]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem q14 : Nat.Prime 28903012993 :=
  q3 28903012993 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 7, 193, 379]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem q15 : Nat.Prime 24711139 :=
  q3 24711139 3 [2, 3, 3, 97, 14153]
    (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> reduce_mod_char <;> decide)

theorem q16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 229) = 8 * 229) : False := by
  have p1 : Nat.Prime 43969 := by norm_num
  have p2 := q11
  have d1 : 43969 ∣ n := q10 hn ha (by norm_num) p1 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have d2 : 175697857409 ∣ n := q10 hn ha (by norm_num) p2 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  exact q9 hn hS p1 (by norm_num) (by norm_num) d1 p2 (by norm_num) (by norm_num) d2
    (by norm_num) Nat.prime_five (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem q17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 283) = 8 * 283) : False := by
  have p0 := q12
  have p1 : Nat.Prime 1327 := by norm_num
  have p2 : Nat.Prime 11311 := by norm_num
  have p3 : Nat.Prime 83 := by norm_num
  have d0 : 21163672769 ∣ n := q10 hn ha (by norm_num) p0 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have d1 : 1327 ∣ n := q8 hn hS p0 (by norm_num) (by norm_num) d0 p1 (by norm_num)
    (by norm_num)
  have d2 : 11311 ∣ n := q8 hn hS p0 (by norm_num) (by norm_num) d0 p2 (by norm_num)
    (by norm_num)
  have d3 : 83 ∣ n := q8 hn hS p1 (by norm_num) (by norm_num) d1 p3 (by norm_num)
    (by norm_num)
  exact q9 hn hS p3 (by norm_num) (by norm_num) d3 p2 (by norm_num) (by norm_num) d2
    (by norm_num) (by norm_num : Nat.Prime 7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem q18 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 313) = 8 * 313) : False := by
  have p0 := q13
  have p1 : Nat.Prime 541579 := by norm_num
  have p2 := q15
  have d0 : 26766067896961 ∣ n := q10 hn ha (by norm_num) p0 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have d1 : 541579 ∣ n := q8 hn hS p0 (by norm_num) (by norm_num) d0 p1 (by norm_num)
    (by norm_num)
  have d2 : 24711139 ∣ n := q8 hn hS p0 (by norm_num) (by norm_num) d0 p2 (by norm_num)
    (by norm_num)
  exact q9 hn hS p1 (by norm_num) (by norm_num) d1 p2 (by norm_num) (by norm_num) d2
    (by norm_num) Nat.prime_five (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem q19 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % (16 * 379) = 8 * 379) : False := by
  have p0 := q14
  have q0 : Nat.Prime 257 := by norm_num
  have q1 : Nat.Prime 43 := by norm_num
  have p1 : Nat.Prime 197 := by norm_num
  have d0 : 28903012993 ∣ n := q10 hn ha (by norm_num) p0 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have e0 : 257 ∣ n := q10 hn ha (by norm_num) q0 (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  have e1 : 43 ∣ n := q8 hn hS q0 (by norm_num) (by norm_num) e0 q1 (by norm_num)
    (by norm_num)
  have d1 : 197 ∣ n := q8 hn hS p0 (by norm_num) (by norm_num) d0 p1 (by norm_num)
    (by norm_num)
  exact q9 hn hS q1 (by norm_num) (by norm_num) e1 p1 (by norm_num) (by norm_num) d1
    (by norm_num) (by norm_num : Nat.Prime 11) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end OMAH3W1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2.H3
  refine ⟨0, fun n hn hS hk => ?_⟩
  exfalso
  obtain ⟨k, hk, ha⟩ := hk
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact OMAH3W1.q16 hn hS ha
  · exact OMAH3W1.q17 hn hS ha
  · exact OMAH3W1.q19 hn hS ha
  · exact OMAH3W1.q18 hn hS ha
