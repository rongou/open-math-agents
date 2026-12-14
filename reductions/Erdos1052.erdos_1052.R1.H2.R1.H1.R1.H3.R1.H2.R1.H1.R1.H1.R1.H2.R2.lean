import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic
-- Credit: @devallibus

/-! Structural reduction for the zero-odd-source Wieferich branch of Erdos 1052.
First, using the signed-order divisibility into the cyclotomic quotient and Lucas primality
certificates, we exclude all fourteen prime-power orders below 127 congruent to 1 modulo 3.
Second, using zero odd-source contribution, we decouple the Wieferich seed prime from Graham leaf
pressure, proving quadratic-kernel non-sparsity and an explicit small-prime bound on the erased
repeated support. Third, when the repeated support has cardinality two, an analytic fiber-product
and geometric-tail bound eliminates every auxiliary prime at least 7, forcing support {5, r},
even 5-adic valuation, binary exponent congruent to 1 modulo 6 with only 1-mod-3 prime factors,
and a sharp ramification dichotomy depending on whether r divides the binary exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 nleaf_bound mersenne_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_quot_mod prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect
   three_dvd_two_pow_add_one kernel_balance master_gen facts
   one_add_le_B B_anti two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_odd fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src
   pmod_two_even pmod_two_odd pmod_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1 (primitiveWitness)

/-- Minimal repeated support {5, r} with an unramified Wieferich seed prime. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j + 1) →
    let a := padicValNat 2 n
    let m := p ^ (j + 1)
    let e := n.factorization r
    let c := (2 ^ (r - 1) - 1).factorization r
    S = {5, r} → Even (n.factorization 5) →
    (∀ d : ℕ, d.Prime → d ∣ a → d % 3 = 1) →
    (∀ q ∈ n.primeFactors.erase 2, ¬ r ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ r ∣ q + 1) →
    127 ≤ m → m ∣ a → 2 * m ∣ r - 1 → 65536 ≤ r →
    2 ≤ c → e = c → ¬ r ∣ a → 2 ^ (r - 1) ≡ 1 [MOD r ^ 2] →
    r ^ e ∣ 2 ^ m + 1 → r ^ e ∣ 2 ^ a + 1 →
    orderOf (-2 : ZMod (r ^ e)) = m → m ≤ A

/-- Minimal repeated support {5, r} with an r-ramified binary exponent (forcing r ≡ 1 mod 3 and 6m ∣ r - 1). -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j + 1) →
    let a := padicValNat 2 n
    let m := p ^ (j + 1)
    let e := n.factorization r
    let c := (2 ^ (r - 1) - 1).factorization r
    S = {5, r} → Even (n.factorization 5) →
    (∀ d : ℕ, d.Prime → d ∣ a → d % 3 = 1) →
    (∀ q ∈ n.primeFactors.erase 2, ¬ r ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ r ∣ q + 1) →
    127 ≤ m → r ∣ a → r % 3 = 1 → 6 * m ∣ r - 1 → 65536 ≤ r →
    2 ≤ c → 3 ≤ e → e = c + a.factorization r →
    m ∣ a → m * r ∣ a → m * r ^ (e - c) ∣ a →
    2 ^ (r - 1) ≡ 1 [MOD r ^ 2] → r ^ 2 ∣ 2 ^ m + 1 → r ^ e ∣ 2 ^ a + 1 →
    orderOf (-2 : ZMod (r ^ e)) = m * r ^ (a.factorization r) → m ≤ A

/-- Multi-prime repeated support (3 ≤ S.card) with r-decoupled quadratic non-sparsity and bounded auxiliary prime on S.erase r. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j + 1) →
    let a := padicValNat 2 n
    let m := p ^ (j + 1)
    let e := n.factorization r
    let c := (2 ^ (r - 1) - 1).factorization r
    r ∈ S →
    (∀ q ∈ n.primeFactors.erase 2, ¬ r ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ r ∣ q + 1) →
    ¬ ((∀ z ∈ S.erase r, S.card + 2 ≤ z) ∧
      ∏ z ∈ S.erase r, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 1 - (S.card : ℚ)))) ≤ 28 / 27) →
    (∃ z ∈ S.erase r, z < 28 * (S.card - 1) * (S.card + 2)) →
    127 ≤ m → m ∣ a → 2 * m ∣ r - 1 → 65536 ≤ r →
    2 ≤ c → e = c + a.factorization r → m * r ^ (e - c) ∣ a →
    2 ^ (r - 1) ≡ 1 [MOD r ^ 2] → r ^ 2 ∣ 2 ^ m + 1 → r ^ e ∣ 2 ^ a + 1 →
    orderOf (-2 : ZMod (r ^ e)) = m * r ^ (a.factorization r) → m ≤ A

lemma foldr_pow_mod {P : ℕ} (x : ZMod P) (E : ℕ) : ∀ (k : ℕ) (acc : ZMod P),
    (List.range k).foldr (fun i a => if (E / 2 ^ i) % 2 = 1 then a * a * x else a * a) acc =
      acc ^ (2 ^ k) * x ^ (E % 2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro acc
    simp [Nat.mod_one]
  | succ k ih =>
    intro acc
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ih]
    have hmod : E % 2 ^ (k + 1) = E % 2 ^ k + 2 ^ k * ((E / 2 ^ k) % 2) := Nat.mod_pow_succ
    by_cases hb : (E / 2 ^ k) % 2 = 1
    · rw [if_pos hb, hmod, hb, mul_one, mul_pow, ← pow_two, ← pow_mul, ← pow_succ', pow_add]
      ring
    · have hb0 : (E / 2 ^ k) % 2 = 0 := by omega
      rw [if_neg hb, hmod, hb0, mul_zero, add_zero, ← pow_two, ← pow_mul, ← pow_succ']

lemma zmod_pow_foldr {P g E k : ℕ} (hk : E < 2 ^ k) :
    (g : ZMod P) ^ E =
      (List.range k).foldr (fun i (a : ZMod P) => if (E / 2 ^ i) % 2 = 1 then a * a * (g : ZMod P) else a * a) 1 := by
  rw [foldr_pow_mod, one_pow, one_mul, Nat.mod_eq_of_lt hk]

lemma dvd_of_dvd_list_pow_prod {q : ℕ} (hq : q.Prime) : ∀ (fs : List (ℕ × ℕ)),
    q ∣ (fs.map (fun p => p.1 ^ p.2)).prod → ∃ p ∈ fs, q = p.1 ∨ ¬ p.1.Prime := by
  intro fs
  induction fs with
  | nil =>
    intro h
    exact absurd h hq.not_dvd_one
  | cons p fs ih =>
    intro h
    rw [List.map_cons, List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · refine ⟨p, List.mem_cons_self, ?_⟩
      by_cases hp : p.1.Prime
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1))
      · exact Or.inr hp
    · obtain ⟨p', hp', hres⟩ := ih h2
      exact ⟨p', List.mem_cons_of_mem _ hp', hres⟩

lemma lucas_prime_of_list (P g k : ℕ) (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun p => p.1 ^ p.2)).prod = P - 1)
    (hprimes : ∀ p ∈ fs, p.1.Prime)
    (hk : P - 1 < 2 ^ k)
    (hcheck : decide (((List.range k).foldr (fun i (a : ZMod P) =>
        if ((P - 1) / 2 ^ i) % 2 = 1 then a * a * (g : ZMod P) else a * a) 1 = 1) ∧
      fs.all (fun p => decide ((List.range k).foldr (fun i (a : ZMod P) =>
        if (((P - 1) / p.1) / 2 ^ i) % 2 = 1 then a * a * (g : ZMod P) else a * a) 1 ≠ 1))) = true) :
    P.Prime := by
  obtain ⟨hf1, hfall⟩ := of_decide_eq_true hcheck
  have hpow1 : (g : ZMod P) ^ (P - 1) = 1 := by
    rw [zmod_pow_foldr hk]
    exact hf1
  apply lucas_primality P g hpow1
  intro q hq hqd
  rw [← hprod] at hqd
  obtain ⟨p, hpfs, hqp⟩ := dvd_of_dvd_list_pow_prod hq fs hqd
  have hqeq : q = p.1 := hqp.resolve_right (not_not.mpr (hprimes p hpfs))
  subst hqeq
  have hlt' : (P - 1) / p.1 < 2 ^ k := lt_of_le_of_lt (Nat.div_le_self _ _) hk
  rw [zmod_pow_foldr hlt']
  exact of_decide_eq_true (List.all_eq_true.mp hfall p hpfs)

lemma prime_by_sqrt {p : ℕ} (hp : 2 ≤ p)
    (check : (List.range (p.sqrt + 1)).all (fun d => decide (d < 2 ∨ ¬ d ∣ p)) = true) :
    p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp, fun d hlo hhi => ?_⟩
  have val := List.all_eq_true.mp check d (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true val).resolve_left (by omega)

set_option maxRecDepth 16384 in
lemma small_aux_primes :
    Nat.Prime 12377 ∧ Nat.Prime 121369 ∧ Nat.Prime 22366891 ∧ Nat.Prime 370451 ∧
    Nat.Prime 21321481 ∧ Nat.Prime 21427369 ∧ Nat.Prime 33268033 :=
  ⟨prime_by_sqrt (by decide) (by decide +kernel),
   prime_by_sqrt (by decide) (by decide +kernel),
   prime_by_sqrt (by decide) (by decide +kernel),
   prime_by_sqrt (by decide) (by decide +kernel),
   prime_by_sqrt (by decide) (by decide +kernel),
   prime_by_sqrt (by decide) (by decide +kernel),
   prime_by_sqrt (by decide) (by decide +kernel)⟩

lemma prime_768614336404564651 : Nat.Prime 768614336404564651 :=
  lucas_prime_of_list 768614336404564651 3 60
    [(2,1),(3,1),(5,2),(7,1),(11,1),(13,1),(31,1),(41,1),(61,1),(151,1),(331,1),(1321,1)]
    (by decide +kernel)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
    (by decide) (by decide +kernel)

lemma prime_408485041 : Nat.Prime 408485041 :=
  lucas_prime_of_list 408485041 14 29
    [(2,4),(3,1),(5,1),(643,1),(2647,1)]
    (by decide +kernel)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num)
    (by decide) (by decide +kernel)

lemma prime_1795918038741070627 : Nat.Prime 1795918038741070627 :=
  lucas_prime_of_list 1795918038741070627 3 61
    [(2,1),(3,1),(73,1),(811,1),(12377,1),(408485041,1)]
    (by decide +kernel)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact small_aux_primes.1
        · exact prime_408485041)
    (by decide) (by decide +kernel)

lemma prime_201487636602438195784363 : Nat.Prime 201487636602438195784363 :=
  lucas_prime_of_list 201487636602438195784363 3 78
    [(2,1),(3,1),(7,1),(79,1),(2731,1),(8191,1),(121369,1),(22366891,1)]
    (by decide +kernel)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact small_aux_primes.2.1
        · exact small_aux_primes.2.2.1)
    (by decide) (by decide +kernel)

lemma prime_27050332021 : Nat.Prime 27050332021 :=
  lucas_prime_of_list 27050332021 2 35
    [(2,2),(3,1),(5,1),(1217,1),(370451,1)]
    (by decide +kernel)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact small_aux_primes.2.2.2.1)
    (by decide) (by decide +kernel)

lemma prime_1100876018364883721 : Nat.Prime 1100876018364883721 :=
  lucas_prime_of_list 1100876018364883721 3 60
    [(2,3),(5,1),(17,1),(97,1),(617,1),(27050332021,1)]
    (by decide +kernel)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact prime_27050332021)
    (by decide) (by decide +kernel)

lemma prime_19616871237013 : Nat.Prime 19616871237013 :=
  lucas_prime_of_list 19616871237013 2 45
    [(2,2),(3,3),(7,1),(1217,1),(21321481,1)]
    (by decide +kernel)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact small_aux_primes.2.2.2.2.1)
    (by decide) (by decide +kernel)

lemma prime_8142767081771726171 : Nat.Prime 8142767081771726171 :=
  lucas_prime_of_list 8142767081771726171 6 63
    [(2,1),(5,1),(13,1),(31,1),(103,1),(19616871237013,1)]
    (by decide +kernel)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact prime_19616871237013)
    (by decide) (by decide +kernel)

lemma prime_5112697847507 : Nat.Prime 5112697847507 :=
  lucas_prime_of_list 5112697847507 2 43
    [(2,1),(43,1),(1787,1),(33268033,1)]
    (by decide +kernel)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · exact small_aux_primes.2.2.2.2.2.2)
    (by decide) (by decide +kernel)

lemma prime_2077756847362348863128179 : Nat.Prime 2077756847362348863128179 :=
  lucas_prime_of_list 2077756847362348863128179 3 81
    [(2,1),(3,1),(29,1),(109,1),(21427369,1),(5112697847507,1)]
    (by decide +kernel)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact small_aux_primes.2.2.2.2.2.1
        · exact prime_5112697847507)
    (by decide) (by decide +kernel)

lemma not_sq_dvd_small {r M : ℕ} (hr : 65536 ≤ r) (hM0 : 0 < M) (hM : M < 65536 ^ 2) :
    ¬ r ^ 2 ∣ M := by
  intro hd
  have hle := Nat.le_of_dvd hM0 hd
  nlinarith

lemma not_sq_dvd_prime {r P : ℕ} (hr : r.Prime) (hP : P.Prime) : ¬ r ^ 2 ∣ P := by
  intro hd
  have hrP : r ∣ P := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hP).mp hrP
  have hle := Nat.le_of_dvd hr.pos hd
  nlinarith [hr.two_le]

lemma not_sq_dvd_mul {r A B : ℕ} (hr : r.Prime) (hcop : Nat.Coprime A B)
    (hA : ¬ r ^ 2 ∣ A) (hB : ¬ r ^ 2 ∣ B) : ¬ r ^ 2 ∣ A * B := by
  intro hd
  have hrAB : r ∣ A * B := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hd
  rcases hr.dvd_mul.mp hrAB with hrA | hrB
  · have hnrB : ¬ r ∣ B := fun hrB => hr.not_dvd_one (hcop ▸ Nat.dvd_gcd hrA hrB)
    have hcop2 : Nat.Coprime (r ^ 2) B := (hr.coprime_iff_not_dvd.mpr hnrB).pow_left 2
    exact hA (hcop2.dvd_of_dvd_mul_right hd)
  · have hnrA : ¬ r ∣ A := fun hrA => hr.not_dvd_one (hcop ▸ Nat.dvd_gcd hrA hrB)
    have hcop2 : Nat.Coprime (r ^ 2) A := (hr.coprime_iff_not_dvd.mpr hnrA).pow_left 2
    exact hB (hcop2.dvd_of_dvd_mul_left hd)

lemma not_sq_dvd_quot {r M K : ℕ} (hr : 65536 ≤ r) (hM0 : 0 < M)
    (hK : M / 65536 ^ 2 < K) (hnsq : M.sqrt ^ 2 ≠ M)
    (hall : (List.range K).all (fun u => decide (u < 2 ∨ ¬ u ∣ M)) = true) :
    ¬ r ^ 2 ∣ M := by
  rintro ⟨u, hu⟩
  have hu0 : 0 < u := by
    by_contra h
    simp [Nat.eq_zero_of_le_zero (Nat.not_lt.mp h)] at hu
    omega
  have hr2 : 65536 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
  have hule : u ≤ M / 65536 ^ 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 65536 ^ 2)]
    nlinarith
  have huK : u < K := lt_of_le_of_lt hule hK
  rcases eq_or_lt_of_le (show 1 ≤ u by omega) with rfl | hu2
  · rw [mul_one] at hu
    apply hnsq
    rw [hu, sq r, Nat.sqrt_eq, ← sq r]
  · have hdu : u ∣ M := ⟨r ^ 2, by rw [hu, mul_comm]⟩
    have hc := of_decide_eq_true (List.all_eq_true.mp hall u (List.mem_range.mpr huK))
    rcases hc with hlt | hnd
    · omega
    · exact hnd hdu

lemma order_ge_127 {r p j : ℕ} (hr : r.Prime) (hrbig : 65536 ≤ r)
    (hp : p.Prime) (hp3 : p % 3 = 1)
    (hord : orderOf (-2 : ZMod r) = p ^ (j + 1))
    (hsq : r ^ 2 ∣ 2 ^ (p ^ (j + 1)) + 1) :
    127 ≤ p ^ (j + 1) := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  let z := 2 ^ (p ^ j)
  obtain ⟨Q, hQeq, _⟩ := exists_quot_mod (z := z) hpodd
  have hfact : 2 ^ (p ^ (j + 1)) + 1 = (z + 1) * Q := by
    rw [pow_succ, pow_mul, add_comm]
    exact hQeq
  have hnot_small : ¬ r ∣ z + 1 := by
    intro hdiv
    have hz0 : ((z + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at hz0
    have hpow1 : (-2 : ZMod r) ^ (p ^ j) = 1 := by
      rw [(hpodd.pow : Odd (p ^ j)).neg_pow]
      dsimp only [z] at hz0
      push_cast at hz0
      linear_combination -hz0
    have hdvd : orderOf (-2 : ZMod r) ∣ p ^ j := orderOf_dvd_of_pow_eq_one hpow1
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd (pow_pos hp.pos j) hdvd
    have hlt : p ^ j < p ^ (j + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hcop : Nat.Coprime (r ^ 2) (z + 1) := (hr.coprime_iff_not_dvd.mpr hnot_small).pow_left 2
  have hsqQ : r ^ 2 ∣ Q := hcop.dvd_of_dvd_mul_left (hfact ▸ hsq)
  have h3z : 3 ∣ z + 1 := three_dvd_two_pow_add_one (Nat.odd_iff.mp hpodd.pow)
  have hz3 : 3 ≤ z + 1 := Nat.le_of_dvd (by positivity) h3z
  have hQpos : 0 < Q := by
    by_contra h0
    simp [Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)] at hfact
  have hm34 : 34 ≤ p ^ (j + 1) := by
    by_contra! hlt
    have hle33 : 2 ^ (p ^ (j + 1)) + 1 ≤ 2 ^ 33 + 1 :=
      Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
    have hr2le : 3 * 65536 ^ 2 ≤ 2 ^ (p ^ (j + 1)) + 1 := by
      have h1 : 65536 ^ 2 ≤ Q := le_trans (Nat.pow_le_pow_left hrbig 2) (Nat.le_of_dvd hQpos hsqQ)
      rw [hfact]
      nlinarith
    omega
  by_contra! hlt127
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    by_contra! h7
    interval_cases p <;> first | omega | norm_num at hp
  have hQdiv : Q = (2 ^ (p ^ (j + 1)) + 1) / (2 ^ (p ^ j) + 1) := by
    change Q = (2 ^ (p ^ (j + 1)) + 1) / (z + 1)
    rw [hfact, Nat.mul_div_cancel_left Q (by positivity)]
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
  · simp only [zero_add, pow_zero, pow_one] at hord hQdiv hm34 hlt127
    have hp_cases : p = 37 ∨ p = 43 ∨ p = 61 ∨ p = 67 ∨ p = 73 ∨ p = 79 ∨
        p = 97 ∨ p = 103 ∨ p = 109 := by
      obtain ⟨t, rfl⟩ : ∃ t, p = 6 * t + 1 := ⟨p / 6, by have := Nat.odd_iff.mp hpodd; omega⟩
      have htlo : 6 ≤ t := by omega
      have hthi : t ≤ 20 := by omega
      interval_cases t <;> revert hp <;> decide
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hQdiv, show (2 ^ 37 + 1) / (2 + 1) = 1777 * 25781083 by decide] at hsqQ
      exact not_sq_dvd_mul hr (by decide)
        (not_sq_dvd_small hrbig (by decide) (by decide))
        (not_sq_dvd_small hrbig (by decide) (by decide)) hsqQ
    · rw [hQdiv, show (2 ^ 43 + 1) / (2 + 1) = 2932031007403 by decide] at hsqQ
      exact not_sq_dvd_quot (K := 683) hrbig (by decide) (by decide) (by decide +kernel) (by decide +kernel) hsqQ
    · rw [hQdiv, show (2 ^ 61 + 1) / (2 + 1) = 768614336404564651 by decide] at hsqQ
      exact not_sq_dvd_prime hr prime_768614336404564651 hsqQ
    · rw [hQdiv, show (2 ^ 67 + 1) / (2 + 1) = 7327657 * 6713103182899 by decide] at hsqQ
      exact not_sq_dvd_mul hr (by decide +kernel)
        (not_sq_dvd_small hrbig (by decide) (by decide))
        (not_sq_dvd_quot (K := 1564) hrbig (by decide) (by decide) (by decide +kernel) (by decide +kernel)) hsqQ
    · rw [hQdiv, show (2 ^ 73 + 1) / (2 + 1) = 1753 * 1795918038741070627 by decide] at hsqQ
      exact not_sq_dvd_mul hr (by decide +kernel)
        (not_sq_dvd_small hrbig (by decide) (by decide))
        (not_sq_dvd_prime hr prime_1795918038741070627) hsqQ
    · rw [hQdiv, show (2 ^ 79 + 1) / (2 + 1) = 201487636602438195784363 by decide] at hsqQ
      exact not_sq_dvd_prime hr prime_201487636602438195784363 hsqQ
    · rw [hQdiv, show (2 ^ 97 + 1) / (2 + 1) = 1507963 * (31817 * 1100876018364883721) by decide] at hsqQ
      exact not_sq_dvd_mul hr (by decide +kernel)
        (not_sq_dvd_small hrbig (by decide) (by decide))
        (not_sq_dvd_mul hr (by decide +kernel)
          (not_sq_dvd_small hrbig (by decide) (by decide))
          (not_sq_dvd_prime hr prime_1100876018364883721)) hsqQ
    · rw [hQdiv, show (2 ^ 103 + 1) / (2 + 1) = 415141630193 * 8142767081771726171 by decide] at hsqQ
      exact not_sq_dvd_mul hr (by decide +kernel)
        (not_sq_dvd_quot (K := 97) hrbig (by decide) (by decide) (by decide +kernel) (by decide +kernel))
        (not_sq_dvd_prime hr prime_8142767081771726171) hsqQ
    · rw [hQdiv, show (2 ^ 109 + 1) / (2 + 1) = 104124649 * 2077756847362348863128179 by decide] at hsqQ
      exact not_sq_dvd_mul hr (by decide +kernel)
        (not_sq_dvd_small hrbig (by decide) (by decide))
        (not_sq_dvd_prime hr prime_2077756847362348863128179) hsqQ
  · have hj_eq1 : j = 1 := by
      by_contra hne1
      have hj2 : 3 ≤ j + 1 := by omega
      have h343 : 343 ≤ p ^ (j + 1) :=
        le_trans (by norm_num : 343 ≤ 7 ^ 3) (le_trans (Nat.pow_le_pow_left hp7 3) (Nat.pow_le_pow_right hp.pos hj2))
      omega
    subst hj_eq1
    change p ^ 2 < 127 at hlt127
    have hp_eq7 : p = 7 := by
      by_contra hne7
      have hp13 : 13 ≤ p := by
        by_contra! h13
        interval_cases p <;> first | omega | norm_num at hp
      have h169 : 169 ≤ p ^ 2 := Nat.pow_le_pow_left hp13 2
      omega
    subst hp_eq7
    rw [hQdiv, show (2 ^ (7 ^ (1 + 1)) + 1) / (2 ^ (7 ^ 1) + 1) = 4363953127297 by decide] at hsqQ
    exact not_sq_dvd_quot (K := 1017) hrbig (by decide) (by decide) (by decide +kernel) (by decide +kernel) hsqQ

-- Section 2A: Zero odd-source decoupling (T = 0)

lemma odd_source_free {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hr : r.Prime)
    (hT : ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization r = 0) :
    (∀ q ∈ n.primeFactors.erase 2, ¬ r ∣ 1 + q ^ n.factorization q) ∧
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ r ∣ p + 1) := by
  have hall : ∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization r = 0 :=
    Finset.sum_eq_zero_iff.mp hT
  have h1 : ∀ q ∈ n.primeFactors.erase 2, ¬ r ∣ 1 + q ^ n.factorization q := by
    intro q hq hdvd
    have hpos : 1 ≤ (1 + q ^ n.factorization q).factorization r :=
      hr.factorization_pos_of_dvd (by positivity) hdvd
    have hz := hall q hq
    omega
  refine ⟨h1, fun p hp hp2 hpS hdvd => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hfpos := fact_pos hp
  have hfp1 : n.factorization p = 1 := by
    by_contra hne
    exact hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  apply h1 p (Finset.mem_erase.mpr ⟨hp2, hp⟩)
  rwa [hfp1, pow_one, add_comm]

-- Section 2B: r-Decoupled Quadratic-Kernel Pressure & Non-Sparsity on S.erase r

lemma erased_pressure_bound {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hrS : r ∈ S) (hrbig : 65536 ≤ r)
    (hbig : ∀ z ∈ S.erase r, (S.erase r).card + 3 ≤ z)
    (hm : 34 ≤ n.factorization 2)
    (hfree : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ r ∣ p + 1)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S →
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ∀ c ∈ n.primeFactors, c ≠ 2 → c ∉ S →
      c ∣ p + 1 → β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 34) * (1 + 1 / (65536 : ℚ) ^ 2) *
      ((∏ z ∈ S.erase r, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - ((S.erase r).card : ℚ))))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have hs : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → n.factorization q = 1 := by
    intro q hq hq2 hqS
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpos := fact_pos hq
    by_contra hne
    exact hqS ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  have E := kernel_balance hn h2 hs
  have hMeq : (n.primeFactors.erase 2).filter (fun q => q ∈ S) = S := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · exact fun h => h.2
    · intro hqS
      obtain ⟨hqp, hq2, hqsq⟩ := (hS q).mp hqS
      exact ⟨⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, (dvd_pow_self q (by decide : 2 ≠ 0)).trans hqsq, hn0⟩⟩, hqS⟩
  rw [hMeq] at E
  let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S)
  let K := ∏ z ∈ S, z ^ n.factorization z
  let K' := ∏ z ∈ S, (1 + z ^ n.factorization z)
  change (2 ^ n.factorization 2 + 1) * K' * ∏ p ∈ P, (p + 1) =
    2 ^ (n.factorization 2 + 1) * K * ∏ p ∈ P, p at E
  have memP : ∀ p, p ∈ P ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    intro p; simp only [P, Finset.mem_filter, Finset.mem_erase]; tauto
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors ((memP p).mp hp).1, ((memP p).mp hp).2.1⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hc ((hS z).mp hz).1).mp (hc.dvd_of_dvd_pow hcz)]
  have hK0 : 0 < K := Finset.prod_pos fun z hz => pow_pos ((hS z).mp hz).1.pos _
  have hB' : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => hB p ((memP p).mp hp).1 ((memP p).mp hp).2.1 ((memP p).mp hp).2.2
  have h4' : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c :=
    fun p hp c hc hcp _ hne =>
      h4 p ((memP p).mp hp).1 ((memP p).mp hp).2.1 ((memP p).mp hp).2.2
         c ((memP c).mp hc).1 ((memP c).mp hc).2.1 ((memP c).mp hc).2.2 hcp hne
  obtain ⟨L, hLP, hLleaf, hpress⟩ := master_gen hP hK hK0 E β hB' h4'
  let S' := S.erase r
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB' p hp).1]
  have hNq : ∀ z ∈ S', (S'.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast hbig z hz
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S', ((z : ℚ) / ((z : ℚ) - 2 - (S'.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by have := hNq z hz; exact div_nonneg (by linarith) (by linarith)
  have hsplit := Finset.prod_filter_mul_prod_filter_not L
    (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ x ∈ L.filter (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1), β x ≤
      ∏ z ∈ S', ((z : ℚ) / ((z : ℚ) - 2 - (S'.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun x hx => (hβpos x (hLP (Finset.mem_filter.mp hx).1)).le)
      (fun x hx => (hB' x (hLP (Finset.mem_filter.mp hx).1)).2)).trans ?_
    refine nleaf_bound (fun z hz => ⟨((hS z).mp (Finset.mem_of_mem_erase hz)).1, hbig z hz⟩) _
      (fun x hx => ?_)
    obtain ⟨hxL, hne⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxpf, hx2, hxS⟩ := (memP x).mp (hLP hxL)
    have hxp := Nat.prime_of_mem_primeFactors hxpf
    refine ⟨?_, hne, fun c hc hc2 hcd => ?_⟩
    · rcases hxp.eq_two_or_odd with h | h
      · exact absurd h hx2
      · omega
    · have hcS := hLleaf x hxL c hc hc2 hcd
      have hcr : c ≠ r := fun heq => hfree x hxpf hx2 hxS (heq ▸ hcd)
      exact Finset.mem_erase.mpr ⟨hcr, hcS⟩
  have hmleaves : ∏ x ∈ L.filter (fun x => ¬ (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => ?_)
      (fun x hx => ⟨hβpos x (hLP (Finset.mem_filter.mp hx).1),
        (hB' x (hLP (Finset.mem_filter.mp hx).1)).2⟩) h1
    obtain ⟨hxL, hzd⟩ := Finset.mem_filter.mp hx
    have h1' : (x + 1) / 2 ^ (x + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (x + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(x + 1).factorization 2, hmul.symm⟩
  have hprodL : ∏ x ∈ L, β x ≤ (∏ z ∈ S', ((z : ℚ) / ((z : ℚ) - 2 - (S'.card : ℚ)))) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    exact mul_le_mul hzleaves hmleaves
      (Finset.prod_nonneg fun x hx => (hβpos x (hLP (Finset.mem_filter.mp hx).1)).le) hΛ0
  have hratio : (K' : ℚ) / K ≤ (1 + 1 / (65536 : ℚ) ^ 2) * ∏ z ∈ S', (1 + 1 / (z : ℚ) ^ 2) := by
    dsimp only [K, K']
    push_cast
    rw [← Finset.prod_div_distrib]
    have hstep1 : ∏ z ∈ S, ((1 + (z : ℚ) ^ n.factorization z) / (z : ℚ) ^ n.factorization z) ≤
        ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) (fun z hz => ?_)
      obtain ⟨hzp, _, hzsq⟩ := (hS z).mp hz
      have hfac : 2 ≤ n.factorization z := (hzp.pow_dvd_iff_le_factorization hn0).mp hzsq
      have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
      have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 hfac
      have hpos : (0 : ℚ) < (z : ℚ) ^ n.factorization z := by positivity
      have hrew : (1 + (z : ℚ) ^ n.factorization z) / (z : ℚ) ^ n.factorization z =
          1 + 1 / (z : ℚ) ^ n.factorization z := by field_simp; ring
      rw [hrew]
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (z : ℚ) ^ 2) hpow]
    rw [← Finset.mul_prod_erase S (fun z => (1 + 1 / (z : ℚ) ^ 2)) hrS] at hstep1
    have hnn_er : (0 : ℚ) ≤ ∏ z ∈ S', (1 + 1 / (z : ℚ) ^ 2) :=
      Finset.prod_nonneg fun _ _ => by positivity
    refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ hnn_er)
    have hrq : (65536 : ℚ) ≤ r := by exact_mod_cast hrbig
    have hrpow : (65536 : ℚ) ^ 2 ≤ (r : ℚ) ^ 2 := by nlinarith
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 65536 ^ 2) hrpow]
  have hcombine : (∏ z ∈ S', (1 + 1 / (z : ℚ) ^ 2)) *
      (∏ z ∈ S', ((z : ℚ) / ((z : ℚ) - 2 - (S'.card : ℚ)))) =
      ∏ z ∈ S', (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S'.card : ℚ)))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z hz => ?_
    have := hNq z hz
    have hz0 : (z : ℚ) ≠ 0 := by linarith
    have hden : (z : ℚ) - 2 - (S'.card : ℚ) ≠ 0 := by linarith
    field_simp
  have hT : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 + 1 / (2 : ℚ) ^ 34 := by
    have h2' : (2 : ℚ) ^ 34 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) hm
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 34) h2']
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hX0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hB0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a, b, c, d⟩ := h1
    have : (0 : ℚ) ≤ β 3 := by linarith
    have : (0 : ℚ) ≤ β 7 := by linarith
    have : (0 : ℚ) ≤ β 31 := by linarith
    have : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / K) * ∏ x ∈ L, β x := hpress
    _ ≤ (1 + 1 / (2 : ℚ) ^ 34) * ((K' : ℚ) / K) *
        ((∏ z ∈ S', ((z : ℚ) / ((z : ℚ) - 2 - (S'.card : ℚ)))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hT hX0) hprodL
          (Finset.prod_nonneg fun x hx => (hβpos x (hLP hx)).le)
          (mul_nonneg (by positivity) hX0)
    _ ≤ (1 + 1 / (2 : ℚ) ^ 34) * ((1 + 1 / (65536 : ℚ) ^ 2) * ∏ z ∈ S', (1 + 1 / (z : ℚ) ^ 2)) *
        ((∏ z ∈ S', ((z : ℚ) / ((z : ℚ) - 2 - (S'.card : ℚ)))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
        gcongr
    _ = (1 + 1 / (2 : ℚ) ^ 34) * (1 + 1 / (65536 : ℚ) ^ 2) *
        (((∏ z ∈ S', (1 + 1 / (z : ℚ) ^ 2)) *
            (∏ z ∈ S', ((z : ℚ) / ((z : ℚ) - 2 - (S'.card : ℚ))))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
    _ = _ := by rw [hcombine]

lemma erased_not_sparse {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (_hcard : 2 ≤ S.card) (hrS : r ∈ S) (hrbig : 65536 ≤ r)
    (h3 : n.factorization 3 = 1) (haodd : padicValNat 2 n % 2 = 1)
    (ha34 : 34 ≤ padicValNat 2 n)
    (hfree : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ r ∣ p + 1) :
    ¬ ((∀ z ∈ S.erase r, S.card + 2 ≤ z) ∧
      ∏ z ∈ S.erase r, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 1 - (S.card : ℚ)))) ≤ 28 / 27) := by
  rintro ⟨hbig, hprod⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3S : 3 ∉ S := fun h => by
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp ((hS 3).mp h).2.2
    omega
  have hcard_er : (S.erase r).card + 1 = S.card := Finset.card_erase_add_one hrS
  have hbig' : ∀ z ∈ S.erase r, (S.erase r).card + 3 ≤ z := fun z hz => by
    have := hbig z hz; omega
  have hprod' : ∏ z ∈ S.erase r, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - ((S.erase r).card : ℚ)))) ≤
      28 / 27 := by
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun z _ => ?_)) hprod
    have hce : (S.card : ℚ) = ((S.erase r).card : ℚ) + 1 := by exact_mod_cast hcard_er.symm
    rw [hce]; ring_nf
  have hm : 34 ≤ n.factorization 2 := by rwa [fact2_eq]
  have hs : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → n.factorization q = 1 := by
    intro q hq hq2 hqS
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpos := fact_pos hq
    by_contra hne
    exact hqS ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) hs
  let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S)
  let M := (n.primeFactors.erase 2).filter (fun q => q ∈ S)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    obtain ⟨h1, _⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ ∏ z ∈ M, z ^ n.factorization z → c ∈ S := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨h1, hzS⟩ := Finset.mem_filter.mp hz
    rwa [(Nat.prime_dvd_prime_iff_eq hc (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1))).mp
      (hc.dvd_of_dvd_pow hcz)]
  obtain ⟨_, _, _, F4, _, _, _, _⟩ := facts hP hK E
  have h3d : 3 ∣ 2 ^ n.factorization 2 + 1 := by
    rw [fact2_eq]; exact three_dvd_two_pow_add_one haodd
  have hno3 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ 3 ∣ p + 1 := fun p hp hp2 hpS =>
    F4 3 Nat.prime_three (by norm_num) h3S h3d p
      (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, hp⟩, hpS⟩)
  let β : ℕ → ℚ := fun p => if p = 3 then 4 / 3 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have key := erased_pressure_bound hn hS hrS hrbig hbig' hm hfree β
    (fun p hp _ _ => by
      dsimp only [β]
      split_ifs with h
      · subst h; norm_num
      · exact ⟨one_add_le_B (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS c _ _ _ hcp hne => by
      dsimp only [β] at hne ⊢
      split_ifs at hne with h
      · subst h; exact absurd hcp (hno3 p hp hp2 hpS)
      · exact absurd rfl hne)
    (by dsimp only [β]; norm_num)
  have hβval : (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) =
      (4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) := by
    dsimp only [β]; norm_num
  rw [hβval] at key
  have hlt : (1 + 1 / (2 : ℚ) ^ 34) * (1 + 1 / (65536 : ℚ) ^ 2) *
      ((28 / 27 : ℚ) * ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047))) < 2 := by
    norm_num
  have hle : (1 + 1 / (2 : ℚ) ^ 34) * (1 + 1 / (65536 : ℚ) ^ 2) *
      ((∏ z ∈ S.erase r, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - ((S.erase r).card : ℚ))))) *
        ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047))) ≤
      (1 + 1 / (2 : ℚ) ^ 34) * (1 + 1 / (65536 : ℚ) ^ 2) *
        ((28 / 27 : ℚ) * ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047))) := by
    gcongr
  linarith

lemma pow_erased_z0_bound {k : ℕ} (hk : 1 ≤ k) :
    ∀ j : ℕ, j ≤ k →
      (((28 * (k : ℚ) * ((k : ℚ) + 3)) + 1) /
        ((28 * (k : ℚ) * ((k : ℚ) + 3)) - 2 - (k : ℚ))) ^ j ≤
        (28 * (k : ℚ)) / (28 * (k : ℚ) - (j : ℚ)) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hk_pos : (0 : ℚ) < 28 * (k : ℚ) := by positivity
    simp [div_self hk_pos.ne']
  | succ j ih =>
    intro hjk
    have hih := ih (by omega)
    have hk_q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hj_q : (0 : ℚ) ≤ (j : ℚ) := by positivity
    have hj1_le : (j : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hjk
    set z0 : ℚ := 28 * (k : ℚ) * ((k : ℚ) + 3)
    have hz0_den : 0 < z0 - 2 - (k : ℚ) := by nlinarith
    have hden_j : 0 < 28 * (k : ℚ) - (j : ℚ) := by linarith
    have hden_j1 : 0 < 28 * (k : ℚ) - ((j + 1 : ℕ) : ℚ) := by push_cast; linarith
    have hstep : (z0 + 1) / (z0 - 2 - (k : ℚ)) ≤
        (28 * (k : ℚ) - (j : ℚ)) / (28 * (k : ℚ) - ((j + 1 : ℕ) : ℚ)) := by
      rw [div_le_div_iff₀ hz0_den hden_j1]
      push_cast
      nlinarith
    rw [pow_succ]
    have hr_nn : 0 ≤ (z0 + 1) / (z0 - 2 - (k : ℚ)) := div_nonneg (by nlinarith) hz0_den.le
    have hmul := mul_le_mul hih hstep hr_nn (div_nonneg (by positivity) hden_j.le)
    have hcancel :
        ((28 * (k : ℚ)) / (28 * (k : ℚ) - (j : ℚ))) *
          ((28 * (k : ℚ) - (j : ℚ)) / (28 * (k : ℚ) - ((j + 1 : ℕ) : ℚ))) =
        (28 * (k : ℚ)) / (28 * (k : ℚ) - ((j + 1 : ℕ) : ℚ)) := by
      have h1 : 28 * (k : ℚ) - (j : ℚ) ≠ 0 := hden_j.ne'
      have h2 : 28 * (k : ℚ) - ((j + 1 : ℕ) : ℚ) ≠ 0 := hden_j1.ne'
      field_simp
    exact hmul.trans_eq hcancel

lemma exists_small_erased_member {S : Finset ℕ} {r : ℕ} (hc : 2 ≤ S.card) (hrS : r ∈ S)
    (hns : ¬ ((∀ z ∈ S.erase r, S.card + 2 ≤ z) ∧
      ∏ z ∈ S.erase r, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 1 - (S.card : ℚ)))) ≤ 28 / 27)) :
    ∃ z ∈ S.erase r, z < 28 * (S.card - 1) * (S.card + 2) := by
  by_contra hall
  have hall' : ∀ z ∈ S.erase r, 28 * (S.card - 1) * (S.card + 2) ≤ z :=
    fun z hz => Nat.not_lt.mp fun hlt => hall ⟨z, hz, hlt⟩
  apply hns
  have hce : (S.erase r).card = S.card - 1 := Finset.card_erase_of_mem hrS
  set k := (S.erase r).card
  have hk1 : 1 ≤ k := by omega
  have hsk : S.card = k + 1 := by omega
  refine ⟨fun z hz => by
    have h1 := hall' z hz
    rw [hsk, show k + 1 - 1 = k by omega] at h1
    rw [hsk]; nlinarith, ?_⟩
  set z0 : ℚ := 28 * (k : ℚ) * ((k : ℚ) + 3)
  have hk_q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
  have hprod : ∏ z ∈ S.erase r, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 1 - (S.card : ℚ)))) ≤
      ∏ _z ∈ S.erase r, ((z0 + 1) / (z0 - 2 - (k : ℚ))) := by
    apply Finset.prod_le_prod
    · intro z hz
      have hz_ge : z0 ≤ (z : ℚ) := by
        have h1 := hall' z hz
        rw [hsk, show k + 1 - 1 = k by omega, show k + 1 + 2 = k + 3 by omega] at h1
        dsimp [z0]; exact_mod_cast h1
      have hsc : (S.card : ℚ) = (k : ℚ) + 1 := by exact_mod_cast hsk
      rw [hsc]
      exact div_nonneg (by positivity) (mul_nonneg (by nlinarith) (by nlinarith))
    · intro z hz
      have hz_ge : z0 ≤ (z : ℚ) := by
        have h1 := hall' z hz
        rw [hsk, show k + 1 - 1 = k by omega, show k + 1 + 2 = k + 3 by omega] at h1
        dsimp [z0]; exact_mod_cast h1
      have hsc : (S.card : ℚ) = (k : ℚ) + 1 := by exact_mod_cast hsk
      rw [hsc]
      have hd1 : 0 < (z : ℚ) * ((z : ℚ) - 1 - ((k : ℚ) + 1)) := mul_pos (by nlinarith) (by nlinarith)
      have hd2 : 0 < z0 - 2 - (k : ℚ) := by nlinarith
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hz_ge) (by linarith : (0 : ℚ) ≤ (k : ℚ) + 3)]
  rw [Finset.prod_const] at hprod
  have hpow := pow_erased_z0_bound hk1 k (le_refl k)
  have hk_ne : (k : ℚ) ≠ 0 := by linarith
  have hfin : (28 * (k : ℚ)) / (28 * (k : ℚ) - (k : ℚ)) = 28 / 27 := by
    rw [show 28 * (k : ℚ) - (k : ℚ) = 27 * (k : ℚ) by ring, mul_div_mul_right _ _ hk_ne]
  exact hprod.trans (hpow.trans_eq hfin)

-- Section 3: Pure Analytic Elimination of 5 ∉ S for S.card = 2, and Pure 1 mod 3 Index

lemma one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

lemma geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

lemma quad_tail : ∀ (m : ℕ) (Q : Finset ℕ) (X : ℕ), Q.card = m → 4 ≤ X → (∀ q ∈ Q, X ≤ q + 1) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1) →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
  intro m
  induction m with
  | zero =>
    intro Q X hQ hX _ _
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ m ih =>
    intro Q X hcard hX hge hq4
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have hXq : X ≤ q + 1 := hge q hqQ
    have ih' := ih (Q.erase q) (4 * (q + 1)) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hq4 q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hq4 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    have hXq' : (X : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hXq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) *
            (3 * ((4 * (q + 1) : ℕ) : ℚ) / (3 * ((4 * (q + 1) : ℕ) : ℚ) - 8)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ 3 * ((q : ℚ) + 1) / (3 * ((q : ℚ) + 1) - 8) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

lemma quad_spacing {u : ℕ} (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
  intro q hq q' hq' hlt
  obtain ⟨h3, k, hk, he⟩ := hQ q hq
  obtain ⟨h3', k', hk', he'⟩ := hQ q' hq'
  have hkk : k < k' := by
    by_contra hcon
    have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
    omega
  by_cases h1 : k' = k + 1
  · subst h1
    rw [pow_succ] at he'
    have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
    omega
  · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
    have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
    omega

lemma fiber3 {u : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
  have hq4 := quad_spacing Q hQ
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  by_cases h1 : u % 3 = 1
  · have hge : ∀ q ∈ Q, 2 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨_, k, hk, he⟩ := hQ q hq
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have : 2 ^ 1 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    have h := quad_tail Q.card Q (2 * u) rfl (by omega) hge hq4
    rw [if_pos h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 4) ≠ 0 := by linarith
    have hB : (3 * ((2 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 4 / (3 * (u : ℚ) - 4) = 3 * (u : ℚ) / (3 * (u : ℚ) - 4) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]; ring
    rw [e, div_eq_div_iff hB hA]; push_cast; ring
  · have hge : ∀ q ∈ Q, 4 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨h3, k, hk, he⟩ := hQ q hq
      by_cases hk1 : k = 1
      · subst hk1; omega
      · have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
    have h := quad_tail Q.card Q (4 * u) rfl (by omega) hge hq4
    rw [if_neg h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 2) ≠ 0 := by linarith
    have hB : (3 * ((4 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 2 / (3 * (u : ℚ) - 2) = 3 * (u : ℚ) / (3 * (u : ℚ) - 2) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]; ring
    rw [e, div_eq_div_iff hB hA]; push_cast; ring

lemma xw_le {u c : ℕ} (hc : 2 ≤ c) (hu : c ≤ u) :
    (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      (4 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have huq : (c : ℚ) ≤ u := by exact_mod_cast hu
  have h1 : 4 / (3 * (u : ℚ) - 4) ≤ (4 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
    have e : (4 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) =
        4 * (c : ℚ) / ((3 * (c : ℚ) - 4) * u) := by field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  split_ifs
  · exact h1
  · refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma five_mem_of_card_two {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hc2 : S.card = 2) (hrS : r ∈ S) (hrbig : 65536 ≤ r)
    (h3 : n.factorization 3 = 1) (haodd : padicValNat 2 n % 2 = 1)
    (ha34 : 34 ≤ padicValNat 2 n)
    (hfree : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ r ∣ p + 1) :
    5 ∈ S := by
  by_contra h5
  have hn0 : n ≠ 0 := hn.2.ne'
  have her1 : (S.erase r).card = 1 := by
    have := Finset.card_erase_add_one hrS; omega
  obtain ⟨z, hzeq⟩ := Finset.card_eq_one.mp her1
  have hz_er : z ∈ S.erase r := hzeq ▸ Finset.mem_singleton_self z
  have hzr : z ≠ r := (Finset.mem_erase.mp hz_er).1
  have hzS : z ∈ S := (Finset.mem_erase.mp hz_er).2
  obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzS
  have hz3 : z ≠ 3 := by
    rintro rfl
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp hzsq
    omega
  have hz5 : z ≠ 5 := fun h => h5 (h ▸ hzS)
  have hz7 : 7 ≤ z := by
    by_contra! hlt
    interval_cases z <;> first | omega | norm_num at hzp
  have hbo := branch_odd hn hS h3 haodd
  have hs : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → n.factorization q = 1 := by
    intro q hq hq2 hqS
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpos := fact_pos hq
    by_contra hne
    exact hqS ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  have hMeq : (n.primeFactors.erase 2).filter (fun q => q ∈ S) = S := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · exact fun h => h.2
    · intro hqS
      obtain ⟨hqp, hq2, hqsq⟩ := (hS q).mp hqS
      exact ⟨⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, (dvd_pow_self q (by decide : 2 ≠ 0)).trans hqsq, hn0⟩⟩, hqS⟩
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) hs
  rw [hMeq, fact2_eq] at E
  let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S)
  let K := ∏ q ∈ S, q ^ n.factorization q
  let K' := ∏ q ∈ S, (1 + q ^ n.factorization q)
  change (2 ^ padicValNat 2 n + 1) * K' * ∏ p ∈ P, (p + 1) =
    2 ^ (padicValNat 2 n + 1) * K * ∏ p ∈ P, p at E
  have memP : ∀ p, p ∈ P ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    intro p; simp only [P, Finset.mem_filter, Finset.mem_erase]; tauto
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors ((memP p).mp hp).1, ((memP p).mp hp).2.1⟩
  have hPmod : ∀ p ∈ P, p = 3 ∨ p % 3 = 1 := by
    intro p hp
    obtain ⟨hppf, hp2, hpS⟩ := (memP p).mp hp
    have hpp := Nat.prime_of_mem_primeFactors hppf
    by_cases hp3 : p = 3
    · exact Or.inl hp3
    · right
      have hnot2 := hbo.2.1 p hppf hp2 (hs p hppf hp2 hpS)
      have hnot0 : p % 3 ≠ 0 := fun h0 =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := fun c hc hd => by
    obtain ⟨q, hq, hcq⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hc ((hS q).mp hq).1).mp (hc.dvd_of_dvd_pow hcq)]
  have hK0 : 0 < K := Finset.prod_pos fun q hq => pow_pos ((hS q).mp hq).1.pos _
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (4 / 3 : ℚ) else
    if x = 7 then (6228711 / 5000000 : ℚ) else
    if x = 13 then (2725061 / 2500000 : ℚ) else
    if x = 31 then (10534981 / 10000000 : ℚ) else
    if x = 37 then (5215891 / 5000000 : ℚ) else
    if x = 43 then (10266667 / 10000000 : ℚ) else
    if x = 61 then (5102881 / 5000000 : ℚ) else
    if x = 73 then (10157261 / 10000000 : ℚ) else
    if x = 103 then (2024331 / 2000000 : ℚ) else
    if x = 127 then (5049449 / 5000000 : ℚ) else
    if x = 151 then (5043179 / 5000000 : ℚ) else
    ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have standard : ∀ p : ℕ, p ∉ ({3,7,13,31,37,43,61,73,103,127,151} : Finset ℕ) →
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨n3,n7,n13,n31,n37,n43,n61,n73,n103,n127,n151⟩ := hp
    simp only [β, if_neg n3, if_neg n7, if_neg n13, if_neg n31, if_neg n37,
      if_neg n43, if_neg n61, if_neg n73, if_neg n103, if_neg n127, if_neg n151]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hm : p ∈ ({3,7,13,31,37,43,61,73,103,127,151} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · rw [standard p hm]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have finiteStep : ∀ c ∈ ({3,7,13,31,37,43,61,73,103,127,151} : Finset ℕ), ∀ p : Fin 1001,
      c ∣ p.val + 1 → (p.val = 3 ∨ p.val % 3 = 1) → p.val ≠ 2 → p.val.Prime →
      (1 + 1 / (c : ℚ)) * β p.val ≤ β c := by decide +kernel
  have far : ∀ c ∈ ({7,13,31,37,43,61,73,103,127,151} : Finset ℕ),
      (1 + 1 / (c : ℚ)) * (1002 / 1000) ≤ β c := by decide +kernel
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd _ hne
    have cm : c ∈ ({3,7,13,31,37,43,61,73,103,127,151} : Finset ℕ) := by
      by_contra h; exact hne (standard c h)
    by_cases ph : p ≤ 1000
    · exact finiteStep c cm ⟨p, Nat.lt_succ_of_le ph⟩ hd (hPmod p hp) (hP p hp).2 (hP p hp).1
    · have c3 : c ≠ 3 := by
        rintro rfl
        rcases hPmod p hp with rfl | hm1 <;> omega
      have cm' : c ∈ ({7,13,31,37,43,61,73,103,127,151} : Finset ℕ) :=
        (Finset.mem_insert.mp cm).resolve_left c3
      have lim := (hB p hp).2.trans (B_anti (a := 1001) (by decide) (by omega))
      have eq : (((1001 : ℕ) : ℚ) + 1) / (((1001 : ℕ) : ℚ) - 1) = 1002 / 1000 := by norm_num
      rw [eq] at lim
      exact (mul_le_mul_of_nonneg_left lim (by positivity)).trans (far c cm')
  obtain ⟨L, hLP, hLleaf, hpress⟩ := master_gen hP hK hK0 E β hB h4
  have hβ1 : ∀ q ∈ L, 1 ≤ β q := fun q hq =>
    (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / (q : ℚ))).trans (hB q (hLP hq)).1
  have hform : ∀ q ∈ L, 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * z ^ (q + 1).factorization z := by
    intro q hqL
    obtain ⟨hqpf, hq2, hqS⟩ := (memP q).mp (hLP hqL)
    have hqp := Nat.prime_of_mem_primeFactors hqpf
    have h2dvd : 2 ∣ q + 1 := by
      rcases hqp.eq_two_or_odd with h | h
      · exact absurd h hq2
      · omega
    have honlyz : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z := by
      intro c hc hc2 hcd
      have hcS := hLleaf q hqL c hc hc2 hcd
      have hcr : c ≠ r := fun heq => hfree q hqpf hq2 hqS (heq ▸ hcd)
      have hcer : c ∈ S.erase r := Finset.mem_erase.mpr ⟨hcr, hcS⟩
      rwa [hzeq, Finset.mem_singleton] at hcer
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q + 1 ≠ 0) honlyz
    have h2z : 2 ≠ z := by omega
    have hfk : (q + 1).factorization 2 = k := by
      rw [hkj, Nat.factorization_mul (by positivity) (pow_ne_zero _ hzp.ne_zero),
        Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd
          (fun hd => h2z ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hzp).mp (Nat.prime_two.dvd_of_dvd_pow hd))),
        add_zero]
    have hfz : (q + 1).factorization z = j := by
      rw [hkj, Nat.factorization_mul (by positivity) (pow_ne_zero _ hzp.ne_zero),
        Finsupp.add_apply, Nat.factorization_pow_self hzp,
        Nat.factorization_eq_zero_of_not_dvd
          (fun hd => h2z.symm ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp (hzp.dvd_of_dvd_pow hd))),
        zero_add]
    exact ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) h2dvd, by rw [hfk, hfz, ← hkj]⟩
  let L0 := L.filter (fun q => (q + 1).factorization z = 0)
  let Lpos := L.filter (fun q => ¬ (q + 1).factorization z = 0)
  let L1 := Lpos.filter (fun q => (q + 1).factorization z = 1)
  let L2 := Lpos.filter (fun q => ¬ (q + 1).factorization z = 1)
  have hq_mod3 : ∀ q ∈ Lpos, (q + 1) % 3 = 2 := by
    intro q hqp
    obtain ⟨hqL, hne0⟩ := Finset.mem_filter.mp hqp
    have hq3 : q ≠ 3 := by
      rintro rfl
      apply hne0
      have h4eq : (3 + 1 : ℕ) = 2 ^ 2 := by decide
      rw [h4eq]
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun hd => (by omega : z ≠ 2) ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp (hzp.dvd_of_dvd_pow hd)))
    have hm1 := (hPmod q (hLP hqL)).resolve_left hq3
    omega
  -- Bound L0
  let β0 : ℕ → ℚ := fun x => if z = 7 ∧ x = 7 then 1 else β x
  have hL0_eq : ∏ q ∈ L0, β q = ∏ q ∈ L0, β0 q := by
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hqL, _⟩ := Finset.mem_filter.mp hq
    have hqS := ((memP q).mp (hLP hqL)).2.2
    dsimp only [β0]
    split_ifs with h
    · exfalso; exact hqS (h.2 ▸ h.1 ▸ hzS)
    · rfl
  have hL0_bound : ∏ q ∈ L0, β q ≤ (β0 3 * β0 7 * β0 31 * β0 127) * (2048 / 2047) := by
    rw [hL0_eq]
    refine mersenne_bound β0 L0
      (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => by
        obtain ⟨hqL, hz0⟩ := Finset.mem_filter.mp hq
        have hf := (hform q hqL).2
        rw [hz0, pow_zero, mul_one] at hf
        exact ⟨_, hf⟩)
      (fun q hq => by
        obtain ⟨hqL, _⟩ := Finset.mem_filter.mp hq
        dsimp only [β0]
        split_ifs with h
        · rw [h.2]; norm_num
        · exact ⟨lt_of_lt_of_le zero_lt_one (hβ1 q hqL), (hB q (hLP hqL)).2⟩)
      (by
        dsimp only [β0, β]
        by_cases h : z = 7 <;> simp [h] <;> norm_num)
  -- Bound L1
  let f1 : ℚ := 1 + (if z % 3 = 1 then 4 / (3 * (z : ℚ) - 4) else 2 / (3 * (z : ℚ) - 2))
  have hL1_bound : ∏ q ∈ L1, β q ≤ f1 := by
    refine (Finset.prod_le_prod
      (fun q hq => zero_le_one.trans (hβ1 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq => (hB q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).2)).trans ?_
    exact fiber3 (by omega : 3 ≤ z) L1 (fun q hq => by
      obtain ⟨hqp, hj1⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, _⟩ := Finset.mem_filter.mp hqp
      obtain ⟨hk1, hfeq⟩ := hform q hqL
      rw [hj1, pow_one] at hfeq
      exact ⟨hq_mod3 q hqp, _, hk1, hfeq⟩)
  -- Bound L2
  let T2 : ℚ := 4 * (z : ℚ) / ((3 * (z : ℚ) ^ 2 - 4) * ((z : ℚ) - 1))
  have hzq7 : (7 : ℚ) ≤ z := by exact_mod_cast hz7
  have hT2_lt1 : T2 < 1 := by
    dsimp only [T2]
    rw [div_lt_one (by nlinarith)]
    nlinarith
  have hL2_bound : ∏ q ∈ L2, β q ≤ 1 / (1 - T2) := by
    let J2 := L2.image (fun q => (q + 1).factorization z)
    have hmaps : ∀ q ∈ L2, (q + 1).factorization z ∈ J2 := fun q hq => Finset.mem_image_of_mem _ hq
    let c2 : ℚ := 4 * ((z ^ 2 : ℕ) : ℚ) / (3 * ((z ^ 2 : ℕ) : ℚ) - 4)
    let W2 : ℕ → ℚ := fun j => c2 * (1 / (z : ℚ)) ^ j
    have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; push_cast; exact div_nonneg (by nlinarith) (by nlinarith)
    have hW2_nn : ∀ j ∈ J2, 0 ≤ W2 j := fun j _ => mul_nonneg hc2_nn (pow_nonneg (by positivity) _)
    have hstep_B : ∏ q ∈ L2, β q ≤ ∏ q ∈ L2, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun q hq => zero_le_one.trans (hβ1 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
        (fun q hq => (hB q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).2)
    have hfib : ∀ j ∈ J2,
        ∏ q ∈ L2.filter (fun q => (q + 1).factorization z = j), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
          1 + W2 j := by
      intro j hj
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hqp0, hjne1⟩ := Finset.mem_filter.mp hq0
      obtain ⟨_, hjne0⟩ := Finset.mem_filter.mp hqp0
      set j0 := (q0 + 1).factorization z
      have hj2 : 2 ≤ j0 := by omega
      have hzj : z ^ 2 ≤ z ^ j0 := Nat.pow_le_pow_right hzp.pos hj2
      have hf3 := fiber3 (u := z ^ j0) (by nlinarith : 3 ≤ z ^ j0)
        (L2.filter (fun q => (q + 1).factorization z = j0))
        (fun q hq => by
          obtain ⟨hqL2, hqj⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqp, _⟩ := Finset.mem_filter.mp hqL2
          obtain ⟨hqL, _⟩ := Finset.mem_filter.mp hqp
          obtain ⟨hk1, hfeq⟩ := hform q hqL
          rw [hqj] at hfeq
          exact ⟨hq_mod3 q hqp, _, hk1, hfeq⟩)
      have hxw := xw_le (u := z ^ j0) (c := z ^ 2) (by nlinarith) hzj
      have hinv : (1 / ((z ^ j0 : ℕ) : ℚ)) = (1 / (z : ℚ)) ^ j0 := by
        push_cast; rw [one_div_pow]
      rw [hinv] at hxw
      exact hf3.trans (add_le_add_right hxw 1)
    have hprod_W : ∏ j ∈ J2, (1 + W2 j) ≤ 1 / (1 - T2) := by
      have hsum_J2 : ∑ j ∈ J2, (1 / (z : ℚ)) ^ j ≤ (1 / (z : ℚ)) ^ 2 * ((z : ℚ) / ((z : ℚ) - 1)) := by
        let J0 := J2.image (fun j => j - 2)
        have hinj : ∀ a ∈ J2, ∀ b ∈ J2, a - 2 = b - 2 → a = b := by
          intro a ha b hb hab
          obtain ⟨qa, hqa, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨qb, hqb, rfl⟩ := Finset.mem_image.mp hb
          have ha0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hqa).1).2
          have ha1 := (Finset.mem_filter.mp hqa).2
          have hb0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hqb).1).2
          have hb1 := (Finset.mem_filter.mp hqb).2
          omega
        have hrew : ∑ j ∈ J2, (1 / (z : ℚ)) ^ j =
            (1 / (z : ℚ)) ^ 2 * ∑ t ∈ J0, (1 / (z : ℚ)) ^ t := by
          dsimp only [J0]
          rw [Finset.sum_image hinj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
          have h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq0).1).2
          have h1 := (Finset.mem_filter.mp hq0).2
          have hjeq : (q0 + 1).factorization z = ((q0 + 1).factorization z - 2) + 2 := by omega
          conv_lhs => rw [hjeq, pow_add]
          ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (geom_inv_le hzp.two_le J0) (by positivity)
      have hsum_W : ∑ j ∈ J2, W2 j ≤ T2 := by
        dsimp only [W2]
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left hsum_J2 hc2_nn).trans (le_of_eq ?_)
        dsimp only [c2, T2]
        push_cast
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        have hz34 : 3 * (z : ℚ) ^ 2 - 4 ≠ 0 := by nlinarith
        field_simp
      have hos := one_sub_sum_mul_prod_le J2 W2 hW2_nn
      have hPnn : 0 ≤ ∏ j ∈ J2, (1 + W2 j) := Finset.prod_nonneg fun j hj => by linarith [hW2_nn j hj]
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hsum_W hPnn]
    have hfib_prod := Finset.prod_le_prod (s := J2) (fun j _ => Finset.prod_nonneg fun q hq => by
      have hqL := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
      have hq2 := (hP q (hLP hqL)).1.two_le
      have hqq : (2 : ℚ) ≤ q := by exact_mod_cast hq2
      exact div_nonneg (by linarith) (by linarith)) hfib
    rw [Finset.prod_fiberwise_of_maps_to hmaps] at hfib_prod
    exact hstep_B.trans (hfib_prod.trans hprod_W)
  -- Combine L = L0 ∪ L1 ∪ L2
  have hprodL : ∏ q ∈ L, β q ≤
      ((β0 3 * β0 7 * β0 31 * β0 127) * (2048 / 2047)) * f1 * (1 / (1 - T2)) := by
    have hs1 := Finset.prod_filter_mul_prod_filter_not L (fun q => (q + 1).factorization z = 0) β
    have hs2 := Finset.prod_filter_mul_prod_filter_not Lpos (fun q => (q + 1).factorization z = 1) β
    rw [← hs1]
    have hf1_nn : 0 ≤ f1 := by dsimp only [f1]; split_ifs <;> exact add_nonneg zero_le_one (div_nonneg (by norm_num) (by linarith))
    have hLpos_bound : ∏ q ∈ Lpos, β q ≤ f1 * (1 / (1 - T2)) := by
      rw [← hs2]
      exact mul_le_mul hL1_bound hL2_bound
        (Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ1 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
        hf1_nn
    rw [mul_assoc]
    exact mul_le_mul hL0_bound hLpos_bound
      (Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ1 q (Finset.mem_filter.mp hq).1))
      (by dsimp only [β0, β]; by_cases h : z = 7 <;> simp [h] <;> norm_num)
  -- Kernel ratio for S = {r, z}
  have hratio : (K' : ℚ) / K ≤ (1 + 1 / (65536 : ℚ) ^ 2) * (1 + 1 / (z : ℚ) ^ 2) := by
    dsimp only [K, K']
    push_cast
    rw [← Finset.prod_div_distrib]
    have hstep1 : ∏ q ∈ S, ((1 + (q : ℚ) ^ n.factorization q) / (q : ℚ) ^ n.factorization q) ≤
        ∏ q ∈ S, (1 + 1 / (q : ℚ) ^ 2) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) (fun q hq => ?_)
      obtain ⟨hqp, _, hqsq⟩ := (hS q).mp hq
      have hfac : 2 ≤ n.factorization q := (hqp.pow_dvd_iff_le_factorization hn0).mp hqsq
      have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hqp.one_lt.le
      have hpow : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ n.factorization q := pow_le_pow_right₀ hq1 hfac
      have hpos : (0 : ℚ) < (q : ℚ) ^ n.factorization q := by positivity
      have hrew : (1 + (q : ℚ) ^ n.factorization q) / (q : ℚ) ^ n.factorization q =
          1 + 1 / (q : ℚ) ^ n.factorization q := by field_simp; ring
      rw [hrew]
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (q : ℚ) ^ 2) hpow]
    rw [← Finset.mul_prod_erase S (fun q => (1 + 1 / (q : ℚ) ^ 2)) hrS, hzeq, Finset.prod_singleton] at hstep1
    refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity : (0 : ℚ) ≤ 1 + 1 / (z : ℚ) ^ 2))
    have hrq : (65536 : ℚ) ≤ r := by exact_mod_cast hrbig
    have hrpow : (65536 : ℚ) ^ 2 ≤ (r : ℚ) ^ 2 := by nlinarith
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 65536 ^ 2) hrpow]
  have hbin : 1 + 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 + 1 / (2 : ℚ) ^ 34 := by
    have h2' : (2 : ℚ) ^ 34 ≤ (2 : ℚ) ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) ha34
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 34) h2']
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hX0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hfull : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 34) * ((1 + 1 / (65536 : ℚ) ^ 2) * (1 + 1 / (z : ℚ) ^ 2)) *
      (((β0 3 * β0 7 * β0 31 * β0 127) * (2048 / 2047)) * f1 * (1 / (1 - T2))) := by
    calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * ((K' : ℚ) / K) * ∏ q ∈ L, β q := hpress
      _ ≤ (1 + 1 / (2 : ℚ) ^ 34) * ((K' : ℚ) / K) *
          (((β0 3 * β0 7 * β0 31 * β0 127) * (2048 / 2047)) * f1 * (1 / (1 - T2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hbin hX0) hprodL
            (Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ1 q hq))
            (mul_nonneg (by positivity) hX0)
      _ ≤ _ := by
          have hnnR : 0 ≤ ((β0 3 * β0 7 * β0 31 * β0 127) * (2048 / 2047)) * f1 * (1 / (1 - T2)) := by
            have hf1_nn : 0 ≤ f1 := by
              dsimp only [f1]; split_ifs <;> exact add_nonneg zero_le_one (div_nonneg (by norm_num) (by linarith))
            have hT2_pos : 0 ≤ 1 / (1 - T2) := div_nonneg zero_le_one (by linarith)
            have hM_nn : 0 ≤ (β0 3 * β0 7 * β0 31 * β0 127) * (2048 / 2047) := by
              dsimp only [β0, β]; by_cases h : z = 7 <;> simp [h] <;> norm_num
            exact mul_nonneg (mul_nonneg hM_nn hf1_nn) hT2_pos
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hnnR
  -- Four arithmetic cases: z = 7, z = 11, z = 13, 17 ≤ z
  have hzcases : z = 7 ∨ z = 11 ∨ z = 13 ∨ 17 ≤ z := by
    by_contra! hlt
    obtain ⟨h1, h2, h3', h4'⟩ := hlt
    interval_cases z <;> first | omega | norm_num at hzp
  rcases hzcases with rfl | rfl | rfl | hz17
  · dsimp only [β0, β, f1, T2] at hfull; norm_num at hfull
  · dsimp only [β0, β, f1, T2] at hfull; norm_num at hfull
  · dsimp only [β0, β, f1, T2] at hfull; norm_num at hfull
  · have hzne7 : z ≠ 7 := by omega
    have hzq17 : (17 : ℚ) ≤ z := by exact_mod_cast hz17
    have hb0 : (β0 3 * β0 7 * β0 31 * β0 127) * (2048 / 2047) =
        (4 / 3 * (6228711 / 5000000) * (10534981 / 10000000) * (5049449 / 5000000)) * (2048 / 2047) := by
      dsimp only [β0, β]; simp [hzne7]
    have hk17 : 1 + 1 / (z : ℚ) ^ 2 ≤ 1 + 1 / (17 : ℚ) ^ 2 := by
      have : (17 : ℚ) ^ 2 ≤ (z : ℚ) ^ 2 := by nlinarith
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 17 ^ 2) this]
    have hf17 : f1 ≤ 1 + 4 / (3 * (17 : ℚ) - 4) := by
      dsimp only [f1]
      split_ifs
      · have : 4 / (3 * (z : ℚ) - 4) ≤ 4 / (3 * (17 : ℚ) - 4) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      · have : 2 / (3 * (z : ℚ) - 2) ≤ 4 / (3 * (17 : ℚ) - 4) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
    have hT17 : T2 ≤ 4 * (17 : ℚ) / ((3 * (17 : ℚ) ^ 2 - 4) * ((17 : ℚ) - 1)) := by
      dsimp only [T2]
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith [sq_nonneg ((z : ℚ) - 17)]
    have hinv17 : 1 / (1 - T2) ≤ 1 / (1 - 4 * (17 : ℚ) / ((3 * (17 : ℚ) ^ 2 - 4) * ((17 : ℚ) - 1))) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hf1_nn : 0 ≤ f1 := by
      dsimp only [f1]; split_ifs <;> exact add_nonneg zero_le_one (div_nonneg (by norm_num) (by linarith))
    rw [hb0] at hfull
    have hstep : (1 + 1 / (2 : ℚ) ^ 34) * ((1 + 1 / (65536 : ℚ) ^ 2) * (1 + 1 / (z : ℚ) ^ 2)) *
        (((4 / 3 * (6228711 / 5000000) * (10534981 / 10000000) * (5049449 / 5000000)) * (2048 / 2047)) *
          f1 * (1 / (1 - T2))) ≤
        (1 + 1 / (2 : ℚ) ^ 34) * ((1 + 1 / (65536 : ℚ) ^ 2) * (1 + 1 / (17 : ℚ) ^ 2)) *
        (((4 / 3 * (6228711 / 5000000) * (10534981 / 10000000) * (5049449 / 5000000)) * (2048 / 2047)) *
          (1 + 4 / (3 * (17 : ℚ) - 4)) *
          (1 / (1 - 4 * (17 : ℚ) / ((3 * (17 : ℚ) ^ 2 - 4) * ((17 : ℚ) - 1))))) := by
      gcongr
    have hfin := hfull.trans hstep
    norm_num at hfin

-- Section 3B: Pure 1 mod 3 Binary Index & Wieferich Congruences when S = {5, r}

lemma five_not_dvd_two_pow_add_one {a : ℕ} (ha : a % 2 = 1) : ¬ 5 ∣ 2 ^ a + 1 := by
  have h4 : 2 ^ 4 ≡ 1 [MOD 5] := by decide
  have hc : 2 ^ a ≡ 2 ^ (a % 4) [MOD 5] := calc
    2 ^ a = 2 ^ (a % 4) * (2 ^ 4) ^ (a / 4) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (a % 4) * 1 ^ (a / 4) [MOD 5] := Nat.ModEq.mul_left _ (h4.pow _)
    _ = _ := by simp
  rw [Nat.dvd_iff_mod_eq_zero, show (2 ^ a + 1) % 5 = (2 ^ (a % 4) + 1) % 5 from hc.add_right 1]
  rcases (show a % 4 = 1 ∨ a % 4 = 3 by omega) with h | h <;> rw [h] <;> decide

lemma card_two_index_props {n r p j : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hc2 : S.card = 2) (hrS : r ∈ S) (h5S : 5 ∈ S) (hrbig : 65536 ≤ r)
    (h3 : n.factorization 3 = 1) (haodd : padicValNat 2 n % 2 = 1)
    (_hp : p.Prime) (hp3 : p % 3 = 1)
    (hord : orderOf (-2 : ZMod r) = p ^ (j + 1)) :
    S = {5, r} ∧ Even (n.factorization 5) ∧ padicValNat 2 n % 6 = 1 ∧
      (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 1) := by
  have hr5 : 5 ≠ r := by omega
  have hsub : ({5, r} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h5S
    · exact (Finset.mem_singleton.mp hx) ▸ hrS
  have hSeq : S = {5, r} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hc2, Finset.card_pair hr5])).symm
  have hbo := branch_odd hn hS h3 haodd
  have hev5 : Even (n.factorization 5) := Nat.even_iff.mpr (hbo.2.2.1 5 h5S (by decide))
  have hall1 : ∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 1 := by
    intro d hd hda
    have hd3_ne0 : d % 3 ≠ 0 := fun h0 => by
      have hd3eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hd).mp (Nat.dvd_of_mod_eq_zero h0)
      exact hbo.1 (Nat.mod_eq_zero_of_dvd (hd3eq ▸ hda))
    by_contra hne1
    have hd3_eq2 : d % 3 = 2 := by omega
    obtain ⟨w, hwS, _, hwseed, hword⟩ :=
      primitiveWitness (k := 0) hn hS hbo.2.1 (Nat.odd_iff.mpr haodd) hd hd3_eq2 (by simpa using hda)
    rw [pow_one] at hword
    rw [hSeq] at hwS
    rcases Finset.mem_insert.mp hwS with rfl | hwr
    · exact five_not_dvd_two_pow_add_one haodd hwseed
    · rw [Finset.mem_singleton.mp hwr] at hword
      have hdeq : d = p ^ (j + 1) := hword.symm.trans hord
      have hm1 : p ^ (j + 1) % 3 = 1 := pmod_one hp3
      omega
  have ha6 : padicValNat 2 n % 6 = 1 := by
    have ha3_ne0 := hbo.1
    have ha3_ne2 : padicValNat 2 n % 3 ≠ 2 := by
      intro hm2
      obtain ⟨d, hd, hda, hd3⟩ := exists_prime_mod3 _ hm2
      have := hall1 d hd hda
      omega
    omega
  exact ⟨hSeq, hev5, ha6, hall1⟩

lemma wieferich_props {r p j : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hp : p.Prime) (hp3 : p % 3 = 1)
    (hmr : p ^ (j + 1) ∣ r - 1)
    (hc : 2 ≤ (2 ^ (r - 1) - 1).factorization r) :
    2 ^ (r - 1) ≡ 1 [MOD r ^ 2] ∧ 2 * p ^ (j + 1) ∣ r - 1 ∧
      (r % 3 = 1 → 6 * p ^ (j + 1) ∣ r - 1) := by
  have hr1 := hr.one_lt
  have hd : r ^ 2 ∣ 2 ^ (r - 1) - 1 :=
    (hr.pow_dvd_iff_le_factorization (by have : 1 < 2 ^ (r - 1) := Nat.one_lt_pow (by omega) (by decide); omega)).mpr hc
  have hmod : 2 ^ (r - 1) ≡ 1 [MOD r ^ 2] :=
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hd).symm
  have hrodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  have hpodd := hp.odd_of_ne_two (by omega)
  have hcop2 : Nat.Coprime 2 (p ^ (j + 1)) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (hpodd.pow).not_two_dvd_nat
  have h2m : 2 * p ^ (j + 1) ∣ r - 1 :=
    hcop2.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ r - 1) hmr
  refine ⟨hmod, h2m, fun hr3 => ?_⟩
  have hcop6 : Nat.Coprime 6 p := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hdiv
    rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hdiv) with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h; omega
  exact (hcop6.pow_right (j + 1)).mul_dvd_of_dvd_of_dvd (by omega : 6 ∣ r - 1) hmr

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2
  refine ⟨max (max A1 A2) A3, ?_⟩
  intro n hn S hS hsize hbad h3 ha r hroot p j hp hp3 ho a m e c T hma hmr _hrm he hthresh hper
  rintro ⟨hrS, hT0, hc2, hrbig, hsq, hmra⟩
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hroot
  have hr2 : r ≠ 2 := ((hS r).mp hrS).2.1
  have hm127 : 127 ≤ m := order_ge_127 hr hrbig hp hp3 ho hsq
  have ha0 : 0 < a := by change 0 < padicValNat 2 n; omega
  have hm_le_a : m ≤ a := Nat.le_of_dvd ha0 hma
  have ha34 : 34 ≤ a := le_trans (by decide : 34 ≤ 127) (le_trans hm127 hm_le_a)
  obtain ⟨hfree1, hfree2⟩ := odd_source_free hn hS hr hT0
  obtain ⟨hw_mod, hw_2m, hw_6m⟩ := wieferich_props hr hr2 hp hp3 hmr hc2
  have hre_a : r ^ e ∣ 2 ^ a + 1 := by
    have h0 := (hthresh 0).mpr (by omega : T ≤ 0)
    simpa using h0
  rcases eq_or_lt_of_le hsize with hc_eq2 | hc3
  · have hc2_card : S.card = 2 := hc_eq2.symm
    have h5S : 5 ∈ S := five_mem_of_card_two hn hS hc2_card hrS hrbig h3 ha ha34 hfree2
    obtain ⟨hSeq, hev5, ha6, hall1⟩ :=
      card_two_index_props hn hS hc2_card hrS h5S hrbig h3 ha hp hp3 ho
    by_cases hra : r ∣ a
    · have hr3 : r % 3 = 1 := hall1 r hr hra
      have h6m : 6 * m ∣ r - 1 := hw_6m hr3
      have har1 : 1 ≤ a.factorization r := hr.factorization_pos_of_dvd (by omega) hra
      have he3 : 3 ≤ e := by omega
      have he_eq : e = c + a.factorization r := by omega
      have hmr_dvd : m * r ∣ a := by
        have h1 : r ^ 1 ∣ r ^ (e - c) := Nat.pow_dvd_pow r (by omega : 1 ≤ e - c)
        rw [pow_one] at h1
        exact (Nat.mul_dvd_mul_left m h1).trans hmra
      have hord_e : orderOf (-2 : ZMod (r ^ e)) = m * r ^ (a.factorization r) := by
        simpa [hT0] using hper
      have hbound := hA2 n hn S hS h3 ha6 r hroot p j hp hp3 ho
        hSeq hev5 hall1 hfree1 hfree2 hm127 hra hr3 h6m hrbig
        hc2 he3 he_eq hma hmr_dvd hmra hw_mod hsq hre_a hord_e
      exact hbound.trans ((le_max_right A1 A2).trans (le_max_left _ _))
    · have har0 : a.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hra
      have hec : e = c := by omega
      have hord_e : orderOf (-2 : ZMod (r ^ e)) = m := by
        simpa [har0, hT0] using hper
      have hmo : Odd m := (hp.odd_of_ne_two (by omega)).pow
      have hpow_re : (-(2 : ZMod (r ^ e))) ^ m = 1 :=
        hord_e ▸ pow_orderOf_eq_one (-(2 : ZMod (r ^ e)))
      rw [hmo.neg_pow] at hpow_re
      have hre_m : r ^ e ∣ 2 ^ m + 1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        linear_combination -hpow_re
      have hbound := hA1 n hn S hS h3 ha6 r hroot p j hp hp3 ho
        hSeq hev5 hall1 hfree1 hfree2 hm127 hma hw_2m hrbig
        hc2 hec hra hw_mod hre_m hre_a hord_e
      exact hbound.trans ((le_max_left A1 A2).trans (le_max_left _ _))
  · have hns := erased_not_sparse hn hS hsize hrS hrbig h3 ha ha34 hfree2
    have hsmall := exists_small_erased_member hsize hrS hns
    have he_eq : e = c + a.factorization r := by omega
    have hord_e : orderOf (-2 : ZMod (r ^ e)) = m * r ^ (a.factorization r) := by
      simpa [hT0] using hper
    have hbound := hA3 n hn S hS hc3 hbad h3 ha r hroot p j hp hp3 ho
      hrS hfree1 hfree2 hns hsmall hm127 hma hw_2m hrbig
      hc2 he_eq hmra hw_mod hsq hre_a hord_e
    exact hbound.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R2
