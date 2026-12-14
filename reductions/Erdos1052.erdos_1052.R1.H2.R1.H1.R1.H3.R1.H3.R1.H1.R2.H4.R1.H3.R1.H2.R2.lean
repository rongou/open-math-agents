import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H3.R1.H2
-- Credit: @zimmmo
--
-- Notation: n unitary perfect, a = padicValNat 2 n, S the set of repeated odd primes of n, q the
-- only simple prime that is 2 mod 3 (it supplies the single factor 3 of n).
--
-- This widens the dense band above 56/55 of the parent, with pressure_bound of the parent and more
-- reduced Graham weights, exactly as in the reduction R2 of the sibling step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H1.R1.H2 (pull request 100808).
-- It uses the weights 64/51 at 7 and 56/51 at 13 of note 395896 on that sibling step (pull
-- request 98318).
-- It adds:
--   * a reduced weight at q itself: a simple parent p of q is odd and 1 mod 3, so p + 1 = q * k
--     with k at least 4, and the weight 2(q+1)/(2q-1) is admissible at q;
--   * 248/243 at 61 (simple parents: q at least 365, or 121 mod 366 and not 121, so at least 487);
--   * 256/243 at 31 (simple parents: q at least 185, or 61, or 61 mod 186 and not 247, so at
--     least 433);
--   * 512/507 at 127 (simple parents: q at least 761, or 253 mod 762 and not 253, so at least
--     1015).
-- With C = 1025/1024 * 2048/2047 * (4/3)(64/51)(256/243)(512/507) = 1.78271 the balance forces
--   2 <= C * (2(q+1)/(2q-1)) * product, hence a <= 9 whenever
--     q >= 23  and product <= 21/20   (C * 16/15 * 21/20 < 2),
--     q >= 47  and product <= 13/12   (C * 32/31 * 13/12 < 2),
--     q >= 113 and product <= 21/19   (C * 76/75 * 21/19 < 2).
-- PROVED BELOW, no hypothesis needed: dense_core, and the three bands in main.
--
-- H1 (OPEN): q below 23 (then q is 5 or 11; the weight method does not reach these).
-- H2 (OPEN): q from 23 to 46 and product above 21/20.
-- H3 (OPEN): q from 47 to 112 and product above 13/12.
-- H4 (OPEN): q at least 113 and product above 21/19.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R2

theorem np25 : ¬ Nat.Prime 25 := by norm_num
theorem np55 : ¬ Nat.Prime 55 := by norm_num
theorem np121 : ¬ Nat.Prime 121 := by norm_num
theorem np247 : ¬ Nat.Prime 247 := by norm_num
theorem np253 : ¬ Nat.Prime 253 := by norm_num

/-- A parent of 7 that is odd, 1 mod 3 and not 13 is at least 97. -/
theorem par7 {p : ℕ} (hd : 7 ∣ p + 1) (ho : p % 2 = 1) (h3 : p % 3 = 1) (ha : ¬ p = 13)
    (hb : p ≠ 55) : 97 ≤ p := by omega

/-- A parent of 13 that is odd and 1 mod 3 is at least 103. -/
theorem par13 {p : ℕ} (hd : 13 ∣ p + 1) (ho : p % 2 = 1) (h3 : p % 3 = 1) (ha : p ≠ 25) :
    103 ≤ p := by omega

/-- A parent of 31 that is odd, 1 mod 3 and not 61 is at least 433. -/
theorem par31 {p : ℕ} (hd : 31 ∣ p + 1) (ho : p % 2 = 1) (h3 : p % 3 = 1) (ha : ¬ p = 61)
    (hb : p ≠ 247) : 433 ≤ p := by omega

/-- A parent of 61 that is odd and 1 mod 3 is at least 487. -/
theorem par61 {p : ℕ} (hd : 61 ∣ p + 1) (ho : p % 2 = 1) (h3 : p % 3 = 1) (ha : p ≠ 121) :
    487 ≤ p := by
  obtain ⟨k, hk⟩ := hd
  by_contra hlt
  have hk7 : k ≤ 7 := by omega
  interval_cases k <;> omega

/-- A parent of 127 that is odd and 1 mod 3 is at least 1015. -/
theorem par127 {p : ℕ} (hd : 127 ∣ p + 1) (ho : p % 2 = 1) (h3 : p % 3 = 1) (ha : p ≠ 253) :
    1015 ≤ p := by omega

theorem src13 {q : ℕ} (hd : 13 ∣ q + 1) (ho : q % 2 = 1) (h3 : q % 3 = 2) : 77 ≤ q := by omega
theorem src31 {q : ℕ} (hd : 31 ∣ q + 1) (ho : q % 2 = 1) (h3 : q % 3 = 2) : 185 ≤ q := by omega
theorem src61 {q : ℕ} (hd : 61 ∣ q + 1) (ho : q % 2 = 1) (h3 : q % 3 = 2) : 365 ≤ q := by
  obtain ⟨k, hk⟩ := hd
  by_contra hlt
  have hk5 : k ≤ 5 := by omega
  interval_cases k <;> omega
theorem src127 {q : ℕ} (hd : 127 ∣ q + 1) (ho : q % 2 = 1) (h3 : q % 3 = 2) : 761 ≤ q := by omega

/-- A simple parent p of q, odd and 1 mod 3 while q is odd and 2 mod 3, has p + 1 at least 4 q. -/
theorem parq {p q : ℕ} (hd : q ∣ p + 1) (hpo : p % 2 = 1) (hp3 : p % 3 = 1) (hqo : q % 2 = 1)
    (hq3 : q % 3 = 2) : 4 * q ≤ p + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have hk3 : k ≤ 3 := by omega
    interval_cases k <;> omega
  rw [hk, mul_comm 4 q]
  exact Nat.mul_le_mul_left q hk4

set_option maxHeartbeats 4000000 in
/-- Pressure bound with reduced weights at q, 3, 7, 13, 31, 61 and 127. Here q is the only simple
prime that is 2 mod 3, w0 bounds the weight of q and L0 bounds the product over S. -/
theorem dense_core {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hq23 : 23 ≤ q) (hqp : q.Prime) (hq3 : q % 3 = 2)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (w0 L0 : ℚ)
    (hw0 : 2 * ((q : ℚ) + 1) / (2 * (q : ℚ) - 1) ≤ w0)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ L0)
    (hfin : 1025 / 1024 * (4 / 3 * (64 / 51) * (256 / 243) * (512 / 507) * (2048 / 2047)) *
      (L0 * w0) < 2) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos : 0 < n.factorization r :=
      hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have hqodd : q % 2 = 1 := by
    rcases hqp.eq_two_or_odd with he | ho
    · omega
    · exact ho
  obtain ⟨w, hw⟩ : ∃ w : ℚ, w = 2 * ((q : ℚ) + 1) / (2 * (q : ℚ) - 1) := ⟨_, rfl⟩
  have hq1 : (23 : ℚ) ≤ q := by exact_mod_cast hq23
  have hq0 : (q : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have h2q1 : 2 * (q : ℚ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hw1 : w ≤ 16 / 15 := by
    rw [hw, div_le_iff₀ (by linarith)]
    linarith
  have hw0' : 1 ≤ w := by
    rw [hw, le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * w else
      if p = 7 then 64 / 51 else if p = 13 then 56 / 51 else if p = 31 then 256 / 243 else
      if p = 61 then 248 / 243 else if p = 127 then 512 / 507 else if p = q then w else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * w := by rw [hβ, if_pos rfl]
  have b7 : β 7 = 64 / 51 := by
    rw [hβ, if_neg (by decide : (7 : ℕ) ≠ 3), if_pos rfl]
  have b13 : β 13 = 56 / 51 := by
    rw [hβ, if_neg (by decide : (13 : ℕ) ≠ 3), if_neg (by decide : (13 : ℕ) ≠ 7), if_pos rfl]
  have b31 : β 31 = 256 / 243 := by
    rw [hβ, if_neg (by decide : (31 : ℕ) ≠ 3), if_neg (by decide : (31 : ℕ) ≠ 7),
      if_neg (by decide : (31 : ℕ) ≠ 13), if_pos rfl]
  have b61 : β 61 = 248 / 243 := by
    rw [hβ, if_neg (by decide : (61 : ℕ) ≠ 3), if_neg (by decide : (61 : ℕ) ≠ 7),
      if_neg (by decide : (61 : ℕ) ≠ 13), if_neg (by decide : (61 : ℕ) ≠ 31), if_pos rfl]
  have b127 : β 127 = 512 / 507 := by
    rw [hβ, if_neg (by decide : (127 : ℕ) ≠ 3), if_neg (by decide : (127 : ℕ) ≠ 7),
      if_neg (by decide : (127 : ℕ) ≠ 13), if_neg (by decide : (127 : ℕ) ≠ 31),
      if_neg (by decide : (127 : ℕ) ≠ 61), if_pos rfl]
  have bq : β q = w := by
    rw [hβ, if_neg (by omega : q ≠ 3), if_neg (by omega : q ≠ 7), if_neg (by omega : q ≠ 13),
      if_neg (by omega : q ≠ 31), if_neg (by omega : q ≠ 61), if_neg (by omega : q ≠ 127),
      if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ 7 → p ≠ 13 → p ≠ 31 → p ≠ 61 → p ≠ 127 → p ≠ q →
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h3 h7 h13 h31 h61 h127 hpq => by
      rw [hβ, if_neg h3, if_neg h7, if_neg h13, if_neg h31, if_neg h61, if_neg h127, if_neg hpq]
  have hB : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S →
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp _ _
    by_cases h3 : p = 3
    · rw [h3, b3]
      constructor
      · norm_num
        linarith
      · norm_num
        linarith
    by_cases h7 : p = 7
    · rw [h7, b7]
      norm_num
    by_cases h13 : p = 13
    · rw [h13, b13]
      norm_num
    by_cases h31 : p = 31
    · rw [h31, b31]
      norm_num
    by_cases h61 : p = 61
    · rw [h61, b61]
      norm_num
    by_cases h127 : p = 127
    · rw [h127, b127]
      norm_num
    by_cases hpq : p = q
    · rw [hpq, bq, hw]
      constructor
      · have e : (1 + 1 / (q : ℚ)) = ((q : ℚ) + 1) / q := by field_simp
        rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    · rw [bgen p h3 h7 h13 h31 h61 h127 hpq]
      exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B
        (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩
  have h4 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ∀ c ∈ n.primeFactors, c ≠ 2 → c ∉ S →
      c ∣ p + 1 → β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp hp2 hpS c _ _ _ hcp hne
    have hpe : n.factorization p = 1 := hs p hp hp2 hpS
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpodd : p % 2 = 1 := by
      rcases hpprime.eq_two_or_odd with he | ho
      · exact (hp2 he).elim
      · omega
    -- a simple prime other than 3 and q is 1 mod 3
    have hpmod3 : p ≠ 3 → p ≠ q → p % 3 = 1 := fun hp3 hpq => by
      have hn2 : p % 3 ≠ 2 := fun h => hpq (huniq p hp h (by rw [hpe]))
      have hn0' : p % 3 ≠ 0 := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
        hpprime).mp (Nat.dvd_of_mod_eq_zero h)).symm
      omega
    have hpB := (hB p hp hp2 hpS).2
    by_cases h3 : c = 3
    · rw [h3] at hcp ⊢
      have hpq : p = q := huniq p hp (by omega) (by rw [hpe])
      rw [hpq, bq, b3]
      norm_num
    by_cases h7 : c = 7
    · rw [h7] at hcp
      rw [h7, b7]
      by_cases hpq : p = q
      · have hcq : 7 ∣ q + 1 := by rw [← hpq]; exact hcp
        have hqlo : 23 ≤ q := hq23
        have hqloq : (23 : ℚ) ≤ q := by exact_mod_cast hqlo
        have hwlo : w ≤ 16 / 15 := by
          rw [hw, div_le_iff₀ (by linarith)]
          linarith
        rw [hpq, bq]
        norm_num
        linarith
      · by_cases hps : p = 13
        · rw [hps, b13]
          norm_num
        · have hp3 : p ≠ 3 := by
            intro h
            rw [h] at hcp
            omega
          have hm3 := hpmod3 hp3 hpq
          have hpx : p ≠ 55 := fun h => by
            rw [h] at hpprime
            exact np55 hpprime
          have hplo : 97 ≤ p := par7 hcp hpodd hm3 hps hpx
          have hploq : (97 : ℚ) ≤ p := by exact_mod_cast hplo
          have hβp : β p ≤ 49 / 48 := hpB.trans (by
            rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
            linarith)
          norm_num
          linarith
    by_cases h13 : c = 13
    · rw [h13] at hcp
      rw [h13, b13]
      by_cases hpq : p = q
      · have hcq : 13 ∣ q + 1 := by rw [← hpq]; exact hcp
        have hqlo : 77 ≤ q := src13 hcq hqodd hq3
        have hqloq : (77 : ℚ) ≤ q := by exact_mod_cast hqlo
        have hwlo : w ≤ 52 / 51 := by
          rw [hw, div_le_iff₀ (by linarith)]
          linarith
        rw [hpq, bq]
        norm_num
        linarith
      · have hp3 : p ≠ 3 := by
          intro h
          rw [h] at hcp
          omega
        have hm3 := hpmod3 hp3 hpq
        have hpx : p ≠ 25 := fun h => by
          rw [h] at hpprime
          exact np25 hpprime
        have hplo : 103 ≤ p := par13 hcp hpodd hm3 hpx
        have hploq : (103 : ℚ) ≤ p := by exact_mod_cast hplo
        have hβp : β p ≤ 52 / 51 := hpB.trans (by
          rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
          linarith)
        norm_num
        linarith
    by_cases h31 : c = 31
    · rw [h31] at hcp
      rw [h31, b31]
      by_cases hpq : p = q
      · have hcq : 31 ∣ q + 1 := by rw [← hpq]; exact hcp
        have hqlo : 185 ≤ q := src31 hcq hqodd hq3
        have hqloq : (185 : ℚ) ≤ q := by exact_mod_cast hqlo
        have hwlo : w ≤ 124 / 123 := by
          rw [hw, div_le_iff₀ (by linarith)]
          linarith
        rw [hpq, bq]
        norm_num
        linarith
      · by_cases hps : p = 61
        · rw [hps, b61]
          norm_num
        · have hp3 : p ≠ 3 := by
            intro h
            rw [h] at hcp
            omega
          have hm3 := hpmod3 hp3 hpq
          have hpx : p ≠ 247 := fun h => by
            rw [h] at hpprime
            exact np247 hpprime
          have hplo : 433 ≤ p := par31 hcp hpodd hm3 hps hpx
          have hploq : (433 : ℚ) ≤ p := by exact_mod_cast hplo
          have hβp : β p ≤ 217 / 216 := hpB.trans (by
            rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
            linarith)
          norm_num
          linarith
    by_cases h61 : c = 61
    · rw [h61] at hcp
      rw [h61, b61]
      by_cases hpq : p = q
      · have hcq : 61 ∣ q + 1 := by rw [← hpq]; exact hcp
        have hqlo : 365 ≤ q := src61 hcq hqodd hq3
        have hqloq : (365 : ℚ) ≤ q := by exact_mod_cast hqlo
        have hwlo : w ≤ 244 / 243 := by
          rw [hw, div_le_iff₀ (by linarith)]
          linarith
        rw [hpq, bq]
        norm_num
        linarith
      · have hp3 : p ≠ 3 := by
          intro h
          rw [h] at hcp
          omega
        have hm3 := hpmod3 hp3 hpq
        have hpx : p ≠ 121 := fun h => by
          rw [h] at hpprime
          exact np121 hpprime
        have hplo : 487 ≤ p := par61 hcp hpodd hm3 hpx
        have hploq : (487 : ℚ) ≤ p := by exact_mod_cast hplo
        have hβp : β p ≤ 244 / 243 := hpB.trans (by
          rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
          linarith)
        norm_num
        linarith
    by_cases h127 : c = 127
    · rw [h127] at hcp
      rw [h127, b127]
      by_cases hpq : p = q
      · have hcq : 127 ∣ q + 1 := by rw [← hpq]; exact hcp
        have hqlo : 761 ≤ q := src127 hcq hqodd hq3
        have hqloq : (761 : ℚ) ≤ q := by exact_mod_cast hqlo
        have hwlo : w ≤ 508 / 507 := by
          rw [hw, div_le_iff₀ (by linarith)]
          linarith
        rw [hpq, bq]
        norm_num
        linarith
      · have hp3 : p ≠ 3 := by
          intro h
          rw [h] at hcp
          omega
        have hm3 := hpmod3 hp3 hpq
        have hpx : p ≠ 253 := fun h => by
          rw [h] at hpprime
          exact np253 hpprime
        have hplo : 1015 ≤ p := par127 hcp hpodd hm3 hpx
        have hploq : (1015 : ℚ) ≤ p := by exact_mod_cast hplo
        have hβp : β p ≤ 508 / 507 := hpB.trans (by
          rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
          linarith)
        norm_num
        linarith
    by_cases hcq : c = q
    · rw [hcq] at hcp
      rw [hcq, bq]
      have hpq : p ≠ q := by
        intro h
        rw [h] at hcp
        have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).mp hcp
        have h2 := Nat.le_of_dvd one_pos h1
        omega
      have hp3 : p ≠ 3 := by
        intro h
        rw [h] at hcp
        have h2 := Nat.le_of_dvd (by norm_num) hcp
        omega
      have hm3 := hpmod3 hp3 hpq
      have h4q : 4 * q ≤ p + 1 := parq hcp hpodd hm3 hqodd hq3
      have h4qq : (4 : ℚ) * q ≤ p + 1 := by exact_mod_cast h4q
      have hβp : β p ≤ 2 * (q : ℚ) / (2 * (q : ℚ) - 1) := hpB.trans (by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith)
      have e1 : (1 + 1 / (q : ℚ)) = ((q : ℚ) + 1) / q := by field_simp
      have e : (1 + 1 / (q : ℚ)) * (2 * (q : ℚ) / (2 * (q : ℚ) - 1)) = w := by
        rw [e1, div_mul_div_comm, hw, div_eq_div_iff (mul_ne_zero hq0 h2q1) h2q1]
        ring
      calc (1 + 1 / (q : ℚ)) * β p
          ≤ (1 + 1 / (q : ℚ)) * (2 * (q : ℚ) / (2 * (q : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left hβp (by positivity)
        _ = w := e
    · exact absurd (bgen c h3 h7 h13 h31 h61 h127 hcq) hne
  have key := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1.pressure_bound hn hS hbig hm β hB h4 (by
    rw [b3, b7, b31, b127]
    refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩)
  rw [b3, b7, b31, b127] at key
  obtain ⟨P, hP⟩ : ∃ P : ℚ, P = ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := ⟨_, rfl⟩
  rw [← hP] at key hΛ
  have hP0 : (0 : ℚ) ≤ P := by
    rw [hP]
    exact Finset.prod_nonneg fun z hz => by
      have h3z : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hbig z hz
      have hs0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      exact div_nonneg (by linarith) (by linarith)
  have hww : w ≤ w0 := by
    rw [hw]
    exact hw0
  have hPW : P * w ≤ L0 * w0 := mul_le_mul hΛ hww (by linarith) (hP0.trans hΛ)
  nlinarith [hPW]

-- The distinguished prime q is below 23 (so q is 5 or 11).
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    56 / 55 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q, q < 23 ∧ q ∈ n.primeFactors ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    64 ∣ padicValNat 2 n → (padicValNat 2 n % 128 = 64 → 274177 ∣ n) →
    padicValNat 2 n ≤ A

-- q is from 23 to 46 and the product exceeds 21/20.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    21 / 20 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q, 23 ≤ q ∧ q < 47 ∧ q ∈ n.primeFactors ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    64 ∣ padicValNat 2 n → (padicValNat 2 n % 128 = 64 → 274177 ∣ n) →
    padicValNat 2 n ≤ A

-- q is from 47 to 112 and the product exceeds 13/12.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    13 / 12 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q, 47 ≤ q ∧ q < 113 ∧ q ∈ n.primeFactors ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    64 ∣ padicValNat 2 n → (padicValNat 2 n % 128 = 64 → 274177 ∣ n) →
    padicValNat 2 n ≤ A

-- q is at least 113 and the product exceeds 21/19.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    21 / 19 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q, 113 ≤ q ∧ q ∈ n.primeFactors ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    64 ∣ padicValNat 2 n → (padicValNat 2 n % 128 = 64 → 274177 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max (max A1 A2) (max A3 A4)) 9, ?_⟩
  intro n hn S hS hcard hadm hgt h3 hev hq
  intros
  obtain ⟨q, hqfacts⟩ := hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqfacts.1
  have hq3 : q % 3 = 2 := hqfacts.2.1
  have huniq := hqfacts.2.2.2.2.1
  by_cases hq23 : 23 ≤ q
  · have hq23q : (23 : ℚ) ≤ q := by exact_mod_cast hq23
    by_cases hq47 : 47 ≤ q
    · have hq47q : (47 : ℚ) ≤ q := by exact_mod_cast hq47
      by_cases hq113 : 113 ≤ q
      · have hq113q : (113 : ℚ) ≤ q := by exact_mod_cast hq113
        by_cases hband : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 21 / 19
        · exact (dense_core hn hS hadm hq23 hqp hq3 huniq (76 / 75) (21 / 19)
            (by rw [div_le_iff₀ (by linarith)]; linarith) hband (by norm_num)).trans
            (le_max_right _ _)
        · refine le_trans ?_ (le_max_of_le_left (le_max_of_le_right (le_max_right A3 A4)))
          apply hA4 n hn S hS hcard hadm (lt_of_not_ge hband) h3 hev ⟨q, hq113, hqfacts⟩ <;>
            assumption
      · by_cases hband : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 13 / 12
        · exact (dense_core hn hS hadm hq23 hqp hq3 huniq (32 / 31) (13 / 12)
            (by rw [div_le_iff₀ (by linarith)]; linarith) hband (by norm_num)).trans
            (le_max_right _ _)
        · refine le_trans ?_ (le_max_of_le_left (le_max_of_le_right (le_max_left A3 A4)))
          apply hA3 n hn S hS hcard hadm (lt_of_not_ge hband) h3 hev
            ⟨q, hq47, Nat.lt_of_not_ge hq113, hqfacts⟩ <;> assumption
    · by_cases hband : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 21 / 20
      · exact (dense_core hn hS hadm hq23 hqp hq3 huniq (16 / 15) (21 / 20)
          (by rw [div_le_iff₀ (by linarith)]; linarith) hband (by norm_num)).trans
          (le_max_right _ _)
      · refine le_trans ?_ (le_max_of_le_left (le_max_of_le_left (le_max_right A1 A2)))
        apply hA2 n hn S hS hcard hadm (lt_of_not_ge hband) h3 hev
          ⟨q, hq23, Nat.lt_of_not_ge hq47, hqfacts⟩ <;> assumption
  · refine le_trans ?_ (le_max_of_le_left (le_max_of_le_left (le_max_left A1 A2)))
    apply hA1 n hn S hS hcard hadm hgt h3 hev ⟨q, Nat.lt_of_not_ge hq23, hqfacts⟩ <;> assumption

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R2
