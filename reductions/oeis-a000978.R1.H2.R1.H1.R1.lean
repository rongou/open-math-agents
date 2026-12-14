import OMAReductions.R_oeis_a000978_R1_H2_R1

/-!
Reduction oeis-a000978.R1.H2.R1.H1.R1 of the backward Vrba-Reix primality test for Wagstaff numbers.
Unconditionally verifies all primes p < 79 (certifying W p prime for 5,7,11,13,17,19,23,31,43,61 via
lucas_primality and binary modular exponentiation, and refuting S (W p) (p - 1) = S (W p) 0 for the
remaining primes < 79 via a fast natural-number iteration equivalence). For 79 <= p with composite W p,
proves that q := (W p).minFac satisfies 2 * p ∣ q - 1, q % 8 = 1 or 3, S q (p - 1) = S q 0, and
q^2 <= W p, partitioning into H1..H4 by (p % 4, q % 8).
-/

namespace OMA.R_oeis_a000978_R1_H2_R1_H1_R1

open OMA.S_oeis_a000978

section Helpers

private lemma three_dvd_two_pow_add_one : ∀ {p : ℕ}, Odd p → 3 ∣ 2 ^ p + 1 := by
  rintro p ⟨k, rfl⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 1) + 1 = 4 * (2 ^ (2 * k + 1) + 1) - 3 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      have h22 : 2 ^ 2 = 4 := by decide
      rw [h22]
      have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    rw [hpow]
    rcases ih with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      have hpos : 1 ≤ 2 ^ (2 * k + 1) + 1 := Nat.succ_pos _
      rw [hm] at hpos
      omega
    refine ⟨4 * m - 1, ?_⟩
    rw [hm]
    omega

private lemma three_mul_W {p : ℕ} (hp : Odd p) : 3 * W p = 2 ^ p + 1 :=
  Nat.mul_div_cancel' (three_dvd_two_pow_add_one hp)

private lemma two_pow_mod_nine_step :
    (∀ k : ℕ, 2 ^ (6 * k + 1) % 9 = 2) ∧ (∀ k : ℕ, 2 ^ (6 * k + 5) % 9 = 5) := by
  have h6 : ∀ k : ℕ, 2 ^ (6 * k) % 9 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 6 * (k + 1) = 6 * k + 6 by omega, pow_add, Nat.mul_mod, ih]
      decide
  constructor <;> intro k <;> rw [pow_add, Nat.mul_mod, h6 k] <;> decide

private lemma not_three_dvd_W {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : ¬ 3 ∣ W p := by
  have hodd : Odd p := (hp.eq_two_or_odd).resolve_left (by omega) |> Nat.odd_iff.mpr
  have h3p : ¬ 3 ∣ p := fun hd => by
    have := (hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hd
    omega
  have hp_ndvd : p % 3 ≠ 0 := fun h => h3p (Nat.dvd_of_mod_eq_zero h)
  have hodd_mod : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have hp9 : (2 ^ p + 1) % 9 = 3 ∨ (2 ^ p + 1) % 9 = 6 := by
    rcases hmod6 with h1 | h5
    · have hp_eq : p = 6 * (p / 6) + 1 := by omega
      left
      rw [hp_eq, Nat.add_mod, two_pow_mod_nine_step.1 (p / 6)]
    · have hp_eq : p = 6 * (p / 6) + 5 := by omega
      right
      rw [hp_eq, Nat.add_mod, two_pow_mod_nine_step.2 (p / 6)]
  intro hd
  have h9 : 9 ∣ 2 ^ p + 1 := by
    rw [← three_mul_W hodd]
    rcases hd with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have h9mod : (2 ^ p + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
  omega

private lemma W_odd_and_ge {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    Odd (W p) ∧ 11 ≤ W p := by
  have hodd : Odd p := (hp.eq_two_or_odd).resolve_left (by omega) |> Nat.odd_iff.mpr
  have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
  have hpow32 : 32 ≤ 2 ^ p := by
    have h5 : 5 ≤ p := by omega
    exact le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) h5)
  have h3W := three_mul_W hodd
  have h8 : 8 ∣ 2 ^ p := by
    rw [show p = (p - 3) + 3 by omega, pow_add]
    exact ⟨2 ^ (p - 3), by ring⟩
  rcases h8 with ⟨k, hk⟩
  have hodd_rhs : (2 ^ p + 1) % 2 = 1 := by rw [hk]; omega
  have hWodd : Odd (W p) := by
    rw [Nat.odd_iff]
    omega
  exact ⟨hWodd, by omega⟩

private lemma modPow_iter_eq :
    ∀ (n acc e b m : ℕ), 1 < m → e < 2 ^ n → acc < m →
      ((fun st : ℕ × ℕ × ℕ =>
        (if st.2.1 % 2 = 1 then st.1 * st.2.2 % m else st.1,
         st.2.1 / 2,
         st.2.2 * st.2.2 % m))^[n] (acc, e, b)).1 = (acc * b ^ e) % m
  | 0, acc, e, b, m, _, he, hacc => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simpa using (Nat.mod_eq_of_lt hacc).symm
  | n + 1, acc, e, b, m, hm, he, hacc => by
    rw [Function.iterate_succ_apply]
    have he2 : e / 2 < 2 ^ n := by
      rw [pow_succ] at he
      omega
    have hacc' : (if e % 2 = 1 then acc * b % m else acc) < m := by
      split_ifs
      · exact Nat.mod_lt _ (by omega)
      · exact hacc
    rw [modPow_iter_eq n _ (e / 2) (b * b % m) m hm he2 hacc']
    have hpow : (b * b % m) ^ (e / 2) % m = (b ^ 2) ^ (e / 2) % m := by
      rw [Nat.pow_mod, show b * b = b ^ 2 by ring, Nat.mod_mod, ← Nat.pow_mod]
    split_ifs with hparity
    · calc ((acc * b % m) * (b * b % m) ^ (e / 2)) % m
        _ = ((acc * b % m) * ((b * b % m) ^ (e / 2) % m)) % m := by
          rw [Nat.mul_mod (acc * b % m), Nat.mod_mod]
        _ = ((acc * b % m) * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [hpow]
        _ = ((acc * b) * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
        _ = (acc * b ^ (2 * (e / 2) + 1)) % m := by rw [← pow_mul, pow_succ', mul_assoc]
        _ = (acc * b ^ e) % m := by rw [show 2 * (e / 2) + 1 = e by omega]
    · calc (acc * (b * b % m) ^ (e / 2)) % m
        _ = (acc % m * ((b * b % m) ^ (e / 2) % m)) % m := by rw [Nat.mul_mod acc]
        _ = (acc % m * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [hpow]
        _ = (acc * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
        _ = (acc * b ^ (2 * (e / 2))) % m := by rw [← pow_mul]
        _ = (acc * b ^ e) % m := by rw [show 2 * (e / 2) = e by omega]

private lemma prime_of_lucas_base (n a : ℕ) (ps : List ℕ)
    (hn1 : 1 < n) (hn_bound : n < 2 ^ 70)
    (hprod : ps.prod = n - 1)
    (hprimes : ps.all (fun q => decide (q < 350 ∧ q.Prime)) = true)
    (hpow1 : ((fun st : ℕ × ℕ × ℕ =>
      (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
       st.2.1 / 2, st.2.2 * st.2.2 % n))^[70] (1, n - 1, a % n)).1 = 1)
    (hpowq : ps.all (fun q => decide (((fun st : ℕ × ℕ × ℕ =>
      (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
       st.2.1 / 2, st.2.2 * st.2.2 % n))^[70] (1, (n - 1) / q, a % n)).1 ≠ 1)) = true) :
    n.Prime := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn1⟩
  have hpow_zmod : ∀ e : ℕ, e < 2 ^ 70 → ((a : ZMod n) ^ e).val =
      ((fun st : ℕ × ℕ × ℕ =>
        (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
         st.2.1 / 2, st.2.2 * st.2.2 % n))^[70] (1, e, a % n)).1 := by
    intro e he
    rw [modPow_iter_eq 70 1 e (a % n) n hn1 he hn1, one_mul, ← Nat.pow_mod]
    rw [← ZMod.val_natCast, Nat.cast_pow]
  have ha1 : (a : ZMod n) ^ (n - 1) = 1 := by
    apply ZMod.val_injective
    rw [hpow_zmod (n - 1) (by omega), hpow1, ZMod.val_one]
  refine lucas_primality n (a : ZMod n) ha1 ?_
  intro q hq hqdvd
  have hqdvd_prod : q ∣ ps.prod := hprod ▸ hqdvd
  have hmem : ∃ r ∈ ps, q ∣ r := by
    clear hprod hpowq ha1 hprimes
    induction ps with
    | nil => simp only [List.prod_nil] at hqdvd_prod; exact absurd (Nat.dvd_one.mp hqdvd_prod) hq.ne_one
    | cons r rs ih =>
      rw [List.prod_cons] at hqdvd_prod
      rcases hq.dvd_mul.mp hqdvd_prod with hr | hrs
      · exact ⟨r, List.mem_cons_self, hr⟩
      · rcases ih hrs with ⟨x, hx, hqx⟩
        exact ⟨x, List.mem_cons_of_mem r hx, hqx⟩
  rcases hmem with ⟨r, hr_mem, hqr⟩
  have hr_prime : r.Prime := (of_decide_eq_true (List.all_eq_true.mp hprimes r hr_mem)).2
  have hqr_eq : q = r := ((hr_prime.dvd_iff_eq hq.ne_one).mp hqr).symm
  subst hqr_eq
  have hne1_nat : ((fun st : ℕ × ℕ × ℕ =>
      (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
       st.2.1 / 2, st.2.2 * st.2.2 % n))^[70] (1, (n - 1) / q, a % n)).1 ≠ 1 :=
    of_decide_eq_true (List.all_eq_true.mp hpowq q hr_mem)
  intro heq
  apply hne1_nat
  rw [← hpow_zmod ((n - 1) / q) (by have := Nat.div_le_self (n - 1) q; omega), heq, ZMod.val_one]

private lemma prime_of_lucas (n a : ℕ) (ps : List ℕ)
    (p683 : (683 : ℕ).Prime) (p1321 : (1321 : ℕ).Prime) (p5419 : (5419 : ℕ).Prime)
    (hn1 : 1 < n) (hn_bound : n < 2 ^ 70)
    (hprod : ps.prod = n - 1)
    (hprimes : ps.all (fun q => decide ((q < 350 ∧ q.Prime) ∨ q = 683 ∨ q = 1321 ∨ q = 5419)) = true)
    (hpow1 : ((fun st : ℕ × ℕ × ℕ =>
      (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
       st.2.1 / 2, st.2.2 * st.2.2 % n))^[70] (1, n - 1, a % n)).1 = 1)
    (hpowq : ps.all (fun q => decide (((fun st : ℕ × ℕ × ℕ =>
      (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
       st.2.1 / 2, st.2.2 * st.2.2 % n))^[70] (1, (n - 1) / q, a % n)).1 ≠ 1)) = true) :
    n.Prime := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn1⟩
  have hpow_zmod : ∀ e : ℕ, e < 2 ^ 70 → ((a : ZMod n) ^ e).val =
      ((fun st : ℕ × ℕ × ℕ =>
        (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
         st.2.1 / 2, st.2.2 * st.2.2 % n))^[70] (1, e, a % n)).1 := by
    intro e he
    rw [modPow_iter_eq 70 1 e (a % n) n hn1 he hn1, one_mul, ← Nat.pow_mod]
    rw [← ZMod.val_natCast, Nat.cast_pow]
  have ha1 : (a : ZMod n) ^ (n - 1) = 1 := by
    apply ZMod.val_injective
    rw [hpow_zmod (n - 1) (by omega), hpow1, ZMod.val_one]
  refine lucas_primality n (a : ZMod n) ha1 ?_
  intro q hq hqdvd
  have hqdvd_prod : q ∣ ps.prod := hprod ▸ hqdvd
  have hmem : ∃ r ∈ ps, q ∣ r := by
    clear hprod hpowq ha1 hprimes
    induction ps with
    | nil => simp only [List.prod_nil] at hqdvd_prod; exact absurd (Nat.dvd_one.mp hqdvd_prod) hq.ne_one
    | cons r rs ih =>
      rw [List.prod_cons] at hqdvd_prod
      rcases hq.dvd_mul.mp hqdvd_prod with hr | hrs
      · exact ⟨r, List.mem_cons_self, hr⟩
      · rcases ih hrs with ⟨x, hx, hqx⟩
        exact ⟨x, List.mem_cons_of_mem r hx, hqx⟩
  rcases hmem with ⟨r, hr_mem, hqr⟩
  have hr_prime : r.Prime := by
    have hdisj := of_decide_eq_true (List.all_eq_true.mp hprimes r hr_mem)
    rcases hdisj with ⟨_, hrp⟩ | rfl | rfl | rfl
    · exact hrp
    · exact p683
    · exact p1321
    · exact p5419
  have hqr_eq : q = r := ((hr_prime.dvd_iff_eq hq.ne_one).mp hqr).symm
  subst hqr_eq
  have hne1_nat : ((fun st : ℕ × ℕ × ℕ =>
      (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
       st.2.1 / 2, st.2.2 * st.2.2 % n))^[70] (1, (n - 1) / q, a % n)).1 ≠ 1 :=
    of_decide_eq_true (List.all_eq_true.mp hpowq q hr_mem)
  intro heq
  apply hne1_nat
  rw [← hpow_zmod ((n - 1) / q) (by have := Nat.div_le_self (n - 1) q; omega), heq, ZMod.val_one]

private lemma small_wagstaff_primes_ok :
    (W 5).Prime ∧ (W 7).Prime ∧ (W 11).Prime ∧ (W 13).Prime ∧ (W 17).Prime ∧
    (W 19).Prime ∧ (W 23).Prime ∧ (W 31).Prime ∧ (W 43).Prime ∧ (W 61).Prime := by
  have p683 : (683 : ℕ).Prime :=
    prime_of_lucas_base 683 5 [2, 11, 31] (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1321 : (1321 : ℕ).Prime :=
    prime_of_lucas_base 1321 13 [2, 2, 2, 3, 5, 11] (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5419 : (5419 : ℕ).Prime :=
    prime_of_lucas_base 5419 3 [2, 3, 3, 7, 43] (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact prime_of_lucas (W 5) 2 [2, 5] p683 p1321 p5419 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_of_lucas (W 7) 3 [2, 3, 7] p683 p1321 p5419 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact p683
  · exact prime_of_lucas (W 13) 3 [2, 3, 5, 7, 13] p683 p1321 p5419 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_of_lucas (W 17) 6 [2, 5, 17, 257] p683 p1321 p5419 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_of_lucas (W 19) 17 [2, 3, 3, 7, 19, 73] p683 p1321 p5419 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_of_lucas (W 23) 5 [2, 23, 89, 683] p683 p1321 p5419 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_of_lucas (W 31) 5 [2, 3, 7, 11, 31, 151, 331] p683 p1321 p5419 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_of_lucas (W 43) 3 [2, 3, 7, 7, 43, 127, 337, 5419] p683 p1321 p5419 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_of_lucas (W 61) 3 [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] p683 p1321 p5419 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma S_val_eq_nat (m : ℕ) (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    ∀ i : ℕ, (S m i).val =
      ((fun s => (s * s + (m - 2)) % m)^[i] ((3 * ((m + 1) / 2)) % m)) := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hinv2 : (2 : ZMod m)⁻¹ = (((m + 1) / 2 : ℕ) : ZMod m) := by
    have hgcd : Nat.gcd (2 : ZMod m).val m = 1 := by
      rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega)]
      exact Nat.coprime_two_left.mpr hm_odd
    have hmul_inv : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := by
      simpa [hgcd] using ZMod.mul_inv_eq_gcd (2 : ZMod m)
    have h2 : 2 * ((m + 1) / 2) = m + 1 := by
      rcases hm_odd with ⟨k, rfl⟩
      omega
    have hmul_nat : (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = 1 := by
      calc (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m)
        _ = ((2 * ((m + 1) / 2) : ℕ) : ZMod m) := by push_cast; rfl
        _ = ((m + 1 : ℕ) : ZMod m) := by rw [h2]
        _ = 1 := by push_cast; simp
    calc (2 : ZMod m)⁻¹ = 1 * (2 : ZMod m)⁻¹ := (one_mul _).symm
      _ = (((m + 1) / 2 : ℕ) : ZMod m) * (2 : ZMod m) * (2 : ZMod m)⁻¹ := by
        rw [mul_comm (((m + 1) / 2 : ℕ) : ZMod m) 2, hmul_nat]
      _ = (((m + 1) / 2 : ℕ) : ZMod m) * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := mul_assoc _ _ _
      _ = (((m + 1) / 2 : ℕ) : ZMod m) := by rw [hmul_inv, mul_one]
  intro i
  induction i with
  | zero =>
    simp only [S, Function.iterate_zero, id_eq, hinv2]
    rw [show (3 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = ((3 * ((m + 1) / 2) : ℕ) : ZMod m) from by
      push_cast; rfl]
    exact ZMod.val_natCast m (3 * ((m + 1) / 2))
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hsub : S m (i + 1) = S m i * S m i + ((m - 2 : ℕ) : ZMod m) := by
      simp only [S, sq]
      have hm2 : ((m - 2 : ℕ) : ZMod m) = (-2 : ZMod m) := by
        have h1 : (m - 2) + 2 = m := by omega
        have h2 : (((m - 2) + 2 : ℕ) : ZMod m) = 0 := by rw [h1]; simp
        push_cast at h2
        exact eq_neg_of_add_eq_zero_left h2
      rw [hm2, sub_eq_add_neg]
    rw [hsub]
    have hnat : S m i * S m i + ((m - 2 : ℕ) : ZMod m) =
        (((S m i).val * (S m i).val + (m - 2) : ℕ) : ZMod m) := by
      push_cast
      simp
    rw [hnat, ZMod.val_natCast, ih]

private lemma S_ne_of_nat_ne {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hne : ((fun s => (s * s + (W p - 2)) % W p)^[p - 1] ((3 * ((W p + 1) / 2)) % W p)) ≠
      (3 * ((W p + 1) / 2)) % W p) :
    S (W p) (p - 1) ≠ S (W p) 0 := by
  obtain ⟨hodd, hge⟩ := W_odd_and_ge hp h3
  intro h
  have hval := congrArg ZMod.val h
  rw [S_val_eq_nat (W p) hodd (by omega) (p - 1), S_val_eq_nat (W p) hodd (by omega) 0] at hval
  exact hne hval

private lemma small_p_lt_79 {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (h79 : p < 79)
    (hvr : S (W p) (p - 1) = S (W p) 0) : (W p).Prime := by
  have hmem : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨
      p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨
      p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 := by
    have hchk : ∀ n : ℕ, n < 79 → 3 < n → n.Prime →
        n ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73] := by
      decide +kernel
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hchk p h79 h3 hp
  rcases small_wagstaff_primes_ok with ⟨w5, w7, w11, w13, w17, w19, w23, w31, w43, w61⟩
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w5
  · exact w7
  · exact w11
  · exact w13
  · exact w17
  · exact w19
  · exact w23
  · exact absurd hvr (S_ne_of_nat_ne (by decide) (by decide) (by decide +kernel))
  · exact w31
  · exact absurd hvr (S_ne_of_nat_ne (by decide) (by decide) (by decide +kernel))
  · exact absurd hvr (S_ne_of_nat_ne (by decide) (by decide) (by decide +kernel))
  · exact w43
  · exact absurd hvr (S_ne_of_nat_ne (by decide) (by decide) (by decide +kernel))
  · exact absurd hvr (S_ne_of_nat_ne (by decide) (by decide) (by decide +kernel))
  · exact absurd hvr (S_ne_of_nat_ne (by decide) (by decide) (by decide +kernel))
  · exact w61
  · exact absurd hvr (S_ne_of_nat_ne (by decide) (by decide) (by decide +kernel))
  · exact absurd hvr (S_ne_of_nat_ne (by decide) (by decide) (by decide +kernel))
  · exact absurd hvr (S_ne_of_nat_ne (by decide) (by decide) (by decide +kernel))

private lemma S_cast_eq {m q : ℕ} (hdvd : q ∣ m) (hm_odd : Odd m) (hq_odd : Odd q) :
    ∀ i : ℕ, ZMod.castHom hdvd (ZMod q) (S m i) = S q i := by
  let φ := ZMod.castHom hdvd (ZMod q)
  have hinv2 : φ (2 : ZMod m)⁻¹ = (2 : ZMod q)⁻¹ := by
    have hgcd_m : Nat.gcd (2 : ZMod m).val m = 1 := by
      have hm_ne2 : m ≠ 2 := fun h => by rw [h] at hm_odd; exact absurd hm_odd (by decide)
      have hm2 : 2 < m ∨ m = 1 := by
        have hmod : m % 2 = 1 := Nat.odd_iff.mp hm_odd
        omega
      rcases hm2 with hm2 | rfl
      · rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega)]
        exact Nat.coprime_two_left.mpr hm_odd
      · simp
    have hmul_m : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := by
      simpa [hgcd_m] using ZMod.mul_inv_eq_gcd (2 : ZMod m)
    have hgcd_q : Nat.gcd (2 : ZMod q).val q = 1 := by
      have hq_ne2 : q ≠ 2 := fun h => by rw [h] at hq_odd; exact absurd hq_odd (by decide)
      have hq2 : 2 < q ∨ q = 1 := by
        have hmod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
        omega
      rcases hq2 with hq2 | rfl
      · rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega)]
        exact Nat.coprime_two_left.mpr hq_odd
      · simp
    have hmul_q : (2 : ZMod q)⁻¹ * (2 : ZMod q) = 1 := by
      rw [mul_comm]
      simpa [hgcd_q] using ZMod.mul_inv_eq_gcd (2 : ZMod q)
    have hmap : (2 : ZMod q) * φ (2 : ZMod m)⁻¹ = 1 := by
      have := congrArg φ hmul_m
      simpa [map_mul, map_one, map_ofNat] using this
    calc φ (2 : ZMod m)⁻¹ = 1 * φ (2 : ZMod m)⁻¹ := (one_mul _).symm
      _ = ((2 : ZMod q)⁻¹ * (2 : ZMod q)) * φ (2 : ZMod m)⁻¹ := by rw [hmul_q]
      _ = (2 : ZMod q)⁻¹ * ((2 : ZMod q) * φ (2 : ZMod m)⁻¹) := mul_assoc _ _ _
      _ = (2 : ZMod q)⁻¹ := by rw [hmap, mul_one]
  intro i
  induction i with
  | zero =>
    change φ (3 * (2 : ZMod m)⁻¹) = 3 * (2 : ZMod q)⁻¹
    rw [map_mul, hinv2]
    simp [map_ofNat]
  | succ i ih =>
    change φ (S m i ^ 2 - 2) = S q i ^ 2 - 2
    rw [map_sub, map_pow, ih]
    simp [map_ofNat]

private lemma minFac_props {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hvr : S (W p) (p - 1) = S (W p) 0) (hcomp : ¬ (W p).Prime) :
    2 * p ∣ (W p).minFac - 1 ∧ ((W p).minFac % 8 = 1 ∨ (W p).minFac % 8 = 3) ∧
      S (W p).minFac (p - 1) = S (W p).minFac 0 ∧ (W p).minFac ^ 2 ≤ W p := by
  set q := (W p).minFac
  have hodd_p : Odd p := (hp.eq_two_or_odd).resolve_left (by omega) |> Nat.odd_iff.mpr
  obtain ⟨hW_odd, hW_ge⟩ := W_odd_and_ge hp h3
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ W p := Nat.minFac_dvd (W p)
  have hq_sq : q ^ 2 ≤ W p := Nat.minFac_sq_le_self (by omega) hcomp
  have hq_odd : Odd q := hW_odd.of_dvd_nat hq_dvd
  have hq_ne2 : q ≠ 2 := fun h => by
    rw [h] at hq_odd
    exact absurd hq_odd (by decide)
  have hq_ne3 : q ≠ 3 := fun h => by
    rw [h] at hq_dvd
    exact not_three_dvd_W hp h3 hq_dvd
  have hq_gt3 : 3 < q := by
    have := hq_prime.two_le
    omega
  have hq_dvd_pow : q ∣ 2 ^ p + 1 := by
    rw [← three_mul_W hodd_p]
    exact dvd_mul_of_dvd_right hq_dvd 3
  have hpow_neg1 : (2 : ZMod q) ^ p = -1 := by
    have h0 : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_pow
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpow_2p : (2 : ZMod q) ^ (2 * p) = 1 := by
    rw [mul_comm, pow_mul, hpow_neg1]
    ring
  have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h20 : ((2 : ℕ) : ZMod q) = 0 := by
      have := congrArg (· + (1 : ZMod q)) h
      push_cast
      ring_nf at this
      exact this.symm
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd2
    omega
  have h4_ne1 : (2 : ZMod q) ^ 2 ≠ 1 := by
    intro h
    have h30 : ((3 : ℕ) : ZMod q) = 0 := by
      have := congrArg (· - (1 : ZMod q)) h
      push_cast
      ring_nf at this ⊢
      exact this
    have hd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
    have hle : q ≤ 3 := Nat.le_of_dvd (by decide) hd3
    omega
  have : Fact q.Prime := ⟨hq_prime⟩
  have hord_dvd : orderOf (2 : ZMod q) ∣ 2 * p := orderOf_dvd_of_pow_eq_one hpow_2p
  have hord_ndvd_p : ¬ orderOf (2 : ZMod q) ∣ p := by
    intro hd
    have h1 := pow_orderOf_eq_one (2 : ZMod q)
    rcases hd with ⟨m, hm⟩
    have : (2 : ZMod q) ^ p = 1 := by rw [hm, pow_mul, h1, one_pow]
    rw [hpow_neg1] at this
    exact hneg1_ne1 this
  have h2_dvd_ord : 2 ∣ orderOf (2 : ZMod q) := by
    by_contra hnd
    have hcop : Nat.Coprime (orderOf (2 : ZMod q)) 2 :=
      Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp (fun h => hnd (Nat.dvd_of_mod_eq_zero h))))
    exact hord_ndvd_p (hcop.dvd_of_dvd_mul_left hord_dvd)
  have hord_eq : orderOf (2 : ZMod q) = 2 * p := by
    rcases h2_dvd_ord with ⟨m, hm⟩
    rw [hm] at hord_dvd
    have hm_dvd : m ∣ p := Nat.dvd_of_mul_dvd_mul_left (by decide) hord_dvd
    rcases (hp.eq_one_or_self_of_dvd m hm_dvd) with hm1 | hmp
    · exfalso
      apply h4_ne1
      have hord2 : orderOf (2 : ZMod q) = 2 := by rw [hm, hm1, mul_one]
      rw [← hord2]
      exact pow_orderOf_eq_one (2 : ZMod q)
    · rw [hm, hmp]
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd2
    omega
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have hdvd_sub1 : 2 * p ∣ q - 1 := by
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hflt
  have hsq_neg2 : IsSquare (-2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ ((p + 1) / 2), ?_⟩
    calc (-2 : ZMod q) = (-1) * 2 := by ring
      _ = (2 : ZMod q) ^ p * 2 := by rw [hpow_neg1]
      _ = (2 : ZMod q) ^ (p + 1) := (pow_succ _ _).symm
      _ = (2 : ZMod q) ^ (2 * ((p + 1) / 2)) := by
        rcases hodd_p with ⟨k, rfl⟩
        rw [show 2 * ((2 * k + 1 + 1) / 2) = 2 * k + 1 + 1 by omega]
      _ = (2 : ZMod q) ^ ((p + 1) / 2) * (2 : ZMod q) ^ ((p + 1) / 2) := by
        rw [← pow_add, two_mul]
  have hmod8 : q % 8 = 1 ∨ q % 8 = 3 := (ZMod.exists_sq_eq_neg_two_iff hq_ne2).mp hsq_neg2
  have hSq : S q (p - 1) = S q 0 := by
    have h0 := congrArg (ZMod.castHom hq_dvd (ZMod q)) hvr
    rwa [S_cast_eq hq_dvd hW_odd hq_odd (p - 1), S_cast_eq hq_dvd hW_odd hq_odd 0] at h0
  exact ⟨hdvd_sub1, hmod8, hSq, hq_sq⟩

end Helpers

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 79 ≤ p → p % 4 = 1 →
    S (W p) (p - 1) = S (W p) 0 → ¬ (W p).Prime →
    2 * p ∣ (W p).minFac - 1 → (W p).minFac % 8 = 1 →
    S (W p).minFac (p - 1) = S (W p).minFac 0 → (W p).minFac ^ 2 ≤ W p → False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 79 ≤ p → p % 4 = 1 →
    S (W p) (p - 1) = S (W p) 0 → ¬ (W p).Prime →
    2 * p ∣ (W p).minFac - 1 → (W p).minFac % 8 = 3 →
    S (W p).minFac (p - 1) = S (W p).minFac 0 → (W p).minFac ^ 2 ≤ W p → False

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 79 ≤ p → p % 4 = 3 →
    S (W p) (p - 1) = S (W p) 0 → ¬ (W p).Prime →
    2 * p ∣ (W p).minFac - 1 → (W p).minFac % 8 = 1 →
    S (W p).minFac (p - 1) = S (W p).minFac 0 → (W p).minFac ^ 2 ≤ W p → False

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 79 ≤ p → p % 4 = 3 →
    S (W p) (p - 1) = S (W p) 0 → ¬ (W p).Prime →
    2 * p ∣ (W p).minFac - 1 → (W p).minFac % 8 = 3 →
    S (W p).minFac (p - 1) = S (W p).minFac 0 → (W p).minFac ^ 2 ≤ W p → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000978_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 p hp hp3 hvr
  by_cases h79 : p < 79
  · exact small_p_lt_79 hp hp3 h79 hvr
  · by_contra hcomp
    have hp79 : 79 ≤ p := by omega
    obtain ⟨hdvd, hmod8, hSq, hsq⟩ := minFac_props hp hp3 hvr hcomp
    have hodd : Odd p := (hp.eq_two_or_odd).resolve_left (by omega) |> Nat.odd_iff.mpr
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hodd with ⟨k, rfl⟩
      omega
    rcases hp4 with hp1 | hp3_mod <;> rcases hmod8 with hq1 | hq3
    · exact h1 p hp hp79 hp1 hvr hcomp hdvd hq1 hSq hsq
    · exact h2 p hp hp79 hp1 hvr hcomp hdvd hq3 hSq hsq
    · exact h3 p hp hp79 hp3_mod hvr hcomp hdvd hq1 hSq hsq
    · exact h4 p hp hp79 hp3_mod hvr hcomp hdvd hq3 hSq hsq

end OMA.R_oeis_a000978_R1_H2_R1_H1_R1
