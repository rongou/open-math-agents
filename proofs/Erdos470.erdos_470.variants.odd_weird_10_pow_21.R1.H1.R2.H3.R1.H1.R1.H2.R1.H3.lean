import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1

/-!
Complete Lean 4 proof of
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H3`.

Every primitive abundant odd integer `n < 10 ^ 21` with sorted prime factors
`[3, 5, p, q, r, s]`, `3 ≤ v_3(n) ≤ 32`, `v_5(n) = 1`, `11 ≤ p ≤ 31` is pseudoperfect.

Key idea (mod-3 divisor coverage):
1. Since `v_5(n) = 1` and `3 ∣ n`, `6 ∣ sigma 1 n` and `6 ∣ 2 * n`, so `6 ∣ E` where
   `E = sigma 1 n - 2 * n > 0`; in particular `3 ∣ E`. Moreover `v_3(n) ≥ 3` and
   deficiency of `n / 3` give `39 * E < 2 * n`.
2. By induction on `a ≥ 3`, `(3 ^ a * 5).properDivisors` represents every multiple of 3
   in `[0, 4 * 3 ^ a - 3]`.
3. Lifting through `p ^ a2` (`p ≤ 31 ⇒ 3 * (p - 1) ≤ 105`) and `q ^ a3` (`q ≤ 420` by
   abundancy, so `3 * (q - 1) ≤ 1260`) and filling the remaining proper divisors of
   `u2 = 3 ^ a0 * 5 * p ^ a2 * q ^ a3` gives full mod-3 coverage of `[0, sigma 1 u2 - u2]`.
4. If `sigma 1 u2 - u2 < 3 * (r - 1)`, then `D2 = 2 * u2 - sigma 1 u2 ∈ {6, 12}` and
   `u2 < 21,000,000`, which is eliminated by a 415-case finite check over 30 `(p, q)` pairs.
5. Lifting `u2.properDivisors` through `r ^ a4` and filling gives full mod-3 coverage of
   `[0, sigma 1 u3 - u3]` for `u3 = u2 * r ^ a4`.
6. Finally, if `3 * (s - 1) ≤ sigma 1 u3 - u3`, lifting through `s ^ a5` covers `E`.
   Otherwise `D3 = 2 * u3 - sigma 1 u3 = 6`, `3 * s < u3`, and `E ≤ 2 * u3 - 6 - s`,
   which is represented directly using `u3.properDivisors` together with `u3` or `3 * s`.
-/

open Finset ArithmeticFunction

namespace OMA.OddWeird6H3

/- ## Section 1: Pure `ℕ` divisor-sum and prime-power helpers -/

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e + p ^ (e + 1)

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum, isMultiplicative_sigma.map_one]
  | succ e ih =>
    rw [powSum, ih, sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    rw [Finset.sum_range_succ (fun k => p ^ k) (e + 1)]

lemma powSum_succ_eq (p e : ℕ) : powSum p (e + 1) = 1 + p * powSum p e := by
  induction e with
  | zero => simp [powSum]
  | succ e ih =>
    change powSum p (e + 1) + p ^ (e + 2) = 1 + p * (powSum p e + p ^ (e + 1))
    rw [ih, pow_succ']
    ring

lemma powSum_mul_pred_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    powSum p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [powSum, zero_add, pow_one, one_mul]
    omega
  | succ e ih =>
    rw [powSum, add_mul, add_assoc, add_comm (p ^ (e + 1) * (p - 1)) 1, ← add_assoc, ih]
    have hmul : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * p := by
      calc p ^ (e + 1) + p ^ (e + 1) * (p - 1)
          = p ^ (e + 1) * (1 + (p - 1)) := by ring
        _ = p ^ (e + 1) * p := by rw [Nat.add_sub_of_le hp]
    rw [hmul, ← pow_succ]

lemma powSum_mul_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    powSum p e * (p - 1) < p ^ e * p := by
  have h := powSum_mul_pred_add_one (by omega : 1 ≤ p) e
  rw [pow_succ] at h
  omega

lemma powSum_ge_pow (p e : ℕ) : p ^ e ≤ powSum p e := by
  cases e with
  | zero => simp [powSum]
  | succ e => simp [powSum]

lemma powSum_mono {p a b : ℕ} (h : a ≤ b) : powSum p a ≤ powSum p b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by simp [powSum])

lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e with
  | zero => simp [powSum]
  | succ e =>
    have := powSum_pos p e
    simp only [powSum]
    omega

lemma sigma_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

lemma coprime_pow_of_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  ((hp.coprime_iff_not_dvd).mpr (fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    omega)).pow a b

lemma not_dvd_of_coprime_dvd {m p x : ℕ} (hp : p.Prime) (hcop : Nat.Coprime m p)
    (hxm : x ∣ m) : ¬ p ∣ x := by
  intro hpx
  have hpm : p ∣ m := hpx.trans hxm
  have h1 : p ∣ Nat.gcd p m := Nat.dvd_gcd (dvd_refl p) hpm
  rw [hcop.symm.gcd_eq_one] at h1
  exact hp.not_dvd_one h1

lemma deficient_sigma_lt {m : ℕ} (hm : m.Deficient) : sigma 1 m < 2 * m := by
  unfold Nat.Deficient at hm
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma pseudoperfect_of_excess_subset {n : ℕ} (hn : 0 < n) (ha : n.Abundant)
    (hsub : ∃ T ⊆ n.properDivisors, (∑ d ∈ T, d) = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  obtain ⟨T, hT, hTsum⟩ := hsub
  have hab : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hab hTsum
  omega

lemma excess_bound_of_prime_pow_dvd {n u p e : ℕ}
    (hp : p.Prime) (hu : 0 < u) (he : 1 ≤ e) (hcop : Nat.Coprime u p)
    (hn : n = u * p ^ e) (hab : 2 * n ≤ sigma 1 n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n + p ≤ sigma 1 u := by
  set m := u * p ^ (e - 1)
  have hm_pos : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hmp : m * p = n := by
    rw [hn]
    dsimp [m]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
  have hm_lt : m < n := by
    rw [← hmp]
    calc m = m * 1 := (mul_one m).symm
      _ < m * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hm_pos
  have hm_def : sigma 1 m < 2 * m :=
    deficient_sigma_lt (hprim m (Nat.mem_properDivisors.mpr ⟨⟨p, hmp.symm⟩, hm_lt⟩))
  have hsig_m : sigma 1 m = sigma 1 u * powSum p (e - 1) := by
    dsimp [m]
    rw [sigma_mul_coprime (hcop.pow_right _), powSum_eq_sigma hp]
  have hsig_n : sigma 1 n = sigma 1 u + p * sigma 1 m := by
    rw [hn, sigma_mul_coprime (hcop.pow_right _), ← powSum_eq_sigma hp]
    have hps : powSum p e = 1 + p * powSum p (e - 1) := by
      have := powSum_succ_eq p (e - 1)
      rwa [Nat.sub_add_cancel he] at this
    rw [hps, hsig_m]
    ring
  have hp_mul : p * (sigma 1 m + 1) ≤ p * (2 * m) := Nat.mul_le_mul_left p hm_def
  have h2n : p * (2 * m) = 2 * n := by rw [← hmp]; ring
  have hp_mul' : p * sigma 1 m + p ≤ 2 * n := by linarith
  omega

lemma excess_lt_two_div_39 {n w a0 : ℕ}
    (ha0 : 3 ≤ a0) (hw : 0 < w) (hcop : Nat.Coprime 3 w)
    (hn : n = 3 ^ a0 * w) (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    39 * (sigma 1 n - 2 * n) < 2 * n := by
  set m := 3 ^ (a0 - 1) * w
  have hm_pos : 0 < m := Nat.mul_pos (pow_pos (by omega) _) hw
  have h3m : 3 * m = n := by
    rw [hn]
    dsimp [m]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a0)]
  have hm_lt : m < n := by omega
  have hm_def : sigma 1 m < 2 * m :=
    deficient_sigma_lt (hprim m (Nat.mem_properDivisors.mpr ⟨⟨3, by rw [← h3m, mul_comm]⟩, hm_lt⟩))
  have hsig_m : sigma 1 m = powSum 3 (a0 - 1) * sigma 1 w := by
    dsimp [m]
    rw [sigma_mul_coprime (hcop.pow_left _), powSum_eq_sigma Nat.prime_three]
  have hsig_n : sigma 1 n = powSum 3 a0 * sigma 1 w := by
    rw [hn, sigma_mul_coprime (hcop.pow_left _), powSum_eq_sigma Nat.prime_three]
  have h13_le : 13 ≤ powSum 3 (a0 - 1) := by
    have : powSum 3 2 = 13 := by decide
    rw [← this]
    exact powSum_mono (by omega)
  have hps : powSum 3 a0 = 1 + 3 * powSum 3 (a0 - 1) := by
    have := powSum_succ_eq 3 (a0 - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ a0)] at this
  have h13_40 : 13 * powSum 3 a0 ≤ 40 * powSum 3 (a0 - 1) := by omega
  have h13n : 13 * sigma 1 n ≤ 40 * sigma 1 m := by
    rw [hsig_n, hsig_m]
    calc 13 * (powSum 3 a0 * sigma 1 w)
        = (13 * powSum 3 a0) * sigma 1 w := by ring
      _ ≤ (40 * powSum 3 (a0 - 1)) * sigma 1 w := Nat.mul_le_mul_right _ h13_40
      _ = 40 * (powSum 3 (a0 - 1) * sigma 1 w) := by ring
  omega

/- ## Section 2: Mod-3 subset-sum coverage machinery -/

def CoversMod3 (E : Finset ℕ) (S : ℕ) : Prop :=
  (∑ d ∈ E, d) = S ∧ ∀ k : ℕ, 3 * k ≤ S → ∃ T ⊆ E, (∑ d ∈ T, d) = 3 * k

lemma coversMod3_insert {E : Finset ℕ} {S d : ℕ}
    (hcov : CoversMod3 E S) (hd_not : d ∉ E) (hd3 : 3 ∣ d) (hd_le : d ≤ S + 3) :
    CoversMod3 (insert d E) (S + d) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_insert hd_not, hcov.1, add_comm]
  · intro k hk
    by_cases hle : 3 * k ≤ S
    · obtain ⟨T, hTE, hTsum⟩ := hcov.2 k hle
      exact ⟨T, hTE.trans (Finset.subset_insert d E), hTsum⟩
    · obtain ⟨d', rfl⟩ := hd3
      have hkd : d' ≤ k := by omega
      have hrem : 3 * (k - d') ≤ S := by omega
      obtain ⟨T, hTE, hTsum⟩ := hcov.2 (k - d') hrem
      refine ⟨insert (3 * d') T, Finset.insert_subset_insert _ hTE, ?_⟩
      rw [Finset.sum_insert (fun hm => hd_not (hTE hm)), hTsum]
      omega

def reachMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
      let m := reachMask ds
      m ||| (m <<< d)

lemma subset_of_testBit_reachMask :
    ∀ (ds : List ℕ) (x : ℕ), ds.Nodup → (reachMask ds).testBit x = true →
      ∃ T ⊆ ds.toFinset, (∑ d ∈ T, d) = x
  | [], x, _, hx => by
    simp only [reachMask] at hx
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at hx
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, hx => by
    rw [List.nodup_cons] at hnd
    simp only [reachMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hx
    rcases hx with h1 | h2
    · obtain ⟨T, hT, hsum⟩ := subset_of_testBit_reachMask ds x hnd.2 h1
      refine ⟨T, fun y hy => ?_, hsum⟩
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hT hy)))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨T, hT, hsum⟩ := subset_of_testBit_reachMask ds (x - d) hnd.2 h2.2
      have hd_not : d ∉ T := fun hdT => hnd.1 (List.mem_toFinset.mp (hT hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hyT
        · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hT hyT)))
      · rw [Finset.sum_insert hd_not, hsum]
        omega

lemma base135_ok :
    (List.range 36).all (fun k => (reachMask [1, 3, 5, 9, 15, 27, 45]).testBit (3 * k)) = true := by
  decide

lemma coversMod3_135 : CoversMod3 (3 ^ 3 * 5).properDivisors 105 := by
  have hset : (3 ^ 3 * 5).properDivisors = ([1, 3, 5, 9, 15, 27, 45] : List ℕ).toFinset := by
    decide
  rw [hset]
  refine ⟨by decide, ?_⟩
  intro k hk
  have hk36 : k ∈ List.range 36 := List.mem_range.mpr (by omega)
  have hbit := List.all_eq_true.mp base135_ok k hk36
  exact subset_of_testBit_reachMask [1, 3, 5, 9, 15, 27, 45] (3 * k) (by decide) hbit

lemma properDivisors_3pow_5_succ (a : ℕ) :
    (3 ^ (a + 1) * 5).properDivisors =
      insert (5 * 3 ^ a) (insert (3 ^ (a + 1)) (3 ^ a * 5).properDivisors) := by
  ext d
  simp only [Finset.mem_insert, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hdvd, hlt⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hdvd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hx
    rcases (Nat.dvd_prime Nat.prime_five).mp hy with rfl | rfl
    · rw [mul_one]
      by_cases hia : i = a + 1
      · right; left; rw [hia]
      · right; right
        have hle : i ≤ a := by omega
        refine ⟨dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hle) 5, ?_⟩
        have h1 : 3 ^ i ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) hle
        have hpos : 0 < 3 ^ a := pow_pos (by omega) a
        omega
    · by_cases hia : i = a + 1
      · subst hia; omega
      · by_cases hi_eq : i = a
        · left; rw [hi_eq, mul_comm]
        · right; right
          have hlt_a : i < a := by omega
          refine ⟨mul_dvd_mul_right (Nat.pow_dvd_pow 3 hlt_a.le) 5, ?_⟩
          have hpow : 3 ^ i < 3 ^ a := Nat.pow_lt_pow_right (by omega) hlt_a
          omega
  · rintro (rfl | rfl | ⟨hdvd, hlt⟩)
    · refine ⟨⟨3, by rw [pow_succ]; ring⟩, ?_⟩
      have hpos : 0 < 3 ^ a := pow_pos (by omega) a
      rw [pow_succ]; omega
    · refine ⟨⟨5, rfl⟩, ?_⟩
      have hpos : 0 < 3 ^ (a + 1) := pow_pos (by omega) (a + 1)
      omega
    · refine ⟨hdvd.trans ⟨3, by rw [pow_succ]; ring⟩, ?_⟩
      have hpos : 0 < 3 ^ a := pow_pos (by omega) a
      rw [pow_succ]; omega

lemma coversMod3_3pow_5 {a : ℕ} (ha : 3 ≤ a) :
    CoversMod3 (3 ^ a * 5).properDivisors (4 * 3 ^ a - 3) := by
  induction a, ha using Nat.le_induction with
  | base => exact coversMod3_135
  | succ k hk ih =>
    rw [properDivisors_3pow_5_succ]
    have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have hnot1 : 3 ^ (k + 1) ∉ (3 ^ k * 5).properDivisors := by
      intro hmem
      have hdvd := (Nat.mem_properDivisors.mp hmem).1
      rw [pow_succ] at hdvd
      have h35 : 3 ∣ 5 := (Nat.mul_dvd_mul_iff_left (pow_pos (by omega) k)).mp hdvd
      omega
    have hnot2 : 5 * 3 ^ k ∉ insert (3 ^ (k + 1)) (3 ^ k * 5).properDivisors := by
      simp only [Finset.mem_insert, Nat.mem_properDivisors, not_or]
      refine ⟨?_, fun h => by omega⟩
      rw [pow_succ]
      intro heq
      have h53 : 5 = 3 := Nat.mul_right_cancel (pow_pos (by omega : 0 < 3) k) (by linarith)
      omega
    have hd1 : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
    have hd2 : 3 ∣ 5 * 3 ^ k := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 5
    have h1 := coversMod3_insert ih hnot1 hd1 (by rw [pow_succ]; omega)
    have h2 := coversMod3_insert h1 hnot2 hd2 (by rw [pow_succ]; omega)
    have hsum : 4 * 3 ^ k - 3 + 3 ^ (k + 1) + 5 * 3 ^ k = 4 * 3 ^ (k + 1) - 3 := by
      rw [pow_succ]; omega
    rwa [hsum] at h2

def liftPrimePow (E : Finset ℕ) (p : ℕ) : ℕ → Finset ℕ
  | 0 => E
  | e + 1 => E ∪ (liftPrimePow E p e).image (p * ·)

lemma mem_liftPrimePow {E : Finset ℕ} {p e d : ℕ} :
    d ∈ liftPrimePow E p e ↔ ∃ j ≤ e, ∃ x ∈ E, d = p ^ j * x := by
  induction e generalizing d with
  | zero =>
    simp [liftPrimePow]
  | succ e ih =>
    simp only [liftPrimePow, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (hx | ⟨y, ⟨j, hj, x, hx, rfl⟩, rfl⟩)
      · exact ⟨0, Nat.zero_le _, d, hx, by simp⟩
      · exact ⟨j + 1, Nat.succ_le_succ hj, x, hx, by rw [pow_succ', mul_assoc]⟩
    · rintro ⟨j, hj, x, hx, rfl⟩
      cases j with
      | zero => left; simpa using hx
      | succ j =>
        right
        exact ⟨p ^ j * x, ⟨j, Nat.le_of_succ_le_succ hj, x, hx, rfl⟩, by rw [pow_succ', mul_assoc]⟩

lemma liftPrimePow_subset_properDivisors {E : Finset ℕ} {m p e : ℕ}
    (hp : 0 < p) (hE : E ⊆ m.properDivisors) :
    liftPrimePow E p e ⊆ (m * p ^ e).properDivisors := by
  intro d hd
  obtain ⟨j, hj, x, hx, rfl⟩ := mem_liftPrimePow.mp hd
  obtain ⟨hxm, hxlt⟩ := Nat.mem_properDivisors.mp (hE hx)
  rw [Nat.mem_properDivisors]
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    exact mul_dvd_mul hxm (Nat.pow_dvd_pow p hj)
  · calc p ^ j * x < p ^ j * m := Nat.mul_lt_mul_of_pos_left hxlt (pow_pos hp j)
      _ = m * p ^ j := mul_comm _ _
      _ ≤ m * p ^ e := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hj)

lemma coversMod3_liftPrimePow {E : Finset ℕ} {S p : ℕ}
    (hp : 1 < p) (hcov : CoversMod3 E S) (hS3 : 3 ∣ S)
    (hfree : ∀ x ∈ E, ¬ p ∣ x) (hstep : 3 * (p - 1) ≤ S) :
    ∀ e : ℕ, CoversMod3 (liftPrimePow E p e) (powSum p e * S) := by
  intro e
  induction e with
  | zero => simpa [liftPrimePow, powSum] using hcov
  | succ e ih =>
    have hdisj : Disjoint E ((liftPrimePow E p e).image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hfree _ hx ⟨y, rfl⟩
    have hinj : Function.Injective (fun y : ℕ => p * y) :=
      fun _ _ h => Nat.mul_left_cancel (by omega) h
    have hsum_img : (∑ y ∈ (liftPrimePow E p e).image (p * ·), y) = p * (powSum p e * S) := by
      rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum, ih.1]
    refine ⟨?_, ?_⟩
    · rw [liftPrimePow, Finset.sum_union hdisj, hcov.1, hsum_img, powSum_succ_eq]
      ring
    · intro k hk
      obtain ⟨s0, hs0⟩ := hS3
      have hS_prev : powSum p e * S = 3 * (powSum p e * s0) := by rw [hs0]; ring
      set sp := powSum p e * s0
      have hk_le : k ≤ s0 + p * sp := by
        rw [powSum_succ_eq] at hk
        have : (1 + p * powSum p e) * S = 3 * (s0 + p * sp) := by
          dsimp [sp]; rw [hs0]; ring
        omega
      by_cases hdiv : k / p ≤ sp
      · have ha_le : 3 * (k / p) ≤ powSum p e * S := by rw [hS_prev]; omega
        have hb_le : 3 * (k % p) ≤ S := by
          have : k % p ≤ p - 1 := by
            have := Nat.mod_lt k (by omega : 0 < p)
            omega
          omega
        obtain ⟨T1, hT1, hT1sum⟩ := ih.2 (k / p) ha_le
        obtain ⟨T0, hT0, hT0sum⟩ := hcov.2 (k % p) hb_le
        have hdisjT : Disjoint T0 (T1.image (p * ·)) :=
          hdisj.mono hT0 (Finset.image_subset_image hT1)
        refine ⟨T0 ∪ T1.image (p * ·),
          Finset.union_subset_union hT0 (Finset.image_subset_image hT1), ?_⟩
        rw [Finset.sum_union hdisjT, hT0sum,
          Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum, hT1sum]
        have hdm := Nat.div_add_mod k p
        calc 3 * (k % p) + p * (3 * (k / p))
            = 3 * (p * (k / p) + k % p) := by ring
          _ = 3 * k := by rw [hdm]
      · have hpa_le : p * sp ≤ k := by
          have := Nat.mul_le_mul_left p (by omega : sp ≤ k / p)
          have := Nat.div_add_mod k p
          omega
        have ha_le : 3 * sp ≤ powSum p e * S := by rw [hS_prev]
        have hb_le : 3 * (k - p * sp) ≤ S := by rw [hs0]; omega
        obtain ⟨T1, hT1, hT1sum⟩ := ih.2 sp ha_le
        obtain ⟨T0, hT0, hT0sum⟩ := hcov.2 (k - p * sp) hb_le
        have hdisjT : Disjoint T0 (T1.image (p * ·)) :=
          hdisj.mono hT0 (Finset.image_subset_image hT1)
        refine ⟨T0 ∪ T1.image (p * ·),
          Finset.union_subset_union hT0 (Finset.image_subset_image hT1), ?_⟩
        rw [Finset.sum_union hdisjT, hT0sum,
          Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum, hT1sum]
        calc 3 * (k - p * sp) + p * (3 * sp)
            = 3 * ((k - p * sp) + p * sp) := by ring
          _ = 3 * k := by rw [Nat.sub_add_cancel hpa_le]

lemma coversMod3_union_fill {E G : Finset ℕ} {S : ℕ}
    (hcov : CoversMod3 E S) (hdisj : Disjoint E G)
    (hG : ∀ d ∈ G, 3 ∣ d ∧ d ≤ S) :
    CoversMod3 (E ∪ G) (S + ∑ d ∈ G, d) := by
  induction G using Finset.induction_on with
  | empty => simpa using hcov
  | @insert a G' ha ih =>
    have hdisj' : Disjoint E G' := hdisj.mono_right (Finset.subset_insert a G')
    have haE : a ∉ E := fun h => (Finset.disjoint_left.mp hdisj h) (Finset.mem_insert_self a G')
    have hG' : ∀ d ∈ G', 3 ∣ d ∧ d ≤ S := fun d hd => hG d (Finset.mem_insert_of_mem hd)
    have hprev := ih hdisj' hG'
    have ha_props := hG a (Finset.mem_insert_self a G')
    have ha_not : a ∉ E ∪ G' := by simp [haE, ha]
    have hins := coversMod3_insert hprev ha_not ha_props.1 (by omega)
    have hunion : insert a (E ∪ G') = E ∪ insert a G' := by
      rw [Finset.union_insert]
    have hsum : S + (∑ d ∈ G', d) + a = S + ∑ d ∈ insert a G', d := by
      rw [Finset.sum_insert ha]; omega
    rwa [hunion, hsum] at hins

lemma coversMod3_fill_properDivisors {u : ℕ} {E : Finset ℕ} {S : ℕ}
    (hsub : E ⊆ u.properDivisors) (hcov : CoversMod3 E S)
    (hrem : ∀ d ∈ u.properDivisors \ E, 3 ∣ d ∧ d ≤ S) :
    CoversMod3 u.properDivisors (sigma 1 u - u) := by
  have hfill := coversMod3_union_fill hcov Finset.disjoint_sdiff hrem
  rw [Finset.union_sdiff_of_subset hsub] at hfill
  have htot : S + ∑ d ∈ u.properDivisors \ E, d = sigma 1 u - u := by
    have h1 := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
    rw [hcov.1] at h1
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [sigma_one_apply]
    omega
  rwa [htot] at hfill

/- ## Section 3: Prime-list & 415-case finite check for Case R2 -/

def closePQ : List (ℕ × ℕ) :=
  [(11, 13), (11, 17), (11, 19), (11, 23), (11, 29), (11, 31), (11, 37), (11, 41),
   (11, 43), (11, 47), (11, 53), (11, 59), (11, 61), (11, 67), (11, 71), (11, 73),
   (11, 79), (11, 83), (11, 89), (11, 97), (11, 101), (11, 103),
   (13, 17), (13, 19), (13, 23), (13, 29), (13, 31), (13, 37),
   (17, 19), (17, 23)]

def checkNoSmallDef : Bool :=
  closePQ.all fun (p, q) =>
    ([3, 4, 5, 6, 7, 8, 9] : List ℕ).all fun a0 =>
      ([1, 2, 3] : List ℕ).all fun a2 =>
        ([1, 2, 3] : List ℕ).all fun a3 =>
          let u := 3 ^ a0 * 5 * p ^ a2 * q ^ a3
          let sg := powSum 3 a0 * 6 * powSum p a2 * powSum q a3
          decide (21000000 ≤ u ∨ 2 * u ≤ sg ∨ 13 ≤ 2 * u - sg)

lemma ok_noSmallDef : checkNoSmallDef = true := by decide

lemma prime_in_range_list {lo hi x : ℕ} {L : List ℕ} (hx : x.Prime) (hlo : lo < x) (hhi : x ≤ hi)
    (hchk : ∀ y ∈ Finset.Ioc lo hi, y ∉ L → ∃ d ∈ ([2, 3, 5, 7] : List ℕ), d ∣ y ∧ d < y) :
    x ∈ L := by
  by_contra hnot
  obtain ⟨d, hdmem, hddvd, hdlt⟩ := hchk x (Finset.mem_Ioc.mpr ⟨hlo, hhi⟩) hnot
  have hd1 : 1 < d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
    rcases hdmem with rfl | rfl | rfl | rfl <;> omega
  rcases hx.eq_one_or_self_of_dvd d hddvd with rfl | rfl <;> omega

lemma mem_closePQ {p q : ℕ} (hq : q.Prime) (hpq : p < q)
    (hcase : (p = 11 ∧ q ≤ 103) ∨ (p = 13 ∧ q ≤ 37) ∨ (p = 17 ∧ q ≤ 23)) :
    (p, q) ∈ closePQ := by
  rcases hcase with ⟨rfl, hqle⟩ | ⟨rfl, hqle⟩ | ⟨rfl, hqle⟩
  · have hmem : q ∈ ([13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
        79, 83, 89, 97, 101, 103] : List ℕ) :=
      prime_in_range_list hq hpq hqle (by decide)
    have hsub : ∀ x ∈ ([13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
        79, 83, 89, 97, 101, 103] : List ℕ), (11, x) ∈ closePQ := by decide
    exact hsub q hmem
  · have hmem : q ∈ ([17, 19, 23, 29, 31, 37] : List ℕ) :=
      prime_in_range_list hq hpq hqle (by decide)
    have hsub : ∀ x ∈ ([17, 19, 23, 29, 31, 37] : List ℕ), (13, x) ∈ closePQ := by decide
    exact hsub q hmem
  · have hmem : q ∈ ([19, 23] : List ℕ) :=
      prime_in_range_list hq hpq hqle (by decide)
    have hsub : ∀ x ∈ ([19, 23] : List ℕ), (17, x) ∈ closePQ := by decide
    exact hsub q hmem

lemma no_small_def_u2 {p q a0 a2 a3 : ℕ}
    (hq : q.Prime) (hp11 : 11 ≤ p) (hpq : p < q)
    (ha0 : 3 ≤ a0) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hcase : (p = 11 ∧ q ≤ 103) ∨ (p = 13 ∧ q ≤ 37) ∨ (p = 17 ∧ q ≤ 23))
    (hu_lt : 3 ^ a0 * 5 * p ^ a2 * q ^ a3 < 21000000)
    (hdef : powSum 3 a0 * 6 * powSum p a2 * powSum q a3 < 2 * (3 ^ a0 * 5 * p ^ a2 * q ^ a3)) :
    13 ≤ 2 * (3 ^ a0 * 5 * p ^ a2 * q ^ a3) -
      powSum 3 a0 * 6 * powSum p a2 * powSum q a3 := by
  have hq13 : 13 ≤ q := by
    have hq12 : q ≠ 12 := fun h => by subst h; exact absurd hq (by decide)
    omega
  have ha0_le : a0 ≤ 9 := by
    by_contra h
    have h1 : 3 ^ 10 ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 11 ≤ p ^ a2 := le_trans hp11 (Nat.le_self_pow (by omega) p)
    have h3 : 13 ≤ q ^ a3 := le_trans hq13 (Nat.le_self_pow (by omega) q)
    have hprod : 3 ^ 10 * 5 * 11 * 13 ≤ 3 ^ a0 * 5 * p ^ a2 * q ^ a3 := by
      have hm1 := Nat.mul_le_mul_right 5 h1
      have hm2 := Nat.mul_le_mul hm1 h2
      exact Nat.mul_le_mul hm2 h3
    norm_num at hprod
    omega
  have ha2_le : a2 ≤ 3 := by
    by_contra h
    have h1 : 3 ^ 3 ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) ha0
    have h2 : 11 ^ 4 ≤ p ^ a2 :=
      le_trans (Nat.pow_le_pow_left hp11 4) (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : 13 ≤ q ^ a3 := le_trans hq13 (Nat.le_self_pow (by omega) q)
    have hprod : 3 ^ 3 * 5 * 11 ^ 4 * 13 ≤ 3 ^ a0 * 5 * p ^ a2 * q ^ a3 := by
      have hm1 := Nat.mul_le_mul_right 5 h1
      have hm2 := Nat.mul_le_mul hm1 h2
      exact Nat.mul_le_mul hm2 h3
    norm_num at hprod
    omega
  have ha3_le : a3 ≤ 3 := by
    by_contra h
    have h1 : 3 ^ 3 ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) ha0
    have h2 : 11 ≤ p ^ a2 := le_trans hp11 (Nat.le_self_pow (by omega) p)
    have h3 : 13 ^ 4 ≤ q ^ a3 :=
      le_trans (Nat.pow_le_pow_left hq13 4) (Nat.pow_le_pow_right (by omega) (by omega))
    have hprod : 3 ^ 3 * 5 * 11 * 13 ^ 4 ≤ 3 ^ a0 * 5 * p ^ a2 * q ^ a3 := by
      have hm1 := Nat.mul_le_mul_right 5 h1
      have hm2 := Nat.mul_le_mul hm1 h2
      exact Nat.mul_le_mul hm2 h3
    norm_num at hprod
    omega
  have hpq_mem : (p, q) ∈ closePQ := mem_closePQ hq hpq hcase
  have ha0_mem : a0 ∈ ([3, 4, 5, 6, 7, 8, 9] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have ha2_mem : a2 ∈ ([1, 2, 3] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have ha3_mem : a3 ∈ ([1, 2, 3] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have h1 := List.all_eq_true.mp ok_noSmallDef (p, q) hpq_mem
  have h2 := List.all_eq_true.mp h1 a0 ha0_mem
  have h3 := List.all_eq_true.mp h2 a2 ha2_mem
  have h4 := List.all_eq_true.mp h3 a3 ha3_mem
  simp only [decide_eq_true_eq] at h4
  omega

/- ## Section 4: Factorization extraction from `n.primeFactors.sort = [3, 5, p, q, r, s]` -/

lemma factorization_of_sort6 {n p q r s : ℕ}
    (hn0 : n ≠ 0) (hsort : n.primeFactors.sort = [3, 5, p, q, r, s]) (he5 : n.factorization 5 = 1) :
    p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
    5 < p ∧ p < q ∧ q < r ∧ r < s ∧
    1 ≤ n.factorization p ∧ 1 ≤ n.factorization q ∧ 1 ≤ n.factorization r ∧ 1 ≤ n.factorization s ∧
    n = 3 ^ n.factorization 3 * 5 * p ^ n.factorization p *
      q ^ n.factorization q * r ^ n.factorization r * s ^ n.factorization s := by
  have hpw := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at hpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hpw
  obtain ⟨_, h5p, hpq, hqr, hrs⟩ := hpw
  have hmem_pf : ∀ x : ℕ, x ∈ n.primeFactors ↔ x ∈ ([3, 5, p, q, r, s] : List ℕ) := fun x => by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]
  have hp_of : ∀ x ∈ ([3, 5, p, q, r, s] : List ℕ), x.Prime ∧ 1 ≤ n.factorization x := by
    intro x hx
    have hpf := (hmem_pf x).mpr hx
    have hpr := Nat.prime_of_mem_primeFactors hpf
    exact ⟨hpr, hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpf)⟩
  obtain ⟨hp, hfp⟩ := hp_of p (by simp)
  obtain ⟨hq, hfq⟩ := hp_of q (by simp)
  obtain ⟨hr, hfr⟩ := hp_of r (by simp)
  obtain ⟨hs, hfs⟩ := hp_of s (by simp)
  have hpf_eq : n.primeFactors = ({3, 5, p, q, r, s} : Finset ℕ) := by
    ext x
    simp [hmem_pf]
  have hprod : ∏ x ∈ n.primeFactors, x ^ n.factorization x = n := by
    have := Nat.prod_factorization_pow_eq_self hn0
    rwa [Finsupp.prod, Nat.support_factorization] at this
  rw [hpf_eq] at hprod
  have h5p' : 5 < p := h5p.1
  have hpq' : p < q := hpq.1
  have hqr' : q < r := hqr.1
  have hrs' : r < s := hrs.1
  have hne3 : (3 : ℕ) ∉ ({5, p, q, r, s} : Finset ℕ) := by simp; omega
  have hne5 : (5 : ℕ) ∉ ({p, q, r, s} : Finset ℕ) := by simp; omega
  have hnep : p ∉ ({q, r, s} : Finset ℕ) := by simp; omega
  have hneq : q ∉ ({r, s} : Finset ℕ) := by simp; omega
  have hner : r ∉ ({s} : Finset ℕ) := by simp; omega
  rw [Finset.prod_insert hne3, Finset.prod_insert hne5, Finset.prod_insert hnep,
      Finset.prod_insert hneq, Finset.prod_insert hner,
      Finset.prod_singleton, he5, pow_one] at hprod
  exact ⟨hp, hq, hr, hs, h5p', hpq', hqr', hrs', hfp, hfq, hfr, hfs, hprod.symm.trans (by ring)⟩

/- ## Section 5: Main theorem -/

lemma q_lt_421 {n p q r s a0 a2 a3 a4 a5 : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp11 : 11 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hn : n = 3 ^ a0 * 5 * p ^ a2 * q ^ a3 * r ^ a4 * s ^ a5)
    (hab : 2 * n < sigma 1 n) : q < 421 := by
  by_contra hq_ge
  push Not at hq_ge
  have hr_ge : 423 ≤ r := by
    have hne : q + 1 ≠ r := fun heq => by
      have hq_odd : q % 2 = 1 := by
        rcases hq.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      have hr_odd : r % 2 = 1 := by
        rcases hr.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      omega
    omega
  have hs_ge : 425 ≤ s := by
    have hne : r + 1 ≠ s := fun heq => by
      have hr_odd : r % 2 = 1 := by
        rcases hr.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      have hs_odd : s % 2 = 1 := by
        rcases hs.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      omega
    omega
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hsig : sigma 1 n = powSum 3 a0 * 6 * powSum p a2 * powSum q a3 * powSum r a4 * powSum s a5 := by
    rw [hn]
    have c1 : Nat.Coprime (3 ^ a0) 5 := by
      simpa using coprime_pow_of_lt (a := a0) (b := 1) hp3 hp5 (by omega)
    have c2 : Nat.Coprime (3 ^ a0 * 5) (p ^ a2) :=
      (coprime_pow_of_lt hp3 hp (by omega)).mul_left
        (by simpa using coprime_pow_of_lt (a := 1) (b := a2) hp5 hp (by omega))
    have c3 : Nat.Coprime (3 ^ a0 * 5 * p ^ a2) (q ^ a3) :=
      ((coprime_pow_of_lt hp3 hq (by omega)).mul_left
        (by simpa using coprime_pow_of_lt (a := 1) (b := a3) hp5 hq (by omega))).mul_left
        (coprime_pow_of_lt hp hq hpq)
    have c4 : Nat.Coprime (3 ^ a0 * 5 * p ^ a2 * q ^ a3) (r ^ a4) :=
      (((coprime_pow_of_lt hp3 hr (by omega)).mul_left
        (by simpa using coprime_pow_of_lt (a := 1) (b := a4) hp5 hr (by omega))).mul_left
        (coprime_pow_of_lt hp hr (by omega))).mul_left (coprime_pow_of_lt hq hr hqr)
    have c5 : Nat.Coprime (3 ^ a0 * 5 * p ^ a2 * q ^ a3 * r ^ a4) (s ^ a5) :=
      ((((coprime_pow_of_lt hp3 hs (by omega)).mul_left
        (by simpa using coprime_pow_of_lt (a := 1) (b := a5) hp5 hs (by omega))).mul_left
        (coprime_pow_of_lt hp hs (by omega))).mul_left (coprime_pow_of_lt hq hs (by omega))).mul_left
        (coprime_pow_of_lt hr hs hrs)
    rw [sigma_mul_coprime c5, sigma_mul_coprime c4, sigma_mul_coprime c3,
        sigma_mul_coprime c2, sigma_mul_coprime c1]
    have h5 : sigma 1 5 = 6 := by decide
    rw [h5, ← powSum_eq_sigma hp3, ← powSum_eq_sigma hp, ← powSum_eq_sigma hq,
        ← powSum_eq_sigma hr, ← powSum_eq_sigma hs]
  have b3 : powSum 3 a0 * 2 ≤ 3 ^ a0 * 3 := (powSum_mul_pred_lt (by omega : 1 < 3) a0).le
  have bp : powSum p a2 * 10 ≤ p ^ a2 * 11 := by
    have h1 := (powSum_mul_pred_lt hp.one_lt a2).le
    have h2 : p * 10 ≤ (p - 1) * 11 := by omega
    have h3 : powSum p a2 * ((p - 1) * 10) ≤ p ^ a2 * (p * 10) := by
      calc powSum p a2 * ((p - 1) * 10) = (powSum p a2 * (p - 1)) * 10 := by ring
        _ ≤ (p ^ a2 * p) * 10 := Nat.mul_le_mul_right 10 h1
        _ = p ^ a2 * (p * 10) := by ring
    have h4 : p ^ a2 * (p * 10) ≤ p ^ a2 * ((p - 1) * 11) := Nat.mul_le_mul_left _ h2
    have h5 : (powSum p a2 * 10) * (p - 1) ≤ (p ^ a2 * 11) * (p - 1) := by linarith
    exact Nat.le_of_mul_le_mul_right h5 (by omega)
  have bq : powSum q a3 * 420 ≤ q ^ a3 * 421 := by
    have h1 := (powSum_mul_pred_lt hq.one_lt a3).le
    have h2 : q * 420 ≤ (q - 1) * 421 := by
      have hsub : (q - 1) * 421 + 421 = q * 421 := by
        calc (q - 1) * 421 + 421 = (q - 1 + 1) * 421 := by ring
          _ = q * 421 := by rw [Nat.sub_add_cancel (by omega)]
      linarith only [hsub, hq_ge]
    have h3 : (powSum q a3 * 420) * (q - 1) ≤ (q ^ a3 * 421) * (q - 1) := by
      calc (powSum q a3 * 420) * (q - 1) = (powSum q a3 * (q - 1)) * 420 := by ring
        _ ≤ (q ^ a3 * q) * 420 := Nat.mul_le_mul_right 420 h1
        _ = q ^ a3 * (q * 420) := by ring
        _ ≤ q ^ a3 * ((q - 1) * 421) := Nat.mul_le_mul_left _ h2
        _ = (q ^ a3 * 421) * (q - 1) := by ring
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have br : powSum r a4 * 422 ≤ r ^ a4 * 423 := by
    have h1 := (powSum_mul_pred_lt hr.one_lt a4).le
    have h2 : r * 422 ≤ (r - 1) * 423 := by
      have hsub : (r - 1) * 423 + 423 = r * 423 := by
        calc (r - 1) * 423 + 423 = (r - 1 + 1) * 423 := by ring
          _ = r * 423 := by rw [Nat.sub_add_cancel (by omega)]
      linarith only [hsub, hr_ge]
    have h3 : (powSum r a4 * 422) * (r - 1) ≤ (r ^ a4 * 423) * (r - 1) := by
      calc (powSum r a4 * 422) * (r - 1) = (powSum r a4 * (r - 1)) * 422 := by ring
        _ ≤ (r ^ a4 * r) * 422 := Nat.mul_le_mul_right 422 h1
        _ = r ^ a4 * (r * 422) := by ring
        _ ≤ r ^ a4 * ((r - 1) * 423) := Nat.mul_le_mul_left _ h2
        _ = (r ^ a4 * 423) * (r - 1) := by ring
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have bs : powSum s a5 * 424 ≤ s ^ a5 * 425 := by
    have h1 := (powSum_mul_pred_lt hs.one_lt a5).le
    have h2 : s * 424 ≤ (s - 1) * 425 := by
      have hsub : (s - 1) * 425 + 425 = s * 425 := by
        calc (s - 1) * 425 + 425 = (s - 1 + 1) * 425 := by ring
          _ = s * 425 := by rw [Nat.sub_add_cancel (by omega)]
      linarith only [hsub, hs_ge]
    have h3 : (powSum s a5 * 424) * (s - 1) ≤ (s ^ a5 * 425) * (s - 1) := by
      calc (powSum s a5 * 424) * (s - 1) = (powSum s a5 * (s - 1)) * 424 := by ring
        _ ≤ (s ^ a5 * s) * 424 := Nat.mul_le_mul_right 424 h1
        _ = s ^ a5 * (s * 424) := by ring
        _ ≤ s ^ a5 * ((s - 1) * 425) := Nat.mul_le_mul_left _ h2
        _ = (s ^ a5 * 425) * (s - 1) := by ring
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hmul : (powSum 3 a0 * 2) * (powSum p a2 * 10) * (powSum q a3 * 420) *
      (powSum r a4 * 422) * (powSum s a5 * 424) ≤
      (3 ^ a0 * 3) * (p ^ a2 * 11) * (q ^ a3 * 421) * (r ^ a4 * 423) * (s ^ a5 * 425) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b3 bp) bq) br) bs
  have hstep : sigma 1 n * (2 * 5 * 10 * 420 * 422 * 424) ≤
      n * (3 * 6 * 11 * 421 * 423 * 425) := by
    rw [hsig, hn]
    calc powSum 3 a0 * 6 * powSum p a2 * powSum q a3 * powSum r a4 * powSum s a5 *
          (2 * 5 * 10 * 420 * 422 * 424)
        = 30 * ((powSum 3 a0 * 2) * (powSum p a2 * 10) * (powSum q a3 * 420) *
            (powSum r a4 * 422) * (powSum s a5 * 424)) := by ring
      _ ≤ 30 * ((3 ^ a0 * 3) * (p ^ a2 * 11) * (q ^ a3 * 421) *
            (r ^ a4 * 423) * (s ^ a5 * 425)) := Nat.mul_le_mul_left 30 hmul
      _ = 3 ^ a0 * 5 * p ^ a2 * q ^ a3 * r ^ a4 * s ^ a5 *
            (3 * 6 * 11 * 421 * 423 * 425) := by ring
  have hconst : 3 * 6 * 11 * 421 * 423 * 425 ≤ 2 * (2 * 5 * 10 * 420 * 422 * 424) := by decide
  have hle : sigma 1 n * (2 * 5 * 10 * 420 * 422 * 424) ≤
      (2 * n) * (2 * 5 * 10 * 420 * 422 * 424) := by
    calc sigma 1 n * (2 * 5 * 10 * 420 * 422 * 424)
        ≤ n * (3 * 6 * 11 * 421 * 423 * 425) := hstep
      _ ≤ n * (2 * (2 * 5 * 10 * 420 * 422 * 424)) := Nat.mul_le_mul_left n hconst
      _ = (2 * n) * (2 * 5 * 10 * 420 * 422 * 424) := by ring
  have hfinal := Nat.le_of_mul_le_mul_right hle (by decide : 0 < 2 * 5 * 10 * 420 * 422 * 424)
  omega

lemma hr_step_bound {n p q r s a0 a2 a3 a4 a5 : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp11 : 11 ≤ p) (hpq : p < q) (hrs : r < s) (hq13 : 13 ≤ q)
    (ha0 : 3 ≤ a0) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hsize : n < 10 ^ 21) (hab : 2 * n < sigma 1 n)
    (hn_u2 : n = (3 ^ a0 * 5 * p ^ a2 * q ^ a3) * (r ^ a4 * s ^ a5))
    (hsig_u2 : sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3) =
      powSum 3 a0 * 6 * powSum p a2 * powSum q a3)
    (hsig_n : sigma 1 n = sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3) * powSum r a4 * powSum s a5)
    (h3_u2 : 3 ∣ 3 ^ a0 * 5 * p ^ a2 * q ^ a3)
    (h6_sig_u2 : 6 ∣ sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3))
    (hu2_def : sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3) < 2 * (3 ^ a0 * 5 * p ^ a2 * q ^ a3))
    (h9Su2 : 7 * (3 ^ a0 * 5 * p ^ a2 * q ^ a3) ≤
      9 * (sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3) - 3 ^ a0 * 5 * p ^ a2 * q ^ a3)) :
    3 * (r - 1) ≤ sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3) - 3 ^ a0 * 5 * p ^ a2 * q ^ a3 := by
  set u2 := 3 ^ a0 * 5 * p ^ a2 * q ^ a3
  by_contra hr_big
  push Not at hr_big
  set D2 := 2 * u2 - sigma 1 u2
  have hD2_pos : 0 < D2 := by omega
  have h6_D2 : 6 ∣ D2 := Nat.dvd_sub (mul_dvd_mul_left 2 h3_u2) h6_sig_u2
  have hbr := powSum_mul_pred_lt hr.one_lt a4
  have hbs := powSum_mul_pred_lt hs.one_lt a5
  have hmul_rs : (powSum r a4 * (r - 1)) * (powSum s a5 * (s - 1)) <
      (r ^ a4 * r) * (s ^ a5 * s) := Nat.mul_lt_mul'' hbr hbs
  have hsu2_pos : 0 < sigma 1 u2 := by
    rw [hsig_u2]
    have := powSum_pos 3 a0; have := powSum_pos p a2; have := powSum_pos q a3
    positivity
  have hlt_full := Nat.mul_lt_mul_of_pos_left hmul_rs hsu2_pos
  have h1 : sigma 1 n * ((r - 1) * (s - 1)) =
      sigma 1 u2 * ((powSum r a4 * (r - 1)) * (powSum s a5 * (s - 1))) := by
    rw [hsig_n]; ring
  have h2 : sigma 1 u2 * ((r ^ a4 * r) * (s ^ a5 * s)) =
      (sigma 1 u2 * r * s) * (r ^ a4 * s ^ a5) := by ring
  have h2n_lt : 2 * n * ((r - 1) * (s - 1)) < sigma 1 n * ((r - 1) * (s - 1)) :=
    Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by have := hr.one_lt; omega) (by have := hs.one_lt; omega))
  have hn_rw : 2 * n * ((r - 1) * (s - 1)) =
      (2 * u2 * (r - 1) * (s - 1)) * (r ^ a4 * s ^ a5) := by rw [hn_u2]; ring
  have hleft : (2 * u2 * (r - 1) * (s - 1)) * (r ^ a4 * s ^ a5) <
      (sigma 1 u2 * r * s) * (r ^ a4 * s ^ a5) := by
    linarith only [h2n_lt, hn_rw, h1, h2, hlt_full]
  have hcore : 2 * u2 * (r - 1) * (s - 1) < sigma 1 u2 * r * s :=
    Nat.lt_of_mul_lt_mul_right hleft
  have hD2_rs : D2 * (r * s) < 2 * u2 * (r + s) := by
    have heq1 : sigma 1 u2 + D2 = 2 * u2 := by omega
    set r1 := r - 1
    set s1 := s - 1
    have hr_eq : r = r1 + 1 := by have := hr.pos; omega
    have hs_eq : s = s1 + 1 := by have := hs.pos; omega
    rw [hr_eq, hs_eq] at hcore ⊢
    have hmul : (sigma 1 u2 + D2) * ((r1 + 1) * (s1 + 1)) = 2 * u2 * ((r1 + 1) * (s1 + 1)) :=
      congrArg (· * ((r1 + 1) * (s1 + 1))) heq1
    have hexp1 : (sigma 1 u2 + D2) * ((r1 + 1) * (s1 + 1)) =
        sigma 1 u2 * (r1 + 1) * (s1 + 1) + D2 * ((r1 + 1) * (s1 + 1)) := by ring
    have hexp2 : 2 * u2 * ((r1 + 1) * (s1 + 1)) =
        2 * u2 * r1 * s1 + 2 * u2 * (r1 + s1 + 1) := by ring
    have hexp3 : 2 * u2 * (r1 + s1 + 1) ≤ 2 * u2 * (r1 + 1 + (s1 + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hD2_r : D2 * r < 4 * u2 := by
    have h1' : r + s < 2 * s := by omega
    have hu2_pos : 0 < u2 := by omega
    have h2' : 2 * u2 * (r + s) < 2 * u2 * (2 * s) := Nat.mul_lt_mul_of_pos_left h1' (by omega)
    have h3' : (D2 * r) * s < (4 * u2) * s := by
      calc (D2 * r) * s = D2 * (r * s) := by ring
        _ < 2 * u2 * (r + s) := hD2_rs
        _ < 2 * u2 * (2 * s) := h2'
        _ = (4 * u2) * s := by ring
    exact Nat.lt_of_mul_lt_mul_right h3'
  have hD2_le12 : D2 ≤ 12 := by
    have h7 : 7 * u2 < 27 * r := by omega
    have h8 : (7 * D2) * u2 < 108 * u2 := by
      calc (7 * D2) * u2 = D2 * (7 * u2) := by ring
        _ < D2 * (27 * r) := Nat.mul_lt_mul_of_pos_left h7 hD2_pos
        _ = 27 * (D2 * r) := by ring
        _ < 27 * (4 * u2) := Nat.mul_lt_mul_of_pos_left hD2_r (by omega)
        _ = 108 * u2 := by ring
    have h9 : 7 * D2 < 108 := Nat.lt_of_mul_lt_mul_right h8
    obtain ⟨k, hk⟩ := h6_D2
    omega
  have h3r : u2 - 8 ≤ 3 * r := by omega
  have h3s : u2 - 5 ≤ 3 * s := by omega
  have hu2_ge : 19305 ≤ u2 := by
    have h3a : 27 ≤ 3 ^ a0 := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) ha0
    have hp_le : 11 ≤ p ^ a2 := le_trans hp11 (Nat.le_self_pow (by omega) p)
    have hq_le : 13 ≤ q ^ a3 := le_trans hq13 (Nat.le_self_pow (by omega) q)
    dsimp [u2]
    calc 19305 = 27 * 5 * 11 * 13 := by decide
      _ ≤ 3 ^ a0 * 5 * p ^ a2 * q ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 5 h3a) hp_le) hq_le
  have hu2_lt : u2 < 21000000 := by
    by_contra hbig
    push Not at hbig
    have hurs : u2 * r * s ≤ n := by
      rw [hn_u2]
      have hr_le : r ≤ r ^ a4 := Nat.le_self_pow (by omega) r
      have hs_le : s ≤ s ^ a5 := Nat.le_self_pow (by omega) s
      calc u2 * r * s = u2 * (r * s) := by ring
        _ ≤ u2 * (r ^ a4 * s ^ a5) := Nat.mul_le_mul_left u2 (Nat.mul_le_mul hr_le hs_le)
    have h9n : u2 * (u2 - 8) * (u2 - 5) ≤ 9 * n := by
      calc u2 * (u2 - 8) * (u2 - 5)
          = u2 * ((u2 - 8) * (u2 - 5)) := by ring
        _ ≤ u2 * ((3 * r) * (3 * s)) := Nat.mul_le_mul_left u2 (Nat.mul_le_mul h3r h3s)
        _ = 9 * (u2 * r * s) := by ring
        _ ≤ 9 * n := Nat.mul_le_mul_left 9 hurs
    have hcube : 9 * 10 ^ 21 ≤ u2 * (u2 - 8) * (u2 - 5) := by
      have hc1 : 21000000 - 8 ≤ u2 - 8 := by omega
      have hc2 : 21000000 - 5 ≤ u2 - 5 := by omega
      calc 9 * 10 ^ 21 ≤ 21000000 * (21000000 - 8) * (21000000 - 5) := by decide
        _ ≤ u2 * (u2 - 8) * (u2 - 5) := Nat.mul_le_mul (Nat.mul_le_mul hbig hc1) hc2
    omega
  have hu2_ab_ub : sigma 1 u2 * (10 * (p - 1) * (q - 1)) < u2 * (18 * p * q) := by
    have b3 := powSum_mul_pred_lt (by omega : 1 < 3) a0
    have bp := powSum_mul_pred_lt hp.one_lt a2
    have bq := powSum_mul_pred_lt hq.one_lt a3
    have hm := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' b3 bp) bq
    rw [hsig_u2]
    dsimp [u2]
    calc powSum 3 a0 * 6 * powSum p a2 * powSum q a3 * (10 * (p - 1) * (q - 1))
        = 30 * ((powSum 3 a0 * 2) * (powSum p a2 * (p - 1)) * (powSum q a3 * (q - 1))) := by ring
      _ < 30 * ((3 ^ a0 * 3) * (p ^ a2 * p) * (q ^ a3 * q)) := Nat.mul_lt_mul_of_pos_left hm (by omega)
      _ = 3 ^ a0 * 5 * p ^ a2 * q ^ a3 * (18 * p * q) := by ring
  have h1_pq : (2 * u2 - 12) * (10 * (p - 1) * (q - 1)) < u2 * (18 * p * q) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2 * u2 - 12 ≤ sigma 1 u2)) hu2_ab_ub
  have hclose : (p = 11 ∧ q ≤ 103) ∨ (p = 13 ∧ q ≤ 37) ∨ (p = 17 ∧ q ≤ 23) := by
    have h2' : 38598 * (10 * (p - 1) * (q - 1)) < 19305 * (18 * p * q) := by
      have hlow : 38598 * u2 ≤ 19305 * (2 * u2 - 12) := by omega
      have hmul1 : (38598 * (10 * (p - 1) * (q - 1))) * u2 ≤
          (19305 * (2 * u2 - 12)) * (10 * (p - 1) * (q - 1)) := by
        calc (38598 * (10 * (p - 1) * (q - 1))) * u2
            = (38598 * u2) * (10 * (p - 1) * (q - 1)) := by ring
          _ ≤ (19305 * (2 * u2 - 12)) * (10 * (p - 1) * (q - 1)) := Nat.mul_le_mul_right _ hlow
      have hmul2 : (19305 * (2 * u2 - 12)) * (10 * (p - 1) * (q - 1)) <
          (19305 * (18 * p * q)) * u2 := by
        calc (19305 * (2 * u2 - 12)) * (10 * (p - 1) * (q - 1))
            = 19305 * ((2 * u2 - 12) * (10 * (p - 1) * (q - 1))) := by ring
          _ < 19305 * (u2 * (18 * p * q)) := Nat.mul_lt_mul_of_pos_left h1_pq (by omega)
          _ = (19305 * (18 * p * q)) * u2 := by ring
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul1 hmul2)
    by_cases hp11_eq : p = 11
    · left; refine ⟨hp11_eq, ?_⟩; subst hp11_eq; omega
    · by_cases hp13_eq : p = 13
      · right; left; refine ⟨hp13_eq, ?_⟩; subst hp13_eq
        have hq40 : q ≤ 40 := by omega
        have hqne : q ≠ 38 ∧ q ≠ 39 ∧ q ≠ 40 := by
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> exact absurd hq (by decide)
        omega
      · by_cases hp17_eq : p = 17
        · right; right; refine ⟨hp17_eq, ?_⟩; subst hp17_eq; omega
        · exfalso
          have hp19 : 19 ≤ p := by
            have : p ≠ 12 ∧ p ≠ 14 ∧ p ≠ 15 ∧ p ≠ 16 ∧ p ≠ 18 := by
              refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> exact absurd hp (by decide)
            omega
          have hq23 : 23 ≤ q := by
            have : q ≠ 20 ∧ q ≠ 21 ∧ q ≠ 22 := by
              refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> exact absurd hq (by decide)
            omega
          set p1 := p - 1
          set q1 := q - 1
          have hp_eq : p = p1 + 1 := by omega
          have hq_eq : q = q1 + 1 := by omega
          have hp1_ge : 18 ≤ p1 := by omega
          have hq1_ge : 22 ≤ q1 := by omega
          rw [hp_eq, hq_eq] at h2'
          have hm1 : 18 * q1 ≤ p1 * q1 := Nat.mul_le_mul_right q1 hp1_ge
          have hm2 : 22 * p1 ≤ p1 * q1 := by rw [mul_comm p1 q1]; exact Nat.mul_le_mul_right p1 hq1_ge
          have hm3 : 396 ≤ p1 * q1 := Nat.mul_le_mul hp1_ge hq1_ge
          have hexp : 19305 * (18 * (p1 + 1) * (q1 + 1)) =
              347490 * (p1 * q1) + 347490 * p1 + 347490 * q1 + 347490 := by ring
          have hlhs : 38598 * (10 * p1 * q1) = 385980 * (p1 * q1) := by ring
          omega
  have h13 := no_small_def_u2 hq hp11 hpq ha0 ha2 ha3 hclose hu2_lt
    (by simpa [u2, hsig_u2] using hu2_def)
  have hD2_eq : D2 = 2 * (3 ^ a0 * 5 * p ^ a2 * q ^ a3) -
      powSum 3 a0 * 6 * powSum p a2 * powSum q a3 := by
    dsimp [D2, u2]; rw [hsig_u2]
  omega

lemma case_S2_subset {n u3 s a5 : ℕ}
    (hs : s.Prime) (hs19 : 19 ≤ s) (ha5 : 1 ≤ a5) (hu3_pos : 0 < u3)
    (hn_u3 : n = u3 * s ^ a5) (hsig_n : sigma 1 n = sigma 1 u3 * powSum s a5)
    (hsu3_pos : 0 < sigma 1 u3) (hcop_u3_s : Nat.Coprime u3 s)
    (hab : 2 * n < sigma 1 n) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hu3_def : sigma 1 u3 < 2 * u3) (h3_u3 : 3 ∣ u3)
    (h6_sig_u3 : 6 ∣ sigma 1 u3) (h3_E : 3 ∣ sigma 1 n - 2 * n)
    (h9Su3 : 7 * u3 ≤ 9 * (sigma 1 u3 - u3))
    (hcov_u3 : CoversMod3 u3.properDivisors (sigma 1 u3 - u3))
    (hs_step : sigma 1 u3 - u3 < 3 * (s - 1)) :
    ∃ T ⊆ n.properDivisors, (∑ d ∈ T, d) = sigma 1 n - 2 * n := by
  set D3 := 2 * u3 - sigma 1 u3
  have hD3_pos : 0 < D3 := by omega
  have h6_D3 : 6 ∣ D3 := Nat.dvd_sub (mul_dvd_mul_left 2 h3_u3) h6_sig_u3
  have hD3_s : D3 * s < 2 * u3 := by
    have hbs := powSum_mul_pred_lt hs.one_lt a5
    have h1 : sigma 1 n * (s - 1) < sigma 1 u3 * (s ^ a5 * s) := by
      rw [hsig_n, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hbs hsu3_pos
    have h2 : 2 * n * (s - 1) < sigma 1 n * (s - 1) :=
      Nat.mul_lt_mul_of_pos_right hab (by omega)
    have h3 : (2 * u3 * (s - 1)) * s ^ a5 < (sigma 1 u3 * s) * s ^ a5 := by
      have heq1 : 2 * n * (s - 1) = (2 * u3 * (s - 1)) * s ^ a5 := by rw [hn_u3]; ring
      have heq2 : sigma 1 u3 * (s ^ a5 * s) = (sigma 1 u3 * s) * s ^ a5 := by ring
      linarith only [h1, h2, heq1, heq2]
    have h4 : 2 * u3 * (s - 1) < sigma 1 u3 * s := Nat.lt_of_mul_lt_mul_right h3
    have h5 : sigma 1 u3 + D3 = 2 * u3 := by omega
    set s1 := s - 1
    have hs_eq : s = s1 + 1 := by omega
    rw [hs_eq] at h4 ⊢
    have hmul : (sigma 1 u3 + D3) * (s1 + 1) = 2 * u3 * (s1 + 1) :=
      congrArg (· * (s1 + 1)) h5
    have hexp1 : (sigma 1 u3 + D3) * (s1 + 1) = sigma 1 u3 * (s1 + 1) + D3 * (s1 + 1) := by ring
    have hexp2 : 2 * u3 * (s1 + 1) = 2 * u3 * s1 + 2 * u3 := by ring
    omega
  have hD3_eq6 : D3 = 6 := by
    have h7 : 7 * u3 < 27 * s := by omega
    have h8 : (7 * D3) * u3 < 54 * u3 := by
      calc (7 * D3) * u3 = D3 * (7 * u3) := by ring
        _ < D3 * (27 * s) := Nat.mul_lt_mul_of_pos_left h7 hD3_pos
        _ = 27 * (D3 * s) := by ring
        _ < 27 * (2 * u3) := Nat.mul_lt_mul_of_pos_left hD3_s (by omega)
        _ = 54 * u3 := by ring
    have h9 : 7 * D3 < 54 := Nat.lt_of_mul_lt_mul_right h8
    obtain ⟨k, hk⟩ := h6_D3
    omega
  have hSu3_eq : sigma 1 u3 - u3 = u3 - 6 := by omega
  have h3s_lt : 3 * s < u3 := by
    rw [hD3_eq6] at hD3_s
    omega
  have hE_ub : sigma 1 n - 2 * n + s ≤ sigma 1 u3 :=
    excess_bound_of_prime_pow_dvd hs hu3_pos ha5 hcop_u3_s hn_u3 hab.le hprim
  have hu3_lt_n : u3 < n := by
    rw [hn_u3]
    have hs1 : 1 < s ^ a5 := one_lt_pow₀ hs.one_lt (by omega)
    calc u3 = u3 * 1 := (mul_one u3).symm
      _ < u3 * s ^ a5 := Nat.mul_lt_mul_of_pos_left hs1 hu3_pos
  have hu3_sub_n : u3.properDivisors ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hd1.trans ⟨s ^ a5, hn_u3⟩, lt_trans hd2 hu3_lt_n⟩
  have hu3_mem_n : u3 ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨s ^ a5, hn_u3⟩, hu3_lt_n⟩
  set E := sigma 1 n - 2 * n
  obtain ⟨kE, hkE⟩ := h3_E
  by_cases hE_small : E ≤ u3 - 6
  · obtain ⟨T, hT, hTsum⟩ := hcov_u3.2 kE (by omega)
    exact ⟨T, hT.trans hu3_sub_n, by rw [hTsum, hkE]⟩
  · by_cases hE_ge_u3 : u3 ≤ E
    · have ⟨ku3, hku3⟩ := h3_u3
      have hrem_le : 3 * (kE - ku3) ≤ sigma 1 u3 - u3 := by omega
      obtain ⟨T, hT, hTsum⟩ := hcov_u3.2 (kE - ku3) hrem_le
      have hu3_not : u3 ∉ T := fun hm =>
        (Nat.mem_properDivisors.mp (hT hm)).2.ne rfl
      refine ⟨insert u3 T, Finset.insert_subset hu3_mem_n (hT.trans hu3_sub_n), ?_⟩
      rw [Finset.sum_insert hu3_not, hTsum]
      omega
    · have ⟨ku3, hku3⟩ := h3_u3
      have hE_eq : E = u3 - 3 := by omega
      have hrem_le : 3 * (ku3 - 1 - s) ≤ sigma 1 u3 - u3 := by omega
      obtain ⟨T, hT, hTsum⟩ := hcov_u3.2 (ku3 - 1 - s) hrem_le
      have h3s_not : 3 * s ∉ T := fun hm =>
        not_dvd_of_coprime_dvd hs hcop_u3_s (Nat.mem_properDivisors.mp (hT hm)).1 (dvd_mul_left s 3)
      have h3s_mem_n : 3 * s ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors]
        refine ⟨?_, by omega⟩
        rw [hn_u3]
        exact mul_dvd_mul h3_u3 (dvd_pow_self s (by omega))
      refine ⟨insert (3 * s) T, Finset.insert_subset h3s_mem_n (hT.trans hu3_sub_n), ?_⟩
      rw [Finset.sum_insert h3s_not, hTsum]
      omega

theorem main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.H3 := by
  intro n p q r s hsize _hodd ha hprim _hnot7 hsort ha0 _ha0_le ha1 hp11 hp31 _hp29
  have hn_pos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact absurd ha (by decide)
  have hn0 : n ≠ 0 := hn_pos.ne'
  obtain ⟨hp, hq, hr, hs, _h5p, hpq, hqr, hrs, ha2, ha3, ha4, ha5, hn_eq⟩ :=
    factorization_of_sort6 hn0 hsort ha1
  set a0 := n.factorization 3
  set a2 := n.factorization p
  set a3 := n.factorization q
  set a4 := n.factorization r
  set a5 := n.factorization s
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hq13 : 13 ≤ q := by
    have hq12 : q ≠ 12 := fun h => by subst h; exact absurd hq (by decide)
    omega
  have hr17 : 17 ≤ r := by
    have hne : r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> exact absurd hr (by decide)
    omega
  have hs19 : 19 ≤ s := by
    have hne : s ≠ 18 := fun h => by subst h; exact absurd hs (by decide)
    omega
  have hab : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  -- Step 1: Bound q < 421
  have hq421 : q < 421 := q_lt_421 hp hq hr hs hp11 hpq hqr hrs hn_eq hab
  -- Step 2: Excess properties (3 ∣ E and 39 * E < 2 * n)
  set m0 := 3 ^ a0 * 5
  set u2 := m0 * p ^ a2 * q ^ a3
  set u3 := u2 * r ^ a4
  have hm0_pos : 0 < m0 := Nat.mul_pos (pow_pos (by omega) a0) (by omega)
  have hu2_pos : 0 < u2 := Nat.mul_pos (Nat.mul_pos hm0_pos (pow_pos hp.pos a2)) (pow_pos hq.pos a3)
  have hu3_pos : 0 < u3 := Nat.mul_pos hu2_pos (pow_pos hr.pos a4)
  have hn_u3 : n = u3 * s ^ a5 := by rw [hn_eq]
  have hn_u2 : n = u2 * (r ^ a4 * s ^ a5) := by rw [hn_u3]; dsimp [u3]; ring
  have hcop_35 : Nat.Coprime (3 ^ a0) 5 := by
    simpa using coprime_pow_of_lt (a := a0) (b := 1) hp3 hp5 (by omega)
  have hcop_m0_p : Nat.Coprime m0 p :=
    ((hp3.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp3 hp).mp h; omega)).pow_left a0).mul_left
      (hp5.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp5 hp).mp h; omega))
  have hcop_m0p_q : Nat.Coprime (m0 * p ^ a2) q :=
    (((hp3.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp3 hq).mp h; omega)).pow_left a0).mul_left
      (hp5.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp5 hq).mp h; omega))).mul_left
      ((hp.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h; omega)).pow_left a2)
  have hcop_u2_r : Nat.Coprime u2 r :=
    ((((hp3.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp3 hr).mp h; omega)).pow_left a0).mul_left
      (hp5.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp5 hr).mp h; omega))).mul_left
      ((hp.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp hr).mp h; omega)).pow_left a2)).mul_left
      ((hq.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hq hr).mp h; omega)).pow_left a3)
  have hcop_u3_s : Nat.Coprime u3 s :=
    (((((hp3.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp3 hs).mp h; omega)).pow_left a0).mul_left
      (hp5.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp5 hs).mp h; omega))).mul_left
      ((hp.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp hs).mp h; omega)).pow_left a2)).mul_left
      ((hq.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hq hs).mp h; omega)).pow_left a3)).mul_left
      ((hr.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hr hs).mp h; omega)).pow_left a4)
  have hsig_m0 : sigma 1 m0 = powSum 3 a0 * 6 := by
    dsimp [m0]
    rw [sigma_mul_coprime hcop_35, ← powSum_eq_sigma hp3]
    have : sigma 1 5 = 6 := by decide
    rw [this]
  have hsig_u2 : sigma 1 u2 = powSum 3 a0 * 6 * powSum p a2 * powSum q a3 := by
    dsimp [u2]
    rw [sigma_mul_coprime (hcop_m0p_q.pow_right a3),
        sigma_mul_coprime (hcop_m0_p.pow_right a2), hsig_m0,
        ← powSum_eq_sigma hp, ← powSum_eq_sigma hq]
  have hsig_u3 : sigma 1 u3 = sigma 1 u2 * powSum r a4 := by
    dsimp [u3]
    rw [sigma_mul_coprime (hcop_u2_r.pow_right a4), ← powSum_eq_sigma hr]
  have hsig_n : sigma 1 n = sigma 1 u3 * powSum s a5 := by
    rw [hn_u3, sigma_mul_coprime (hcop_u3_s.pow_right a5), ← powSum_eq_sigma hs]
  have h6_sig_u2 : 6 ∣ sigma 1 u2 := by
    rw [hsig_u2]
    exact ⟨powSum 3 a0 * powSum p a2 * powSum q a3, by ring⟩
  have h6_sig_u3 : 6 ∣ sigma 1 u3 := by rw [hsig_u3]; exact dvd_mul_of_dvd_left h6_sig_u2 _
  have h6_sig_n : 6 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h6_sig_u3 _
  have h3_m0 : 3 ∣ m0 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) 5
  have h3_u2 : 3 ∣ u2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3_m0 _) _
  have h3_u3 : 3 ∣ u3 := dvd_mul_of_dvd_left h3_u2 _
  have h3_n : 3 ∣ n := by rw [hn_u3]; exact dvd_mul_of_dvd_left h3_u3 _
  have h3_E : 3 ∣ sigma 1 n - 2 * n :=
    Nat.dvd_sub (dvd_trans (by decide : 3 ∣ 6) h6_sig_n) (dvd_mul_of_dvd_right h3_n 2)
  have hE_39 : 39 * (sigma 1 n - 2 * n) < 2 * n := by
    set w := 5 * p ^ a2 * q ^ a3 * r ^ a4 * s ^ a5
    have hw_pos : 0 < w := by
      dsimp [w]; have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; positivity
    have hcop3w : Nat.Coprime 3 w := by
      dsimp [w]
      have c5 : Nat.Coprime 3 5 := by decide
      have cp : Nat.Coprime 3 (p ^ a2) :=
        (hp3.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp3 hp).mp h; omega)).pow_right a2
      have cq : Nat.Coprime 3 (q ^ a3) :=
        (hp3.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp3 hq).mp h; omega)).pow_right a3
      have cr : Nat.Coprime 3 (r ^ a4) :=
        (hp3.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp3 hr).mp h; omega)).pow_right a4
      have cs : Nat.Coprime 3 (s ^ a5) :=
        (hp3.coprime_iff_not_dvd.mpr (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp3 hs).mp h; omega)).pow_right a5
      exact (((c5.mul_right cp).mul_right cq).mul_right cr).mul_right cs
    have hn_3w : n = 3 ^ a0 * w := by rw [hn_eq]; dsimp [w]; ring
    exact excess_lt_two_div_39 ha0 hw_pos hcop3w hn_3w hprim
  -- Step 3: Build mod-3 coverage of u2.properDivisors
  have hcov0 : CoversMod3 m0.properDivisors (4 * 3 ^ a0 - 3) := coversMod3_3pow_5 ha0
  have hS0_ge : 105 ≤ 4 * 3 ^ a0 - 3 := by
    have : 27 ≤ 3 ^ a0 := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) ha0
    omega
  have hS0_3 : 3 ∣ 4 * 3 ^ a0 - 3 := by
    have h1 : 3 ∣ 4 * 3 ^ a0 := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 4
    exact Nat.dvd_sub h1 (dvd_refl 3)
  have hfree0_p : ∀ x ∈ m0.properDivisors, ¬ p ∣ x := fun x hx =>
    not_dvd_of_coprime_dvd hp hcop_m0_p (Nat.mem_properDivisors.mp hx).1
  set E1 := liftPrimePow m0.properDivisors p a2
  set S1 := powSum p a2 * (4 * 3 ^ a0 - 3)
  have hcov1 : CoversMod3 E1 S1 :=
    coversMod3_liftPrimePow hp.one_lt hcov0 hS0_3 hfree0_p (by omega) a2
  have hE1_sub : E1 ⊆ (m0 * p ^ a2).properDivisors :=
    liftPrimePow_subset_properDivisors hp.pos (Finset.Subset.refl _)
  have hS1_ge : 1260 ≤ S1 := by
    have hp12 : 12 ≤ powSum p a2 := by
      have : p + 1 ≤ powSum p a2 := by
        calc p + 1 = powSum p 1 := by simp [powSum]; ring
          _ ≤ powSum p a2 := powSum_mono ha2
      omega
    exact Nat.mul_le_mul hp12 hS0_ge
  have hS1_3 : 3 ∣ S1 := dvd_mul_of_dvd_right hS0_3 _
  have hfree1_q : ∀ x ∈ E1, ¬ q ∣ x := fun x hx =>
    not_dvd_of_coprime_dvd hq hcop_m0p_q (Nat.mem_properDivisors.mp (hE1_sub hx)).1
  set E2 := liftPrimePow E1 q a3
  set S2 := powSum q a3 * S1
  have hcov2 : CoversMod3 E2 S2 :=
    coversMod3_liftPrimePow hq.one_lt hcov1 hS1_3 hfree1_q (by omega) a3
  have hE2_sub : E2 ⊆ u2.properDivisors :=
    liftPrimePow_subset_properDivisors hq.pos hE1_sub
  have h9S2 : 7 * u2 ≤ 9 * S2 := by
    have h3a_ge : 27 ≤ 3 ^ a0 := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) ha0
    have h79_0 : 7 * m0 ≤ 9 * (4 * 3 ^ a0 - 3) := by dsimp [m0]; omega
    have hpp := powSum_ge_pow p a2
    have hpq' := powSum_ge_pow q a3
    dsimp [u2, S2, S1]
    calc 7 * (m0 * p ^ a2 * q ^ a3)
        = (7 * m0) * p ^ a2 * q ^ a3 := by ring
      _ ≤ (9 * (4 * 3 ^ a0 - 3)) * powSum p a2 * powSum q a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul h79_0 hpp) hpq'
      _ = 9 * (powSum q a3 * (powSum p a2 * (4 * 3 ^ a0 - 3))) := by ring
  have hcov_u2 : CoversMod3 u2.properDivisors (sigma 1 u2 - u2) := by
    refine coversMod3_fill_properDivisors hE2_sub hcov2 ?_
    intro d hd
    rw [Finset.mem_sdiff] at hd
    obtain ⟨hd_prop, hd_not⟩ := hd
    obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp hd_prop
    obtain ⟨x1, y2, hx1, hy2, rfl⟩ := Nat.dvd_mul.mp hd_dvd
    obtain ⟨x0, y1, hx0, hy1, rfl⟩ := Nat.dvd_mul.mp hx1
    obtain ⟨j1, hj1, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy1
    obtain ⟨j2, hj2, rfl⟩ := (Nat.dvd_prime_pow hq).mp hy2
    have hx0_eq : x0 = m0 := by
      by_contra hne
      have hx0_lt : x0 < m0 := lt_of_le_of_ne (Nat.le_of_dvd hm0_pos hx0) hne
      have hx0_mem : x0 ∈ m0.properDivisors := Nat.mem_properDivisors.mpr ⟨hx0, hx0_lt⟩
      have hmem1 : p ^ j1 * x0 ∈ E1 := mem_liftPrimePow.mpr ⟨j1, hj1, x0, hx0_mem, rfl⟩
      have hmem2 : q ^ j2 * (p ^ j1 * x0) ∈ E2 := mem_liftPrimePow.mpr ⟨j2, hj2, _, hmem1, rfl⟩
      have heq : x0 * p ^ j1 * q ^ j2 = q ^ j2 * (p ^ j1 * x0) := by ring
      exact hd_not (heq ▸ hmem2)
    subst hx0_eq
    refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3_m0 _) _, ?_⟩
    have hlt_pq : p ^ j1 * q ^ j2 < p ^ a2 * q ^ a3 := by
      have : m0 * (p ^ j1 * q ^ j2) < m0 * (p ^ a2 * q ^ a3) := by
        dsimp [u2] at hd_lt
        rw [← mul_assoc, ← mul_assoc]
        exact hd_lt
      exact Nat.lt_of_mul_lt_mul_left this
    have h11_dvd : 11 * (p ^ j1 * q ^ j2) ≤ p ^ a2 * q ^ a3 := by
      by_cases h1 : j1 < a2
      · have hpj : p ^ j1 * p ≤ p ^ a2 := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right hp.pos h1
        have hqj : q ^ j2 ≤ q ^ a3 := Nat.pow_le_pow_right hq.pos hj2
        calc 11 * (p ^ j1 * q ^ j2) ≤ p * (p ^ j1 * q ^ j2) := Nat.mul_le_mul_right _ hp11
          _ = (p ^ j1 * p) * q ^ j2 := by ring
          _ ≤ p ^ a2 * q ^ a3 := Nat.mul_le_mul hpj hqj
      · have hj2_lt : j2 < a3 := by
          have hj1_eq : j1 = a2 := by omega
          subst hj1_eq
          by_contra h2
          have hj2_eq : j2 = a3 := by omega
          subst hj2_eq
          omega
        have hpj : p ^ j1 ≤ p ^ a2 := Nat.pow_le_pow_right hp.pos hj1
        have hqj : q ^ j2 * q ≤ q ^ a3 := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right hq.pos hj2_lt
        calc 11 * (p ^ j1 * q ^ j2) ≤ q * (p ^ j1 * q ^ j2) := Nat.mul_le_mul_right _ (by omega)
          _ = p ^ j1 * (q ^ j2 * q) := by ring
          _ ≤ p ^ a2 * q ^ a3 := Nat.mul_le_mul hpj hqj
    have h11d : 11 * (m0 * p ^ j1 * q ^ j2) ≤ u2 := by
      dsimp [u2]
      calc 11 * (m0 * p ^ j1 * q ^ j2) = m0 * (11 * (p ^ j1 * q ^ j2)) := by ring
        _ ≤ m0 * (p ^ a2 * q ^ a3) := Nat.mul_le_mul_left m0 h11_dvd
        _ = m0 * p ^ a2 * q ^ a3 := by ring
    omega
  have h9Su2 : 7 * u2 ≤ 9 * (sigma 1 u2 - u2) := by
    have hle : S2 ≤ sigma 1 u2 - u2 := by
      rw [← hcov2.1, ← hcov_u2.1]
      exact Finset.sum_le_sum_of_subset hE2_sub
    omega
  have hu2_def : sigma 1 u2 < 2 * u2 := by
    have hdvd : u2 ∣ n := ⟨r ^ a4 * s ^ a5, hn_u2⟩
    have hlt : u2 < n := by
      rw [hn_u2]
      have h1 : 1 < r ^ a4 * s ^ a5 := by
        have hr1 : 1 < r ^ a4 := one_lt_pow₀ hr.one_lt (by omega)
        have hs1 : 1 ≤ s ^ a5 := Nat.one_le_pow a5 s hs.pos
        calc 1 < r ^ a4 := hr1
          _ = r ^ a4 * 1 := (mul_one _).symm
          _ ≤ r ^ a4 * s ^ a5 := Nat.mul_le_mul_left _ hs1
      calc u2 = u2 * 1 := (mul_one u2).symm
        _ < u2 * (r ^ a4 * s ^ a5) := Nat.mul_lt_mul_of_pos_left h1 hu2_pos
    exact deficient_sigma_lt (hprim u2 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  have hu3_def : sigma 1 u3 < 2 * u3 := by
    have hdvd : u3 ∣ n := ⟨s ^ a5, hn_u3⟩
    have hlt : u3 < n := by
      rw [hn_u3]
      have hs1 : 1 < s ^ a5 := one_lt_pow₀ hs.one_lt (by omega)
      calc u3 = u3 * 1 := (mul_one u3).symm
        _ < u3 * s ^ a5 := Nat.mul_lt_mul_of_pos_left hs1 hu3_pos
    exact deficient_sigma_lt (hprim u3 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  -- Step 4: Eliminate Case R2
  have hr_step : 3 * (r - 1) ≤ sigma 1 u2 - u2 :=
    hr_step_bound hp hq hr hs hp11 hpq hrs hq13 ha0 ha2 ha3 ha4 ha5 hsize hab hn_u2 hsig_u2
      (by rw [hsig_n, hsig_u3]) h3_u2 h6_sig_u2 hu2_def h9Su2
  -- Step 5: Lift u2.properDivisors through r^a4 and fill to u3.properDivisors
  have hSu2_3 : 3 ∣ sigma 1 u2 - u2 :=
    Nat.dvd_sub (dvd_trans (by decide : 3 ∣ 6) h6_sig_u2) h3_u2
  have hfree2_r : ∀ x ∈ u2.properDivisors, ¬ r ∣ x := fun x hx =>
    not_dvd_of_coprime_dvd hr hcop_u2_r (Nat.mem_properDivisors.mp hx).1
  set E3 := liftPrimePow u2.properDivisors r a4
  set S3 := powSum r a4 * (sigma 1 u2 - u2)
  have hcov3 : CoversMod3 E3 S3 :=
    coversMod3_liftPrimePow hr.one_lt hcov_u2 hSu2_3 hfree2_r hr_step a4
  have hE3_sub : E3 ⊆ u3.properDivisors :=
    liftPrimePow_subset_properDivisors hr.pos (Finset.Subset.refl _)
  have h9S3 : 7 * u3 ≤ 9 * S3 := by
    have hpr := powSum_ge_pow r a4
    dsimp [u3, S3]
    calc 7 * (u2 * r ^ a4) = (7 * u2) * r ^ a4 := by ring
      _ ≤ (9 * (sigma 1 u2 - u2)) * powSum r a4 := Nat.mul_le_mul h9Su2 hpr
      _ = 9 * (powSum r a4 * (sigma 1 u2 - u2)) := by ring
  have hcov_u3 : CoversMod3 u3.properDivisors (sigma 1 u3 - u3) := by
    refine coversMod3_fill_properDivisors hE3_sub hcov3 ?_
    intro d hd
    rw [Finset.mem_sdiff] at hd
    obtain ⟨hd_prop, hd_not⟩ := hd
    obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp hd_prop
    obtain ⟨x2, y3, hx2, hy3, rfl⟩ := Nat.dvd_mul.mp hd_dvd
    obtain ⟨j3, hj3, rfl⟩ := (Nat.dvd_prime_pow hr).mp hy3
    have hx2_eq : x2 = u2 := by
      by_contra hne
      have hx2_lt : x2 < u2 := lt_of_le_of_ne (Nat.le_of_dvd hu2_pos hx2) hne
      have hx2_mem : x2 ∈ u2.properDivisors := Nat.mem_properDivisors.mpr ⟨hx2, hx2_lt⟩
      have hmem3 : r ^ j3 * x2 ∈ E3 := mem_liftPrimePow.mpr ⟨j3, hj3, x2, hx2_mem, rfl⟩
      rw [mul_comm] at hmem3
      exact hd_not hmem3
    subst hx2_eq
    refine ⟨dvd_mul_of_dvd_left h3_u2 _, ?_⟩
    have hj3_lt : j3 < a4 := by
      by_contra h
      have heq : j3 = a4 := by omega
      subst heq
      dsimp [u3] at hd_lt
      omega
    have hrj : r ^ j3 * r ≤ r ^ a4 := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right hr.pos hj3_lt
    have h17d : 17 * (u2 * r ^ j3) ≤ u3 := by
      dsimp [u3]
      calc 17 * (u2 * r ^ j3) ≤ r * (u2 * r ^ j3) := Nat.mul_le_mul_right _ hr17
        _ = u2 * (r ^ j3 * r) := by ring
        _ ≤ u2 * r ^ a4 := Nat.mul_le_mul_left u2 hrj
    omega
  have h9Su3 : 7 * u3 ≤ 9 * (sigma 1 u3 - u3) := by
    have hle : S3 ≤ sigma 1 u3 - u3 := by
      rw [← hcov3.1, ← hcov_u3.1]
      exact Finset.sum_le_sum_of_subset hE3_sub
    omega
  -- Step 6: Split on s (Case S1 vs Case S2)
  refine pseudoperfect_of_excess_subset hn_pos ha ?_
  by_cases hs_step : 3 * (s - 1) ≤ sigma 1 u3 - u3
  · have hSu3_3 : 3 ∣ sigma 1 u3 - u3 :=
      Nat.dvd_sub (dvd_trans (by decide : 3 ∣ 6) h6_sig_u3) h3_u3
    have hfree3_s : ∀ x ∈ u3.properDivisors, ¬ s ∣ x := fun x hx =>
      not_dvd_of_coprime_dvd hs hcop_u3_s (Nat.mem_properDivisors.mp hx).1
    set E4 := liftPrimePow u3.properDivisors s a5
    set S4 := powSum s a5 * (sigma 1 u3 - u3)
    have hcov4 : CoversMod3 E4 S4 :=
      coversMod3_liftPrimePow hs.one_lt hcov_u3 hSu3_3 hfree3_s hs_step a5
    have hE4_sub : E4 ⊆ n.properDivisors := by
      rw [hn_u3]
      exact liftPrimePow_subset_properDivisors hs.pos (Finset.Subset.refl _)
    have h9S4 : 7 * n ≤ 9 * S4 := by
      have hps := powSum_ge_pow s a5
      rw [hn_u3]
      dsimp [S4]
      calc 7 * (u3 * s ^ a5) = (7 * u3) * s ^ a5 := by ring
        _ ≤ (9 * (sigma 1 u3 - u3)) * powSum s a5 := Nat.mul_le_mul h9Su3 hps
        _ = 9 * (powSum s a5 * (sigma 1 u3 - u3)) := by ring
    obtain ⟨kE, hkE⟩ := h3_E
    have hE_le : 3 * kE ≤ S4 := by omega
    obtain ⟨T, hT, hTsum⟩ := hcov4.2 kE hE_le
    exact ⟨T, hT.trans hE4_sub, by rw [hTsum, hkE]⟩
  · push Not at hs_step
    have hsu3_pos : 0 < sigma 1 u3 := by
      rw [hsig_u3, hsig_u2]
      have := powSum_pos 3 a0; have := powSum_pos p a2
      have := powSum_pos q a3; have := powSum_pos r a4
      positivity
    exact case_S2_subset hs hs19 ha5 hu3_pos hn_u3 hsig_n hsu3_pos hcop_u3_s hab hprim
      hu3_def h3_u3 h6_sig_u3 h3_E h9Su3 hcov_u3 hs_step

end OMA.OddWeird6H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.H3 :=
  OMA.OddWeird6H3.main
