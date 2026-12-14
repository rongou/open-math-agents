import OMAReductions.R_oeis_a284760_R1_H4_R2
import Mathlib

/-!
For a prime `p ≥ 7` put `k = p - 3` (even, `k ≥ 4`). Faulhaber's formula gives
`∑_{i<p} i^k = p · B_k + p³ · Q`, where `Q = ∑_{j<k-1} B_j C(k+1,j) p^(k-2-j)/(k+1)` (the terms `j = k-1`
vanish since `B_{k-1} = 0`). Each `B_j` with `j + 1 < p` is `p`-integral by von Staudt–Clausen, and
`k + 1 = p - 2` is prime to `p`, so `Q` is `p`-integral. Multiplying by the denominator `D` of `B_k`,
`D·∑ i^k - p·N = p³·(D·Q)` with `D·Q` `p`-integral, hence `p³` divides the integer on the left.
-/


open Finset

namespace Q25A284760

theorem prod_mul_sum_inv (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q ≠ 0) :
    ∃ m : ℕ, ((∏ q ∈ Q, (q : ℚ)) * ∑ q ∈ Q, (1 : ℚ) / q) = m := by
  refine ⟨∑ q ∈ Q, ∏ r ∈ Q.erase q, r, ?_⟩
  rw [mul_sum]; push_cast
  apply sum_congr rfl; intro q hq
  rw [← mul_prod_erase Q (fun r => (r : ℚ)) hq]
  have : (q : ℚ) ≠ 0 := by exact_mod_cast hQ q hq
  field_simp

/-- The von Staudt–Clausen primes for index `n`. -/
abbrev P (n : ℕ) : Finset ℕ := (range (n + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ n

theorem vsc (n : ℕ) (hn : Even n) : ∃ z : ℤ, (z : ℚ) = bernoulli' n + ∑ q ∈ P n, (1 : ℚ) / q := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul]
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  refine ⟨z, ?_⟩
  rw [hz]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [P]
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]

theorem den_dvd_of_mul (x : ℚ) (D : ℕ) (hD : D ≠ 0) (w : ℤ) (h : (D : ℚ) * x = w) :
    (x.den : ℤ) ∣ D := by
  have hx : x = (w : ℚ) / (D : ℚ) := by
    field_simp; linarith
  have := Rat.den_dvd w D
  rw [Rat.divInt_eq_div] at this
  push_cast at this
  rwa [← hx] at this

theorem mem_P {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : (p - 1) ∣ n) : p ∈ P n := by
  simp only [mem_filter, mem_range]
  refine ⟨?_, hp, hd⟩
  have := Nat.le_of_dvd hn hd
  omega

theorem h1 : ∀ n p : ℕ, 0 < n → Even n → p.Prime → p ∣ (bernoulli' n).den → (p - 1) ∣ n := by
  intro n p hn he hp hdvd
  obtain ⟨z, hz⟩ := vsc n he
  have hne : ∀ q ∈ P n, q ≠ 0 := fun q hq => (mem_filter.mp hq).2.1.ne_zero
  obtain ⟨m, hm⟩ := prod_mul_sum_inv (P n) hne
  set D := ∏ q ∈ P n, q with hD
  have hD0 : D ≠ 0 := prod_ne_zero_iff.mpr hne
  have key : (D : ℚ) * bernoulli' n = ((D : ℤ) * z - m : ℤ) := by
    push_cast
    rw [hz, mul_add, hD]; push_cast; rw [hm]; ring
  have h2 := den_dvd_of_mul _ D hD0 _ key
  have h3 : p ∣ D := Nat.dvd_trans hdvd (Int.natCast_dvd_natCast.mp h2)
  rw [hD] at h3
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h3
  have hq' := mem_filter.mp hq
  rw [(Nat.prime_dvd_prime_iff_eq hp hq'.2.1).mp hpq]
  exact hq'.2.2


/-- `x` is `p`-integral. -/
def PInt (p : ℕ) (x : ℚ) : Prop := ¬ p ∣ x.den

theorem pInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    PInt p (x + y) := fun h =>
  (Nat.Prime.dvd_mul hp).1 (h.trans (Rat.add_den_dvd x y)) |>.elim hx hy

theorem pInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    PInt p (x * y) := fun h =>
  (Nat.Prime.dvd_mul hp).1 (h.trans (Rat.mul_den_dvd x y)) |>.elim hx hy

theorem pInt_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : PInt p (n : ℚ) := by
  unfold PInt; rw [Rat.den_natCast]; exact hp.not_dvd_one

theorem pInt_int {p : ℕ} (hp : p.Prime) (n : ℤ) : PInt p (n : ℚ) := by
  unfold PInt; rw [Rat.den_intCast]; exact hp.not_dvd_one

theorem pInt_inv_nat {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : ¬ p ∣ a) : PInt p ((a : ℚ)⁻¹) := by
  unfold PInt; rw [Rat.inv_natCast_den]; split_ifs
  · exact hp.not_dvd_one
  · exact ha

theorem pInt_sum {p : ℕ} (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PInt p (f i)) : PInt p (∑ i ∈ s, f i) := by
  intro h
  obtain ⟨i, hi, hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp (h.trans (Rat.den_sum_dvd_prod_den s f))
  exact hf i hi hd

theorem pInt_bernoulli {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {j : ℕ} (hj : j + 1 < p) :
    PInt p (bernoulli j) := by
  rcases Nat.lt_or_ge j 2 with h | h
  · interval_cases j
    · simpa using pInt_nat hp 1
    · unfold PInt; rw [bernoulli_one]
      have : ((-1 / 2 : ℚ)).den = 2 := by norm_num
      rw [this]; intro h2
      have := Nat.le_of_dvd (by norm_num) h2; omega
  · rcases Nat.even_or_odd j with he | ho
    · intro hd
      rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)] at hd
      have := h1 j p (by omega) he hp hd
      have := Nat.le_of_dvd (by omega) this
      omega
    · rw [bernoulli_eq_zero_of_odd ho (by omega)]; simpa using pInt_nat hp 0

theorem main (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ℤ) ^ 3 ∣
      (bernoulli (p - 3)).den * (∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ (p - 3)) -
        (p : ℤ) * (bernoulli (p - 3)).num := by
  obtain ⟨k, hk⟩ : ∃ k, k = p - 3 := ⟨_, rfl⟩
  rw [← hk]
  have hk4 : 4 ≤ k := by omega
  have hkeven : Even k := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · obtain ⟨r, hr⟩ := h; exact ⟨r - 1, by omega⟩
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  -- Faulhaber
  have hS := sum_range_pow p k
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set g : ℕ → ℚ := fun j => bernoulli j * ((k + 1).choose j) * (p : ℚ) ^ (k - 2 - j) / (k + 1)
    with hg
  have hsplit : ∑ i ∈ range (k + 1), bernoulli i * ((k + 1).choose i) * (p : ℚ) ^ (k + 1 - i) / (k + 1)
      = (p : ℚ) ^ 3 * ∑ j ∈ range (k - 1), g j + p * bernoulli k := by
    rw [show k + 1 = (k - 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      show k - 1 + 1 + 1 = k + 1 by omega, show k - 1 + 1 = k by omega]
    rw [bernoulli_eq_zero_of_odd (by rcases hkeven with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩) (by omega)]
    rw [mul_sum]
    have e1 : ∀ j ∈ range (k - 1), bernoulli j * ((k + 1).choose j) * (p : ℚ) ^ (k + 1 - j) / (k + 1)
        = (p : ℚ) ^ 3 * g j := by
      intro j hj
      rw [mem_range] at hj
      simp only [hg]
      rw [show k + 1 - j = 3 + (k - 2 - j) by omega, pow_add]
      ring
    rw [sum_congr rfl e1, Nat.choose_succ_self_right, show k + 1 - k = 1 by omega]
    push_cast
    field_simp
    ring
  have hQ : PInt p (∑ j ∈ range (k - 1), g j) := by
    apply pInt_sum hp
    intro j hj
    rw [mem_range] at hj
    simp only [hg, div_eq_mul_inv]
    refine pInt_mul hp (pInt_mul hp (pInt_mul hp (pInt_bernoulli hp (by omega) (by omega))
      (pInt_nat hp _)) (by exact_mod_cast pInt_nat hp _)) ?_
    have : ((k : ℚ) + 1) = ((k + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [this]
    apply pInt_inv_nat hp
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have hd' : p ∣ p - (k + 1) := Nat.dvd_sub (dvd_refl p) hd
    rw [show p - (k + 1) = 2 by omega] at hd'
    have := Nat.le_of_dvd (by norm_num) hd'; omega
  set Q := ∑ j ∈ range (k - 1), g j
  set D := (bernoulli k).den
  set N := (bernoulli k).num
  set R : ℚ := D * Q with hR
  have hRint : PInt p R := pInt_mul hp (pInt_nat hp D) hQ
  set X : ℤ := (D : ℤ) * (∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ k) - (p : ℤ) * N with hX
  have hXR : (X : ℚ) = (p : ℚ) ^ 3 * R := by
    have hsum : (∑ i ∈ Finset.Ico 1 p, (i : ℚ) ^ k) = ∑ i ∈ range p, (i : ℚ) ^ k := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.pos]
      simp [show k ≠ 0 by omega]
    have hDN : (D : ℚ) * bernoulli k = N := by
      rw [mul_comm]; exact Rat.mul_den_eq_num _
    rw [hX]; push_cast
    rw [hsum, hS, hsplit, hR, ← hDN]
    ring
  have h3 : (X : ℚ) * R.den = (p : ℚ) ^ 3 * R.num := by
    rw [hXR, mul_assoc, Rat.mul_den_eq_num]
  have h4 : X * R.den = (p : ℤ) ^ 3 * R.num := by exact_mod_cast h3
  have hcop : IsCoprime ((p : ℤ) ^ 3) (R.den : ℤ) := by
    have : Nat.Coprime (p ^ 3) R.den :=
      Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd hp).2 hRint)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  exact hcop.dvd_of_dvd_mul_right ⟨R.num, by rw [h4]⟩

end Q25A284760

theorem OMA.solution : OMA.R_oeis_a284760_R1_H4_R2.H2 := Q25A284760.main
