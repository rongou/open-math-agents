import OMAStatements.S_oeis_a090780
import Mathlib

/-!
Disproof of the A090780 conjecture. Proved unconditionally from the definitions:
3 is a period of the Genocchi numbers modulo 3 (period_mod3), 21 is a period modulo 7
(period_mod7), hence 21 is a period modulo 21 (period_mod21), so the period length modulo 21
is at most 21 (p21_le_21), it divides 21 (p21_dvd_21), and it is not 63 (p21_ne_63), while a(21) = 63 (a_21).

Route: let f be the integer sequence f 0 = 1, f (n+1) = - sum_(j <= n) C(n+1,j) 2^(n-j) f j, so
e n = f n / 2^n are the values E_n(0) of the Euler polynomials (e.g.f. 2/(e^x+1)). Power series
identities (from the e.g.f. of the Bernoulli numbers in Mathlib) give
2 (1 - 2^(n+1)) B_(n+1) = (n+1) e n and E_n(x+1) + E_n(x) = 2 x^n. Telescoping to x = p (odd)
and reducing modulo p gives f n = 2^n s_n mod p with s_n the alternating power sum over i < p.
With integrality of the Genocchi numbers (von Staudt-Clausen, in Mathlib) one gets
G(m+1) = 2 (m+1) s_(2m+1) mod p, which is periodic in m with period 3 for p = 3 (Fermat,
x^7 = x) and 21 for p = 7 (x^43 = x).
-/

namespace OMA.P_oeis_a090780

open PowerSeries Finset

/-- integer sequence f n = 2^n E_n(0) -/
def fs : ℕ → ℤ
  | 0 => 1
  | n + 1 => - ∑ j : Fin (n + 1), (((n + 1).choose j : ℕ) : ℤ) * 2 ^ (n - j) * fs j

noncomputable def ee (n : ℕ) : ℚ := (fs n : ℚ) / 2 ^ n

theorem fs_succ (n : ℕ) : fs (n + 1) =
    - ∑ j ∈ range (n + 1), (((n + 1).choose j : ℕ) : ℤ) * 2 ^ (n - j) * fs j := by
  rw [fs, Fin.sum_univ_eq_sum_range (fun j => (((n + 1).choose j : ℕ) : ℤ) * 2 ^ (n - j) * fs j)]

theorem ee_rec (n : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℚ) * ee i + ee n = if n = 0 then 2 else 0 := by
  rcases n with _ | m
  · simp [ee, fs]; norm_num
  · rw [if_neg (by omega), sum_range_succ]
    have h : ee (m + 1) = -(1 / 2) * ∑ j ∈ range (m + 1), ((m + 1).choose j : ℚ) * ee j := by
      rw [ee, fs_succ]
      push_cast
      rw [neg_div, sum_div, mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ m := by simp at hj; omega
      have h2 : (2 : ℚ) ^ (m - j) * 2 ^ j = 2 ^ m := by rw [← pow_add]; congr 1; omega
      unfold ee
      field_simp
      rw [pow_succ, ← h2]
      ring
    rw [h]
    simp
    ring

theorem coeff_ee_mul (x : ℚ) (n : ℕ) :
    coeff n (mk (fun i => ee i / i.factorial) * rescale x (exp ℚ)) * n.factorial =
      ∑ i ∈ range (n + 1), (n.choose i : ℚ) * ee i * x ^ (n - i) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simp at hi; omega
  simp only [coeff_mk, coeff_rescale, coeff_exp]
  rw [Nat.cast_choose ℚ hi']
  simp
  field_simp

noncomputable def Es : PowerSeries ℚ := mk (fun i => ee i / i.factorial)

theorem Es_mul : Es * (exp ℚ + 1) = 2 := by
  ext n
  have h := coeff_ee_mul 1 n
  rw [rescale_one] at h
  simp only [RingHom.id_apply, one_pow, mul_one] at h
  rw [mul_add, map_add, mul_one]
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have h2 : coeff n (2 : PowerSeries ℚ) = if n = 0 then 2 else 0 := by
    rw [← map_ofNat C 2, coeff_C]
  have key := ee_rec n
  rw [← h] at key
  rw [h2]
  simp only [Es, coeff_mk] at key ⊢
  rcases n with _ | m
  · simp at key ⊢
    linarith
  · rw [if_neg (by omega)] at key ⊢
    field_simp
    linarith

theorem exp_sub_one_ne : (exp ℚ - 1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp at this

theorem exp_add_one_ne : (exp ℚ + 1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp at this

noncomputable def Gs : PowerSeries ℚ :=
  2 * bernoulliPowerSeries ℚ - 2 * rescale (2 : ℚ) (bernoulliPowerSeries ℚ)

theorem Gs_mul : Gs * (exp ℚ + 1) = 2 * X := by
  have h1 := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h2 := congrArg (rescale (2 : ℚ)) h1
  have he : rescale (2 : ℚ) (exp ℚ) = exp ℚ * exp ℚ := by
    have := exp_mul_exp_eq_exp_add (A := ℚ) 1 1
    rw [rescale_one, RingHom.id_apply] at this
    norm_num at this
    exact this.symm
  rw [map_mul, map_sub, map_one, rescale_X, he] at h2
  have h3 : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
  rw [h3] at h2
  apply mul_right_cancel₀ exp_sub_one_ne
  unfold Gs
  linear_combination (2 * (exp ℚ + 1)) * h1 - 2 * h2

theorem Gs_eq : Gs = X * Es := by
  apply mul_right_cancel₀ exp_add_one_ne
  rw [Gs_mul, mul_assoc, Es_mul, mul_comm]

theorem genocchi_all (n : ℕ) :
    2 * (1 - 2 ^ (n + 1)) * bernoulli (n + 1) = (n + 1) * ee n := by
  have h := congrArg (coeff (n + 1)) Gs_eq
  rw [coeff_succ_X_mul] at h
  simp only [Gs, Es, coeff_mk, map_sub, bernoulliPowerSeries] at h
  have h3 : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm
  rw [h3, coeff_C_mul, coeff_C_mul, coeff_mk] at h
  simp only [coeff_rescale, coeff_mk] at h
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  have hf : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
  rw [Nat.factorial_succ] at h hf
  push_cast at h hf
  have hf2 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp at h
  linear_combination h

noncomputable def PP (n : ℕ) (x : ℚ) : ℚ := ∑ i ∈ range (n + 1), (n.choose i : ℚ) * ee i * x ^ (n - i)

theorem PP_shift (n : ℕ) (x : ℚ) : PP n (x + 1) + PP n x = 2 * x ^ n := by
  have he : rescale (x + 1) (exp ℚ) = rescale x (exp ℚ) * exp ℚ := by
    have := exp_mul_exp_eq_exp_add (A := ℚ) x 1
    rw [rescale_one, RingHom.id_apply] at this
    exact this.symm
  have hs : Es * rescale (x + 1) (exp ℚ) + Es * rescale x (exp ℚ) =
      C (2 : ℚ) * rescale x (exp ℚ) := by
    rw [he, map_ofNat C 2, ← Es_mul]
    ring
  have h := congrArg (fun f => coeff n f * (n.factorial : ℚ)) hs
  simp only [map_add, add_mul] at h
  unfold Es at h
  rw [coeff_ee_mul, coeff_ee_mul, coeff_C_mul, coeff_rescale, coeff_exp] at h
  unfold PP
  rw [h]
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  simp
  field_simp

theorem PP_zero (n : ℕ) : PP n 0 = ee n := by
  unfold PP
  rw [sum_range_succ, sum_eq_zero]
  · simp
  · intro i hi
    simp at hi
    rw [zero_pow (by omega)]
    simp

theorem PP_tele (n x : ℕ) :
    (-1) ^ x * PP n x = PP n 0 - 2 * ∑ i ∈ range x, (-1 : ℚ) ^ i * (i : ℚ) ^ n := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h := PP_shift n x
    rw [sum_range_succ, pow_succ]
    push_cast
    linear_combination (-(-1 : ℚ) ^ x) * h + ih

/-- the alternating power sum -/
def ss (p n : ℕ) : ℤ := ∑ i ∈ range p, (-1) ^ i * (i : ℤ) ^ n

theorem cong_fs (p : ℕ) (hp : Odd p) (n : ℕ) :
    ((2 * fs n : ℤ) : ZMod p) = ((2 ^ (n + 1) * ss p n : ℤ) : ZMod p) := by
  have h1 := PP_tele n p
  rw [PP_zero, Odd.neg_one_pow hp] at h1
  have hq : (∑ i ∈ range (n + 1), ((n.choose i : ℤ) * fs i * 2 ^ (n - i) * (p : ℤ) ^ (n - i) : ℤ)
      + fs n : ℚ) = ((2 ^ (n + 1) * ss p n : ℤ) : ℚ) := by
    have h2 : (2 : ℚ) ^ n * PP n p = ∑ i ∈ range (n + 1),
        ((n.choose i : ℤ) * fs i * 2 ^ (n - i) * (p : ℤ) ^ (n - i) : ℤ) := by
      unfold PP
      rw [mul_sum]
      push_cast
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ n := by simp at hi; omega
      have h2 : (2 : ℚ) ^ (n - i) * 2 ^ i = 2 ^ n := by rw [← pow_add]; congr 1; omega
      unfold ee
      rw [← h2]
      field_simp
    have h3 : (2 : ℚ) ^ n * ee n = fs n := by unfold ee; field_simp
    rw [← h2, ss]
    push_cast
    rw [← h3]
    linear_combination (-(2 : ℚ) ^ n) * h1
  have hz := congrArg (Int.cast : ℤ → ZMod p) (Int.cast_injective (α := ℚ) (by exact_mod_cast hq))
  push_cast at hz
  rw [ZMod.natCast_self, sum_range_succ, sum_eq_zero] at hz
  · push_cast
    rw [← hz]
    simp
    ring
  · intro i hi
    simp at hi
    rw [zero_pow (by omega)]
    simp

open OMA.S_oeis_a090780

theorem dvd_two_mul (k q : ℕ) (hq : q.Prime) (hd : (q - 1) ∣ 2 * k) :
    (q : ℤ) ∣ 2 * (1 - 4 ^ k) := by
  have := Fact.mk hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  by_cases h2 : q = 2
  · subst h2
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · have hne : (2 : ZMod q) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
    obtain ⟨c, hc⟩ := hd
    have h4 : (4 : ZMod q) ^ k = 1 := by
      rw [show (4 : ZMod q) = 2 ^ 2 by norm_num, ← pow_mul, hc, pow_mul,
        ZMod.pow_card_sub_one_eq_one hne, one_pow]
    rw [h4]
    simp

theorem genocchi_int (k : ℕ) : ∃ g : ℤ, genocchi k = g := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set P := (range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  have hw : ∀ q ∈ P, (2 * (1 - 4 ^ k) : ℚ) / q = (((2 * (1 - 4 ^ k) : ℤ) / q : ℤ) : ℚ) := by
    intro q hq
    simp only [P, mem_filter] at hq
    rw [Int.cast_div (dvd_two_mul k q hq.2.1 hq.2.2)]
    · push_cast; rfl
    · exact_mod_cast hq.2.1.ne_zero
  refine ⟨2 * (1 - 4 ^ k) * z - ∑ q ∈ P, (2 * (1 - 4 ^ k) : ℤ) / q, ?_⟩
  have hb : bernoulli (2 * k) = z - ∑ q ∈ P, (1 : ℚ) / q := by rw [hz]; ring
  unfold genocchi
  rw [hb]
  push_cast
  rw [← sum_congr rfl hw, mul_sub, mul_sum]
  congr 1
  apply sum_congr rfl
  intro q _
  ring

theorem genocchi_mod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ) (g : ℤ)
    (hg : genocchi (m + 1) = g) :
    (g : ZMod p) = (2 * (m + 1) : ZMod p) * ((ss p (2 * m + 1) : ℤ) : ZMod p) := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  have h1 := genocchi_all (2 * m + 1)
  have hq : ((2 ^ (2 * m + 1) * g : ℤ) : ℚ) = ((2 * (m + 1) * fs (2 * m + 1) : ℤ) : ℚ) := by
    push_cast
    rw [← hg]
    unfold genocchi ee at *
    push_cast at *
    rw [show (4 : ℚ) ^ (m + 1) = 2 ^ (2 * m + 1 + 1) by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring, h1]
    field_simp
    ring
  have hz := congrArg (Int.cast : ℤ → ZMod p) (Int.cast_injective hq)
  have hc := cong_fs p hodd (2 * m + 1)
  push_cast at hz hc
  apply mul_left_cancel₀ (pow_ne_zero (2 * m + 1 + 1) hne)
  linear_combination (2 : ZMod p) * hz + (2 * (m + 1) : ZMod p) * hc

theorem ss_period (p t n : ℕ) (hn : 1 ≤ n) (hx : ∀ x : ZMod p, x ^ (2 * t + 1) = x) :
    ((ss p (n + 2 * t) : ℤ) : ZMod p) = ((ss p n : ℤ) : ZMod p) := by
  unfold ss
  push_cast
  apply sum_congr rfl
  intro i _
  congr 1
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  rw [show r + 1 + 2 * t = r + (2 * t + 1) by ring, pow_add, hx, pow_succ]

theorem period_gen (p t : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hx : ∀ x : ZMod p, x ^ (2 * t + 1) = x) (ht : (2 * t : ZMod p) = 0) : IsPeriod p t := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g1, hg1⟩ := genocchi_int (m + 1)
  obtain ⟨g2, hg2⟩ := genocchi_int (m + 1 + t)
  have e1 := genocchi_mod p hp2 m g1 hg1
  have e2 := genocchi_mod p hp2 (m + t) g2 (by rw [← hg2]; congr 1; ring)
  rw [show 2 * (m + t) + 1 = 2 * m + 1 + 2 * t by ring, ss_period p t _ (by omega) hx] at e2
  have hd : ((g1 - g2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [e1, e2]
    push_cast
    linear_combination (-(ss p (2 * m + 1) : ZMod p)) * ht
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hd
  refine AddCommGroup.modEq_iff_zsmul'.2 ⟨z, ?_⟩
  rw [hg1, hg2, zsmul_eq_mul]
  have := congrArg (Int.cast : ℤ → ℚ) hz
  push_cast at this
  linear_combination this

theorem pow3 : ∀ x : ZMod 3, x ^ (2 * 3 + 1) = x := by decide

theorem pow7 : ∀ x : ZMod 7, x ^ (2 * 21 + 1) = x := by decide

theorem t3 : (2 * ((3 : ℕ) : ZMod 3)) = 0 := by decide

theorem t7 : (2 * ((21 : ℕ) : ZMod 7)) = 0 := by decide

theorem period_mod3 : IsPeriod 3 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact period_gen 3 3 (by norm_num) pow3 t3

theorem period_mod7 : IsPeriod 7 21 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact period_gen 7 21 (by norm_num) pow7 t7

theorem a_21 : a 21 = 63 := by
  have h : (21 : ℕ).primeFactors = {3, 7} := by
    rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    rfl
  rw [a, h]
  norm_num

theorem period_mul {m t : ℕ} (h : IsPeriod m t) (j : ℕ) : IsPeriod m (t * j) := by
  obtain ⟨k₀, hk⟩ := h
  refine ⟨k₀, fun k hk' => ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have := hk (k + t * j) (by omega)
    rw [show k + t * (j + 1) = k + t * j + t by ring]
    exact this.trans ih

theorem crt {x y : ℚ} (h3 : x ≡ y [PMOD (3 : ℚ)]) (h7 : x ≡ y [PMOD (7 : ℚ)]) :
    x ≡ y [PMOD (21 : ℚ)] := by
  obtain ⟨z₁, hz₁⟩ := AddCommGroup.modEq_iff_zsmul'.1 h3
  obtain ⟨z₂, hz₂⟩ := AddCommGroup.modEq_iff_zsmul'.1 h7
  have hz : (z₁ * 3 : ℤ) = z₂ * 7 := by
    have : ((z₁ * 3 : ℤ) : ℚ) = ((z₂ * 7 : ℤ) : ℚ) := by
      push_cast
      simp only [zsmul_eq_mul] at hz₁ hz₂
      linarith
    exact_mod_cast this
  have h7d : (7 : ℤ) ∣ z₁ := by omega
  obtain ⟨w, hw⟩ := h7d
  refine AddCommGroup.modEq_iff_zsmul'.2 ⟨w, ?_⟩
  rw [hz₁, hw]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem period_mod21 : IsPeriod 21 21 := by
  obtain ⟨k₁, hk₁⟩ := period_mul period_mod3 7
  obtain ⟨k₂, hk₂⟩ := period_mod7
  refine ⟨max k₁ k₂, fun k hk => ?_⟩
  have a3 := hk₁ k (le_of_max_le_left hk)
  have a7 := hk₂ k (le_of_max_le_right hk)
  norm_num at a3 a7 ⊢
  exact crt a3 a7

theorem p21_le_21 : periodLength 21 ≤ 21 :=
  Nat.sInf_le ⟨by norm_num, show IsPeriod 21 21 from period_mod21⟩

theorem period_sub {m t s : ℕ} (ht : IsPeriod m t) (hs : IsPeriod m s) (hst : s ≤ t) :
    IsPeriod m (t - s) := by
  obtain ⟨k₁, hk₁⟩ := ht
  obtain ⟨k₂, hk₂⟩ := hs
  refine ⟨max k₁ k₂, fun k hk => ?_⟩
  have h1 := hk₂ (k + (t - s)) (by omega)
  have h2 := hk₁ k (le_of_max_le_left hk)
  rw [show k + (t - s) + s = k + t by omega] at h1
  exact h1.symm.trans h2

theorem p21_ne_63 : periodLength 21 ≠ 63 := by
  have := p21_le_21
  omega

end OMA.P_oeis_a090780

open OMA.S_oeis_a090780 OMA.P_oeis_a090780 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090780.main) := by
  intro h
  have h10 := h 10
  rw [show 2 * 10 + 1 = 21 by norm_num, a_21] at h10
  have h63 : periodLength 21 = 63 := by exact_mod_cast h10
  exact p21_ne_63 h63
