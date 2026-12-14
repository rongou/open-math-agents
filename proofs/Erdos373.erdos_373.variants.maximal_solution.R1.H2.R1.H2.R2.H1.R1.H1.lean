import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Smooth-index bound for fundamental Pell units

For every fundamental Pell unit `u : Solution₁ (d : ℤ)`, if every prime divisor of `(u^k).y`
is strictly less than `101`, then `k ≤ 1100`.
-/

namespace Erdos373H1Proof

open Pell Pell.Solution₁

section Algebra

variable {d : ℤ}

private lemma coe_pow_eq (u : Solution₁ d) (n : ℕ) :
    ((u ^ n : Solution₁ d) : ℤ√d) = (u : ℤ√d) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change ((u ^ n : Solution₁ d) : ℤ√d) * (u : ℤ√d) = _
    rw [ih]

private lemma y_add (u : Solution₁ d) (m n : ℕ) :
    (u ^ (m + n)).y = (u ^ m).x * (u ^ n).y + (u ^ m).y * (u ^ n).x := by
  rw [pow_add, y_mul]

private lemma y_sub (u : Solution₁ d) {m n : ℕ} (h : n ≤ m) :
    (u ^ (m - n)).y = (u ^ m).y * (u ^ n).x - (u ^ m).x * (u ^ n).y := by
  have heq : u ^ (m - n) = u ^ m * (u ^ n)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← pow_add, Nat.sub_add_cancel h]
  rw [heq, y_mul, x_inv, y_inv]
  ring

private lemma y_dvd_y_mul (u : Solution₁ d) (m t : ℕ) :
    (u ^ m).y ∣ (u ^ (m * t)).y := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, y_add]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

private lemma y_dvd_y_of_dvd (u : Solution₁ d) {m n : ℕ} (h : m ∣ n) :
    (u ^ m).y ∣ (u ^ n).y := by
  rcases h with ⟨t, rfl⟩
  exact y_dvd_y_mul u m t

private lemma dvd_y_gcd (u : Solution₁ d) (M : ℤ) (a b : ℕ)
    (ha : M ∣ (u ^ a).y) (hb : M ∣ (u ^ b).y) :
    M ∣ (u ^ Nat.gcd a b).y := by
  suffices ∀ s a b, a + b = s → M ∣ (u ^ a).y → M ∣ (u ^ b).y → M ∣ (u ^ Nat.gcd a b).y from
    this (a + b) a b rfl ha hb
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hab ha hb
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simpa using hb
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simpa using ha
    rcases le_total a b with hle | hle
    · have hsub : M ∣ (u ^ (b - a)).y := by
        rw [y_sub u hle]
        exact dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_right ha _)
      have hlt : a + (b - a) < s := by omega
      have hgcd : Nat.gcd a (b - a) = Nat.gcd a b := Nat.gcd_sub_self_right hle
      rw [← hgcd]
      exact ih (a + (b - a)) hlt a (b - a) rfl ha hsub
    · have hsub : M ∣ (u ^ (a - b)).y := by
        rw [y_sub u hle]
        exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
      have hlt : (a - b) + b < s := by omega
      have hgcd : Nat.gcd (a - b) b = Nat.gcd a b := Nat.gcd_sub_self_left hle
      rw [← hgcd]
      exact ih ((a - b) + b) hlt (a - b) b rfl hsub hb

private lemma pow_x_y_cong (a : Solution₁ d) (t : ℕ) :
    a.y ^ 2 ∣ (a ^ t).x - a.x ^ t ∧
    a.y ^ 3 ∣ (a ^ t).y - (t : ℤ) * a.x ^ (t - 1) * a.y := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨⟨c, hc⟩, ⟨e, he⟩⟩
    have hxt : (a ^ t).x = a.x ^ t + a.y ^ 2 * c := by linarith
    have hyt : (a ^ t).y = (t : ℤ) * a.x ^ (t - 1) * a.y + a.y ^ 3 * e := by linarith
    have ht_mul : (t : ℤ) * a.x ^ (t - 1) * a.x = (t : ℤ) * a.x ^ t := by
      cases t with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [mul_assoc, ← pow_succ]
    constructor
    · refine ⟨c * a.x + d * ((t : ℤ) * a.x ^ (t - 1)) + d * a.y ^ 2 * e, ?_⟩
      rw [pow_succ, x_mul, hxt, hyt]
      ring
    · refine ⟨c + e * a.x, ?_⟩
      rw [pow_succ, y_mul, hxt, hyt]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      linear_combination ht_mul * a.y

private lemma isCoprime_x_y (a : Solution₁ d) : IsCoprime a.x a.y :=
  ⟨a.x, -d * a.y, by linear_combination a.prop⟩

private lemma not_dvd_x_of_dvd_y {a : Solution₁ d} {p : ℕ} (hp : p.Prime)
    (hy : (p : ℤ) ∣ a.y) : ¬ (p : ℤ) ∣ a.x := by
  intro hx
  have h1 : (p : ℤ) ∣ 1 := by
    have h := a.prop
    have hd : (p : ℤ) ∣ a.x ^ 2 - d * a.y ^ 2 :=
      dvd_sub (dvd_pow hx two_ne_zero) (dvd_mul_of_dvd_right (dvd_pow hy two_ne_zero) d)
    rwa [h] at hd
  have h2 : p ∣ 1 := by exact_mod_cast h1
  exact hp.not_dvd_one h2

private lemma zsqrtd_re_pow (x : ℤ) (n : ℕ) :
    ((⟨x, 0⟩ : ℤ√d) ^ n) = ⟨x ^ n, 0⟩ := by
  induction n with
  | zero =>
    ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [pow_succ]

private lemma zsqrtd_natCast (m : ℕ) :
    (m : ℤ√d) = ⟨(m : ℤ), 0⟩ := by
  induction m with
  | zero => ext <;> rfl
  | succ m ih =>
    rw [Nat.cast_succ, ih]
    ext
    · change (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ); push_cast; ring
    · change (0 : ℤ) + 0 = 0; ring

private lemma zsqrtd_im_pow_two_mul (y : ℤ) (r : ℕ) :
    ((⟨0, y⟩ : ℤ√d) ^ (2 * r)) = ⟨(d * y ^ 2) ^ r, 0⟩ := by
  induction r with
  | zero =>
    ext <;> simp
  | succ r ih =>
    rw [Nat.mul_succ, pow_add, ih]
    have hsq : ((⟨0, y⟩ : ℤ√d) ^ 2) = ⟨d * y ^ 2, 0⟩ := by
      rw [pow_two]
      ext
      · simp only [Zsqrtd.re_mul]; ring
      · simp only [Zsqrtd.im_mul]; ring
    rw [hsq]
    ext
    · simp only [Zsqrtd.re_mul]
      ring
    · simp only [Zsqrtd.im_mul]
      ring

private lemma zsqrtd_im_pow_odd (y : ℤ) (r : ℕ) :
    ((⟨0, y⟩ : ℤ√d) ^ (2 * r + 1)) = ⟨0, y ^ (2 * r + 1) * d ^ r⟩ := by
  rw [pow_succ, zsqrtd_im_pow_two_mul]
  ext
  · simp only [Zsqrtd.re_mul]
    ring
  · simp only [Zsqrtd.im_mul]
    ring

private lemma zsqrtd_dvd_mul_nat (p : ℕ) (z : ℤ√d) (m : ℕ) (hm : p ∣ m) :
    (p : ℤ) ∣ (z * (m : ℤ√d)).re ∧ (p : ℤ) ∣ (z * (m : ℤ√d)).im := by
  have hm' : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  rw [zsqrtd_natCast]
  have hre : (z * (⟨(m : ℤ), 0⟩ : ℤ√d)).re = z.re * (m : ℤ) := by
    simp only [Zsqrtd.re_mul]
    ring
  have him : (z * (⟨(m : ℤ), 0⟩ : ℤ√d)).im = z.im * (m : ℤ) := by
    simp only [Zsqrtd.im_mul]
    ring
  rw [hre, him]
  exact ⟨dvd_mul_of_dvd_right hm' _, dvd_mul_of_dvd_right hm' _⟩

private lemma exists_rank_le (u : Solution₁ d) {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p + 1 ∧ (p : ℤ) ∣ (u ^ m).y := by
  rcases eq_or_ne p 2 with rfl | hp2
  · refine ⟨2, by omega, by omega, ?_⟩
    rw [sq, y_mul]
    exact ⟨u.x * u.y, by ring⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp_odd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · exfalso
      have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h1
      · omega
      · exact hp2 h1.symm
    · exact h
  set r := (p - 1) / 2
  have hpr : p = 2 * r + 1 := by omega
  have hr1 : 1 ≤ r := by omega
  let a : ℤ√d := ⟨u.x, 0⟩
  let b : ℤ√d := ⟨0, u.y⟩
  have huab : (u : ℤ√d) = a + b := by
    ext
    · simp [a, b, Solution₁.x]
    · simp [a, b, Solution₁.y]
  have hpow : ((u ^ p : Solution₁ d) : ℤ√d) =
      b ^ p + (∑ k ∈ Finset.range (p - 1), a ^ (k + 1) * b ^ (p - (k + 1)) * (p.choose (k + 1))) + a ^ p := by
    rw [coe_pow_eq, huab, add_pow, Finset.sum_range_succ]
    have hpos : p = (p - 1) + 1 := by omega
    conv_lhs =>
      lhs
      rw [hpos, Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
      mul_one, one_mul, Nat.sub_self]
    rw [← hpos]
    abel
  have hmid : (p : ℤ) ∣
      (∑ k ∈ Finset.range (p - 1), a ^ (k + 1) * b ^ (p - (k + 1)) * (p.choose (k + 1))).re ∧
      (p : ℤ) ∣
      (∑ k ∈ Finset.range (p - 1), a ^ (k + 1) * b ^ (p - (k + 1)) * (p.choose (k + 1))).im := by
    have hre : ∀ s : Finset ℕ, (∀ k ∈ s, k < p - 1) →
        (p : ℤ) ∣ (∑ k ∈ s, a ^ (k + 1) * b ^ (p - (k + 1)) * (p.choose (k + 1))).re ∧
        (p : ℤ) ∣ (∑ k ∈ s, a ^ (k + 1) * b ^ (p - (k + 1)) * (p.choose (k + 1))).im := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert k s hks ih =>
        intro hs
        rw [Finset.sum_insert hks]
        have hk : k < p - 1 := hs k (Finset.mem_insert_self k s)
        have hch : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) (by omega)
        have hterm := zsqrtd_dvd_mul_nat p (a ^ (k + 1) * b ^ (p - (k + 1))) (p.choose (k + 1)) hch
        have hrest := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
        exact ⟨dvd_add hterm.1 hrest.1, dvd_add hterm.2 hrest.2⟩
    exact hre (Finset.range (p - 1)) (fun k hk => Finset.mem_range.mp hk)
  have hxp_diff : (p : ℤ) ∣ (u ^ p).x - u.x ^ p := by
    have h1 : (u ^ p).x = ((u ^ p : Solution₁ d) : ℤ√d).re := rfl
    rw [h1, hpow]
    change (p : ℤ) ∣ ((b ^ p).re +
      (∑ k ∈ Finset.range (p - 1), a ^ (k + 1) * b ^ (p - (k + 1)) * (p.choose (k + 1))).re +
      (a ^ p).re) - u.x ^ p
    rw [hpr, zsqrtd_im_pow_odd, ← hpr, zsqrtd_re_pow]
    simpa using hmid.1
  have hyp_diff : (p : ℤ) ∣ (u ^ p).y - u.y ^ p * d ^ r := by
    have h1 : (u ^ p).y = ((u ^ p : Solution₁ d) : ℤ√d).im := rfl
    rw [h1, hpow]
    change (p : ℤ) ∣ ((b ^ p).im +
      (∑ k ∈ Finset.range (p - 1), a ^ (k + 1) * b ^ (p - (k + 1)) * (p.choose (k + 1))).im +
      (a ^ p).im) - u.y ^ p * d ^ r
    rw [hpr, zsqrtd_im_pow_odd, ← hpr, zsqrtd_re_pow]
    simpa [hpr] using hmid.2
  have : Fact p.Prime := ⟨hp⟩
  have hflt : ∀ z : ℤ, (p : ℤ) ∣ z ^ p - z := by
    intro z
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]
  have hx_cong : (p : ℤ) ∣ (u ^ p).x - u.x := by
    rw [show (u ^ p).x - u.x = ((u ^ p).x - u.x ^ p) + (u.x ^ p - u.x) by ring]
    exact dvd_add hxp_diff (hflt u.x)
  have hy_cong : (p : ℤ) ∣ (u ^ p).y - u.y * d ^ r := by
    rw [show (u ^ p).y - u.y * d ^ r =
      ((u ^ p).y - u.y ^ p * d ^ r) + (u.y ^ p - u.y) * d ^ r by ring]
    exact dvd_add hyp_diff (dvd_mul_of_dvd_left (hflt u.y) (d ^ r))
  by_cases hpd : (p : ℤ) ∣ d
  · refine ⟨p, by omega, by omega, ?_⟩
    have hdr : (p : ℤ) ∣ d ^ r := dvd_pow hpd (by omega)
    have h0 : (p : ℤ) ∣ u.y * d ^ r := dvd_mul_of_dvd_right hdr _
    have hsum := dvd_add hy_cong h0
    simpa using hsum
  · have hd0 : (d : ZMod p) ≠ 0 := by
      intro h0
      exact hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h0)
    have hsq : ((d : ZMod p) ^ r) ^ 2 = 1 := by
      rw [← pow_mul, show r * 2 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hd0
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · have hdr : (p : ℤ) ∣ d ^ r - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [h1, sub_self]
      have hy_sub1 : (p : ℤ) ∣ (u ^ p).y - u.y := by
        rw [show (u ^ p).y - u.y = ((u ^ p).y - u.y * d ^ r) + u.y * (d ^ r - 1) by ring]
        exact dvd_add hy_cong (dvd_mul_of_dvd_right hdr u.y)
      refine ⟨p - 1, by omega, by omega, ?_⟩
      rw [y_sub u (by omega : 1 ≤ p), pow_one]
      have hcomb : (u ^ p).y * u.x - (u ^ p).x * u.y =
          ((u ^ p).y - u.y) * u.x - ((u ^ p).x - u.x) * u.y := by ring
      rw [hcomb]
      exact dvd_sub (dvd_mul_of_dvd_left hy_sub1 _) (dvd_mul_of_dvd_left hx_cong _)
    · have hdr : (p : ℤ) ∣ d ^ r + 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [h1, neg_add_cancel]
      have hy_add1 : (p : ℤ) ∣ (u ^ p).y + u.y := by
        rw [show (u ^ p).y + u.y = ((u ^ p).y - u.y * d ^ r) + u.y * (d ^ r + 1) by ring]
        exact dvd_add hy_cong (dvd_mul_of_dvd_right hdr u.y)
      refine ⟨p + 1, by omega, by omega, ?_⟩
      rw [y_add u p 1, pow_one]
      have hcomb : (u ^ p).x * u.y + (u ^ p).y * u.x =
          ((u ^ p).x - u.x) * u.y + ((u ^ p).y + u.y) * u.x := by ring
      rw [hcomb]
      exact dvd_add (dvd_mul_of_dvd_left hx_cong _) (dvd_mul_of_dvd_left hy_add1 _)

end Algebra

section Valuation

private lemma padicValNat_y_mul_of_not_dvd {d : ℤ} {a : Solution₁ d}
    (hax : 0 < a.x) (hay : 0 < a.y) {p : ℕ} (hp : p.Prime)
    (hpy : (p : ℤ) ∣ a.y) {t : ℕ} (ht0 : 0 < t) (hpt : ¬ p ∣ t) :
    padicValNat p ((a ^ t).y).toNat = padicValNat p a.y.toNat := by
  have : Fact p.Prime := ⟨hp⟩
  have hat_pos : 0 < (a ^ t).y := by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0.ne'
    exact y_pow_succ_pos hax hay t'
  have hdvd : a.y ∣ (a ^ t).y := by
    have h := y_dvd_y_mul a 1 t
    simpa using h
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 0 < q := by nlinarith
  have hcong := (pow_x_y_cong a t).2
  have hq_cong : a.y ^ 2 ∣ q - (t : ℤ) * a.x ^ (t - 1) := by
    rcases hcong with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hmul : a.y * (q - (t : ℤ) * a.x ^ (t - 1)) = a.y * (a.y ^ 2 * c) := by
      linear_combination hc - hq
    exact mul_left_cancel₀ hay.ne' hmul
  have hp_not_q : ¬ (p : ℤ) ∣ q := by
    intro hpq
    have hp_diff : (p : ℤ) ∣ q - (t : ℤ) * a.x ^ (t - 1) :=
      dvd_trans (dvd_trans hpy (dvd_pow_self a.y two_ne_zero)) hq_cong
    have hp_tx : (p : ℤ) ∣ (t : ℤ) * a.x ^ (t - 1) := by
      have h := dvd_sub hpq hp_diff
      simpa using h
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpz.dvd_or_dvd hp_tx with h1 | h1
    · exact hpt (by exact_mod_cast h1)
    · exact not_dvd_x_of_dvd_y hp hpy (hpz.dvd_of_dvd_pow h1)
  have hnat : ((a ^ t).y).toNat = a.y.toNat * q.toNat :=
    Int.ofNat.inj (by
      simpa only [Int.ofNat_eq_natCast, Nat.cast_mul, Int.toNat_of_nonneg hat_pos.le,
        Int.toNat_of_nonneg hay.le, Int.toNat_of_nonneg hq_pos.le] using hq)
  have ha0 : a.y.toNat ≠ 0 := by omega
  have hq0 : q.toNat ≠ 0 := by omega
  have hp_not_qnat : ¬ p ∣ q.toNat := by
    intro h
    apply hp_not_q
    have h' : (p : ℤ) ∣ (q.toNat : ℤ) := by exact_mod_cast h
    rwa [Int.toNat_of_nonneg hq_pos.le] at h'
  rw [hnat, padicValNat.mul ha0 hq0, padicValNat.eq_zero_of_not_dvd hp_not_qnat, add_zero]

private lemma padicValNat_y_pow_prime {d : ℤ} {a : Solution₁ d}
    (hax : 0 < a.x) (hay : 0 < a.y) {p : ℕ} (hp : p.Prime)
    (hpy : (p : ℤ) ∣ a.y) :
    padicValNat p ((a ^ p).y).toNat = padicValNat p a.y.toNat + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hap_pos : 0 < (a ^ p).y := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    exact y_pow_succ_pos hax hay p'
  have hdvd : a.y ∣ (a ^ p).y := by
    have h := y_dvd_y_mul a 1 p
    simpa using h
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 0 < q := by nlinarith
  have hcong := (pow_x_y_cong a p).2
  have hq_cong : a.y ^ 2 ∣ q - (p : ℤ) * a.x ^ (p - 1) := by
    rcases hcong with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hmul : a.y * (q - (p : ℤ) * a.x ^ (p - 1)) = a.y * (a.y ^ 2 * c) := by
      linear_combination hc - hq
    exact mul_left_cancel₀ hay.ne' hmul
  have hp2_diff : (p : ℤ) ^ 2 ∣ q - (p : ℤ) * a.x ^ (p - 1) :=
    dvd_trans (pow_dvd_pow_of_dvd hpy 2) hq_cong
  have hp_q : (p : ℤ) ∣ q := by
    have h1 : (p : ℤ) ∣ q - (p : ℤ) * a.x ^ (p - 1) :=
      dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hp2_diff
    have h2 : (p : ℤ) ∣ (p : ℤ) * a.x ^ (p - 1) := dvd_mul_right _ _
    have h3 := dvd_add h1 h2
    simpa using h3
  have hp2_not_q : ¬ (p : ℤ) ^ 2 ∣ q := by
    intro hp2q
    have hp2_px : (p : ℤ) ^ 2 ∣ (p : ℤ) * a.x ^ (p - 1) := by
      have h := dvd_sub hp2q hp2_diff
      simpa using h
    rcases hp2_px with ⟨c, hc⟩
    have hp_x : (p : ℤ) ∣ a.x ^ (p - 1) := by
      refine ⟨c, ?_⟩
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      apply mul_left_cancel₀ hp0
      linear_combination hc
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact not_dvd_x_of_dvd_y hp hpy (hpz.dvd_of_dvd_pow hp_x)
  have hnat : ((a ^ p).y).toNat = a.y.toNat * q.toNat :=
    Int.ofNat.inj (by
      simpa only [Int.ofNat_eq_natCast, Nat.cast_mul, Int.toNat_of_nonneg hap_pos.le,
        Int.toNat_of_nonneg hay.le, Int.toNat_of_nonneg hq_pos.le] using hq)
  have ha0 : a.y.toNat ≠ 0 := by omega
  have hq0 : q.toNat ≠ 0 := by omega
  have hp_qnat : p ∣ q.toNat := by
    have h' : (p : ℤ) ∣ (q.toNat : ℤ) := by rwa [Int.toNat_of_nonneg hq_pos.le]
    exact_mod_cast h'
  rcases hp_qnat with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    exact hq0 hr
  have hp_not_r : ¬ p ∣ r := by
    intro hpr
    rcases hpr with ⟨s, hs⟩
    apply hp2_not_q
    refine ⟨s, ?_⟩
    have hqeq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_pos.le
    rw [← hqeq, hr, hs]
    push_cast
    ring
  rw [hnat, padicValNat.mul ha0 hq0, hr, padicValNat.mul hp.ne_zero hr0,
    padicValNat.self hp.one_lt, padicValNat.eq_zero_of_not_dvd hp_not_r, add_zero]

private lemma padicValNat_y_pow_prime_pow {d : ℤ} {a : Solution₁ d}
    (hax : 0 < a.x) (hay : 0 < a.y) {p : ℕ} (hp : p.Prime)
    (hpy : (p : ℤ) ∣ a.y) (e : ℕ) :
    padicValNat p ((a ^ (p ^ e)).y).toNat = padicValNat p a.y.toNat + e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul]
    have hax' : 0 < (a ^ (p ^ e)).x := x_pow_pos hax _
    have hay' : 0 < (a ^ (p ^ e)).y := by
      have hpe : 0 < p ^ e := pow_pos hp.pos e
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpe.ne'
      rw [hn]
      exact y_pow_succ_pos hax hay n
    have hpy' : (p : ℤ) ∣ (a ^ (p ^ e)).y := by
      have hd := y_dvd_y_mul a 1 (p ^ e)
      simp only [pow_one, one_mul] at hd
      exact dvd_trans hpy hd
    rw [padicValNat_y_pow_prime hax' hay' hp hpy', ih]
    omega

private lemma padicValNat_y_mul {d : ℤ} {a : Solution₁ d}
    (hax : 0 < a.x) (hay : 0 < a.y) {p : ℕ} (hp : p.Prime)
    (hpy : (p : ℤ) ∣ a.y) {t : ℕ} (ht0 : 0 < t) :
    padicValNat p ((a ^ t).y).toNat = padicValNat p a.y.toNat + padicValNat p t := by
  have : Fact p.Prime := ⟨hp⟩
  set e := padicValNat p t
  have hpe_dvd : p ^ e ∣ t := pow_padicValNat_dvd
  rcases hpe_dvd with ⟨s, hs⟩
  have hs0 : 0 < s := by
    by_contra h
    have hs0' : s = 0 := by omega
    rw [hs0', mul_zero] at hs
    omega
  have hps : ¬ p ∣ s := by
    intro hps
    have h1 : p ^ (e + 1) ∣ t := by
      rw [hs, pow_succ]
      rcases hps with ⟨r, rfl⟩
      exact ⟨r, by ring⟩
    have h2 : e + 1 ≤ padicValNat p t :=
      (padicValNat_dvd_iff_le ht0.ne').mp h1
    omega
  have hax' : 0 < (a ^ (p ^ e)).x := x_pow_pos hax _
  have hay' : 0 < (a ^ (p ^ e)).y := by
    have hpe : 0 < p ^ e := pow_pos hp.pos e
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpe.ne'
    rw [hn]
    exact y_pow_succ_pos hax hay n
  have hpy' : (p : ℤ) ∣ (a ^ (p ^ e)).y := by
    have hd := y_dvd_y_mul a 1 (p ^ e)
    simp only [pow_one, one_mul] at hd
    exact dvd_trans hpy hd
  rw [hs, pow_mul, padicValNat_y_mul_of_not_dvd hax' hay' hp hpy' hs0 hps,
    padicValNat_y_pow_prime_pow hax hay hp hpy e]

private lemma prod_prime_pow_padicValNat_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ S, p ^ padicValNat p n ≤ n := by
  have hdisj : Disjoint (S ∩ n.primeFactors) (S \ n.primeFactors) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hsplit : ∏ p ∈ S, p ^ padicValNat p n =
      (∏ p ∈ S ∩ n.primeFactors, p ^ padicValNat p n) *
      (∏ p ∈ S \ n.primeFactors, p ^ padicValNat p n) := by
    have hunion : (S ∩ n.primeFactors) ∪ (S \ n.primeFactors) = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [← Finset.prod_union hdisj, hunion]
  have hsecond : ∏ p ∈ S \ n.primeFactors, p ^ padicValNat p n = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpS, hpnot⟩
    have hp_prime := hS p hpS
    have hndvd : ¬ p ∣ n := by
      intro hd
      exact hpnot (Nat.mem_primeFactors.mpr ⟨hp_prime, hd, hn.ne'⟩)
    rw [padicValNat.eq_zero_of_not_dvd hndvd, pow_zero]
  rw [hsplit, hsecond, mul_one]
  have hfull : ∏ p ∈ n.primeFactors, p ^ padicValNat p n = n := by
    calc ∏ p ∈ n.primeFactors, p ^ padicValNat p n
        = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_congr rfl fun p hp => by
            rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
      _ = n := by
          rw [← Nat.support_factorization]
          exact Nat.prod_factorization_pow_eq_self hn.ne'
  have hdvd : (∏ p ∈ S ∩ n.primeFactors, p ^ padicValNat p n) ∣
      (∏ p ∈ n.primeFactors, p ^ padicValNat p n) :=
    Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
  rw [hfull] at hdvd
  exact Nat.le_of_dvd hn hdvd

private lemma prod_prime_pow_padicValNat_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : 0 < n) (hsub : n.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ padicValNat p n = n := by
  have hsplit : ∏ p ∈ S, p ^ padicValNat p n =
      (∏ p ∈ n.primeFactors, p ^ padicValNat p n) *
      (∏ p ∈ S \ n.primeFactors, p ^ padicValNat p n) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have hsecond : ∏ p ∈ S \ n.primeFactors, p ^ padicValNat p n = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpS, hpnot⟩
    have hp_prime := hS p hpS
    have hndvd : ¬ p ∣ n := by
      intro hd
      exact hpnot (Nat.mem_primeFactors.mpr ⟨hp_prime, hd, hn.ne'⟩)
    rw [padicValNat.eq_zero_of_not_dvd hndvd, pow_zero]
  have hfull : ∏ p ∈ n.primeFactors, p ^ padicValNat p n = n := by
    calc ∏ p ∈ n.primeFactors, p ^ padicValNat p n
        = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_congr rfl fun p hp => by
            rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
      _ = n := by
          rw [← Nat.support_factorization]
          exact Nat.prod_factorization_pow_eq_self hn.ne'
  rw [hsplit, hsecond, mul_one, hfull]

end Valuation

section Growth

private lemma real_pell_pow {d : ℕ} (u : Solution₁ (d : ℤ)) (n : ℕ) :
    ((u ^ n).x : ℝ) + ((u ^ n).y : ℝ) * Real.sqrt (d : ℝ) =
      ((u.x : ℝ) + (u.y : ℝ) * Real.sqrt (d : ℝ)) ^ n ∧
    ((u ^ n).x : ℝ) - ((u ^ n).y : ℝ) * Real.sqrt (d : ℝ) =
      ((u.x : ℝ) - (u.y : ℝ) * Real.sqrt (d : ℝ)) ^ n := by
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, x_mul, y_mul]
    push_cast
    constructor
    · rw [← ih.1]
      linear_combination -((u ^ n).y : ℝ) * (u.y : ℝ) * hsq
    · rw [← ih.2]
      linear_combination -((u ^ n).y : ℝ) * (u.y : ℝ) * hsq

private lemma y_ratio_bounds {d : ℕ} {u : Solution₁ (d : ℤ)} (hu : IsFundamental u)
    {m : ℕ} (hm : 1 ≤ m) :
    let α : ℝ := (u.x : ℝ) + (u.y : ℝ) * Real.sqrt (d : ℝ)
    3 ≤ α ∧
    α ^ (m - 1) ≤ ((u ^ m).y : ℝ) / (u.y : ℝ) ∧
    ((u ^ m).y : ℝ) / (u.y : ℝ) ≤ (9 / 8 : ℝ) * α ^ (m - 1) := by
  set α : ℝ := (u.x : ℝ) + (u.y : ℝ) * Real.sqrt (d : ℝ)
  set β : ℝ := (u.x : ℝ) - (u.y : ℝ) * Real.sqrt (d : ℝ)
  have hux : (2 : ℝ) ≤ (u.x : ℝ) := by exact_mod_cast hu.1
  have huy : (1 : ℝ) ≤ (u.y : ℝ) := by exact_mod_cast hu.2.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hu.d_pos
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hprop : (u.x : ℝ) ^ 2 - (d : ℝ) * (u.y : ℝ) ^ 2 = 1 := by exact_mod_cast u.prop
  have hysqrt_sq : ((u.y : ℝ) * Real.sqrt (d : ℝ)) ^ 2 = (u.x : ℝ) ^ 2 - 1 := by
    rw [mul_pow, hsq]
    linarith
  have hysqrt_ge1 : (1 : ℝ) ≤ (u.y : ℝ) * Real.sqrt (d : ℝ) := by
    have hnonneg : 0 ≤ (u.y : ℝ) * Real.sqrt (d : ℝ) := by positivity
    nlinarith [hysqrt_sq, hux]
  have hα3 : (3 : ℝ) ≤ α := by
    dsimp [α]
    linarith
  have hαpos : 0 < α := by linarith
  have hαβ : α * β = 1 := by
    dsimp [α, β]
    nlinarith [hsq, hprop]
  have hβeq : β = α⁻¹ := by
    field_simp [hαpos.ne']
    linarith
  have hβpos : 0 < β := by rw [hβeq]; positivity
  have hsub_m : 2 * ((u ^ m).y : ℝ) * Real.sqrt (d : ℝ) = α ^ m - β ^ m := by
    have h := real_pell_pow u m
    linarith [h.1, h.2]
  have hsub_1 : 2 * (u.y : ℝ) * Real.sqrt (d : ℝ) = α - β := by
    have h := real_pell_pow u 1
    simp only [pow_one] at h
    linarith [h.1, h.2]
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have huy_pos : (0 : ℝ) < (u.y : ℝ) := by linarith
  have hden_pos : 0 < α - β := by
    rw [← hsub_1]
    positivity
  have hratio : ((u ^ m).y : ℝ) / (u.y : ℝ) = (α ^ m - β ^ m) / (α - β) := by
    have h1 : 2 * (u.y : ℝ) * Real.sqrt (d : ℝ) ≠ 0 := by positivity
    rw [← hsub_m, ← hsub_1]
    field_simp [huy_pos.ne', hsqrt_pos.ne']
  have hα_pow : α ^ (m - 1) * α = α ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hβ_pow : α ^ (m - 1) * β ≥ β ^ m := by
    have h1 : β ≤ α := by linarith
    have h2 : β ^ (m - 1) ≤ α ^ (m - 1) := pow_le_pow_left₀ hβpos.le h1 (m - 1)
    calc β ^ m = β ^ (m - 1) * β := by rw [← pow_succ, Nat.sub_add_cancel hm]
      _ ≤ α ^ (m - 1) * β := by gcongr
  refine ⟨hα3, ?_, ?_⟩
  · rw [hratio, le_div_iff₀ hden_pos]
    nlinarith [hα_pow, hβ_pow]
  · rw [hratio, div_le_iff₀ hden_pos]
    have hα_sub_β : (8 / 9 : ℝ) * α ≤ α - β := by
      have hβle : β ≤ (1 / 3 : ℝ) := by
        rw [hβeq]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    have h1 : α ^ m ≤ (9 / 8 : ℝ) * α ^ (m - 1) * (α - β) := by
      have hpow_nonneg : 0 ≤ α ^ (m - 1) := by positivity
      calc α ^ m = α ^ (m - 1) * α := hα_pow.symm
        _ = (9 / 8 : ℝ) * α ^ (m - 1) * ((8 / 9 : ℝ) * α) := by ring
        _ ≤ (9 / 8 : ℝ) * α ^ (m - 1) * (α - β) := by gcongr
    have hβm_nonneg : 0 ≤ β ^ m := by positivity
    linarith

private lemma exp_gt_linear (n : ℕ) (hn : 40 ≤ n) :
    (20 : ℝ) * ((n + 1061 : ℕ) : ℝ) < (3 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast at ih ⊢
    have h3 : (20 : ℝ) < (3 : ℝ) ^ k := by
      have hle : (3 : ℝ) ^ 40 ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      have h40 : (20 : ℝ) < (3 : ℝ) ^ 40 := by norm_num
      linarith
    rw [pow_succ]
    linarith

private lemma primes_lt_101_card :
    ((Finset.range 101).filter Nat.Prime).card = 25 := by decide

private lemma primes_lt_101_sum :
    ∑ p ∈ (Finset.range 101).filter Nat.Prime, p = 1060 := by decide

end Growth

end Erdos373H1Proof

theorem OMA.solution :
    OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro d u hu k hsmooth
  by_contra hk_gt
  push Not at hk_gt
  have hk1 : 1 ≤ k := by omega
  have hux_pos : 0 < u.x := hu.x_pos
  have huy_pos : 0 < u.y := hu.2.1
  let yn : ℕ → ℕ := fun m => ((u ^ m).y).toNat
  have hyn_cast : ∀ m : ℕ, (yn m : ℤ) = (u ^ m).y := by
    intro m
    dsimp [yn]
    cases m with
    | zero => simp
    | succ m' => exact Int.toNat_of_nonneg (Pell.Solution₁.y_pow_succ_pos hux_pos huy_pos m').le
  have hyn_pos : ∀ {m : ℕ}, 1 ≤ m → 0 < yn m := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h := Pell.Solution₁.y_pow_succ_pos hux_pos huy_pos m'
    have hc := hyn_cast m'.succ
    omega
  let S : Finset ℕ := (Finset.range 101).filter Nat.Prime
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hScard : S.card = 25 := Erdos373H1Proof.primes_lt_101_card
  have hSsum : ∑ p ∈ S, p = 1060 := Erdos373H1Proof.primes_lt_101_sum
  have hsub_k : (yn k).primeFactors ⊆ S := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ yn k := Nat.dvd_of_mem_primeFactors hp
    have hp_dvd_z : (p : ℤ) ∣ (u ^ k).y := by
      rw [← hyn_cast k]
      exact_mod_cast hp_dvd
    have hlt : p < 101 := hsmooth p hp_prime hp_dvd_z
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp_prime⟩
  -- For each prime p ∈ S, choose an index q p ∈ [1, p + 1] controlling p ^ v_p(yn k).
  have hchoice : ∀ p ∈ S, ∃ q : ℕ, 1 ≤ q ∧ q ≤ p + 1 ∧
      p ^ padicValNat p (yn k) ≤ p ^ padicValNat p (yn 1) * (yn q / yn 1) * p ^ padicValNat p k := by
    intro p hpS
    have hp : p.Prime := hS_prime p hpS
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpk : p ∣ yn k
    · by_cases hp1 : p ∣ yn 1
      · refine ⟨1, le_refl 1, by omega, ?_⟩
        have hpy1 : (p : ℤ) ∣ u.y := by
          have h := hyn_cast 1
          simp only [pow_one] at h
          rw [← h]
          exact_mod_cast hp1
        have hlte : padicValNat p (yn k) = padicValNat p (yn 1) + padicValNat p k := by
          simpa [yn] using Erdos373H1Proof.padicValNat_y_mul hux_pos huy_pos hp hpy1 hk1
        rw [hlte, Nat.div_self (hyn_pos (le_refl 1)), mul_one, pow_add]
      · have hex : ∃ m : ℕ, 1 ≤ m ∧ (p : ℤ) ∣ (u ^ m).y :=
          ⟨k, hk1, by rw [← hyn_cast k]; exact_mod_cast hpk⟩
        let z := Nat.find hex
        have hz_spec : 1 ≤ z ∧ (p : ℤ) ∣ (u ^ z).y := Nat.find_spec hex
        have hz_le : z ≤ p + 1 := by
          obtain ⟨m, hm1, hmp, hpm⟩ := Erdos373H1Proof.exists_rank_le u hp
          exact (Nat.find_min' hex ⟨hm1, hpm⟩).trans hmp
        have hz_dvd_k : z ∣ k := by
          have hpkz : (p : ℤ) ∣ (u ^ k).y := by rw [← hyn_cast k]; exact_mod_cast hpk
          have hgcd_dvd : (p : ℤ) ∣ (u ^ Nat.gcd z k).y :=
            Erdos373H1Proof.dvd_y_gcd u (p : ℤ) z k hz_spec.2 hpkz
          have hgcd_pos : 1 ≤ Nat.gcd z k := Nat.pos_of_ne_zero (by
            intro h0
            have hz0 := (Nat.gcd_eq_zero_iff.mp h0).1
            omega)
          have hle1 : z ≤ Nat.gcd z k := Nat.find_min' hex ⟨hgcd_pos, hgcd_dvd⟩
          have hle2 : Nat.gcd z k ≤ z := Nat.gcd_le_left k (by omega)
          have hge : Nat.gcd z k = z := le_antisymm hle2 hle1
          rw [← hge]
          exact Nat.gcd_dvd_right z k
        rcases hz_dvd_k with ⟨t, ht⟩
        have ht_pos : 0 < t := by
          by_contra h
          have ht0 : t = 0 := by omega
          rw [ht0, mul_zero] at ht
          omega
        have huz_x : 0 < (u ^ z).x := Pell.Solution₁.x_pow_pos hux_pos z
        have huz_y : 0 < (u ^ z).y := by
          obtain ⟨z', hz'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
          rw [hz']
          exact Pell.Solution₁.y_pow_succ_pos hux_pos huy_pos z'
        have hlte : padicValNat p (yn k) = padicValNat p (yn z) + padicValNat p t := by
          have h1 := Erdos373H1Proof.padicValNat_y_mul huz_x huz_y hp hz_spec.2 ht_pos
          rwa [← pow_mul, ← ht] at h1
        have hvt_le : padicValNat p t ≤ padicValNat p k := by
          rw [ht, padicValNat.mul (by omega) ht_pos.ne']
          omega
        have hy1_dvd_yz : yn 1 ∣ yn z := by
          have h := Erdos373H1Proof.y_dvd_y_of_dvd u (one_dvd z)
          rw [← hyn_cast 1, ← hyn_cast z] at h
          exact_mod_cast h
        have hvp_div : padicValNat p (yn z) = padicValNat p (yn z / yn 1) := by
          have hmul : yn z = yn 1 * (yn z / yn 1) := (Nat.mul_div_cancel' hy1_dvd_yz).symm
          have hq0 : yn z / yn 1 ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hmul
            have := hyn_pos hz_spec.1
            omega
          conv_lhs => rw [hmul]
          rw [padicValNat.mul (hyn_pos (le_refl 1)).ne' hq0,
            padicValNat.eq_zero_of_not_dvd hp1, zero_add]
        have hp_le_div : p ^ padicValNat p (yn z) ≤ yn z / yn 1 := by
          rw [hvp_div]
          have hqpos : 0 < yn z / yn 1 := Nat.div_pos (Nat.le_of_dvd (hyn_pos hz_spec.1) hy1_dvd_yz)
            (hyn_pos (le_refl 1))
          exact Nat.le_of_dvd hqpos pow_padicValNat_dvd
        refine ⟨z, hz_spec.1, hz_le, ?_⟩
        rw [hlte, pow_add, padicValNat.eq_zero_of_not_dvd hp1, pow_zero, one_mul]
        exact Nat.mul_le_mul hp_le_div (Nat.pow_le_pow_right hp.pos hvt_le)
    · refine ⟨1, le_refl 1, by omega, ?_⟩
      rw [padicValNat.eq_zero_of_not_dvd hpk, pow_zero, Nat.div_self (hyn_pos (le_refl 1)), mul_one]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero)
        (pow_ne_zero _ hp.ne_zero))
  let q : ℕ → ℕ := fun p => if hp : p ∈ S then (hchoice p hp).choose else 1
  have hq : ∀ p ∈ S, 1 ≤ q p ∧ q p ≤ p + 1 ∧
      p ^ padicValNat p (yn k) ≤ p ^ padicValNat p (yn 1) * (yn (q p) / yn 1) * p ^ padicValNat p k := by
    intro p hp
    simpa [q, hp] using (hchoice p hp).choose_spec
  have hprod_le : yn k ≤
      (∏ p ∈ S, p ^ padicValNat p (yn 1)) *
      (∏ p ∈ S, (yn (q p) / yn 1)) *
      (∏ p ∈ S, p ^ padicValNat p k) := by
    calc yn k = ∏ p ∈ S, p ^ padicValNat p (yn k) :=
          (Erdos373H1Proof.prod_prime_pow_padicValNat_eq S hS_prime (hyn_pos hk1) hsub_k).symm
      _ ≤ ∏ p ∈ S, (p ^ padicValNat p (yn 1) * (yn (q p) / yn 1) * p ^ padicValNat p k) :=
          Finset.prod_le_prod' fun p hp => (hq p hp).2.2
      _ = (∏ p ∈ S, p ^ padicValNat p (yn 1)) *
          (∏ p ∈ S, (yn (q p) / yn 1)) *
          (∏ p ∈ S, p ^ padicValNat p k) := by
          simp only [Finset.prod_mul_distrib]
  have hy1_prod : ∏ p ∈ S, p ^ padicValNat p (yn 1) ≤ yn 1 :=
    Erdos373H1Proof.prod_prime_pow_padicValNat_le S hS_prime (hyn_pos (le_refl 1))
  have hk_prod : ∏ p ∈ S, p ^ padicValNat p k ≤ k :=
    Erdos373H1Proof.prod_prime_pow_padicValNat_le S hS_prime hk1
  have hnat_bound : yn k ≤ yn 1 * (∏ p ∈ S, (yn (q p) / yn 1)) * k := by
    calc yn k ≤ (∏ p ∈ S, p ^ padicValNat p (yn 1)) *
            (∏ p ∈ S, (yn (q p) / yn 1)) *
            (∏ p ∈ S, p ^ padicValNat p k) := hprod_le
      _ ≤ yn 1 * (∏ p ∈ S, (yn (q p) / yn 1)) * k := by gcongr
  set α : ℝ := (u.x : ℝ) + (u.y : ℝ) * Real.sqrt (d : ℝ)
  have hyn_real : ∀ m : ℕ, (yn m : ℝ) = ((u ^ m).y : ℝ) := by
    intro m
    have hc := hyn_cast m
    exact_mod_cast hc
  have hyn1_pos_r : (0 : ℝ) < (yn 1 : ℝ) := by exact_mod_cast hyn_pos (le_refl 1)
  have hreal_bound : ((u ^ k).y : ℝ) / (u.y : ℝ) ≤
      (k : ℝ) * ∏ p ∈ S, (((u ^ (q p)).y : ℝ) / (u.y : ℝ)) := by
    have hnat_r : (yn k : ℝ) ≤ (yn 1 : ℝ) * (∏ p ∈ S, ((yn (q p) / yn 1 : ℕ) : ℝ)) * (k : ℝ) := by
      exact_mod_cast hnat_bound
    have hdiv_eq : ∀ p ∈ S, ((yn (q p) / yn 1 : ℕ) : ℝ) = ((u ^ (q p)).y : ℝ) / (u.y : ℝ) := by
      intro p hp
      have hdvd : yn 1 ∣ yn (q p) := by
        have h := Erdos373H1Proof.y_dvd_y_of_dvd u (one_dvd (q p))
        rw [← hyn_cast 1, ← hyn_cast (q p)] at h
        exact_mod_cast h
      rw [Nat.cast_div hdvd (by exact_mod_cast (hyn_pos (le_refl 1)).ne'), hyn_real, hyn_real]
      simp only [pow_one]
    have hprod_eq : (∏ p ∈ S, ((yn (q p) / yn 1 : ℕ) : ℝ)) =
        ∏ p ∈ S, (((u ^ (q p)).y : ℝ) / (u.y : ℝ)) :=
      Finset.prod_congr rfl hdiv_eq
    rw [hprod_eq, hyn_real k, hyn_real 1, pow_one] at hnat_r
    rw [div_le_iff₀ (by simpa [hyn_real 1] using hyn1_pos_r)]
    linarith
  have hk_bounds := Erdos373H1Proof.y_ratio_bounds hu hk1
  have hα3 : (3 : ℝ) ≤ α := hk_bounds.1
  have hα_pos : 0 < α := by linarith
  have hprod_upper : ∏ p ∈ S, (((u ^ (q p)).y : ℝ) / (u.y : ℝ)) ≤
      (9 / 8 : ℝ) ^ 25 * α ^ 1060 := by
    have hstep1 : ∏ p ∈ S, (((u ^ (q p)).y : ℝ) / (u.y : ℝ)) ≤
        ∏ p ∈ S, ((9 / 8 : ℝ) * α ^ (q p - 1)) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hq1 := (hq p hp).1
        have hyq_pos : (0 : ℝ) < ((u ^ (q p)).y : ℝ) := by
          rw [← hyn_real]; exact_mod_cast hyn_pos hq1
        have huy_pos_r : (0 : ℝ) < (u.y : ℝ) := by exact_mod_cast huy_pos
        positivity
      · intro p hp
        exact (Erdos373H1Proof.y_ratio_bounds hu (hq p hp).1).2.2
    have hsum_le : ∑ p ∈ S, (q p - 1) ≤ 1060 := by
      calc ∑ p ∈ S, (q p - 1) ≤ ∑ p ∈ S, p := by
            apply Finset.sum_le_sum
            intro p hp
            have := (hq p hp).2.1
            omega
        _ = 1060 := hSsum
    calc ∏ p ∈ S, (((u ^ (q p)).y : ℝ) / (u.y : ℝ))
        ≤ ∏ p ∈ S, ((9 / 8 : ℝ) * α ^ (q p - 1)) := hstep1
      _ = (∏ _p ∈ S, (9 / 8 : ℝ)) * (∏ p ∈ S, α ^ (q p - 1)) := Finset.prod_mul_distrib
      _ = (9 / 8 : ℝ) ^ S.card * α ^ (∑ p ∈ S, (q p - 1)) := by
          rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      _ = (9 / 8 : ℝ) ^ 25 * α ^ (∑ p ∈ S, (q p - 1)) := by rw [hScard]
      _ ≤ (9 / 8 : ℝ) ^ 25 * α ^ 1060 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ α) hsum_le)
            (by positivity)
  have hmain : α ^ (k - 1) ≤ (k : ℝ) * ((9 / 8 : ℝ) ^ 25 * α ^ 1060) :=
    hk_bounds.2.1.trans (hreal_bound.trans (mul_le_mul_of_nonneg_left hprod_upper (Nat.cast_nonneg k)))
  set n := k - 1061
  have hn40 : 40 ≤ n := by omega
  have hk_eq : k = n + 1061 := by omega
  have hkm1 : k - 1 = n + 1060 := by omega
  have hα_n : α ^ n ≤ (k : ℝ) * (9 / 8 : ℝ) ^ 25 := by
    have hα1060_pos : 0 < α ^ 1060 := pow_pos hα_pos 1060
    rw [hkm1, pow_add, ← mul_assoc] at hmain
    exact le_of_mul_le_mul_right hmain hα1060_pos
  have h3_n : (3 : ℝ) ^ n ≤ α ^ n := pow_le_pow_left₀ (by norm_num) hα3 n
  have h98 : (9 / 8 : ℝ) ^ 25 < 20 := by norm_num
  have hlt : (k : ℝ) * (9 / 8 : ℝ) ^ 25 < (20 : ℝ) * ((n + 1061 : ℕ) : ℝ) := by
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [← hk_eq, mul_comm (20 : ℝ)]
    exact mul_lt_mul_of_pos_left h98 hk_pos_r
  have hexp := Erdos373H1Proof.exp_gt_linear n hn40
  exact absurd (h3_n.trans (hα_n.trans hlt.le)) (not_le.mpr hexp)

