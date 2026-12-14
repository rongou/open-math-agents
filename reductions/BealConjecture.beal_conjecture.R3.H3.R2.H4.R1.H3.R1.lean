import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H3.R1
-- of step BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H3
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Symmetry Normalization, Universal Mod-8/Mod-3 Cyclotomic Locks, Chebyshev `t` Floors, and `r = 7` vs `11 ≤ r` Split for Unramified `(p, p, r)` (`7 ≤ r < p`)
Reduction of `BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H3`

For the unramified generalized Fermat wall `u + v = s^r`, `(u^p + v^p)/(u + v) = t^r`
with primes `7 ≤ r < p`:
1. **WLOG symmetry normalization:** Kills `u = v` unconditionally and normalizes `0 < v < u`.
2. **Universal mod-8 parity lock (`2 ∣ s → t % 8 = p % 8`)** and **universal mod-3 lock
   (`3 ∣ s → t % 3 = p % 3`)** via `cofactor_zmod_eq`.
3. **Universal Chebyshev `t` lower bounds:** From `(s^(p-1))^r ≤ 2^(p-1) * t^r` and `2 ≤ s`,
   extracts `2 ^ ((p - 1) * (r - 1)) ≤ t ^ r`, proving unconditionally:
   * **`381 ≤ t`** for `r = 7`, `11 ≤ p` (`2^60 ≤ t^7` vs `379^7 < 2^60`, `t % 2 = 1`).
   * **`1025 ≤ t`** for `11 ≤ r < p`, `13 ≤ p` (`(2^10)^r ≤ 2^((p-1)*(r-1)) ≤ t^r`, `t % 2 = 1`).
4. **2-way disjoint split (`H1`–`H2`):**
   * `H1` (`r = 7`, `11 ≤ p` prime): `0 < v < u`, `381 ≤ t`, `2 ∣ s → 128 ∣ u + v ∧ t % 8 = p % 8`,
     `3 ∣ s → t % 3 = p % 3`.
   * `H2` (`11 ≤ r < p`, `13 ≤ p` primes): `0 < v < u`, `1025 ≤ t`, `2 ∣ s → 2048 ∣ u + v ∧ t % 8 = p % 8`,
     `3 ∣ s → t % 3 = p % 3`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H3_R1

/-- `r = 7`, `11 ≤ p` unramified `(p, p, 7)` branch with `0 < v < u`, floor `381 ≤ t`,
`2 ∣ s → 128 ∣ u + v ∧ t % 8 = p % 8`, and `3 ∣ s → t % 3 = p % 3`. -/
def H1 : Prop :=
  ∀ u v p s t : ℕ, 0 < v → v < u → u.Coprime v → p.Prime → 11 ≤ p →
    ¬ p ∣ u + v → ¬ p ∣ s → ¬ p ∣ t → u + v = s ^ 7 →
    2 ≤ s → 381 ≤ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ 7 ≤ 2 ^ (p - 1) * t ^ 7 →
    (2 ∣ s → 128 ∣ u + v ∧ t % 8 = p % 8) →
    (3 ∣ s → t % 3 = p % 3) →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ 7

/-- `11 ≤ r < p`, `13 ≤ p` unramified `(p, p, r)` branch with `0 < v < u`, floor `1025 ≤ t`,
`2 ∣ s → 2048 ∣ u + v ∧ t % 8 = p % 8`, and `3 ∣ s → t % 3 = p % 3`. -/
def H2 : Prop :=
  ∀ u v p r s t : ℕ, 0 < v → v < u → u.Coprime v → p.Prime → r.Prime →
    11 ≤ r → r < p → 13 ≤ p →
    ¬ p ∣ u + v → ¬ p ∣ s → ¬ p ∣ t → u + v = s ^ r →
    2 ≤ s → 1025 ≤ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * t ^ r →
    (2 ∣ s → 2048 ∣ u + v ∧ t % 8 = p % 8) →
    (3 ∣ s → t % 3 = p % 3) →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ r

section Helpers

private theorem alt_phi_mul_add (u v : ℕ) {p : ℕ} (hpodd : Odd p) :
    ((u : ℤ) + (v : ℤ)) * (∑ k ∈ Finset.range p, (u : ℤ) ^ k * (-(v : ℤ)) ^ (p - 1 - k)) =
    (u : ℤ) ^ p + (v : ℤ) ^ p := by
  have hp1 : 1 ≤ p := by obtain ⟨m, rfl⟩ := hpodd; omega
  have hgen : ∀ n : ℕ, 1 ≤ n →
      ((u : ℤ) + (v : ℤ)) * (∑ k ∈ Finset.range n, (u : ℤ) ^ k * (-(v : ℤ)) ^ (n - 1 - k)) =
      (u : ℤ) ^ n - (-(v : ℤ)) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one, pow_one]
        ring
      · have ih' := ih (by omega)
        have hstep : (∑ k ∈ Finset.range (m + 1), (u : ℤ) ^ k * (-(v : ℤ)) ^ (m - k)) =
            (-(v : ℤ)) * (∑ k ∈ Finset.range m, (u : ℤ) ^ k * (-(v : ℤ)) ^ (m - 1 - k)) +
            (u : ℤ) ^ m := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
          ring
        rw [show m + 1 - 1 = m by omega, hstep]
        linear_combination (-(v : ℤ)) * ih'
  have h1 := hgen p hp1
  rw [hpodd.neg_pow] at h1
  linear_combination h1

private theorem cofactor_zmod_eq {p u v m : ℕ} (hpodd : Odd p) (huv_pos : 0 < u + v)
    (hm : m ∣ u + v) :
    (((u ^ p + v ^ p) / (u + v) : ℕ) : ZMod m) = (p : ZMod m) * (v : ZMod m) ^ (p - 1) := by
  have hmul_nat : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p :=
    Nat.mul_div_cancel' (hpodd.nat_add_dvd_pow_add_pow u v)
  have hQ_int : (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
      ∑ k ∈ Finset.range p, (u : ℤ) ^ k * (-(v : ℤ)) ^ (p - 1 - k) := by
    apply mul_left_cancel₀ (by omega : ((u : ℤ) + (v : ℤ)) ≠ 0)
    have hmul_int : ((u : ℤ) + (v : ℤ)) * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
        (u : ℤ) ^ p + (v : ℤ) ^ p := by
      have hcast : ((u + v : ℕ) : ℤ) * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
          ((u ^ p + v ^ p : ℕ) : ℤ) := by exact_mod_cast hmul_nat
      push_cast at hcast
      exact hcast
    rw [hmul_int, alt_phi_mul_add u v hpodd]
  have hQ_Z : (((u ^ p + v ^ p) / (u + v) : ℕ) : ZMod m) =
      ∑ k ∈ Finset.range p, (u : ZMod m) ^ k * (-(v : ZMod m)) ^ (p - 1 - k) := by
    have h := congrArg (Int.castRingHom (ZMod m)) hQ_int
    simp only [map_natCast, map_sum, map_mul, map_pow, map_neg] at h
    exact h
  have huvZ : (u : ZMod m) = -(v : ZMod m) := by
    have h0 : ((u + v : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff (u + v) m).mpr hm
    push_cast at h0
    linear_combination h0
  have hneg_even : (-(v : ZMod m)) ^ (p - 1) = (v : ZMod m) ^ (p - 1) := by
    obtain ⟨k, hk⟩ := hpodd
    rw [show p - 1 = 2 * k by omega, pow_mul, pow_mul,
      show (-(v : ZMod m)) ^ 2 = (v : ZMod m) ^ 2 by ring]
  rw [hQ_Z]
  have hcongr : (∑ k ∈ Finset.range p, (u : ZMod m) ^ k * (-(v : ZMod m)) ^ (p - 1 - k)) =
      ∑ _k ∈ Finset.range p, (v : ZMod m) ^ (p - 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkp : k < p := Finset.mem_range.mp hk
    rw [huvZ, ← pow_add, show k + (p - 1 - k) = p - 1 by omega, hneg_even]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem even_s_mod8 {p r u v s t : ℕ} (hpodd : Odd p) (hrodd : Odd r) (hr3 : 3 ≤ r)
    (hv_pos : 0 < v) (hvs : v.Coprime s) (ht_odd : t % 2 = 1) (hS : u + v = s ^ r)
    (hQ : (u ^ p + v ^ p) / (u + v) = t ^ r) (h2s : 2 ∣ s) : t % 8 = p % 8 := by
  have h8 : 8 ∣ u + v := by
    rw [hS]
    exact dvd_trans (by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow 2 hr3)
      (pow_dvd_pow_of_dvd h2s r)
  have hv_odd : v % 2 = 1 := by
    by_contra hne
    exact (by decide : ¬ 2 ∣ 1) (hvs.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2s)
  have hZ := cofactor_zmod_eq (m := 8) hpodd (by omega) h8
  rw [hQ, Nat.cast_pow] at hZ
  have hv2 : (v : ZMod 8) ^ 2 = 1 :=
    (by decide : ∀ x : ZMod 8, x.val % 2 = 1 → x ^ 2 = 1) v (by rw [ZMod.val_natCast]; omega)
  have hvp : (v : ZMod 8) ^ (p - 1) = 1 := by
    obtain ⟨m, rfl⟩ := hpodd
    rw [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul, hv2, one_pow]
  have ht2 : (t : ZMod 8) ^ 2 = 1 :=
    (by decide : ∀ x : ZMod 8, x.val % 2 = 1 → x ^ 2 = 1) t (by rw [ZMod.val_natCast]; omega)
  have htr : (t : ZMod 8) ^ r = (t : ZMod 8) := by
    obtain ⟨m, rfl⟩ := hrodd
    rw [pow_succ, pow_mul, ht2, one_pow, one_mul]
  rw [hvp, mul_one, htr] at hZ
  have hval := congrArg ZMod.val hZ
  simpa only [ZMod.val_natCast] using hval

private theorem dvd3_s_mod3 {p r u v s t : ℕ} (hpodd : Odd p) (hrodd : Odd r) (hr1 : 1 ≤ r)
    (hv_pos : 0 < v) (hvs : v.Coprime s) (hS : u + v = s ^ r)
    (hQ : (u ^ p + v ^ p) / (u + v) = t ^ r) (h3s : 3 ∣ s) : t % 3 = p % 3 := by
  have h3 : 3 ∣ u + v := by rw [hS]; exact dvd_pow h3s (by omega)
  have hv3 : v % 3 ≠ 0 := fun h0 =>
    (by decide : ¬ 3 ∣ 1) (hvs.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) h3s)
  have hZ := cofactor_zmod_eq (m := 3) hpodd (by omega) h3
  rw [hQ, Nat.cast_pow] at hZ
  have hv2 : (v : ZMod 3) ^ 2 = 1 :=
    (by decide : ∀ x : ZMod 3, x.val ≠ 0 → x ^ 2 = 1) v (by rw [ZMod.val_natCast]; omega)
  have hvp : (v : ZMod 3) ^ (p - 1) = 1 := by
    obtain ⟨m, rfl⟩ := hpodd
    rw [show 2 * m + 1 - 1 = 2 * m by omega, pow_mul, hv2, one_pow]
  have htr : (t : ZMod 3) ^ r = (t : ZMod 3) := by
    obtain ⟨m, hm⟩ := hrodd
    rw [hm]
    have hpow : ∀ n : ℕ, (t : ZMod 3) ^ (2 * n + 1) = (t : ZMod 3) := fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add, ih]
        exact (by decide : ∀ x : ZMod 3, x * x ^ 2 = x) t
    exact hpow m
  rw [hvp, mul_one, htr] at hZ
  have hval := congrArg ZMod.val hZ
  simpa only [ZMod.val_natCast] using hval

private theorem cheb_two_pow_bound {p r s t : ℕ} (hr1 : 1 ≤ r) (hs2 : 2 ≤ s)
    (hlow : (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * t ^ r) :
    2 ^ ((p - 1) * (r - 1)) ≤ t ^ r := by
  have h2s : (2 ^ (p - 1)) ^ r ≤ (s ^ (p - 1)) ^ r :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_left hs2 (p - 1)) r
  have hsplit : (2 ^ (p - 1)) ^ r = 2 ^ (p - 1) * 2 ^ ((p - 1) * (r - 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have hr_eq : r = 1 + (r - 1) := by omega
    conv_lhs => rw [hr_eq]
    rw [Nat.mul_add, mul_one]
  have hmul : 2 ^ (p - 1) * 2 ^ ((p - 1) * (r - 1)) ≤ 2 ^ (p - 1) * t ^ r := by
    rw [← hsplit]; exact Nat.le_trans h2s hlow
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide : 0 < 2) (p - 1))

private theorem solve_ordered (h1 : H1) (h2 : H2)
    {u v p r s t : ℕ} (hv : 0 < v) (hvu : v < u) (huv : u.Coprime v)
    (hp : p.Prime) (hr : r.Prime) (hr7 : 7 ≤ r) (hrp : r < p)
    (hnp : ¬ p ∣ u + v) (hnps : ¬ p ∣ s) (hnpt : ¬ p ∣ t) (hS : u + v = s ^ r)
    (hs2 : 2 ≤ s) (ht_ge : 2 * p + 1 ≤ t) (htmod : t % (2 * p) = 1) (htodd : t % 2 = 1)
    (hus : u.Coprime s) (hvs : v.Coprime s) (hst : s.Coprime t)
    (hqt : ∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1)
    (ht_lt : t < s ^ (p - 1)) (hlow : (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * t ^ r)
    (hQ : (u ^ p + v ^ p) / (u + v) = t ^ r) : False := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  have hmod8 : 2 ∣ s → t % 8 = p % 8 := even_s_mod8 hpodd hrodd (by omega) hv hvs htodd hS hQ
  have hmod3 : 3 ∣ s → t % 3 = p % 3 := dvd3_s_mod3 hpodd hrodd (by omega) hv hvs hS hQ
  have h2pow : 2 ^ ((p - 1) * (r - 1)) ≤ t ^ r := cheb_two_pow_bound (by omega) hs2 hlow
  by_cases hr_eq7 : r = 7
  · subst hr_eq7
    have hp11 : 11 ≤ p := by
      have hp8 : p ≠ 8 := fun h => by subst h; norm_num at hp
      have hp9 : p ≠ 9 := fun h => by subst h; norm_num at hp
      have hp10 : p ≠ 10 := fun h => by subst h; norm_num at hp
      omega
    have ht381 : 381 ≤ t := by
      have h60 : 2 ^ 60 ≤ t ^ 7 :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) h2pow
      by_contra hlt
      have h379 : t ≤ 379 := by omega
      have hle : t ^ 7 ≤ 379 ^ 7 := Nat.pow_le_pow_left h379 7
      exact absurd (Nat.le_trans h60 hle) (by decide)
    have h2s_lock : 2 ∣ s → 128 ∣ u + v ∧ t % 8 = p % 8 := fun h2s => by
      have h128 : 128 ∣ u + v := by
        rw [hS, show (128 : ℕ) = 2 ^ 7 by decide]; exact pow_dvd_pow_of_dvd h2s 7
      exact ⟨h128, hmod8 h2s⟩
    exact h1 u v p s t hv hvu huv hp hp11 hnp hnps hnpt hS hs2 ht381 ht_ge htmod htodd
      hus hvs hst hqt ht_lt hlow h2s_lock hmod3 hQ
  · have hr11 : 11 ≤ r := by
      have hr8 : r ≠ 8 := fun h => by subst h; norm_num at hr
      have hr9 : r ≠ 9 := fun h => by subst h; norm_num at hr
      have hr10 : r ≠ 10 := fun h => by subst h; norm_num at hr
      omega
    have hp13 : 13 ≤ p := by
      have hp12 : p ≠ 12 := fun h => by subst h; norm_num at hp
      omega
    have ht1025 : 1025 ≤ t := by
      have hexp : 10 * r ≤ (p - 1) * (r - 1) := by
        have h12 : 12 * (r - 1) ≤ (p - 1) * (r - 1) := Nat.mul_le_mul_right (r - 1) (by omega)
        omega
      have h1024r : 1024 ^ r ≤ t ^ r := by
        calc 1024 ^ r = (2 ^ 10) ^ r := by norm_num
          _ = 2 ^ (10 * r) := (pow_mul 2 10 r).symm
          _ ≤ 2 ^ ((p - 1) * (r - 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
          _ ≤ t ^ r := h2pow
      have h1024 : 1024 ≤ t := by
        by_contra hlt
        have hlt_pow : t ^ r < 1024 ^ r := Nat.pow_lt_pow_left (by omega) (by omega)
        omega
      omega
    have h2s_lock : 2 ∣ s → 2048 ∣ u + v ∧ t % 8 = p % 8 := fun h2s => by
      have h2048 : 2048 ∣ u + v := by
        rw [hS]
        exact dvd_trans (by rw [show (2048 : ℕ) = 2 ^ 11 by decide]; exact pow_dvd_pow 2 hr11)
          (pow_dvd_pow_of_dvd h2s r)
      exact ⟨h2048, hmod8 h2s⟩
    exact h2 u v p r s t hv hvu huv hp hr hr11 hrp hp13 hnp hnps hnpt hS hs2 ht1025 ht_ge htmod
      htodd hus hvs hst hqt ht_lt hlow h2s_lock hmod3 hQ

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1.H3 := by
  intro h1 h2 u v p r s t hu hv huv hp hr hr7 hrp hnp hnps hnpt hS hs2 ht_ge htmod htodd
    hus hvs hst hqt ht_lt hlow _hpar hQ
  have huv_ne : u ≠ v := by
    rintro rfl
    have hu1 : u = 1 := by rw [← Nat.gcd_self u, huv.gcd_eq_one]
    subst hu1
    have h2r : 2 ^ 7 ≤ s ^ r :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr7) (Nat.pow_le_pow_left hs2 r)
    exact absurd (hS.symm ▸ h2r) (by decide)
  rcases lt_or_gt_of_ne huv_ne with hlt | hgt
  · exact solve_ordered h1 h2 hu hlt huv.symm hp hr hr7 hrp
      (by rwa [add_comm]) hnps hnpt (by rwa [add_comm]) hs2 ht_ge htmod htodd hvs hus hst
      hqt ht_lt hlow (by rw [add_comm v u, add_comm (v ^ p)]; exact hQ)
  · exact solve_ordered h1 h2 hv hgt huv hp hr hr7 hrp hnp hnps hnpt hS hs2 ht_ge htmod htodd
      hus hvs hst hqt ht_lt hlow hQ

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H3_R1
